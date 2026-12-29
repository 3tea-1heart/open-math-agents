import OMAReductions.R_oeis_a306526_R2_H2_R2

-- Step oeis-a306526.R2.H2.R2.H2: hypothesis H2 of reduction oeis-a306526.R2.H2.R2
-- Credit: @chelindos-eng
-- H2 := ∀ᶠ n : ℕ in atTop, Chebyshev.theta n ≤ (n:ℝ) + (n:ℝ)/(Real.log n)^3
-- Reuses the self-contained MediumPNT proof (PrimeNumberTheoremAnd port by Kontorovich et al.)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos929.erdos_929.variants.rosser.lean

/-!
Quantitative Chebyshev theta bounds derived from `MediumPNT` (the
`PrimeNumberTheoremAnd` port by Kontorovich et al., as merged in
`proofs/Erdos929.erdos_929.variants.rosser.lean`).

Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos929.erdos_929.variants.rosser.lean (lines 2-5205)
Upstream: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
-/

section MediumPNTBlock
private lemma arith {p:Prop} (h:p:=by linarith):p:=h
private lemma narith {p:Prop} (h:p:=by nlinarith):p:=h
private lemma posR {p:Prop} (h:p:=by positivity):p:=h
private lemma numR {p:Prop} (h:p:=by norm_num):p:=h
private lemma natAr {p:Prop} (h:p:=by omega):p:=h
private lemma ringR {p:Prop} (h:p:=by ring):p:=h
/-! A quantitative prime number lemma and Rosser weights bound a covered interval. -/
noncomputable section
open ArithmeticFunction renaming LSeriesSummable_vonMangoldt → LSeriesSummableVonMangoldt, vonMangoldt → mangoldt, vonMangoldt_le_log → vonMangoldtLeLog, vonMangoldt_nonneg → vonMangoldtNn
open Asymptotics renaming isBigO_iff → bigOIff
open Asymptotics.IsBigO renaming const_mul_left → cstMulL, trans_le → transLe
open Bool renaming false_eq_true → falseEqTrue
open Complex renaming conj_ofReal → conjOfR, continuous_ofReal → contOfR, dist_eq → distEq, ext_iff → extIff, norm_cpow_eq_rpow_re_of_pos → normCpowEqRpRePos, norm_ofNat → normOfN, norm_real → normReal, sq_norm → sqNorm
open ContinuousOn renaming intervalIntegrable → intgOn, rpow → rp
open DifferentiableAt renaming add_const → addCst, const_cpow → cstCpow, differentiableWithinAt → diffWithin
open Filter renaming Tendsto → Tends, atTop → top, eventually_atTop → evTop, eventually_ge_atTop → evGE, eventually_gt_atTop → evGT, mem_atTop → memTop
open Filter.Tendsto renaming const_mul → cstMul
open Finset renaming mem_Icc → memIcc, mem_Ico → memIco, mem_filter → memFilter, mem_range → memRange, mem_sdiff → memSdiff, sum_congr → sumCongr, sum_const → sumCst, sum_le_sum → sumLeSum, sum_le_sum_of_subset_of_nonneg → sumLeSumSubNn, sum_nonneg → sumNn
open Function renaming support_subset_iff → supportSubIff
open MeasureTheory renaming Integrable → Intg, ae_of_all → aeAll, setIntegral_congr_fun → setIntCongr
open MeasureTheory.Integrable renaming bdd_mul → bddMul
open MeasureTheory.IntegrableOn renaming mono_set → monoSet
open MulZeroClass renaming mul_zero → mulZero
open Nat renaming cast_add → castAdd, cast_nonneg → castNn, cast_one → castOne, floor_le → floorLe, floor_natCast → floorNat, le_ceil → leCeil, ofNat_nonneg → ofNNn
open Real renaming exp → expR, exp_add → expAdd, exp_log → expLog, exp_pos → expPos, log → ln, log_le_log → logMono, log_le_sub_one_of_pos → logSubOne, log_mul → logMul, log_nonneg → logNN, log_pos → logPos, log_two_lt_d9 → logTwoLtD9, mul_rpow → mulRp, norm_eq_abs → normEqAbs, norm_of_nonneg → normNn, rpow_add → rpAdd, rpow_def_of_pos → rpDefPos, rpow_le_rpow → rpLeRp, rpow_le_rpow_of_exponent_le → rpowExpLe, rpow_mul → rpMul, rpow_natCast → rpNat, rpow_neg → rpNeg, rpow_nonneg → rpowNN, rpow_one → rpOne, rpow_pos_of_pos → rpowPos, tendsto_log_atTop → tendstoLogTop
open Set renaming mem_ofPred_eq → memPred, mem_singleton_iff → memSingIff, uIcc_of_le → uIccLe
open Summable renaming of_nonneg_of_le → NnLe, tsum_le_tsum → tsumLeTsum
open _root_ renaming Continuous → Cont, ContinuousOn → ContOn, DifferentiableAt → DiffAt, DifferentiableOn → DiffOn, Finset → Fs, HasDerivAt → DerivAt, abs_of_nonneg → absNn, abs_of_pos → absPos, add_le_add → addLeAdd, add_zero → addZero, continuousAt_const → contAtCst, continuousAt_id → contAtId, continuousOn_const → contOnConst, continuousOn_id → contOnId, continuousOn_of_forall_continuousAt → contOnForallContAt, continuous_const → contConst, continuous_id → contId, continuous_sub_right → contSubR, differentiableAt_const → diffAtCst, differentiableAt_fun_id → diffAtFunId, differentiableAt_riemannZeta → diffAtRiemannZeta, div_eq_mul_inv → divEqMulInv, div_le_div_of_nonneg_left → divAntiL, div_le_div_of_nonneg_right → divMonoR, div_le_iff₀ → divLe, div_nonneg → divNN, le_div_iff₀ → leDiv, le_max_left → leMaxL, le_max_right → leMaxR, le_of_lt → leLt, le_rfl → leRfl, le_total → leTotal, le_trans → leTrans, lt_of_le_of_lt → ltLeLt, lt_of_lt_of_le → ltLtLe, max_eq_left → maxEqL, max_eq_right → maxEqR, measurableSet_Ioi → measIoi, min_eq_left → minEqL, min_le_left → minLeL, min_le_right → minLeR, mul_assoc → mulAssoc, mul_comm → mulComm, mul_le_mul → mulLeMul, mul_le_mul_of_nonneg_left → mulMonoL, mul_le_mul_of_nonneg_right → mulMonoR, mul_lt_mul_of_pos_left → mulLtMulPosL, mul_lt_mul_of_pos_right → mulLtMulPosR, mul_nonneg → mulNN, mul_nonpos_of_nonneg_of_nonpos → mulNpNnNp, mul_one → mulOne, ne_of_gt → neGt, neg_mul → negMul, nonneg_of_mul_nonneg_left → nnMulNnL, one_div → oneDiv, one_div_le_one_div_of_le → oneDivLeOneDivLe, one_mul → oneMul, riemannZeta → zeta, sq_nonneg → sqNN, sub_nonneg → subNn, tendsto_natCast_atTop_atTop → tendstoNatTopTop, tendsto_rpow_atTop → tendstoRpTop
open intervalIntegral renaming integral_add → intAdd, integral_add_adjacent_intervals → intAddAdjacentIntervals, integral_comp_neg → intCompNeg, integral_congr → intCongr, integral_const → intCst, integral_const_mul → intCstMul, integral_div → intDiv, integral_eq_sub_of_hasDerivAt → intEqSubHasDerivAt, integral_mono_on → intMonoOn, integral_neg → intNeg, integral_nonneg → intNn, integral_of_le → intLe, intervalIntegral_eq_integral_uIoc → intvlEqIntUIoc, norm_integral_le_of_norm_le_const → normIntLeNormLeCst
section PNT_Support
namespace Function
variable {α:Type*} [Zero α]
lemma support_id:support (id:α→α)={0}ᶜ:=by
 ext;simp
lemma support_id' {α:Type*} [Zero α]:support (fun x:α↦x)={0}ᶜ:=
 support_id
end Function
end PNT_Support
section PNT_Basic
open Filter Real
lemma Real.lim_pow_log_div_pow_atTop (a:ℝ) (b:ℝ) (ha:0<a):
   Tends (fun x↦ln x^b/x^a) top (nhds 0):=by
 apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
 filter_upwards [evGT 0] with x hx
 intro h
 rw [rpow_eq_zero hx.le ha.ne.symm] at h
 exfalso
 linarith
end PNT_Basic
section PNT_Auxiliary
namespace Complex
lemma zzbr (x:ℝ):DerivAt ofReal 1 x:=
 HasDerivAt.ofReal_comp <| hasDerivAt_id x
lemma zz9n (x:ℝ):DiffAt ℝ ofReal x:=
 (zzbr x).differentiableAt
end Complex
lemma DifferentiableAt.comp_ofReal {e:ℂ→ℂ} {z:ℝ} (hf:DiffAt ℂ e z):
   DiffAt ℝ (fun x:ℝ↦e x) z:=
 hf.hasDerivAt.comp_ofReal.differentiableAt
lemma deriv.comp_ofReal {e:ℂ→ℂ} {z:ℝ} (hf:DiffAt ℂ e z):
   deriv (fun x:ℝ↦e x) z=deriv e z:=
 hf.hasDerivAt.comp_ofReal.deriv
lemma DifferentiableAt.ofReal_comp {z:ℝ} {f:ℝ→ℝ} (hf:DiffAt ℝ f z):
   DiffAt ℝ (fun (y:ℝ)↦(f y:ℂ)) z:=
 hf.hasDerivAt.ofReal_comp.differentiableAt
open Complex ContinuousLinearMap in
lemma HasDerivAt.of_derivAt_ofReal_comp {z:ℝ} {f:ℝ→ℝ} {u:ℂ}
   (hf:DerivAt (fun y↦(f y:ℂ)) u z):
   ∃ u':ℝ,u=u'∧DerivAt f u' z:=by
 lift u to ℝ
 · have H:=(imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
   simp only [Function.comp_def,imCLM_apply,ofReal_im,deriv_const] at H
   rwa [eq_comm,comp_apply,imCLM_apply,toSpanSingleton_apply_one] at H
 refine ⟨u,rfl,?_⟩
 convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
 rw [comp_apply,toSpanSingleton_apply_one,reCLM_apply,ofReal_re]
lemma DifferentiableAt.ofReal_comp_iff {z:ℝ} {f:ℝ→ℝ}:
   DiffAt ℝ (fun (y:ℝ)↦(f y:ℂ)) z↔DiffAt ℝ f z:=by
 refine ⟨fun H↦?_,ofReal_comp⟩
 obtain ⟨u,_,hu2⟩:=H.hasDerivAt.of_derivAt_ofReal_comp
 exact HasDerivAt.differentiableAt hu2
lemma Differentiable.ofReal_comp_iff {f:ℝ→ℝ}:
   Differentiable ℝ (fun (y:ℝ)↦(f y:ℂ))↔Differentiable ℝ f:=
 forall_congr' fun _↦DifferentiableAt.ofReal_comp_iff
lemma deriv.ofReal_comp {z:ℝ} {f:ℝ→ℝ}:
   deriv (fun (y:ℝ)↦(f y:ℂ)) z=deriv f z:=by
 by_cases hf:DiffAt ℝ f z
 · exact hf.hasDerivAt.ofReal_comp.deriv
 · have hf':=mt DifferentiableAt.ofReal_comp_iff.mp hf
   rw [deriv_zero_of_not_differentiableAt hf,deriv_zero_of_not_differentiableAt hf',
     Complex.ofReal_zero]
end PNT_Auxiliary
section PNT_ZetaConj
open scoped Complex ComplexConjugate
lemma deriv_conj_conj' (f:ℂ→ℂ) (p:ℂ):
   deriv (fun z↦conj (f (conj z))) (conj p)=conj (deriv f p):=by
 trans deriv (conj ∘ f ∘ conj) (conj p)
 · rfl
 simp
lemma zzb4 (s:ℂ):
   deriv zeta (conj s)=conj (deriv zeta s):=by
 simp [← deriv_conj_conj']
lemma zz1k {f:ℝ→ℂ} {a b:ℝ}:
   ∫ (x:ℝ) in a..b,conj (f x)=conj (∫ (x:ℝ) in a..b,f x):=by
 rw [intvlEqIntUIoc,integral_conj,← RCLike.conj_smul,
   ← intvlEqIntUIoc]
end PNT_ZetaConj
section PNT_EulerMaclaurin
open Finset Interval MeasureTheory
variable {𝕜:Type*} [RCLike 𝕜] {f:ℝ→𝕜} {a b:ℝ}
def B1 (x:ℝ):ℝ:=x-⌊x⌋₊-1/2
lemma zz6h:AEStronglyMeasurable B1:=by
 unfold B1
 fun_prop
lemma zzbx {x:ℝ} (hx:0≤x):|B1 x|≤1/2:=by
 unfold B1
 refine abs_le.mpr ⟨?_,?_⟩
 · grind [floorLe hx]
 · grind [Nat.lt_succ_floor x]
lemma zz40 (c:𝕜) (hab:a≤b) (h_int:IntervalIntegrable (deriv f) volume a b)
   (hf_diff:∀ t∈Set.Icc a b,DiffAt ℝ f t):
   ∫ t in a..b,(t+c)*deriv f t=(b+c)*f b-(a+c)*f a-∫ t in a..b,f t:=by
 rw [← uIccLe hab] at hf_diff
 have:∀ t∈[[a,b]],DerivAt (fun (t:ℝ)↦t+c) 1 t:=by
   intro t ht
   simp only [hasDerivAt_add_const_iff]
   convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K:=𝕜)) using 1
   simp
 replace hf_diff:=fun t ht↦(hf_diff t ht).hasDerivAt
 rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
 simp
lemma zz59 (ha:0≤a) (hab:a≤b) (h_cont:ContOn (deriv f) [[a,b]]):
   IntervalIntegrable (fun t↦deriv f t*B1 t) volume a b:=by
 refine IntervalIntegrable.continuousOn_mul ?_ h_cont
 rw [intervalIntegrable_iff']
 have:=zz6h
 apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M:=1/2)
 filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
 rw [uIccLe hab,Set.mem_Icc] at hx
 norm_cast
 exact zzbx arith
lemma zz2p (ha:0≤a) (hab:a≤b)
   (hf_diff:∀ t∈Set.Icc a b,DiffAt ℝ f t) (h_cont:ContOn (deriv f) [[a,b]]):
   ∫ t in a..b,deriv f t*(⌊t⌋₊+1)=(b+1/2)*f b-(a+1/2)*f a-(∫ t in a..b,f t)-∫ t in a..b,deriv f t*B1 t:=by
 calc
 _=∫ t in a..b,(deriv f t*(t+1/2) -deriv f t*B1 t):=by
   congr
   ext
   simp only [B1]
   push_cast
   ring
 _=(∫ t in a..b,deriv f t*(t+1/2))-∫ t in a..b,deriv f t*B1 t:=by
   exact intervalIntegral.integral_sub (intgOn (by fun_prop)) (zz59 ha hab h_cont)
 _=_:=by
   conv=> lhs;arg 1;arg 1;ext;rw [mulComm]
   rw [zz40 _ hab h_cont.intervalIntegrable hf_diff]
lemma zz25 (ha:0≤a) (hab:a≤b)
   (hf_diff:∀ t∈Set.Icc a b,DiffAt ℝ f t)
   (h_cont:ContOn (deriv f) [[a,b]]):
   ∑ k∈Ioc ⌊a⌋₊ ⌊b⌋₊,f k=
     f a*B1 a-f b*B1 b+(∫ t in a..b,f t)+∫ t in a..b,deriv f t*B1 t:=by
 have:=sum_mul_eq_sub_sub_integral_mul (fun _↦1) ha hab hf_diff (uIccLe hab ▸ h_cont).integrableOn_Icc
 simp only [mulOne,sumCst,Nat.card_Icc,tsub_zero,nsmul_eq_mul,castAdd,
   castOne] at this
 rw [this,← intLe hab]
 rw [zz2p ha hab hf_diff h_cont]
 unfold B1
 push_cast
 ring
end PNT_EulerMaclaurin
section PNT_Fourier
open Complex
@[simp] lemma deriv_ofReal:deriv ofReal=fun _=> 1:=by
 ext x;exact ((hasDerivAt_id x).ofReal_comp).deriv
end PNT_Fourier
section PNT_Rectangle
open Complex Set Topology
open scoped Interval
def rectEdge (z w:ℂ):Set ℂ:=
 [[z.re,w.re]]×ℂ {z.im}∪{z.re}×ℂ [[z.im,w.im]]∪
   [[z.re,w.re]]×ℂ {w.im}∪{w.re}×ℂ [[z.im,w.im]]
lemma Set.left_not_mem_uIoo {a b:ℝ}:a∉Set.uIoo a b:=
 fun ⟨h1,h2⟩↦(left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))
lemma Set.right_not_mem_uIoo {a b:ℝ}:b∉Set.uIoo a b:=
 fun ⟨h1,h2⟩↦(right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))
lemma Set.ne_left_mem_uIoo {a b c:ℝ} (hc:c∈Set.uIoo a b):c≠a:=
 fun h↦Set.left_not_mem_uIoo (h ▸ hc)
lemma Set.ne_right_mem_uIoo {a b c:ℝ} (hc:c∈Set.uIoo a b):c≠b:=
 fun h↦Set.right_not_mem_uIoo (h ▸ hc)
lemma zz1q (z w:ℂ):rectEdge z w⊆Rectangle z w:=by
 intro x hx
 obtain ⟨⟨h | h⟩ | h⟩ | h:=hx
 · exact ⟨h.1,h.2 ▸ left_mem_uIcc⟩
 · exact ⟨h.1 ▸ left_mem_uIcc,h.2⟩
 · exact ⟨h.1,h.2 ▸ right_mem_uIcc⟩
 · exact ⟨h.1 ▸ right_mem_uIcc,h.2⟩
lemma zz45 {z w p:ℂ}
   (h:p.re≠z.re∧p.re≠w.re∧p.im≠z.im∧p.im≠w.im):
   Disjoint (rectEdge z w) {p}:=by
 refine disjoint_singleton_right.mpr ?_
 simp_rw [rectEdge,Set.mem_union,not_or]
 exact ⟨⟨⟨fun hc↦h.2.2.1 hc.2,fun hc↦h.1 hc.1⟩,fun hc↦h.2.2.2 hc.2⟩,
   fun hc↦h.2.1 hc.1⟩
lemma rect_mem_nhds_iff {z w p:ℂ}:
   Rectangle z w∈𝓝 p↔p∈(Set.uIoo z.re w.re)×ℂ (Set.uIoo z.im w.im):=by
 simp_rw [← mem_interior_iff_mem_nhds,Rectangle,Complex.interior_reProdIm,uIoo,uIcc,
   interior_Icc]
lemma zz2e (z w:ℂ):
   MapsTo (fun (y:ℝ)=> ↑z.re+↑y*I) [[z.im,w.im]] (rectEdge z w):=
 (Set.mapsTo_image _ _).mono subset_rfl fun _↦
   by simp_all [verticalSegment_eq,rectEdge]
lemma zz22 (z w:ℂ):
   MapsTo (fun (y:ℝ)=> ↑w.re+↑y*I) [[z.im,w.im]] (rectEdge z w):=
 (Set.mapsTo_image _ _).mono subset_rfl fun _↦
   by simp_all [verticalSegment_eq,rectEdge]
lemma zz2f (z w:ℂ):
   MapsTo (fun (x:ℝ)=> ↑x+z.im*I) [[z.re,w.re]] (rectEdge z w):=
 (Set.mapsTo_image _ _).mono subset_rfl fun _↦
   by simp_all [horizontalSegment_eq,rectEdge]
lemma zz23 (z w:ℂ):
   MapsTo (fun (x:ℝ)=> ↑x+w.im*I) [[z.re,w.re]] (rectEdge z w):=
 (Set.mapsTo_image _ _).mono subset_rfl fun _↦
   by simp_all [horizontalSegment_eq,rectEdge]
lemma zz0n {z w p:ℂ}
   (hp:Rectangle z w∈𝓝 p):
   p∉rectEdge z w:=by
 refine Set.disjoint_right.mp (zz45 ?_) rfl
 have h1:=rect_mem_nhds_iff.mp hp
 exact ⟨Set.ne_left_mem_uIoo h1.1,Set.ne_right_mem_uIoo h1.1,
   Set.ne_left_mem_uIoo h1.2,Set.ne_right_mem_uIoo h1.2⟩
end PNT_Rectangle
section PNT_ResidueCalcOnRectangles
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g:ℂ→E} {z w p c A:ℂ}
 {x x1 x2 y y₁ y2 σ:ℝ}
def hInt (f:ℂ→E) (x1 x2 y:ℝ):E:=
   ∫ x in x1..x2,f (x+y*I)
def vInt (f:ℂ→E) (x y₁ y2:ℝ):E:=
   I • ∫ y in y₁..y2,f (x+y*I)
def rectInt (f:ℂ→E) (z w:ℂ):E:=
   hInt f z.re w.re z.im-hInt f z.re w.re w.im+
   vInt f w.re z.im w.im-vInt f z.re z.im w.im
abbrev rectInt' (f:ℂ→E) (z w:ℂ):E:=
   (1/(2*π*I)) • rectInt f z w
def VerticalIntegral (f:ℂ→E) (σ:ℝ):E:=
   I • ∫ t:ℝ,f (σ+t*I)
abbrev VerticalIntegral' (f:ℂ→E) (σ:ℝ):E:=
   (1/(2*π*I)) • VerticalIntegral f σ
lemma zz3z (a b:ℝ)
   (hf:Intg (fun t:ℝ↦f (σ+t*I))):
   VerticalIntegral f σ=
     I • (∫ t in Iic a,f (σ+t*I))+vInt f σ a b+
     I • ∫ t in Ici b,f (σ+t*I):=by
 simp_rw [VerticalIntegral,vInt,← smul_add]
 congr
 rw [← integral_Iic_sub_Iic hf.restrict hf.restrict,add_sub_cancel,
   integral_Iic_eq_integral_Iio,integral_Iio_add_Ici hf.restrict hf.restrict]
abbrev HoloOn (f:ℂ→E) (s:Set ℂ):Prop:=
   DiffOn ℂ f s
lemma zz27 [CompleteSpace E]
   {s:Set ℂ} {c:ℂ} (hc:s∈nhds c)
   (hd:HoloOn f (s \ {c}))
   (hb:BddAbove (norm ∘ f '' (s \ {c}))):
   ∃ (g:ℂ→E),
     HoloOn g s∧Set.EqOn f g (s \ {c}):=
 ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
   differentiableOn_update_limUnder_of_bddAbove hc hd hb,
   fun z hz↦if h:z=c then (hz.2 h).elim
     else by simp [h]⟩
lemma HoloOn.vanishesOnRectangle [CompleteSpace E]
   {U:Set ℂ} (f_holo:HoloOn f U)
   (hU:Rectangle z w⊆U):
   rectInt f z w=0:=
 integral_boundary_rect_eq_zero_of_differentiableOn f z w
   (f_holo.mono hU)
lemma zzc7 (h:Set.EqOn f g (rectEdge z w)):
   rectInt f z w=rectInt g z w:=by
 unfold rectInt vInt
 congrm ?_-?_+I • ?_-I • ?_ <;> refine intCongr fun t ht↦h ?_
 exacts [zz2f z w ht,zz23 z w ht,
   zz22 z w ht,zz2e z w ht]
lemma rectInt'_congr (h:Set.EqOn f g (rectEdge z w)):
   rectInt' f z w=rectInt' g z w:=by
 rw [rectInt',zzc7 h]
def rectEdgeIntg (f:ℂ→E) (z w:ℂ):Prop:=
   IntervalIntegrable (fun x=> f (x+z.im*I)) volume z.re w.re∧
   IntervalIntegrable (fun x=> f (x+w.im*I)) volume z.re w.re∧
   IntervalIntegrable (fun y=> f (w.re+y*I)) volume z.im w.im∧
   IntervalIntegrable (fun y=> f (z.re+y*I)) volume z.im w.im
lemma rectEdgeIntg.add {f g:ℂ→E}
   (hf:rectEdgeIntg f z w) (hg:rectEdgeIntg g z w):
   rectInt (f+g) z w=rectInt f z w+rectInt g z w:=by
 dsimp [rectInt,hInt,vInt]
 have h₁:=intAdd hf.1 hg.1
 have h₂:=intAdd hf.2.1 hg.2.1
 have h₃:=intAdd hf.2.2.1 hg.2.2.1
 have h₄:=intAdd hf.2.2.2 hg.2.2.2
 rw [h₁,h₂,h₃,h₄]
 module
omit [NormedSpace ℂ E] in
lemma ContinuousOn.rectEdge_intg (hf:ContOn f (rectEdge z w)):
   rectEdgeIntg f z w:=
 ⟨(hf.comp (by fun_prop) (zz2f z w)).intervalIntegrable,
   (hf.comp (by fun_prop) (zz23 z w)).intervalIntegrable,
   (hf.comp (by fun_prop) (zz22 z w)).intervalIntegrable,
   (hf.comp (by fun_prop) (zz2e z w)).intervalIntegrable⟩
omit [NormedSpace ℂ E] in
lemma ContinuousOn.intgOnRect (hf:ContOn f (Rectangle z w)):
   rectEdgeIntg f z w:=
 ContinuousOn.rectEdge_intg (hf.mono (zz1q z w))
omit [NormedSpace ℂ E] in
lemma ContinuousOn.rectEdgeNoPIntg
   (hf:ContOn f (Rectangle z w \ {p})) (pNotOnBorder:p∉rectEdge z w):
   rectEdgeIntg f z w:=by
 refine ContinuousOn.rectEdge_intg (hf.mono (Set.subset_sdiff.mpr ?_))
 exact ⟨zz1q z w,disjoint_singleton_right.mpr pNotOnBorder⟩
lemma HoloOn.rectEdgeIntg'
   (hf:HoloOn f (Rectangle z w \ {p})) (hp:Rectangle z w∈nhds p):
   rectEdgeIntg f z w:=
 hf.continuousOn.rectEdgeNoPIntg (zz0n hp)
lemma HoloOn.rectEdgeIntg (hf:HoloOn f (Rectangle z w)):
   rectEdgeIntg f z w:=hf.continuousOn.intgOnRect
lemma rectInt.translate (f:ℂ→E) (z w p:ℂ):
   rectInt (fun s=> f (s-p)) z w=rectInt f (z-p) (w-p):=by
 simp_rw [rectInt,hInt,vInt,sub_re,sub_im,
   ← intervalIntegral.integral_comp_sub_right]
 congr <;> ext <;> congr 1 <;> simp [extIff]
lemma rectInt.translate' (f:ℂ→E) (z w p:ℂ):
   rectInt' (fun s=> f (s-p)) z w=rectInt' f (z-p) (w-p):=by
 simp_rw [rectInt',rectInt.translate]
lemma Complex.inv_re_add_im:(x+y*I)⁻¹=(x-I*y)/(x^2+y^2):=by
 rw [Complex.inv_def,divEqMulInv]
 congr <;> simp [conjOfR,normSq] <;> ring
lemma zz32 (hy:y≠0):x^2+y^2≠0:=by
 linarith [sqNN x,sq_pos_iff.mpr hy]
lemma zz2h (hy:y≠0):
   Cont fun x=> x/(x^2+y^2):=
 contId.div (contId.pow 2 |>.add contConst) (fun _=> zz32 hy)
lemma zz48 (hy:y≠0):
   ∫ x in x1..x2,x/(x^2+y^2)=
   ln (x2^2+y^2)/2-ln (x1^2+y^2)/2:=by
 let f (x:ℝ):ℝ:=ln (x^2+y^2)/2
 have e1 {x}:=HasDerivAt.add_const (y^2) (by simpa using hasDerivAt_pow 2 x)
 have e2 {x}:DerivAt f (x/(x^2+y^2)) x:=by
   convert! (e1.log (zz32 hy)).div_const 2 using 1
   field_simp
 have e3:deriv f=fun x=> x/(x^2+y^2):=funext (fun _=> e2.deriv)
 have e4:Cont (deriv f):=by simpa only [e3] using zz2h hy
 simp_rw [← e2.deriv]
 exact integral_deriv_eq_sub (fun _ _=> e2.differentiableAt) (e4.intervalIntegrable _ _)
lemma zz41 (hy:y≠0):
   ∫ x in x1..x2,y/(x^2+y^2)=Real.arctan (x2/y)-Real.arctan (x1/y):=by
 nth_rewrite 1 [← div_mul_cancel₀ x1 hy,← div_mul_cancel₀ x2 hy]
 simp_rw [← mul_integral_comp_mul_right,← intCstMul,
   ← integral_one_div_one_add_sq]
 exact intCongr fun x _=> by
   field_simp
   ring
lemma zz0e (hy:y≠0):
   ∫ x:ℝ in x1..x2,A/(x+y*I)=
   A*(ln (x2^2+y^2)/2-ln (x1^2+y^2)/2) -
   A*I*(Real.arctan (x2/y)-Real.arctan (x1/y)):=by
 have e1 {x:ℝ}:A/(x+y*I)=A*x/(x^2+y^2)-A*I*y/(x^2+y^2):=by
   ring_nf
   simp_rw [inv_re_add_im]
   ring
 have e2:IntervalIntegrable (fun x↦A*x/(x^2+y^2)) volume x1 x2:=by
   apply Continuous.intervalIntegrable
   simp_rw [mul_div_assoc]
   norm_cast
   exact contConst.mul (contOfR.comp (zz2h hy))
 have e3:IntervalIntegrable (fun x↦A*I*y/(x^2+y^2)) volume x1 x2:=by
   apply Continuous.intervalIntegrable
   refine contConst.div (by fun_prop) (fun x=> ?_)
   norm_cast
   exact zz32 hy
 simp_rw [intCongr (fun _ _=> e1),integral_sub e2 e3,mul_div_assoc]
 norm_cast
 simp_rw [intCstMul,intervalIntegral.integral_ofReal,
   zz48 hy,zz41 hy]
lemma zz10 (hx:x≠0):
   ∫ y:ℝ in y₁..y2,A/(x+y*I)=
   A/I*(ln (y2^2+(-x)^2)/2-ln (y₁^2+(-x)^2)/2) -
   A/I*I*(Real.arctan (y2/ -x)-Real.arctan (y₁/ -x)):=by
 have l1 {y:ℝ}:A/(x+y*I)=A/I/(y+↑(-x)*I):=by
   have e1:x+y*I≠0:=by
     contrapose! hx
     simpa using congr_arg re hx
   have e2:y+I*↑(-x)≠0:=by
     contrapose! hx
     simpa using congr_arg im hx
   field_simp [*]
   push_cast
   ring_nf
   simp
 have l2:-x≠0:=by rwa [neg_ne_zero]
 simp_rw [l1,zz0e l2]
lemma ResidueTheoremAtOrigin' {z w c:ℂ}
   (h1:z.re<0) (h2:z.im<0) (h3:0<w.re) (h4:0<w.im):
   rectInt (fun s=> c/s) z w=2*I*π*c:=by
 simp only [rectInt,hInt,vInt,smul_eq_mul]
 rw [zz10 h1.ne,zz10 h3.ne.symm]
 rw [zz0e h2.ne,zz0e h4.ne.symm]
 have l1:z.im*w.re⁻¹=(w.re*z.im⁻¹)⁻¹:=by group
 have l3:=arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
 have l4:w.im*z.re⁻¹=(z.re*w.im⁻¹)⁻¹:=by group
 have l6:=arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
 have r1:z.im*z.re⁻¹=(z.re*z.im⁻¹)⁻¹:=by group
 have r3:=arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
 have r4:w.im*w.re⁻¹=(w.re*w.im⁻¹)⁻¹:=by group
 have r6:=arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
 ring_nf
 simp only [oneDiv,inv_I,mul_neg,negMul,I_sq,neg_neg,arctan_neg,ofReal_neg,
   sub_neg_eq_add]
 rw [l1,l3,l4,l6,r1,r3,r4,r6]
 ring_nf
 simp only [I_sq,ofReal_sub,ofReal_mul,ofReal_ofNat,ofReal_div,ofReal_neg,ofReal_one]
 ring_nf
lemma zz5f
   (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
   (pInRectInterior:Rectangle z w∈𝓝 p):
   rectInt' (fun s=> c/(s-p)) z w=c:=by
 simp only [rect_mem_nhds_iff,uIoo_of_le zRe_le_wRe,uIoo_of_le zIm_le_wIm,
   mem_reProdIm,mem_Ioo] at pInRectInterior
 rw [rectInt.translate',rectInt']
 have:1/(2*↑π*I)*(2*I*↑π*c)=c:=by
   field_simp
 rwa [ResidueTheoremAtOrigin']
 all_goals simp [*]
lemma zz1g {f g:ℂ→ℂ} {z w p A:ℂ}
   (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
   (pInRectInterior:Rectangle z w∈𝓝 p) (gHolo:HoloOn g (Rectangle z w))
   (principalPart:Set.EqOn (f-fun s↦A/(s-p)) g (Rectangle z w \ {p})):
   rectInt' f z w=A:=by
 have hp:=zz0n pInRectInterior
 have:Set.EqOn f (g+fun s↦A/(s-p)) (rectEdge z w):=fun s hs↦by
   rw [Pi.add_apply,← principalPart ⟨zz1q z w hs,by
     rintro rfl;exact hp hs⟩,Pi.sub_apply,sub_add_cancel]
 have t:HoloOn (fun s↦A/(s-p)) (Rectangle z w \ {p}):=fun s hs↦
   ((diffAtCst A).div (differentiableAt_id.sub_const p)
     (sub_ne_zero.mpr hs.2)).differentiableWithinAt
 rw [rectInt'_congr this,rectInt',rectEdgeIntg.add
   gHolo.rectEdgeIntg (t.rectEdgeIntg' pInRectInterior),smul_add,
   gHolo.vanishesOnRectangle subset_rfl,smul_zero,zero_add]
 exact zz5f zRe_le_wRe zIm_le_wIm pInRectInterior
lemma zz9a {f:ℂ→ℂ} {p:ℂ}
   (f_near_p:f=O[𝓝[≠] p] (1:ℂ→ℂ)):
   ∃ U∈𝓝 p,BddAbove (norm ∘ f '' (U \ {p})):=by
 obtain ⟨c,hc⟩:=f_near_p.bound
 obtain ⟨U,hU,hpU,h⟩:=mem_nhdsWithin.mp hc
 refine ⟨U,hU.mem_nhds hpU,c,?_⟩
 rintro _ ⟨x,hx,rfl⟩
 simpa using h hx
lemma zz43 {z w p:ℂ} {f:ℂ→ℂ}
   (f_cont:ContOn f (Rectangle z w \ {p}))
   (f_near_p:f=O[𝓝[≠] p] (1:ℂ→ℂ)):
   BddAbove (norm ∘ f '' (Rectangle z w \ {p})):=by
 obtain ⟨V,hV,hb⟩:=zz9a f_near_p
 obtain ⟨W,hWV,hW,hpW⟩:=mem_nhds_iff.mp hV
 have hK:IsCompact (Rectangle z w \ W):=(isCompact_uIcc.reProdIm isCompact_uIcc).diff hW
 refine ((hK.bddAbove_image (f_cont.norm.mono fun x hx↦⟨hx.1,by rintro rfl;exact hx.2 hpW⟩)).union
   hb).mono ?_
 rintro _ ⟨x,hx,rfl⟩
 by_cases h:x∈W
 exacts [Or.inr ⟨x,⟨hWV h,hx.2⟩,rfl⟩,Or.inl ⟨x,⟨hx.1,h⟩,rfl⟩]
lemma ResidueTheoremOnRectangleWithSimplePole' {f:ℂ→ℂ} {z w p A:ℂ}
   (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
   (pInRectInterior:Rectangle z w∈𝓝 p) (fHolo:HoloOn f (Rectangle z w \ {p}))
   (near_p:(f-(fun s↦A/(s-p)))=O[𝓝[≠] p] (1:ℂ→ℂ)):
   rectInt' f z w=A:=by
 have gHolo:HoloOn (f-fun s↦A/(s-p)) (Rectangle z w \ {p}):=
   fHolo.sub fun s hs↦DifferentiableWithinAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hs.2)
 obtain ⟨h,hHolo,hEq⟩:=zz27 pInRectInterior gHolo
   (zz43 gHolo.continuousOn near_p)
 exact zz1g zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq
end PNT_ResidueCalcOnRectangles
section PNT_ZetaBounds
open Complex Topology Filter Interval Set Asymptotics MeasureTheory
lemma zz0x (a x s:ℂ):a/x^s=a*x^(-s):=by
 rw [divEqMulInv,cpow_neg]
lemma zz5s (x s:ℂ):1/x^s=x^(-s):=by
 convert zz0x 1 x s using 1;simp
lemma zz3v (a x s:ℝ) (hx:0≤x):a/x^s=a*x^(-s):=by
 rw [divEqMulInv,rpNeg hx]
lemma zz0y {x y s:ℝ} (hx:0≤x) (hy:0≤y):
   x^(-s)/y^(-s)=(y/x)^s:=by
 rw [divEqMulInv,rpNeg hx,rpNeg hy,Real.div_rpow hy hx];field_simp
lemma zz5z {x y s:ℝ} (hx:0≤x) (hy:0≤y):
   x^s/y^s=(y/x)^(-s):=by
 convert zz0y (s:=-s) hx hy using 1;simp only [neg_neg]
lemma zzb7 {s:ℂ} (hs1ne:s≠1):
 AnalyticAt ℂ zeta s:=by
 apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
 filter_upwards [eventually_ne_nhds hs1ne] with z hz using diffAtRiemannZeta hz
lemma zz34 {s:ℂ} (hs1ne:s≠1):
   DiffAt ℂ (deriv zeta) s:=by
 exact (zzb7 hs1ne).deriv.differentiableAt
lemma ResidueMult {f g:ℂ→ℂ} {p:ℂ} {U:Set ℂ}
   (g_holc:HoloOn g U) (U_in_nhds:U∈𝓝 p) {A:ℂ}
   (f_near_p:(f-(fun s↦A*(s-p)⁻¹))=O[𝓝[≠] p] (1:ℂ→ℂ)):
   (f*g-(fun s↦A*g p*(s-p)⁻¹))=O[𝓝[≠] p] (1:ℂ→ℂ):=by
 have:(f*g-fun s↦A*g p*(s-p)⁻¹)
     =(f-A • fun s↦(s-p)⁻¹)*g+fun s↦(A*(g s-g p)/(s-p)):=by
   ext;simp;ring
 rw[this]
 have p_in_U:p∈U:=mem_of_mem_nhds U_in_nhds
 refine Asymptotics.IsBigO.add ?_ ?_
 · rw[← mulOne (1:ℂ→ℂ)]
   refine Asymptotics.IsBigO.mul f_near_p ?_
   have g_cont:ContinuousAt g p:=by
     exact (g_holc.continuousOn.continuousWithinAt p_in_U).continuousAt U_in_nhds
   have:=g_cont.norm.isBoundedUnder_le.isBigO_one ℂ
   exact IsBigO.mono this inf_le_left
 ·
   suffices (fun s↦A*((s-p)⁻¹*(g s-g p)))=O[𝓝[≠] p] 1 by
     convert! this using 2
     rw[divEqMulInv]
     ring
   apply cstMulL
   have g_diff:DerivAt g (deriv g p) p:=
       (DifferentiableOn.differentiableAt g_holc U_in_nhds).hasDerivAt
   rw [hasDerivAt_iff_isLittleO] at g_diff
   apply Asymptotics.IsLittleO.isBigO at g_diff
   have:(fun x'↦deriv g p*(x'-p))=O[𝓝 p] fun x'↦x'-p:=by
     apply cstMulL
     exact Asymptotics.isBigO_refl (fun x↦x-p) (𝓝 p)
   have h1:=g_diff.add this
   have h2:(fun x↦g x-g p)=O[𝓝 p] fun x'↦x'-p:=by
     convert! h1 using 2
     simp
     ring
   refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mpr ?_
   · filter_upwards [self_mem_nhdsWithin] with x hx
     simp only [mem_compl_iff,memSingIff] at hx
     exact inv_ne_zero (sub_ne_zero.mpr hx)
   · simp only [div_inv_eq_mul]
     refine Asymptotics.IsBigO.mono ?_ inf_le_left
     simpa
lemma zetaExt:∃ g:ℂ→ℂ,Differentiable ℂ g∧g 1=1∧
   ∀ s,s≠1→zeta s=g s/(s-1):=by
 classical
 set g:=Function.update (fun s↦(s-1)*zeta s) 1 1
 have hd (w:ℂ) (hw:w≠1):DiffAt ℂ g w:=
   ((differentiableAt_id.sub_const 1).mul (diffAtRiemannZeta hw)).congr_of_eventuallyEq
     (by filter_upwards [eventually_ne_nhds hw] with x hx;simp [g,hx])
 refine ⟨g,fun w↦?_,by simp [g],fun s hs↦?_⟩
 · rcases eq_or_ne w 1 with rfl | hw
   · exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
       (eventually_nhdsWithin_of_forall hd) (continuousAt_update_same.mpr riemannZeta_residue_one)).differentiableAt
   · exact hd w hw
 · simp [g,hs,sub_ne_zero.mpr hs]
lemma zetaLogDerivResidueBigO:
   (-deriv zeta/zeta-fun z↦(z-1)⁻¹)=O[nhdsWithin 1 {1}ᶜ] (1:ℂ→ℂ):=by
 obtain ⟨g,hg,g1,hζ⟩:=zetaExt
 have h0:g 1≠0:=by simp [g1]
 refine (((((hg.analyticAt 1).deriv.continuousAt.div (hg 1).continuousAt h0).neg).norm.isBoundedUnder_le.isBigO_one ℂ).mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
 filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ((hg 1).continuousAt.eventually_ne h0)] with z hz hgz
 have hz:z≠1:=hz
 have hz':z-1≠0:=sub_ne_zero.mpr hz
 have e:zeta=ᶠ[𝓝 z] g/fun w↦w-1:=by
   filter_upwards [eventually_ne_nhds hz] with w hw using hζ w hw
 simp only [Pi.sub_apply,Pi.div_apply,Pi.neg_apply,e.deriv_eq,hζ z hz]
 rw [((hg z).hasDerivAt.div ((hasDerivAt_id' z).sub_const 1) hz').deriv]
 field_simp
 ring
def zeta0 (N:ℕ) (s:ℂ):ℂ:=
 (∑ n∈Finset.range (N+1),1/(n:ℂ)^s)+
 (- N^(1-s))/(1-s)+(- N^(-s))/2
     +s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)
lemma zeta0_apply (N:ℕ) (s:ℂ):zeta0 N s=
   (∑ n∈Finset.range (N+1),1/(n:ℂ)^s)+
   ((- N^(1-s))/(1-s)+(- N^(-s))/2
     +s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1))):=by
 simp_rw [zeta0,zz0x];ring
lemma Real.diffAt_cpow_const_of_ne (s:ℂ) {x:ℝ} (xpos:0<x):
   DiffAt ℝ (fun (x:ℝ)↦(x:ℂ)^s) x:=by
 apply DifferentiableAt.comp_ofReal (e:=fun z↦z^s)
 apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
lemma Complex.one_div_cpow_eq {s:ℂ} {x:ℝ} (x_ne:x≠0):
   1/(x:ℂ)^s=(x:ℂ)^(-s):=by
 refine (eq_one_div_of_mul_eq_one_left ?_).symm
 rw [← cpow_add _ _ <| mod_cast x_ne,neg_add_cancel,cpow_zero]
lemma zzaf {φ:ℝ→ℂ} {a b:ℝ} (apos:0≤a) (a_lt_b:a<b)
   (φDiff:∀ x∈[[a,b]],DerivAt φ (deriv φ x) x)
   (derivφCont:ContOn (deriv φ) [[a,b]]):
   ∑ n∈Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,φ n=
     (∫ x in a..b,φ x)+(⌊b⌋₊+1/2-b)*φ b-(⌊a⌋₊+1/2-a)*φ a
       - ∫ x in a..b,(⌊x⌋+1/2-x)*deriv φ x:=by
 rw [uIccLe a_lt_b.le] at φDiff
 convert zz25 apos a_lt_b.le (fun t ht↦(φDiff t ht).differentiableAt) derivφCont using 1
 unfold B1
 push_cast
 suffices ∫ (x:ℝ) in a..b,(↑⌊x⌋+1/2-↑x)*deriv φ x=-∫ (t:ℝ) in a..b,deriv φ t*(↑t-↑⌊t⌋₊-1/2) by
   rw [this]
   ring_nf!
 rw [← intNeg]
 refine intCongr fun x hx↦?_
 rw [uIccLe a_lt_b.le,mem_Icc] at hx
 rw [← Int.natCast_floor_eq_floor arith]
 norm_cast
 push_cast
 ring
lemma zz3o {a b:ℕ} (ha:a∈Ioo 0 b) {x:ℝ} (x_in:x∈[[(a:ℝ),b]]):
   0<x:=by
 rw [uIccLe (by exact_mod_cast ha.2.le),mem_Icc] at x_in
 linarith [(by exact_mod_cast ha.1:(0:ℝ)<a)]
lemma zz16₁ {a b:ℕ} {s:ℂ} (hs1ne:s≠1) (ha:a∈Ioo 0 b):
   (∫ (x:ℝ) in a..b,1/(x:ℂ)^s)=
   (b^(1-s)-a^(1-s))/(1-s):=by
 convert integral_cpow (a:=a) (b:=b) (r:=-s) ?_ using 1
 · refine intCongr fun x hx↦one_div_cpow_eq ?_
   exact (zz3o ha hx).ne'
 · norm_cast;ring_nf
 · right;refine ⟨(by grind),?_⟩
   exact fun hx↦(lt_self_iff_false 0).mp <| zz3o ha hx
lemma zz16φDiff {s:ℂ} {x:ℝ} (xpos:0<x):
   DerivAt (fun (t:ℝ)↦1/(t:ℂ)^s) (deriv (fun (t:ℝ)↦1/(t:ℂ)^s) x) x:=by
 exact hasDerivAt_deriv_iff.mpr <|
   DifferentiableAt.div (diffAtCst _)
     (Real.diffAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff,xpos.ne'])
lemma zz16φderiv {s:ℂ} (s_ne_zero:s≠0) {x:ℝ} (xpos:0<x):
   deriv (fun (t:ℝ)↦1/(t:ℂ)^s) x=(fun (x:ℝ)↦-s*(x:ℂ)^(-(s+1))) x:=by
 let r:=-s-1
 have r_add1_ne_zero:r+1≠0:=fun hr↦by simp [neg_ne_zero.mpr s_ne_zero,r] at hr
 have r_ne_neg1:r≠-1:=fun hr↦(hr ▸ r_add1_ne_zero) <| by norm_num
 have hasDeriv:=hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
 have:=hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
 convert! this using 2
 · ext y
   by_cases y_zero:(y:ℂ)=0
   · simp only [y_zero,ne_eq,s_ne_zero,not_false_eq_true,zero_cpow,div_zero,
     r_add1_ne_zero,zero_div,mulZero]
   · have:(y:ℂ)^s≠0:=fun hy↦y_zero ((cpow_eq_zero_iff _ _).mp hy).1
     simp only [oneDiv,sub_add_cancel,cpow_neg,negMul,r]
     field_simp
 · simp only [r]
   ring_nf
lemma ZetaSum_aux1derivφCont {s:ℂ} (s_ne_zero:s≠0) {a b:ℕ} (ha:a∈Ioo 0 b):
   ContOn (deriv (fun (t:ℝ)↦1/(t:ℂ)^s)) [[a,b]]:=by
 have:EqOn _ (fun (t:ℝ)↦-s*(t:ℂ)^(-(s+1))) [[a,b]]:=
   fun x hx↦zz16φderiv s_ne_zero <| zz3o ha hx
 refine contOfR.continuousOn.cpow_const ?_ |>.const_smul (c:=-s) |>.congr this
 exact fun x hx↦ofReal_mem_slitPlane.mpr <| zz3o ha hx
lemma zz16 {a b:ℕ} {s:ℂ} (hs1ne:s≠1) (s_ne_zero:s≠0) (ha:a∈Ioo 0 b):
   ∑ n∈Finset.Ioc a b,1/(n:ℂ)^s=
   (b^(1-s)-a^(1-s))/(1-s)+1/2*(1/b^(s))-1/2*(1/a^s)
     +s*∫ x in a..b,(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)):=by
 let φ:=fun (x:ℝ)↦1/(x:ℂ)^s
 let φ':=fun (x:ℝ)↦-s*(x:ℂ)^(-(s+1))
 have xpos:∀ x∈[[(a:ℝ),b]],0<x:=fun x hx↦zz3o ha hx
 have φDiff:∀ x∈[[(a:ℝ),b]],DerivAt φ (deriv φ x) x:=
   fun x hx↦zz16φDiff (xpos x hx)
 have φderiv:∀ x∈[[(a:ℝ),b]],deriv φ x=φ' x:=by
   exact fun x hx↦zz16φderiv s_ne_zero (xpos x hx)
 have derivφCont:ContOn (deriv φ) [[a,b]]:=ZetaSum_aux1derivφCont s_ne_zero ha
 convert zzaf arith (by exact_mod_cast ha.2) φDiff derivφCont using 1
 · congr <;> simp only [floorNat]
 · rw [floorNat,floorNat,← intCstMul]
   simp_rw [mul_div,← mul_div,φ,zz16₁ hs1ne ha]
   conv=> rhs;rw [sub_eq_add_neg]
   congr;any_goals norm_cast;simp only [oneDiv,add_sub_cancel_left]
   rw [← intNeg,intCongr]
   simp only [φ,oneDiv] at φderiv
   intro x hx;simp_rw [φderiv x hx,φ'];ring_nf
lemma ZetaSum_aux1_1' {a b x:ℝ} (apos:0<a) (hx:x∈Icc a b):0<x:=
 ltLtLe apos hx.1
lemma zz5n {a b x:ℝ} (apos:0<a) (a_lt_b:a<b) (hx:x∈[[a,b]]):0<x:=
 ltLtLe apos (uIccLe a_lt_b.le ▸ hx).1
lemma zzc0 {a b:ℝ} {c:ℝ} (apos:0<a) (a_lt_b:a<b)
   (h:c≠0∧0∉[[a,b]]):
   ∫ (x:ℝ) in a..b,1/x^(c+1)=(a^(-c)-b^(-c))/c:=by
 rw [(by ring:(a^(-c)-b^(-c))/c=(b^(-c)-a^(-c))/(-c))]
 have:=integral_rpow (a:=a) (b:=b) (r:=-c-1) (Or.inr ⟨by simp [h.1],h.2⟩)
 simp only [sub_add_cancel] at this
 rw [← this]
 apply intCongr
 intro x hx
 have:0≤x:=(zz5n apos a_lt_b hx).le
 simp [zz3v _ _ _ this,sub_eq_add_neg,add_comm]
lemma zz1e (x:ℝ):‖(⌊x⌋+1/2-x)‖≤1/2:=
 abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]),(by linarith [Int.floor_le x])⟩
lemma ZetaSum_aux1_4' (x:ℝ) (hx:0<x) (s:ℂ):
     ‖(⌊x⌋+1/2-(x:ℝ))/(x:ℂ)^(s+1)‖=
     ‖⌊x⌋+1/2-x‖/x^((s+1).re):=by
 simp_rw [norm_div,normCpowEqRpRePos hx,← normReal]
 simp
lemma zzbz {a b:ℝ} (apos:0<a) (a_lt_b:a<b) {s:ℂ}:
 ∫ (x:ℝ) in a..b,‖(↑⌊x⌋+(1:ℝ)/2-↑x)/(x:ℂ)^(s+1)‖=
   ∫ (x:ℝ) in a..b,|⌊x⌋+1/2-x|/x^(s+1).re:=by
 apply intCongr
 exact fun x hx↦ZetaSum_aux1_4' x (zz5n apos a_lt_b hx) s
lemma zzba {a b:ℝ} (apos:0<a) {s:ℂ} (x:ℝ)
 (h:x∈Icc a b):|↑⌊x⌋+1/2-x|/x^(s.re+1)≤1/x^(s.re+1):=by
 apply divMonoR _ _
 · exact leTrans (zz1e x) numR
 · apply rpowNN <| leLt (ZetaSum_aux1_1' apos h)
lemma zz7y {a b:ℝ} (apos:0<a) (a_lt_b:a<b) {s:ℂ} (σpos:0<s.re):
 IntervalIntegrable (fun u↦1/u^(s.re+1)) MeasureTheory.volume a b:=by
 refine contOnConst.div ?_ ?_ |>.intervalIntegrable_of_Icc (leLt a_lt_b)
 · exact contOnId.rpow_const fun x hx↦Or.inl (neGt <| ZetaSum_aux1_1' apos hx)
 · exact fun x hx h↦by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]
lemma zz15:Measurable fun (u:ℝ)↦↑⌊u⌋+1/2-u:=by
 refine Measurable.add ?_ measurable_const |>.sub measurable_id
 exact Measurable.comp (by exact fun _ _↦trivial) Int.measurable_floor
lemma zzb9 {a b:ℝ} {s:ℂ}:
   let g:ℝ→ℝ:=fun u↦|↑⌊u⌋+1/2-u|/u^(s.re+1);
   AEStronglyMeasurable g
     (Measure.restrict volume (Ι a b)):=by
 intro
 refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
 exact _root_.continuous_abs.measurable.comp zz15
lemma zzb8 {a b:ℝ} (apos:0<a) (a_lt_b:a<b) {s:ℂ} (σpos:0<s.re):
 IntervalIntegrable (fun u↦|↑⌊u⌋+1/2-u|/u^(s.re+1)) MeasureTheory.volume a b:=by
 set g:ℝ→ℝ:=(fun u↦|↑⌊u⌋+1/2-u|/u^(s.re+1))
 apply zz7y apos a_lt_b σpos |>.mono_fun zzb9 ?_
 filter_upwards with x
 simp only [normEqAbs,oneDiv,norm_inv,abs_div,_root_.abs_abs]
 conv=> rw [divEqMulInv,← oneDiv];rhs;rw [← oneMul |x^(s.re+1)|⁻¹]
 refine mulLeMul ?_ (le_refl _) (by simp) <| by norm_num
 exact leTrans (zz1e x) <| by norm_num
lemma zzby {a b:ℝ} (apos:0<a) (a_lt_b:a<b) {s:ℂ} (σpos:0<s.re):
 ∫ (x:ℝ) in a..b,|⌊x⌋+1/2-x|/x^(s.re+1)≤
   ∫ (x:ℝ) in a..b,1/x^(s.re+1):=by
 apply intMonoOn (leLt a_lt_b) ?_ ?_
 · exact zzba apos
 · exact zzb8 apos a_lt_b σpos
 · exact zz7y apos a_lt_b σpos
lemma zzck {a b:ℝ} (apos:0<a) (a_lt_b:a<b) {s:ℂ} (σpos:0<s.re):
   ∫ x in a..b,‖(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)‖≤
     (a^(-s.re)-b^(-s.re))/s.re:=by
 calc
   _=∫ x in a..b,|(⌊x⌋+1/2-x)|/x^(s+1).re:=zzbz apos a_lt_b
   _≤∫ x in a..b,1/x^(s.re+1):=zzby apos a_lt_b σpos
   _=(a^(-s.re)-b^(-s.re))/s.re:=?_
 refine zzc0 (c:=s.re) apos a_lt_b ⟨neGt σpos,?_⟩
 exact fun h↦(lt_self_iff_false 0).mp <| zz5n apos a_lt_b h
lemma Finset.Ioc_eq_Ico (M N:ℕ):Finset.Ioc N M=Finset.Ico (N+1) (M+1):=by
 ext a;simp only [Finset.mem_Ioc,memIco];constructor <;> intro ⟨h₁,h₂⟩ <;> omega
lemma Finset.Icc_eq_Ico (M N:ℕ):Finset.Icc N M=Finset.Ico N (M+1):=by
 ext a;simp only [memIcc,memIco];constructor <;> intro ⟨h₁,h₂⟩ <;> omega
lemma zz93 {N:ℕ} {f:ℕ→ℂ} (hf:Summable f):
   Tends (fun (k:ℕ)↦∑ n∈Finset.Ico N k,f n) top (𝓝 (∑' (n:ℕ),f (n+N))):=by
 have:=Summable.hasSum_iff_tendsto_nat hf (m:=∑' (n:ℕ),f n) |>.mp hf.hasSum
 have const:=tendsto_const_nhds (α:=ℕ) (x:=∑ i∈Finset.range N,f i) (f:=top)
 have:=Filter.Tendsto.sub this const
 rw [← hf.sum_add_tsum_nat_add N,add_comm,add_sub_cancel_right] at this
 apply this.congr'
 filter_upwards [memTop (N+1)]
 intro M hM
 rw [Finset.sum_Ico_eq_sub]
 linarith
lemma Complex.cpow_lim {s:ℂ} (s_re_gt:1<s.re):
   Tends (fun (x:ℕ)↦(x:ℂ)^(1-s)) top (𝓝 0):=by
 have one_sub_s_re_ne:(1-s).re≠0:=by simp only [sub_re,one_re];linarith
 rw [tendsto_zero_iff_norm_tendsto_zero]
 simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
 rw [(by simp only [sub_re,one_re,neg_sub]:(1-s).re=-(s-1).re)]
 apply (tendsto_rpow_neg_atTop _).comp tendstoNatTopTop;simp [s_re_gt]
lemma Complex.cpow_inv_lim {s:ℂ} (hs:0<s.re):
   Tends (fun (x:ℕ)↦((x:ℂ)^s)⁻¹) top (𝓝 0):=by
 rw [tendsto_zero_iff_norm_tendsto_zero]
 simp_rw [norm_inv,Complex.norm_natCast_cpow_of_re_ne_zero _ <| neGt hs]
 apply Filter.Tendsto.inv_tendsto_atTop
 exact (tendstoRpTop hs).comp tendstoNatTopTop
lemma zz9q:∃ C,∀ (x:ℝ),‖⌊x⌋+1/2-x‖≤C:=by
 use 1/2;exact zz1e
lemma ZetaSum_aux3 {N:ℕ} {s:ℂ} (s_re_gt:1<s.re):
   Tends (fun k↦∑ n∈Finset.Ioc N k,1/(n:ℂ)^s) top
   (𝓝 (∑' (n:ℕ),1/(n+N+1:ℂ)^s)):=by
 let f:=fun (n:ℕ)↦1/(n:ℂ)^s
 have hf:=summable_one_div_nat_cpow.mpr s_re_gt
 simp_rw [Finset.Ioc_eq_Ico]
 convert zz93 (f:=fun n↦f (n+1)) (N:=N) ?_ using 1
 · ext k
   rw [Finset.sum_Ico_add']
 · congr;ext n;simp only [oneDiv,castAdd,castOne,f]
 · rwa [summable_nat_add_iff (k:=1)]
lemma zz14 {N:ℕ} (N_pos:0<N) {s:ℂ} (s_re_gt:0<s.re):
   MeasureTheory.IntegrableOn (fun (x:ℝ)↦(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1))) (Ioi N)
   MeasureTheory.volume:=by
 obtain ⟨c,hc⟩:=zz9q
 apply bddMul (c:=c) ?_ ?_
 · apply aeAll
   convert hc;simp only [← normReal];simp
 · apply integrableOn_Ioi_cpow_iff posR |>.mpr (by simp [s_re_gt])
 · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
   exact Measurable.comp (by exact fun _ _↦trivial) Int.measurable_floor
lemma ZetaSum_aux2 {N:ℕ} (N_pos:0<N) {s:ℂ} (s_re_gt:1<s.re):
   ∑' (n:ℕ),1/(n+N+1:ℂ)^s=
   (- N^(1-s))/(1-s)-N^(-s)/2
     +s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)):=by
 have s_ne_zero:s≠0:=fun hs↦by linarith [zero_re ▸ hs ▸ s_re_gt]
 have hs1ne:s≠1:=fun hs↦(lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
 apply tendsto_nhds_unique (X:=ℂ) (Y:=ℕ) (l:=top)
   (f:=fun k↦((k:ℂ)^(1-s)-(N:ℂ)^(1-s))/(1-s)+
     1/2*(1/↑k^s)-1/2*(1/↑N^s)
     +s*∫ (x:ℝ) in (N:ℝ)..k,(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)))
   (b:=(- N^(1-s))/(1-s)-N^(-s)/2
     +s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)))
 · apply Filter.Tendsto.congr'
     (f₁:=fun (k:ℕ)↦∑ n∈Finset.Ioc N k,1/(n:ℂ)^s) (l₁:=top)
   · apply evTop.mpr
     use N+1
     intro k hk
     exact zz16 (a:=N) (b:=k) hs1ne s_ne_zero ⟨N_pos,hk⟩
   · exact ZetaSum_aux3 s_re_gt
 · apply (Tendsto.sub ?_ ?_).add (cstMul _ ?_)
   · rw [(by ring:-↑N^(1-s)/(1-s)=(0-↑N^(1-s))/(1-s)+0)]
     apply cpow_lim s_re_gt |>.sub_const _ |>.div_const _ |>.add
     simp_rw [mul_comm_div,oneMul,oneDiv,(by congr;ring:𝓝 (0:ℂ)=𝓝 ((0:ℂ)/2))]
     apply Tendsto.div_const <| cpow_inv_lim posR
   · simp_rw [mul_comm_div,oneMul,oneDiv,cpow_neg];exact tendsto_const_nhds
   · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a:=N)
       (b:=(fun (n:ℕ)↦(n:ℝ)))
       (zz14 N_pos <| by positivity) tendstoNatTopTop
lemma zzcj (N:ℕ) (Npos:1≤N) {σ t:ℝ} (σpos:0<σ):
   ‖∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^((σ+t*I)+1)‖
   ≤N^(-σ)/σ:=by
 apply leTrans (by apply norm_integral_le_integral_norm)
 apply le_of_tendsto (x:=top (α:=ℝ)) (f:=fun (t:ℝ)↦∫ (x:ℝ) in N..t,
   ‖(⌊x⌋+1/2-x)/(x:ℂ)^(σ+t*I+1)‖) ?_ ?_
 · apply intervalIntegral_tendsto_integral_Ioi (μ:=volume) (l:=top) (b:=id)
     (f:=fun (x:ℝ)↦‖(⌊x⌋+1/2-x)/(x:ℂ)^(σ+t*I+1)‖) N ?_ ?_ |>.congr' ?_
   · filter_upwards [memTop ((N:ℝ))]
     intro u hu
     simp only [id_eq,intLe hu,norm_div]
     apply setIntCongr (by simp)
     intro x hx;beta_reduce
     iterate 2 (rw [normCpowEqRpRePos (by linarith [hx.1])])
     simp
   · apply IntegrableOn.integrable ?_ |>.norm
     convert! zz14 (s:=σ+t*I) Npos (by simp [σpos]) using 1
     simp_rw [divEqMulInv,cpow_neg]
   · exact fun ⦃_⦄ a↦a
 · filter_upwards [memTop (N+1:ℝ)] with t ht
   have:(N^(-σ)-t^(-σ))/σ≤N^(-σ)/σ:=
     div_le_div_iff_of_pos_right σpos |>.mpr (by simp [rpowNN arith])
   apply leTrans ?_ this
   convert! zzck (a:=N) (b:=t) posR arith ?_ <;> simp [σpos]
lemma zzad (N:ℕ) (Npos:1≤N) {σ t:ℝ} (hσ:σ∈Ioc 0 2) (ht:2≤|t|):
   ‖(σ+t*I)*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^((σ+t*I)+1)‖
   ≤2*|t| *N^(-σ)/σ:=by
 rw [norm_mul,mul_div_assoc]
 rw [Set.mem_Ioc] at hσ
 apply mulLeMul ?_ (zzcj N Npos hσ.1) (norm_nonneg _) posR
 refine leTrans (by apply norm_add_le) ?_
 simp only [Complex.norm_of_nonneg hσ.1.le,Complex.norm_mul,normReal,normEqAbs,norm_I,
   mulOne]
 linarith [hσ.2]
lemma isOpen_aux:IsOpen {z:ℂ | z≠1∧0<z.re}:=by
 refine IsOpen.inter isOpen_ne ?_
 exact isOpen_lt (g:=fun (z:ℂ)↦z.re) (by continuity) (by continuity)
lemma zz65 {r:ℝ} (rneg:r<0) {N:ℕ} (Npos:0<N):
   IntegrableOn (fun (x:ℝ)↦‖x^(r-1)‖*‖ln x‖) <| Ioi N:=by
 apply monoSet (hst:=Set.Ioi_subset_Ici <| le_refl (N:ℝ))
 apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g:=fun x↦x^(r/2-1))
 · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
   · apply rp (by fun_prop) (by fun_prop)
     intro x hx;left;contrapose! Npos with h;exact_mod_cast h ▸ mem_Ici.mp hx
   · apply contId.continuousOn.log ?_ |>.abs
     intro x hx;simp only [id_eq];contrapose! Npos with h;exact_mod_cast h ▸ mem_Ici.mp hx
 · have:=isLittleO_log_rpow_atTop (r:=-r/2) arith |>.isBigO
   rw [Asymptotics.isBigO_iff_eventually,evTop] at this
   obtain ⟨C,hC⟩:=this
   have hh:=hC C (by simp)
   rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
   have:=evTop.mp hh
   obtain ⟨x0,hx₀⟩:=this
   filter_upwards [hh,memTop x0,memTop 1]
   intro x hx x_gt x_pos
   use C
   intro y hy
   simp only [norm_mul,normEqAbs,_root_.abs_abs]
   simp only [normEqAbs] at hx
   have y_pos:0<y:=arith
   have:y^(r/2-1)=y^(r-1)*y^(-r/2):=by
     rw [← rpAdd y_pos];ring_nf
   rw [this,abs_mul]
   have y_gt:y≥x0:=arith
   have:=hx₀ y y_gt
   simp only [normEqAbs] at this
   rw [← mulAssoc,mulComm C,mulAssoc]
   exact mulMonoL (hbc:=this) (a:=|y^(r-1)|) (ha:=by simp)
 · have:=integrableOn_Ioi_rpow_iff (s:=r/2-1) (t:=N) (by simp [Npos]) |>.mpr
     (by linarith [rneg])
   exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
lemma zz6d {N:ℕ} (Npos:0<N) {s:ℂ} (s_re_gt:0<s.re):
   IntegrableOn (fun (x:ℝ)↦(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1))*(-ln x)) (Ioi N)
   volume:=by
 simp_rw [mulAssoc]
 obtain ⟨c,hc⟩:=zz9q
 apply bddMul (c:=c) ?_ ?_ ?_
 · simp only [neg_add_rev,mul_neg,add_comm,← sub_eq_add_neg]
   apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
   · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
     · intro x hx
       apply ContinuousWithinAt.cpow ?_ contConst.continuousWithinAt ?_
       · exact RCLike.continuous_ofReal.continuousWithinAt
       · simp only [ofReal_mem_slitPlane];linarith [mem_Ioi.mp hx]
     · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
       refine contId.continuousOn.log ?_
       intro x hx;simp only [id_eq];linarith [mem_Ioi.mp hx]
   · simp only [norm_mul,normReal]
     have:=zz65 (r:=-s.re) arith Npos
     apply IntegrableOn.congr_fun this ?_ (by simp)
     intro x hx
     simp only [mul_eq_mul_right_iff,norm_eq_zero,Real.log_eq_zero]
     left
     have xpos:0<x:=by linarith [mem_Ioi.mp hx]
     simp [normCpowEqRpRePos xpos,Real.abs_rpow_of_nonneg xpos.le,
       abs_eq_self.mpr xpos.le]
 · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
   exact Measurable.comp (fun _ _↦trivial) Int.measurable_floor
 · apply aeAll
   convert hc with _ x;simp only [← normReal];simp
lemma zz7m {N:ℕ} (Npos:0<N) {s:ℂ} (hs:s∈{s | 0<s.re}):
 DerivAt (fun z↦∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-z-1))
   (∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(- s-1)*(- ln x)) s:=by
 simp only [memPred] at hs
 set f:ℝ→ℂ:=fun x↦(⌊x⌋:ℂ)+1/2-x
 set F:ℂ→ℝ→ℂ:=fun s x↦(x:ℂ)^(- s-1)*f x
 set F':ℂ→ℝ→ℂ:=fun s x↦(x:ℂ)^(- s-1)*(- ln x)*f x
 set ε:=s.re/2
 have hε0:0<ε:=by aesop
 set bound:ℝ→ℝ:=fun x↦|x^(- s.re/2-1)| *|ln x|
 let μ:Measure ℝ:=volume.restrict (Ioi (N:ℝ))
 have hF_meas:∀ᶠ (z:ℂ) in 𝓝 s,AEStronglyMeasurable (F z) μ:=by
   have:{z:ℂ | 0<z.re}∈𝓝 s:=by
     rw [mem_nhds_iff]
     refine ⟨{z | 0<z.re},fun ⦃a⦄ a↦a,isOpen_lt contConst Complex.continuous_re,hs⟩
   filter_upwards [this] with z hz
   convert! zz14 Npos hz |>.aestronglyMeasurable using 1
   simp only [F,f];ext x;ring_nf
 have hF_int:Intg (F s) μ:=by
   convert! zz14 Npos hs |>.integrable using 1
   simp only [F,f];ext x;ring_nf
 have hF'_meas:AEStronglyMeasurable (F' s) μ:=by
   convert! zz6d Npos hs |>.aestronglyMeasurable using 1
   simp only [F',f];ext x;ring_nf
 have IoiSubIoi1:(Ioi (N:ℝ))⊆{x | 1<x}:=
     fun x hx↦ltLeLt (by simp only [Nat.one_le_cast];omega) <| mem_Ioi.mp hx
 have measSetIoi1:MeasurableSet {x:ℝ | 1<x}:=(isOpen_lt' 1).measurableSet
 have h_bound1:
   ∀ᵐ (x:ℝ) ∂volume.restrict {x | 1<x},∀ z∈Metric.ball s ε,‖F' z x‖≤bound x:=by
   filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
   intro z hz
   simp only [F',f,bound]
   calc _=‖(x:ℂ)^(-z-1)‖*‖-(ln x)‖*‖(⌊x⌋+1/2-x)‖:=by
           simp only [mul_neg,oneDiv,negMul,norm_neg,norm_mul,normReal,normEqAbs,
             ← (by simp:(((⌊x⌋+2⁻¹-x):ℝ):ℂ)=(⌊x⌋:ℂ)+2⁻¹-↑x),
             normReal]
        _=‖x^(-z.re-1)‖*‖-(ln x)‖*‖(⌊x⌋+1/2-x)‖:=?_
        _=|x^(-z.re-1)| *|(ln x)| *|(⌊x⌋+1/2-x)|:=by simp
        _≤_:=?_
   · congr! 2
     simp only [normEqAbs,normCpowEqRpRePos arith,
       sub_re,neg_re,one_re]
     apply abs_eq_self.mpr ?_ |>.symm
     positivity
   · rw [mulComm,← mulAssoc]
     apply mulMonoR ?_ <| abs_nonneg _
     simp only [Metric.mem_ball,ε,distEq] at hz
     apply leTrans (b:=1*|x^(-z.re-1)|)
     · apply mulMonoR (leTrans (zz1e _) numR) <| abs_nonneg _
     · simp_rw [oneMul,Real.abs_rpow_of_nonneg (by linarith:0≤x)]
       apply rpowExpLe <| le_abs.mpr (by left;exact hx.le)
       have:=abs_le.mp <| leTrans (abs_re_le_norm (z-s)) hz.le
       simp only [sub_re,neg_le_sub_iff_le_add,tsub_le_iff_right] at this
       linarith [this.1]
 have h_bound:∀ᵐ x ∂μ,∀ z∈Metric.ball s ε,‖F' z x‖≤bound x:=by
   apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
   exact h_bound1
 have bound_integrable:Intg bound μ:=by
   simp only [bound]
   convert! zz65 (r:=-s.re/2) arith Npos using 0
 have h_diff:∀ᵐ x ∂μ,∀ z∈Metric.ball s ε,DerivAt (fun w↦F w x) (F' z x) z:=by
   simp only [F,F',f]
   apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
   filter_upwards [h_bound1,self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
   intro z hz
   convert! HasDerivAt.mul_const (c:=fun (w:ℂ)↦(x:ℂ)^(-w-1))
     (c':=(x:ℂ)^(-z-1)*-ln x) (d:=(⌊x⌋:ℝ)+1/2-x) ?_ using 1
   convert! HasDerivAt.comp (h:=fun w↦-w-1) (h':=-1) (h₂:=fun w↦x^w)
     (h₂':=x^(-z-1)*ln x) (x:=z) ?_ ?_ using 0
   · simp only [mul_neg,mulOne];congr! 2
   · convert! HasDerivAt.const_cpow (c:=(x:ℂ)) (f:=fun w↦w) (f':=1) (x:=-z-1)
       (hasDerivAt_id _) ?_ using 1
     · simp only [mulOne,mul_eq_mul_left_iff,cpow_eq_zero_iff,ofReal_eq_zero,ne_eq]
       left
       rw [Complex.ofReal_log]
       linarith
     · right
       intro h
       simp only [Metric.mem_ball,ε,distEq,
         neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
       have:=(abs_le.mp <| leTrans (abs_re_le_norm (-1-s)) hz.le).1
       simp only [sub_re,neg_re,one_re,neg_le_sub_iff_le_add,le_neg_add_iff_add_le] at this
       linarith
   · apply hasDerivAt_id _ |>.neg |>.sub_const
 convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (x₀:=s)
   (s:=Metric.ball s ε) (bound:=bound) (μ:=μ) (Metric.ball_mem_nhds s hε0)
   hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
 · ext a;simp only [oneDiv,F,f];ring_nf
 · simp only [oneDiv,mul_neg,negMul,neg_inj,F',f];ring_nf
def ζ₀' (N:ℕ) (s:ℂ):ℂ:=
   ∑ n∈Finset.range (N+1),-1/(n:ℂ)^s*ln n+
   (-N^(1-s)/(1-s)^2+ln N*N^(1-s)/(1-s))+
   ln N*N^(-s)/2+
   (1*(∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(- s-1))+
   s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(- s-1)*(- ln x))
lemma zz5g {N:ℕ} (Npos:0<N) (s:ℂ):
   DerivAt (fun x:ℂ↦-(N:ℂ)^(-x)/2) (-((- ln N)*(N:ℂ)^(-s))/2) s:=by
 convert! hasDerivAt_neg' s |>.const_cpow (c:=N) (by aesop) |>.neg |>.div_const _ using 1
 simp [mulComm]
lemma zz62 (N:ℕ) {z:ℂ} (z_ne_zero:z≠0):
   DerivAt (fun z↦-(N:ℂ)^z/z)
     (((N:ℂ)^z/z^2)-(ln N*N^z/z)) z:=by
 simp_rw [divEqMulInv]
 convert! HasDerivAt.mul (c:=fun z↦-(N:ℂ)^z) (d:=fun z↦z⁻¹)
   (c':=-(N:ℂ)^z*ln N)
   (d':=-(z^2)⁻¹) ?_ ?_ using 1
 · simp only [natCast_log,negMul,mul_neg,neg_neg]
   ring_nf
 · simp only [natCast_log,negMul]
   apply HasDerivAt.neg
   convert! HasDerivAt.const_cpow (c:=(N:ℂ)) (f:=id) (f':=1) (x:=z) (hasDerivAt_id z)
     (by simp [z_ne_zero]) using 1
   simp only [id_eq,mulOne]
 · exact hasDerivAt_inv z_ne_zero
lemma zz81 {N:ℕ} (Npos:0<N) {s:ℂ} (reS_pos:0<s.re) (hs1ne:s≠1):
   DerivAt (zeta0 N) (ζ₀' N s) s:=by
 unfold zeta0 ζ₀'
 apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
 · intro n _
   convert! hasDerivAt_neg' s |>.const_cpow (c:=n) (by aesop) using 1
   all_goals (ring_nf;simp [cpow_neg])
 · convert! HasDerivAt.comp (h₂:=fun z↦-(N:ℂ)^z/z) (h:=fun z↦1-z) (h':=-1)
     (h₂':=((N:ℂ)^(1-s)/(1-s)^2-ln (N:ℝ)*(N:ℂ)^(1-s)/(1-s)))
     (x:=s) ?_ ?_ using 1
   · ring_nf
   · exact zz62 N (by rw [sub_ne_zero];exact hs1ne.symm)
   · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1;simp
 · convert! zz5g Npos s using 1;simp only [natCast_log,negMul,neg_neg]
 · simp_rw [zz0x,neg_add,← sub_eq_add_neg]
   convert! hasDerivAt_id s |>.mul <| zz7m Npos reS_pos using 1
lemma HoloOn_zeta0 {N:ℕ} (N_pos:0<N):
   HoloOn (zeta0 N) {s:ℂ | s≠1∧0<s.re}:=
 fun _ ⟨hs₁,hs₂⟩↦(zz81 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma HoloOn_zeta:
   HoloOn zeta {s:ℂ | s≠1}:=by
 intro z hz
 simp only [memPred] at hz
 exact (diffAtRiemannZeta hz).differentiableWithinAt
lemma Zeta0EqZeta {N:ℕ} (N_pos:0<N) {s:ℂ} (reS_pos:0<s.re) (hs1ne:s≠1):
   zeta0 N s=zeta s:=by
 let f:=zeta
 let g:=zeta0 N
 let U:={z:ℂ | z≠1∧0<z.re}
 have f_an:AnalyticOnNhd ℂ f U:=by
   apply (HoloOn_zeta.analyticOnNhd isOpen_ne).mono
   simp only [ne_eq,ofPred_subset_ofPred,and_imp,U]
   exact fun a ha _↦ha
 have g_an:AnalyticOnNhd ℂ g U:=(HoloOn_zeta0 N_pos).analyticOnNhd isOpen_aux
 have preconU:IsPreconnected U:=by
   have e:U={z:ℂ | 1<z.re}∪{z | 0<z.re}∩{z | 0<z.im}∪{z | 0<z.re}∩{z | z.im<0}
       ∪{z | 0<z.re}∩{z | z.re<1}:=by
     ext z
     simp only [U,mem_union,mem_inter_iff,memPred,ne_eq,extIff,one_re,one_im]
     constructor
     · rintro ⟨h1,h2⟩
       rcases lt_trichotomy z.re 1 with h | h | h
       · exact Or.inr ⟨h2,h⟩
       · rcases lt_trichotomy z.im 0 with h' | h' | h'
         · exact Or.inl (Or.inr ⟨h2,h'⟩)
         · exact absurd ⟨h,h'⟩ h1
         · exact Or.inl (Or.inl (Or.inr ⟨h2,h'⟩))
       · exact Or.inl (Or.inl (Or.inl h))
     · rintro (((h | h) | h) | h)
       · exact ⟨fun e↦by linarith [e.1],arith⟩
       · exact ⟨fun e↦by linarith [e.2,h.2],h.1⟩
       · exact ⟨fun e↦by linarith [e.2,h.2],h.1⟩
       · exact ⟨fun e↦by linarith [e.1,h.2],h.1⟩
   rw [e]
   exact (((convex_halfSpace_re_gt 1).isPreconnected.union (2+I) numR numR
     ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected).union (2-I)
     numR numR ((convex_halfSpace_re_gt 0).inter
     (convex_halfSpace_im_lt 0)).isPreconnected).union (1/2+I) numR numR
     ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
 have h2:(2:ℂ)∈U:=by simp [U]
 have s_mem:s∈U:=by simp [U,reS_pos,hs1ne]
 convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
 have u_mem:{z:ℂ | 1<z.re}∈𝓝 (2:ℂ):=by
   apply mem_nhds_iff.mpr
   use {z:ℂ | 1<z.re}
   simp only [ofPred_subset_ofPred,imp_self,forall_const,memPred,re_ofNat,
     Nat.one_lt_ofNat,and_true,true_and]
   exact isOpen_lt (by continuity) (by continuity)
 filter_upwards [u_mem]
 intro z hz
 simp only [f,g,zeta_eq_tsum_one_div_nat_cpow hz,zeta0_apply]
 nth_rewrite 2 [neg_div]
 rw [← sub_eq_add_neg,← ZetaSum_aux2 N_pos hz,
   ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N+1)]
 norm_cast
lemma zz7o {N:ℕ} (N_pos:0<N) {s:ℂ} (reS_pos:0<s.re)
   (hs1ne:s≠1):
   deriv (zeta0 N) s=deriv zeta s:=by
 let U:={z:ℂ | z≠1∧0<z.re}
 have {x:ℂ} (hx:x∈U):zeta0 N x=zeta x:=by
   simp only [memPred,U] at hx;exact Zeta0EqZeta (N:=N) N_pos hx.2 hx.1
 refine deriv_eqOn isOpen_aux ?_ (by simp [hs1ne,reS_pos])
 intro x hx
 have hζ:=HoloOn_zeta.mono (by aesop)|>.hasDerivAt (s:=U) <|
   isOpen_aux.mem_nhds hx
 exact hζ.hasDerivWithinAt.congr (fun y hy↦this hy) (this hx)
lemma le_trans₄ {α:Type*} [Preorder α] {a b c d:α}:a≤b→b≤c→c≤d→a≤d:=
 fun hab hbc hcd↦leTrans (leTrans hab hbc) hcd
lemma lt_trans₄ {α:Type*} [Preorder α] {a b c d:α}:a<b→b<c→c<d→a<d:=
 fun hab hbc hcd↦lt_trans (lt_trans hab hbc) hcd
lemma norm_add₅_le {E:Type*} [SeminormedAddGroup E] (a:E) (b:E) (c:E) (d:E) (e:E):
   ‖a+b+c+d+e‖≤‖a‖+‖b‖+‖c‖+‖d‖+‖e‖:=by
 apply leTrans <| norm_add_le (a+b+c+d) e
 simp only [add_le_add_iff_right];apply norm_add₄_le
lemma norm_add₆_le {E:Type*} [SeminormedAddGroup E] (a:E) (b:E) (c:E) (d:E) (e:E)
   (f:E):
   ‖a+b+c+d+e+f‖≤‖a‖+‖b‖+‖c‖+‖d‖+‖e‖+‖f‖:=by
 apply leTrans <| norm_add_le (a+b+c+d+e) f
 simp only [add_le_add_iff_right];apply norm_add₅_le
lemma zzac {n:ℕ} {t A σ:ℝ} (Apos:0<A) (σpos:0<σ) (hnt:n≤|t|)
   (σ_ge:(1:ℝ)-A/ln |t|≤σ):
   ‖(n:ℂ)^(-(σ+t*I))‖≤(n:ℝ)⁻¹*expR A:=by
 set s:=σ+t*I
 by_cases n0:n=0
 · simp_rw [n0,CharP.cast_eq_zero,inv_zero,zero_mul]
   rw [Complex.zero_cpow ?_]
   · simp
   · exact fun h↦σpos.ne' <| zero_eq_neg.mp <| zero_re ▸ h ▸ (by simp [s])
 have n_gt_0:0<n:=Nat.pos_of_ne_zero n0
 have n_gt_0':(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr n_gt_0
 have n_ge_1:1≤(n:ℝ):=Nat.one_le_cast.mpr <| Nat.succ_le_of_lt n_gt_0
 calc
   _=|((n:ℝ)^(-σ))|:=?_
   _≤expR (ln n*-σ):=Real.abs_rpow_le_exp_log_mul (n:ℝ) (-σ)
   _≤expR (ln n*-(1-A/ln t)):=?_
   _≤expR (- ln n+A):=Real.exp_le_exp_of_le ?_
   _≤_:=by rw [expAdd,Real.exp_neg,expLog n_gt_0']
 · have:‖(n:ℂ)^(-s)‖=n^(-s.re):=normCpowEqRpRePos n_gt_0' (-s)
   rw [this,abs_eq_self.mpr <| rpowNN n_gt_0'.le _];simp [s]
 · apply Real.exp_le_exp_of_le <| mulMonoL _ <| logNN n_ge_1
   rw [neg_sub,neg_le_sub_iff_le_add,add_comm,← Real.log_abs];linarith
 · simp only [neg_sub,le_neg_add_iff_add_le]
   ring_nf
   conv=> rw [mulComm,← mulAssoc,← Real.log_abs];rhs;rw [← oneMul A]
   gcongr
   by_cases ht1:|t|=1
   · simp [ht1]
   apply (inv_mul_le_iff₀ ?_).mpr
   · convert! logMono n_gt_0' hnt using 1;rw [mulOne]
   · exact logPos <| lt_of_le_of_ne (leTrans n_ge_1 hnt) <| fun t↦ht1 (t.symm)
lemma logt_gt_one {t:ℝ} (t_ge:3≤t):1<ln t:=
 (Real.lt_log_iff_exp_lt arith).mpr (by linarith [Real.exp_one_lt_d9])
lemma zz1p {A σ t:ℝ} (hA:A∈Ioc 0 (1/2)) (t_gt:3< |t|)
   (σ_ge:1-A/ln |t|≤σ):
   let N:=⌊|t|⌋₊;
   0<N∧N≤|t|∧1<ln |t|∧1-A<σ∧0<σ∧σ+t*I≠1:=by
 intro N
 have Npos:0<N:=Nat.floor_pos.mpr arith
 have hNt:N≤|t|:=floorLe <| abs_nonneg _
 have logt_gt:=logt_gt_one t_gt.le
 have σ_gt:1-A<σ:=by
   apply ltLtLe ((sub_lt_sub_iff_left (a:=1)).mpr ?_) σ_ge
   exact (div_lt_iff₀ arith).mpr <| lt_mul_right hA.1 logt_gt
 refine ⟨Npos,hNt,logt_gt,σ_gt,by linarith [hA.2],?_⟩
 contrapose! t_gt
 simp only [extIff,add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
   sub_self,addZero,one_re,add_im,mul_im,zero_add,one_im] at t_gt
 norm_num [t_gt.2]
lemma zz2u {A σ t:ℝ} (t_ge:3< |t|) (σ_ge:1-A/ln |t|≤σ):
     |t|^(1-σ)≤expR A:=by
 have:|t|^(1-σ)≤|t|^(A/ln |t|):=
   rpowExpLe arith arith
 apply leTrans this ?_
 conv=> lhs;lhs;rw [← expLog (by linarith:0< |t|)]
 rw [divEqMulInv,rpMul posR,← Real.exp_mul,← Real.exp_mul,mulComm,
   ← mulAssoc,inv_mul_cancel₀,oneMul]
 apply Real.log_ne_zero.mpr;split_ands <;> linarith
lemma zzbg (N:ℕ) (Npos:0<N):
   ∑ x∈Finset.Ico 0 N,((x:ℝ))⁻¹=∑ x∈Finset.Ico 1 N,((x:ℝ))⁻¹:=by
 have:Finset.Ico 1 N⊆Finset.Ico 0 N:=by
   intro x hx
   simp only [memIco,Nat.Ico_zero_eq_range,memRange] at hx ⊢
   exact hx.2
 rw [← Finset.sum_sdiff (s₁:=Finset.Ico 1 N) (s₂:=Finset.Ico 0 N) this]
 have:Finset.Ico 0 N \ Finset.Ico 1 N=Finset.range 1:=by
   ext a
   simp only [Nat.Ico_zero_eq_range,memSdiff,memRange,memIco,not_and,
     not_lt,Finset.range_one,Finset.mem_singleton]
   exact ⟨fun _↦by omega,fun ha↦⟨by simp [ha,Npos],natAr⟩⟩
 rw [this];simp
lemma zzcm {A C σ t:ℝ} (hA:A∈Ioc 0 (1/2))
   (σ_ge:1-A/ln |t|≤σ) (t_gt:3< |t|) (hC:2≤C):let N:=⌊|t|⌋₊;
   ‖∑ n∈Finset.range (N+1),(n:ℂ)^(-(σ+t*I))‖≤
     expR A*C*ln |t|:=by
 intro N
 obtain ⟨Npos,hNt,_,_,σPos,_⟩:=zz1p hA t_gt σ_ge
 have logt_gt:=logt_gt_one t_gt.le
 have (n:ℕ) (hn:n∈Finset.range (N+1)):=zzac (n:=n) hA.1 σPos ?_ σ_ge
 · replace:=norm_sum_le_of_le (Finset.range (N+1)) this
   rw [← Finset.sum_mul,mulComm _ (expR A)] at this
   rw [mulAssoc]
   apply leTrans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
   have:1+ln (N:ℝ)≤C*ln |t|:=by
     by_cases hN:N=1
     · simp only [hN,castOne,Real.log_one,addZero]
       have:2*1≤C*ln |t|:=mulLeMul hC logt_gt.le arith arith
       linarith
     · rw [(by ring:C*Real.log |t|=Real.log |t|+(C-1)*Real.log |t|),
         ← oneMul <| ln (N:ℝ)]
       apply addLeAdd logt_gt.le
       refine mulLeMul arith ?_ posR arith
       exact logMono posR hNt
   refine leTrans ?_ this
   convert! harmonic_eq_sum_Icc ▸ harmonic_le_one_add_log N
   · simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Finset.range_eq_Ico]
     rw [zzbg (N+1) arith];congr! 1
 · simp only [memRange] at hn
   linarith [(by exact_mod_cast (by omega:n≤N):(n:ℝ)≤N)]
lemma Nat.self_div_floor_bound {t:ℝ} (t_ge:1≤|t|):let N:=⌊|t|⌋₊;
   (|t|/N)∈Icc 1 2:=by
 intro N
 have Npos:0<N:=Nat.floor_pos.mpr arith
 have hNt:N≤|t|:=floorLe <| abs_nonneg _
 constructor
 · apply leDiv (by simp [Npos]) |>.mpr;simp [hNt]
 · apply divLe posR |>.mpr
   suffices |t|<N+1 by linarith [(by exact_mod_cast natAr:1≤(N:ℝ))]
   apply Nat.lt_floor_add_one
lemma zzcl {σ t:ℝ} (t_ge:3< |t|) (σ_le:σ≤2):(|t|/⌊|t|⌋₊)^σ≤4:=by
 obtain ⟨h₁,h₂⟩:=Nat.self_div_floor_bound arith
 calc _≤((|t|/↑⌊|t|⌋₊)^(2:ℝ)):=by gcongr
      _≤(2:ℝ)^(2:ℝ):=by gcongr
      _=4:=numR
lemma zz2t {σ t:ℝ} (t_ge:3< |t|) (hσ:σ∈Ioc (1/2) 2)
   (neOne:σ+t*I≠1) (Npos:0<⌊|t|⌋₊) (hNt:⌊|t|⌋₊≤|t|):
   ⌊|t|⌋₊^(1-σ)/‖1-(σ+t*I)‖≤|t|^(1-σ)*2∧
   ⌊|t|⌋₊^(-σ)/2≤|t|^(1-σ)∧⌊|t|⌋₊^(-σ)/σ≤8*|t|^(-σ):=by
 have bnd:=zzcl t_ge hσ.2
 have bnd':(|t|/⌊|t|⌋₊)^σ≤2*|t|:=arith
 split_ands
 · apply (divLe <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm).mpr
   conv=> rw [mulAssoc];rhs;rw [mulComm]
   apply (divLe <| rpowPos arith _).mp
   rw [zz5z posR posR,neg_sub]
   refine le_trans₄ ?_ bnd' ?_
   · exact rpowExpLe (one_le_div posR |>.mpr hNt) (by simp)
   · apply (mul_le_mul_iff_right₀ numR).mpr;simpa using abs_im_le_norm (1-(σ+t*I))
 · apply divLe numR |>.mpr
   rw [Real.rpow_sub arith,rpOne,div_mul_eq_mul_div,mulComm]
   apply divLe posR |>.mp
   convert! bnd' using 1
   rw [← rpNeg arith,zz0y posR posR]
 · apply divLe (by linarith [hσ.1]) |>.mpr
   rw [mulAssoc,mulComm,mulAssoc]
   apply div_le_iff₀' posR |>.mp
   apply leTrans ?_ (by linarith [hσ.1]:4≤σ*8)
   convert! bnd using 1;exact zz0y posR posR
lemma ZetaUpperBnd' {A σ t:ℝ} (hA:A∈Ioc 0 (1/2)) (t_gt:3< |t|)
   (hσ:σ∈Icc (1-A/ln |t|) 2):
   let C:=expR A*(5+8*2);
   let N:=⌊|t|⌋₊;
   let s:=σ+t*I;
   ‖∑ n∈Finset.range (N+1),1/(n:ℂ)^s‖+‖(N:ℂ)^(1-s)/(1-s)‖
   +‖(N:ℂ)^(-s)/2‖
   +‖s*∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)‖
   ≤C*ln |t|:=by
 intros C N s
 obtain ⟨Npos,hNt,logt_gt,σ_gt,σPos,neOne⟩:=zz1p hA t_gt hσ.1
 replace σ_gt:1/2<σ:=by linarith [hA.2]
 calc
   _≤expR A*2*ln |t|+‖N^(1-s)/(1-s)‖+‖(N:ℂ)^(-s)/2‖+
     ‖s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)‖:=?_
   _≤expR A*2*ln |t|+‖N^(1-s)/(1-s)‖+‖(N:ℂ)^(-s)/2‖+
     2*|t| *N^(-σ)/σ:=?_
   _=expR A*2*ln |t|+N^(1-σ)/‖(1-s)‖+N^(-σ)/2+
     2*|t| *N^(-σ)/σ:=?_
   _≤expR A*2*ln |t|+|t|^(1-σ)*2+
       |t|^(1-σ)+2*|t| *(8*|t|^(-σ)):=?_
   _=expR A*2*ln |t|+(3+8*2)*|t|^(1-σ):=?_
   _≤expR A*2*ln |t|+(3+8*2)*expR A*1:=?_
   _≤expR A*2*ln |t|+(3+8*2)*expR A*ln |t|:=?_
   _=_:=ringR
 · simp only [add_le_add_iff_right,zz5s]
   convert zzcm (C:=2) hA hσ.1 t_gt leRfl using 1
 · simp only [add_le_add_iff_left];exact zzad N arith ⟨σPos,hσ.2⟩ arith
 · simp only [norm_div,RCLike.norm_ofNat,s]
   congr <;> (convert norm_natCast_cpow_of_pos Npos _;simp)
 · have ⟨h₁,h₂,h₃⟩:=zz2t t_gt ⟨σ_gt,hσ.2⟩ neOne Npos hNt
   gcongr
   rw [mul_div_assoc]
   gcongr
 · ring_nf;conv=> lhs;rhs;lhs;rw [mulComm |t|]
   rw [← Real.rpow_add_one posR];ring_nf
 · simp only [Real.log_abs,add_le_add_iff_left,mulOne]
   exact mul_le_mul_iff_right₀ posR |>.mpr <| zz2u t_gt hσ.1
 · simp only [add_le_add_iff_left]
   apply mul_le_mul_iff_right₀ (by norm_num [expPos]) |>.mpr <| logt_gt.le
lemma zzab:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (C:ℝ) (_:0<C),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Icc (1-A/ln |t|) 2),‖zeta (σ+t*I)‖≤C*ln |t|:=by
 let A:=(1/2:ℝ)
 let C:=expR A*(5+8*2)
 refine ⟨A,⟨numR,numR⟩,C,posR,?_⟩
 intro σ t t_gt ⟨σ_ge,σ_le⟩
 obtain ⟨Npos,_,_,_,σPos,neOne⟩:=zz1p ⟨numR,numR⟩ t_gt σ_ge
 rw [← Zeta0EqZeta Npos (by simp [σPos]) neOne]
 apply leTrans (by apply norm_add₄_le) ?_
 convert! ZetaUpperBnd' ⟨numR,leRfl⟩ t_gt ⟨σ_ge,σ_le⟩ using 1;simp
lemma zz1a (n:ℕ):‖(n:ℂ).log‖=(n:ℝ).log:=by
 have:=Complex.ofReal_log (x:=(n:ℝ)) (castNn n)
 rw [(by simp:((n:ℝ):ℂ)=(n:ℂ))] at this
 rw [← this,Complex.norm_of_nonneg]
 exact Real.log_natCast_nonneg n
lemma Finset.Icc0_eq (N:ℕ):Finset.Icc 0 N={0}∪Finset.Icc 1 N:=by
 refine Finset.ext_iff.mpr ?_
 intro a
 cases a
 · simp only [memIcc,le_refl,zero_le,and_self,Finset.mem_union,Finset.mem_singleton,
   nonpos_iff_eq_zero,one_ne_zero,and_true,or_false]
 · simp only [memIcc,le_add_iff_nonneg_left,zero_le,true_and,Finset.mem_union,
   Finset.mem_singleton,add_eq_zero,one_ne_zero,and_false,false_or]
lemma zz5x (N:ℕ):
   ∑ i∈Finset.Icc 0 N,(i:ℝ)⁻¹=∑ i∈Finset.Icc 1 N,(i:ℝ)⁻¹:=by
 rw [Finset.Icc0_eq,Finset.sum_union]
 · simp only [Finset.sum_singleton,CharP.cast_eq_zero,inv_zero,zero_add]
 · simp only [Finset.disjoint_singleton_left,memIcc,nonpos_iff_eq_zero,one_ne_zero,
   zero_le,and_true,not_false_eq_true]
lemma zz89 (N:ℕ):∑ i∈Finset.Icc 0 N,(i:ℝ)⁻¹=(harmonic N:ℝ):=by
 rw [zz5x,harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
lemma zz9h {A C σ t:ℝ} (hA:A∈Ioc 0 (1/2))
   (σ_ge:1-A/ln |t|≤σ) (t_gt:3< |t|) (hC:2≤C):let N:=⌊|t|⌋₊;
   ‖∑ n∈Finset.range (N+1),-1/(n:ℂ)^(σ+t*I)*(ln n)‖
     ≤expR A*C*(ln |t|)^2:=by
 intro N
 obtain ⟨Npos,hNt,_,_,σPos,_⟩:=zz1p hA t_gt σ_ge
 have logt_gt:=logt_gt_one t_gt.le
 have logN_pos:0≤ln N:=logNN (by norm_cast)
 have fact0 {n:ℕ} (hn:n≤N):n≤|t|:=by linarith [(by exact_mod_cast hn:(n:ℝ)≤N)]
 have fact1 {n:ℕ} (hn:n≤N):
   ‖(n:ℂ)^(-(σ+t*I))‖≤(n:ℝ)⁻¹*A.exp:=zzac hA.1 σPos (fact0 hn) σ_ge
 have fact2 {n:ℕ} (hn:n≤N):ln n≤ln |t|:=by
   cases n
   · simp only [CharP.cast_eq_zero,Real.log_zero];linarith
   · exact logMono (by exact_mod_cast Nat.add_one_pos _) (fact0 hn)
 have fact3 (n:ℕ) (hn:n≤N):
   ‖-1/(n:ℂ)^(σ+t*I)*(ln n)‖≤(n:ℝ)⁻¹*expR A*(ln |t|):=by
   convert! mulLeMul (fact1 hn) (fact2 hn) (Real.log_natCast_nonneg n) posR
   simp only [norm_mul,norm_div,norm_neg,norm_one,oneDiv,natCast_log,← norm_inv,cpow_neg]
   congr;exact zz1a n
 have:=norm_sum_le_of_le (Finset.range (N+1))
   (by simp only [memRange,Nat.lt_succ_iff];exact fact3)
 rw [← Finset.sum_mul,← Finset.sum_mul,mulComm _ A.exp,mulAssoc] at this
 rw [mulAssoc]
 apply leTrans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
 rw [pow_two,← mulAssoc,Finset.range_eq_Ico,← Finset.Icc_eq_Ico,zz89]
 apply leTrans (mulLeMul (h₁:=harmonic_le_one_add_log (n:=N)) (le_refl (ln |t|))
   arith arith)
 apply (mul_le_mul_iff_left₀ arith).mpr
 rw [(by ring:C*Real.log |t|=Real.log |t|+(C-1)*Real.log |t|),
     ← oneMul <| ln (N:ℝ)]
 refine addLeAdd logt_gt.le <| mulLeMul arith ?_ posR arith
 exact logMono posR hNt
lemma zz9g {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   let s:=↑σ+↑t*I;
   0<N→↑N≤|t|→s≠1→
   1/2<σ→‖-↑N^(1-s)/(1-s)^2‖≤A.exp*2*(1/3):=by
 intro N s Npos hNt neOne σ_gt
 dsimp only [s]
 simp_rw [norm_div,norm_neg,norm_pow,norm_natCast_cpow_of_pos Npos _,
   sub_re,one_re,add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,
   mulOne,sub_self,addZero]
 have h:=zz2t t_gt ⟨σ_gt,hσ.2⟩ neOne Npos hNt |>.1
 rw [(by ring_nf:N^(1-σ)/‖1-(↑σ+↑t*I)‖^2=
         N^(1-σ)/‖1-(↑σ+↑t*I)‖*1/‖1-(↑σ+↑t*I)‖)]
 apply mulLeMul ?_ ?_ (inv_nonneg.mpr <| norm_nonneg _) ?_
 · rw [mulOne];exact leTrans h (by gcongr;exact zz2u t_gt hσ.1)
 · rw [inv_eq_one_div,divLe <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm,
       mulComm,← mul_div_assoc,mulOne,leDiv numR,oneMul]
   apply leTrans t_gt.le ?_
   rw [← abs_neg];convert! abs_im_le_norm (1-(σ+t*I));simp
 · exact mulNN (Real.exp_nonneg _) numR
lemma zz9f {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   let s:=↑σ+↑t*I;
   0<N→↑N≤|t|→s≠1→1/2<σ→
   ‖↑(N:ℝ).log*↑N^(1-s)/(1-s)‖≤A.exp*2*|t|.log:=by
 intro N s Npos hNt neOne σ_gt
 rw [norm_div,norm_mul,mul_div_assoc,mulComm]
 apply mulLeMul ?_ ?_ posR posR
 · have h:=zz2t t_gt ⟨σ_gt,hσ.2⟩ neOne Npos hNt |>.1
   convert leTrans h ?_ using 1
   · simp [s,norm_natCast_cpow_of_pos Npos _,N]
   · gcongr;exact zz2u t_gt hσ.1
 · rw [natCast_log,zz1a]
   exact logMono posR hNt
lemma zz9e {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   let s:=↑σ+↑t*I;
   0<N→↑N≤|t|→s≠1→1/2<σ→
   ‖↑(N:ℝ).log*(N:ℂ)^(-s)/2‖≤A.exp*|t|.log:=by
 intro N s Npos hNt neOne σ_gt
 rw [norm_div,norm_mul,mul_div_assoc,mulComm,RCLike.norm_ofNat]
 apply mulLeMul ?_ ?_ posR posR
 · have h:=zz2t t_gt ⟨σ_gt,hσ.2⟩ neOne Npos hNt |>.2.1
   convert leTrans h (zz2u t_gt hσ.1) using 1
   simp [s,norm_natCast_cpow_of_pos Npos _,N]
 · rw [natCast_log,zz1a]
   exact logMono posR hNt
lemma zz9d {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   let s:=↑σ+↑t*I;
   0<N→1/2<σ→
   ‖1*∫ (x:ℝ) in Ioi (N:ℝ),(↑⌊x⌋+1/2-↑x)*(x:ℂ)^(-s-1)‖≤
   1/3*(2*|t| *↑N^(-σ)/σ):=by
 intro N s Npos σ_gt
 have neZero:s≠0:=by
   contrapose! σ_gt
   simp only [extIff,add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
     sub_self,addZero,zero_re,add_im,mul_im,zero_add,zero_im,s] at σ_gt
   linarith
 have:1=1/s*s:=by field_simp
 nth_rewrite 1 [this]
 rw [mulAssoc,norm_mul]
 apply mulLeMul ?_ ?_ posR posR
 · simp only [s,norm_div,norm_one]
   apply one_div_le_one_div (norm_pos_iff.mpr neZero) numR |>.mpr
   apply leTrans t_gt.le ?_
   convert! abs_im_le_norm (σ+t*I);simp
 · have hσ:σ∈Ioc 0 2:=⟨arith,hσ.2⟩
   simp only [s]
   have:=zzad N natAr hσ arith
   simp only [zz0x] at this
   convert! this using 1;congr;funext x;ring_nf
lemma zz9c {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   0<N→↑N≤|t|→↑σ+↑t*I≠1→1/2<σ→
   2*|t| *↑N^(-σ)/σ≤2*(8*A.exp):=by
 intro N Npos hNt neOne σ_gt
 rw [mul_div_assoc,mulAssoc]
 apply mul_le_mul_iff_right₀ numR |>.mpr
 have h:=zz2t t_gt ⟨σ_gt,hσ.2⟩ neOne Npos hNt |>.2.2
 apply leTrans (mul_le_mul_iff_right₀ (a:=|t|) posR |>.mpr h) ?_
 rw [← mulAssoc,mulComm _ 8,mulAssoc]
 gcongr
 convert! zz2u t_gt hσ.1 using 1
 rw [mulComm,← Real.rpow_add_one posR];ring_nf
lemma zz8f {x σ t:ℝ} (hx:1≤x):
   let s:=↑σ+↑t*I;
   ‖(↑⌊x⌋+1/2-↑x)*(x:ℂ)^(-s-1)*-↑x.log‖=|(↑⌊x⌋+1/2-x)| *x^(-σ-1)*x.log:=by
 have xpos:0<x:=ltLtLe numR hx
 have:‖(x.log:ℂ)‖=x.log:=Complex.norm_of_nonneg <| logNN hx
 simp [← normReal,this,normCpowEqRpRePos xpos,← normEqAbs,← ofReal_ofNat,
   ← ofReal_inv,← ofReal_add,← ofReal_sub,← ofReal_intCast,oneDiv]
lemma zz8e {x σ:ℝ} (hx:1≤x):
   |(↑⌊x⌋+1/2-x)| *x^(-σ-1)*x.log≤x^(-σ-1)*x.log:=by
 rw [← oneMul (x^(-σ-1)*ln x),mulAssoc]
 apply mulMonoR _ (by bound)
 exact leTrans (zz1e x) numR
lemma zz8d {x σ:ℝ} (xpos:0<x) (σnz:σ≠0):
   DerivAt (fun t↦-(1/σ^2*t^(-σ)+1/σ*t^(-σ)*ln t))
     (x^(-σ-1)*ln x) x:=by
 have h1:=Real.hasDerivAt_rpow_const (p:=-σ) (Or.inl xpos.ne.symm)
 have h2:=h1.const_mul (1/σ^2)
 have cancel:1/σ^2*σ=1/σ:=by field_simp
 rw [negMul,mul_neg,← mulAssoc,cancel] at h2
 have h3:=Real.hasDerivAt_log xpos.ne.symm
 have h4:=HasDerivAt.mul (h1.const_mul (1/σ)) h3
 have cancel:=rpAdd xpos (-σ) (-1)
 have:-σ+-1=-σ-1:=by rfl
 rw [← Real.rpow_neg_one x,mulAssoc (1/σ) (x^(-σ)),← cancel,this] at h4
 convert! h2.add h4 |>.neg using 1
 field_simp;ring
lemma DerivUpperBnd_aux7_3' {a σ:ℝ} (apos:0<a) (σnz:σ≠0):
   ∀ x∈Ici a,DerivAt (fun t↦-(1/σ^2*t^(-σ)+1/σ*t^(-σ)*ln t))
     (x^(-σ-1)*ln x) x:=by
 intro x hx
 simp at hx
 exact zz8d arith σnz
lemma zz3g {a σ:ℝ} (ha:1≤a):
   ∀ x∈Ioi a,0≤x^(-σ-1)*ln x:=by
 intro x hx
 simp at hx
 bound
lemma zz2z {σ:ℝ} (σpos:0<σ):
   Tends (fun t↦-(1/σ^2*t^(-σ)+1/σ*t^(-σ)*ln t)) top (nhds 0):=by
 have h1:=tendsto_rpow_neg_atTop σpos
 have h2:=h1.const_mul (1/σ^2)
 have h3:Tends (fun t:ℝ↦t^(-σ)*ln t) top (nhds 0):=by
   have:=Real.lim_pow_log_div_pow_atTop σ 1 σpos
   simp only [rpOne] at this
   apply Tendsto.congr' _ this
   filter_upwards [evGE 0] with x hx
   rw [mulComm]
   apply zz3v _ _ _ hx
 have h4:=h3.const_mul (1/σ)
 have h5:=(h2.add h4).neg
 convert h5 using 1
 · ext;ring
 simp
lemma zz3y {a σ:ℝ} (σpos:0<σ) (ha:1≤a):
   IntegrableOn (fun x↦x^(-σ-1)*ln x) (Ioi a) volume:=by
 apply integrableOn_Ioi_deriv_of_nonneg' (l:=0)
 · exact DerivUpperBnd_aux7_3' arith arith
 · exact zz3g ha
 · exact zz2z σpos
lemma zz8c {a σ:ℝ} (σpos:0<σ) (ha:1≤a):
   IntegrableOn (fun x↦|(↑⌊x⌋+(1:ℝ)/2-x)| *x^(-σ-1)*ln x)
     (Ioi a) volume:=by
 simp_rw [mulAssoc]
 apply bddMul (c:=1/2) <| zz3y σpos ha
 · exact Measurable.aestronglyMeasurable <| Measurable.abs zz15
 apply aeAll
 intro x
 simp only [normEqAbs,_root_.abs_abs]
 exact zz1e x
lemma zz3b {a σ:ℝ} (ha:1≤a) (σpos:0<σ):
   ∫ (x:ℝ) in Ioi a,x^(-σ-1)*ln x=
     1/σ^2*a^(-σ)+1/σ*a^(-σ)*ln a:=by
 convert integral_Ioi_of_hasDerivAt_of_nonneg'
   (DerivUpperBnd_aux7_3' arith arith)
   (zz3g ha) (zz2z σpos) using 1
 ring
lemma zz9b {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   let s:=↑σ+↑t*I;
   0<N→↑N≤|t|→s≠1→1/2<σ→
   ‖s*∫ (x:ℝ) in Ioi (N:ℝ),(↑⌊x⌋+1/2-↑x)*(x:ℂ)^(-s-1)*-↑x.log‖≤
     6*|t| *↑N^(-σ)/σ*|t|.log:=by
 intro N s Npos hNt neOne σ_gt
 have σpos:0<σ:=lt_trans numR σ_gt
 rw [norm_mul,(by ring:6*|t| *↑N^(-σ)/σ*Real.log |t|=(2*|t|)*(3*↑N^(-σ)/σ*Real.log |t|))]
 apply mulLeMul _ _ posR posR
 · apply leTrans (by apply norm_add_le)
   simp [absPos σpos]
   linarith [hσ.2]
 apply leTrans (by apply norm_integral_le_integral_norm)
 calc ∫ (x:ℝ) in Ioi (N:ℝ),‖(↑⌊x⌋+1/2-↑x)*(x:ℂ)^(-s-1)*-↑x.log‖
   _=∫ (x:ℝ) in Ioi (N:ℝ),|(↑⌊x⌋+1/2-x)| *x^(-σ-1)*x.log:=by
     apply setIntCongr (by measurability)
     intro x hx
     simp only [mem_Ioi] at hx
     exact zz8f (ltLeLt (mod_cast Npos) hx).le
   _≤∫ (x:ℝ) in Ioi (N:ℝ),x^(-σ-1)*x.log:=by
     apply setIntegral_mono_on _ _ (by measurability)
     · intro x hx
       exact zz8e (ltLeLt (mod_cast Npos) hx).le
     · apply zz8c σpos (mod_cast Npos)
     apply zz3y σpos (mod_cast Npos)
   _=1/σ^2*N^(-σ)+1/σ*N^(-σ)*ln N:=
     zz3b (mod_cast Npos) σpos
   _≤3*↑N^(-σ)/σ*|t|.log:=by
     have h2:1/σ*↑N^(-σ)*ln ↑N≤↑N^(-σ)/σ*ln |t|:=calc
       _=↑N^(-σ)/σ*ln N:=ringR
       _≤_:=by
         apply mulMonoL _ posR
         exact logMono (mod_cast Npos) hNt
     have:2≤2*ln |t|:=by
       nth_rewrite 1 [← mulOne 2]
       apply mulMonoL _ numR
       exact logt_gt_one t_gt.le |>.le
     have h1:1/σ^2*↑N^(-σ)≤2*↑N^(-σ)/σ*ln |t|:=calc
       1/σ^2*↑N^(-σ)=(↑N^(-σ)/σ)*(1/σ):=ringR
       _≤↑N^(-σ)/σ*(2*ln |t|):=by
         apply mulMonoL _ posR
         apply leTrans _ this
         exact (one_div_le σpos numR).mpr σ_gt.le
       _=_:=ringR
     convert! addLeAdd h1 h2 using 1
     ring
lemma ZetaDerivUpperBnd' {A σ t:ℝ} (hA:A∈Ioc 0 (1/2)) (t_gt:3< |t|)
   (hσ:σ∈Icc (1-A/ln |t|) 2):
   let C:=expR A*59;
   let N:=⌊|t|⌋₊;
   let s:=σ+t*I;
   ‖∑ n∈Finset.range (N+1),-1/(n:ℂ)^s*(ln n)‖+
     ‖-(N:ℂ)^(1-s)/(1-s)^2‖+
     ‖(ln N)*(N:ℂ)^(1-s)/(1-s)‖+
     ‖(ln N)*(N:ℂ)^(-s)/2‖+
     ‖(1*∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-s-1))‖+
     ‖s*∫ (x:ℝ) in Ioi (N:ℝ),
       (⌊x⌋+1/2-x)*(x:ℂ)^(-s-1)*-(ln x)‖
       ≤C*ln |t|^2:=by
 dsimp only
 obtain ⟨Npos,hNt,logt_gt,σ_gt,_,neOne⟩:=zz1p hA t_gt hσ.1
 replace σ_gt:1/2<σ:=by linarith [hA.2]
 have h6:=zz9c t_gt hσ Npos hNt neOne σ_gt
 have e0:=expPos A
 have:=mulMonoR (by linarith [show 6*|t| *↑⌊|t|⌋₊^(-σ)/σ=
   3*(2*|t| *↑⌊|t|⌋₊^(-σ)/σ) by ring]:6*|t| *↑⌊|t|⌋₊^(-σ)/σ≤48*Real.exp A)
   (by linarith:0≤Real.log |t|)
 have:=mulMonoL (by nlinarith:Real.log |t|≤Real.log |t|^2) e0.le
 have:=mulMonoL (by nlinarith:1≤Real.log |t|^2) e0.le
 linarith [zz9h hA hσ.1 t_gt leRfl,zz9g t_gt hσ Npos hNt neOne σ_gt,
   zz9f t_gt hσ Npos hNt neOne σ_gt,zz9e t_gt hσ Npos hNt neOne σ_gt,
   zz9d t_gt hσ Npos σ_gt,zz9b t_gt hσ Npos hNt neOne σ_gt]
lemma zz69:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (C:ℝ) (_:0<C),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Icc (1-A/ln |t|) 2),
   ‖deriv zeta (σ+t*I)‖≤C*ln |t|^2:=by
 obtain ⟨A,hA,_,_,_⟩:=zzab
 let C:=expR A*59
 refine ⟨A,hA,C,posR,?_⟩
 intro σ t t_gt ⟨σ_ge,σ_le⟩
 obtain ⟨Npos,hNt,_,_,σPos,neOne⟩:=zz1p hA t_gt σ_ge
 rw [← zz7o Npos (by simp [σPos]) neOne]
 set N:ℕ:=⌊|t|⌋₊
 rw [(zz81 Npos (s:=σ+t*I) (by simp [σPos]) neOne).deriv]
 dsimp only [ζ₀']
 rw [← add_assoc]
 set aa:=∑ n∈Finset.range (N+1),-1/(n:ℂ)^(σ+t*I)*(ln n)
 set bb:=-(N:ℂ)^(1-(σ+t*I))/(1-(σ+t*I))^2
 set cc:=(ln N)*(N:ℂ)^(1-(σ+t*I))/(1-(σ+t*I))
 set dd:=(ln N)*(N:ℂ)^(-(σ+t*I))/2
 set ee:=1*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(σ+t*I)-1)
 set ff:=(σ+t*I)*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(σ+t*I)-1)*-(ln x)
 rw [(by ring:aa+(bb+cc)+dd+ee+ff=aa+bb+cc+dd+ee+ff)]
 apply leTrans (by apply norm_add₆_le) ?_
 convert ZetaDerivUpperBnd' hA t_gt ⟨σ_ge,σ_le⟩
lemma zza3:
   ∃ (c:ℝ) (_:0<c),∀ (σ:ℝ) (_:σ∈Ioc 1 2),‖zeta σ‖≤c/(σ-1):=by
 obtain ⟨g,hg,-,hζ⟩:=zetaExt
 obtain ⟨C,hC⟩:=(isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn
   (hg.continuous.comp contOfR).continuousOn
 refine ⟨max C 1,posR,fun σ hσ↦?_⟩
 have h1:(0:ℝ)<σ-1:=by linarith [hσ.1]
 rw [hζ σ (by exact_mod_cast hσ.1.ne'),norm_div,← ofReal_one,← ofReal_sub,normReal,
   normNn h1.le]
 exact divMonoR ((hC σ (Ioc_subset_Icc_self hσ)).trans (leMaxL _ _)) h1.le
lemma zz5t {x:ℝ} (hx:0<x) (y:ℝ):
   ‖zeta (1+x)^3*zeta (1+x+I*y)^4*zeta (1+x+2*I*y)‖≥1:=by
 have h₀:1<(1+x:ℂ).re:=by simp[hx]
 have h₁:1<(1+x+I*y).re:=by simp [hx]
 have h₂:1<(1+x+2*I*y).re:=by simp [hx]
 simpa only [one_pow,norm_mul,norm_pow,DirichletCharacter.LSeries_modOne_eq,
   LSeries_one_eq_riemannZeta,h₀,h₁,h₂] using
   DirichletCharacter.norm_LSeries_product_ge_one (1:DirichletCharacter ℂ 1) hx y
lemma zzci {σ t:ℝ} (σ_gt:1<σ):
   1/‖zeta (σ+t*I)‖≤‖zeta σ‖^((3:ℝ)/4)*‖zeta (σ+2*t*I)‖^((1:ℝ)/4):=by
 apply (divLe ?_).mpr
 · apply (Real.rpow_le_rpow_iff (z:=4) numR ?_ numR).mp
   · simp only [Real.one_rpow]
     rw [mulRp,mulRp,← rpMul,← rpMul]
     · simp only [isUnit_iff_ne_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
         IsUnit.div_mul_cancel,rpOne]
       conv=> rw [mulAssoc];rhs;rhs;rw [mulComm]
       rw [← mulAssoc]
       have:=zz5t (x:=σ-1) arith t
       simp_rw [ge_iff_le,norm_mul,norm_pow,ofReal_sub,ofReal_one,add_sub_cancel,← rpNat] at this
       convert this using 3 <;> ring_nf
     any_goals ring_nf
     any_goals apply norm_nonneg
     any_goals apply rpowNN <| norm_nonneg _
     apply mulNN <;> apply rpowNN <| norm_nonneg _
   · refine mulNN (mulNN ?_ ?_) ?_ <;> simp [rpowNN]
 · have hs1ne:σ+t*I≠1:=by
     contrapose! σ_gt;apply le_of_eq;apply And.left;simpa [extIff] using σ_gt
   simpa using riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
lemma zzch:
   ∃ C>0,∀ {σ:ℝ} (_:σ∈Ioc 1 2) (t:ℝ) (_:3< |t|),
   1/‖zeta (σ+t*I)‖≤C*(σ-1)^(-(3:ℝ)/4)*(ln |t|)^((1:ℝ)/4):=by
 obtain ⟨A,ha,C,hC,h⟩:=zzab
 obtain ⟨c,hc,h_inv⟩:=zza3
 refine ⟨(2*C)^((1:ℝ)/4)*c^((3:ℝ)/4),posR,fun {σ} hσ t ht↦?_⟩
 have h1:0<σ-1:=by linarith [hσ.1]
 have hL:=logt_gt_one ht.le
 have h2t:3< |2*t|:=by rw [abs_mul,abs_two];linarith
 have h2:ln |2*t|≤2*ln |t|:=by
   rw [abs_mul,abs_two,logMul two_ne_zero (by linarith:(0:ℝ)< |t|).ne']
   linarith [logTwoLtD9]
 have h0:0≤A/ln |2*t|:=divNN ha.1.le (logNN arith)
 have h3:=h σ (2*t) h2t ⟨by linarith [hσ.1],hσ.2⟩
 push_cast at h3
 calc _≤_:=zzci hσ.1
   _≤(c/(σ-1))^((3:ℝ)/4)*(2*C*ln |t|)^((1:ℝ)/4):=
     mulLeMul (rpLeRp (norm_nonneg _) (h_inv σ hσ) numR)
       (rpLeRp (norm_nonneg _) (by linarith [mulMonoL h2 hC.le])
       numR) posR posR
   _=_:=by
     rw [Real.div_rpow hc.le h1.le,mulRp posR arith,neg_div,
       rpNeg h1.le]
     ring
lemma deriv_fun_re {t:ℝ} {f:ℂ→ℂ} (diff:∀ (σ:ℝ),DiffAt ℂ f (↑σ+↑t*I)):
   (deriv fun {σ2:ℝ}↦f (σ2+t*I))=fun (σ:ℝ)↦deriv f (σ+t*I):=by
 ext σ
 have:=deriv_comp (h:=fun (σ:ℝ)↦σ+t*I) (h₂:=f) σ (diff σ) ?_
 · simp only [deriv_add_const',_root_.deriv_ofReal,mulOne] at this
   exact this
 · apply addCst _ <| zz9n σ
lemma zz7n {σ1 σ2 t:ℝ} (t_ne_zero:t≠0):
   (∫ σ in σ1..σ2,deriv zeta (σ+t*I))=zeta (σ2+t*I)-zeta (σ1+t*I):=by
 have diff:∀ (σ:ℝ),DiffAt ℂ zeta (σ+t*I):=by
   intro σ
   refine diffAtRiemannZeta ?_
   contrapose! t_ne_zero;apply And.right;simpa [extIff] using t_ne_zero
 apply intervalIntegral.integral_deriv_eq_sub'
 · exact deriv_fun_re diff
 · intro s _
   apply DifferentiableAt.comp
   · exact (diff s).restrictScalars ℝ
   · exact addCst (c:=t*I) <| zz9n _
 · apply ContinuousOn.comp (g:=deriv zeta) ?_ ?_ (mapsTo_image _ _)
   · apply HasDerivAt.continuousOn (f':=deriv <| deriv zeta)
     intro x hx
     apply hasDerivAt_deriv_iff.mpr
     replace hx:x≠1:=by
       contrapose! hx
       simp only [hx,mem_image,extIff,add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,
         I_im,mulOne,sub_self,addZero,one_re,add_im,mul_im,zero_add,one_im,not_exists,
         not_and]
       exact fun _ _ _↦t_ne_zero
     exact zz34 hx
   · exact contOfR.continuousOn.add contOnConst
lemma zzcf:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (C:ℝ) (_:0<C),∀ (σ1 σ2:ℝ) (t:ℝ) (_:3< |t|)
   (_:1-A/ln |t|≤σ1) (_:σ2≤2) (_:σ1<σ2),
   ‖zeta (σ2+t*I)-zeta (σ1+t*I)‖≤C*ln |t|^2*(σ2-σ1):=by
 obtain ⟨A,hA,C,Cpos,hC⟩:=zz69
 refine ⟨A,hA,C,Cpos,?_⟩
 intro σ1 σ2 t t_gt σ1_ge σ2_le σ1_lt_σ2
 have t_ne_zero:t≠0:=by contrapose! t_gt;simp only [t_gt,abs_zero,ofNNn]
 rw [← zz7n t_ne_zero]
 convert normIntLeNormLeCst ?_ using 1
 · congr;rw [_root_.abs_of_nonneg arith]
 · intro σ hσ;rw [uIoc_of_le σ1_lt_σ2.le,mem_Ioc] at hσ
   exact hC σ t t_gt ⟨leTrans σ1_ge hσ.1.le,leTrans hσ.2 σ2_le⟩
lemma ZetaInvBnd_aux' {t:ℝ} (logt_gt_one:1<ln |t|):ln |t|<ln |t|^(9:ℝ):=by
 nth_rewrite 1 [← rpOne <| ln |t|]
 exact mod_cast Real.rpow_lt_rpow_left_iff (y:=1) (z:=9) logt_gt_one |>.mpr numR
lemma zz3i {t:ℝ} (logt_gt_one:1<ln |t|):ln |t|≤ln |t|^(9:ℝ):=
   ZetaInvBnd_aux' logt_gt_one |>.le
lemma zzbb {A C1 C2:ℝ} (Apos:0<A) (C₁pos:0<C1) (C₂pos:0<C2)
   (hA:A≤1/2*(C1/(C2*2))^(4:ℝ)):
   0<(C1*A^(3/4:ℝ)-C2*2*A)⁻¹:=by
 simp only [inv_pos,sub_pos]
 apply div_lt_iff₀ posR |>.mp
 rw [divEqMulInv,← rpNeg posR,mulAssoc]
 apply lt_div_iff₀' posR |>.mp
 nth_rewrite 1 [← rpOne A]
 rw [← rpAdd posR]
 norm_num
 apply Real.rpow_lt_rpow_iff (z:=4) posR posR posR |>.mp
 rw [← rpMul posR]
 norm_num
 apply ltLeLt hA
 rw [div_mul_comm,mulOne,Real.rpow_ofNat]
 apply half_lt_self
 positivity
lemma zz7z:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (c:ℝ) (_:0<c),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Ico (1-A/(ln |t|)^(9:ℝ)) (1+A/(ln |t|)^(9:ℝ))),
   c/(ln |t|)^(7:ℝ)≤‖zeta (σ+t*I)‖:=by
 obtain ⟨C',C'pos,hC1⟩:=zzch
 obtain ⟨A',hA',C2,C₂pos,hC2⟩:=zzcf
 set C1:=1/C'
 let A:=min A' <| (1/2:ℝ)*(C1/(C2*2))^(4:ℝ)
 have Apos:0<A:=by have:=hA'.1;positivity
 have Ale:A≤1/2:=by dsimp only [A];apply min_le_iff.mpr;left;exact hA'.2
 set C:=(C1*A^(3/4:ℝ)-C2*2*A)⁻¹
 have Cpos:0<C:=by
   refine zzbb posR posR posR ?_
   apply minLeR
 refine ⟨A,⟨Apos,by linarith [hA'.2]⟩,C⁻¹,inv_pos.mpr Cpos,?_⟩
 intro σ t t_gt hσ
 have logt_gt_one:=logt_gt_one t_gt.le
 have σ_ge:1-A/ln |t|≤σ:=by
   apply leTrans ?_ hσ.1
   suffices A/ln |t|^(9:ℝ)≤A/ln |t| by linarith
   exact div_le_div₀ Apos.le (by rfl) posR <| zz3i logt_gt_one
 obtain ⟨_,_,neOne⟩:=zz1p ⟨Apos,Ale⟩ t_gt σ_ge
 set σ':=1+A/ln |t|^(9:ℝ)
 have σ'_gt:1<σ':=by simp only [σ',lt_add_iff_pos_right];positivity
 have σ'_le:σ'≤2:=by
   simp only [σ']
   suffices A/ln |t|^(9:ℝ)<1 by linarith
   apply div_lt_one posR |>.mpr
   exact lt_trans₄ arith logt_gt_one <| ZetaInvBnd_aux' logt_gt_one
 set s:=σ+t*I
 set s':=σ'+t*I
 have e:C⁻¹/ln |t|^(7:ℝ)=1/(C*ln |t|^(7:ℝ)):=by
   rw [div_mul_eq_div_div,oneDiv]
 rw [e]
 have pos_aux:0<(σ'-1):=arith
 calc
   _≥‖zeta s'‖-‖zeta s-zeta s'‖:=?_
   _≥C1*(σ'-1)^((3:ℝ)/4)*ln |t|^((-1:ℝ)/4)-C2*ln |t|^2*(σ'-σ):=?_
   _≥C1*(A/ln |t|^(9:ℝ))^((3:ℝ)/4)*ln |t|^((-1:ℝ)/4)-C2*ln |t|^(2:ℝ)*2*A/ln |t|^(9:ℝ):=?_
   _≥C1*A^((3:ℝ)/4)*ln |t|^(-7:ℝ)-C2*2*A*ln |t|^(-7:ℝ):=?_
   _=(C1*A^((3:ℝ)/4)-C2*2*A)*ln |t|^(-7:ℝ):=ringR
   _≥_:=?_
 · apply ge_iff_le.mpr
   convert norm_sub_norm_le (a:=zeta s') (b:=zeta s'-zeta s) using 1
   · rw [(by simp:riemannZeta s'-riemannZeta s=-(riemannZeta s-riemannZeta s'))];simp only [norm_neg]
   · simp
 · apply sub_le_sub
   · have:=one_div_le ?_ posR |>.mp <| hC1 ⟨σ'_gt,σ'_le⟩ t t_gt
     · convert this using 1
       rw [oneDiv,mul_inv_rev,mulComm,mul_inv_rev,mulComm _ C'⁻¹]
       simp only [oneDiv C',C1]
       congr <;> (rw [← rpNeg arith,neg_div]);rw [neg_neg]
     · apply norm_pos_iff.mpr <| riemannZeta_ne_zero_of_one_lt_re (by simp [σ'_gt])
   · rw [(by simp:riemannZeta s-riemannZeta s'=-(riemannZeta s'-riemannZeta s)),norm_neg]
     refine hC2 σ σ' t t_gt ?_ σ'_le <| by rw [Set.mem_Ico] at hσ;exact hσ.2
     apply leTrans ?_ hσ.1
     rw [tsub_le_iff_right,← add_sub_right_comm,le_sub_iff_add_le,add_le_add_iff_left]
     exact div_le_div₀ hA'.1.le (by simp [A]) posR <| zz3i logt_gt_one
 · apply sub_le_sub (by simp only [add_sub_cancel_left,σ'];exact_mod_cast leRfl) ?_
   rw [mul_div_assoc,mulAssoc _ 2 _]
   apply mulLeMul (by exact_mod_cast leRfl) ?_ (by linarith [hσ.2]) posR
   suffices h:σ'+(1-A/ln |t|^(9:ℝ))≤(1+A/ln |t|^(9:ℝ))+σ by
     simp only [tsub_le_iff_right]
     convert! le_sub_right_of_add_le h using 1;ring_nf
   exact addLeAdd arith (by linarith [hσ.1])
 · simp_rw [tsub_le_iff_right,divEqMulInv _ (ln |t|^(9:ℝ))]
   rw [← rpNeg posR,mulRp posR posR]
   rw [← rpMul posR]
   ring_nf
   conv=> rhs;lhs;rw [mulAssoc,← rpAdd posR]
   rw [(by ring:C2*Real.log |t|^(2:ℝ)*A*Real.log |t|^(-9:ℝ)*2=C2*(Real.log |t|^(2:ℝ)*Real.log |t|^(-9:ℝ))*A*2)]
   rw [← rpAdd posR];norm_num;group;exact leRfl
 · apply divLe posR |>.mpr
   conv=> rw [mulAssoc];rhs;rhs;rw [mulComm C,← mulAssoc,← rpAdd posR]
   have:=inv_inv C ▸ mul_inv_cancel₀ (a:=C⁻¹) posR |>.symm.le
   simpa [C] using this
lemma ZetaInvBnd:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (C:ℝ) (_:0<C),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Ico (1-A/(ln |t|)^(9:ℝ)) (1+A/(ln |t|)^(9:ℝ))),
   1/‖zeta (σ+t*I)‖≤C*(ln |t|)^(7:ℝ):=by
 obtain ⟨A,hA,c,hc,h⟩:=zz7z
 refine ⟨A,hA,c⁻¹,inv_pos.mpr hc,fun σ t ht hσ↦?_⟩
 have hL:=rpowPos (one_pos.trans (logt_gt_one ht.le)) (7:ℝ)
 have:=h σ t ht hσ
 rw [one_div_le ((div_pos hc hL).trans_le this) (mul_pos (inv_pos.mpr hc) hL)]
 calc 1/(c⁻¹*ln |t|^(7:ℝ))=c/ln |t|^(7:ℝ):=by
       rw [oneDiv,mul_inv,inv_inv,divEqMulInv]
   _≤_:=this
lemma ZetaLowerBnd:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (c:ℝ) (_:0<c),
   ∀ (σ:ℝ)
   (t:ℝ) (_:3< |t|)
   (_:σ∈Ico (1-A/(ln |t|)^(9:ℝ)) 1),
   c/(ln |t|)^(7:ℝ)≤‖zeta (σ+t*I)‖:=by
 obtain ⟨A,hA,c,hc,h⟩:=zz7z
 exact ⟨A,hA,c,hc,fun σ t ht hσ↦h σ t ht ⟨hσ.1,hσ.2.trans_le (le_add_of_nonneg_right
   (divNN hA.1.le (rpowNN (logNN arith) _)))⟩⟩
def ZetaZeroFreeGenProp (n:ℝ):Prop:=∃ (A:ℝ) (_:A∈Ioc 0 (1/2)),
   ∀ (σ:ℝ) (t:ℝ) (_:3< |t|) (_:σ∈Ico (1-A/(ln |t|)^n) 1),
   zeta (σ+t*I)≠0
lemma zzcg:ZetaZeroFreeGenProp 9:=by
 obtain ⟨A,hA,c,hc,h_lower⟩:=ZetaLowerBnd
 refine ⟨A,hA,?_⟩
 intro σ t ht hσ h_zero
 have:=h_lower σ t ht hσ
 rw [h_zero,norm_zero] at this
 have pos_bound:0<c/(ln |t|)^(7:ℝ):=by
   apply div_pos hc
   apply rpowPos
   apply logPos
   linarith
 linarith
lemma zetaDBnd:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (C:ℝ) (_:0<C),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Ico (1-A/ln |t|^(9:ℝ)) (1+A/ln |t|^(9:ℝ))),
     ‖deriv zeta (σ+t*I)/zeta (σ+t*I)‖≤C*ln |t|^(9:ℝ):=by
 obtain ⟨A,hA,C,hC,h⟩:=ZetaInvBnd
 obtain ⟨A',hA',C',hC',h'⟩:=zz69
 use min A A',⟨lt_min hA.1 hA'.1,min_le_of_right_le hA'.2⟩,C*C',mul_pos hC hC'
 intro σ t t_gt ⟨σ_ge,σ_lt⟩
 have logt_gt:(1:ℝ)<ln |t|:=logt_gt_one t_gt.le
 have σ_ge':1-A/ln |t|^(9:ℝ)≤σ:=by
   apply leTrans (tsub_le_tsub_left ?_ 1) σ_ge
   apply divMonoR (minLeL A A')
   apply rpowNN
   linarith
 have σ_ge'':1-A'/ln |t|≤σ:=by
   apply leTrans (tsub_le_tsub_left ?_ 1) σ_ge
   apply div_le_div₀ hA'.1.le (minLeR A A') (lt_trans numR logt_gt) ?_
   rw [← rpOne (ln |t|),← rpMul arith,oneMul]
   exact rpowExpLe logt_gt.le Nat.one_le_ofNat
 replace h:=h σ t t_gt ⟨σ_ge',by calc
   σ<1+min A A'/ln |t|^(9:ℝ):=σ_lt
   _≤1+A/ln |t|^(9:ℝ):=by gcongr;simp⟩
 replace h':=h' σ t t_gt ⟨σ_ge'',by
  calc
   σ≤1+min A A'/ln |t|^(9:ℝ):=by linarith [σ_lt]
   _≤1+(1/2)/ln |t|^(9:ℝ):=by gcongr;simp [Set.mem_Ioc] at hA' hA ⊢;simp [hA.2]
   _≤1+(1/2)/1:=by
         gcongr
         calc
           1≤ln |t|:=arith
           _≤(ln |t|)^(9:ℝ):=Real.self_le_rpow_of_one_le arith arith
   _≤2:=arith
   ⟩
 simp only [norm_div]
 convert! mulLeMul h h' (by simp) ?_ using 1 <;> (norm_cast;ring_nf);positivity
lemma zz6z (T:ℝ):
   ∃ (σ:ℝ) (_:σ<1),∀ (t:ℝ) (_:|t|≤T)
   (σ':ℝ) (_:σ'≥σ),zeta (σ'+t*I)≠0:=by
 obtain ⟨g,hg,g1,hζ⟩:=zetaExt
 have hK:(fun t:ℝ↦1+t*I) '' Icc (-T) T⊆g ⁻¹' {0}ᶜ:=by
   rintro _ ⟨t,-,rfl⟩
   simp only [mem_preimage,mem_compl_iff,memSingIff]
   rcases eq_or_ne t 0 with rfl | h0
   · simp [g1]
   · intro e
     exact riemannZeta_ne_zero_of_one_le_re (s:=1+t*I) (by simp)
       (by rw [hζ _ (by simpa using h0),e,zero_div])
 obtain ⟨δ,δ0,hδ⟩:=(isCompact_Icc.image (by fun_prop)).exists_thickening_subset_open
   (isOpen_compl_singleton.preimage hg.continuous) hK
 refine ⟨1-δ/2,arith,fun t ht σ' hσ'↦?_⟩
 rcases le_or_gt 1 σ' with h | h
 · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h)
 have hs:(σ':ℂ)+t*I-1≠0:=fun e↦h.ne (by simpa [sub_eq_zero] using congrArg re e)
 rw [hζ _ (sub_ne_zero.mp hs)]
 refine div_ne_zero (hδ (Metric.mem_thickening_iff.mpr ⟨1+t*I,⟨t,abs_le.mp ht,rfl⟩,?_⟩)) hs
 rw [distEq,add_sub_add_right_eq_sub,← ofReal_one,← ofReal_sub,normReal,
   normEqAbs,abs_of_neg arith]
 linarith
lemma zetaDHoloOn {S:Set ℂ} (hs1ne:1∉S)
   (nonzero:∀ s∈S,zeta s≠0):
   HoloOn (fun s↦deriv zeta s/zeta s) S:=by
 apply DifferentiableOn.div _ _ nonzero <;> intro s hs <;> apply diffWithin
 · apply zz34
   exact ne_of_mem_of_not_mem hs hs1ne
 · apply diffAtRiemannZeta
   exact ne_of_mem_of_not_mem hs hs1ne
lemma zzat:
   ∃ (σ2:ℝ) (_:σ2<1),HoloOn (fun (s:ℂ)↦deriv zeta s/(zeta s))
     (([[σ2,2]]×ℂ [[-3,3]]) \ {1}):=by
 obtain ⟨σ2,hσ2_lt_one,hζ_ne_zero⟩:=zz6z 3
 refine ⟨σ2,hσ2_lt_one,?_⟩
 let U:=([[σ2,2]]×ℂ [[-3,3]]) \ {1}
 have s_in_U_im_le3:∀ s∈U,|s.im|≤3:=by
   intro s hs
   rw [Set.mem_sdiff_singleton] at hs
   rcases hs with ⟨hbox,_hne⟩
   rcases hbox with ⟨hre,him⟩
   simp only [Set.mem_preimage] at him
   obtain ⟨him_lower,him_upper⟩:=him
   apply abs_le.2
   simp only [neg_le_self_iff,ofNNn,inf_of_le_left] at him_lower
   simp only [neg_le_self_iff,ofNNn,sup_of_le_right] at him_upper
   exact ⟨him_lower,him_upper⟩
 have s_in_U_re_ges2:∀ s∈U,σ2≤ s.re:=by
   intro s hs
   rw [Set.mem_sdiff_singleton] at hs
   rcases hs with ⟨hbox,_hne⟩
   rcases hbox with ⟨hre,_him⟩
   simp only [Set.mem_preimage] at hre
   obtain ⟨hre_lower,hre_upper⟩:=hre
   have:min σ2 2=σ2:=by
     apply minEqL
     linarith [hσ2_lt_one]
   rwa [← this]
 apply zetaDHoloOn
 · exact Set.notMem_sdiff_of_mem rfl
 · intro s hs
   rw[← re_add_im s]
   apply hζ_ne_zero
   · apply s_in_U_im_le3 _ hs
   · apply s_in_U_re_ges2 _ hs
lemma zetaDHolcSmallT':∃ (σ2:ℝ)
 (_:σ2∈Ioo 0 1),HoloOn (fun (s:ℂ)↦deriv zeta s/(zeta s))
   (([[σ2,2]]×ℂ [[-3,3]]) \ {1}):=by
 obtain ⟨σ₂',σ₂'_lt_one,holo2'⟩:=zzat
 let σ2:ℝ:=max σ₂' (1/2)
 have σ2_pos:0<σ2:=by bound
 have σ2_lt_one:σ2<1:=by bound
 refine ⟨σ2,⟨σ2_pos,σ2_lt_one⟩,holo2'.mono (fun s hs↦?_)⟩
 simp only [neg_le_self_iff,ofNNn,uIccLe,Set.mem_sdiff,mem_reProdIm,mem_Icc,
   memSingIff] at hs ⊢
 refine ⟨?_,hs.2⟩
 refine ⟨?_,hs.1.2⟩
 rcases hs.1.1 with ⟨left,right⟩
 constructor
 · apply leTrans _ left
   apply min_le_min_right
   apply leMaxL
 · rw [maxEqR arith] at right ⊢
   exact right
def holoHyp (n:ℝ):Prop:=∃ (A:ℝ) (_:A∈Ioc 0 (1/2)),
   ∀ (T:ℝ) (_:3≤T),
   HoloOn (fun (s:ℂ)↦deriv zeta s/(zeta s))
     (((Icc ((1:ℝ)-A/ln T^n) 2)×ℂ (Icc (-T) T)) \ {1})
lemma zz8y {n:ℝ} (ZetaZeroFree:ZetaZeroFreeGenProp n) (n_pos:0<n):
 holoHyp n:=by
 obtain ⟨A,A_inter,restOfZetaZeroFree⟩:=ZetaZeroFree
 obtain ⟨σ1,σ1_lt_one,noZerosInBox⟩:=zz6z 3
 let A0:=min A ((1-σ1)*ln 3^n)
 refine ⟨A0,?_,?_⟩
 · constructor
   · apply lt_min A_inter.1
     bound
   · exact leTrans (minLeL _ _) A_inter.2
 intro T hT
 apply zetaDHoloOn
 · exact Set.notMem_sdiff_of_mem rfl
 intro s hs
 rcases le_or_gt 1 s.re with one_le|lt_one
 · exact riemannZeta_ne_zero_of_one_le_re one_le
 rw [← re_add_im s]
 have:=Complex.mem_reProdIm.mp hs.1
 rcases lt_or_ge 3 |s.im| with gt3|le3
 · apply restOfZetaZeroFree _ _ gt3
   refine ⟨?_,lt_one⟩
   calc
     _≤1-A0/ln T^n:=by
       gcongr
       · exact A_inter.1.le
       · bound
       · bound
       · bound
       · exact abs_le.mpr ⟨this.2.1,this.2.2⟩
     _≤_:=this.1.1
 · apply noZerosInBox _ le3
   calc
     _≥1-A0/ln T^n:=this.1.1
     _≥1-A0/ln 3^n:=by
       gcongr
       apply le_min A_inter.1.le
       bound
     _≥1-(((1-σ1)*ln 3^n))/ln 3^n:=by
       gcongr
       apply minLeR
     _=_:=by field_simp;simp
lemma zzae:holoHyp 9:=by
 apply zz8y zzcg Nat.ofNat_pos'
lemma zz2l (f:ℕ→ℂ)
   (h:Summable f):Summable (fun n↦(f n).re):=by
 rcases h with ⟨s,hs⟩
 exact ⟨s.re,hasSum_re hs⟩
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder in
lemma zz03
   (σ0 σ1 t:ℝ) (σ0_gt_one:1<σ0) (σ0_lt_σ1:σ0≤σ1):
   ‖(- deriv zeta (σ1+t*I)/zeta (σ1+t*I))‖≤‖deriv zeta σ0/zeta σ0‖:=by
 let s1:=σ1+t*I
 have s1_re_eq_sigma:s1.re=σ1:=by
   rw [add_re,ofReal_re,mul_I_re,ofReal_im]
   ring
 have s0_re_eq_sigma:(↑σ0:ℂ).re=σ0:=by
   rw [ofReal_re]
 let s0:=σ0
 have σ1_gt_one:1<σ1:=lt_of_le_of_lt' σ0_lt_σ1 σ0_gt_one
 have s0_gt_one:1<(↑σ0:ℂ).re:=σ0_gt_one
 have s1_re_geq_one:1<s1.re:=lt_of_lt_of_eq σ1_gt_one (id (Eq.symm s1_re_eq_sigma))
 rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s1_re_geq_one)]
 unfold LSeries
 have summable_von_mangoldt_at_σ₀:Summable (fun i↦LSeries.term (fun n↦↑(mangoldt n)) σ0 i):=by
   exact LSeriesSummableVonMangoldt σ0_gt_one
 have summable_re_von_mangoldt_at_σ₀:
     Summable (fun i↦(LSeries.term (fun n↦↑(mangoldt n)) σ0 i).re):=by
   exact zz2l (LSeries.term (fun n↦↑(mangoldt n)) σ0)
     summable_von_mangoldt_at_σ₀
 have summable_abs_value:Summable (fun i↦‖LSeries.term (fun n↦↑(mangoldt n)) s1 i‖):=by
   rw [summable_norm_iff]
   exact LSeriesSummableVonMangoldt s1_re_geq_one
 apply leTrans <| norm_tsum_le_tsum_norm summable_abs_value
 rw [← norm_neg,← neg_div,← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s0_gt_one]
 unfold LSeries
 rw [← re_eq_norm.mpr,re_tsum summable_von_mangoldt_at_σ₀]
 · apply Summable.tsum_mono summable_abs_value summable_re_von_mangoldt_at_σ₀
   intro n
   beta_reduce
   apply leTrans <| LSeries.norm_term_le_of_re_le_re (s:=σ0) _ _ _
   · rw [re_eq_norm.mpr]
     apply LSeries.term_nonneg
     exact_mod_cast vonMangoldtNn
   · rwa [s1_re_eq_sigma,s0_re_eq_sigma]
 · apply tsum_nonneg
   intro n
   apply LSeries.term_nonneg
   exact_mod_cast vonMangoldtNn
lemma zz7p:∃C≥0,∀(σ0 t:ℝ),1<σ0→
   ‖- deriv zeta (σ0+t*I)/zeta (σ0+t*I)‖≤(σ0-1)⁻¹+C:=by
 obtain ⟨c,hc⟩:=zetaLogDerivResidueBigO.bound
 obtain ⟨ε,ε0,h⟩:=Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hc)
 have key (σ:ℝ) (h1:1<σ) (h2:σ<1+ε):
     ‖deriv zeta σ/zeta σ‖≤(σ-1)⁻¹+c:=by
   have e:‖((σ:ℂ)-1)⁻¹‖=(σ-1)⁻¹:=by
     rw [norm_inv,← ofReal_one,← ofReal_sub,normReal,normNn arith]
   have:=@h σ (by rw [distEq,← ofReal_one,← ofReal_sub,normReal,
     normNn arith];linarith) (by simpa using h1.ne')
   simp only [Pi.sub_apply,Pi.div_apply,Pi.neg_apply,Pi.one_apply,norm_one,mulOne] at this
   have h3:=norm_sub_norm_le (-deriv zeta σ/zeta σ) ((σ:ℂ)-1)⁻¹
   rw [neg_div] at this h3
   rw [norm_neg,e] at h3
   linarith
 refine ⟨(ε/2)⁻¹+|c|,posR,fun σ0 t hσ↦?_⟩
 have:=le_abs_self c
 rcases le_or_gt σ0 (1+ε/2) with h' | h'
 · linarith [zz03 σ0 σ0 t hσ leRfl,key σ0 hσ arith,
     inv_nonneg.mpr (by linarith:0≤ε/2)]
 · have:=key (1+ε/2) arith arith
   rw [add_sub_cancel_left] at this
   linarith [zz03 (1+ε/2) σ0 t arith h'.le,
     inv_nonneg.mpr (by linarith:0≤σ0-1)]
def derivHyp (n1 n2:ℝ):Prop:=∃ (A:ℝ) (_:A∈Ioc 0 (1/2))
 (C:ℝ) (_:0<C),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Ici (1-A/ln |t|^n1)),‖deriv zeta (σ+t*I)/zeta (σ+t*I)‖≤
     C*ln |t|^n2
lemma zzbf:derivHyp 9 9:=by
 obtain ⟨A,hA,C,hC,h₁⟩:=zetaDBnd
 obtain ⟨D,hD,h₂⟩:=zz7p
 refine ⟨A,hA,(1+C+D)*A⁻¹,by have:=hA.1;positivity,fun σ t ht hσ↦?_⟩
 have hL:0<ln |t|^(9:ℝ):=
   one_pos.trans ((logt_gt_one ht.le).trans_le (zz3i (logt_gt_one ht.le)))
 have hA1:1≤A⁻¹:=(one_le_inv₀ hA.1).mpr (by linarith [hA.2])
 have hAL:1≤A⁻¹*ln |t|^(9:ℝ):=by
   nlinarith [(logt_gt_one ht.le).trans_le (zz3i (logt_gt_one ht.le))]
 have h5:=mulMonoL (le_mul_of_one_le_left hL.le hA1) hC.le
 have h6:=le_mul_of_one_le_right hD hAL
 rcases lt_or_ge σ (1+A/ln |t|^(9:ℝ)) with h | h
 · linarith [h₁ σ t ht ⟨hσ,h⟩]
 have h3:=h₂ σ t (by linarith [div_pos hA.1 hL])
 rw [neg_div,norm_neg] at h3
 have h4:(σ-1)⁻¹≤A⁻¹*ln |t|^(9:ℝ):=by
   rw [← div_eq_inv_mul,← inv_div];exact inv_anti₀ (div_pos hA.1 hL) arith
 linarith [mul_pos hC (one_pos.trans_le hAL)]
end PNT_ZetaBounds
section PNT_SmoothExistence
open MeasureTheory Set Real
open scoped ContDiff
lemma zz4v {a b c d:ℝ} (h1:a<b) (h3:c<d):
   ∃ Ψ:ℝ→ℝ,(ContDiff ℝ ∞ Ψ)∧(HasCompactSupport Ψ)∧
   Set.indicator (Set.Icc b c) 1≤Ψ∧Ψ≤Set.indicator (Set.Ioo a d) 1∧
   (Function.support Ψ=Set.Ioo a d):=by
 have:=exists_contMDiff_zero_iff_one_iff_of_isClosed (n:=⊤)
   (modelWithCornersSelf ℝ ℝ) (s:=Set.Iic a∪Set.Ici d) (t:=Set.Icc b c)
   (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
   (by
     simp_rw [Set.disjoint_union_left,Set.disjoint_iff,Set.subset_def,
       Set.mem_inter_iff,Set.mem_Iic,Set.mem_Icc,Set.mem_empty_iff_false,
       and_imp,imp_false,not_le,Set.mem_Ici]
     constructor <;> intros <;> linarith)
 obtain ⟨Ψ,hΨSmooth,hΨrange,hΨ0,hΨ1⟩:=this
 simp only [Set.mem_union,Set.mem_Iic,Set.mem_Ici,Set.mem_Icc] at*
 use Ψ
 simp only [range_subset_iff,mem_Icc] at hΨrange
 refine ⟨ContMDiff.contDiff hΨSmooth,?_,?_,?_,?_⟩
 · apply HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc a d) isCompact_Icc
   simp only [supportSubIff,ne_eq,mem_Icc,← hΨ0,not_or]
   bound
 · apply Set.indicator_le'
   · intro x hx
     rw [hΨ1 x |>.mp,Pi.one_apply]
     simpa using hx
   · exact fun x _↦(hΨrange x).1
 · intro x
   apply Set.le_indicator_apply
   · exact fun _↦(hΨrange x).2
   · intro hx
     rw [← hΨ0 x |>.mp]
     simpa [-not_and,mem_Ioo,not_and_or,not_lt] using hx
 · ext x
   simp only [Function.mem_support,ne_eq,mem_Ioo,← hΨ0,not_or,not_le]
lemma zzbc:
   ∃ (ν:ℝ→ℝ),(ContDiff ℝ ∞ ν)∧(∀ x,0≤ν x)∧
   ν.support⊆Icc (1/2) 2∧∫ x in Ici 0,ν x/x=1:=by
 suffices h:∃ (ν:ℝ→ℝ),(ContDiff ℝ ∞ ν)∧(∀ x,0≤ν x)∧
     ν.support⊆Set.Icc (1/2) 2∧0<∫ x in Set.Ici 0,ν x/x by
   obtain ⟨ν,hν,hνnonneg,hνsupp,hνpos⟩:=h
   let c:=(∫ x in Ici 0,ν x/x)
   use fun y↦ν y/c
   refine ⟨hν.div_const c,fun y↦divNN (hνnonneg y) (leLt hνpos),?_,?_⟩
   · rw [Function.support_div,Function.support_const (ne_of_lt hνpos).symm,inter_univ]
     convert hνsupp
   · simp only [div_right_comm _ c _,integral_div c,div_self <| neGt hνpos,c]
 have:=zz4v (a:=1/2) (b:=1) (c:=3/2) (d:=2)
   arith arith
 obtain ⟨ν,hνContDiff,_,hν0,hν1,hνSupport⟩:=this
 use ν,hνContDiff
 unfold indicator at hν0 hν1
 simp only [mem_Icc,Pi.one_apply,Pi.le_def,mem_Ioo] at hν0 hν1
 simp only [hνSupport,subset_def,mem_Ioo,mem_Icc,and_imp]
 split_ands
 · exact fun x↦leTrans (by simp [apply_ite]) (hν0 x)
 · exact fun y hy hy'↦⟨arith,arith⟩
 · rw [integral_pos_iff_support_of_nonneg]
   · simp only [Function.support_div,measurableSet_Ici,Measure.restrict_apply',
       hνSupport,Function.support_id']
     have:(Ioo (1/2:ℝ) 2∩{0}ᶜ∩Ici 0)=Ioo (1/2) 2:=by
       ext x
       simp only [oneDiv,mem_inter_iff,mem_Ioo,mem_compl_iff,memSingIff,mem_Ici]
       bound
     simp only [this,volume_Ioo,ENNReal.ofReal_pos,sub_pos,gt_iff_lt]
     linarith
   · simp_rw [Pi.le_def,Pi.zero_apply]
     intro y
     by_cases h:y∈Function.support ν
     · apply divNN <| leTrans (by simp [apply_ite]) (hν0 y)
       rw [hνSupport,mem_Ioo] at h
       linarith [h.left]
     · simp only [Function.mem_support,ne_eq,not_not] at h
       simp [h]
   · have:(fun x↦ν x/x).support⊆Icc (1/2) 2:=by
       rw [Function.support_div,hνSupport]
       exact (inter_subset_left).trans Ioo_subset_Icc_self
     apply (integrableOn_iff_integrable_of_support_subset this).mp
     apply ContinuousOn.integrableOn_compact isCompact_Icc
     apply hνContDiff.continuous.continuousOn.div contOnId ?_
     simp only [mem_Icc,ne_eq,and_imp,id_eq]
     intros;linarith
end PNT_SmoothExistence
section PNT_MellinCalculus
open scoped ContDiff
lemma MeasureTheory.setIntegral_integral_swap {α:Type*} {β:Type*} {E:Type*}
   [MeasurableSpace α] [MeasurableSpace β] {μ:MeasureTheory.Measure α}
   {ν:MeasureTheory.Measure β} [NormedAddCommGroup E]
   [MeasureTheory.SigmaFinite ν] [NormedSpace ℝ E] [MeasureTheory.SigmaFinite μ]
   (f:α→β→E) {s:Set α} {t:Set β}
   (hf:IntegrableOn (f.uncurry) (s×ˢ t) (μ.prod ν)):
   (∫ (x:α) in s,∫ (y:β) in t,f x y ∂ν ∂μ)
     =∫ (y:β) in t,∫ (x:α) in s,f x y ∂μ ∂ν:=by
 apply integral_integral_swap
 convert hf.integrable
 exact Measure.prod_restrict s t
open Complex Topology Filter Real MeasureTheory Set
variable {𝕂:Type*} [RCLike 𝕂]
lemma MeasureTheory.integral_comp_mul_right_I0i_haar
   (f:ℝ→𝕂) {a:ℝ} (ha:0<a):
   ∫ (y:ℝ) in Ioi 0,f (y*a)/y=∫ (y:ℝ) in Ioi 0,f y/y:=by
 have:=integral_comp_mul_right_Ioi (fun y↦f y/y) 0 ha
 simp only [RCLike.ofReal_mul,zero_mul,eq_inv_smul_iff₀ (neGt ha)] at this
 rw [← integral_smul] at this
 rw [← this,setIntCongr (by simp)]
 intro _ _
 simp only [RCLike.real_smul_eq_coe_mul]
 rw [mulComm (a:𝕂),div_mul,mul_div_assoc,div_self ?_,mulOne]
 exact (RCLike.ofReal_ne_zero).mpr <| neGt ha
lemma MeasureTheory.integral_comp_mul_left_I0i_haar
   (f:ℝ→𝕂) {a:ℝ} (ha:0<a):
   ∫ (y:ℝ) in Ioi 0,f (a*y)/y=∫ (y:ℝ) in Ioi 0,f y/y:=by
 convert integral_comp_mul_right_I0i_haar f ha using 5;ring
lemma MeasureTheory.integral_comp_rpow_I0i_haar_real (f:ℝ→ℝ) {p:ℝ} (hp:p≠0):
   ∫ (y:ℝ) in Ioi 0,|p| *f (y^p)/y=∫ (y:ℝ) in Ioi 0,f y/y:=by
 rw [← integral_comp_rpow_Ioi (fun y↦f y/y) hp,setIntCongr (by simp)]
 intro y hy
 have ypos:0<y:=mem_Ioi.mp hy
 simp only [rpow_sub_one ypos.ne',smul_eq_mul]
 field_simp
lemma MeasureTheory.integral_comp_inv_I0i_haar (f:ℝ→𝕂):
   ∫ (y:ℝ) in Ioi 0,f (1/y)/y=∫ (y:ℝ) in Ioi 0,f y/y:=by
 have:=integral_comp_rpow_Ioi (fun y↦f y/y) (p:=-1) (by simp)
 rw [← this,setIntCongr (by simp)]
 intro y hy
 have:(y:𝕂)≠0:=(RCLike.ofReal_ne_zero).mpr <| LT.lt.ne' hy
 simp only [abs_neg,abs_one,rpow_neg_one,map_inv₀,div_inv_eq_mul,
   RCLike.real_smul_eq_coe_mul,RCLike.algebraMap_eq_ofReal]
 ring_nf
 simp [field]
lemma MeasureTheory.integral_comp_div_I0i_haar
   (f:ℝ→𝕂) {a:ℝ} (ha:0<a):
   ∫ (y:ℝ) in Ioi 0,f (a/y)/y=∫ (y:ℝ) in Ioi 0,f y/y:=by
 calc
   _=∫ (y:ℝ) in Ioi 0,f (a*y)/y:=?_
   _=_:=integral_comp_mul_left_I0i_haar f ha
 convert (integral_comp_inv_I0i_haar fun y↦f (a*(1/y))).symm using 4
 · rw [mul_one_div]
 · rw [one_div_one_div]
@[simp]
lemma Function.support_abs {α:Type*} (f:α→𝕂):
   (fun x↦‖f x‖).support=f.support:=by
 simp only [support,ne_eq];simp_rw [norm_ne_zero_iff]
@[simp]
lemma Function.support_ofReal {f:ℝ→ℝ}:
   (fun x↦((f x):ℂ)).support=f.support:=by
 apply Function.support_comp_eq (g:=ofReal);simp
lemma Function.support_mul_subset_of_subset {s:Set ℝ} {f g:ℝ→𝕂}
   (fSupp:f.support⊆s):(f*g).support⊆s:=by
 simp_rw [support_mul',inter_subset,subset_union_of_subset_right fSupp]
lemma Function.support_deriv_subset_Icc {a b:ℝ} {f:ℝ→𝕂}
   (fSupp:f.support⊆Set.Icc a b):
   (deriv f).support⊆Set.Icc a b:=by
   have:=support_deriv_subset (f:=fun x↦f x)
   dsimp [tsupport] at this
   have:=subset_trans this <| closure_mono fSupp
   rwa [closure_Icc] at this
lemma SetIntegral.integral_eq_integral_inter_of_support_subset {μ:Measure ℝ}
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {s t:Set ℝ} {f:ℝ→E} (h:f.support⊆t) (ht:MeasurableSet t):
   ∫ x in s,f x ∂μ=∫ x in s∩t,f x ∂μ:=by
 rw [← setIntegral_indicator ht,indicator_eq_self.2 h]
lemma SetIntegral.integral_eq_integral_inter_of_support_subset_Icc {a b} {μ:Measure ℝ}
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {s:Set ℝ} {f:ℝ→E} (h:f.support⊆Icc a b) (hs:Icc a b⊆s):
   ∫ x in s,f x ∂μ=∫ x in Icc a b,f x ∂μ:=by
 rw [SetIntegral.integral_eq_integral_inter_of_support_subset h measurableSet_Icc,
     inter_eq_self_of_subset_right hs]
lemma intervalIntegral.norm_integral_le_of_norm_le_const' {a b C:ℝ}
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {f:ℝ→E} (hab:a≤b) (h:∀ x∈(Icc a b),‖f x‖≤C):
   ‖∫ x in a..b,f x‖≤C*|b-a|:=by
 apply normIntLeNormLeCst
 exact fun x hx↦h x <| mem_Icc_of_Ioc <| uIoc_of_le hab ▸ hx
lemma Filter.TendstoAtZero_of_support_in_Icc {a b:ℝ} (f:ℝ→𝕂) (ha:0<a)
   (fSupp:f.support⊆Set.Icc a b):
   Tends f (𝓝[>]0) (𝓝 0):=by
 apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
 filter_upwards [Ioo_mem_nhdsGT ha] with c hc;replace hc:=(mem_Ioo.mp hc).2
 have h:c∉Icc a b:=fun h↦by linarith [mem_Icc.mp h]
 convert mt (supportSubIff.mp fSupp c) h;simp
lemma Filter.TendstoAtTop_of_support_in_Icc {a b:ℝ} (f:ℝ→𝕂)
   (fSupp:f.support⊆Set.Icc a b):
   Tends f top (𝓝 0):=by
 apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
 filter_upwards [Ioi_mem_atTop b] with c hc;rw [mem_Ioi] at hc
 have h:c∉Icc a b:=fun h↦by linarith [mem_Icc.mp h]
 convert mt (supportSubIff.mp fSupp c) h;simp
lemma Filter.BigO_zero_atZero_of_support_in_Icc {a b:ℝ} (f:ℝ→𝕂) (ha:0<a)
   (fSupp:f.support⊆Set.Icc a b):
   f=O[𝓝[>] 0] fun _↦(0:ℝ):=by
 refine Eventually.isBigO ?_
 filter_upwards [Ioo_mem_nhdsGT (by linarith:(0:ℝ)<a)] with c hc
 refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
 exact fun h↦by linarith [mem_Icc.mp h,(mem_Ioo.mp hc).2]
lemma Filter.BigO_zero_atTop_of_support_in_Icc {a b:ℝ} (f:ℝ→𝕂)
   (fSupp:f.support⊆Set.Icc a b):
   f=O[top] fun _↦(0:ℝ):=by
 refine Eventually.isBigO ?_
 filter_upwards [Ioi_mem_atTop b] with c hc;replace hc:=mem_Ioi.mp hc
 refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
 exact fun h↦by linarith [mem_Icc.mp h]
lemma deriv.ofReal_comp' {f:ℝ→ℝ}:
   deriv (fun x:ℝ↦(f x:ℂ))=(fun x↦((deriv f) x:ℂ)):=
 funext fun _↦deriv.ofReal_comp
lemma zz99 (f g:ℝ→ℂ)
   (fDiff:DiffOn ℝ f (Ioi 0))
   (gDiff:DiffOn ℝ g (Ioi 0))
   (fDerivgInt:IntegrableOn (f*deriv g) (Ioi 0))
   (gDerivfInt:IntegrableOn (deriv f*g) (Ioi 0))
   (lim_at_zero:Tends (f*g) (𝓝[>] 0) (𝓝 0))
   (lim_at_inf:Tends (f*g) top (𝓝 0)):
   ∫ x in Ioi 0,f x*deriv g x=-∫ x in Ioi 0,deriv f x*g x:=by
 simpa using integral_Ioi_mul_deriv_eq_deriv_mul
   (fun x hx↦fDiff.hasDerivAt (Ioi_mem_nhds hx))
   (fun x hx↦gDiff.hasDerivAt (Ioi_mem_nhds hx))
   fDerivgInt gDerivfInt lim_at_zero lim_at_inf
lemma zz1r {a b:ℝ} (f g:ℝ→ℂ) (ha:0<a)
   (h:a≤b)
   (fSupp:f.support⊆Set.Icc a b)
   (fDiff:DiffOn ℝ f (Ioi 0))
   (gDiff:DiffOn ℝ g (Ioi 0))
   (fderivCont:ContOn (deriv f) (Ioi 0))
   (gderivCont:ContOn (deriv g) (Ioi 0)):
   ∫ x in Ioi 0,f x*deriv g x=-∫ x in Ioi 0,deriv f x*g x:=by
 have Icc_sub:Icc a b⊆Ioi 0:=(Icc_subset_Ioi_iff h).mpr ha
 have fderivSupp:=Function.support_deriv_subset_Icc fSupp
 have fgSupp:(f*g).support⊆Icc a b:=Function.support_mul_subset_of_subset fSupp
 have fDerivgInt:IntegrableOn (f*deriv g) (Ioi 0):=by
   apply (integrableOn_iff_integrable_of_support_subset <|
          Function.support_mul_subset_of_subset fSupp).mp
   exact fDiff.continuousOn.mono Icc_sub |>.mul (gderivCont.mono Icc_sub) |>.integrableOn_Icc
 have gDerivfInt:IntegrableOn (deriv f*g) (Ioi 0):=by
   apply (integrableOn_iff_integrable_of_support_subset <|
          Function.support_mul_subset_of_subset fderivSupp).mp
   exact fderivCont.mono Icc_sub |>.mul (gDiff.continuousOn.mono Icc_sub) |>.integrableOn_Icc
 have lim_at_zero:Tends (f*g) (𝓝[>]0) (𝓝 0):=
   TendstoAtZero_of_support_in_Icc (f*g) ha fgSupp
 have lim_at_inf:Tends (f*g) top (𝓝 0):=TendstoAtTop_of_support_in_Icc (f*g) fgSupp
 apply zz99 f g fDiff gDiff fDerivgInt gDerivfInt lim_at_zero lim_at_inf
def mellinConv (f g:ℝ→𝕂) (x:ℝ):𝕂:=
 ∫ y in Ioi 0,f y*g (x/y)/y
lemma zz4i (f g:ℝ→𝕂) {x:ℝ} (xpos:0<x):
   mellinConv f g x=mellinConv g f x:=by
 unfold mellinConv
 calc
   _=∫ y in Ioi 0,f (y*x)*g (1/y)/y:=?_
   _=_:=?_
 · rw [← integral_comp_mul_right_I0i_haar (fun y↦f y*g (x/y)) xpos]
   simp [div_mul_cancel_right₀ <| neGt xpos]
 · convert (integral_comp_inv_I0i_haar fun y↦f (y*x)*g (1/y)).symm using 3
   rw [one_div_one_div,mulComm,mul_comm_div,oneMul]
lemma zz8q (f g:ℝ→ℂ) (s:ℂ)
   (hf:IntegrableOn (fun x y↦f y*g (x/y)/(y:ℂ)*(x:ℂ)^(s-1)).uncurry
     (Ioi 0×ˢ Ioi 0)):
   mellin (mellinConv f g) s=mellin f s*mellin g s:=by
 dsimp [mellin,mellinConv]
 set f1:ℝ×ℝ→ℂ:=
   fun ⟨x,y⟩↦f y*g (x/y)/(y:ℂ)*(x:ℂ)^(s-1)
 calc
   _=∫ (x:ℝ) in Ioi 0,∫ (y:ℝ) in Ioi 0,f1 (x,y):=?_
   _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,f1 (x,y):=
       setIntegral_integral_swap _ hf
   _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
       f y*g (x/y)/↑y*↑x^(s-1):=rfl
   _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
       f y*g (x*y/y)/↑y*↑(x*y)^(s-1)*y:=?_
   _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
       f y*↑y^(s-1)*(g x*↑x^(s-1)):=?_
   _=∫ (y:ℝ) in Ioi 0,
       f y*↑y^(s-1)*∫ (x:ℝ) in Ioi 0,g x*↑x^(s-1):=?_
   _=_:=integral_mul_const _ _
 <;> try (rw [setIntCongr (by simp)];intro y hy;simp only [ofReal_mul])
 · simp only [integral_mul_const,f1,mulComm]
 · simp only [integral_mul_const]
   have:=integral_comp_mul_right_Ioi
     (fun x↦f y*g (x/y)/(y:ℂ)*(x:ℂ)^(s-1)) 0 hy
   have y_ne_zeroℂ:(y:ℂ)≠0:=slitPlane_ne_zero (Or.inl hy)
   field_simp at this ⊢
   simp only [ofReal_mul,oneDiv,mulZero,real_smul,ofReal_inv,field] at this ⊢
   rw [← this]
   field_simp
   congr with x
   ring_nf
 · rw [setIntCongr (by simp)]
   intro x hx
   have y_ne_zeroℝ:y≠0:=neGt (mem_Ioi.mp hy)
   have y_ne_zeroℂ:(y:ℂ)≠0:=mod_cast y_ne_zeroℝ
   field_simp
   rw [mul_cpow_ofReal_nonneg hy.le hx.le]
   ring
 · apply integral_const_mul
 · congr <;> ext <;> ring
lemma zzbe {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Set.Icc (1/2) 2)
   {s:ℂ} (hs:s≠0):
   ∫ (x:ℝ) in Ioi 0,(ν x)*(x:ℂ)^(s-1)=
   - (1/s)*∫ (x:ℝ) in Ioi 0,(deriv ν x)*(x:ℂ)^s:=by
 let g (s:ℂ):=fun (x:ℝ)↦x^s/s
 have gderiv {s:ℂ} (hs:s≠0) {x:ℝ} (hx:x∈Ioi 0):
     deriv (g s) x=x^(s-1):=by
   have:=HasDerivAt.cpow_const (c:=s) (hasDerivAt_id (x:ℂ)) (Or.inl hx)
   simp_rw [mulOne,id_eq] at this
   rw [deriv_div_const,deriv.comp_ofReal (e:=fun x↦x^s)]
   · rw [this.deriv,mul_div_right_comm,div_self hs,oneMul]
   · apply hasDerivAt_deriv_iff.mp
     simp only [this.deriv,this]
 calc
   _=∫ (x:ℝ) in Ioi 0,↑(ν x)*deriv (@g s) x:=?_
   _=-∫ (x:ℝ) in Ioi 0,deriv (fun x↦↑(ν x)) x*@g s x:=?_
   _=-∫ (x:ℝ) in Ioi 0,deriv ν x*@g s x:=?_
   _=-∫ (x:ℝ) in Ioi 0,deriv ν x*x^s/s:=by simp only [mul_div,g]
   _=_:=?_
 · rw [setIntCongr (by simp)]
   intro _ hx
   simp only [gderiv hs hx]
 · apply zz1r (ν ·) (g s)
     (a:=1/2) (b:=2) numR numR
   · simpa only [supportSubIff,ne_eq,ofReal_eq_zero]
   · exact (Differentiable.ofReal_comp_iff.mpr
       (diffν.differentiable numR)).differentiableOn
   · refine DifferentiableOn.div_const ?_ s
     intro a ha
     refine DifferentiableAt.comp_ofReal (e:=fun x↦x^s) ?_ |>.differentiableWithinAt
     apply diffAtFunId.cpow (diffAtCst s) <| by exact Or.inl ha
   · simp only [deriv.ofReal_comp']
     exact contOfR.comp (diffν.continuous_deriv numR) |>.continuousOn
   · apply ContinuousOn.congr (f:=fun (x:ℝ)↦(x:ℂ)^(s-1)) ?_
       fun x hx↦gderiv hs hx
     exact Continuous.continuousOn (by continuity) |>.cpow contOnConst (by simp)
 · congr;funext;congr
   apply (hasDerivAt_deriv_iff.mpr ?_).ofReal_comp.deriv
   exact diffν.contDiffAt.differentiableAt numR
 · simp only [negMul,neg_inj]
   conv=> lhs;rhs;intro;rw [← mul_one_div,mulComm]
   rw [integral_const_mul]
lemma MellinOfPsi {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Set.Icc (1/2) 2):
   ∃ C>0,∀ (σ1:ℝ) (_:0<σ1) (s:ℂ) (_:σ1≤ s.re) (_:s.re≤2),
   ‖mellin (fun x↦(ν x:ℂ)) s‖≤C*‖s‖⁻¹:=by
 let f:=fun (x:ℝ)↦‖deriv ν x‖
 have cont:ContOn f (Icc (1/2) 2):=
   (Continuous.comp (by continuity) <| diffν.continuous_deriv numR).continuousOn
 obtain ⟨a,_,max⟩:=isCompact_Icc.exists_isMaxOn (f:=f) numR cont
 let σ2:ℝ:=2
 let C:ℝ:=f a*2^σ2*(3/2)
 have mainBnd:∀ (σ1:ℝ),0<σ1→∀ (s:ℂ),σ1≤ s.re→s.re≤2→
     ‖mellin (fun x↦(ν x:ℂ)) s‖≤C*‖s‖⁻¹:=by
   intro σ1 σ₁pos s hs₁ hs₂
   have s_ne_zero:s≠0:=fun h↦by linarith [zero_re ▸ h ▸ hs₁]
   simp only [mellin,f,zzbe diffν suppν s_ne_zero,norm_mul,smul_eq_mul,mulComm]
   gcongr
   · simp
   calc
     _≤∫ (x:ℝ) in Ioi 0,‖(deriv ν x*(x:ℂ)^s)‖:=?_
     _=∫ (x:ℝ) in Icc (1/2) 2,‖(deriv ν x*(x:ℂ)^s)‖:=?_
     _≤‖∫ (x:ℝ) in Icc (1/2) 2,‖(deriv ν x*(x:ℂ)^s)‖‖:=
         le_abs_self _
     _≤_:=?_
   · simp_rw [norm_integral_le_integral_norm]
   · apply SetIntegral.integral_eq_integral_inter_of_support_subset_Icc
     · simp only [Function.support_abs,Function.support_mul,Function.support_ofReal]
       apply subset_trans (by apply inter_subset_left) <| Function.support_deriv_subset_Icc suppν
     · exact (Icc_subset_Ioi_iff numR).mpr numR
   · have:=intervalIntegral.norm_integral_le_of_norm_le_const' (C:=f a*2^σ2)
       (f:=fun x↦f x*‖(x:ℂ)^s‖) (a:=(1/2:ℝ)) (b:=2) numR ?_
     · simp only [normEqAbs,normReal,norm_mul] at this ⊢
       rwa [(by norm_num:|(2:ℝ)-1/2|=3/2),
           intLe numR,← integral_Icc_eq_integral_Ioc] at this
     · intro x hx;
       have f_bound:=isMaxOn_iff.mp max x hx
       have pow_bound:‖(x:ℂ)^s‖≤2^σ2:=by
         rw [normCpowEqRpRePos (by linarith [mem_Icc.mp hx])]
         have xpos:0≤x:=by linarith [(mem_Icc.mp hx).1]
         have h:=rpLeRp xpos (mem_Icc.mp hx).2 (by linarith:0≤ s.re)
         exact leTrans h <| rpowExpLe numR hs₂
       convert! mulLeMul f_bound pow_bound (norm_nonneg _) ?_ using 1 <;> simp [f]
 have Cnonneg:0≤C:=by
   have hh:=mainBnd 1 numR ((3:ℂ)/2) numR numR
   have hhh:0≤‖mellin (fun x↦(ν x:ℂ)) ((3:ℂ)/2)‖:=posR
   have hhhh:0<‖(3:ℂ)/2‖⁻¹:=numR
   have:=hhh.trans hh
   exact (mul_nonneg_iff_of_pos_right hhhh).mp this
 by_cases CeqZero:C=0
 · refine ⟨1,arith,?_⟩
   intro ε εpos s hs₁ hs₂
   have:=mainBnd ε εpos s hs₁ hs₂
   rw [CeqZero,zero_mul] at this
   have:0≤1*‖s‖⁻¹:=posR
   linarith
 · exact ⟨C,lt_of_le_of_ne Cnonneg fun a↦CeqZero (id (Eq.symm a)),mainBnd⟩
def spikeD (ν:ℝ→ℝ) (ε:ℝ):ℝ→ℝ:=
 fun x↦ν (x^(1/ε))/ε
lemma spikeDMass {ν:ℝ→ℝ} (mass1:∫ x in Ioi 0,ν x/x=1) {ε:ℝ}
   (εpos:0<ε):∫ x in Ioi 0,((spikeD ν ε) x)/x=1:=
 calc
   _=∫ (x:ℝ) in Ioi 0,(|1/ε| *x^(1/ε-1)) •
     ((fun z↦(ν z)/z) (x^(1/ε))):=by
     apply setIntegral_congr_ae measIoi
     filter_upwards with x hx
     simp only [smul_eq_mul,absPos (one_div_pos.mpr εpos)]
     symm;calc
       _=(ν (x^(1/ε))/x^(1/ε))*x^(1/ε-1)*(1/ε):=ringR
       _=_:=by rw [rpow_sub hx,rpOne]
       _=(ν (x^(1/ε))/x^(1/ε)*x^(1/ε)/x)*(1/ε):=ringR
       _=_:=by rw [div_mul_cancel₀ _ (neGt (rpowPos hx (1/ε)))]
       _=(ν (x^(1/ε))/ε/x):=ringR
   _=1:=by
     rw [integral_comp_rpow_Ioi (fun z↦(ν z)/z),← mass1]
     simp only [ne_eq,div_eq_zero_iff,one_ne_zero,εpos.ne',or_self,not_false_eq_true]
lemma zz9t {ν:ℝ→ℝ} {ε:ℝ} (εpos:0<ε)
   (suppν:ν.support⊆Icc (1/2) 2):
   (fun x↦if x<0 then 0 else spikeD ν ε x).support⊆Icc (2^(-ε)) (2^ε):=by
 unfold spikeD
 simp only [oneDiv,supportSubIff,ne_eq,ite_eq_left_iff,not_lt,div_eq_zero_iff,
   not_forall,exists_prop,mem_Icc,and_imp]
 intro x hx h;push Not at h
 have:=suppν <| Function.mem_support.mpr h.1
 simp only [oneDiv,mem_Icc] at this
 have hl:=(le_rpow_inv_iff_of_pos numR hx εpos).mp this.1
 rw [inv_rpow numR ε,← rpNeg numR] at hl
 refine ⟨hl,(rpow_inv_le_iff_of_pos ?_ numR εpos).mp this.2⟩
 linarith [(by apply rpowNN numR:0≤(2:ℝ)^(-ε))]
lemma spikeDSupport' {ν:ℝ→ℝ} {ε x:ℝ} (εpos:0<ε) (xnonneg:0≤x)
   (suppν:ν.support⊆Icc (1/2) 2):
   spikeD ν ε x≠0→x∈Icc (2^(-ε)) (2^ε):=by
 intro h
 have:(fun x↦if x<0 then 0 else spikeD ν ε x) x=spikeD ν ε x:=by
   simp [xnonneg]
 rw [← this] at h
 exact (supportSubIff.mp <| zz9t εpos suppν) _ h
lemma zz6n {ν:ℝ→ℝ} {ε x:ℝ} (εpos:0<ε) (xnonneg:0≤x)
   (suppν:ν.support⊆Icc (1/2) 2):
   x∉Icc (2^(-ε)) (2^ε)→spikeD ν ε x=0:=by
 contrapose!;exact spikeDSupport' εpos xnonneg suppν
lemma spikeDCont {ν:ℝ→ℝ} {ε:ℝ} (εpos:0<ε)
   (diffν:ContDiff ℝ 1 ν):Cont (fun x↦spikeD ν ε x):=by
 apply diffν.continuous.comp (g:=ν) _ |>.div_const
 exact contId.rpow_const fun _↦Or.inr <| divNN numR εpos.le
lemma zzag {ν:ℝ→ℝ} {ε:ℝ} (εpos:0<ε)
   (diffν:ContDiff ℝ 1 ν):Cont (fun x↦(spikeD ν ε x:ℂ)):=
 contOfR.comp <| spikeDCont εpos diffν
lemma zzc3 (ν:ℝ→ℝ) {ε:ℝ} (εpos:ε>0) (s:ℂ):
   mellin (fun x↦(spikeD ν ε x:ℂ)) s=mellin (fun x↦(ν x:ℂ)) (ε*s):=by
 unfold spikeD
 push_cast
 rw [mellin_div_const,mellin_comp_rpow (fun x↦(ν x:ℂ)),absNn posR]
 simp only [oneDiv,inv_inv,ofReal_inv,div_inv_eq_mul,real_smul]
 rw [mul_div_cancel_left₀ _ (ne_zero_of_re_pos εpos)]
 ring_nf
lemma zz6l {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Set.Icc (1/2) 2)
   (mass1:∫ x in Set.Ioi 0,ν x/x=1):
   (fun (ε:ℝ)↦(mellin (fun x↦(ν x:ℂ)) ε)-1)=O[𝓝[>]0] id:=by
 have diff:DifferentiableWithinAt ℝ
     (fun (ε:ℝ)↦mellin (fun x↦(ν x:ℂ)) ε-1) (Ioi 0) 0:=by
   apply diffWithin
   simp only [(diffAtCst _).fun_sub_iff_left]
   refine DifferentiableAt.comp_ofReal ?_
   refine mellin_differentiableAt_of_isBigO_rpow (a:=1) (b:=-1) ?_ ?_ (by simp) ?_ (by simp)
   · apply (Continuous.continuousOn ?_).locallyIntegrableOn (by simp)
     have:=diffν.continuous;continuity
   · apply transLe (g':=fun _↦(0:ℝ)) ?_ (by simp)
     apply BigO_zero_atTop_of_support_in_Icc (a:=1/2) (b:=2)
     rwa [ν.support_ofReal]
   · apply transLe (g':=fun _↦(0:ℝ)) ?_ (by simp)
     apply BigO_zero_atZero_of_support_in_Icc (a:=1/2) (b:=2) (ha:=numR)
     rwa [ν.support_ofReal]
 have:=ofReal_zero ▸ diff.isBigO_sub
 simp only [sub_sub_sub_cancel_right,sub_zero] at this
 convert! this using 1
 simp only [mellin,zero_sub,cpow_neg_one,smul_eq_mul]
 funext ε
 congr 1
 symm
 calc (∫ (t:ℝ) in Ioi 0,(↑t)⁻¹*↑(ν t):ℂ)
     =∫ (t:ℝ) in Ioi 0,((ν t/t:ℝ):ℂ):=
       integral_congr_ae (Filter.Eventually.of_forall fun t=> by push_cast;ring)
   _=((∫ t in Ioi 0,ν t/t:ℝ):ℂ):=integral_ofReal
   _=1:=by rw [mass1,ofReal_one]
lemma MellinOf1 (s:ℂ) (h:s.re>0):
   mellin ((fun x↦if 0<x∧x≤1 then 1 else 0)) s=1/s:=by
 convert (hasMellin_one_Ioc h).right
 congr
 simp [indicator]
def smoothF (ν:ℝ→ℝ) (ε:ℝ):ℝ→ℝ:=
 mellinConv (fun x↦if 0<x∧x≤1 then 1 else 0) (spikeD ν ε)
lemma zz1n {ε:ℝ} (εpos:0<ε):
   (1-2^(-ε))/ε<ln 2:=by
 apply (div_lt_iff₀' εpos).mpr
 have:1-1/(2:ℝ)^ε=((2:ℝ)^ε-1)/(2:ℝ)^ε:=by
   rw [sub_div,div_self posR]
 rw [← Real.log_rpow numR,rpNeg numR,inv_eq_one_div (2^ε),this]
 set c:=(2:ℝ)^ε
 have hc:1<c:=by
   rw [← rpow_zero (2:ℝ)]
   apply Real.rpow_lt_rpow_of_exponent_lt numR εpos
 apply (div_lt_iff₀' posR).mpr <| lt_sub_iff_add_lt'.mp ?_
 let f:=(fun x↦x*ln x-x)
 rw [(by simp [f]:-1=f 1),(by simp [f]:c*Real.log c-c=f c)]
 have mono:StrictMonoOn f <| Ici 1:=by
   refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
   · apply contOnId.mul (contOnId.log ?_) |>.sub contOnId
     intro x hx;simp only [mem_Ici] at hx;simp only [id_eq,ne_eq];linarith
   · intro x hx;simp only [nonempty_Iio,interior_Ici',mem_Ioi] at hx
     dsimp only [f]
     rw [deriv_fun_sub,deriv_fun_mul,Real.deriv_log,deriv_id'',oneMul,mul_inv_cancel₀]
     · simp [logPos hx]
     · linarith
     · simp only [diffAtFunId]
     · simp only [differentiableAt_log_iff,ne_eq];linarith
     · exact diffAtFunId.mul <| diffAtFunId.log arith
     · simp only [diffAtFunId]
 exact mono (by rw [mem_Ici]) (mem_Ici.mpr <| leLt hc) hc
lemma zz4a {x ε:ℝ} (hx:x≤1-ln 2*ε) (εpos:0<ε):
   x<2^(-ε):=by
 calc
   x≤1-ln 2*ε:=hx
   _<2^(-ε):=?_
 rw [sub_lt_iff_lt_add,add_comm,← sub_lt_iff_lt_add]
 exact (div_lt_iff₀ εpos).mp <| zz1n εpos
lemma zz6j {ν:ℝ→ℝ} (suppν:ν.support⊆Icc (1/2) 2)
   (mass1:∫ x in Ioi 0,ν x/x=1):
   ∃ (c:ℝ),0<c∧c=ln 2∧
     ∀ (ε x) (_:0<ε),0<x→x≤1-c*ε→smoothF ν ε x=1:=by
 set c:=ln 2;use c
 refine ⟨logPos numR,rfl,?_⟩
 intro ε x εpos xpos hx
 have hx2:=zz4a hx εpos
 rewrite [← spikeDMass mass1 εpos]
 unfold smoothF mellinConv
 calc
   _=∫ (y:ℝ) in Ioi 0,
       indicator (Ioc 0 1) (fun y↦spikeD ν ε (x/y)/↑y) y:=?_
   _=∫ (y:ℝ) in Ioi 0,spikeD ν ε (x/y)/y:=?_
   _=_:=integral_comp_div_I0i_haar (fun y↦spikeD ν ε y) xpos
 · rw [setIntCongr (by simp)]
   intro y hy
   by_cases h:y≤1 <;> simp [indicator,mem_Ioi.mp hy,h]
 · rw [setIntCongr (by simp)]
   intro y hy
   have:y≠0:=by
     rintro rfl
     simp at hy
   simp only [indicator_apply_eq_self,mem_Ioc,not_and,not_le,div_eq_zero_iff,this,or_false]
   intro hy2;replace hy2:=hy2 <| mem_Ioi.mp hy
   apply zz6n εpos ?_ suppν
   · simp only [mem_Icc,not_and,not_le];intro
     linarith [(by apply (div_lt_iff₀ arith).mpr;nlinarith:x/y<2^(-ε))]
   · rw [leDiv arith,zero_mul];exact xpos.le
lemma zz4b {x ε:ℝ} (hx:1+(2*ln 2)*ε≤x)
   (hε:ε∈Ioo 0 1):
   2^ε<x:=by
 calc
   x≥1+(2*ln 2)*ε:=hx
   _>2^ε:=?_
 refine lt_add_of_sub_left_lt <| (div_lt_iff₀ hε.1).mp ?_
 calc
   2*ln 2>2*(1-2^(-ε))/ε:=?_
   _>2^ε*(1-2^(-ε))/ε:=?_
   _=(2^ε-1)/ε:=?_
 · field_simp
   exact zz1n hε.1
 · have:(2:ℝ)^ε<2:=by
     have h:=rpow_lt_rpow_of_exponent_lt (x:=2) numR hε.2
     rwa [rpOne] at h
   have pos:0<(1-2^(-ε))/ε:=by
     refine div_pos ?_ hε.1
     rw [sub_pos]
     have h:=rpow_lt_rpow_of_exponent_lt (x:=2) numR (neg_lt_zero.mpr hε.1)
     rwa [Real.rpow_zero] at h
   have:=(mul_lt_mul_iff_left₀ pos).mpr this
   ring_nf at this ⊢
   exact this
 · have:(2:ℝ)^ε*(2:ℝ)^(-ε)=(2:ℝ)^(ε-ε):=by
     rw [← rpAdd numR,add_neg_cancel,sub_self]
   conv=> lhs;lhs;ring_nf;rhs;simp [this]
lemma zz42 {x y ε:ℝ} (hε:ε∈Ioo 0 1) (hy:y∈Ioc 0 1)
 (hx2:2^ε<x):
   2<(x/y)^(1/ε):=by
 obtain ⟨εpos,ε1⟩:=hε
 obtain ⟨ypos,y1⟩:=hy
 calc
   _>(2^ε/y)^(1/ε):=?_
   _=2/y^(1/ε):=?_
   _≥2/y:=?_
   _≥2:=?_
 · rw [gt_iff_lt,div_rpow,div_rpow,lt_div_iff₀,mul_comm_div,div_self,mulOne]
   <;> try positivity
   · exact rpow_lt_rpow posR hx2 posR
   · exact LT.lt.le <| lt_trans posR hx2
 · rw [div_rpow,← rpMul,mul_div_cancel₀ 1 <| neGt εpos,rpOne] <;> positivity
 · have:y^(1/ε)≤y:=by
     nth_rewrite 2 [← rpOne y]
     exact rpow_le_rpow_of_exponent_ge ypos y1 (by linarith [one_lt_one_div εpos ε1])
   have pos:0<y^(1/ε):=rpowPos ypos _
   rw [ge_iff_le,divLe,div_mul_eq_mul_div,le_div_iff₀',mulComm] <;> try linarith
 · rw [ge_iff_le,leDiv <| ypos];exact (mul_le_iff_le_one_right zero_lt_two).mpr y1
lemma zz13 {ν:ℝ→ℝ} (suppν:ν.support⊆Icc (1/2) 2):
   ∃ (c:ℝ),0<c∧c=2*ln 2∧
     ∀ (ε x) (_:ε∈Ioo 0 1),1+c*ε≤x→smoothF ν ε x=0:=by
 set c:=2*ln 2;use c
 constructor
 · simp only [c,zero_lt_two,mul_pos_iff_of_pos_left];exact logPos numR
 constructor
 · rfl
 intro ε x hε hx
 have hx2:=zz4b hx hε
 unfold smoothF mellinConv
 simp only [ite_mul,oneMul,zero_mul,RCLike.ofReal_real_eq_id,id_eq]
 apply setIntegral_eq_zero_of_forall_eq_zero
 intro y hy
 have ypos:=mem_Ioi.mp hy
 by_cases y1:y≤1
 swap
 · simp [ypos,y1]
 simp only [mem_Ioi.mp hy,y1,and_self,↓reduceIte,div_eq_zero_iff];left
 apply zz6n hε.1 ?_ suppν
 on_goal 1=>
   simp only [mem_Icc,not_and,not_le]
 on_goal 2=>
   suffices h:2^ε<x/y by
     linarith [(by apply rpowPos numR:0<(2:ℝ)^ε)]
 all_goals
 try intro
 have:x/y=((x/y)^(1/ε))^ε:=by
   rw [← rpMul]
   simp only [oneDiv,inv_mul_cancel₀ (neGt hε.1),rpOne]
   apply div_nonneg_iff.mpr;left;
   exact ⟨(leTrans (rpowPos numR ε).le) hx2.le,ypos.le⟩
 rw [this]
 refine rpow_lt_rpow numR ?_ hε.1
 exact zz42 hε ⟨ypos,y1⟩ hx2
lemma zz2w {ν:ℝ→ℝ} (νnonneg:∀ x>0,0≤ν x)
    {x ε:ℝ} (xpos:0<x) (εpos:0<ε):
   0≤ spikeD ν ε x:=by
 dsimp [spikeD]
 have:0<x^(1/ε):=posR
 have:0≤ν (x^(1/ε)):=νnonneg _ this
 positivity
lemma zz50 {f g:ℝ→ℝ} (f_nonneg:∀ x>0,0≤f x)
   (g_nn:∀ x>0,0≤g x) {x:ℝ} (xpos:0<x):
   0≤ mellinConv f g x:=by
 dsimp [mellinConv]
 apply MeasureTheory.setIntegral_nonneg
 · exact measIoi
 · intro y ypos;simp only [mem_Ioi] at ypos
   have:0≤f y:=f_nonneg _ ypos
   have:0<x/y:=posR
   have:0≤g (x/y):=g_nn _ this
   positivity
lemma zz6p {ν:ℝ→ℝ} (νnonneg:∀ x>0,0≤ν x) {ε x:ℝ}
   (xpos:0<x) (εpos:0<ε):0≤ smoothF ν ε x:=by
 dsimp [smoothF]
 apply zz50 ?_ ?_ xpos
 · intro y hy;by_cases h:y≤1 <;> simp [h,hy]
 · intro y ypos;exact zz2w νnonneg ypos εpos
lemma zzar {x ε:ℝ} {ν:ℝ→ℝ} (xpos:0<x) (εpos:0<ε)
   (mass1:∫ x in Ioi 0,ν x/x=1):
   ∫ (y:ℝ) in Ioi 0,ν ((x/y)^(1/ε))/ε/y=1:=by
   calc
     _=∫ (y:ℝ) in Ioi 0,(ν (y^(1/ε))/ε)/y:=?_
     _=∫ (y:ℝ) in Ioi 0,ν y/y:=?_
     _=1:=mass1
   · have:=integral_comp_div_I0i_haar (fun y↦ν ((x/y)^(1/ε))/ε) xpos
     convert! this.symm using 1
     congr;funext y;congr;field_simp [mulComm]
   · have:=integral_comp_rpow_I0i_haar_real (fun y↦ν y) (one_div_ne_zero εpos.ne')
     rw [← this,absPos <| one_div_pos.mpr εpos]
     field_simp
lemma zz85 {ν:ℝ→ℝ} (νnonneg:∀ x>0,0≤ν x)
   (mass1:∫ x in Ioi 0,ν x/x=1) {ε:ℝ} (εpos:0<ε) {x:ℝ} (xpos:0<x):
   smoothF ν ε x≤1:=by
 unfold smoothF mellinConv spikeD
 have:=zzar xpos εpos mass1
 calc
   _=∫ (y:ℝ) in Ioi 0,
       (fun y↦if y∈Ioc 0 1 then 1 else 0) y*(ν ((x/y)^(1/ε))/ε/y):=?_
   _≤∫ (y:ℝ) in Ioi 0,(ν ((x/y)^(1/ε))/ε)/y:=?_
   _=1:=this
 · rw [setIntCongr (by simp)]
   simp only [ite_mul,oneMul,zero_mul,RCLike.ofReal_real_eq_id,id_eq,mem_Ioc]
   intro y hy;aesop
 · refine setIntegral_mono_on ?_ (integrable_of_integral_eq_one this) (by simp) ?_
   · refine integrable_of_integral_eq_one this |>.bdd_mul ?_
       (aeAll _ <| by aesop)
     have:(fun x↦if 0<x∧x≤1 then 1 else 0)=
         indicator (Ioc 0 1) (1:ℝ→ℝ):=by
       aesop
     simp only [mem_Ioc,this,measurableSet_Ioc,aestronglyMeasurable_indicator_iff]
     exact aestronglyMeasurable_one
   · simp only [ite_mul,oneMul,zero_mul]
     intro y hy
     by_cases h:y≤1
     · aesop
     field_simp
     simp only [mem_Ioc,h,and_false,↓reduceIte,oneDiv,mulZero]
     simp only [mem_Ioi] at hy
     apply divNN
     · apply νnonneg;exact rpowPos (div_pos xpos <| mem_Ioi.mp hy) _
     · positivity
lemma mellin1a {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Icc (1/2) 2)
   {ε:ℝ} (εpos:0<ε) {s:ℂ} (hs:0<s.re):
   mellin (fun x↦(smoothF ν ε x:ℂ)) s=
     s⁻¹*mellin (fun x↦(ν x:ℂ)) (ε*s):=by
 let f':ℝ→ℂ:=fun x↦spikeD ν ε x
 let f:ℝ→ℂ:=fun x↦spikeD ν ε x/x
 let g:ℝ→ℂ:=fun x↦if 0<x∧x≤1 then 1 else 0
 let F:ℝ×ℝ→ℂ:=Function.uncurry fun x y↦f y*g (x/y)*(x:ℂ)^(s-1)
 let S:={⟨x,y⟩:ℝ×ℝ | 0<x∧x≤y∧2^(-ε)≤y∧y≤2^ε}
 let F':ℝ×ℝ→ℂ:=piecewise S (fun ⟨x,y⟩↦f y*(x:ℂ)^(s-1))
    (fun _↦0)
 let Tx:=Ioc 0 ((2:ℝ)^ε)
 let Ty:=Icc ((2:ℝ)^(-ε)) ((2:ℝ)^ε)
 have Seq:S=(Tx×ˢ Ty)∩{(x,y):ℝ×ℝ | x≤y}:=by
   ext ⟨x,y⟩;constructor
   · exact fun h↦⟨⟨⟨h.1,leTrans h.2.1 h.2.2.2⟩,⟨h.2.2.1,h.2.2.2⟩⟩,h.2.1⟩
   · exact fun h↦⟨h.1.1.1,⟨h.2,h.1.2.1,h.1.2.2⟩⟩
 have SsubI:S⊆Ioi 0×ˢ Ioi 0:=
   fun z hz↦⟨hz.1,ltLtLe (by apply rpowPos;norm_num) hz.2.2.1⟩
 have SsubT:S⊆Tx×ˢ Ty:=by simp_rw [Seq,inter_subset_left]
 have Smeas:MeasurableSet S:=by
   rw [Seq];apply MeasurableSet.inter ?_ <| measurableSet_le measurable_fst measurable_snd
   simp [measurableSet_prod,Tx,Ty]
 have int_F:IntegrableOn F (Ioi 0×ˢ Ioi 0):=by
   apply IntegrableOn.congr_fun (f:=F') ?_ ?_ (by simp [measurableSet_prod]);swap
   · simp only [F,F',f,g,mul_ite,mulOne,mulZero]
     intro ⟨x,y⟩ hz
     by_cases hS:⟨x,y⟩∈S <;> simp only [hS,piecewise]
     <;> simp only [mem_prod,mem_Ioi,memPred,not_and,not_le,S] at hz hS
     · simp [div_pos hz.1 hz.2,(div_le_one hz.2).mpr hS.2.1]
     · by_cases hxy:x/y≤1
       swap
       · simp [hxy]
       have hy:y∉Icc (2^(-ε)) (2^ε):=by
         simp only [mem_Icc,not_and,not_le];exact hS hz.1 <| (div_le_one hz.2).mp hxy
       simp [zz6n εpos hz.2.le suppν hy]
   · apply Integrable.piecewise Smeas ?_ integrableOn_zero
     simp only [IntegrableOn,Measure.restrict_restrict_of_subset SsubI]
     apply MeasureTheory.Integrable.mono_measure ?_
     · apply MeasureTheory.Measure.restrict_mono' SsubT.eventuallyLE leRfl
     have:volume.restrict (Tx×ˢ Ty)=(volume.restrict Tx).prod (volume.restrict Ty):=by
       rw [Measure.prod_restrict,MeasureTheory.Measure.volume_eq_prod]
     erw [this];conv=> lhs;intro;rw [mulComm]
     apply MeasureTheory.Integrable.mul_prod (f:=fun x↦(x:ℂ)^(s-1))
       (μ:=Measure.restrict volume Tx)
     · simp only [Tx]
       rw [← IntegrableOn,integrableOn_Ioc_iff_integrableOn_Ioo,
         intervalIntegral.integrableOn_Ioo_cpow_iff]
       · simp [hs]
       · apply rpowPos numR
     · apply (ContinuousOn.div ?_ ?_ ?_).integrableOn_compact isCompact_Icc
       · exact (zzag εpos diffν).continuousOn
       · exact contOfR.continuousOn
       · intro x hx;simp only [mem_Icc] at hx;simp only [ofReal_ne_zero]
         linarith [(by apply rpowPos numR:(0:ℝ)<2^(-ε))]
 have:mellin (mellinConv g f') s=mellin g s*mellin f' s:=by
   rw [mulComm,← zz8q f' g s
     (by convert int_F using 1;simp only [f',F,f];field_simp)]
   dsimp [mellin];rw [setIntCongr (by simp)]
   intro x hx;simp_rw [zz4i _ _ <| mem_Ioi.mp hx]
 convert! this using 1
 · congr;funext x;convert! integral_ofReal.symm
   simp only [mellinConv,RCLike.ofReal_div,ite_mul,oneMul,zero_mul,@apply_ite ℝ ℂ,
     algebraMap.coe_zero,g];rfl
 · rw [MellinOf1 s hs,zzc3 ν εpos s]
   simp
lemma mellin1b {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Set.Icc (1/2) 2):
   ∃ (C:ℝ) (_:0<C),∀ (σ1:ℝ) (_:0<σ1)
   (s) (_:σ1≤ s.re) (_:s.re≤2) (ε:ℝ) (_:0<ε) (_:ε<1),
   ‖mellin (fun x↦(smoothF ν ε x:ℂ)) s‖≤C*(ε*‖s‖^2)⁻¹:=by
 obtain ⟨C,Cpos,hC⟩:=MellinOfPsi diffν suppν
 refine ⟨C,Cpos,?_⟩
 intro σ1 σ₁pos s hs1 hs2 ε εpos hε1
 rw [mellin1a diffν suppν εpos <| lt_of_le_of_lt' hs1 σ₁pos]
 have hh1:ε*σ1≤(ε*s).re:=by
   simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
   nlinarith
 have hh2:(ε*s).re≤2:=by
   simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
   nlinarith
 calc
   ‖s⁻¹*mellin (fun x↦(ν x:ℂ)) (ε*s)‖=
       ‖s⁻¹‖*‖mellin (fun x↦(ν x:ℂ)) (ε*s)‖:=by simp
   _≤‖s⁻¹‖*(C*(ε*‖s‖)⁻¹):=by
     gcongr
     convert! hC (ε*σ1) posR (ε*s) hh1 hh2
     simp [abs_eq_self.mpr εpos.le]
   _=C*(ε*‖s‖^2)⁻¹:=by
     simp only [norm_inv,mul_inv_rev]
     ring
lemma mellin1c {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Icc (1/2) 2)
   (mass1:∫ x in Ioi 0,ν x/x=1):
   (fun ε↦mellin (fun x↦(smoothF ν ε x:ℂ)) 1-1)=O[𝓝[>]0] id:=by
 have h:=zz6l diffν suppν mass1
 rw [bigOIff] at h ⊢
 obtain ⟨c,hc⟩:=h
 use c
 filter_upwards [hc,Ioo_mem_nhdsGT (by linarith:(0:ℝ)<1)] with ε hε hε'
 rw [mellin1a diffν suppν hε'.1 (s:=1) numR]
 simp only [inv_one,mulOne,oneMul,id_eq,normEqAbs]
 exact hε
lemma zz6q {η:ℝ→ℝ}
   (diffSmoothingF:ContDiff ℝ 1 η)
   (SmoothingFpos:∀ x>0,0≤η x)
   (hηs:η.support⊆Icc (1/2) 2)
   {ε:ℝ} (εpos:0<ε) {y:ℝ} (ypos:0<y):
   ContinuousAt (fun x↦smoothF η ε x) y:=by
 apply ContinuousAt.congr
   (f:=(fun x↦mellinConv (spikeD η ε)
     (fun x↦if 0<x∧x≤1 then 1 else 0) x)) _
 · filter_upwards [lt_mem_nhds ypos] with x hx
   apply zz4i _ _ hx
 apply continuousAt_of_dominated (bound:=(fun x↦2^ε*spikeD η ε x))
 · filter_upwards [lt_mem_nhds ypos] with x hx
   apply Measurable.aestronglyMeasurable
   apply Measurable.mul
   · apply Measurable.mul
     · exact Continuous.measurable <| spikeDCont εpos diffSmoothingF
     · apply Measurable.ite _ (by fun_prop) (by fun_prop)
       apply MeasurableSet.congr (s:=Ici x) (by measurability)
       ext a
       constructor
       · intro ha
         have apos:0<a:=ltLtLe hx ha
         constructor
         · exact div_pos hx apos
         · exact (div_le_one apos).mpr ha
       · intro ha
         have:0<a:=(div_pos_iff_of_pos_left hx).mp ha.1
         exact (div_le_one this).mp ha.2
   · fun_prop
 · filter_upwards [lt_mem_nhds ypos] with x hx
   filter_upwards [ae_restrict_mem (by measurability)] with t ht
   simp only [mul_ite,mulOne,mulZero,RCLike.ofReal_real_eq_id,id_eq,norm_div,normEqAbs]
   by_cases! h:spikeD η ε t=0
   · simp [h]
   have:=spikeDSupport' εpos ht.le hηs h
   have dsnonneg:0≤ spikeD η ε t:=by
     apply zz2w <;> assumption
   calc
     _≤|spikeD η ε t|/|t|:=by
       gcongr
       · split_ifs with h
         · apply le_refl
         · exact dsnonneg
     _≤_:=by
       rw [_root_.abs_of_nonneg dsnonneg,mulComm,div_eq_mul_one_div,_root_.abs_of_pos ht]
       gcongr
       apply (one_div_le ht (by bound)).mpr
       · convert this.1 using 1
         rw [div_eq_iff posR,← rpAdd numR,neg_add_cancel,rpow_zero]
 · apply Integrable.const_mul
   apply (integrable_indicator_iff (by measurability)).mp
   apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (2^(-ε)) (2^ε)) _).mp
   · apply ContinuousOn.integrableOn_compact isCompact_Icc
     apply ContinuousOn.congr (f:=spikeD η ε)
     · apply Continuous.continuousOn
       apply spikeDCont<;> assumption
     · intro x hx
       have:x∈Ioi 0:=by
         apply mem_Ioi.mpr
         apply ltLtLe (by bound) hx.1
       rw [indicator,if_pos this]
   · unfold indicator
     simp_rw [mem_Ioi]
     apply supportSubIff.mpr
     simp only [ne_eq,ite_eq_right_iff,Classical.not_imp,mem_Icc,and_imp]
     intro x hx
     apply spikeDSupport' εpos hx.le hηs
 · have:∀ᵐ (a:ℝ) ∂volume.restrict (Ioi 0),a≠y:=by
     apply ae_iff.mpr
     simp
   filter_upwards [ae_restrict_mem (by measurability),this] with x hx hx2
   simp only [mem_Ioi] at hx
   apply ContinuousAt.div_const
   apply ContinuousAt.mul (by fun_prop)
   have:(fun x_1↦if 0<x_1/x∧x_1/x≤1 then 1 else 0)=
       (Ioc 0 x).indicator (fun _↦(1:ℝ)):=by
     ext t
     unfold indicator
     simp [div_pos_iff_of_pos_right,div_le_one₀,hx]
   rw [this]
   apply ContinuousOn.continuousAt_indicator (by fun_prop)
   simp [frontier_Ioc hx,ypos.ne',hx2.symm]
lemma zz6k {Ψ:ℝ→ℝ} {ε:ℝ} (diffΨ:ContDiff ℝ 1 Ψ)
   (suppΨ:Ψ.support⊆Icc (1/2) 2) (hε:ε∈Ioo 0 1)
   (Ψnonneg:∀ x>0,0≤Ψ x) (mass1:∫ x in Ioi 0,Ψ x/x=1)
   {s:ℂ} (hs:0<s.re):MellinConvergent (fun x↦(smoothF Ψ ε x:ℂ)) s:=by
 apply mellinConvergent_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
 · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
   apply contOnForallContAt
   exact fun x hx↦zz6q diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
 · rw [bigOIff]
   use 1
   obtain ⟨c,cpos,ceq,hc⟩:=zz13 suppΨ
   filter_upwards [evGE (1+c*ε)] with x hx
   rw [hc _ _ hε hx]
   simp only [ofReal_zero,norm_zero,negMul,oneMul,normEqAbs,abs_exp]
   bound
 · rw [bigOIff]
   use 1
   filter_upwards [eventually_mem_nhdsWithin] with x hx
   simp only [normReal,normEqAbs,neg_zero,rpow_zero,one_mem,CStarRing.norm_of_mem_unitary,
     mulOne]
   rw [_root_.abs_of_nonneg <| zz6p Ψnonneg hx hε.1]
   exact zz85 Ψnonneg mass1 hε.1 hx
lemma zz02 {Ψ:ℝ→ℝ} {ε:ℝ} (diffΨ:ContDiff ℝ 1 Ψ)
   (suppΨ:Ψ.support⊆Icc (1/2) 2) (hε:ε∈Ioo 0 1)
   (Ψnonneg:∀ x>0,0≤Ψ x) (mass1:∫ x in Ioi 0,Ψ x/x=1)
   {s:ℂ} (hs:0<s.re):
   DiffAt ℂ (mellin (fun x↦(smoothF Ψ ε x:ℂ))) s:=by
 apply mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
 · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
   apply contOnForallContAt
   exact fun x hx↦zz6q diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
 · rw [bigOIff]
   use 1
   obtain ⟨c,cpos,ceq,hc⟩:=zz13 suppΨ
   filter_upwards [evGE (1+c*ε)] with x hx
   rw [hc _ _ hε hx]
   simp only [ofReal_zero,norm_zero,negMul,oneMul,normEqAbs,abs_exp]
   bound
 · rw [bigOIff]
   use 1
   filter_upwards [eventually_mem_nhdsWithin] with x hx
   simp only [normReal,normEqAbs,neg_zero,rpow_zero,one_mem,CStarRing.norm_of_mem_unitary,
     mulOne]
   rw [_root_.abs_of_nonneg <| zz6p Ψnonneg hx hε.1]
   exact zz85 Ψnonneg mass1 hε.1 hx
end PNT_MellinCalculus
section PNT_MediumPNT
open Set Function Filter Complex Real
open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev ArithmeticFunction.vonMangoldt
namespace Chebyshev
lemma psi_eq_sum_range (x:ℝ):
   ψ x=∑ n∈Finset.range (⌊x⌋₊+1),Λ n:=by
 rw [psi_eq_sum_Icc,Nat.range_succ_eq_Icc_zero]
end Chebyshev
lemma dirichletD (s:ℂ) (hs:1<s.re):
   - deriv zeta s/zeta s=∑' n,Λ n/(n:ℂ)^s:=by
 rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
 dsimp [LSeries,LSeries.term]
 nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b:=0) ?_]
 · simp
 · have:=LSeriesSummableVonMangoldt hs
   dsimp [LSeriesSummable] at this
   convert! this;rename ℕ=> n
   by_cases h:n=0 <;> simp [LSeries.term,h]
abbrev mellinTerm
   (η:ℝ→ℝ) (ε:ℝ) (X:ℝ):ℂ→ℂ:=
 fun s↦(- deriv zeta s)/zeta s*
   mellin (fun x↦(smoothF η ε x:ℂ)) s*(X:ℂ)^s
def smooth (η:ℝ→ℝ) (ε:ℝ) (X:ℝ):ℂ:=
 VerticalIntegral' (mellinTerm η ε X) ((1:ℝ)+(ln X)⁻¹)
open ComplexConjugate
lemma zz05
   {η:ℝ→ℝ} {ε X:ℝ} (Xpos:0<X) (s:ℂ):
   mellinTerm η ε X (conj s)=
     conj (mellinTerm η ε X s):=by
 unfold mellinTerm
 simp only [map_mul,map_div₀,map_neg]
 congr
 · exact zzb4 s
 · exact riemannZeta_conj s
 · unfold mellin
   rw[← integral_conj]
   apply setIntCongr measIoi
   intro x xpos
   simp only [smul_eq_mul,map_mul,conjOfR]
   congr
   nth_rw 1 [← map_one conj]
   rw[← map_sub,Complex.cpow_conj,conjOfR]
   rw[Complex.arg_ofReal_of_nonneg xpos.le]
   exact Real.pi_ne_zero.symm
 · rw[Complex.cpow_conj,conjOfR]
   rw[Complex.arg_ofReal_of_nonneg Xpos.le]
   exact Real.pi_ne_zero.symm
open MeasureTheory
lemma zz12 {η:ℝ→ℝ}
   (diffSmoothingF:ContDiff ℝ 1 η)
   (SmoothingFpos:∀ x>0,0≤η x)
   (hηs:support η⊆Icc (1/2) 2)
   (mass1:∫ (x:ℝ) in Ioi 0,η x/x=1)
   {ε:ℝ} (εpos:0<ε) (hε1:ε<1) {σ:ℝ} (σ_gt:1<σ) (σ_le:σ≤2):
   Intg
     (fun (y:ℝ)↦mellin (fun x↦(smoothF η ε x:ℂ)) (σ+y*I)):=by
 obtain ⟨c,cpos,hc⟩:=mellin1b diffSmoothingF hηs
 apply Integrable.mono' (g:=(fun t↦c/ε*1/(1+t^2)))
 · apply Integrable.const_mul integrable_inv_one_add_sq
 · apply Continuous.aestronglyMeasurable
   apply continuous_iff_continuousAt.mpr
   intro x
   have:=zz02 diffSmoothingF hηs ⟨εpos,hε1⟩
     SmoothingFpos mass1 (s:=σ+x*I) (by simp only [add_re,ofReal_re,mul_re,I_re,
       mulZero,ofReal_im,I_im,mulOne,sub_self,addZero];linarith) |>.continuousAt
   fun_prop
 · filter_upwards [] with t
   calc
     _≤c/ε*1/(σ^2+t^2):=by
       convert hc (σ/2) arith (σ+t*I) (by simp only [add_re,ofReal_re,mul_re,
         I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,addZero,half_le_self_iff];linarith)
         (by simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
           sub_self,addZero];linarith) ε εpos hε1 using 1
       simp only [mulOne,sqNorm,normSq_apply,add_re,ofReal_re,mul_re,I_re,
         mulZero,ofReal_im,I_im,sub_self,addZero,add_im,mul_im,zero_add,mul_inv_rev]
       ring_nf
     _≤_:=by
       gcongr;nlinarith
lemma zz2q {η:ℝ→ℝ}
   (diffSmoothingF:ContDiff ℝ 1 η)
   (SmoothingFpos:∀ x>0,0≤η x)
   (hηs:support η⊆Icc (1/2) 2)
   (mass1:∫ (x:ℝ) in Ioi 0,η x/x=1) {X:ℝ}
   (X_pos:0<X) {ε:ℝ} (εpos:0<ε)
   (hε1:ε<1) {σ:ℝ} (σ_gt:1<σ) (σ_le:σ≤2):
   ∫ (t:ℝ),
     ∑' (n:ℕ),(mangoldt n)/(n:ℂ)^(σ+t*I)*
       mellin (fun x↦↑(smoothF η ε x)) (σ+t*I)*(X:ℂ)^(σ+t*I)=
   ∑' (n:ℕ),
     ∫ (t:ℝ),(mangoldt n)/(n:ℂ)^(σ+↑t*I)*
       mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*(X:ℂ)^(σ+t*I):=by
 have cont_mellin_smooth:Cont fun (a:ℝ)↦
     mellin (fun x↦(smoothF η ε x:ℂ)) (σ+↑a*I):=by
   rw [← continuousOn_univ]
   refine ContinuousOn.comp' ?_ ?_ ?_ (t:={z:ℂ | 0<z.re })
   · refine contOnForallContAt ?_
     intro z hz
     exact (zz02 diffSmoothingF hηs ⟨εpos,hε1⟩
       SmoothingFpos mass1 hz).continuousAt
   · fun_prop
   · simp only [mapsTo_univ_iff,memPred,add_re,ofReal_re,mul_re,I_re,mulZero,
       ofReal_im,I_im,mulOne,sub_self,addZero,forall_const];linarith
 have abs_two:∀ a:ℝ,∀ i:ℕ,‖(i:ℂ)^((σ:ℂ)+↑a*I)‖₊=i^σ:=by
   intro a i
   simp_rw [← norm_toNNReal]
   rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re,ofReal_re,mul_re,I_re,mulZero,
     ofReal_im,I_im,mulOne,sub_self,addZero,ne_eq];linarith)]
   simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
     addZero,Real.toNNReal_of_nonneg <| rpowNN (y:=σ) (x:=i) arith]
   norm_cast
 rw [MeasureTheory.integral_tsum]
 · have x_neq_zero:X≠0:=arith
   intro i
   by_cases i_eq_zero:i=0
   · simpa [i_eq_zero] using aestronglyMeasurable_const
   · have hc (c:ℂ) (hc:c≠0):Cont fun t:ℝ↦c^((σ:ℂ)+t*I):=
       .const_cpow (by fun_prop) (.inl hc)
     exact (((contConst.div₀ (hc _ (by simpa)) fun t↦by simp [i_eq_zero]).mul
       cont_mellin_smooth).mul (hc _ (by simpa))).aestronglyMeasurable
 · rw [← lt_top_iff_ne_top]
   simp_rw [enorm_mul,enorm_eq_nnnorm,nnnorm_div,← norm_toNNReal,
     normCpowEqRpRePos X_pos,norm_toNNReal,abs_two]
   simp only [nnnorm_real,add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
     sub_self,addZero]
   simp_rw [MeasureTheory.lintegral_mul_const' (r:=↑(X^σ).toNNReal) (hr:=by simp),
     ENNReal.tsum_mul_right]
   apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top
   conv=>
     arg 1
     arg 1
     intro i
     rw [MeasureTheory.lintegral_const_mul' (hr:=by simp)]
   rw [ENNReal.tsum_mul_right]
   apply ENNReal.mul_lt_top
   · rw [lt_top_iff_ne_top,ENNReal.tsum_coe_ne_top_iff_summable_coe]
     push_cast
     convert (LSeriesSummableVonMangoldt (s:=σ)
       (by simp only [ofReal_re];linarith)).norm
     rw [LSeries.term_def]
     split_ifs with h <;> simp[h]
   · simp_rw [← enorm_eq_nnnorm]
     rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
     exact zz12 diffSmoothingF SmoothingFpos hηs
           mass1 εpos hε1 σ_gt σ_le |>.hasFiniteIntegral
lemma zzc1 {η:ℝ→ℝ}
   (diffSmoothingF:ContDiff ℝ 1 η)
   (SmoothingFpos:∀ x>0,0≤η x)
   (hηs:Function.support η⊆Icc (1/2) 2)
   (mass1:∫ x in Ioi (0:ℝ),η x/x=1)
   {X:ℝ} (X_gt:3<X) {ε:ℝ} (εpos:0<ε) (hε1:ε<1):
   smooth η ε X=
     ∑' n,mangoldt n*smoothF η ε (n/X):=by
 dsimp [smooth,mellinTerm,VerticalIntegral',VerticalIntegral]
 set σ:ℝ:=1+(ln X)⁻¹
 have log_gt:1<ln X:=logt_gt_one X_gt.le
 have σ_gt:1<σ:=by
   simp only [σ]
   have:0<(ln X)⁻¹:=by
     simp only [inv_pos]
     linarith
   linarith
 have σ_le:σ≤2:=by
   simp only [σ]
   have:(ln X)⁻¹<1:=inv_lt_one_of_one_lt₀ log_gt
   linarith
 calc
   _=1/(2*π*I)*(I*∫ (t:ℝ),∑' n,Λ n/(n:ℂ)^(σ+↑t*I)*
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*X^(σ+↑t*I)):=?_
   _=1/(2*π*I)*(I*∑' n,∫ (t:ℝ),Λ n/(n:ℂ)^(σ+↑t*I)*
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*X^(σ+↑t*I)):=?_
   _=1/(2*π*I)*(I*∑' n,Λ n*∫ (t:ℝ),
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*
       (X/(n:ℂ))^(σ+↑t*I)):=?_
   _=1/(2*π)*(∑' n,Λ n*∫ (t:ℝ),
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*
       (X/(n:ℂ))^(σ+↑t*I)):=?_
   _=∑' n,Λ n*(1/(2*π)*∫ (t:ℝ),
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*
       (X/(n:ℂ))^(σ+↑t*I)):=?_
   _=∑' n,Λ n*(1/(2*π)*∫ (t:ℝ),
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*
       ((n:ℂ)/X)^(-(σ+↑t*I))):=?_
   _=_:=?_
 · congr;ext t
   rw [dirichletD]
   · rw [← tsum_mul_right,← tsum_mul_right]
   · simp [σ_gt]
 · congr
   exact zz2q diffSmoothingF SmoothingFpos
     hηs mass1 arith εpos hε1 σ_gt σ_le
 · field_simp;congr;ext n;rw [← MeasureTheory.integral_const_mul];congr;ext t
   by_cases n_ne_zero:n=0
   · simp [n_ne_zero]
   rw [mul_div_assoc,mulAssoc]
   congr
   rw [(div_eq_iff ?_).mpr]
   · have:=@mul_cpow_ofReal_nonneg (a:=X/(n:ℝ)) (b:=(n:ℝ)) (r:=σ+I*t) ?_ ?_
     · push_cast at this ⊢
       rw [← this,div_mul_cancel₀]
       · simp only [ne_eq,Nat.cast_eq_zero,n_ne_zero,not_false_eq_true]
     · apply divNN (by linarith:0≤X);simp
     · simp
   · simp only [ne_eq,cpow_eq_zero_iff,Nat.cast_eq_zero,n_ne_zero,false_and,
       not_false_eq_true]
 · conv=> rw [← mulAssoc,div_mul];lhs;lhs;rhs;simp
 · simp_rw [← tsum_mul_left,← mulAssoc,mulComm]
 · have ht (t:ℝ):-(σ+t*I)=(-1)*(σ+t*I):=by simp
   have hn (n:ℂ):(n/X)^(-1:ℂ)=X/n:=by simp [cpow_neg_one]
   have (n:ℕ):(log ((n:ℂ)/(X:ℂ))*-1).im=0:=by
     simp [Complex.log_im,arg_eq_zero_iff,divNN (castNn _) (by linarith:0≤X)]
   have h (n:ℕ) (t:ℝ):((n:ℂ)/X)^((-1:ℂ)*(σ+t*I))=
       ((n/X)^(-1:ℂ))^(σ+↑t*I):=by
     rw [cpow_mul] <;> {rw [this n];simp [Real.pi_pos,Real.pi_nonneg]}
   conv=> rhs;lhs;intro n;rhs;rhs;rhs;intro t;rhs;rw [ht t,h n t];lhs;rw [hn]
 · push_cast
   congr
   ext n
   by_cases n_zero:n=0
   · simp [n_zero]
   have n_pos:0<n:=by
     simpa only [n_zero,gt_iff_lt,false_or] using (Nat.eq_zero_or_pos n)
   congr
   have:=mellinInv_mellin_eq σ (f:=fun x↦(smoothF η ε x:ℂ)) (x:=n/X)
     ?_ ?_ ?_ ?_
   · beta_reduce at this
     dsimp [mellinInv,VerticalIntegral] at this
     convert! this using 4
     · norm_cast
     · rw [mulComm]
       norm_cast
   · exact div_pos (by exact_mod_cast n_pos) (by linarith:0<X)
   · apply zz6k diffSmoothingF hηs ⟨εpos,hε1⟩
       SmoothingFpos mass1
     simp only [ofReal_re]
     linarith
   · dsimp [VerticalIntegrable]
     apply zz12 diffSmoothingF SmoothingFpos
       hηs mass1 εpos hε1 σ_gt σ_le
   · refine ContinuousAt.comp (g:=ofReal) RCLike.continuous_ofReal.continuousAt ?_
     exact zz6q diffSmoothingF SmoothingFpos hηs
       εpos posR
lemma zzav {smoothF:(ℝ→ℝ)→ℝ→ℝ→ℝ} (η:ℝ→ℝ)
   (c₁:ℝ) (c1_pos:0<c₁) (c1_lt:c₁<1)
   (c₂:ℝ) (c2_pos:0<c₂) (c2_lt:c₂<2)
   (hc2:∀ (ε x:ℝ),ε∈Ioo 0 1→1+c₂*ε≤x→smoothF η ε x=0)
   (C:ℝ) (C_eq:C=6*(3*c₁+c₂))
   (ε:ℝ) (hε0:0<ε) (hε1:ε<1)
   (X:ℝ) (X_pos:0<X) (X_gt_three:3<X)
   (X_bound_1:1≤X*ε*c₁) (X_bound_2:1≤X*ε*c₂)
   (smooth1BddAbove:∀ (n:ℕ),0<n→smoothF η ε (↑n/X)≤1)
   (smooth1BddBelow:∀ (n:ℕ),0<n→smoothF η ε (↑n/X)≥0)
   (smoothIs1:∀ (n:ℕ),0<n→↑n≤X*(1-c₁*ε)→
     smoothF η ε (↑n/X)=1)
   (smoothIs0:∀ (n:ℕ),1+c₂*ε≤↑n/X→smoothF η ε (↑n/X)=0):
 ‖(↑((∑' (n:ℕ),mangoldt n*smoothF η ε (↑n/X))):ℂ) -
     ψ X‖≤
   C*ε*X*ln X:=by
 norm_cast
 let F:=smoothF η ε
 let n₀:=⌈X*(1-c₁*ε)⌉₊
 have n0_pos:0<n₀:=by
   simp only [Nat.ceil_pos,n₀]
   subst C_eq
   simp_all only [mem_Ioo,and_imp,ge_iff_le,implies_true,mul_pos_iff_of_pos_left,sub_pos]
   exact (mul_le_of_le_one_right c1_pos.le hε1.le).trans_lt c1_lt
 have n0_inside_le_X:X*(1-c₁*ε)≤X:=by
   nth_rewrite 2 [← mulOne X]
   apply mulMonoL _ X_pos.le
   apply sub_le_self
   positivity
 have n0_le:n₀≤X*((1-c₁*ε))+1:=by
   simp only [n₀]
   exact leLt (Nat.ceil_lt_add_one (by bound))
 have n0_gt:X*((1-c₁*ε))≤n₀:=by
   simp only [n₀]
   exact leCeil (X*(1-c₁*ε))
 have sumΛ:Summable (fun (n:ℕ)↦Λ n*F (n/X)):=by
   exact (summable_of_ne_finset_zero fun a s=>mul_eq_zero_of_right _
   (hc2 _ _ (⟨hε0,hε1⟩) ((leDiv X_pos).2 (Nat.ceil_le.1 (not_lt.1
   (s ∘ memRange.2))))))
 have sumΛn₀ (n₀:ℕ):Summable (fun n↦Λ (n+n₀)*F ((n+n₀)/X)):=by
   exact_mod_cast sumΛ.comp_injective fun Q=> by omega
 rw[← Summable.sum_add_tsum_nat_add' (k:=n₀) (mod_cast sumΛn₀ n₀)]
 let n1:=⌊X*(1+c₂*ε)⌋₊
 have n1_pos:0<n1:=by
   dsimp only [n1]
   apply Nat.le_floor
   rw[Nat.succ_eq_add_one,zero_add]
   norm_cast
   apply one_le_mul_of_one_le_of_one_le arith
   apply le_add_of_nonneg_right
   positivity
 have n1_ge:X*(1+c₂*ε)-1≤n1:=by
   simp only [tsub_le_iff_right,n1]
   exact leLt (Nat.lt_floor_add_one (X*(1+c₂*ε)))
 have n1_le:(n1:ℝ)≤X*(1+c₂*ε):=by
   simp only [n1]
   exact floorLe (by bound)
 have n1_ge_n0:n₀≤n1:=by
   exact_mod_cast le_imp_le_of_le_of_le n0_le n1_ge arith
 have n1_sub_n0:(n1:ℝ)-n₀≤X*ε*(c₂+c₁):=by
   calc
     (n1:ℝ)-n₀≤X*(1+c₂*ε)-n₀:=by
                       exact sub_le_sub_right n1_le ↑n₀
      _≤X*(1+c₂*ε)-(X*(1-c₁*ε)):=by
         exact tsub_le_tsub_left n0_gt (X*(1+c₂*ε))
      _=X*ε*(c₂+c₁):=ringR
 rw[show (∑' (n:ℕ),Λ (n+n₀:)*F ((n+n₀:)/X))=
     (∑ n∈Finset.range (n1-n₀),Λ (n+n₀)*F ((n+n₀)/X))+
     (∑' (n:ℕ),Λ (n+n1:)*F ((n+n1:)/X)) by
   rw[← Summable.sum_add_tsum_nat_add' (k:=n1-n₀)]
   · congr! 5
     · simp only [castAdd]
     · omega
     · congr! 1
       norm_cast
       omega
   · convert sumΛn₀ ((n1-n₀)+n₀) using 4
     · omega
     · congr! 1
       norm_cast
       omega]
 rw [show(∑' (n:ℕ),Λ (n+n1)*F (↑(n+n1)/X))=Λ (n1)*F (↑n1/X) by
   have:(∑' (n:ℕ),Λ (n+n1)*F (↑(n+n1)/X))=
       Λ (n1)*F (↑n1/X)+(∑' (n:ℕ),Λ (n+1+n1)*F (↑(n+1+n1)/X)):=by
     let fTemp:=fun n↦Λ (n+n1)*F ((↑n+↑n1)/X)
     have hTemp (n:ℕ):fTemp n=Λ (n+n1)*F (↑(n+n1)/X):=by rw[castAdd]
     rw[← tsum_congr hTemp,← tsum_congr fun n↦(hTemp (n+1))]
     have:Λ n1*F (↑n1/X)=fTemp 0:=by
       dsimp only [fTemp]
       rw[← castAdd,zero_add]
     rw[this]
     exact Summable.tsum_eq_zero_add (sumΛn₀ n1)
   rw[this]
   apply add_eq_left.mpr
   convert tsum_zero with n
   convert mulZero _
   apply smoothIs0
   rw[← mul_le_mul_iff_left₀ X_pos]
   rw [(by field_simp:↑(n+1+n1)/X*X=↑(n+1+n1)),
     (by ring:(1+c₂*ε)*X=1+(X*(1+c₂*ε)-1)),castAdd,castAdd]
   bound]
 have X_le_floor_add_one:X≤↑⌊X+1⌋₊:=by
   rw[Nat.floor_add_one arith,castAdd,castOne]
   apply leTrans <| leCeil X
   exact_mod_cast Nat.ceil_le_floor_add_one X
 have floor_X_add_one_le_self:↑⌊X+1⌋₊≤X+1:=floorLe posR
 rw [show ψ X=
     (∑ x∈Finset.range n₀,Λ x)+
     ∑ x∈Finset.range (⌊X+1⌋₊-n₀),Λ (x+↑n₀) by
   field_simp
   simp only [add_comm _ n₀]
   rw [← Finset.sum_range_add,Nat.add_sub_of_le,Chebyshev.psi_eq_sum_range,
     Nat.floor_add_one X_pos.le]
   dsimp only [n₀]
   exact Nat.ceil_le.mpr arith]
 rw [show ∑ n∈Finset.range n₀,Λ n*F (↑n/X)=
     ∑ n∈Finset.range n₀,Λ n by
   apply sumCongr rfl
   intro n hn
   obtain rfl|n_zero:=eq_or_ne n 0
   · simp only [ArithmeticFunction.map_zero,CharP.cast_eq_zero,zero_div,zero_mul]
   · convert mulOne _
     apply smoothIs1 n (Nat.zero_lt_of_ne_zero n_zero) ?_
     simp only [memRange,n₀] at hn
     exact Nat.lt_ceil.mp hn |>.le]
 have vonBnd1:
   ∀ n∈Finset.range (n1-n₀),‖Λ (n+n₀)‖≤ln (X*(1+c₂*ε)):=by
   intro n hn
   have n_add_n0_le_n1:(n:ℝ)+n₀≤n1:=by
     apply leLt
     rw[memRange] at hn
     rw[← add_lt_add_iff_right (-↑n₀),add_neg_cancel_right,add_comm,← sub_eq_neg_add]
     exact_mod_cast hn
   have inter1:‖ Λ (n+n₀)‖≤ln (↑n+↑n₀):=by
     rw[normNn vonMangoldtNn,← castAdd]
     apply vonMangoldtLeLog
   have inter2:ln (↑n+↑n₀)≤ln (↑n1):=by
     exact_mod_cast logMono posR n_add_n0_le_n1
   have inter3:ln (↑n1)≤ln (X*(1+c₂*ε)):=by
     exact logMono (by bound) arith
   exact le_imp_le_of_le_of_le inter1 inter3 inter2
 have bnd1:
   ∑ n∈Finset.range (n1-n₀),‖Λ (n+n₀)‖*‖F ((↑n+↑n₀)/X)‖
   ≤(n1-n₀)*ln (X*(1+c₂*ε)):=by
   have:(n1-n₀)*ln (X*(1+c₂*ε))=
       (∑ n∈Finset.range (n1-n₀),ln (X*(1+c₂*ε))):=by
     rw[← Nat.cast_sub]
     · nth_rewrite 1 [← Finset.card_range (n1-n₀)]
       rw[Finset.cast_card,sumCst,smul_one_mul]
       exact Eq.symm (sumCst (ln (X*(1+c₂*ε))))
     exact n1_ge_n0
   rw [this]
   apply sumLeSum
   intro n hn
   rw [← mulOne (ln (X*(1+c₂*ε)))]
   apply mulLeMul (vonBnd1 _ hn) _ (norm_nonneg _) (logNN (by bound))
   rw[normNn,← castAdd]
   · dsimp only [F]
     apply smooth1BddAbove
     bound
   rw[← castAdd]
   dsimp only [F]
   apply smooth1BddBelow
   bound
 have bnd2:
   ∑ x∈Finset.range (⌊X+1⌋₊-n₀),‖Λ (x+n₀)‖≤(⌊X+1⌋₊-n₀)*ln (X+1):=by
   have:(⌊X+1⌋₊-n₀)*ln (X+1)=
       (∑ n∈Finset.range (⌊X+1⌋₊-n₀),ln (X+1)):=by
     rw[← Nat.cast_sub]
     · nth_rewrite 1 [← Finset.card_range (⌊X+1⌋₊-n₀)]
       rw[Finset.cast_card,sumCst,smul_one_mul]
       exact Eq.symm (sumCst (ln (X+1)))
     simp only [Nat.ceil_le,n₀]
     exact Preorder.le_trans (X*(1-c₁*ε)) X (↑⌊X+1⌋₊) n0_inside_le_X
       X_le_floor_add_one
   rw[this]
   apply sumLeSum
   intro n hn
   have n_add_n0_le_X_add_one:(n:ℝ)+n₀≤X+1:=by
     rw[memRange] at hn
     rw [← add_le_add_iff_right (-↑n₀),add_assoc,← sub_eq_add_neg,sub_self,addZero,
       ← sub_eq_add_neg]
     have temp:(n:ℝ)<⌊X+1⌋₊-n₀:=by
       rw [← Nat.cast_sub,Nat.cast_lt]
       · exact hn
       simp only [Nat.ceil_le,n₀]
       exact leTrans n0_inside_le_X X_le_floor_add_one
     have:↑⌊X+1⌋₊-↑n₀≤X+1-↑n₀:=by
       apply sub_le_sub_right floor_X_add_one_le_self
     exact leLt (lt_of_le_of_lt' this temp)
   have inter1:‖ Λ (n+n₀)‖≤ln (↑n+↑n₀):=by
     rw[normNn vonMangoldtNn,← castAdd]
     apply vonMangoldtLeLog
   apply leTrans inter1
   exact_mod_cast logMono posR (n_add_n0_le_X_add_one)
 clear vonBnd1
 have inter1:ln (X*(1+c₂*ε))≤ln (3*X):=by
   apply logMono posR
   have const_le_2:1+c₂*ε≤3:=by
     have:(3:ℝ)=1+2:=ringR
     rw[this]
     apply add_le_add_right
     rw[← mulOne 2]
     exact mulLeMul arith arith posR posR
   rw[mulComm]
   exact mulLeMul const_le_2 (by rfl) posR posR
 calc
   _=‖∑ n∈Finset.range (n1-n₀),Λ (n+n₀)*F ((↑n+↑n₀)/X) -
         ∑ x∈Finset.range (⌊X+1⌋₊-n₀),Λ (x+n₀)+Λ n1*F (↑n1/X)‖:=by
     congr 1
     ring
   _≤(∑ n∈Finset.range (n1-n₀),‖Λ (n+n₀)‖*‖F ((↑n+↑n₀)/X)‖)+
       ∑ x∈Finset.range (⌊X+1⌋₊-n₀),‖Λ (x+n₀)‖+
       ‖Λ n1‖*‖F (↑n1/X)‖:=by
     apply norm_add_le_of_le
     · apply norm_sub_le_of_le
       · apply norm_sum_le_of_le
         intro b hb
         exact norm_mul_le_of_le (by rfl) (by rfl)
       apply norm_sum_le_of_le
       intro b hb
       rfl
     exact_mod_cast norm_mul_le_of_le (by rfl) (by rfl)
   _≤2*(X*ε*(3*c₁+c₂))*ln X+ln (3*X):=by
     apply addLeAdd
     · apply leTrans <| addLeAdd bnd1 bnd2
       rw [(by ring:2*(X*ε*(3*c₁+c₂))=2*(X*ε*(c₁+c₂))+4*(X*ε*c₁)),add_mul]
       apply addLeAdd
       · calc
           _≤(X*ε*(c₂+c₁))*(ln (X)+ln (3)):=by
             apply mulLeMul n1_sub_n0 _ (logNN arith) posR
             rw[← logMul posR posR]
             nth_rewrite 3 [mulComm]
             exact inter1
           _≤2*((X*ε*(c₂+c₁))*ln X):=by
             rw[two_mul,mul_add]
             bound
           _=_:=ringR
       calc
         _≤2*(X*ε*c₁)*(ln (X)+ln (3)):=by
           apply mulLeMul _ _ (logNN arith) posR
           · rw [(by ring:2*(X*ε*c₁)=(X*(1+ε*c₁))-(X*(1-ε*c₁)))]
             apply sub_le_sub
             · apply leTrans floor_X_add_one_le_self
               ring_nf
               rw[add_comm,add_le_add_iff_left]
               exact X_bound_1
             nth_rewrite 2 [mulComm]
             exact n0_gt
           rw[← logMul posR numR,mulComm]
           exact logMono posR arith
         _=2*(X*ε*c₁*ln X)+2*(X*ε*c₁*ln 3):=ringR
         _≤2*(X*ε*c₁*ln X)+2*(X*ε*c₁*ln X):=by gcongr
         _=_:=ringR
     · apply leTrans _ inter1
       rw[← mulOne (ln (X*(1+c₂*ε)))]
       apply mulLeMul _ _ (norm_nonneg _) (logNN (by bound))
       · rw[normNn vonMangoldtNn]
         exact leTrans vonMangoldtLeLog <|
           logMono (mod_cast n1_pos) n1_le
       rw[normNn <| smooth1BddBelow _ n1_pos]
       apply smooth1BddAbove _ n1_pos
   _≤2*(X*ε*(3*c₁+c₂))*(ln X+(ln X+ln 3)):=by
     rw [← logMul posR posR,mulComm X 3]
     nth_rewrite 2 [mul_add]
     apply add_le_add_right
     nth_rewrite 1 [← oneMul (ln (3*X))]
     apply mulMonoR _ (logNN arith)
     linarith
   _=4*(X*ε*(3*c₁+c₂))*ln X+
         2*(X*ε*(3*c₁+c₂))*ln 3:=ringR
   _≤4*(X*ε*(3*c₁+c₂))*ln X+
         2*(X*ε*(3*c₁+c₂))*ln X:=by gcongr
   _=_:=by
     rw [C_eq]
     ring
lemma smoothClose {η:ℝ→ℝ}
   (diffSmoothingF:ContDiff ℝ 1 η)
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ x in Ioi 0,η x/x=1):
   ∃ C>0,∀ (X:ℝ) (_:3<X) (ε:ℝ) (_:0<ε) (_:ε<1) (_:2<X*ε),
   ‖smooth η ε X-ψ X‖≤C*ε*X*ln X:=by
 obtain ⟨c₁,c1_pos,c1_eq,hc1⟩:=zz6j hηs mass1
 obtain ⟨c₂,c2_pos,c2_eq,hc2⟩:=zz13 hηs
 have c1_lt:c₁<1:=by
   rw[c1_eq]
   exact lt_trans (logTwoLtD9) numR
 have c2_lt:c₂<2:=by
   rw[c2_eq]
   nth_rewrite 3 [← mulOne 2]
   apply mul_lt_mul'
   · rfl
   · exact lt_trans (logTwoLtD9) numR
   · exact logNN numR
   · positivity
 let C:ℝ:=6*(3*c₁+c₂)
 have C_eq:C=6*(3*c₁+c₂):=rfl
 clear_value C
 have Cpos:0<C:=by
   rw [C_eq]
   positivity
 refine ⟨C,Cpos,fun X X_ge_C ε εpos hε1↦?_⟩
 have X_gt_zero:(0:ℝ)<X:=arith
 have n_on_X_pos {n:ℕ} (npos:0<n):
     0<n/X:=by
   have:(0:ℝ)<n:=mod_cast npos
   positivity
 have smooth1BddAbove (n:ℕ) (npos:0<n):
     smoothF η ε (n/X)≤1:=
   zz85 hηp mass1 εpos (n_on_X_pos npos)
 have smooth1BddBelow (n:ℕ) (npos:0<n):
     smoothF η ε (n/X)≥0:=
   zz6p hηp (n_on_X_pos npos) εpos
 have smoothIs1 (n:ℕ) (npos:0<n) (n_le:n≤X*(1-c₁*ε)):
     smoothF η ε (↑n/X)=1:=by
   apply hc1 (ε:=ε) (n/X) εpos (n_on_X_pos npos)
   exact (div_le_iff₀' X_gt_zero).mpr n_le
 have smoothIs0 (n:ℕ) (n_le:(1+c₂*ε)≤n/X):=
   hc2 (ε:=ε) (n/X) ⟨εpos,hε1⟩ n_le
 have hε0:ε>0:=arith
 have X_pos:X>0:=arith
 have X_gt_three:3<X:=arith
 intro X_bound
 have X_bound_1:1≤X*ε*c₁:=by
   rw[c1_eq,← divLe]
   · have:1/ln 2<2:=by
       nth_rewrite 2 [← one_div_one_div 2]
       rw[one_div_lt_one_div]
       · exact ltLeLt numR (Real.log_two_gt_d9)
       · exact logPos numR
       norm_num
     exact leLt (gt_trans X_bound this)
   exact logPos numR
 have X_bound_2:1≤X*ε*c₂:=by
   rw[c2_eq,← divLe]
   · have:1/(2*ln 2)<2:=by
       nth_rewrite 3 [← one_div_one_div 2]
       · rw[one_div_lt_one_div,← oneMul (1/2)]
         · apply mul_lt_mul
           · norm_num
           · apply leLt
             exact lt_trans numR (Real.log_two_gt_d9)
           repeat norm_num
         · norm_num
           exact logPos numR
         · norm_num
     exact leLt (gt_trans X_bound this)
   norm_num
   exact logPos numR
 rw [zzc1 diffSmoothingF hηp hηs
   mass1 arith εpos hε1]
 convert zzav η c₁ c1_pos c1_lt c₂ c2_pos c2_lt hc2 C C_eq ε
   hε0 hε1 X X_pos X_gt_three X_bound_1 X_bound_2 smooth1BddAbove smooth1BddBelow
   smoothIs1 smoothIs0
def zetaDHasBound (n1 n2:ℝ) (A C:ℝ):Prop:=∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Ici (1-A/ln |t|^n1)),‖deriv zeta (σ+t*I)/zeta (σ+t*I)‖≤
   C*ln |t|^n2
def I1 (η:ℝ→ℝ) (ε X T:ℝ):ℂ:=
 (1/(2*π*I))*(I*(∫ t:ℝ in Iic (-T),
     mellinTerm η ε X ((1+(ln X)⁻¹)+t*I)))
def I2 (η:ℝ→ℝ) (ε T X σ1:ℝ):ℂ:=
 (1/(2*π*I))*((∫ σ in σ1..(1+(ln X)⁻¹),
   mellinTerm η ε X (σ-T*I)))
def I37 (η:ℝ→ℝ) (ε T X σ1:ℝ):ℂ:=
 (1/(2*π*I))*(I*(∫ t in (-T)..T,
   mellinTerm η ε X (σ1+t*I)))
def I8 (η:ℝ→ℝ) (ε T X σ1:ℝ):ℂ:=
 (1/(2*π*I))*((∫ σ in σ1..(1+(ln X)⁻¹),
   mellinTerm η ε X (σ+T*I)))
def I9 (η:ℝ→ℝ) (ε X T:ℝ):ℂ:=
 (1/(2*π*I))*(I*(∫ t:ℝ in Ici T,
     mellinTerm η ε X ((1+(ln X)⁻¹)+t*I)))
def I3 (η:ℝ→ℝ) (ε T X σ1:ℝ):ℂ:=
 (1/(2*π*I))*(I*(∫ t in (-T)..(-3),
   mellinTerm η ε X (σ1+t*I)))
def I7 (η:ℝ→ℝ) (ε T X σ1:ℝ):ℂ:=
 (1/(2*π*I))*(I*(∫ t in (3:ℝ)..T,
   mellinTerm η ε X (σ1+t*I)))
def I4 (η:ℝ→ℝ) (ε X σ1 σ2:ℝ):ℂ:=
 (1/(2*π*I))*((∫ σ in σ2..σ1,
   mellinTerm η ε X (σ-3*I)))
def I6 (η:ℝ→ℝ) (ε X σ1 σ2:ℝ):ℂ:=
 (1/(2*π*I))*((∫ σ in σ2..σ1,
   mellinTerm η ε X (σ+3*I)))
def I5 (η:ℝ→ℝ) (ε X σ2:ℝ):ℂ:=
 (1/(2*π*I))*
   (I*(∫ t in (-3)..3,mellinTerm η ε X (σ2+t*I)))
lemma zz11 {f:ℂ→ℂ} (s:ℂ) (hf:DiffAt ℂ f s):
   ContinuousAt (fun (x:ℝ)↦f (s.re+x*I)) s.im:=by
 apply ContinuousAt.comp _ (by fun_prop)
 convert hf.continuousAt
 simp
def zetaDIsHoloSmall (σ2:ℝ):Prop:=
   HoloOn (fun (s:ℂ)↦deriv zeta s/(zeta s))
   (((uIcc σ2 2)×ℂ (uIcc (-3) 3)) \ {1})
lemma zz1d {σ0:ℝ} (σ0_gt:1<σ0):
 ∀(t:ℝ),‖(-deriv zeta (σ0+t*I)/zeta (σ0+t*I))‖≤‖(deriv zeta σ0/zeta σ0)‖:=
 fun _↦zz03 _ _ _ σ0_gt <| le_refl _
lemma zz31 {σ0:ℝ} (σ0_gt:1<σ0):
   ∃ c>0,∀(t:ℝ),‖deriv zeta (σ0+t*I)/zeta (σ0+t*I)‖≤c:=by
 refine ⟨1+‖(deriv zeta σ0/zeta σ0)‖,posR,fun t↦?_⟩
 have:=zz1d σ0_gt t
 rw [neg_div,norm_neg] at this
 exact leTrans this (lt_one_add _).le
lemma zz8i {η:ℝ→ℝ} {ε:ℝ} (hε0:0<ε)
   (hε1:ε<1)
   {X:ℝ} (X_gt:3<X)
   {σ0:ℝ} (σ0_gt:1<σ0) (σ0_le_2:σ0≤2)
   (hηs:support η⊆Icc (1/2) 2)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ (x:ℝ) in Ioi 0,η x/x=1)
   (hηd:ContDiff ℝ 1 η)
   :
   Intg (fun (t:ℝ)↦
     mellinTerm η ε X (σ0+(t:ℂ)*I)) volume:=by
 obtain ⟨C,C_pos,hC⟩:=zz31 σ0_gt
 let c:ℝ:=C*X^σ0
 have:∀ t,‖(fun (t:ℝ)↦(- deriv zeta (σ0+(t:ℂ)*I))/
   zeta (σ0+(t:ℂ)*I)*
   (X:ℂ)^(σ0+(t:ℂ)*I)) t‖≤c:=by
   intro t
   simp only [Complex.norm_mul,c]
   gcongr
   · convert! hC t using 1
     simp
   · rw [Complex.norm_cpow_eq_rpow_re_of_nonneg]
     · simp
     · linarith
     · simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
         addZero,ne_eq]
       linarith
 convert (zz12 hηd hηp
   hηs mass1 hε0 hε1 σ0_gt σ0_le_2).bdd_mul
     (c:=c) ?_ (aeAll _ this) using 2
 · unfold mellinTerm
   ring
 · apply Continuous.aestronglyMeasurable
   rw [← continuousOn_univ]
   intro t _
   let s:=σ0+(t:ℂ)*I
   have hs1ne:s≠1:=by
     intro h
     have:σ0=1:=by
       have:=congr_arg Complex.re h
       simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
         sub_self,addZero,one_re,s] at this
       exact this
     linarith [σ0_gt]
   apply ContinuousAt.continuousWithinAt
   apply ContinuousAt.mul
   · have diffζ:=diffAtRiemannZeta hs1ne
     apply ContinuousAt.div
     · apply ContinuousAt.neg
       have:DiffAt ℂ (fun s↦deriv zeta s) s:=
         zz34 hs1ne
       convert zz11 (s:=σ0+(t:ℂ)*I) this <;> simp
     · convert zz11 (s:=σ0+(t:ℂ)*I) diffζ <;> simp
     · apply riemannZeta_ne_zero_of_one_lt_re
       simp [σ0_gt]
   · apply ContinuousAt.comp _ (by fun_prop)
     apply continuousAt_const_cpow
     norm_cast
     linarith
lemma pull1 {η:ℝ→ℝ} {ε:ℝ} (hε0:0<ε)
   (hε1:ε<1)
   (X:ℝ) (X_gt:3<X)
   {T:ℝ} (T_pos:0<T) {σ1:ℝ}
   (σ1_pos:0<σ1) (σ1_lt_one:σ1<1)
   (holoOn:HoloOn (deriv zeta/zeta) ((Icc σ1 2)×ℂ (Icc (-T) T) \ {1}))
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ x in Ioi 0,η x/x=1)
   (hηd:ContDiff ℝ 1 η):
   smooth η ε X=
     I1 η ε X T -
     I2 η ε T X σ1+
     I37 η ε T X σ1+
     I8 η ε T X σ1+
     I9 η ε X T
     +mellin (fun x↦(smoothF η ε x:ℂ)) 1*X:=by
 unfold smooth
 unfold VerticalIntegral'
 have X_eq_gt_one:1<1+(ln X)⁻¹:=by
   nth_rewrite 1 [← addZero 1]
   bound
 have X_eq_lt_two:(1+(ln X)⁻¹)<2:=by
   rw[← one_add_one_eq_two]
   gcongr
   exact inv_lt_one_of_one_lt₀ <| logt_gt_one X_gt.le
 have X_eq_le_two:1+(ln X)⁻¹≤2:=X_eq_lt_two.le
 rw [zz3z (a:=-T) (b:=T)]
 swap
 · exact zz8i hε0 hε1 X_gt X_eq_gt_one
     X_eq_le_two hηs hηp mass1 hηd
 · have temp:↑(1+(ln X)⁻¹)=(1:ℂ)+↑(ln X)⁻¹:=by simp
   unfold I1
   simp only [smul_eq_mul,mul_add,temp,sub_eq_add_neg,add_assoc,add_left_cancel_iff]
   unfold I9
   nth_rewrite 6 [add_comm]
   simp only [← add_assoc]
   rw [add_right_cancel_iff,
       ← add_right_inj (1/(2*↑π*I)*
         -vInt (mellinTerm η ε X) (1+(ln X)⁻¹) (-T) T),
       ← mul_add,← sub_eq_neg_add,sub_self,mulZero]
   unfold vInt I2 I37 I8
   simp only [smul_eq_mul,temp,← add_assoc,← mul_neg,← mul_add]
   let fTempRR:ℝ→ℝ→ℂ:=fun x↦fun y↦
     mellinTerm η ε X ((x:ℝ)+(y:ℝ)*I)
   let fTempC:ℂ→ℂ:=fun z↦fTempRR z.re z.im
   have:∫ (y:ℝ) in -T..T,
       mellinTerm η ε X (1+↑(ln X)⁻¹+↑y*I)=
       ∫ (y:ℝ) in -T..T,fTempRR (1+(ln X)⁻¹) y:=by
       unfold fTempRR
       simp only [temp]
   rw[this]
   have:∫ (σ0:ℝ) in σ1..1+(ln X)⁻¹,
       mellinTerm η ε X (↑σ0-↑T*I)=
       ∫ (x:ℝ) in σ1..1+(ln X)⁻¹,fTempRR x (-T):=by
       unfold fTempRR
       simp only [ofReal_neg,negMul,sub_eq_add_neg]
   rw[this]
   have:∫ (t:ℝ) in -T..T,
       mellinTerm η ε X (↑σ1+↑t*I)=
       ∫ (y:ℝ) in -T..T,fTempRR σ1 y:=rfl
   rw[this]
   have:∫ (σ0:ℝ) in σ1..1+(ln X)⁻¹,
       mellinTerm η ε X (↑σ0+↑T*I)=
       ∫ (x:ℝ) in σ1..1+(ln X)⁻¹,fTempRR x T:=rfl
   rw[this]
   have:(((I*-∫ (y:ℝ) in -T..T,fTempRR (1+(ln X)⁻¹) y)+
       -∫ (x:ℝ) in σ1..1+(ln X)⁻¹,fTempRR x (-T))+
       I*∫ (y:ℝ) in -T..T,fTempRR σ1 y)+
       ∫ (x:ℝ) in σ1..1+(ln X)⁻¹,fTempRR x T=
       -(2*↑π*I)*rectInt' fTempC (σ1-T*I) (1+↑(ln X)⁻¹+T*I):=by
       unfold rectInt' rectInt hInt vInt fTempC
       simp only [mul_neg,oneDiv,mul_inv_rev,inv_I,negMul,sub_im,ofReal_im,mul_im,
         ofReal_re,I_im,mulOne,I_re,mulZero,addZero,zero_sub,ofReal_neg,add_re,
         neg_re,mul_re,sub_self,neg_zero,add_im,neg_im,zero_add,sub_re,sub_zero,
         ofReal_inv,one_re,inv_re,normSq_ofReal,div_self_mul_self',one_im,inv_im,
         zero_div,ofReal_add,ofReal_one,smul_eq_mul,neg_neg]
       ring_nf
       simp only [I_sq,negMul,oneMul,ne_eq,ofReal_eq_zero,pi_ne_zero,not_false_eq_true,
         mul_inv_cancel_right₀,sub_neg_eq_add,I_pow_three]
       ring_nf
   rw[this]
   field_simp
   rw[mulComm,eq_comm,neg_add_eq_zero]
   have pInRectangleInterior:
       (Rectangle (σ1-↑T*I) (1+(ln X)⁻¹+T*I)∈nhds 1):=by
     refine rect_mem_nhds_iff.mpr ?_
     refine mem_reProdIm.mpr ?_
     simp only [sub_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
       sub_zero,ofReal_inv,add_re,one_re,inv_re,normSq_ofReal,div_self_mul_self',addZero,
       sub_im,mul_im,zero_sub,add_im,one_im,inv_im,neg_zero,zero_div,zero_add]
     constructor
     · unfold uIoo
       rw [minEqL arith,maxEqR arith]
       exact mem_Ioo.mpr ⟨σ1_lt_one,arith⟩
     · unfold uIoo
       rw [minEqL arith,maxEqR arith]
       exact mem_Ioo.mpr ⟨arith,arith⟩
   apply ResidueTheoremOnRectangleWithSimplePole'
   · simp;linarith
   · simp;linarith
   · simp only [oneDiv]
     exact pInRectangleInterior
   · apply DifferentiableOn.mul
     · apply DifferentiableOn.mul
       · simp only [re_add_im]
         have:(fun z↦-deriv zeta z/zeta z)=-(deriv zeta/zeta):=by ext;simp;ring
         rw [this]
         apply DifferentiableOn.neg
         apply holoOn.mono
         apply Set.sdiff_subset_sdiff_left
         apply reProdIm_subset_iff'.mpr
         left
         simp only [sub_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
           sub_zero,oneDiv,ofReal_inv,add_re,one_re,inv_re,normSq_ofReal,
           div_self_mul_self',addZero,sub_im,mul_im,zero_sub,add_im,one_im,inv_im,
           neg_zero,zero_div,zero_add]
         constructor <;> apply uIcc_subset_Icc <;> constructor <;> linarith
       · intro s hs
         apply diffWithin
         simp only [re_add_im]
         apply zz02 hηd hηs ⟨hε0,hε1⟩
           hηp mass1
         have:=mem_reProdIm.mp hs.1 |>.1
         simp only [sub_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
           sub_zero,oneDiv,ofReal_inv,add_re,one_re,inv_re,normSq_ofReal,
           div_self_mul_self',addZero] at this
         rw [uIccLe arith] at this
         linarith [this.1]
     · intro s hs
       apply diffWithin
       simp only [re_add_im]
       apply cstCpow (by fun_prop)
       left
       norm_cast
       linarith
   · let U:Set ℂ:=Rectangle (σ1-↑T*I) (1+(ln X)⁻¹+T*I)
     let f:ℂ→ℂ:=fun z↦-deriv zeta z/zeta z
     let g:ℂ→ℂ:=fun z↦mellin (fun x↦↑(smoothF η ε x)) z*↑X^z
     unfold fTempC fTempRR mellinTerm
     simp only [re_add_im]
     have g_holc:HoloOn g U:=by
       intro u uInU
       apply diffWithin
       simp only [g]
       apply DifferentiableAt.mul
       · apply zz02 hηd hηs ⟨hε0,hε1⟩
           hηp mass1
         simp only [ofReal_inv,U] at uInU
         unfold Rectangle at uInU
         rw[Complex.mem_reProdIm] at uInU
         have:=uInU.1
         simp only [sub_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
           sub_zero,add_re,one_re,inv_re,normSq_ofReal,div_self_mul_self',addZero] at this
         rw [uIccLe arith] at this
         linarith [this.1]
       · unfold HPow.hPow instHPow
         apply cstCpow diffAtFunId
         left
         norm_cast
         linarith
     have f_near_p:(f-fun (z:ℂ)=> 1*(z-1)⁻¹)=O[nhdsWithin 1 {1}ᶜ] (1:ℂ→ℂ):=by
       simp only [oneMul,f]
       exact zetaLogDerivResidueBigO
     convert ResidueMult g_holc pInRectangleInterior f_near_p using 1
     ext
     simp [f,g]
     ring
lemma zz4l (r:ℝ) (a b:ℝ) (h1:r∈Set.Icc (min a b) (max a b)) (h2:a<b):
   a≤r∧r≤b:=by
 have min_eq:min a b=a:=minEqL (leLt h2)
 have max_eq:max a b=b:=maxEqR (leLt h2)
 rw [min_eq,max_eq] at h1
 rw [← @mem_Icc]
 exact h1
lemma zz1u {s a b e σ:ℝ} {f:ℂ→ℂ}
   (hf:IntegrableOn (fun t:ℝ↦f (σ+t*I)) (Icc s e))
   (hab:s<a∧a<b∧b<e):
   vInt f σ s e=
   vInt f σ s a+
   vInt f σ a b+
   vInt f σ b e:=by
 dsimp [vInt]
 rw [← intervalIntegrable_iff_integrableOn_Icc_of_le arith] at hf
 rw [← intAddAdjacentIntervals (b:=a),
   ← intAddAdjacentIntervals (a:=a) (b:=b)]
 · ring
 all_goals
   apply IntervalIntegrable.mono_set hf
   apply uIcc_subset_uIcc <;> apply mem_uIcc_of_le <;> linarith
lemma verticalIntegral_split_three_finite' {s a b e σ:ℝ} {f:ℂ→ℂ}
   (hf:IntegrableOn (fun t:ℝ↦f (σ+t*I)) (Icc s e))
   (hab:s<a∧a<b∧b<e):
   (1:ℂ)/(2*π*I)*(vInt f σ s e)=
   (1:ℂ)/(2*π*I)*(vInt f σ s a)+
   (1:ℂ)/(2*π*I)*(vInt f σ a b)+
   (1:ℂ)/(2*π*I)*(vInt f σ b e):=by
 have:(1:ℂ)/(2*π*I)*(vInt f σ s a)+
     (1:ℂ)/(2*π*I)*(vInt f σ a b)+
     (1:ℂ)/(2*π*I)*(vInt f σ b e)=
       (1:ℂ)/(2*π*I)*((vInt f σ s a)+
   (vInt f σ a b)+
   (vInt f σ b e)):=ringR
 rw [this]
 clear this
 rw [← zz1u hf hab]
lemma pull2_aux1 {T σ1:ℝ} (σ₁lt:σ1<1)
 (holoOn:HoloOn (deriv zeta/zeta) (Icc σ1 2×ℂ Icc (-T) T \ {1})):
 ContOn (fun (t:ℝ)↦-deriv zeta (σ1+t*I)/zeta (σ1+t*I)) (Icc (-T) T):=by
 rw [show (fun (t:ℝ)↦-deriv zeta (↑σ1+↑t*I)/zeta (↑σ1+↑t*I))=
     -(deriv zeta/zeta) ∘ (fun (t:ℝ)↦↑σ1+↑t*I) by ext;simp;ring_nf]
 apply ContinuousOn.neg
 apply holoOn.continuousOn.comp (by fun_prop)
 intro t ht
 simp only [Set.mem_sdiff,memSingIff]
 constructor
 · apply mem_reProdIm.mpr
   simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
     addZero,add_im,mul_im,zero_add,left_mem_Icc,ht,and_true]
   linarith
 · intro h
   replace h:=congr_arg re h
   simp at h
   linarith
lemma pull2 {η:ℝ→ℝ} {ε:ℝ} (hε0:0<ε) (hε1:ε<1)
   (X:ℝ) (_:3<X)
   {T:ℝ} (T_pos:3<T) {σ1 σ2:ℝ}
   (σ2_pos:0<σ2) (σ1_lt_one:σ1<1)
   (σ2_lt_σ1:σ2<σ1)
   (holoOn:HoloOn (deriv zeta/zeta) ((Icc σ1 2)×ℂ (Icc (-T) T) \ {1}))
   (holoOn2:HoloOn (mellinTerm η ε X)
     (Icc σ2 2×ℂ Icc (-3) 3 \ {1}))
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ x in Ioi 0,η x/x=1)
   (diff_SmoothingF:ContDiff ℝ 1 η):
   I37 η ε T X σ1=
     I3 η ε T X σ1 -
     I4 η ε X σ1 σ2+
     I5 η ε X σ2+
     I6 η ε X σ1 σ2+
     I7 η ε T X σ1:=by
 let z:ℂ:=σ2-3*I
 let w:ℂ:=σ1+3*I
 have σ1_pos:0<σ1:=arith
 have sub:z.Rectangle w⊆Icc σ2 2×ℂ Icc (-3) 3 \ {1}:=by
   intro x hx
   obtain ⟨h1,h2⟩:=zz4l x.re z.re w.re hx.1 (by simpa [z,w] using σ2_lt_σ1)
   obtain ⟨h3,h4⟩:=zz4l x.im z.im w.im hx.2 (by norm_num [z,w])
   simp [z,w] at h1 h2 h3 h4
   exact ⟨⟨⟨h1,arith⟩,h3,h4⟩,fun h↦by rw [memSingIff.1 h] at h2;simp at h2;linarith⟩
 have zero_over_box:=HoloOn.vanishesOnRectangle holoOn2 sub
 have splitting:I37 η ε T X σ1=
   I3 η ε T X σ1+I5 η ε X σ1+I7 η ε T X σ1:=by
   unfold I37 I3 I5 I7
   apply verticalIntegral_split_three_finite'
   · apply ContinuousOn.integrableOn_Icc
     unfold mellinTerm
     apply ContinuousOn.mul
     · apply ContinuousOn.mul
       · apply pull2_aux1 σ1_lt_one holoOn
       · apply contOnForallContAt
         intro t t_mem
         have:=zz02 diff_SmoothingF hηs ⟨hε0,hε1⟩
           hηp mass1 (s:=↑σ1+↑t*I) (by simpa)
         simpa using zz11 _ this
     · apply contOnForallContAt
       intro t t_mem
       apply ContinuousAt.comp
       · refine continuousAt_const_cpow' ?_
         intro h
         have:σ1=0:=by
           have h_real:(↑σ1+↑t*I).re=(0:ℂ).re:=by
             rw [h]
           simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
             sub_self,addZero,zero_re] at h_real
           exact h_real
         linarith
       ·
         apply ContinuousAt.add
         · exact contAtCst
         · apply ContinuousAt.mul
           · apply contOfR.continuousAt
           · exact contAtCst
   · refine ⟨arith,arith,arith⟩
 calc I37 η ε T X σ1=
       I37 η ε T X σ1-(1/(2*π*I))*(0:ℂ):=by simp
   _=I37 η ε T X σ1-(1/(2*π*I))*
       (rectInt (mellinTerm η ε X) z w):=by rw [← zero_over_box]
   _=I37 η ε T X σ1-(1/(2*π*I))*
       (hInt (mellinTerm η ε X) z.re w.re z.im
       - hInt (mellinTerm η ε X) z.re w.re w.im
       +vInt (mellinTerm η ε X) w.re z.im w.im
       - vInt (mellinTerm η ε X) z.re z.im w.im):=by
     simp [rectInt]
   _=I37 η ε T X σ1 -
       ((1/(2*π*I))*hInt (mellinTerm η ε X) z.re w.re z.im
       - (1/(2*π*I))*hInt (mellinTerm η ε X) z.re w.re w.im
       +(1/(2*π*I))*vInt (mellinTerm η ε X) w.re z.im w.im
       - (1/(2*π*I))*
           vInt (mellinTerm η ε X) z.re z.im w.im):=ringR
   _=I37 η ε T X σ1-(I4 η ε X σ1 σ2
   - (1/(2*π*I))*hInt (mellinTerm η ε X) z.re w.re w.im
   +(1/(2*π*I))*vInt (mellinTerm η ε X) w.re z.im w.im
   - (1/(2*π*I))*vInt (mellinTerm η ε X) z.re z.im w.im):=by
     simp only [oneDiv,mul_inv_rev,inv_I,negMul,hInt,sub_im,ofReal_im,mul_im,
       re_ofNat,I_im,mulOne,im_ofNat,I_re,mulZero,addZero,zero_sub,ofReal_neg,
       ofReal_ofNat,sub_re,ofReal_re,mul_re,sub_self,sub_zero,add_re,add_im,zero_add,
       sub_neg_eq_add,I4,sub_right_inj,add_left_inj,neg_inj,mul_eq_mul_left_iff,mul_eq_zero,
       I_ne_zero,inv_eq_zero,ofReal_eq_zero,OfNat.ofNat_ne_zero,or_false,false_or,z,w]
     left
     rfl
   _=I37 η ε T X σ1-(I4 η ε X σ1 σ2
   - I6 η ε X σ1 σ2
   +(1/(2*π*I))*vInt (mellinTerm η ε X) w.re z.im w.im
   - (1/(2*π*I))*vInt (mellinTerm η ε X) z.re z.im w.im):=by
     simp only [oneDiv,mul_inv_rev,inv_I,negMul,hInt,add_im,ofReal_im,mul_im,
       re_ofNat,I_im,mulOne,im_ofNat,I_re,mulZero,addZero,zero_add,ofReal_ofNat,sub_re,
       ofReal_re,mul_re,sub_self,sub_zero,add_re,sub_neg_eq_add,sub_im,zero_sub,I6,w,z]
   _=I37 η ε T X σ1-(I4 η ε X σ1 σ2
   - I6 η ε X σ1 σ2
   +I5 η ε X σ1
   - (1/(2*π*I))*vInt (mellinTerm η ε X) z.re z.im w.im):=by
     simp only [oneDiv,mul_inv_rev,inv_I,negMul,vInt,add_re,ofReal_re,mul_re,
       re_ofNat,I_re,mulZero,im_ofNat,I_im,mulOne,sub_self,addZero,sub_im,ofReal_im,
       mul_im,zero_sub,add_im,zero_add,smul_eq_mul,sub_re,sub_zero,sub_neg_eq_add,I5,
       w,z]
   _=I37 η ε T X σ1-(I4 η ε X σ1 σ2
   - I6 η ε X σ1 σ2
   +I5 η ε X σ1
   - I5 η ε X σ2):=by
     simp only [I5,oneDiv,mul_inv_rev,inv_I,negMul,vInt,sub_re,ofReal_re,mul_re,
       re_ofNat,I_re,mulZero,im_ofNat,I_im,mulOne,sub_self,sub_zero,sub_im,ofReal_im,
       mul_im,addZero,zero_sub,add_im,zero_add,smul_eq_mul,sub_neg_eq_add,z,w]
   _=I3 η ε T X σ1
   +I5 η ε X σ1
   +I7 η ε T X σ1
   - (I4 η ε X σ1 σ2
   - I6 η ε X σ1 σ2
   +I5 η ε X σ1
   - I5 η ε X σ2):=by
     rw [splitting]
   _=I3 η ε T X σ1
   - I4 η ε X σ1 σ2
   +I5 η ε X σ2
   +I6 η ε X σ1 σ2
   +I7 η ε T X σ1:=by
     ring
lemma zz8p (x:ℝ) (hx:x≠0):
 Intg (fun (t:ℝ)↦(‖x+t*I‖^2)⁻¹):=by
 have h1:∀ t:ℝ,‖x+t*I‖^2=x^2+t^2:=by
   intro t
   rw [← normSq_eq_norm_sq,normSq_add_mul_I]
 simp_rw [h1]
 apply integrable_comp_mul_left_iff _ hx |>.mp
 have:(fun t↦(x^2+(x*t)^2) ⁻¹)=(fun t↦(1/x^2)*(1+t^2) ⁻¹):=by
   ext
   field_simp
 rw [this]
 apply integrable_inv_one_add_sq.const_mul
lemma zz8v (x:ℝ) (T:ℝ) (T_large:3<T):
   ∫ (t:ℝ) in Iic (-T),(‖x+t*I‖^2)⁻¹≤T⁻¹:=by
 have h2:∫ t in Iic (-T),(t^2)⁻¹=T⁻¹:=by
   rw [← integral_comp_neg_Ioi]
   conv=> lhs;arg 2;ext x;rw [show ((-x)^2)⁻¹=x^(-2:ℝ) by simp [zpow_ofNat]]
   rw [integral_Ioi_rpow_of_lt numR arith]
   ring_nf
   rw [rpow_neg_one]
 refine (integral_mono_of_nonneg (aeAll _ fun _↦by positivity)
   (Integrable.of_integral_ne_zero (by rw [h2];positivity))
   (ae_restrict_of_forall_mem measurableSet_Iic fun t ht↦?_)).trans h2.le
 rw [sqNorm,Complex.normSq_add_mul_I]
 exact inv_anti₀ (by nlinarith [mem_Iic.1 ht]) (le_add_of_nonneg_left (sqNN x))
lemma IBound_aux1 (X0:ℝ) (X₀pos:X0>0) {k:ℝ} (k_pos:0<k):∃ C≥1,∀ X≥X0,ln X^k≤C*X:=by
 have ⟨M,hM⟩:=evTop.mp (isLittleO_log_rpow_rpow_atTop k zero_lt_one).eventuallyLE
 let f:=fun X↦ln X^k/X
 set I:=Icc X0 M with defI
 have:0∉I:=notMem_Icc_of_lt X₀pos
 have f_cont:ContOn f (Icc X0 M):=by
   unfold f
   refine ContinuousOn.div₀ (rp (continuousOn_log.mono ?_) contOnConst (fun _ _↦Or.inr k_pos)) (continuousOn_id' _) (fun x hx h↦?_)
   · simp only [subset_compl_singleton_iff,← defI,this,not_false_eq_true]
   · rw [← defI,h] at hx
     exact this hx
 have ⟨C1,hC1⟩:=isCompact_Icc.exists_bound_of_continuousOn f_cont
 use max C1 1,leMaxR C1 1
 intro X hX
 have Xpos:X>0:=ltLtLe X₀pos hX
 by_cases hXM:X≤M
 · rw[← divLe Xpos]
   calc
     f X≤‖f X‖:=le_norm_self _
     _≤C1:=hC1 X ⟨hX,hXM⟩
     _≤ max C1 1:=leMaxL C1 1
 · calc
     ln X^k≤‖ln X^k‖:=le_norm_self _
     _≤‖X^1‖:=mod_cast hM X (by linarith[hXM])
     _=1*X:=by
       rw[pow_one,oneMul]
       apply normNn
       exact Xpos.le
     _≤ max C1 1*X:=by
       rw[mul_le_mul_iff_left₀ Xpos]
       exact leMaxR C1 1
def I1BoundGenProp (η:ℝ→ℝ):Prop:=∃ C>0,∀(ε:ℝ) (_:0<ε)
   (_:ε<1)
   (X:ℝ) (_:3<X)
   {T:ℝ} (_:3<T),
   ‖I1 η ε X T‖≤C*X*ln X/(ε*T)
lemma I1Bound
   {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2) (hηd:ContDiff ℝ 1 η)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ x in Ioi 0,η x/x=1):
   I1BoundGenProp η:=by
 obtain ⟨M,Mpos,hM⟩:=mellin1b hηd hηs
 obtain ⟨K,K0,hK⟩:=zz7p
 refine ⟨(K+1)*M*rexp 1,posR,fun ε hε hε1 X hX T hT↦?_⟩
 have hX0:0<X:=arith
 have hl:1<ln X:=logt_gt_one hX.le
 have hl0:0<ln X:=arith
 set σ:ℝ:=1+(ln X)⁻¹ with hσ
 have hσ1:1<σ:=by linarith [inv_pos.2 hl0]
 have hσ2:σ≤2:=by linarith [inv_lt_one_of_one_lt₀ hl]
 have hb:∀ t:ℝ,‖mellinTerm η ε X (σ+t*I)‖≤
     (K+1)*M*rexp 1*X*ln X/ε*(‖(σ:ℂ)+t*I‖^2)⁻¹:=by
   intro t
   have hz:=hK σ t hσ1
   rw [show (σ-1)⁻¹=ln X by simp [hσ]] at hz
   have hm:=hM σ arith (σ+t*I) (by simp) (by simp;linarith) ε hε hε1
   have hx:‖(X:ℂ)^((σ:ℂ)+t*I)‖=rexp 1*X:=by
     rw [normCpowEqRpRePos hX0,show ((σ:ℂ)+t*I).re=σ by simp,hσ,
       Real.rpow_one_add' hX0.le posR,Real.rpow_inv_log hX0 (neGt arith),mulComm]
   simp only [mellinTerm,norm_mul,norm_div,norm_neg,hx] at hz ⊢
   calc _≤((K+1)*ln X)*(M*(ε*‖(σ:ℂ)+t*I‖^2)⁻¹)*(rexp 1*X):=by
         gcongr
         nlinarith [mulNN K0 (by linarith:(0:ℝ)≤Real.log X-1)]
     _=_:=ringR
 have hint:=(zz8i hε hε1 hX hσ1 hσ2 hηs
   hηp mass1 hηd).restrict (s:=Iic (-T))
 have hpk:=((zz8p σ (by linarith:(0:ℝ)<σ).ne').const_mul
   ((K+1)*M*rexp 1*X*ln X/ε)).restrict (s:=Iic (-T))
 have key:‖∫ t in Iic (-T),mellinTerm η ε X (σ+t*I)‖≤
     (K+1)*M*rexp 1*X*ln X/ε*T⁻¹:=
   (norm_integral_le_integral_norm _).trans <| (integral_mono hint.norm hpk hb).trans <| by
     rw [integral_const_mul];exact mulMonoL (zz8v σ T hT) posR
 unfold I1
 rw [show (1+((ln X)⁻¹:ℝ):ℂ)=(σ:ℂ) by simp [hσ],norm_mul,norm_mul,norm_I,oneMul]
 calc _≤1*((K+1)*M*rexp 1*X*ln X/ε*T⁻¹):=by
       gcongr
       simp only [oneDiv,norm_inv,norm_mul,normOfN,normReal,normEqAbs,
         absPos pi_pos,norm_I,mulOne]
       exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
   _=_:=ringR
lemma I9I1 {η:ℝ→ℝ} {ε X T:ℝ} (Xpos:0<X):
   I9 η ε X T=conj (I1 η ε X T):=by
 unfold I9 I1
 simp only [map_mul,map_div₀,conj_I,conjOfR,conj_ofNat,map_one]
 rw [negMul,mul_neg,← negMul]
 congr
 · ring
 · rw [← integral_conj,← integral_comp_neg_Ioi,integral_Ici_eq_integral_Ioi]
   apply setIntCongr <| measIoi
   intro t ht
   simp only
   rw[← zz05 Xpos]
   simp
def I9BoundGenProp (η:ℝ→ℝ):Prop:=∃ C>0,∀{ε:ℝ} (_:0<ε)
   (_:ε<1)
   (X:ℝ) (_:3<X)
   {T:ℝ} (_:3<T),
   ‖I9 η ε X T‖≤C*X*ln X/(ε*T)
lemma I9Bound
   {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2) (hηd:ContDiff ℝ 1 η)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ x in Ioi 0,η x/x=1):
   I9BoundGenProp η:=by
 obtain ⟨C,Cpos,bound⟩:=I1Bound hηs hηd hηp mass1
 refine ⟨C,Cpos,?_⟩
 intro ε εpos hε1 X X_gt T T_gt
 specialize bound ε εpos hε1 X X_gt T_gt
 rwa [I9I1 arith,norm_conj]
def I2BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A:ℝ):Prop:=∃ (C:ℝ) (_:0<C),
   ∀(X:ℝ) (_:3<X) {ε:ℝ} (_:0<ε)
   (_:ε<1) {T:ℝ} (_:3<T),
   let σ1:ℝ:=1-A/(ln T)^n
   ‖I2 η ε T X σ1‖≤C*X/(ε*T)
lemma I2GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {n1 n2:ℝ} (n1_pos:0<n1) (n2_pos:0<n2) {A C2:ℝ} (has_bound:zetaDHasBound n1 n2 A C2) (C₂pos:0<C2) (A_in:A∈Ioc 0 (1/2)):
   I2BoundGenProp n1 η A:=by
 obtain ⟨C1,C₁pos,Mbd⟩:=mellin1b hηd hηs
 obtain ⟨C3,C3_gt,hC3⟩:=IBound_aux1 3 numR n2_pos
 refine ⟨C1*C2*C3*rexp 1,posR,fun X hX ε hε hε1 T hT↦?_⟩
 dsimp only
 have hX0:0<X:=arith
 have hT0:0<T:=arith
 have hl:1<ln X:=logt_gt_one hX.le
 have hL:1<ln T^n1:=Real.one_lt_rpow (logt_gt_one hT.le) n1_pos
 have ha:A/ln T^n1<1/2:=(div_lt_iff₀ arith).2 (by nlinarith [A_in.2])
 have ha0:0<A/ln T^n1:=div_pos A_in.1 arith
 have hi:(ln X)⁻¹<1:=inv_lt_one_of_one_lt₀ hl
 have hi0:0<(ln X)⁻¹:=inv_pos.2 arith
 have hb:∀ σ∈uIoc (1-A/ln T^n1) (1+(ln X)⁻¹),
     ‖mellinTerm η ε X (σ-T*I)‖≤
     C1*C2*C3*rexp 1*X/(ε*T):=by
   intro σ hσ
   rw [uIoc_of_le arith] at hσ
   have hz:=has_bound σ (-T) (by rw [abs_neg,absPos hT0];exact hT)
     (by rw [mem_Ici,abs_neg,absPos hT0];linarith [hσ.1])
   rw [abs_neg,absPos hT0,show (σ:ℂ)+((-T:ℝ):ℂ)*I=σ-T*I by push_cast;ring] at hz
   replace hz:=hz.trans (mulMonoL (hC3 T hT.le) C₂pos.le)
   have hm:=Mbd (1-A/ln T^n1) arith (σ-T*I) (by simp;linarith [hσ.1])
     (by simp;linarith [hσ.2]) ε hε hε1
   have hs:T^2≤‖(σ:ℂ)-T*I‖^2:=by
     rw [sqNorm,show (σ:ℂ)-T*I=σ+(-T:ℝ)*I by push_cast;ring,
       Complex.normSq_add_mul_I];nlinarith
   have hx:‖(X:ℂ)^((σ:ℂ)-T*I)‖≤rexp 1*X:=by
     rw [normCpowEqRpRePos hX0]
     calc _≤X^(1+(ln X)⁻¹):=
           rpowExpLe arith (by simp;linarith [hσ.2])
       _=_:=by rw [Real.rpow_one_add' hX0.le posR,
           Real.rpow_inv_log hX0 (neGt arith),mulComm]
   simp only [mellinTerm,norm_mul,norm_div,norm_neg] at hz ⊢
   calc _≤C2*(C3*T)*(C1*(ε*T^2)⁻¹)*(rexp 1*X):=by
         gcongr
         exact hm.trans (by gcongr)
     _=_:=by field_simp
 have h6:‖1/(2*π*I)‖*|1+(ln X)⁻¹-(1-A/ln T^n1)|≤1:=by
   simp only [oneDiv,norm_inv,norm_mul,normOfN,normReal,normEqAbs,
     absPos pi_pos,norm_I,mulOne]
   rw [absPos arith,inv_mul_le_iff₀ posR]
   linarith [pi_gt_three]
 have hI:=normIntLeNormLeCst hb
 unfold I2
 rw [norm_mul]
 calc _≤‖1/(2*π*I)‖*(C1*C2*C3*rexp 1*X/(ε*T)*
         |1+(ln X)⁻¹-(1-A/ln T^n1)|):=by gcongr
   _=‖1/(2*π*I)‖*|1+(ln X)⁻¹-(1-A/ln T^n1)| *
         (C1*C2*C3*rexp 1*X/(ε*T)):=ringR
   _≤_:=mul_le_of_le_one_left posR h6
lemma I8I2 {η:ℝ→ℝ}
   {X ε T σ1:ℝ} (T_gt:3<T):
   I8 η ε X T σ1=-conj (I2 η ε X T σ1):=by
 unfold I2 I8
 rw[map_mul,← negMul]
 congr
 · simp[conj_ofNat]
 · rw[← zz1k]
   apply intCongr
   intro σ hσ
   simp only []
   rw[← zz05]
   · simp only [map_sub,conjOfR,map_mul,conj_I,mul_neg,sub_neg_eq_add]
   · exact lt_trans numR T_gt
def I8BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A:ℝ):Prop:=∃ (C:ℝ) (_:0<C),
   ∀(X:ℝ) (_:3<X) {ε:ℝ} (_:0<ε)
   (_:ε<1)
   {T:ℝ} (_:3<T),
   let σ1:ℝ:=1-A/(ln T)^n
   ‖I8 η ε T X σ1‖≤C*X/(ε*T)
lemma I8GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {n1 n2:ℝ} (n1_pos:0<n1) (n2_pos:0<n2) {A C2:ℝ} (has_bound:zetaDHasBound n1 n2 A C2) (C2_pos:0<C2) (A_in:A∈Ioc 0 (1/2)):
   I8BoundGenProp n1 η A:=by
 obtain ⟨C,hC,i2Bound⟩:=I2GenBound hηs hηd n1_pos n2_pos has_bound C2_pos A_in
 use C,hC
 intro X hX ε hε0 hε1 T hT σ1
 let i2Bound:=i2Bound X hX hε0 hε1 hT
 rw[I8I2 hX,norm_neg,norm_conj]
 exact i2Bound
lemma Real.log_le_const_mul_rpow {c x:ℝ} (hc:0<c) (hx:0<x):
   ln x≤c*x^(1/c):=by
 have h:=logSubOne (rpowPos hx (1/c));rw [Real.log_rpow hx] at h
 have h':=mulMonoL h hc.le;field_simp at h'
 nlinarith [rpowPos hx (1/c)]
lemma zz2a:
 ∀ n:ℝ,(n_pos:0<n)→
   ∃ C:ℝ,0<C∧∀ T>3,∫ x in Ioo 3 T,(ln x)^n/x^2<C:=by
 intro n n_pos
 set c:ℝ:=2*n with cDef
 have cpos:0<c:=arith
 set g:ℝ→ℝ:=fun x=> c^n*x^(-(3/2):ℝ) with gDef
 have g_nn:∀ x∈Ioi (3:ℝ),0≤g x:=by
   intro x hx;simp only [mem_Ioi] at hx
   exact mulNN (rpowNN arith _) (rpowNN arith _)
 have gInt_nonneg:0≤∫ x in Ioi (3:ℝ),g x:=setIntegral_nonneg measIoi g_nn
 have g_integrable:IntegrableOn g (Ioi 3):=
   Integrable.const_mul (integrableOn_Ioi_rpow_of_lt arith arith) _
 have g_mono:∀ x∈Ioi (3:ℝ),ln x^n/x^2≤g x:=by
   intro x hx;simp only [mem_Ioi] at hx
   have xpos:0<x:=arith
   have logxPos:0<ln x:=by
     rw [Real.log_pos_iff xpos.le]
     linarith
   have logBnd:=rpLeRp logxPos.le (Real.log_le_const_mul_rpow cpos xpos) n_pos.le
   rw [mulRp cpos.le (rpowNN xpos.le _),← rpMul xpos.le,cDef] at logBnd
   field_simp at logBnd
   have:-((3:ℝ)/2)=(1/2)-2:=numR
   simp only [cDef,gDef,this,Real.rpow_sub xpos,← mul_div_assoc,rpow_ofNat]
   exact (div_le_div_iff_of_pos_right (sq_pos_iff.mpr (neGt xpos))).mpr logBnd
 refine ⟨1+(∫ x in Ioi (3:ℝ),g x),arith,fun T _=> ?_⟩
 calc
   _≤∫ (x:ℝ) in Ioo 3 T,g x:=by
     refine setIntegral_mono_on (monoSet (ContinuousOn.integrableOn_Icc
       (ContinuousOn.div (ContinuousOn.rpow_const (ContinuousOn.log (continuousOn_id' _)
       (fun x hx↦?_)) ?_) (ContinuousOn.fun_pow (continuousOn_id' _) _)
       (fun x hx↦pow_ne_zero _ ?_))) Ioo_subset_Icc_self)
       (monoSet g_integrable Ioo_subset_Ioi_self) measurableSet_Ioo
       (fun x hx↦g_mono x hx.1)
     · linarith [hx.1]
     · simp only [mem_Icc,ne_eq,log_eq_zero,not_or,n_pos.le,or_true,implies_true]
     · linarith [hx.1]
   _≤∫ (x:ℝ) in Ioi 3,g x:=by
     refine setIntegral_mono_set g_integrable ?_ (LE.le.eventuallyLE Ioo_subset_Ioi_self)
     exact MeasureTheory.ae_restrict_of_forall_mem measIoi (fun x hx↦g_nn x hx)
 linarith
def I3BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A:ℝ):Prop:=∃ (C:ℝ) (_:0<C),
   ∀ (X:ℝ) (_:3<X)
     {ε:ℝ} (_:0<ε) (_:ε<1)
     {T:ℝ} (_:3<T),
     let σ1:ℝ:=1-A/(ln T)^n
     ‖I3 η ε T X σ1‖≤C*X*X^(- A/(ln T^n))/ε
lemma I3GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {n1 n2:ℝ} (n1_pos:0<n1) (n2_pos:0<n2) {A Cζ:ℝ} (hCζ:zetaDHasBound n1 n2 A Cζ) (Cζpos:0<Cζ) (hA:A∈Ioc 0 (1/2)):
   I3BoundGenProp n1 η A:=by
 obtain ⟨CM,CMpos,CMhyp⟩:=mellin1b hηd hηs
 obtain ⟨Cint,Cintpos,Cinthyp⟩:=zz2a n2 n2_pos
 refine ⟨Cint*CM*Cζ,posR,fun X hX ε hε hε1 T hT↦?_⟩
 dsimp only
 have hX0:0<X:=arith
 have hL:1<ln T^n1:=Real.one_lt_rpow (logt_gt_one hT.le) n1_pos
 have ha:A/ln T^n1<1/2:=(div_lt_iff₀ arith).2 (by nlinarith [hA.2])
 have ha0:0<A/ln T^n1:=div_pos hA.1 arith
 have hne:∀ x∈uIcc (-T) (-3),x≠0:=fun x hx↦by
   rw [uIccLe arith] at hx;exact (by linarith [hx.2]:x<0).ne
 have cont:ContOn (fun t:ℝ↦ln |t|^n2/t^2) (uIcc (-T) (-3)):=
   ((continuous_abs.continuousOn.log fun x hx↦abs_ne_zero.2 (hne x hx)).rpow_const
     fun _ _↦Or.inr n2_pos.le).div (continuousOn_pow 2) fun x hx↦pow_ne_zero 2 (hne x hx)
 have hint:∫ t in (-T)..(-3),ln |t|^n2/t^2≤Cint:=by
   rw [← intCompNeg]
   simp only [abs_neg,log_abs,even_two,Even.neg_pow]
   rw [intLe hT.le,integral_Ioc_eq_integral_Ioo]
   exact (Cinthyp T hT).le
 have hb:∀ᵐ t,t∈Ioc (-T) (-3)→‖mellinTerm η ε X
     ((1-A/ln T^n1:ℝ)+t*I)‖≤
     Cζ*CM*X^(1-A/ln T^n1)/ε*(ln |t|^n2/t^2):=by
   filter_upwards [compl_mem_ae_iff.2 (measure_singleton (-3:ℝ))] with t h3 ht
   have ht0:t<0:=by linarith [ht.2]
   have h3t:3< |t|:=by rw [abs_of_neg ht0];linarith [lt_of_le_of_ne ht.2 h3]
   have hlt:0<ln |t|:=by linarith [logt_gt_one h3t.le]
   have hz:=hCζ (1-A/ln T^n1) t h3t (sub_le_sub_left (divAntiL hA.1.le
     (rpowPos hlt _) (rpLeRp hlt.le (logMono arith
     (by rw [abs_of_neg ht0];linarith [ht.1])) n1_pos.le)) 1)
   have hm:=CMhyp (1-A/ln T^n1) arith ((1-A/ln T^n1:ℝ)+t*I)
     (by simp) (by simp;linarith) ε hε hε1
   have hs:t^2≤‖((1-A/ln T^n1:ℝ):ℂ)+t*I‖^2:=by
     rw [sqNorm,Complex.normSq_add_mul_I];nlinarith
   have hx:‖(X:ℂ)^(((1-A/ln T^n1:ℝ):ℂ)+t*I)‖=
       X^(1-A/ln T^n1):=by
     rw [normCpowEqRpRePos hX0];simp
   have ht2:t≠0:=ht0.ne
   simp only [mellinTerm,norm_mul,norm_div,norm_neg,hx] at hz ⊢
   calc _≤Cζ*ln |t|^n2*(CM*(ε*t^2)⁻¹)*X^(1-A/ln T^n1):=by
         gcongr
         exact hm.trans (by gcongr)
     _=_:=ringR
 have hi:=intervalIntegral.norm_integral_le_of_norm_le arith hb
   (cont.intervalIntegrable.const_mul (Cζ*CM*X^(1-A/ln T^n1)/ε))
 rw [intCstMul] at hi
 unfold I3
 rw [norm_mul,norm_mul,norm_I,oneMul]
 calc _≤1*(Cζ*CM*X^(1-A/ln T^n1)/ε*Cint):=by
       gcongr
       · simp only [oneDiv,norm_inv,norm_mul,normOfN,normReal,normEqAbs,
           absPos pi_pos,norm_I,mulOne]
         exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
       · exact hi.trans (mulMonoL hint posR)
   _=_:=by
       rw [show (1:ℝ)-A/ln T^n1=1+-A/ln T^n1 by ring,rpAdd hX0,
         rpOne]
       ring
lemma I7I3 {η:ℝ→ℝ} {ε X T σ1:ℝ} (Xpos:0<X):
   I7 η ε T X σ1=conj (I3 η ε T X σ1):=by
 unfold I3 I7
 simp only [map_mul,map_div₀,conj_I,conjOfR,conj_ofNat,map_one]
 rw [negMul,mul_neg,← negMul]
 congr
 · ring
 · rw [← zz1k,← intCompNeg]
   apply intCongr
   intro t ht
   simp only
   rw [← zz05 Xpos]
   simp
def I7BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A:ℝ):Prop:=∃ (C:ℝ) (_:0<C),
   ∀ (X:ℝ) (_:3<X)
     {ε:ℝ} (_:0<ε) (_:ε<1)
     {T:ℝ} (_:3<T),
     let σ1:ℝ:=1-A/(ln T)^n
     ‖I7 η ε T X σ1‖≤C*X*X^(- A/(ln T^n))/ε
lemma I7GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {n1 n2:ℝ} (n1_pos:0<n1) (n2_pos:0<n2) {A Cζ:ℝ} (hCζ:zetaDHasBound n1 n2 A Cζ) (Cζpos:0<Cζ) (hA:A∈Ioc 0 (1/2)):
   I7BoundGenProp n1 η A:=by
 obtain ⟨C,Cpos,bound⟩:=I3GenBound hηs hηd n1_pos n2_pos hCζ Cζpos hA
 refine ⟨C,Cpos,fun X X_gt ε εpos hε1 T T_gt↦?_⟩
 specialize bound X X_gt εpos hε1 T_gt
 intro σ1
 rwa [I7I3 arith,norm_conj]
def I4BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A σ2:ℝ):Prop:=∃ (C:ℝ) (_:0≤C) (Tlb:ℝ) (_:3<Tlb),
   ∀ (X:ℝ) (_:3<X)
   {ε:ℝ} (_:0<ε) (_:ε<1)
   {T:ℝ} (_:Tlb<T),
   let σ1:ℝ:=1-A/(ln T)^n
   ‖I4 η ε X σ1 σ2‖≤C*X*X^(- A/(ln T^n))/ε
lemma I4GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {σ2:ℝ} (hHolo:zetaDIsHoloSmall σ2) (hσ₂:σ2∈Ioo 0 1)
   {n:ℝ} (n_pos:n>0) {A:ℝ} (hA:A∈Ioc 0 (1/2)):
   I4BoundGenProp n η A σ2:=by
 obtain ⟨σ₂0,σ₂1⟩:=hσ₂
 obtain ⟨K,hK⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc σ2 1)
   (f:=fun σ:ℝ↦deriv zeta (σ-3*I)/zeta (σ-3*I)) <|
   hHolo.continuousOn.comp (by fun_prop) fun σ hσ↦⟨⟨by
     simpa [uIccLe (σ₂1.le.trans one_le_two)] using ⟨hσ.1,by linarith [hσ.2]⟩,by simp⟩,
     fun h↦by simpa using congr_arg im h⟩
 obtain ⟨D,Dpos,hD⟩:=mellin1b hηd hηs
 refine ⟨|K| *D,posR,max 4 (rexp ((A/(1-σ2))^n⁻¹)),numR,?_⟩
 intro X hX ε hε hε1 T hT
 dsimp only
 have hX0:0<X:=arith
 have hT0:0<T:=by linarith [(leMaxL _ _).trans_lt hT]
 have hL:0<ln T^n:=rpowPos (logPos (by linarith [(leMaxL _ _).trans_lt hT])) n
 have h0:0≤A/(1-σ2):=divNN hA.1.le arith
 have h1:(A/(1-σ2))^n⁻¹<ln T:=
   (Real.lt_log_iff_exp_lt hT0).2 ((leMaxR _ _).trans_lt hT)
 have h2:=Real.rpow_lt_rpow (rpowNN h0 _) h1 n_pos
 rw [Real.rpow_inv_rpow h0 n_pos.ne',div_lt_iff₀ arith] at h2
 have ha0:0<A/ln T^n:=div_pos hA.1 hL
 have ha1:A/ln T^n≤1-σ2:=(divLe hL).2 arith
 rw [neg_div]
 generalize A/ln T^n=a at ha0 ha1 ⊢
 have hb:∀ σ∈uIoc σ2 (1-a),‖mellinTerm η ε X (σ-3*I)‖≤
     |K| *D*X*X^(-a)/ε:=by
   intro σ hσ
   rw [uIoc_of_le arith] at hσ
   have hs:1≤‖(σ:ℂ)-3*I‖^2:=by
     have:=Complex.abs_im_le_norm ((σ:ℂ)-3*I)
     simp only [sub_im,ofReal_im,mul_im,re_ofNat,I_im,mulOne,im_ofNat,I_re,mulZero,
       addZero,zero_sub,abs_neg] at this
     nlinarith [absPos (by norm_num:(0:ℝ)<3)]
   have hm:=hD σ2 σ₂0 (σ-3*I) (by simp;linarith [hσ.1]) (by simp;linarith [hσ.2]) ε hε hε1
   have hx:‖(X:ℂ)^((σ:ℂ)-3*I)‖≤X*X^(-a):=by
     rw [normCpowEqRpRePos hX0,← Real.rpow_one_add' hX0.le (neGt arith)]
     exact rpowExpLe arith (by simp;linarith [hσ.2])
   have hk:=(hK σ ⟨hσ.1.le,by linarith [hσ.2]⟩).trans (le_abs_self K)
   simp only [mellinTerm,norm_mul,norm_div,norm_neg] at hk ⊢
   calc _≤|K| *(D*(ε*1)⁻¹)*(X*X^(-a)):=by
         gcongr
         exact hm.trans (by gcongr)
     _=_:=by field_simp
 unfold I4
 rw [norm_mul]
 calc _≤1*(|K| *D*X*X^(-a)/ε*|1-a-σ2|):=by
       gcongr
       · simp only [oneDiv,norm_inv,norm_mul,normOfN,normReal,normEqAbs,
           absPos pi_pos,norm_I,mulOne]
         exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
       · exact normIntLeNormLeCst hb
   _≤_:=by
       rw [oneMul,absNn (by linarith:(0:ℝ)≤1-a-σ2)]
       exact mul_le_of_le_one_right posR arith
lemma I6I4 {η:ℝ→ℝ} {ε X σ1 σ2:ℝ} (Xpos:0<X):
   I6 η ε X σ1 σ2=-conj (I4 η ε X σ1 σ2):=by
 unfold I6 I4
 simp only [map_mul,map_div₀,conjOfR,conj_I,map_one,conj_ofNat]
 rw [← negMul]
 congr
 · ring
 · rw [← zz1k]
   apply intCongr
   intro σ hσ
   simp only
   rw[← zz05 Xpos]
   simp [conj_ofNat]
def I6BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A σ2:ℝ):Prop:=∃ (C:ℝ) (_:0≤C) (Tlb:ℝ) (_:3<Tlb),
   ∀ (X:ℝ) (_:3<X)
   {ε:ℝ} (_:0<ε) (_:ε<1)
   {T:ℝ} (_:Tlb<T),
   let σ1:ℝ:=1-A/(ln T)^n
   ‖I6 η ε X σ1 σ2‖≤C*X*X^(- A/(ln T^n))/ε
lemma I6GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {σ2:ℝ} (hHolo:zetaDIsHoloSmall σ2) (hσ₂:σ2∈Ioo 0 1)
   {n:ℝ} (n_pos:0<n) {A:ℝ} (hA:A∈Ioc 0 (1/2)):
   I6BoundGenProp n η A σ2:=by
 obtain ⟨C,Cpos,Tlb,Tlb_gt,bound⟩:=I4GenBound hηs hηd hHolo hσ₂ n_pos hA
 refine ⟨C,Cpos,Tlb,Tlb_gt,fun X X_gt ε εpos hε1 T T_gt↦?_⟩
 specialize bound X X_gt εpos hε1 T_gt
 intro σ1
 rwa [I6I4 arith,norm_neg,norm_conj]
def I5BoundGenProp (η:ℝ→ℝ) (σ2:ℝ):Prop:=∃ (C:ℝ) (_:0<C),
   ∀ (X:ℝ) (_:3<X) {ε:ℝ} (_:0<ε) (_:ε<1),
   ‖I5 η ε X σ2‖≤C*X^σ2/ε
lemma I5Bound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {σ2:ℝ} (hHolo:zetaDIsHoloSmall σ2) (hσ₂:σ2∈Ioo 0 1):
   I5BoundGenProp η σ2:=by
 obtain ⟨σ₂0,σ₂1⟩:=hσ₂
 obtain ⟨K,hK⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-3:ℝ) 3)
   (f:=fun t:ℝ↦deriv zeta (σ2+t*I)/zeta (σ2+t*I)) <|
   hHolo.continuousOn.comp (by fun_prop) fun t ht↦⟨⟨by simp,by
     rw [uIccLe numR];simpa using ht⟩,fun h↦by simp [extIff] at h;linarith [h.1]⟩
 obtain ⟨D,Dpos,hD⟩:=mellin1b hηd hηs
 refine ⟨(|K|+1)*D/σ2^2,posR,fun X hX ε hε hε1↦?_⟩
 have hX0:0<X:=arith
 have hb:∀ t∈uIoc (-3:ℝ) 3,‖mellinTerm η ε X (σ2+t*I)‖≤
     (|K|+1)*D/σ2^2*X^σ2/ε:=by
   intro t ht
   rw [uIoc_of_le numR] at ht
   have hs:σ2^2≤‖(σ2:ℂ)+t*I‖^2:=by
     rw [sqNorm,Complex.normSq_add_mul_I];nlinarith [sqNN t]
   have hm:=hD σ2 σ₂0 (σ2+t*I) (by simp) (by simp;linarith) ε hε hε1
   have hx:‖(X:ℂ)^((σ2:ℂ)+t*I)‖≤X^σ2:=by
     rw [normCpowEqRpRePos hX0];simp
   have hk:=(hK t ⟨ht.1.le,ht.2⟩).trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
   simp only [mellinTerm,norm_mul,norm_div,norm_neg] at hk ⊢
   calc _≤(|K|+1)*(D*(ε*σ2^2)⁻¹)*X^σ2:=by
         gcongr
         exact hm.trans (by gcongr)
     _=_:=ringR
 have hi:=normIntLeNormLeCst hb
 rw [show |(3:ℝ)- -3|=6 by norm_num] at hi
 have h6:‖1/(2*π*I)‖*6≤1:=by
   simp only [oneDiv,norm_inv,norm_mul,normOfN,normReal,normEqAbs,
     absPos pi_pos,norm_I,mulOne]
   rw [inv_mul_le_iff₀ posR];linarith [pi_gt_three]
 unfold I5
 rw [norm_mul,norm_mul,norm_I,oneMul]
 calc _≤‖1/(2*π*I)‖*((|K|+1)*D/σ2^2*X^σ2/ε*6):=by gcongr
   _=‖1/(2*π*I)‖*6*((|K|+1)*D/σ2^2*X^σ2/ε):=ringR
   _≤_:=mul_le_of_le_one_left posR h6
def stripHyp (n1 n2:ℝ):Prop:=∃ A C:ℝ,0<C∧A∈Ioc 0 (1/2)∧zetaDHasBound n1 n2 A C
   ∧∀ (T:ℝ) (_:3≤T),
   HoloOn (fun (s:ℂ)↦deriv zeta s/(zeta s))
   (((Icc ((1:ℝ)-A/ln T^n1) 2)×ℂ (Icc (-T) T)) \ {1})
lemma zz70 {n1 n2:ℝ}
 (LogDerivZetaBndUnif:derivHyp n1 n2)
 (LogDerivZetaHolcLargeT:holoHyp n1):
 stripHyp n1 n2:=by
 obtain ⟨A1,A1_in,C,C_pos,zeta_bnd⟩:=LogDerivZetaBndUnif
 obtain ⟨A2,A2_in,holo⟩:=LogDerivZetaHolcLargeT
 refine ⟨min A1 A2,C,C_pos,?_,?_,?_⟩
 · exact ⟨lt_min A1_in.1 A2_in.1,leTrans (minLeL _ _) A1_in.2⟩
 · intro σ T hT hσ
   apply zeta_bnd _ _ hT
   apply mem_Ici.mpr (leTrans _ hσ)
   gcongr
   · bound
   · apply minLeL
 · intro T hT
   apply (holo _ hT).mono
   intro s hs
   simp only [Set.mem_sdiff,memSingIff,mem_reProdIm] at hs ⊢
   refine ⟨?_,hs.2⟩
   refine ⟨?_,hs.1.2⟩
   refine ⟨?_,hs.1.1.2⟩
   apply leTrans _ hs.1.1.1
   gcongr
   · bound
   · apply minLeR
lemma zz7b:stripHyp 9 9:=by
 exact zz70 zzbf zzae
lemma zzai {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Icc (1/2) 2)
   (mass1:∫ x in Ioi 0,ν x/x=1):
   ∃ ε₀ c:ℝ,0<ε₀∧0<c∧
   ∀ ε∈Ioo 0 ε₀,‖mellin (fun x↦(smoothF ν ε x:ℂ)) 1-1‖≤c*ε:=by
 have:=mellin1c diffν suppν mass1
 rw [Asymptotics.isBigO_iff'] at this
 rcases this with ⟨c,cpos,hc⟩
 unfold Filter.Eventually at hc
 rw [mem_nhdsGT_iff_exists_Ioo_subset] at hc
 rcases hc with ⟨ε₀,ε₀pos,h⟩
 refine ⟨ε₀,c,ε₀pos,cpos,fun ε hε↦?_⟩
 specialize h hε
 rw [memPred,id_eq,normNn hε.1.le] at h
 exact h
open Filter Topology
lemma x_ε_to_inf (c:ℝ) {B:ℝ} (B_le:B<1):Tends
   (fun x↦x*expR (-c*(ln x)^B)) top top:=by
 have coeff_to_zero {B:ℝ} (B_le:B<1):
     Tends (fun x↦ln x^(B-1)) top (𝓝 0):=by
   have B_minus_1_neg:B-1<0:=arith
   rw [← Real.zero_rpow (ne_of_lt B_minus_1_neg),
     zero_rpow (ne_of_lt B_minus_1_neg)]
   have one_minus_B_pos:0<1-B:=arith
   rw [show B-1=-(1-B) by ring]
   have:∀ᶠ (x:ℝ) in top,ln x^(-(1-B))=(ln x^((1-B)))⁻¹:=by
     filter_upwards [evGE (1:ℝ)] with x hx
     apply rpNeg
     exact logNN hx
   rw [tendsto_congr' this]
   apply tendsto_inv_atTop_zero.comp
   apply (tendstoRpTop one_minus_B_pos).comp
   exact tendstoLogTop
 have log_sub_log_pow_inf (c:ℝ) {B:ℝ} (B_le:B<1):
     Tends (fun (x:ℝ)↦ln x-c*ln x^B) top top:=by
   have factor_form:∀ x>1,ln x-c*ln x^B=
       ln x*(1-c*ln x^(B-1)):=by
     intro x hx
     ring_nf
     congr! 1
     rw [mulAssoc,mulComm (ln x),mulAssoc]
     congr! 1
     have log_pos:0<ln x:=logPos hx
     rw [(by simp:Real.log x^(-1+B)*Real.log x=
       Real.log x^(-1+B)*(Real.log x)^(1:ℝ))]
     rw [← rpAdd log_pos]
     ring_nf
   have coeff_to_one:Tends (fun x↦1-c*ln x^(B-1)) top (𝓝 1):=by
     specialize coeff_to_zero B_le
     apply cstMul c at coeff_to_zero
     convert (tendsto_const_nhds (x:=(1:ℝ)) (f:=(top:Filter ℝ))).sub coeff_to_zero
     ring
   have eventually_factored:∀ᶠ x in top,ln x-c*ln x^B=
   ln x*(1-c*ln x^(B-1)):=by
     filter_upwards [evGT (1:ℝ)] with x hx
     exact factor_form x hx
   rw [tendsto_congr' eventually_factored]
   apply Tendsto.atTop_mul_pos (by norm_num:(0:ℝ)<1) tendstoLogTop coeff_to_one
 have x_εx_eq (c B:ℝ):∀ᶠ (x:ℝ) in top,x*rexp (-c*ln x^B)=
       rexp (ln x-c*ln x^B):=by
   filter_upwards [evGT 0] with x hx_pos
   conv=>
     enter [1,1]
     rw [(expLog hx_pos).symm]
   rw [← expAdd]
   ring_nf
 rw [tendsto_congr' (x_εx_eq c B)]
 exact tendsto_exp_atTop.comp (log_sub_log_pow_inf c B_le)
lemma zzc4 {n1 n2:ℝ}
 (LogDerivZetaBoundedAndHolo:stripHyp n1 n2)
 (n1_pos:0<n1) (n2_pos:0<n2):∃ c>0,
 (ψ-id)=O[top]
   fun (x:ℝ)↦x*expR (-c*(ln x)^((1:ℝ)/(1+n1))):=by
 have ⟨ν,ContDiffν,ν_nonneg',ν_supp,ν_massOne'⟩:=zzbc
 have ContDiff1ν:ContDiff ℝ 1 ν:=ContDiffν.of_le (by simp)
 have ν_nonneg:∀ x>0,0≤ν x:=fun x _↦ν_nonneg' x
 have ν_massOne:∫ x in Ioi 0,ν x/x=1:=by rwa [← integral_Ici_eq_integral_Ioi]
 obtain ⟨A,C_bnd,C_bnd_pos,A_in_Ioc,zeta_bnd,holo1⟩:=LogDerivZetaBoundedAndHolo
 obtain ⟨σ2,σ₂InIoo,holo2⟩:=zetaDHolcSmallT'
 obtain ⟨c_close,c_close_pos,h_close⟩:=smoothClose ContDiff1ν ν_supp ν_nonneg ν_massOne
 obtain ⟨ε_main,C_main,ε_main_pos,C_main_pos,h_main⟩:=zzai ContDiff1ν ν_supp ν_massOne
 obtain ⟨c₁,c₁pos,hc1⟩:=I1Bound ν_supp ContDiff1ν ν_nonneg ν_massOne
 obtain ⟨c₂,c₂pos,hc2⟩:=I2GenBound ν_supp ContDiff1ν n1_pos n2_pos zeta_bnd C_bnd_pos A_in_Ioc
 obtain ⟨c3,c₃pos,hc3⟩:=I3GenBound ν_supp ContDiff1ν n1_pos n2_pos zeta_bnd C_bnd_pos A_in_Ioc
 obtain ⟨c5,c₅pos,hc5⟩:=I5Bound ν_supp ContDiff1ν holo2 σ₂InIoo
 obtain ⟨c7,c₇pos,hc7⟩:=I7GenBound ν_supp ContDiff1ν n1_pos n2_pos zeta_bnd C_bnd_pos A_in_Ioc
 obtain ⟨c8,c₈pos,hc8⟩:=I8GenBound ν_supp ContDiff1ν n1_pos n2_pos zeta_bnd C_bnd_pos A_in_Ioc
 obtain ⟨c9,c₉pos,hc9⟩:=I9Bound ν_supp ContDiff1ν ν_nonneg ν_massOne
 obtain ⟨c4,c₄pos,Tlb4,Tlb₄bnd,hc4⟩:=I4GenBound ν_supp ContDiff1ν holo2 σ₂InIoo n1_pos A_in_Ioc
 obtain ⟨c6,c₆pos,Tlb6,Tlb₆bnd,hc6⟩:=I6GenBound ν_supp ContDiff1ν holo2 σ₂InIoo n1_pos A_in_Ioc
 let C':=c_close+C_main
 let C'':=c₁+c₂+c8+c9
 let C''':=c3+c4+c6+c7
 have hA0:=A_in_Ioc.1
 let c:ℝ:=A^((1:ℝ)/(1+n1))/4
 have cpos:0<c:=by simp only [c];positivity
 refine ⟨c,cpos,?_⟩
 rw [bigOIff]
 let C:ℝ:=C'+C''+C'''+c5
 refine ⟨C,?_⟩
 let c_εx:ℝ:=A^((1:ℝ)/(1+n1))/2
 have c_εx_pos:0<c_εx:=by simp only [c_εx];positivity
 let c_Tx:ℝ:=A^((1:ℝ)/(1+n1))
 have c_Tx_pos:0<c_Tx:=by simp only [c_Tx];positivity
 let εx:=(fun x↦expR (-c_εx*(ln x)^((1:ℝ)/(1+n1))))
 let Tx:=(fun x↦expR (c_Tx*(ln x)^((1:ℝ)/(1+n1))))
 have one_div_succ_n₁_pos:0<(1:ℝ)/(1+n1):=by
   simp only [oneDiv,inv_pos]
   linarith
 have one_div_succ_n₁_lt_one:(1:ℝ)/(1+n1)<1:=by
   rw [oneDiv,inv_lt_one₀ (one_div_pos.mp one_div_succ_n₁_pos)]
   norm_num [n1_pos]
 have Tx_to_inf:Tends Tx top top:=by
   unfold Tx
   apply tendsto_exp_atTop.comp
   apply Tendsto.pos_mul_atTop c_Tx_pos tendsto_const_nhds
   exact (tendstoRpTop one_div_succ_n₁_pos).comp tendstoLogTop
 have ex_to_zero:Tends εx top (𝓝 0):=by
   unfold εx
   apply Real.tendsto_exp_atBot.comp
   have this (x):-c_εx*ln x^((1:ℝ)/(1+n1))=-(c_εx*ln x^((1:ℝ)/(1+n1))):=by
     ring
   simp_rw [this]
   rw [tendsto_neg_atBot_iff]
   apply Tendsto.const_mul_atTop c_εx_pos
   exact (tendstoRpTop one_div_succ_n₁_pos).comp tendstoLogTop
 have eventually_εx_lt_one:∀ᶠ (x:ℝ) in top,εx x<1:=by
   apply (tendsto_order.mp ex_to_zero).2
   norm_num
 have eventually_2_lt:∀ᶠ (x:ℝ) in top,2<x*εx x:=by
   have:=x_ε_to_inf c_εx one_div_succ_n₁_lt_one
   exact this.eventually_gt_atTop 2
 have eventually_T_gt_3:∀ᶠ (x:ℝ) in top,3<Tx x:=by
   exact Tx_to_inf.eventually_gt_atTop 3
 have eventually_T_gt_Tlb₄:∀ᶠ (x:ℝ) in top,Tlb4<Tx x:=by
   exact Tx_to_inf.eventually_gt_atTop _
 have eventually_T_gt_Tlb₆:∀ᶠ (x:ℝ) in top,Tlb6<Tx x:=by
   exact Tx_to_inf.eventually_gt_atTop _
 have eventually_σ₂_lt_σ₁:∀ᶠ (x:ℝ) in top,σ2<1-A/(ln (Tx x))^n1:=by
   apply (tendsto_order.mp ?_).1
   · exact σ₂InIoo.2
   have:=tendsto_inv_atTop_zero.comp ((tendstoRpTop n1_pos).comp
     (tendstoLogTop.comp Tx_to_inf))
   have:=cstMul (b:=A) this
   convert (tendsto_const_nhds (x:=(1:ℝ))).sub this using 2
   · simp only [comp_apply,divEqMulInv]
   · simp
 have eventually_ε_lt_ε_main:∀ᶠ (x:ℝ) in top,εx x<ε_main:=by
   apply (tendsto_order.mp ex_to_zero).2
   assumption
 have event_logX_ge:∀ᶠ (x:ℝ) in top,1≤ln x:=by
   apply tendstoLogTop.eventually_ge_atTop
 have event_1_aux_1 {const1 const2:ℝ} (const1pos:0<const1) (const2pos:0<const2):
   ∀ᶠ (x:ℝ) in top,
   rexp (-const1*ln x^const2)*ln x≤
   rexp 0:=by
     have:=((isLittleO_log_rpow_atTop const2pos).bound const1pos)
     have:∀ᶠ (x:ℝ) in top,ln (ln x)≤
         const1*(ln x)^const2:=by
       have:=tendstoLogTop.eventually this
       filter_upwards [this,evGT 10] with x hx x_gt
       convert hx using 1
       · rw [normNn]
         exact logNN (logt_gt_one arith).le
       · congr! 1
         rw [normNn]
         apply rpowNN
         apply logNN
         linarith
     have loglogx:∀ᶠ (x:ℝ) in top,
         ln x=rexp (ln (ln x)):=by
       filter_upwards [evGT 3] with x hx
       rw [expLog]
       apply logPos
       linarith
     filter_upwards [loglogx,this] with x loglogx hx
     conv=>
       enter [1,2]
       rw [loglogx]
     rw [← expAdd]
     apply Real.exp_monotone
     grw [hx]
     simp
 have event_1_aux {const1 const1' const2:ℝ} (const1bnds:const1'<const1)
   (const2pos:0<const2):
   ∀ᶠ (x:ℝ) in top,
   rexp (-const1*ln x^const2)*ln x≤
   rexp (-const1'*ln x^const2):=by
     have:0<const1-const1':=arith
     filter_upwards [event_1_aux_1 this const2pos] with x hx
     have:rexp (-const1*ln x^const2)*ln x
       =rexp (-(const1')*ln x^const2)
         *rexp (-(const1-const1')*ln x^const2)*ln x:=by
         congr! 1
         rw [← expAdd]
         congr! 1
         ring
     rw [this,
       mulAssoc]
     grw [hx]
     simp
 have event_1:∀ᶠ (x:ℝ) in top,C'*(εx x)*x*ln x≤
     C'*x*rexp (-c*ln x^((1:ℝ)/(1+n1))):=by
   unfold c εx c_εx
   have const1bnd:(A^((1:ℝ)/(1+n1))/4)<(A^((1:ℝ)/(1+n1))/2):=by
       linarith
   have this (x):
     C'*rexp (-(A^((1:ℝ)/(1+n1))/2)*ln x^((1:ℝ)/(1+n1)))*x*ln x=
     C'*x*(rexp (-(A^((1:ℝ)/(1+n1))/2)*ln x^((1:ℝ)/(1+n1)))*ln x):=ringR
   simp_rw [this]
   filter_upwards [event_1_aux const1bnd one_div_succ_n₁_pos,evGT 3] with x x_bnd x_gt
   grw [x_bnd]
 have event_2:∀ᶠ (x:ℝ) in top,C''*x*ln x/(εx x*Tx x)≤
     C''*x*rexp (-c*ln x^((1:ℝ)/(1+n1))):=by
   unfold c εx c_εx Tx c_Tx
   set const2:ℝ:=1/(1+n1)
   have const2bnd:0<const2:=one_div_succ_n₁_pos
   set const1:=(A^const2/2)
   set const1':=(A^const2/4)
   have this (x):-(-const1*ln x^const2+A^const2*ln x^const2)=
     -(A^const2-const1)*ln x^const2:=ringR
   simp_rw [← expAdd,divEqMulInv,← Real.exp_neg,this]
   have const1bnd:const1'<(A^const2-const1):=by
     unfold const1' const1
     linarith
   filter_upwards [event_1_aux const1bnd const2bnd,evGT 3] with x x_bnd x_gt
   rw [mulAssoc]
   conv=>
     enter [1,2]
     rw [mulComm]
   grw [x_bnd]
 have event_3_aux {const1 const1' const2:ℝ} (const2_eq:const2=1/(1+n1))
   (const1_eq:const1=(A^const2/2)) (const1'_eq:const1'=(A^const2/4)):
   ∀ᶠ (x:ℝ) in top,
     x^(-A/ln (rexp (A^const2*ln x^const2))^(n1:ℝ))*
     rexp (-(-const1*ln x^const2))≤
     rexp (-const1'*ln x^const2):=by
   have:∀ᶠ (x:ℝ) in top,x=rexp (ln x):=by
     filter_upwards [evGT 0] with x hx
     rw [expLog hx]
   filter_upwards [this,evGT 3] with x hx x_gt_3
   have logxpos:0<ln x:=by apply logPos;linarith
   conv=>
     enter [1,1,1]
     rw [hx]
   rw [← Real.exp_mul,Real.log_exp,mulRp]
   · have {y:ℝ} (ypos:0<y):y/(y^const2)^(n1:ℝ)=y^const2:=by
       rw [← rpMul ypos.le,
         divEqMulInv]
       rw [← rpNeg ypos.le]
       conv=>
         enter [1,1]
         rw [← rpOne y]
       rw [← rpAdd ypos,const2_eq]
       field_simp
       ring_nf
     rw [div_mul_eq_div_div,neg_div,this (A_in_Ioc.1),mul_div]
     conv=>
       enter [1,1,1,1]
       rw [mulComm]
     rw [← mul_div,this (y:=ln x) logxpos,← expAdd]
     apply Real.exp_monotone
     have:-A^const2*ln x^const2+-(-const1*ln x^const2)
      =(-(A^const2-const1)*ln x^const2):=ringR
     rw [this]
     gcongr
     rw [const1'_eq,const1_eq]
     have:0≤A^const2:=by
       apply rpowNN A_in_Ioc.1.le
     linarith
   · rw [const2_eq]
     positivity
   · apply rpowNN
     apply logNN
     linarith
 have event_3:∀ᶠ (x:ℝ) in top,C'''*x*x^(-A/ln (Tx x)^n1)/(εx x)≤
     C'''*x*rexp (-c*ln x^((1:ℝ)/(1+n1))):=by
   unfold c Tx c_Tx εx c_εx
   set const2:ℝ:=1/(1+n1) with const2eq
   set const1:=(A^const2/2) with const1eq
   set const1':=(A^const2/4) with const1'eq
   conv=>
     enter [1,x,1]
     rw [divEqMulInv,← Real.exp_neg]
   filter_upwards [event_3_aux const2eq const1eq const1'eq,
     evGT 3] with x x_bnd x_gt
   have this (x):C'''*x*x^(-A/ln (rexp (A^const2*ln x^const2))^n1)
       *rexp (-(-const1*ln x^const2))
     =C'''*x*(x^(-A/ln (rexp (A^const2*ln x^const2))^(n1:ℝ))
       *rexp (-(-const1*ln x^const2))):=by
     ring
   rw [this]
   grw [x_bnd]
 have event_4_aux4 {pow2:ℝ} (pow2_neg:pow2<0) {c:ℝ} (cpos:0<c) (c':ℝ):
     Tends (fun x↦c'*ln x^pow2) top (𝓝 0):=by
   rw [← mulZero c']
   apply cstMul
   have:=tendsto_rpow_neg_atTop (y:=-pow2) arith
   rw [neg_neg] at this
   apply this.comp
   exact tendstoLogTop
 have event_4_aux3 {pow2:ℝ} (pow2_neg:pow2<0) {c:ℝ} (cpos:0<c) (c':ℝ):
     ∀ᶠ (x:ℝ) in top,c'*(ln x)^pow2<c:=by
   apply (event_4_aux4 pow2_neg cpos c').eventually_lt_const
   exact cpos
 have event_4_aux2 {c1:ℝ} (c1pos:0<c1) (c2:ℝ) {pow1:ℝ} (pow1_lt:pow1<1):
     ∀ᶠ (x:ℝ) in top,0≤ln x*(c1-c2*(ln x)^(pow1-1)):=by
   filter_upwards [evGT 3,event_4_aux3 (by linarith:pow1-1<0)
     (by linarith:0<c1/2) c2] with x x_gt hx
   have:0≤ln x:=by
     apply logNN
     linarith
   apply mulNN this
   linarith
 have event_4_aux1 {const1:ℝ} (const1_lt:const1<1) (const2 const3:ℝ)
     {pow1:ℝ} (pow1_lt:pow1<1):∀ᶠ (x:ℝ) in top,
     const1*ln x+const2*ln x^pow1
       ≤ln x-const3*ln x^pow1:=by
   filter_upwards [event_4_aux2 (by linarith:0<1-const1) (const2+const3) pow1_lt,
     evGT 3] with x hx x_gt
   have:
     ln x-const3*ln x^pow1-(const1*ln x+const2*ln x^pow1)
     =(1-const1)*ln x-(const2+const3)*ln x^pow1:=ringR
   rw [← subNn,this]
   convert hx using 1
   ring_nf
   congr! 1
   · have:ln x*const2*ln x^(-1+pow1)
         =const2*ln x^pow1:=by
       rw [mulAssoc,mulComm,mulAssoc]
       congr! 1
       conv=>
         enter [1,2]
         rw [← rpOne (ln x)]
       rw [← rpAdd (logPos arith)]
       ring_nf
     rw [this]
   have:ln x*const3*ln x^(-1+pow1)
       =const3*ln x^pow1:=by
     rw [mulAssoc,mulComm,mulAssoc]
     congr! 1
     conv=>
       enter [1,2]
       rw [← rpOne (ln x)]
     rw [← rpAdd (logPos arith)]
     ring_nf
   rw [this]
 have event_4_aux:∀ᶠ (x:ℝ) in top,
     c5*rexp (σ2*ln x+(A^((1:ℝ)/(1+n1))/2)*ln x^((1:ℝ)/(1+n1)))≤
     c5*rexp (ln x-(A^((1:ℝ)/(1+n1))/4)*ln x^((1:ℝ)/(1+n1))):=by
   filter_upwards [evGT 3,event_4_aux1 σ₂InIoo.2 (A^((1:ℝ)/(1+n1))/2)
     (A^((1:ℝ)/(1+n1))/4) one_div_succ_n₁_lt_one] with x x_gt hx
   rw [mul_le_mul_iff_right₀ c₅pos]
   apply Real.exp_monotone
   convert hx
 have event_4:∀ᶠ (x:ℝ) in top,c5*x^σ2/(εx x)≤
     c5*x*rexp (-c*ln x^((1:ℝ)/(1+n1))):=by
   unfold εx c_εx c
   filter_upwards [event_4_aux,evGT 0] with x hx xpos
   convert hx using 1
   · rw [← mul_div]
     congr! 1
     rw [divEqMulInv,← Real.exp_neg]
     conv=>
       enter [1,1,1]
       rw [← expLog xpos]
     rw [← exp_mul,← expAdd]
     ring_nf
   · rw [mulAssoc]
     congr! 1
     conv=>
       enter [1,1]
       rw [← expLog xpos]
     rw [← expAdd]
     ring_nf
 filter_upwards [evGT 3,eventually_εx_lt_one,eventually_2_lt,
   eventually_T_gt_3,eventually_T_gt_Tlb₄,eventually_T_gt_Tlb₆,
     eventually_σ₂_lt_σ₁,eventually_ε_lt_ε_main,event_logX_ge,event_1,event_2,
     event_3,event_4] with X X_gt_3 hε1 ε_X T_gt_3 T_gt_Tlb₄ T_gt_Tlb₆
     σ2_lt_σ1 ε_lt_ε_main logX_ge event_1 event_2 event_3 event_4
 clear eventually_εx_lt_one eventually_2_lt eventually_T_gt_3 eventually_T_gt_Tlb₄
   eventually_T_gt_Tlb₆ eventually_σ₂_lt_σ₁ eventually_ε_lt_ε_main event_logX_ge
 let ε:ℝ:=εx X
 have hε0:0<ε:=posR
 specialize h_close X X_gt_3 ε hε0 hε1 ε_X
 let ψ_ε_of_X:=smooth ν ε X
 let T:ℝ:=Tx X
 specialize holo1 T T_gt_3.le
 let σ1:ℝ:=1-A/(ln T)^n1
 have σ₁pos:0<σ1:=by calc
   1-A/(ln T)^n1>=1-(1/2)/1^n1:=by
     gcongr
     · exact A_in_Ioc.2
     · exact (logt_gt_one T_gt_3.le).le
   _>0:=numR
 have σ1_lt_one:σ1<1:=by
   apply sub_lt_self
   apply div_pos A_in_Ioc.1
   bound
 rw [uIccLe arith,uIccLe arith] at holo2
 have holo2a:HoloOn (mellinTerm ν ε X)
     (Icc σ2 2×ℂ Icc (-3) 3 \ {1}):=by
   apply DifferentiableOn.mul
   · apply DifferentiableOn.mul
     · rw [(by ext;ring:(fun s↦-deriv riemannZeta s/riemannZeta s)=(fun s↦-(deriv riemannZeta s/riemannZeta s)))]
       apply DifferentiableOn.neg holo2
     · intro s hs
       apply diffWithin
       apply zz02 ContDiff1ν ν_supp ⟨hε0,hε1⟩ ν_nonneg ν_massOne
       linarith [mem_reProdIm.mp hs.1 |>.1.1,σ₂InIoo.1]
   · intro s hs
     apply diffWithin
     apply cstCpow (by fun_prop)
     left
     norm_cast
     linarith
 have ψ_ε_diff:‖ψ_ε_of_X-mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X‖≤‖I1 ν ε X T‖+‖I2 ν ε T X σ1‖
   +‖I3 ν ε T X σ1‖+‖I4 ν ε X σ1 σ2‖+‖I5 ν ε X σ2‖+‖I6 ν ε X σ1 σ2‖+‖I7 ν ε T X σ1‖
   +‖I8 ν ε T X σ1‖+‖I9 ν ε X T‖:=by
   unfold ψ_ε_of_X
   rw [pull1 hε0 hε1 X X_gt_3 (T:=T) arith
     σ₁pos σ1_lt_one holo1 ν_supp ν_nonneg ν_massOne ContDiff1ν]
   rw [pull2 hε0 hε1 X X_gt_3 (T:=T) arith
     σ₂InIoo.1 σ1_lt_one σ2_lt_σ1 holo1 holo2a ν_supp ν_nonneg ν_massOne ContDiff1ν]
   ring_nf
   iterate 5
     apply leTrans (by apply norm_add_le)
     gcongr
   rw [(by ring:I1 ν ε X T-I2 ν ε T X σ1+I3 ν ε T X σ1-I4 ν ε X σ1 σ2=(I1 ν ε X T-I2 ν ε T X σ1)+(I3 ν ε T X σ1-I4 ν ε X σ1 σ2))]
   apply leTrans (by apply norm_add_le)
   rw [(by ring:‖I1 ν ε X T‖+‖I2 ν ε T X σ1‖+‖I3 ν ε T X σ1‖+‖I4 ν ε X σ1 σ2‖=
     (‖I1 ν ε X T‖+‖I2 ν ε T X σ1‖)+(‖I3 ν ε T X σ1‖+‖I4 ν ε X σ1 σ2‖))]
   gcongr <;> apply leTrans (by apply norm_sub_le) <;> rfl
 specialize h_main ε ⟨hε0,ε_lt_ε_main⟩
 have main:‖mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X-X‖≤C_main*ε*X:=by
   nth_rewrite 2 [← oneMul X]
   push_cast
   rw [← sub_mul,norm_mul]
   gcongr
   rw [normReal,normNn arith]
 specialize hc1 ε hε0 hε1 X X_gt_3 T_gt_3
 specialize hc2 X X_gt_3 hε0 hε1 T_gt_3
 specialize hc3 X X_gt_3 hε0 hε1 T_gt_3
 specialize hc5 X X_gt_3 hε0 hε1
 specialize hc7 X X_gt_3 hε0 hε1 T_gt_3
 specialize hc8 X X_gt_3 hε0 hε1 T_gt_3
 specialize hc9 hε0 hε1 X X_gt_3 T_gt_3
 specialize hc4 X X_gt_3 hε0 hε1 T_gt_Tlb₄
 specialize hc6 X X_gt_3 hε0 hε1 T_gt_Tlb₆
 clear ν_nonneg ν_massOne ContDiff1ν ν_supp holo2
 have C'bnd:c_close*ε*X*ln X+C_main*ε*X≤C'*ε*X*ln X:=by
   have:C_main*ε*X*1≤C_main*ε*X*ln X:=by
     gcongr
   linarith
 have C''bnd:c₁*X*ln X/(ε*T)+c₂*X/(ε*T)+c8*X/(ε*T)
   +c9*X*ln X/(ε*T)≤C''*X*ln X/(ε*T):=by
   unfold C''
   rw [(by ring:(c₁+c₂+c8+c9)*X*Real.log X/(ε*T)
     =c₁*X*Real.log X/(ε*T)+c₂*X*Real.log X/(ε*T)
       +c8*X*Real.log X/(ε*T)+c9*X*Real.log X/(ε*T))]
   have:c₂*X/(ε*T)*1≤c₂*X/(ε*T)*ln X:=by
     gcongr
   have:c₂*X/(ε*T)≤c₂*X*ln X/(ε*T):=by
     ring_nf at this ⊢
     linarith
   grw [this]
   have:c8*X/(ε*T)*1≤c8*X/(ε*T)*ln X:=by
     gcongr
   have:c8*X/(ε*T)≤c8*X*ln X/(ε*T):=by
     ring_nf at this ⊢
     linarith
   grw [this]
 have C'''bnd:c3*X*X^(-A/ln T^n1)/ε
                   +c4*X*X^(-A/ln T^n1)/ε
                   +c6*X*X^(-A/ln T^n1)/ε
                   +c7*X*X^(-A/ln T^n1)/ε
                 ≤C'''*X*X^(-A/ln T^n1)/ε:=by
   apply le_of_eq
   ring
 calc
   _=‖(ψ X-ψ_ε_of_X)+(ψ_ε_of_X-X)‖:=by ring_nf;norm_cast
   _≤‖ψ X-ψ_ε_of_X‖+‖ψ_ε_of_X-X‖:=norm_add_le _ _
   _=‖ψ X-ψ_ε_of_X‖+‖(ψ_ε_of_X-mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X)
                 +(mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X-X)‖:=by ring_nf
   _≤‖ψ X-ψ_ε_of_X‖+‖ψ_ε_of_X-mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X‖
                 +‖mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X-X‖:=by
                   rw [add_assoc]
                   gcongr
                   apply norm_add_le
   _=‖ψ X-ψ_ε_of_X‖+‖mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X-X‖
                 +‖ψ_ε_of_X-mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X‖:=ringR
   _≤‖ψ X-ψ_ε_of_X‖+‖mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X-X‖
                 +(‖I1 ν ε X T‖+‖I2 ν ε T X σ1‖+‖I3 ν ε T X σ1‖+‖I4 ν ε X σ1 σ2‖
                 +‖I5 ν ε X σ2‖+‖I6 ν ε X σ1 σ2‖+‖I7 ν ε T X σ1‖+‖I8 ν ε T X σ1‖
                 +‖I9 ν ε X T‖):=by gcongr
   _≤c_close*ε*X*ln X+C_main*ε*X
                 +(c₁*X*ln X/(ε*T)+c₂*X/(ε*T)
                 +c3*X*X^(-A/ln T^n1)/ε
                 +c4*X*X^(-A/ln T^n1)/ε
                 +c5*X^σ2/ε
                 +c6*X*X^(-A/ln T^n1)/ε
                 +c7*X*X^(-A/ln T^n1)/ε
                 +c8*X/(ε*T)
                 +c9*X*ln X/(ε*T)):=by
     gcongr
     convert! h_close using 1
     rw [← norm_neg]
     congr
     ring
   _=(c_close*ε*X*ln X+C_main*ε*X)
                 +((c₁*X*ln X/(ε*T)+c₂*X/(ε*T)
                 +c8*X/(ε*T)
                 +c9*X*ln X/(ε*T))
                 +(c3*X*X^(-A/ln T^n1)/ε
                 +c4*X*X^(-A/ln T^n1)/ε
                 +c6*X*X^(-A/ln T^n1)/ε
                 +c7*X*X^(-A/ln T^n1)/ε)
                 +c5*X^σ2/ε
                 ):=ringR
   _≤C'*ε*X*ln X
                 +(C''*X*ln X/(ε*T)
                 +C'''*X*X^(-A/ln T^n1)/ε
                 +c5*X^σ2/ε
                 ):=by
     gcongr
   _=C'*ε*X*ln X
                 +C''*X*ln X/(ε*T)
                 +C'''*X*X^(-A/ln T^n1)/ε
                 +c5*X^σ2/ε
                   :=ringR
   _≤C'*X*rexp (-c*ln X^((1:ℝ)/(1+n1)))
                 +C''*X*rexp (-c*ln X^((1:ℝ)/(1+n1)))
                 +C'''*X*rexp (-c*ln X^((1:ℝ)/(1+n1)))
                 +c5*X*rexp (-c*ln X^((1:ℝ)/(1+n1)))
                   :=by
     gcongr
   _=C*X*rexp (-c*ln X^((1:ℝ)/(1+n1)))
                   :=ringR
   _=_:=by
     rw [normNn]
     · rw [← mulAssoc]
     · positivity
lemma MediumPNT:∃ c>0,
   (ψ-id)=O[top]
     fun (x:ℝ)↦x*expR (-c*(ln x)^((1:ℝ)/10)):=by
 have:=zzc4 zz7b arith arith;ring_nf at this
 simpa only [gt_iff_lt,oneDiv,negMul] using this
end PNT_MediumPNT

end
end MediumPNTBlock

section ThetaBounds

open Filter Real Asymptotics

private lemma exp_bound_of_pos {c C : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, C * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) ≤ (1 / 2) / (Real.log x) ^ 3 := by
  have ht_pow : Tendsto (fun u : ℝ => u ^ 30 * Real.exp (-u)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 30
  have ht_lin : Tendsto (fun x : ℝ => c * (Real.log x) ^ ((1 : ℝ) / 10)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp Real.tendsto_log_atTop).const_mul_atTop hc
  have ht_prod : Tendsto (fun x : ℝ => (c * (Real.log x) ^ ((1 : ℝ) / 10)) ^ 30 *
      Real.exp (-(c * (Real.log x) ^ ((1 : ℝ) / 10)))) atTop (nhds 0) :=
    ht_pow.comp ht_lin
  have hscale : Tendsto (fun x : ℝ => (C / c ^ 30) * ((c * (Real.log x) ^ ((1 : ℝ) / 10)) ^ 30 *
      Real.exp (-(c * (Real.log x) ^ ((1 : ℝ) / 10))))) atTop (nhds 0) := by
    simpa using ht_prod.const_mul (C / c ^ 30)
  have hev := hscale.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hlog
  have hlog_pos : 0 < Real.log x := by linarith
  have hlog_nn : 0 ≤ Real.log x := hlog_pos.le
  have hpow3 : ((Real.log x) ^ ((1 : ℝ) / 10)) ^ 30 = (Real.log x) ^ 3 := by
    rw [← Real.rpow_natCast ((Real.log x) ^ ((1 : ℝ) / 10)) 30, ← Real.rpow_mul hlog_nn]
    norm_num
  have hsimp : (C / c ^ 30) * ((c * (Real.log x) ^ ((1 : ℝ) / 10)) ^ 30 *
      Real.exp (-(c * (Real.log x) ^ ((1 : ℝ) / 10)))) =
      C * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) * (Real.log x) ^ 3 := by
    rw [mul_pow, hpow3, neg_mul]
    field_simp [hc.ne']
  rw [hsimp] at hx
  exact (le_div_iff₀ (pow_pos hlog_pos 3)).mpr hx

private lemma sqrt_log_bound :
    ∀ᶠ x : ℝ in atTop, 2 * √x * Real.log x ≤ (1 / 2) * (x / (Real.log x) ^ 3) := by
  have ho : (fun x : ℝ => (Real.log x) ^ (4 : ℝ)) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 2)) :=
    isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  have hev := ho.bound (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hev, eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hx1 hlog
  have hlog_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := by linarith
  have h4 : (Real.log x) ^ (4 : ℝ) = (Real.log x) ^ 4 := by
    exact_mod_cast Real.rpow_natCast (Real.log x) 4
  have hsqrt : x ^ ((1 : ℝ) / 2) = √x := (Real.sqrt_eq_rpow x).symm
  rw [h4, hsqrt] at hx
  have hlog4_nn : 0 ≤ (Real.log x) ^ 4 := pow_nonneg hlog_pos.le 4
  have hx_sqrt_nn : 0 ≤ √x := Real.sqrt_nonneg x
  rw [Real.norm_of_nonneg hlog4_nn, Real.norm_of_nonneg hx_sqrt_nn] at hx
  have hmul : 2 * √x * Real.log x * (Real.log x) ^ 3 ≤ (1 / 2) * x := by
    calc 2 * √x * Real.log x * (Real.log x) ^ 3
        = 2 * √x * (Real.log x) ^ 4 := by ring
      _ ≤ 2 * √x * ((1 / 4) * √x) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (1 / 2) * (√x * √x) := by ring
      _ = (1 / 2) * x := by rw [Real.mul_self_sqrt hx_pos.le]
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (pow_pos hlog_pos 3)).mpr hmul

private lemma theta_err_eventually :
    ∀ᶠ n : ℕ in atTop, |Chebyshev.theta n - (n : ℝ)| ≤ (n : ℝ) / (Real.log n) ^ 3 := by
  obtain ⟨c, hc, hO⟩ := MediumPNT
  obtain ⟨C, _, hC⟩ := hO.exists_pos
  have hpsi_bd : ∀ᶠ x : ℝ in atTop, |Chebyshev.psi x - x| ≤ (1 / 2) * (x / (Real.log x) ^ 3) := by
    filter_upwards [hC.bound, eventually_ge_atTop (1 : ℝ), exp_bound_of_pos (C := C) hc]
      with x hx hx1 hexp
    have hx_nn : 0 ≤ x := by linarith
    have henn : 0 ≤ Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := (Real.exp_pos _).le
    rw [Pi.sub_apply, id_eq, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hx_nn henn)] at hx
    calc |Chebyshev.psi x - x|
        ≤ C * (x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) := hx
      _ = x * (C * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) := by ring
      _ ≤ x * ((1 / 2) / (Real.log x) ^ 3) := mul_le_mul_of_nonneg_left hexp hx_nn
      _ = (1 / 2) * (x / (Real.log x) ^ 3) := by ring
  have hreal : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / (Real.log x) ^ 3 := by
    filter_upwards [hpsi_bd, sqrt_log_bound, eventually_ge_atTop (1 : ℝ)] with x hpsi hsq hx1
    have hdiff_nn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi x)
    have hdiff_le : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * √x * Real.log x :=
      Chebyshev.psi_sub_theta_le hx1
    calc |Chebyshev.theta x - x|
        = |(Chebyshev.theta x - Chebyshev.psi x) + (Chebyshev.psi x - x)| := by
          rw [sub_add_sub_cancel]
      _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_add_le _ _
      _ = (Chebyshev.psi x - Chebyshev.theta x) + |Chebyshev.psi x - x| := by
          rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
      _ ≤ 2 * √x * Real.log x + (1 / 2) * (x / (Real.log x) ^ 3) := add_le_add hdiff_le hpsi
      _ ≤ (1 / 2) * (x / (Real.log x) ^ 3) + (1 / 2) * (x / (Real.log x) ^ 3) := by linarith
      _ = x / (Real.log x) ^ 3 := by ring
  exact tendsto_natCast_atTop_atTop.eventually hreal

end ThetaBounds

theorem OMA.solution : OMA.R_oeis_a306526_R2_H2_R2.H2 := by
  dsimp only [OMA.R_oeis_a306526_R2_H2_R2.H2]
  filter_upwards [theta_err_eventually] with n hn
  have := (abs_le.mp hn).2
  linarith
