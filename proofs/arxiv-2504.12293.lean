import OMAStatements.S_arxiv_2504_12293
-- Earlier partial proof by: claude-opus-5-6
open _root_.ProbabilityTheory renaming isProbabilityMeasure_expMeasure → ZA
open _root_.ProbabilityTheory renaming expMeasure → ZB
alias ZC := mul_le_mul_of_nonneg_left
alias ZD := mul_le_mul_of_nonneg_right
open _root_.MeasureTheory renaming MeasurePreserving → ZE
open _root_.MeasureTheory.Measure renaming infinitePi → ZF
open _root_.ENNReal renaming ofReal → ZG
open _root_.Finset renaming range → ZH
open _root_.Real renaming exp → ZI
open _root_.Nat renaming cast_nonneg → ZJ
open _root_.ENNReal renaming ofReal_le_ofReal → ZK
open _root_.Real renaming sq_sqrt → ZL
open _root_.Real renaming rpow_le_rpow_of_exponent_le → ZM
open _root_.MeasureTheory renaming IsProbabilityMeasure → ZN
alias ZO := pow_le_pow_left₀
alias ZP := measurable_const
open _root_.MeasureTheory.Measure renaming map_infinitePi_infinitePi_of_inj → ZQ
alias ZR := le_of_mul_le_mul_right
open _root_.ENNReal renaming ofReal_mul → ZS
open _root_.Real renaming rpow_natCast → ZT
alias ZU := le_trans
alias ZV := pow_le_pow_iff_left₀
alias ZW := mul_nonneg
alias ZX := div_le_iff₀
alias ZY := add_le_add
alias ZZ := measurable_pi_apply
open _root_.Real renaming sqrt_nonneg → ZAx
alias ZBx := le_div_iff₀
alias ZCx := pow_le_pow_right₀
alias ZDx := div_le_div_iff₀
section RunOne
open OMA.S_arxiv_2504_12293
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace DL
def window (m:ℤ) (k i:ℕ):Set ℝ:=
 Ico ((m:ℝ)+i/(2:ℝ)^k) ((m:ℝ)+(i+1:ℝ)/(2:ℝ)^k)
def turn_exists {w:Site→ℝ} {p:ℤ→ Site} (hp:NontrivialBigeodesic w p):
  ∃j:ℤ,p (j+1)-p (j-1)=(1,1):=by
 obtain ⟨hs,⟨a,ha⟩,⟨b,hb⟩,_⟩:=hp
 by_contra! hn
 have next:∀i:ℤ,p (i+1)=p i+(1,0)↔p (i+1+1)=p (i+1)+(1,0):=by
  intro i
  have h:=hn (i+1)
  rw[add_sub_cancel_right] at h
  constructor
  ·intro hi
   rcases hs (i+1) with h'|h'
   ·exact h'
   ·apply False.elim (h _)
    rw[h',hi,add_assoc,add_sub_cancel_left]
    rfl
  ·intro hi
   rcases hs i with h'|h'
   ·exact h'
   ·apply False.elim (h _)
    rw[hi,h',add_assoc,add_sub_cancel_left]
    rfl
 have all:∀i:ℤ,p (i+1)=p i+(1,0):=by
  intro i
  refine Int.inductionOn' i a ha (fun j _ hj=>(next j).mp hj) ?_
  intro j _ hj
  exact (next (j-1)).mpr (by simpa using hj)
 have eq:=add_left_cancel ((all b).symm.trans hb)
 exact absurd (congrArg Prod.fst eq) (by norm_num)
def window_mem {t:ℝ} {m:ℤ} (ht:t∈Ico (m:ℝ) (m+1:ℝ)) (k:ℕ):
  ∃i:Fin (2^k),t∈window m k i.val:=by
 let x:=(t-m)*(2:ℝ)^k
 have hp:0 < (2:ℝ)^k:=by positivity
 have hx:0≤x:=ZW (sub_nonneg.mpr ht.1) hp.le
 have hlt:x < (2:ℝ)^k:=by
  exact mul_lt_of_lt_one_left hp (by linarith [ht.2])
 have hi:⌊x⌋₊ < 2^k:=(Nat.floor_lt hx).mpr (by push_cast;exact hlt)
 refine ⟨⟨⌊x⌋₊,hi⟩,?_,?_⟩
 ·have h:=(ZX hp).mpr (show (⌊x⌋₊:ℝ)≤(t-m)*(2:ℝ)^k from Nat.floor_le hx)
  change (m:ℝ)+(⌊x⌋₊:ℝ)/(2:ℝ)^k≤ t
  linarith
 ·have h:=(lt_div_iff₀ hp).mpr (show (t-m)*(2:ℝ)^k < (⌊x⌋₊:ℝ)+1 from Nat.lt_floor_add_one x)
  change t < (m:ℝ)+((⌊x⌋₊:ℝ)+1)/(2:ℝ)^k
  linarith
def L174 (m:ℤ) (k i:ℕ):
  Metric.ediam (window m k i)=((2:ℝ≥0∞)⁻¹)^k:=by
 rw[window,Real.ediam_Ico,show ((m:ℝ)+(i+1:ℝ)/(2:ℝ)^k) -
   ((m:ℝ)+i/(2:ℝ)^k)=1/(2:ℝ)^k by ring,
  ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num)]
 simp[ENNReal.inv_pow]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1870-L2043 (via LTS Wiki)
def L18 {S:Sample→ Set ℝ} {m:ℤ} (hs:∀ω,S ω⊆Ico (m:ℝ) (m+1:ℝ))
  {s:ℝ≥0} (hpos:0 < s) (A:∀k:ℕ,Fin (2^k)→ Set Sample)
  (hc:∀ω,∀t∈S ω,∀k,∀i:Fin (2^k),t∈window m k i.val→ω∈A k i)
  (φ:ℕ→ℕ) (hφ:Tendsto φ atTop atTop)
  (ht:Tendsto (fun k:ℕ=>∑ i:Fin (2^(φ k)),law (A (φ k) i)*
   (((2:ℝ≥0∞)⁻¹)^(φ k))^(s:ℝ)) atTop (𝓝 0)):
  ∀ᵐ ω ∂law,μH[(s:ℝ)] (S ω)=0:=by
 let E:=fun k (i:Fin (2^k))=>toMeasurable law (A k i)
 let r:=fun k:ℕ=>((2:ℝ≥0∞)⁻¹)^k
 let G:=fun k (i:Fin (2^k))=>(E k i).indicator (fun _=>(r k)^(s:ℝ))
 let F:=fun k (ω:Sample)=>∑ i:Fin (2^k),G k i ω
 have hm:∀k i,Measurable (G k i):=fun k i=>
  measurable_const.indicator (measurableSet_toMeasurable _ _)
 have hF:∀k,Measurable (F k):=fun k=>Finset.measurable_sum _ fun i _=>hm k i
 have hI:Tendsto (fun k=>∫⁻ ω,F (φ k) ω ∂law) atTop (𝓝 0):=by
  refine ht.congr' (Eventually.of_forall fun k=>?_)
  dsimp only[F]
  rw[lintegral_finsetSum _ fun i _=>hm (φ k) i]
  refine Finset.sum_congr rfl fun i _=>?_
  dsimp[G,E,r]
  rw[lintegral_indicator (measurableSet_toMeasurable _ _),lintegral_const,
   Measure.restrict_apply_univ,measure_toMeasurable,mul_comm]
 have h0:∀ᵐ ω ∂law,liminf (fun k=>F k ω) atTop=0:=by
  refine (lintegral_eq_zero_iff (Measurable.liminf hF) (μ:=law)).mp ?_
  have hl:=hφ.liminf_le_liminf_comp (u:=fun k=>∫⁻ ω,F k ω ∂law)
  exact le_bot_iff.mp (((lintegral_liminf_le hF).trans hl).trans_eq hI.liminf_eq)
 filter_upwards [h0] with ω hω
 let U:=fun k (i:Fin (2^k))=>if ω∈E k i then window m k i.val else ∅
 have hr:Tendsto r atTop (𝓝 0):=
  ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
 have hd:∀k i,Metric.ediam (U k i)≤r k:=by
  intro k i
  simp only[U,r]
  split
  ·exact (L174 _ _ _).le
  ·simp
 have hcov:∀k,S ω⊆⋃ i,U k i:=by
  intro k t ht'
  obtain ⟨i,hi⟩:=window_mem (hs ω ht') k
  have he:ω∈E k i:=subset_toMeasurable _ _ (hc ω t ht' k i hi)
  exact mem_iUnion.mpr ⟨i,by simpa [U,he] using hi⟩
 have hu:=Measure.hausdorffMeasure_le_liminf_sum (s:ℝ) (S ω) r hr U
  (Eventually.of_forall hd) (Eventually.of_forall hcov)
 refine le_bot_iff.mp (hu.trans (ZU ?_ hω.le))
 refine liminf_le_liminf (Eventually.of_forall fun k=>Finset.sum_le_sum fun i _=>?_)
  (by isBoundedDefault)
 by_cases he:ω∈E k i
 ·simp[U,he,G,L174,r]
 ·simp[U,he,G,ENNReal.zero_rpow_of_pos (NNReal.coe_pos.mpr hpos)]
def cover_cost {S:Sample→ Set ℝ} {m:ℤ} (hs:∀ω,S ω⊆Ico (m:ℝ) (m+1:ℝ))
  {s:ℝ≥0} (hpos:0 < s) (A:∀k:ℕ,Fin (2^k)→ Set Sample)
  (hc:∀ω,∀t∈S ω,∀k,∀i:Fin (2^k),t∈window m k i.val→ω∈A k i)
  (ht:Tendsto (fun k:ℕ=>∑ i:Fin (2^k),law (A k i)*
   (((2:ℝ≥0∞)⁻¹)^k)^(s:ℝ)) atTop (𝓝 0)):
  ∀ᵐ ω ∂law,μH[(s:ℝ)] (S ω)=0:=by
 exact L18 hs hpos A hc id tendsto_id ht
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L2045-L2073 (via LTS Wiki)
def L23 {S:Sample→ Set ℝ}
  (h:∀s:ℝ≥0,0 < s→∀ᵐ ω ∂law,μH[(s:ℝ)] (S ω)=0):
  ∀ᵐ ω ∂law,dimH (S ω)=0:=by
 let d:ℕ→ℝ≥0:=fun n=>1/(n+1:ℝ≥0)
 have hall:∀n,∀ᵐ ω ∂law,μH[(d n:ℝ)] (S ω)=0:=
  fun n=>h (d n) (by unfold d;positivity)
 filter_upwards [ae_all_iff.mpr hall] with ω hω
 apply le_antisymm _ bot_le
 refine le_of_forall_pos_le_add fun ε hε=>?_
 rw[bot_eq_zero,zero_add]
 by_cases htop:ε=⊤
 ·rw[htop];exact le_top
 obtain ⟨n,hn⟩:=exists_nat_one_div_lt (ENNReal.toReal_pos hε.ne' htop)
 have hdim:dimH (S ω)≤(d n:ℝ≥0∞):=
  dimH_le_of_hausdorffMeasure_ne_top (by rw[hω n];exact ENNReal.zero_ne_top)
 refine hdim.trans ((ENNReal.toReal_le_toReal ENNReal.coe_ne_top htop).mp ?_)
 rw[ENNReal.coe_toReal]
 simpa [d] using hn.le
end DL
namespace DL
open MeasureTheory.Measure
variable {α:Type*} [MeasurableSpace α]
end DL
namespace DL
open Topology Real
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L37 (via LTS Wiki)
private noncomputable abbrev μE:Measure ℝ:=ProbabilityTheory.expMeasure 1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L39 (via LTS Wiki)
private instance instIsProbμE:ZN μE:=
 ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L42 (via LTS Wiki)
private def μE_eq_withDensity:
  μE=volume.withDensity (ProbabilityTheory.exponentialPDF 1):=rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L45 (via LTS Wiki)
private def μE_singleton (c:ℝ):μE ({c}:Set ℝ)=0:=by
 rw[μE_eq_withDensity,withDensity_apply _ (measurableSet_singleton c)]
 exact setLIntegral_measure_zero {c} _ Real.volume_singleton
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L49 (via LTS Wiki)
private def μE_Iic (x:ℝ):
  μE (Iic x)=ZG (if 0≤x then 1-ZI (-x) else 0):=by
 rw[μE_eq_withDensity,withDensity_apply _ measurableSet_Iic]
 simpa using ProbabilityTheory.lintegral_exponentialPDF_eq_antiDeriv zero_lt_one x
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L54 (via LTS Wiki)
private def μE_Iic_of_nonneg {x:ℝ} (hx:0≤x):
  μE (Iic x)=ZG (1-ZI (-x)):=by
 rw[μE_Iic,if_pos hx]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L58 (via LTS Wiki)
private def μE_Iio_of_nonneg {x:ℝ} (hx:0≤x):
  μE (Iio x)=ZG (1-ZI (-x)):=by
 have hsplit:Iic x=Iio x∪{x}:=(Iio_union_right (a:=x)).symm
 have hdisj:Disjoint (Iio x) ({x}:Set ℝ):=Set.disjoint_singleton_right.mpr (lt_irrefl x)
 have h:=measure_union hdisj (measurableSet_singleton x) (μ:=μE)
 rw[←hsplit,μE_singleton,add_zero] at h
 rw[←h,μE_Iic_of_nonneg hx]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L66 (via LTS Wiki)
private def μE_Iic_zero:μE (Iic (0:ℝ))=0:=by
 simp[μE_Iic]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L69 (via LTS Wiki)
private def ae_pos_μE:∀ᵐ x ∂μE,(0:ℝ) < x:=by
 rw[ae_iff]
 have h:{x:ℝ | ¬ (0:ℝ) < x}=Iic (0:ℝ):=by
  ext x;simp[not_lt]
 rw[h,μE_Iic_zero]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L75 (via LTS Wiki)
private def μE_Ici_of_nonneg {x:ℝ} (hx:0≤x):
  μE (Ici x)=ZG (ZI (-x)):=by
 have hcompl:(Iio x)ᶜ=Ici x:=compl_Iio
 rw[←hcompl,prob_compl_eq_one_sub measurableSet_Iio,μE_Iio_of_nonneg hx]
 have hle:ZI (-x)≤1:=Real.exp_le_one_iff.mpr (by linarith)
 rw[←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ (by linarith)]
 ring_nf
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L565 (via LTS Wiki)
private noncomputable abbrev μSeq:Measure (ℕ→ℝ):=ZF (fun _:ℕ=>μE)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L567 (via LTS Wiki)
private def erlangSum (k:ℕ) (ω:ℕ→ℝ):ℝ:=∑ j∈ZH k,ω j
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L569 (via LTS Wiki)
private def L83 (k:ℕ):Measurable (erlangSum k):=by
 unfold erlangSum;fun_prop
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L572 (via LTS Wiki)
private noncomputable def erlangTail (k:ℕ) (u:ℝ):ℝ:=
 ZI (-u)*∑ j∈ZH (k+1),u^j/(Nat.factorial j:ℝ)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L575 (via LTS Wiki)
private def L28 (k:ℕ) {u:ℝ} (hu:0≤u):erlangTail k u≤1:=by
 unfold erlangTail
 have hsum:∑ j∈ZH (k+1),u^j/(Nat.factorial j:ℝ)≤ZI u:=
  Real.sum_le_exp_of_nonneg hu (k+1)
 have hmul:=ZC hsum (Real.exp_pos (-u)).le
 rwa [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hmul
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L586 (via LTS Wiki)
private def μSeq_erlangSum_eq_const (k:ℕ) (u:ℝ):
  μSeq {ω | erlangSum (k+1) ω=u}=0:=by
 let proj:(ℕ→ℝ)→(Fin (k+1)→ℝ):=fun ω i=>ω i.1
 have hmap:μSeq.map proj=Measure.pi (fun _:Fin (k+1)=>μE):=by
  rw[←Measure.infinitePi_eq_pi]
  exact ZQ (f:=fun i:Fin (k+1)=>i.1) Fin.val_injective
 let A:Set (Fin (k+1)→ℝ):={v | ∑ i:Fin (k+1),v i=u}
 have hAm:MeasurableSet A:=measurableSet_eq_fun (by fun_prop) ZP
 have hpre:proj ⁻¹' A={ω | erlangSum (k+1) ω=u}:=by
  ext ω
  simp only[mem_preimage,A,mem_ofPred_eq,proj,erlangSum]
  rw[Fin.sum_univ_eq_sum_range (fun i=>ω i) (k+1)]
 rw[←hpre,←Measure.map_apply (by fun_prop) hAm,hmap]
 let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+1)=>ℝ) 0
 have hmp:=MeasureTheory.measurePreserving_piFinSuccAbove (fun _:Fin (k+1)=>μE) 0
 let B:Set (ℝ×(Fin k→ℝ)):={q | q.1+∑ i:Fin k,q.2 i=u}
 have hBm:MeasurableSet B:=measurableSet_eq_fun (by fun_prop) ZP
 have hpreB:e ⁻¹' B=A:=by ext v;simp[A,B,e,Fin.sum_univ_succ,Fin.tail]
 rw[←hpreB,hmp.measure_preimage hBm.nullMeasurableSet,Measure.prod_apply_symm hBm]
 have hzero:∀tail:Fin k→ℝ,μE ((fun x=>(x,tail)) ⁻¹' B)=0:=by
  intro tail
  have hs:((fun x=>(x,tail)) ⁻¹' B)={u - ∑ i:Fin k,tail i}:=by
   ext x;simp[B,eq_sub_iff_add_eq]
  rw[hs,μE_singleton]
 simp_rw[hzero]
 simp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L613 (via LTS Wiki)
private def μSeq_erlangSum_le_zero (k:ℕ) {u:ℝ} (hu:u≤0):
  μSeq {ω | erlangSum (k+1) ω≤u}=0:=by
 have hae:∀ᵐ ω ∂μSeq,0 < erlangSum (k+1) ω:=by
  have hcoord:∀j:ℕ,∀ᵐ ω ∂μSeq,(0:ℝ) < ω j:=fun j=>by
   have hmp:ZE (fun ω:ℕ→ℝ=>ω j) μSeq μE:=
    measurePreserving_eval_infinitePi (μ:=fun _:ℕ=>μE) j
   exact hmp.quasiMeasurePreserving.ae ae_pos_μE
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  unfold erlangSum
  exact Finset.sum_pos (fun j _=>hω j) ⟨0,Finset.mem_range.mpr (Nat.succ_pos k)⟩
 rw[measure_eq_zero_iff_ae_notMem]
 filter_upwards [hae] with ω hω
 simp only[not_le]
 linarith
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L628 (via LTS Wiki)
private def L29 (k:ℕ) (u:ℝ):
  ∫ x in (0:ℝ)..u,ZI (-x)*(1-erlangTail k (u-x))=1-erlangTail (k+1) u:=by
 let F:ℝ→ℝ:=fun x=>
  -ZI (-x)+ZI (-u)*∑ j∈ZH (k+1),
   (u-x)^(j+1)/((Nat.factorial (j+1)):ℝ)
 have hderiv:∀x∈uIcc (0:ℝ) u,
   HasDerivAt F (ZI (-x)*(1-erlangTail k (u-x))) x:=by
  intro x _
  have h1:HasDerivAt (fun t:ℝ=>-ZI (-t)) (ZI (-x)) x:=by
   have hexp:HasDerivAt (fun t:ℝ=>-ZI (-t)) (-(ZI (-x)*-1)) x:=
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg).fun_neg
   rwa [show -(ZI (-x)*-1)=ZI (-x) by ring] at hexp
  have hsum:HasDerivAt
    (fun t:ℝ=>∑ j∈ZH (k+1),(u-t)^(j+1)/((Nat.factorial (j+1)):ℝ))
    (∑ j∈ZH (k+1),-((u-x)^j/(Nat.factorial j:ℝ))) x:=by
   refine HasDerivAt.fun_sum fun j _=>?_
   have hlin:HasDerivAt (fun t:ℝ=>u-t) (-1) x:=by
    simpa using (hasDerivAt_const x u).fun_sub (hasDerivAt_id x)
   have hpow:HasDerivAt (fun t:ℝ=>(u-t)^(j+1))
     (((j+1:ℕ):ℝ)*(u-x)^j*(-1)) x:=by
    simpa using hlin.fun_pow (j+1)
   have hdiv:=hpow.div_const ((Nat.factorial (j+1)):ℝ)
   have hval:((j+1:ℕ):ℝ)*(u-x)^j*(-1)/((Nat.factorial (j+1)):ℝ)=
     -((u-x)^j/(Nat.factorial j:ℝ)):=by
    have hfac:((Nat.factorial (j+1)):ℝ)=((j+1:ℕ):ℝ)*(Nat.factorial j:ℝ):=by
     exact_mod_cast Nat.factorial_succ j
    have hjne:((j+1:ℕ):ℝ)≠0:=by positivity
    have hfj:(Nat.factorial j:ℝ)≠0:=by positivity
    rw[hfac]
    field_simp[hjne,hfj]
   rwa [hval] at hdiv
  have h2:=hsum.const_mul (ZI (-u))
  have htot:=h1.fun_add h2
  have hval:ZI (-x)+ZI (-u)*
    (∑ j∈ZH (k+1),-((u-x)^j/(Nat.factorial j:ℝ)))=
    ZI (-x)*(1-erlangTail k (u-x)):=by
   unfold erlangTail
   rw[Finset.sum_neg_distrib,mul_neg,mul_sub,mul_one,←mul_assoc,←Real.exp_add,
    show -x+-(u-x)=-u by ring]
   ring
  rwa [hval] at htot
 have hint:IntervalIntegrable (fun x=>ZI (-x)*(1-erlangTail k (u-x))) volume 0 u:=by
  refine Continuous.intervalIntegrable ?_ 0 u
  unfold erlangTail
  fun_prop
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
 have hFu:F u=-ZI (-u):=by
  simp[F]
 have hF0:F 0=-1+ZI (-u)*∑ j∈ZH (k+1),
   u^(j+1)/((Nat.factorial (j+1)):ℝ):=by
  simp[F]
 rw[hFu,hF0]
 unfold erlangTail
 have hsum_eq:∑ j∈ZH (k+1+1),u^j/(Nat.factorial j:ℝ)=
   1+∑ j∈ZH (k+1),u^(j+1)/(Nat.factorial (j+1):ℝ):=by
  rw[Finset.sum_range_succ']
  simp
  ring
 rw[hsum_eq]
 ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L689 (via LTS Wiki)
private def μSeq_erlangSum_le (k:ℕ) {u:ℝ} (hu:0≤u):
  μSeq {ω | erlangSum (k+1) ω≤u}=ZG (1-erlangTail k u):=by
 induction k generalizing u with
 | zero=>
  have heq:{ω:ℕ→ℝ | erlangSum 1 ω≤u}=(fun ω:ℕ→ℝ=>ω 0) ⁻¹' Iic u:=by
   ext ω;simp[erlangSum]
  rw[heq,←Measure.map_apply (by fun_prop) measurableSet_Iic,
   Measure.infinitePi_map_eval (μ:=fun _:ℕ=>μE) 0,μE_Iic_of_nonneg hu]
  simp[erlangTail]
 | succ k ih=>
  let proj:(ℕ→ℝ)→(Fin (k+2)→ℝ):=fun ω i=>ω i.1
  have hmap:μSeq.map proj=Measure.pi (fun _:Fin (k+2)=>μE):=by
   rw[←Measure.infinitePi_eq_pi]
   exact ZQ (f:=fun i:Fin (k+2)=>i.1) Fin.val_injective
  let A:Set (Fin (k+2)→ℝ):={v | ∑ i:Fin (k+2),v i≤u}
  have hAm:MeasurableSet A:=measurableSet_le (by fun_prop) ZP
  have hpre:proj ⁻¹' A={ω | erlangSum (k+2) ω≤u}:=by
   ext ω
   simp only[mem_preimage,A,mem_ofPred_eq,proj,erlangSum]
   rw[Fin.sum_univ_eq_sum_range (fun i=>ω i) (k+2)]
  rw[←hpre,←Measure.map_apply (by fun_prop) hAm,hmap]
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+2)=>ℝ) 0
  have hmp:=MeasureTheory.measurePreserving_piFinSuccAbove (fun _:Fin (k+2)=>μE) 0
  let B:Set (ℝ×(Fin (k+1)→ℝ)):={q | q.1+∑ i:Fin (k+1),q.2 i≤u}
  have hBm:MeasurableSet B:=measurableSet_le (by fun_prop) ZP
  have hpreB:e ⁻¹' B=A:=by ext v;simp[A,B,e,Fin.sum_univ_succ,Fin.tail]
  rw[←hpreB,hmp.measure_preimage hBm.nullMeasurableSet,Measure.prod_apply hBm]
  have hslice:∀x:ℝ,(Measure.pi (fun _:Fin (k+1)=>μE))
    ((fun tail=>(x,tail)) ⁻¹' B)=
    if x≤u then ZG (1-erlangTail k (u-x)) else 0:=by
   intro x
   let p:(ℕ→ℝ)→(Fin (k+1)→ℝ):=fun ω i=>ω i.1
   have hmpP:μSeq.map p=Measure.pi (fun _:Fin (k+1)=>μE):=by
    rw[←Measure.infinitePi_eq_pi]
    exact ZQ (f:=fun i:Fin (k+1)=>i.1) Fin.val_injective
   have hBm_slice:MeasurableSet ((fun tail:Fin (k+1)→ℝ=>(x,tail)) ⁻¹' B):=
    hBm.preimage (measurable_const.prodMk measurable_id)
   have hp_pre:p ⁻¹' ((fun tail:Fin (k+1)→ℝ=>(x,tail)) ⁻¹' B)=
     {ω | erlangSum (k+1) ω≤u-x}:=by
    ext ω
    simp only[Set.mem_preimage,B,mem_ofPred_eq,p,erlangSum]
    rw[Fin.sum_univ_eq_sum_range (fun i=>ω i) (k+1)]
    constructor<;>intro h<;>linarith
   rw[←hmpP,Measure.map_apply (by fun_prop) hBm_slice,hp_pre]
   by_cases hxu:x≤u
   ·rw[if_pos hxu,ih (by linarith)]
   ·rw[if_neg hxu,μSeq_erlangSum_le_zero k (by linarith)]
  simp_rw[hslice]
  have hpdf_ae:AEMeasurable (ProbabilityTheory.exponentialPDF 1) volume:=
   (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal.aemeasurable
  rw[μE_eq_withDensity,lintegral_withDensity_eq_lintegral_mul₀ hpdf_ae]
  ·have hzero_out:∀x:ℝ,x∉Icc (0:ℝ) u→
     (ProbabilityTheory.exponentialPDF 1*
      fun x=>if x≤u then ZG (1-erlangTail k (u-x)) else 0) x=0:=by
    intro x hx
    simp only[Pi.mul_apply]
    by_cases hx0:x < 0
    ·rw[ProbabilityTheory.exponentialPDF_of_neg hx0,zero_mul]
    ·have hxu:¬ x≤u:=by
      intro hle;exact hx ⟨not_lt.mp hx0,hle⟩
     rw[if_neg hxu,mul_zero]
   rw[←setLIntegral_eq_of_support_subset (s:=Icc (0:ℝ) u)]
   ·have hcongr:∀x∈Icc (0:ℝ) u,
      (ProbabilityTheory.exponentialPDF 1*
       fun x=>if x≤u then ZG (1-erlangTail k (u-x)) else 0) x=
      ZG (ZI (-x)*(1-erlangTail k (u-x))):=by
     intro x ⟨hx0,hxu⟩
     simp only[Pi.mul_apply,if_pos hxu,ProbabilityTheory.exponentialPDF_of_nonneg hx0,
      one_mul]
     rw[←ZS (Real.exp_pos _).le]
    rw[setLIntegral_congr_fun measurableSet_Icc hcongr]
    have hnonneg:∀x∈Icc (0:ℝ) u,0≤ZI (-x)*(1-erlangTail k (u-x)):=by
     intro x ⟨_,hxu⟩
     exact ZW (Real.exp_pos _).le (sub_nonneg.mpr (L28 k (by linarith)))
    have hint:IntegrableOn (fun x=>ZI (-x)*(1-erlangTail k (u-x))) (Icc 0 u) volume:=by
     refine ContinuousOn.integrableOn_Icc ?_
     unfold erlangTail;fun_prop
    rw[←ofReal_integral_eq_lintegral_ofReal hint
     ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hnonneg))]
    rw[MeasureTheory.integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hu,
     L29 k u]
   ·intro x hx
    by_contra hnot
    exact hx (hzero_out x hnot)
  ·refine (Measurable.ite measurableSet_Iic ?_ ZP).aemeasurable
   unfold erlangTail;fun_prop
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L776 (via LTS Wiki)
private def μSeq_erlangSum_lt (k:ℕ) {u:ℝ} (hu:0≤u):
  μSeq {ω | erlangSum (k+1) ω < u}=ZG (1-erlangTail k u):=by
 have hsplit:{ω:ℕ→ℝ | erlangSum (k+1) ω≤u}=
   {ω:ℕ→ℝ | erlangSum (k+1) ω < u}∪{ω:ℕ→ℝ | erlangSum (k+1) ω=u}:=by
  ext ω
  simp only[mem_union,mem_ofPred_eq]
  exact le_iff_lt_or_eq
 have hdisj:Disjoint {ω:ℕ→ℝ | erlangSum (k+1) ω < u} {ω:ℕ→ℝ | erlangSum (k+1) ω=u}:=by
  rw[Set.disjoint_left]
  intro ω hlt heq
  simp only[mem_ofPred_eq] at hlt heq
  linarith
 have hmEq:MeasurableSet {ω | erlangSum (k+1) ω=u}:=
  measurableSet_eq_fun (L83 (k+1)) ZP
 have h:=measure_union hdisj hmEq (μ:=μSeq)
 rw[←hsplit,μSeq_erlangSum_eq_const,add_zero] at h
 rw[←h,μSeq_erlangSum_le k hu]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L794 (via LTS Wiki)
private def L163 {u:ℝ} (hu:0≤u):
  ∑' k:ℕ,ZG (1-erlangTail k u)=ZG u:=by
 let a:ℕ→ℝ:=fun j=>ZI (-u)*(u^j/(Nat.factorial j:ℝ))
 have ha_nn:∀j,0≤a j:=fun j=>by unfold a;positivity
 have hsum_exp:HasSum (fun j:ℕ=>u^j/(Nat.factorial j:ℝ)) (ZI u):=by
  rw[Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u
 have hsum_a:HasSum a 1:=by
  have h:=hsum_exp.mul_left (ZI (-u))
  simpa [a,←Real.exp_add] using h
 have hterm:∀k:ℕ,
   ZG (1-erlangTail k u)=
   ∑' j:ℕ,if k < j then ZG (a j) else 0:=by
  intro k
  have hsplit:∑' j:ℕ,(if k < j then a j else 0)=1-erlangTail k u:=by
   have h1:=hsum_a.tsum_eq
   have hpart:=(hsum_a.summable).sum_add_tsum_nat_add (k+1)
   rw[h1] at hpart
   have htail_eq:∑ j∈ZH (k+1),a j=erlangTail k u:=by
    unfold a erlangTail;rw[Finset.mul_sum]
   have hshift:∑' j:ℕ,(if k < j then a j else 0)=∑' j:ℕ,a (j+(k+1)):=by
    have hs:Summable (fun j:ℕ=>if k < j then a j else 0):=
     hsum_a.summable.of_nonneg_of_le (fun j=>by split_ifs<;>[exact ha_nn j;exact le_rfl])
      (fun j=>by split_ifs<;>[exact le_rfl;exact ha_nn j])
    rw[←hs.sum_add_tsum_nat_add (k+1)]
    have hzero:∑ j∈ZH (k+1),(if k < j then a j else 0)=0:=by
     refine Finset.sum_eq_zero fun j hj=>if_neg (by have:=Finset.mem_range.mp hj;omega)
    rw[hzero,zero_add]
    refine tsum_congr fun j=>if_pos (by omega)
   rw[hshift]
   linarith
  rw[←hsplit,ENNReal.ofReal_tsum_of_nonneg]
  ·refine tsum_congr fun j=>by split_ifs<;>simp
  ·intro j;split_ifs<;>[exact ha_nn j;exact le_rfl]
  ·exact hsum_a.summable.of_nonneg_of_le
    (fun j=>by split_ifs<;>[exact ha_nn j;exact le_rfl])
    (fun j=>by split_ifs<;>[exact le_rfl;exact ha_nn j])
 simp_rw[hterm]
 rw[ENNReal.tsum_comm]
 have hinner:∀j:ℕ,
   (∑' k:ℕ,if k < j then ZG (a j) else 0)=(j:ℝ≥0∞)*ZG (a j):=by
  intro j
  rw[tsum_eq_sum (s:=ZH j)]
  ·rw[Finset.sum_congr rfl (fun k hk=>if_pos (Finset.mem_range.mp hk))]
   simp
  ·intro k hk;exact if_neg (by simp at hk;omega)
 simp_rw[hinner]
 have hsum_ua:HasSum (fun j:ℕ=>u*a j) u:=by
  simpa using hsum_a.mul_left u
 have hsum_ja:HasSum (fun j:ℕ=>(j:ℝ)*a j) u:=by
  rw[←hasSum_nat_add_iff' 1]
  simp only[Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  have hcongr:(fun j:ℕ=>((j+1:ℕ):ℝ)*a (j+1))=fun j:ℕ=>u*a j:=by
   funext j
   unfold a
   have hfac:((Nat.factorial (j+1)):ℝ)=((j+1:ℕ):ℝ)*(Nat.factorial j:ℝ):=by
    exact_mod_cast Nat.factorial_succ j
   have hjne:((j+1:ℕ):ℝ)≠0:=by positivity
   have hfj:(Nat.factorial j:ℝ)≠0:=by positivity
   rw[pow_succ,hfac]
   field_simp[hjne,hfj]
  rw[hcongr]
  exact hsum_ua
 have hcoe_ja:∀j:ℕ,(j:ℝ≥0∞)*ZG (a j)=ZG ((j:ℝ)*a j):=by
  intro j
  rw[←ENNReal.ofReal_natCast,←ZS (ZJ j)]
 simp_rw[hcoe_ja]
 rw[←ENNReal.ofReal_tsum_of_nonneg (fun j=>ZW (ZJ j) (ha_nn j)) hsum_ja.summable,
  hsum_ja.tsum_eq]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L864 (via LTS Wiki)
private def ae_good_seq:
  ∀ᵐ ω ∂μSeq,(∀j:ℕ,(0:ℝ) < ω j)∧(∀u:ℕ,∃k:ℕ,(u:ℝ) < erlangSum (k+1) ω):=by
 have hpos:∀ᵐ ω ∂μSeq,∀j:ℕ,(0:ℝ) < ω j:=
  ae_all_iff.mpr fun j=>
   (measurePreserving_eval_infinitePi (μ:=fun _:ℕ=>μE) j).quasiMeasurePreserving.ae ae_pos_μE
 have hunb:∀u:ℕ,∀ᵐ ω ∂μSeq,∃k:ℕ,(u:ℝ) < erlangSum (k+1) ω:=by
  intro u
  rw[ae_iff]
  have hset:{ω:ℕ→ℝ | ¬ ∃k:ℕ,(u:ℝ) < erlangSum (k+1) ω}=
    ⋂ k:ℕ,{ω | erlangSum (k+1) ω≤(u:ℝ)}:=by
   ext ω;simp[not_lt]
  rw[hset]
  have hle:∀k:ℕ,μSeq (⋂ k:ℕ,{ω | erlangSum (k+1) ω≤(u:ℝ)})≤
    ZG (1-erlangTail k (u:ℝ)):=fun k=>by
   rw[←μSeq_erlangSum_le k (ZJ u)]
   exact measure_mono (iInter_subset _ k)
  have htend:Tendsto (fun k:ℕ=>ZG (1-erlangTail k (u:ℝ))) atTop (𝓝 0):=by
   have hsum:HasSum (fun j:ℕ=>(u:ℝ)^j/(Nat.factorial j:ℝ)) (ZI (u:ℝ)):=by
    rw[Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (u:ℝ)
   have ht1:Tendsto (fun k:ℕ=>erlangTail k (u:ℝ)) atTop (𝓝 1):=by
    have h2:=(hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (ZI (-(u:ℝ)))
    simpa [erlangTail,←Real.exp_add] using h2
   have ht2:Tendsto (fun k:ℕ=>1-erlangTail k (u:ℝ)) atTop (𝓝 0):=by
    have hsub:=(tendsto_const_nhds (x:=(1:ℝ))).sub ht1
    simpa using hsub
   have h3:Tendsto (fun k:ℕ=>ZG (1-erlangTail k (u:ℝ))) atTop (𝓝 (ZG 0)):=
    (ENNReal.continuous_ofReal.tendsto 0).comp ht2
   rwa [ENNReal.ofReal_zero] at h3
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le
 filter_upwards [hpos,ae_all_iff.mpr hunb] with ω h1 h2 using ⟨h1,h2⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L896 (via LTS Wiki)
private def L27 {ω:ℕ→ℝ} (hpos:∀j,0 < ω j):
  StrictMono (fun k=>erlangSum k ω):=by
 refine strictMono_nat_of_lt_succ fun k=>?_
 unfold erlangSum
 rw[Finset.sum_range_succ]
 linarith [hpos k]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L903 (via LTS Wiki)
private def L138 {ω:ℕ→ℝ} (hpos:∀j,0 < ω j)
  (hunb:∀u:ℕ,∃k,(u:ℝ) < erlangSum (k+1) ω) (fwd:Bool) (u:ℝ):
  (({k:ℕ | if fwd then erlangSum (k+1) ω≤u else erlangSum (k+1) ω < u}.ncard:ℕ):ℝ≥0∞)=
   ∑' k:ℕ,Set.indicator
    {ω':ℕ→ℝ | if fwd then erlangSum (k+1) ω'≤u else erlangSum (k+1) ω' < u} 1 ω:=by
 obtain ⟨m,hm⟩:=exists_nat_ge u
 obtain ⟨K,hK⟩:=hunb m
 have hsub:{k:ℕ | if fwd then erlangSum (k+1) ω≤u else erlangSum (k+1) ω < u}⊆
   (ZH (K+1):Set ℕ):=by
  intro k hk
  simp only[mem_ofPred_eq] at hk
  have hlt_u:erlangSum (k+1) ω < erlangSum (K+1) ω:=by
   cases fwd<;>simp at hk<;>linarith
  have hklt:k+1 < K+1:=(L27 hpos).lt_iff_lt.mp hlt_u
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
 have hfin:{k:ℕ | if fwd then erlangSum (k+1) ω≤u else erlangSum (k+1) ω < u}.Finite:=
  (Finset.finite_toSet _).subset hsub
 rw[tsum_eq_sum (s:=ZH (K+1))]
 ·have hfilter:(ZH (K+1)).filter
    (fun k=>if fwd then erlangSum (k+1) ω≤u else erlangSum (k+1) ω < u)=hfin.toFinset:=by
   ext k
   simp only[Finset.mem_filter,Finset.mem_range,Set.Finite.mem_toFinset,mem_ofPred_eq,
    and_iff_right_iff_imp]
   intro hk
   exact Finset.mem_range.mp (Finset.mem_coe.mp (hsub hk))
  rw[Set.ncard_eq_toFinset_card _ hfin,←hfilter]
  rw[Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _=>?_
  by_cases hk:(if fwd then erlangSum (k+1) ω≤u else erlangSum (k+1) ω < u)
  ·simp[Set.indicator_of_mem,hk]
  ·simp[Set.indicator_of_notMem,hk]
 ·intro k hk
  have hnot:ω∉{ω':ℕ→ℝ | if fwd then erlangSum (k+1) ω'≤u else erlangSum (k+1) ω' < u}:=by
   intro hmem
   exact hk (Finset.mem_coe.mp (hsub hmem))
  exact Set.indicator_of_notMem hnot _
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L940 (via LTS Wiki)
private def L77 (fwd:Bool) {u:ℝ} (hu:0≤u):
  ∫⁻ ω,(({k:ℕ | if fwd then erlangSum (k+1) ω≤u else erlangSum (k+1) ω < u}.ncard:ℕ):ℝ≥0∞)
   ∂μSeq=ZG u:=by
 have hae:(fun ω=>(({k:ℕ | if fwd then erlangSum (k+1) ω≤u else erlangSum (k+1) ω < u}.ncard:ℕ):ℝ≥0∞))
   =ᵐ[μSeq] fun ω=>∑' k:ℕ,Set.indicator
    {ω':ℕ→ℝ | if fwd then erlangSum (k+1) ω'≤u else erlangSum (k+1) ω' < u} 1 ω:=by
  filter_upwards [ae_good_seq] with ω ⟨hpos,hunb⟩
  exact L138 hpos hunb fwd u
 rw[lintegral_congr_ae hae,lintegral_tsum]
 ·have hmeas:∀k:ℕ,
    μSeq {ω' | if fwd then erlangSum (k+1) ω'≤u else erlangSum (k+1) ω' < u}=
    ZG (1-erlangTail k u):=by
   intro k
   cases fwd
   ·simpa using μSeq_erlangSum_lt k hu
   ·simpa using μSeq_erlangSum_le k hu
  have hms:∀k:ℕ,
    MeasurableSet {ω' | if fwd then erlangSum (k+1) ω'≤u else erlangSum (k+1) ω' < u}:=by
   intro k
   cases fwd
   ·simpa using measurableSet_lt (L83 (k+1)) ZP
   ·simpa using measurableSet_le (L83 (k+1)) ZP
  simp only[lintegral_indicator (hms _),Pi.one_apply,lintegral_const,one_mul,
   Measure.restrict_apply_univ]
  simp_rw[hmeas]
  exact L163 hu
 ·intro k
  refine (measurable_const.indicator ?_).aemeasurable
  cases fwd
  ·simpa using measurableSet_lt (L83 (k+1)) ZP
  ·simpa using measurableSet_le (L83 (k+1)) ZP
abbrev Tags:=ℤ ⊕ (Bool×ℕ)
abbrev Marks:=ℤ→ℝ
abbrev Clocks:=(Bool×ℕ)→ℝ
abbrev Cell:=Marks×Clocks
noncomputable abbrev μM:=ZF (fun _:ℤ=>μE)
noncomputable abbrev μC:=ZF (fun _:Bool×ℕ=>μE)
noncomputable abbrev μCell:=μM.prod μC
def splitCell:=MeasurableEquiv.sumPiEquivProdPi (fun _:Tags=>ℝ)
def cellAt (ω:Sample) (z:Site):Cell:=splitCell (fun i=>ω (z,i))
def seqAt (b:Bool) (r:Clocks) (k:ℕ):=r (b,k)
def seq_mp (b:Bool):ZE (seqAt b) μC μSeq:=by
 refine ⟨by unfold seqAt;fun_prop,?_⟩
 exact ZQ (f:=fun k:ℕ=>(b,k))
  (fun _ _ he=>congrArg Prod.snd he)
noncomputable def count (b:Bool) (u:ℝ) (s:ℕ→ℝ):=
 {k:ℕ | if b then erlangSum (k+1) s≤u else erlangSum (k+1) s < u}.ncard
def count_meas (b:Bool) (u:ℝ):Measurable (count b u):=by
 apply measurable_ncard.comp
 refine measurable_set_iff.mpr fun k=>measurableSet_setOfPred.mp ?_
 cases b
 ·simpa using measurableSet_lt (L83 (k+1)) (ZP (a:=u))
 ·simpa using measurableSet_le (L83 (k+1)) (ZP (a:=u))
def mean_count (b:Bool) {u:ℝ} (hu:0≤u):
  Integrable (fun r=>(count b u (seqAt b r):ℝ)) μC∧
  (∫ r,(count b u (seqAt b r):ℝ) ∂μC)=u:=by
 have hm:Measurable (fun r=>(count b u (seqAt b r):ℝ)):=
  (Measurable.of_discrete (f:=fun n:ℕ=>(n:ℝ))).comp ((count_meas b u).comp (seq_mp b).measurable)
 have hnn:0≤ᵐ[μC] (fun r=>(count b u (seqAt b r):ℝ)):=
  Eventually.of_forall fun _=>ZJ _
 have hl:∫⁻ r,ZG (count b u (seqAt b r):ℝ) ∂μC=ZG u:=by
  simp only[ENNReal.ofReal_natCast]
  have hm':Measurable (fun s=>(count b u s:ℝ≥0∞)):=(Measurable.of_discrete (f:=fun n:ℕ=>(n:ℝ≥0∞))).comp (count_meas b u)
  rw[←lintegral_map hm' (seq_mp b).measurable,(seq_mp b).map_eq]
  exact L77 b hu
 exact ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hnn).mpr
  (hl.trans_lt ENNReal.ofReal_lt_top)⟩,by
   rw[integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable,hl,ENNReal.toReal_ofReal hu]⟩
noncomputable def index (t:ℝ) (r:Clocks):ℤ:=
 if 0≤ t then ↑(count true t (seqAt true r)) else -(count false (-t) (seqAt false r):ℤ)
def index_meas (t:ℝ):Measurable (index t):=by
 unfold index
 by_cases ht:0≤ t
 ·simp only[if_pos ht]
  exact (Measurable.of_discrete (f:=fun n:ℕ=>(n:ℤ))).comp ((count_meas true t).comp (seq_mp true).measurable)
 ·simp only[if_neg ht]
  exact (Measurable.of_discrete (f:=fun n:ℕ=>-(n:ℤ))).comp ((count_meas false (-t)).comp (seq_mp false).measurable)
def mean_index (t:ℝ):Integrable (fun r=>(index t r:ℝ)) μC∧
  (∫ r,(index t r:ℝ) ∂μC)=t:=by
 by_cases ht:0≤ t
 ·simpa [index,ht] using mean_count true ht
 ·obtain ⟨hi,he⟩:=mean_count false (show 0≤-t by linarith)
  simp only[index,if_neg ht,Int.cast_neg,Int.cast_natCast]
  exact ⟨hi.neg,by rw[integral_neg,he,neg_neg]⟩
end DL
namespace DL
def count_mono {s:ℕ→ℝ} (hs:(∀i,(0:ℝ) < s i)∧
  (∀u:ℕ,∃k:ℕ,(u:ℝ) < erlangSum (k+1) s)) (b:Bool):
  Monotone (fun u=>count b u s):=by
 intro u v huv
 apply Set.ncard_le_ncard
 ·intro k hk
  cases b<;>simp at hk ⊢<;>linarith
 ·obtain ⟨m,hm⟩:=exists_nat_ge v
  obtain ⟨K,hK⟩:=hs.2 m
  refine (Finset.finite_toSet (ZH (K+1))).subset ?_
  intro k hk
  have hle:erlangSum (k+1) s≤v:=by
   cases b<;>simp at hk<;>linarith
  have hlt:=(L27 hs.1).lt_iff_lt.mp (hle.trans_lt (hm.trans_lt hK))
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
def L65:∀ᵐ r ∂μC,Monotone (fun t=>index t r):=by
 filter_upwards [(seq_mp true).quasiMeasurePreserving.ae ae_good_seq,
  (seq_mp false).quasiMeasurePreserving.ae ae_good_seq] with r hp hn
 intro a b hab
 by_cases ha:0≤a
 ·simp only[index,if_pos ha,if_pos (ha.trans hab),Int.ofNat_le]
  exact count_mono hp true hab
 by_cases hb:0≤b
 ·simp only[index,if_neg ha,if_pos hb]
  omega
 ·simp only[index,if_neg ha,if_neg hb,neg_le_neg_iff,Int.ofNat_le]
  exact count_mono hn false (neg_le_neg hab)
noncomputable def current (t:ℝ) (c:Cell):=c.1 (index t c.2)
def current_mp (t:ℝ):ZE (current t) μCell μE:=by
 have hm:Measurable (current t):=by
  have h:Measurable (fun p:Marks×ℤ=>p.1 p.2):=
   measurable_from_prod_countable_left (fun _=>ZZ _)
  exact h.comp (measurable_fst.prodMk ((index_meas t).comp measurable_snd))
 refine ⟨hm,?_⟩
 ext s hs
 rw[Measure.map_apply hm hs,μCell,Measure.prod_apply_symm (hm hs)]
 have hc:∀r:Clocks,μM ((fun m=>(m,r)) ⁻¹' (current t ⁻¹' s))=μE s:=by
  intro r
  change μM ((Function.eval (index t r)) ⁻¹' s)=μE s
  exact (measurePreserving_eval_infinitePi (μ:=fun _:ℤ=>μE) (index t r)).measure_preimage hs.nullMeasurableSet
 simp[hc]
end DL
namespace DL
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [ZN μ]
noncomputable def stopSum (Y:ℕ→Ω→ℝ):ℕ→Ω→ℝ
 | 0=>fun _=>0
 | n+1=>fun x=>if 1≤|stopSum Y n x| then stopSum Y n x else stopSum Y n x+Y n x
omit [MeasurableSpace Ω] in
def stop_small {Y:ℕ→Ω→ℝ} {n:ℕ} {x:Ω} (hs:|stopSum Y n x| < 1):
  (∑ k∈ZH n,Y k x)=stopSum Y n x∧
   ∀j≤n,|∑ k∈ZH j,Y k x| < 1:=by
 induction n with
 | zero=>simp[stopSum]
 | succ n ih=>
  have h:|stopSum Y n x| < 1:=by
   by_contra! h
   simp only[stopSum,if_pos h] at hs
   exact hs.not_ge h
  obtain ⟨he,hb⟩:=ih h
  have he':(∑ k∈ZH (n+1),Y k x)=stopSum Y (n+1) x:=by
   simp only[Finset.sum_range_succ,he,stopSum,if_neg h.not_ge]
  refine ⟨he',fun j hj=>?_⟩
  rcases hj.eq_or_lt with rfl|hlt
  ·rwa [he']
  exact hb j (Nat.le_of_lt_succ hlt)
def stop_meas {Y:ℕ→Ω→ℝ} (hm:∀i,Measurable (Y i)) (n:ℕ):
  Measurable (stopSum Y n):=by
 induction n with
 | zero=>exact ZP
 | succ n ih=>
  exact Measurable.ite (measurableSet_le ZP ih.abs) ih (ih.add (hm n))
omit [MeasurableSpace Ω] in
def stop_bdd {Y:ℕ→Ω→ℝ} (hb:∀i x,|Y i x|≤8) (n:ℕ) (x:Ω):
  |stopSum Y n x|≤9:=by
 induction n with
 | zero=>norm_num [stopSum]
 | succ n ih=>
  simp only[stopSum]
  split
  ·exact ih
  ·exact (abs_add_le _ _).trans (by linarith [hb n x])
def sq_int {f:Ω→ℝ} (hf:Measurable f) (b:ℝ) (hb:∀x,|f x|≤b):
  Integrable (fun x=>f x^2) μ:=by
 refine Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (b^2) ?_
 refine Eventually.of_forall fun x=>?_
 rw[Real.norm_eq_abs,abs_pow]
 exact ZO (abs_nonneg _) (hb x) _
omit [ZN μ] in
def L68 {β:Type*} [MeasurableSpace β] {ν:Measure β}
  {g:Ω→β} (hg:ZE g μ ν) {f:β→ℝ} (hf:Measurable f):
  ∫ x,f (g x) ∂μ=∫ y,f y ∂ν:=by
 rw[←integral_map_of_stronglyMeasurable hg.measurable hf.stronglyMeasurable,hg.map_eq]
def L160 (μ:Measure Ω) (Y:ℕ→Ω→ℝ) (n:ℕ):Prop:=
 ∀i < n,∃g:Ω→Ω,ZE g μ μ∧
  (∀j < i,∀x,Y j (g x)=Y j x)∧∀x,Y i (g x)=-Y i x
omit [MeasurableSpace Ω] in
def stop_fixed {Y:ℕ→Ω→ℝ} {n:ℕ} {g:Ω→Ω}
  (h:∀j < n,∀x,Y j (g x)=Y j x) (x:Ω):
  stopSum Y n (g x)=stopSum Y n x:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  simp only[stopSum,ih (fun j hj=>h j (by omega)),h n (by omega)]
def L156 {Y:ℕ→Ω→ℝ} {n:ℕ} (hm:∀i,Measurable (Y i))
  (hb:∀i x,|Y i x|≤8) (hs:L160 μ Y n):
  (∫ x,stopSum Y n x^2 ∂μ)≤∑ i∈ZH n,∫ x,(Y i x)^2 ∂μ:=by
 induction n with
 | zero=>simp[stopSum]
 | succ n ih=>
  obtain ⟨g,hg,hfix,hneg⟩:=hs n (by omega)
  have hi:∀k,Integrable (fun x=>stopSum Y k x^2) μ:=
   fun k=>sq_int (stop_meas hm k) 9 (stop_bdd hb k)
  have hj:Integrable (fun x=>stopSum Y (n+1) (g x)^2) μ:=
   hg.integrable_comp_of_integrable (hi _)
  have hk:Integrable (fun x=>Y n x^2) μ:=sq_int (hm n) 8 (hb n)
  have hu:∀x,stopSum Y (n+1) x^2+stopSum Y (n+1) (g x)^2≤
    (stopSum Y n x^2+Y n x^2)+(stopSum Y n x^2+Y n x^2):=by
   intro x
   simp only[stopSum,stop_fixed hfix x,hneg x]
   split<;>nlinarith [sq_nonneg (Y n x)]
  have ih':=ih (fun i hi=>hs i (by omega))
  have hli:Integrable (fun x=>stopSum Y (n+1) x^2+stopSum Y (n+1) (g x)^2) μ:=
   (hi _).add hj
  have hri:Integrable (fun x=>stopSum Y n x^2+Y n x^2) μ:=(hi _).add hk
  have hle:(∫ x,stopSum Y (n+1) x^2+stopSum Y (n+1) (g x)^2 ∂μ)≤
    ∫ x,(stopSum Y n x^2+Y n x^2)+(stopSum Y n x^2+Y n x^2) ∂μ:=
   integral_mono hli (hri.add hri) hu
  have he:(∫ x,stopSum Y (n+1) (g x)^2 ∂μ)=∫ x,stopSum Y (n+1) x^2 ∂μ:=
   L68 hg (f:=fun x=>stopSum Y (n+1) x^2) ((stop_meas hm _).pow_const _)
  rw[integral_add (hi _) hj,he,integral_add hri hri,integral_add (hi _) hk] at hle
  rw[Finset.sum_range_succ]
  linarith
end DL
namespace DL
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [ZN μ]
def backwards (n:ℕ) (Y:ℕ→Ω→ℝ) (i:ℕ):=Y (n-1-i)
omit [MeasurableSpace Ω] in
def L134 (n j:ℕ) (Y:ℕ→Ω→ℝ) (x:Ω) (hj:j≤n):
  (∑ i∈ZH j,Y i x)=
   (∑ i∈ZH n,backwards n Y i x) -
    ∑ i∈ZH (n-j),backwards n Y i x:=by
 have h:(∑ i∈ZH n,backwards n Y i x)=
   (∑ i∈ZH (n-j),backwards n Y i x)+
    ∑ i∈ZH j,backwards n Y (n-j+i) x:=by
  simpa only[Nat.sub_add_cancel hj] using
   (Finset.sum_range_add (fun i=>backwards n Y i x) (n-j) j)
 rw[h,add_sub_cancel_left,←Finset.sum_range_reflect (fun i=>Y i x) j]
 refine Finset.sum_congr rfl fun i hi=>?_
 unfold backwards
 rw[show j-1-i=n-1-(n-j+i) by omega]
def crossing (F:ℕ→Ω→ℝ) (n:ℕ):Set Ω:={x | ∃i≤n,4≤F i x}
def L22 {F:ℕ→Ω→ℝ} (hm:∀i,Measurable (F i)) (n:ℕ):
  MeasurableSet (crossing F n):=by
 simp only[crossing,Set.ofPred_exists]
 exact MeasurableSet.iUnion fun i=>(MeasurableSet.const (i≤n)).inter
  (measurableSet_le ZP (hm i))
omit [MeasurableSpace Ω] in
def L19 {n:ℕ} {F A B:ℕ→Ω→ℝ}
  (he:∀i x,F (i+1) x-F i x=A i x-B i x) (x:Ω):
  (crossing F n).indicator (1:Ω→ℝ) x≤
   F 0 x^2+stopSum A n x^2+stopSum (backwards n B) n x^2:=by
 by_cases h:x∈crossing F n
 ·rw[Set.indicator_of_mem h,Pi.one_apply]
  obtain ⟨j,hj,hF⟩:=h
  by_contra! hn
  have hh:∀u v w:ℝ,u^2+v^2+w^2 < 1→|u| < 1∧|v| < 1∧|w| < 1:=by
   intro u v w h
   simp only[abs_lt]
   constructor
   ·constructor<;>nlinarith [sq_nonneg v,sq_nonneg w]
   constructor
   ·constructor<;>nlinarith [sq_nonneg u,sq_nonneg w]
   constructor<;>nlinarith [sq_nonneg u,sq_nonneg v]
  obtain ⟨h0,ha,hb⟩:=hh _ _ _ hn
  have hsum:F j x-F 0 x=(∑ i∈ZH j,A i x) -
    ∑ i∈ZH j,B i x:=by
   rw[←Finset.sum_range_sub (fun i=>F i x) j,←Finset.sum_sub_distrib]
   exact Finset.sum_congr rfl fun i _=>he i x
  rw[L134 n j B x hj] at hsum
  have hy:=(stop_small ha).2 j hj
  have hz:=(stop_small hb).2 n le_rfl
  have ht:=(stop_small hb).2 (n-j) (Nat.sub_le _ _)
  linarith [(abs_lt.mp h0).2,(abs_lt.mp hy).2,(abs_lt.mp hz).1,(abs_lt.mp ht).2]
 ·rw[Set.indicator_of_notMem h]
  positivity
def L20 {n:ℕ} {F A B:ℕ→Ω→ℝ}
  (hm:∀i,Measurable (F i)) (hf:∀i x,|F i x|≤4)
  (ma:∀i,Measurable (A i)) (mb:∀i,Measurable (B i))
  (ha:∀i x,|A i x|≤8) (hb:∀i x,|B i x|≤8)
  (sa:L160 μ A n) (sb:L160 μ (backwards n B) n)
  (he:∀i x,F (i+1) x-F i x=A i x-B i x):
  μ.real (crossing F n)≤(∫ x,F 0 x^2 ∂μ)+
   (∑ i∈ZH n,∫ x,A i x^2 ∂μ)+
    ∑ i∈ZH n,∫ x,B i x^2 ∂μ:=by
 have mr:∀i,Measurable (backwards n B i):=fun i=>mb _
 have br:∀i x,|backwards n B i x|≤8:=fun i=>hb _
 have ic:Integrable ((crossing F n).indicator (1:Ω→ℝ)) μ:=
  (integrable_const (1:ℝ)).indicator (L22 hm n)
 have if0:Integrable (fun x=>F 0 x^2) μ:=sq_int (hm 0) 4 (hf 0)
 have ia:Integrable (fun x=>stopSum A n x^2) μ:=
  sq_int (stop_meas ma _) 9 (stop_bdd ha _)
 have ib:Integrable (fun x=>stopSum (backwards n B) n x^2) μ:=
  sq_int (stop_meas mr _) 9 (stop_bdd br _)
 have iadd:Integrable (fun x=>F 0 x^2+stopSum A n x^2) μ:=if0.add ia
 have hle:=integral_mono ic (iadd.add ib) (L19 he)
 simp only[Pi.add_apply] at hle
 rw[integral_indicator_one (L22 hm n),integral_add iadd ib,integral_add if0 ia] at hle
 have hs:=L156 mr br sb
 have heq:(∑ i∈ZH n,∫ x,backwards n B i x^2 ∂μ)=
   ∑ i∈ZH n,∫ x,B i x^2 ∂μ:=
  Finset.sum_range_reflect (fun i=>∫ x,B i x^2 ∂μ) n
 rw[heq] at hs
 exact hle.trans (ZY (ZY le_rfl (L156 ma ha sa)) hs)
end DL
namespace DL
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L974 (via LTS Wiki)
abbrev Bank:=(Site×ℤ)→ℝ
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L975 (via LTS Wiki)
abbrev Timers:=(Site×(Bool×ℕ))→ℝ
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L977 (via LTS Wiki)
noncomputable abbrev lawMarks:Measure Bank:=
 ZF (fun _:Site×ℤ=>μE)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L980 (via LTS Wiki)
noncomputable abbrev lawRings:Measure Timers:=
 ZF (fun _:Site×(Bool×ℕ)=>μE)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L983 (via LTS Wiki)
private def eIdx:(Site×ℤ) ⊕ (Site×(Bool×ℕ)) ≃ Site×(ℤ ⊕ (Bool×ℕ)):=
 (Equiv.prodSumDistrib Site ℤ (Bool×ℕ)).symm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L986 (via LTS Wiki)
private def eSplit:Sample ≃ᵐ Bank×Timers:=
 (MeasurableEquiv.piCongrLeft (fun _=>ℝ) eIdx.symm).trans
  (MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1002 (via LTS Wiki)
private def L79:(lawMarks.prod lawRings).map eSplit.symm=law:=by
 refine Measure.eq_infinitePi (fun _=>μE) fun s t ht=>?_
 rw[Measure.map_apply eSplit.symm.measurable (.pi s.countable_toSet fun _ _=>ht _)]
 let fL:Site×ℤ→ Site×(ℤ ⊕ (Bool×ℕ)):=fun p=>(p.1,Sum.inl p.2)
 let fR:Site×(Bool×ℕ)→ Site×(ℤ ⊕ (Bool×ℕ)):=fun p=>(p.1,Sum.inr p.2)
 have hfL:Function.Injective fL:=fun a b h=>by
  cases a;cases b;simp[fL] at h;exact Prod.ext h.1 h.2
 have hfR:Function.Injective fR:=fun a b h=>by
  cases a;cases b;simp[fR] at h;exact Prod.ext h.1 h.2
 let sL:Finset (Site×ℤ):=s.preimage fL (fun a _ b _ h=>hfL h)
 let sR:Finset (Site×(Bool×ℕ)):=s.preimage fR (fun a _ b _ h=>hfR h)
 have hpre:eSplit.symm ⁻¹' ((s:Set _).pi t)=
   ((sL:Set _).pi (fun p=>t (fL p)))×ˢ
   ((sR:Set _).pi (fun p=>t (fR p))):=by
  ext ⟨m,r⟩
  simp only[Set.mem_preimage,Set.mem_pi,Finset.mem_coe,Set.mem_prod]
  constructor
  ·intro h
   exact ⟨fun p hp=>h (fL p) (Finset.mem_preimage.mp hp),
       fun p hp=>h (fR p) (Finset.mem_preimage.mp hp)⟩
  ·rintro ⟨hL,hR⟩ ⟨z,tag⟩ hmem
   cases tag with
   | inl idx=>exact hL (z,idx) (Finset.mem_preimage.mpr hmem)
   | inr b=>exact hR (z,b) (Finset.mem_preimage.mpr hmem)
 rw[hpre,Measure.prod_prod,Measure.infinitePi_pi _ (fun _ _=>ht _),
  Measure.infinitePi_pi _ (fun _ _=>ht _)]
 have hcard:s=sL.image fL∪sR.image fR:=by
  ext ⟨z,tag⟩
  simp only[Finset.mem_union,Finset.mem_image]
  cases tag with
  | inl idx=>
   constructor
   ·intro h;left;exact ⟨(z,idx),Finset.mem_preimage.mpr h,rfl⟩
   ·rintro (⟨⟨z',i'⟩,h1,h2⟩ | ⟨⟨z',b'⟩,_,h2⟩)
    ·simp[fL] at h2;rcases h2 with ⟨rfl,rfl⟩
     exact (Finset.mem_preimage (f:=fL)).mp h1
    ·simp[fR] at h2
  | inr b=>
   constructor
   ·intro h;right;exact ⟨(z,b),Finset.mem_preimage.mpr h,rfl⟩
   ·rintro (⟨⟨z',i'⟩,_,h2⟩ | ⟨⟨z',b'⟩,h1,h2⟩)
    ·simp[fL] at h2
    ·simp[fR] at h2;rcases h2 with ⟨rfl,rfl⟩
     exact (Finset.mem_preimage (f:=fR)).mp h1
 have hdisj:Disjoint (sL.image fL) (sR.image fR):=by
  rw[Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨⟨z1,i1⟩,_,rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨⟨z2,b2⟩,_,h2⟩
  simp[fL,fR] at h2
 rw[hcard,Finset.prod_union hdisj,
  Finset.prod_image (fun a _ b _ h=>hfL h),
  Finset.prod_image (fun a _ b _ h=>hfR h)]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1056 (via LTS Wiki)
private def L98:
  ZE eSplit law (lawMarks.prod lawRings):=
 (MeasurePreserving.mk eSplit.symm.measurable L79).symm
end DL
namespace DL
abbrev Field:=Site→ℝ
abbrev Code:=Site→ℤ
noncomputable abbrev staticLaw:Measure Field:=ZF (fun _:Site=>μE)
def readField (v:Code) (m:Bank) (z:Site):=m (z,v z)
def read_mp (v:Code):ZE (readField v) lawMarks staticLaw:=
 ⟨by unfold readField;fun_prop,
  ZQ (f:=fun z=>(z,v z)) (fun _ _ h=>congrArg Prod.fst h)⟩
def swapMarks (a b:Code) (m:Bank) (x:Site×ℤ):=
 m (x.1,Equiv.swap (a x.1) (b x.1) x.2)
def swap_mp (a b:Code):ZE (swapMarks a b) lawMarks lawMarks:=by
 let u:=fun x:Site×ℤ=>(x.1,Equiv.swap (a x.1) (b x.1) x.2)
 have hu:Function.Involutive u:=by
  rintro ⟨z,i⟩
  simp[u]
 exact ⟨by unfold swapMarks;fun_prop,ZQ hu.injective⟩
def swap_read₁ (a b:Code) (m:Bank):readField a (swapMarks a b m)=readField b m:=by
 funext z
 simp[swapMarks,readField]
def swap_read₂ (a b:Code) (m:Bank):readField b (swapMarks a b m)=readField a m:=by
 funext z
 simp[swapMarks,readField]
def L158 (a b v:Code) (h:∀z,a z=b z∨(v z≠a z∧v z≠b z)) (m:Bank):
  readField v (swapMarks a b m)=readField v m:=by
 funext z
 change m (z,Equiv.swap (a z) (b z) (v z))=m (z,v z)
 rcases h z with he|⟨hl,hr⟩
 ·simp[he]
 ·rw[Equiv.swap_apply_of_ne_of_ne hl hr]
def extra (v:ℕ→ Code) (n i:ℕ) (z:Site):ℤ:=
 if v i z=v (i+1) z then v i z else v n z+(i:ℤ)+1
def increments (F:Field→ℝ) (v:ℕ→ Code) (n:ℕ) (d:ℕ) (i:ℕ) (m:Bank):=
 F (readField (v (i+d)) m)-F (readField (extra v n i) m)
def L64 (F:Field→ℝ) (v:ℕ→ Code) (n d i:ℕ) (m:Bank):
  increments F v n d i (swapMarks (v (i+d)) (extra v n i) m)=-increments F v n d i m:=by
 rw[increments,increments,swap_read₁,swap_read₂,neg_sub]
def past_stable {v:ℕ→ Code} (hm:Monotone v) {i j n:ℕ} (hi:i < n) (hj:j < i)
  (F:Field→ℝ) (m:Bank):
  increments F v n 1 j (swapMarks (v (i+1)) (extra v n i) m)=increments F v n 1 j m:=by
 unfold increments
 rw[L158 _ _ (v (j+1)) _ m,L158 _ _ (extra v n j) _ m]
 all_goals
  intro z
  have h1:v j z≤v (j+1) z:=hm (Nat.le_succ j) z
  have h2:v (j+1) z≤v i z:=hm hj z
  have h3:v i z≤v (i+1) z:=hm (Nat.le_succ i) z
  have h4:v (i+1) z≤v n z:=hm hi z
  unfold extra
  split_ifs<;>omega
def L52 {v:ℕ→ Code} (hm:Monotone v) {i j n:ℕ} (hi:i < j) (hj:j < n)
  (F:Field→ℝ) (m:Bank):
  increments F v n 0 j (swapMarks (v i) (extra v n i) m)=increments F v n 0 j m:=by
 simp only[increments,Nat.add_zero]
 rw[L158 _ _ (v j) _ m,L158 _ _ (extra v n j) _ m]
 all_goals
  intro z
  have h1:v i z≤v (i+1) z:=hm (Nat.le_succ i) z
  have h2:v (i+1) z≤v j z:=hm hi z
  have h3:v j z≤v (j+1) z:=hm (Nat.le_succ j) z
  have h4:v (j+1) z≤v n z:=hm hj z
  unfold extra
  split_ifs<;>omega
def sym_forward (F:Field→ℝ) {v:ℕ→ Code} (hm:Monotone v) (n:ℕ):
  L160 lawMarks (increments F v n 1) n:=by
 intro i hi
 exact ⟨_,swap_mp (v (i+1)) (extra v n i),fun j hj=>past_stable hm hi hj F,
  L64 F v n 1 i⟩
def L159 (F:Field→ℝ) {v:ℕ→ Code} (hm:Monotone v) (n:ℕ):
  L160 lawMarks (backwards n (increments F v n 0)) n:=by
 intro i hi
 refine ⟨_,swap_mp (v (n-1-i)) (extra v n (n-1-i)),?_,L64 F v n 0 (n-1-i)⟩
 intro j hj
 exact L52 (i:=n-1-i) (j:=n-1-j) (n:=n) hm (by omega) (by omega) F
structure Test where
 F:Field→ℝ
 meas:Measurable F
 bound:∀w,|F w|≤4
 sites:Finset Site
 localF:∀u v:Field,(∀z∈sites,u z=v z)→ F u=F v
 cost:Site→ℝ
 nn:∀z,0≤cost z
 diff:∀a b:Code,(∫ m,(F (readField a m)-F (readField b m))^2 ∂lawMarks)≤
  ∑ z∈sites,if a z=b z then 0 else cost z
noncomputable def Test.massSq (D:Test):=∫ w,(D.F w)^2 ∂staticLaw
noncomputable def Test.total (D:Test):=∑ z∈D.sites,D.cost z
def L62 (D:Test) {v:ℕ→ Code} (hv:Monotone v) (n:ℕ) {d:ℕ} (hd:d≤1):
  (∑ i∈ZH n,∫ m,increments D.F v n d i m^2 ∂lawMarks)≤
   ∑ z∈D.sites,D.cost z*((v n z:ℝ)-(v 0 z:ℝ)):=by
 calc
  _≤∑ i∈ZH n,∑ z∈D.sites,D.cost z*((v (i+1) z:ℝ)-(v i z:ℝ)):=by
   refine Finset.sum_le_sum fun i _=>(D.diff (v (i+d)) (extra v n i)).trans ?_
   refine Finset.sum_le_sum fun z hz=>?_
   have hh:v i z≤v (i+1) z:=hv (Nat.le_succ _) z
   rcases hh.eq_or_lt with he|hlt
   ·have ha:v (i+d) z=v i z:=le_antisymm
     ((hv (show i+d≤ i+1 by omega) z).trans he.ge) (hv (by omega) z)
    simp[extra,ha,he]
   ·have h1:(1:ℝ)≤(v (i+1) z:ℝ)-(v i z:ℝ):=by
     exact_mod_cast (show (1:ℤ)≤v (i+1) z-v i z by omega)
    apply ZU _ (le_mul_of_one_le_right (D.nn z) h1)
    split<;>simp[D.nn]
  _=_:=by
   rw[Finset.sum_comm]
   refine Finset.sum_congr rfl fun z _=>?_
   rw[←Finset.mul_sum,Finset.sum_range_sub (fun i=>(v i z:ℝ))]
end DL
namespace DL
def observed (D:Test) (v:ℕ→ Code) (i:ℕ) (m:Bank):=D.F (readField (v i) m)
def L107 (D:Test) (v:ℕ→ Code) (i:ℕ):Measurable (observed D v i):=
 D.meas.comp (read_mp (v i)).measurable
def L21 (D:Test) {v:ℕ→ Code} (hv:Monotone v) (n:ℕ):
  lawMarks.real (crossing (observed D v) n)≤D.massSq+
   2*∑ z∈D.sites,D.cost z*((v n z:ℝ)-(v 0 z:ℝ)):=by
 have hm:∀d i,Measurable (increments D.F v n d i):=fun d i=>
  (D.meas.comp (read_mp (v (i+d))).measurable).sub
   (D.meas.comp (read_mp (extra v n i)).measurable)
 have hb:∀d i m,|increments D.F v n d i m|≤8:=by
  intro d i m
  unfold increments
  exact (abs_sub _ _).trans ((ZY (D.bound _) (D.bound _)).trans (by norm_num))
 have hle:=L20 (L107 D v) (fun _ _=>D.bound _)
  (hm 1) (hm 0) (hb 1) (hb 0) (sym_forward D.F hv n) (L159 D.F hv n)
  (fun i m=>by simp only[increments,observed,Nat.add_zero];ring)
 have h0:(∫ m,(observed D v 0 m)^2 ∂lawMarks)=D.massSq:=
  L68 (read_mp (v 0)) (f:=fun w=>D.F w^2) (D.meas.pow_const _)
 rw[h0] at hle
 linarith only[hle,L62 D hv n (d:=1) le_rfl,L62 D hv n (d:=0) (by decide)]
def clockAt (z:Site) (r:Timers):Clocks:=fun i=>r (z,i)
def clock_mp (z:Site):ZE (clockAt z) lawRings μC:=
 ⟨by unfold clockAt;fun_prop,ZQ
  (f:=fun i:Bool×ℕ=>(z,i)) (fun _ _ h=>congrArg Prod.snd h)⟩
noncomputable def codes (r:Timers) (t:ℝ):Code:=fun z=>index t (clockAt z r)
def codes_mono:∀ᵐ r ∂lawRings,Monotone (codes r):=by
 have h:=ae_all_iff.mpr fun z=>(clock_mp z).quasiMeasurePreserving.ae L65
 filter_upwards [h] with r hr
 exact fun _ _ hxy z=>hr z hxy
def codes_mean (z:Site) (t:ℝ):
  Integrable (fun r=>(codes r t z:ℝ)) lawRings∧(∫ r,(codes r t z:ℝ) ∂lawRings)=t:=by
 obtain ⟨hi,he⟩:=mean_index t
 refine ⟨(clock_mp z).integrable_comp_of_integrable hi,?_⟩
 exact (L68 (clock_mp z) (f:=fun r=>(index t r:ℝ))
  ((measurable_of_countable (fun i:ℤ=>(i:ℝ))).comp (index_meas t))).trans he
noncomputable def expense (D:Test) (a b:ℝ) (r:Timers):=
 ∑ z∈D.sites,D.cost z*((codes r b z:ℝ)-(codes r a z:ℝ))
def L44 (D:Test) (a b:ℝ):
  Integrable (expense D a b) lawRings∧(∫ r,expense D a b r ∂lawRings)=D.total*(b-a):=by
 have hi:∀z∈D.sites,Integrable
   (fun r=>D.cost z*((codes r b z:ℝ)-(codes r a z:ℝ))) lawRings:=
  fun z _=>((codes_mean z b).1.sub (codes_mean z a).1).const_mul _
 refine ⟨integrable_finsetSum _ hi,?_⟩
 unfold expense Test.total
 rw[integral_finsetSum _ hi,Finset.sum_mul]
 refine Finset.sum_congr rfl fun z _=>?_
 rw[integral_const_mul,integral_sub (codes_mean z b).1 (codes_mean z a).1,
  (codes_mean z b).2,(codes_mean z a).2]
def weight_meas (t:ℝ):Measurable (fun ω=>weights ω t):=by
 refine measurable_pi_lambda _ fun z=>?_
 change Measurable (current t ∘ (fun ω=>cellAt ω z))
 apply (current_mp t).measurable.comp
 exact splitCell.measurable.comp (measurable_pi_lambda _ fun i=>ZZ (z,i))
end DL
namespace DL
noncomputable def sampled (D:Test) (τ:ℕ→ℝ) (i:ℕ) (ω:Sample):=
 D.F (weights ω (τ i))
def L142 (D:Test) (τ:ℕ→ℝ) (i:ℕ):Measurable (sampled D τ i):=
 D.meas.comp (weight_meas _)
def grid_bound (D:Test) {τ:ℕ→ℝ} (hτ:Monotone τ) (n:ℕ):
  law.real (crossing (sampled D τ) n)≤D.massSq+2*(D.total*(τ n-τ 0)):=by
 let U:=eSplit.symm ⁻¹' crossing (sampled D τ) n
 have hG:=L22 (L142 D τ) n
 have hU:MeasurableSet U:=eSplit.symm.measurable hG
 have hμ:law.real (crossing (sampled D τ) n)=(lawMarks.prod lawRings).real U:=
  congrArg ENNReal.toReal (L98.symm.measure_preimage hG.nullMeasurableSet).symm
 have hi:Integrable (U.indicator (1:Bank×Timers→ℝ)) (lawMarks.prod lawRings):=
  (integrable_const _).indicator hU
 obtain ⟨he,heq⟩:=L44 D (τ 0) (τ n)
 rw[hμ,←integral_indicator_one hU,integral_prod_symm _ hi]
 calc
  _≤∫ r,D.massSq+2*expense D (τ 0) (τ n) r ∂lawRings:=by
   refine integral_mono_ae hi.integral_prod_right
    ((integrable_const _).add (he.const_mul 2)) ?_
   filter_upwards [codes_mono] with r hr
   let v:=codes r ∘ τ
   have hv:Monotone v:=hr.comp hτ
   change (∫ m,(crossing (observed D v) n).indicator (1:Bank→ℝ) m ∂lawMarks)≤_
   rw[integral_indicator_one (L22 (L107 D v) n)]
   exact L21 D hv n
  _=_:=by
   rw[integral_add (integrable_const _) (he.const_mul 2),integral_const_mul,heq]
   simp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1062 (via LTS Wiki)
private def ringTimeR (r:Timers) (z:Site) (fwd:Bool) (k:ℕ):ℝ:=
 ∑ j∈ZH k,r (z,(fwd,j))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1065 (via LTS Wiki)
private noncomputable def ringCountR (r:Timers) (z:Site) (fwd:Bool) (u:ℝ):ℕ:=
 {k:ℕ | if fwd then ringTimeR r z fwd (k+1)≤u else ringTimeR r z fwd (k+1) < u}.ncard
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1071 (via LTS Wiki)
private def L139 (input:Sample) (z:Site) (fwd:Bool) (u:ℝ):
  ringCount input z fwd u=ringCountR (eSplit input).2 z fwd u:=rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1074 (via LTS Wiki)
private def goodRings:Set Timers:=
 {r | ∀z:Site,∀fwd:Bool,
  (∀j:ℕ,(0:ℝ) < r (z,(fwd,j)))∧
  (∀u:ℕ,∃k:ℕ,(u:ℝ) < ringTimeR r z fwd (k+1))}
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1096 (via LTS Wiki)
private def ringSeq_map (z:Site) (fwd:Bool):
  lawRings.map (fun r:Timers=>fun j:ℕ=>r (z,(fwd,j)))=μSeq:=by
 refine ZQ (f:=fun j:ℕ=>(z,(fwd,j))) ?_
 intro a b h;simp at h;exact h
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1101 (via LTS Wiki)
private def L0:∀ᵐ r ∂lawRings,r∈goodRings:=by
 have h1:∀(z:Site) (fwd:Bool),∀ᵐ r ∂lawRings,
   (∀j:ℕ,(0:ℝ) < r (z,(fwd,j)))∧
   (∀u:ℕ,∃k:ℕ,(u:ℝ) < ringTimeR r z fwd (k+1)):=by
  intro z fwd
  have hmp:ZE (fun r:Timers=>fun j:ℕ=>r (z,(fwd,j))) lawRings μSeq:=
   ⟨by fun_prop,ringSeq_map z fwd⟩
  exact hmp.quasiMeasurePreserving.ae ae_good_seq
 unfold goodRings
 exact ae_all_iff.mpr fun z=>ae_all_iff.mpr fun fwd=>h1 z fwd
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1127 (via LTS Wiki)
private def L135 {r:Timers} (hr:r∈goodRings) (z:Site) (fwd:Bool)
  (u:ℝ) (n:ℕ):
  ringCountR r z fwd u=n↔
   (∀k < n,if fwd then ringTimeR r z fwd (k+1)≤u else ringTimeR r z fwd (k+1) < u)∧
   ¬ (if fwd then ringTimeR r z fwd (n+1)≤u else ringTimeR r z fwd (n+1) < u):=by
 obtain ⟨hpos,hunb⟩:=hr z fwd
 have hmono:StrictMono (fun k=>ringTimeR r z fwd (k+1)):=
  (L27 hpos).comp (fun a b hab=>Nat.add_lt_add_right hab 1)
 obtain ⟨m,hm⟩:=exists_nat_ge u
 obtain ⟨K,hK⟩:=hunb m
 let P:ℕ→ Prop:=fun k=>if fwd then ringTimeR r z fwd (k+1)≤u else ringTimeR r z fwd (k+1) < u
 have hdown:∀a b,a≤b→ P b→ P a:=by
  intro a b hab hb
  have hle:ringTimeR r z fwd (a+1)≤ringTimeR r z fwd (b+1):=hmono.monotone hab
  cases fwd<;>simp[P] at hb ⊢<;>linarith
 have hnotK:¬ P K:=by
  cases fwd<;>simp[P]<;>linarith
 have hfin:{k:ℕ | P k}.Finite:=by
  refine (Finset.finite_toSet (ZH K)).subset fun k hk=>?_
  by_contra hge
  simp only[Finset.mem_coe,Finset.mem_range,not_lt] at hge
  exact hnotK (hdown K k hge hk)
 change {k:ℕ | P k}.ncard=n↔(∀k < n,P k)∧¬ P n
 constructor
 ·intro hcard
  have hex:∃t,¬ P t:=⟨K,hnotK⟩
  let t₀:=Nat.find hex
  have ht0:¬ P t₀:=Nat.find_spec hex
  have hbelow:∀k < t₀,P k:=fun k hk=>of_not_not (Nat.find_min hex hk)
  have hset:{k:ℕ | P k}=(ZH t₀:Set ℕ):=by
   ext k
   simp only[mem_ofPred_eq,Finset.mem_coe,Finset.mem_range]
   constructor
   ·intro hk
    by_contra hge
    exact ht0 (hdown t₀ k (not_lt.mp hge) hk)
   ·exact hbelow k
  rw[hset,Set.ncard_coe_finset,Finset.card_range] at hcard
  subst hcard
  exact ⟨hbelow,ht0⟩
 ·rintro ⟨hbelow,hnot⟩
  have hset:{k:ℕ | P k}=(ZH n:Set ℕ):=by
   ext k
   simp only[mem_ofPred_eq,Finset.mem_coe,Finset.mem_range]
   constructor
   ·intro hk
    by_contra hge
    exact hnot (hdown n k (not_lt.mp hge) hk)
   ·exact hbelow k
  rw[hset,Set.ncard_coe_finset,Finset.card_range]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1178 (via LTS Wiki)
private def L137 {r:Timers} (hr:r∈goodRings) (z:Site) (t:ℝ):
  ∃ε:ℝ,0 < ε∧∀t':ℝ,t≤ t'→ t' < t+ε→ ringCountR r z true t'=ringCountR r z true t:=by
 let n:=ringCountR r z true t
 have hspec:=(L135 hr z true t n).mp rfl
 simp only[ite_true,not_le] at hspec
 refine ⟨ringTimeR r z true (n+1)-t,sub_pos.mpr hspec.2,fun t' h1 h2=>?_⟩
 rw[L135 hr z true t' n]
 simp only[ite_true,not_le]
 exact ⟨fun k hk=>ZU (hspec.1 k hk) h1,by linarith⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbd8e52c69d8f9cd778acbd9ffae6b048babc6a2/proofs/arxiv-2504.12293.R1.H1.lean#L1188 (via LTS Wiki)
private def L136 {r:Timers} (hr:r∈goodRings) (z:Site) {u:ℝ} (hu:0 < u):
  ∃ε:ℝ,0 < ε∧∀u':ℝ,u-ε < u'→ u'≤u→ ringCountR r z false u'=ringCountR r z false u:=by
 generalize hn:ringCountR r z false u=n
 have hspec:=(L135 hr z false u n).mp hn
 simp only[Bool.false_eq_true,ite_false,not_lt] at hspec
 cases n with
 | zero=>
  refine ⟨u,hu,fun u' _ h2=>?_⟩
  rw[L135 hr z false u' 0]
  simp only[Bool.false_eq_true,ite_false,not_lt]
  exact ⟨fun k hk=>by omega,ZU h2 hspec.2⟩
 | succ m=>
  have hm_lt:ringTimeR r z false (m+1) < u:=hspec.1 m (Nat.lt_succ_self m)
  refine ⟨u-ringTimeR r z false (m+1),sub_pos.mpr hm_lt,fun u' h1 h2=>?_⟩
  rw[L135 hr z false u' (m+1)]
  simp only[Bool.false_eq_true,ite_false,not_lt]
  have hpos:=(hr z false).1
  have hmono:StrictMono (fun k=>ringTimeR r z false (k+1)):=
   (L27 hpos).comp (fun a b hab=>Nat.add_lt_add_right hab 1)
  refine ⟨fun k hk=>?_,ZU h2 hspec.2⟩
  have hkm:k≤ m:=Nat.lt_succ_iff.mp hk
  have hle:ringTimeR r z false (k+1)≤ringTimeR r z false (m+1):=hmono.monotone hkm
  linarith
def L78:
  ∀ᵐ ω ∂law,∀t:ℝ,∀S:Finset Site,∃ε:ℝ,0 < ε∧
   ∀t',t≤ t'→ t' < t+ε→∀z∈S,weights ω t' z=weights ω t z:=by
 have hp:ZE Prod.snd (lawMarks.prod lawRings) lawRings:=measurePreserving_snd
 filter_upwards [(hp.comp L98).quasiMeasurePreserving.ae L0] with ω hr
 change (eSplit ω).2∈goodRings at hr
 intro t
 have hz:∀z:Site,∃ε:ℝ,0 < ε∧∀t',t≤ t'→ t' < t+ε→
   weights ω t' z=weights ω t z:=by
  intro z
  by_cases ht:0≤ t
  ·obtain ⟨ε,hε,h⟩:=L137 hr z t
   refine ⟨ε,hε,fun t' hl hu=>?_⟩
   simp only[weights,if_pos ht,if_pos (ht.trans hl),L139,h t' hl hu]
  ·obtain ⟨ε,hε,h⟩:=L136 hr z (u:=-t) (by linarith)
   refine ⟨min ε (-t),lt_min hε (by linarith),fun t' hl hu=>?_⟩
   have ht':¬ 0≤ t':=by linarith [min_le_right ε (-t)]
   have hh:=h (-t') (by linarith [min_le_left ε (-t)]) (neg_le_neg hl)
   simp only[weights,if_neg ht,if_neg ht',L139,hh]
 intro S
 induction S using Finset.induction_on with
 | empty=>exact ⟨1,one_pos,by simp⟩
 | @insert z S _ ih=>
  obtain ⟨ε,hε,he⟩:=ih
  obtain ⟨δ,hδ,hd⟩:=hz z
  refine ⟨min ε δ,lt_min hε hδ,fun t' hl hu w hw=>?_⟩
  rcases Finset.mem_insert.mp hw with rfl|hw
  ·exact hd _ hl (hu.trans_le (by gcongr;exact min_le_right _ _))
  ·exact he _ hl (hu.trans_le (by gcongr;exact min_le_left _ _)) _ hw
end DL
namespace DL
noncomputable def mesh (a b:ℝ) (k i:ℕ):ℝ:=a+i*((b-a)/(2:ℝ)^k)
def mesh_mono {a b:ℝ} (hab:a < b) (k:ℕ):Monotone (mesh a b k):=by
 intro i j hij
 exact add_le_add_right (ZD (by exact_mod_cast hij)
  (div_nonneg (sub_nonneg.mpr hab.le) (by positivity))) _
def mesh_near {a b t ε:ℝ} (ht:t∈Ico a b) (hε:0 < ε):
  ∃k i:ℕ,i≤2^k∧t≤ mesh a b k i∧mesh a b k i < t+ε:=by
 have hab:=ht.1.trans_lt ht.2
 have lim:Tendsto (fun k:ℕ=>(b-a)/(2:ℝ)^k) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
 obtain ⟨k,hk⟩:=(lim.eventually (gt_mem_nhds hε)).exists
 let δ:=(b-a)/(2:ℝ)^k
 have hd:0 < δ:=div_pos (sub_pos.mpr hab) (by positivity)
 have hn:(2:ℝ)^k*δ=b-a:=by unfold δ;field_simp
 let x:=(t-a)/δ
 have hx:0≤x:=div_nonneg (sub_nonneg.mpr ht.1) hd.le
 have hx':x < (2:ℝ)^k:=(div_lt_iff₀ hd).mpr (by linarith [ht.2])
 have hi:⌊x⌋₊ < 2^k:=(Nat.floor_lt hx).mpr (by push_cast;exact hx')
 have hle:=(ZBx hd).mp (Nat.floor_le hx)
 have hlt:=(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one x)
 refine ⟨k,⌊x⌋₊+1,hi,?_⟩
 change t≤a+((⌊x⌋₊+1:ℕ):ℝ)*δ∧a+((⌊x⌋₊+1:ℕ):ℝ)*δ < t+ε
 change δ < ε at hk
 push_cast
 constructor<;>linarith
def testHit (D:Test) (a b:ℝ):={ω | ∃t∈Ico a b,4≤D.F (weights ω t)}
def hit_bound (D:Test) {a b:ℝ} (hab:a < b):
  law (testHit D a b)≤ZG (D.massSq+2*(D.total*(b-a))):=by
 let A:=fun k:ℕ=>crossing (sampled D (mesh a b k)) (2^k)
 have hm:Monotone A:=by
  apply monotone_nat_of_le_succ
  rintro k ω ⟨i,hi,h⟩
  have he:mesh a b (k+1) (i*2)=mesh a b k i:=by
   unfold mesh
   rw[pow_succ]
   push_cast
   ring
  refine ⟨i*2,by rw[pow_succ];omega,?_⟩
  simp only[sampled,he]
  exact h
 have hu:law (testHit D a b)≤law (⋃ k,A k):=by
  apply measure_mono_ae
  filter_upwards [L78] with ω hω
  rintro ⟨t,ht,h⟩
  obtain ⟨ε,hε,hc⟩:=hω t D.sites
  obtain ⟨k,i,hi,hl,hr⟩:=mesh_near ht hε
  refine mem_iUnion.mpr ⟨k,i,hi,?_⟩
  unfold sampled
  rw[D.localF _ _ (hc _ hl hr)]
  exact h
 rw[hm.measure_iUnion] at hu
 refine hu.trans (iSup_le fun k=>?_)
 have h:=grid_bound D (mesh_mono hab k) (2^k)
 have he:mesh a b k (2^k)=b:=by
  unfold mesh
  push_cast
  field_simp
  ring
 rw[he,show mesh a b k 0=a by simp[mesh]] at h
 have:ZN law:=by unfold law;infer_instance
 exact (ENNReal.ofReal_toReal (measure_ne_top law (A k))).symm.le.trans (ZK h)
end DL
namespace DL
def smallEnergy (P:Field→ Prop):=
 ∀s:ℝ≥0,0 < s→∃D:ℕ→ Test,
  (∀k w,P w→4≤(D k).F w)∧
  Tendsto (fun k:ℕ=>(2:ℝ≥0∞)^k*
   (ZG ((D k).massSq+2*((D k).total*(1/(2:ℝ)^k)))*
    (((2:ℝ≥0∞)⁻¹)^k)^(s:ℝ))) atTop (𝓝 0)
def times (P:Field→ Prop) (ω:Sample):={t | P (weights ω t)}
def smallEnergy.local_zero {P:Field→ Prop} (h:smallEnergy P) (m:ℤ):
  ∀ᵐ ω ∂law,dimH (times P ω∩Ico (m:ℝ) (m+1:ℝ))=0:=by
 apply L23
 intro s hs
 obtain ⟨D,hD,ht⟩:=h s hs
 let A:=fun k (i:Fin (2^k))=>
  testHit (D k) ((m:ℝ)+i.val/(2:ℝ)^k) ((m:ℝ)+(i.val+1:ℝ)/(2:ℝ)^k)
 refine cover_cost (m:=m) (fun _=>inter_subset_right) hs A
  (fun ω t ht k i hi=>⟨t,hi,hD k _ ht.1⟩) ?_
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _=>bot_le) ?_
 intro k
 have hA:∀i,law (A k i)≤
   ZG ((D k).massSq+2*((D k).total*(1/(2:ℝ)^k))):=by
  intro i
  let a:=(m:ℝ)+i.val/(2:ℝ)^k
  let b:=(m:ℝ)+(i.val+1:ℝ)/(2:ℝ)^k
  have hw:b-a=1/(2:ℝ)^k:=by dsimp[a,b];ring
  have hab:a < b:=sub_pos.mp (by rw[hw];positivity)
  have hb:=hit_bound (D k) hab
  rw[hw] at hb
  exact hb
 calc
  _≤∑ _i:Fin (2^k),ZG ((D k).massSq+
    2*((D k).total*(1/(2:ℝ)^k)))*(((2:ℝ≥0∞)⁻¹)^k)^(s:ℝ):=
   Finset.sum_le_sum fun i _=>mul_le_mul' (hA i) le_rfl
  _=_:=by
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
def smallEnergy.zero {P:Field→ Prop} (h:smallEnergy P):
  ∀ᵐ ω ∂law,dimH (times P ω)=0:=by
 filter_upwards [ae_all_iff.mpr h.local_zero] with ω hω
 have he:times P ω=⋃ m:ℤ,times P ω∩Ico (m:ℝ) (m+1:ℝ):=by
  refine Subset.antisymm ?_ (iUnion_subset fun _=>inter_subset_left)
  exact fun t ht=>mem_iUnion.mpr ⟨⌊t⌋,ht,Int.floor_le _,Int.lt_floor_add_one _⟩
 rw[he,dimH_iUnion]
 simp[hω]
def planarTurn (z:Site) (w:Field):=
 ∃p,NontrivialBigeodesic w p∧
  ∃j:ℤ,p j=z∧p (j+1)-p (j-1)=(1,1)
end DL
namespace DL
noncomputable def energy (F:Field→ℝ) (a b:Code):=
 ∫ m,(F (readField a m)-F (readField b m))^2 ∂lawMarks
def energy_nn (F:Field→ℝ) (a b:Code):0≤energy F a b:=
 integral_nonneg fun _=>sq_nonneg _
def energy_eq {F:Field→ℝ} (hm:Measurable F) {a b c d:Code}
  (h:∀z,a z=b z↔c z=d z):energy F a b=energy F c d:=by
 let u:=fun z=>Equiv.swap (a z) (c z) (b z)
 let g:=swapMarks a c ∘ swapMarks u d
 have hg:ZE g lawMarks lawMarks:=(swap_mp a c).comp (swap_mp u d)
 have su:∀z,u z=d z∨(c z≠u z∧c z≠d z):=by
  intro z
  by_cases ht:a z=b z
  ·left
   rw[←(h z).mp ht]
   simp[u,ht]
  ·right
   refine ⟨?_,mt (h z).mpr ht⟩
   have hn:=(Equiv.swap (a z) (c z)).injective.ne ht
   simpa only[Equiv.swap_apply_left,u] using hn
 have ha:∀m,readField a (g m)=readField c m:=by
  intro m
  unfold g
  rw[Function.comp_apply,swap_read₁,L158 u d c su]
 have hb:∀m,readField b (g m)=readField d m:=by
  intro m
  change readField u (swapMarks u d m)=_
  exact swap_read₁ _ _ _
 have he:=L68 hg
  (f:=fun m=>(F (readField a m)-F (readField b m))^2)
  (((hm.comp (read_mp a).measurable).sub (hm.comp (read_mp b).measurable)).pow_const 2)
 simp only[ha,hb] at he
 exact he.symm
def bits (S:Finset Site):Code:=fun z=>if z∈S then 1 else 0
noncomputable def infCost (F:Field→ℝ) (z:Site):=energy F 0 (bits {z})
def L26 {F:Field→ℝ} (hm:Measurable F) (hb:∀w,|F w|≤4)
  {z:Site} {S:Finset Site} (hz:z∉S):
  energy F 0 (bits (insert z S))≤ infCost F z+energy F 0 (bits S):=by
 let Y:=fun (a b:Code) m=>(F (readField a m)-F (readField b m))^2
 have hi:∀a b,Integrable (Y a b) lawMarks:=by
  intro a b
  refine sq_int ((hm.comp (read_mp a).measurable).sub (hm.comp (read_mp b).measurable)) 8 ?_
  intro m
  exact (abs_sub _ _).trans ((ZY (hb _) (hb _)).trans (by norm_num))
 let c:=bits {z}
 let d:=bits S
 let b:=bits (insert z S)
 have hdiag:energy F c d=energy F 0 b:=by
  apply energy_eq hm
  intro x
  by_cases hx:x=z
  ·subst x;simp[b,c,d,bits,hz]
  ·simp[b,c,d,bits,hx]
 have h1:energy F d b=infCost F z:=by
  apply energy_eq hm
  intro x
  by_cases hx:x=z
  ·subst x;simp[b,d,bits,hz]
  ·simp[b,d,bits,hx]
 have h2:energy F c b=energy F 0 d:=by
  apply energy_eq hm
  intro x
  by_cases hx:x=z
  ·subst x;simp[b,c,d,bits,hz]
  ·simp[b,c,d,bits,hx]
 have hp:∀m,Y 0 b m+Y c d m≤(Y 0 c m+Y d b m)+(Y 0 d m+Y c b m):=by
  intro m
  unfold Y
  linarith only[sq_nonneg (F (readField 0 m)-F (readField c m)+
   F (readField b m)-F (readField d m))]
 have ht:=integral_mono ((hi 0 b).add (hi c d))
  (((hi 0 c).add (hi d b)).add ((hi 0 d).add (hi c b))) hp
 simp only[Pi.add_apply] at ht
 have hi1:Integrable (fun x=>Y 0 c x+Y d b x) lawMarks:=(hi 0 c).add (hi d b)
 have hi2:Integrable (fun x=>Y 0 d x+Y c b x) lawMarks:=(hi 0 d).add (hi c b)
 rw[integral_add (hi 0 b) (hi c d),
  integral_add hi1 hi2,
  integral_add (hi 0 c) (hi d b),integral_add (hi 0 d) (hi c b)] at ht
 change energy F 0 b+energy F c d≤
  (infCost F z+energy F d b)+(energy F 0 d+energy F c b) at ht
 rw[hdiag,h1,h2] at ht
 change energy F 0 b≤ infCost F z+energy F 0 d
 linarith only[ht]
end DL
namespace DL
def energy_sum {F:Field→ℝ} (hm:Measurable F) (hb:∀w,|F w|≤4)
  (S:Finset Site):energy F 0 (bits S)≤∑ z∈S,infCost F z:=by
 induction S using Finset.induction_on with
 | empty=>
  rw[show bits ∅=0 by ext;simp[bits]]
  simp[energy]
 | @insert z S hz ih=>
  rw[Finset.sum_insert hz]
  exact (L26 hm hb hz).trans (ZY le_rfl ih)
def tensorize {F:Field→ℝ} (hm:Measurable F) (hb:∀w,|F w|≤4)
  (S:Finset Site) (hl:∀u v:Field,(∀z∈S,u z=v z)→ F u=F v)
  (a b:Code):energy F a b≤∑ z∈S,if a z=b z then 0 else infCost F z:=by
 let c:=fun z=>if z∈S then b z else a z
 let T:=S.filter (fun z=>a z≠b z)
 have hc:∀m,F (readField b m)=F (readField c m):=by
  intro m
  exact hl _ _ fun z hz=>by simp[readField,c,hz]
 have he:energy F a b=energy F a c:=by
  unfold energy
  simp_rw[hc]
 have he':energy F a c=energy F 0 (bits T):=by
  apply energy_eq hm
  intro z
  by_cases hz:z∈S<;>by_cases h:a z=b z<;>simp[bits,T,c,hz,h]
 rw[he,he']
 refine (energy_sum hm hb T).trans_eq ?_
 unfold T
 rw[Finset.sum_filter]
 simp only[ne_eq,ite_not]
noncomputable def cylinder (F:Field→ℝ) (hm:Measurable F) (hb:∀w,|F w|≤4)
  (S:Finset Site) (hl:∀u v:Field,(∀z∈S,u z=v z)→ F u=F v):Test where
 F:=F
 meas:=hm
 bound:=hb
 sites:=S
 localF:=hl
 cost:=infCost F
 nn:=fun _=>energy_nn _ _ _
 diff:=tensorize hm hb S hl
end DL
namespace DL
def replaceAt (z:Site) (p:Field×ℝ):Field:=Function.update p.1 z p.2
def replace_mp (z:Site):
  ZE (replaceAt z) (staticLaw.prod μE) staticLaw:=by
 have hm:Measurable (replaceAt z):=measurable_update'
 refine ⟨hm,Measure.eq_infinitePi (fun _=>μE) fun s t ht=>?_⟩
 rw[Measure.map_apply hm (.pi s.countable_toSet fun _ _=>ht _)]
 have he:replaceAt z ⁻¹' ((s:Set Site).pi t)=
   (((s.erase z:Finset Site):Set Site).pi t)×ˢ (if z∈s then t z else univ):=by
  ext ⟨w,x⟩
  simp only[Set.mem_preimage,Set.mem_pi,Finset.mem_coe,Set.mem_prod,Finset.mem_erase,replaceAt]
  constructor
  ·intro h
   constructor
   ·rintro i ⟨hi,hs⟩
    simpa [Function.update_of_ne hi] using h i hs
   ·split
    ·rename_i hz;simpa using h z hz
    ·exact mem_univ _
  ·rintro ⟨h,hx⟩ i hi
   by_cases hiz:i=z
   ·subst i;simpa [hi] using hx
   ·simpa [Function.update_of_ne hiz] using h i ⟨hiz,hi⟩
 rw[he,Measure.prod_prod,Measure.infinitePi_pi _ (fun _ _=>ht _)]
 by_cases hz:z∈s
 ·rw[if_pos hz,mul_comm,Finset.mul_prod_erase s (fun i=>μE (t i)) hz]
 ·simp[hz]
def shifted_exp {δ:ℝ} (hd:0≤δ):
  μE.restrict (Ici δ)=ZG (ZI (-δ)) • μE.map (fun x=>x+δ):=by
 refine Measure.ext_of_Ici _ _ fun a=>?_
 rw[Measure.restrict_apply measurableSet_Ici,Ici_inter_Ici,Measure.smul_apply,
  smul_eq_mul,Measure.map_apply (by fun_prop) measurableSet_Ici]
 have he:(fun x:ℝ=>x+δ) ⁻¹' Ici a=Ici (a-δ):=by
  ext x;simp
 rw[he,μE_Ici_of_nonneg (hd.trans (le_max_right a δ))]
 rcases le_total δ a with ha|ha
 ·rw[max_eq_left ha,μE_Ici_of_nonneg (sub_nonneg.mpr ha),
   ←ZS (Real.exp_pos _).le,←Real.exp_add]
  congr 2
  ring
 ·have hu:μE (Ici (a-δ))=1:=by
   rw[←IsProbabilityMeasure.measure_univ (μ:=μE)]
   apply measure_congr
   filter_upwards [ae_pos_μE] with x hx
   exact propext (iff_of_true ((sub_nonpos.mpr ha).trans hx.le) (@mem_univ ℝ x))
  rw[max_eq_right ha,hu,mul_one]
def jump (z:Site) (δ:ℝ) (w:Field):Field:=Function.update w z (w z+δ)
def jump_meas (z:Site) (δ:ℝ):Measurable (jump z δ):=by
 exact (replace_mp z).measurable.comp (measurable_id.prodMk ((ZZ z).add_const δ))
def upper (z:Site) (δ:ℝ):Set Field:={w | δ≤w z}
def upper_meas (z:Site) (δ:ℝ):MeasurableSet (upper z δ):=
 measurableSet_le ZP (ZZ z)
def L146 {F:Field→ℝ} (hm:Measurable F) {C:ℝ} (hb:∀w,|F w|≤C)
  (z:Site) {δ:ℝ} (hd:0≤δ):
  (∫ w in upper z δ,F w ∂staticLaw)=
   ZI (-δ)*∫ w,F (jump z δ w) ∂staticLaw:=by
 let J:=(upper z δ).indicator F
 have hJ:Measurable J:=hm.indicator (upper_meas z δ)
 have hi:Integrable F staticLaw:=Integrable.of_bound hm.aestronglyMeasurable C
  (Eventually.of_forall fun w=>by simpa using hb w)
 have hj:Integrable (F ∘ jump z δ) staticLaw:=Integrable.of_bound
  (hm.comp (jump_meas _ _)).aestronglyMeasurable C
  (Eventually.of_forall fun w=>by simpa using hb (jump z δ w))
 have hi':Integrable (fun x=>J (replaceAt z x)) (staticLaw.prod μE):=
  (replace_mp z).integrable_comp_of_integrable (hi.indicator (upper_meas z δ))
 have hj':Integrable (fun x=>F (jump z δ (replaceAt z x))) (staticLaw.prod μE):=
  (replace_mp z).integrable_comp_of_integrable hj
 rw[←integral_indicator (upper_meas z δ),←L68 (replace_mp z) hJ,
  ←L68 (replace_mp z) (f:=fun w=>F (jump z δ w)) (hm.comp (jump_meas z δ)),
  integral_prod _ hi',integral_prod _ hj',←integral_const_mul]
 refine integral_congr_ae (Eventually.of_forall fun w=>?_)
 have he:(fun x=>J (replaceAt z (w,x)))=(Ici δ).indicator (fun x=>F (Function.update w z x)):=by
  ext x
  simp[J,Set.indicator,upper,replaceAt]
 change (∫ x,J (replaceAt z (w,x)) ∂μE)=_
 rw[he,integral_indicator measurableSet_Ici,shifted_exp hd,integral_smul_measure,
  ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,
  integral_map_of_stronglyMeasurable (f:=fun x=>F (Function.update w z x)) (by fun_prop) (hm.comp (measurable_update w)).stronglyMeasurable]
 simp[jump,replaceAt,Function.update_idem]
end DL
namespace DL
def distSq (S:Finset Site) (w u:Field):=∑ z∈S,(w z-u z)^2
def distSq_nn (S:Finset Site) (w u:Field):0≤distSq S w u:=
 Finset.sum_nonneg fun _ _=>sq_nonneg _
def thick (S:Finset Site) (E:Set Field) (L:ℝ):=
 {w:Field | ∃u∈E,L*distSq S w u < 4}
def values (S:Finset Site) (E:Set Field) (L:ℝ) (w:Field):Set ℝ:=
 insert 0 ((fun u=>4-L*distSq S w u) '' E)
noncomputable def bump (S:Finset Site) (E:Set Field) (L:ℝ) (w:Field):=
 sSup (values S E L w)
variable {S:Finset Site} {E:Set Field} {L:ℝ}
def value_bound (hL:0≤L) (w:Field):4∈upperBounds (values S E L w):=by
 rintro y (rfl|⟨u,_,rfl⟩)
 ·norm_num
 ·exact sub_le_self _ (ZW hL (distSq_nn _ _ _))
def bump_nn (hL:0≤L) (w:Field):0≤bump S E L w:=
 le_csSup ⟨4,value_bound hL w⟩ (mem_insert _ _)
def bump_le (hL:0≤L) (w:Field):bump S E L w≤4:=
 csSup_le ⟨0,mem_insert _ _⟩ (value_bound hL w)
def bump_bound (hL:0≤L) (w:Field):|bump S E L w|≤4:=
 (abs_of_nonneg (bump_nn hL w)).trans_le (bump_le hL w)
def bump_ge (hL:0≤L) (w:Field) {u:Field} (hu:u∈E):
  4-L*distSq S w u≤bump S E L w:=
 le_csSup ⟨4,value_bound hL w⟩ (Or.inr ⟨u,hu,rfl⟩)
def bump_on (hL:0≤L) {w:Field} (hw:w∈E):4≤bump S E L w:=by
 simpa [distSq] using bump_ge (S:=S) hL w hw
def bump_gt (hL:0≤L) {a:ℝ} (ha:0≤a) (w:Field):
  a < bump S E L w↔∃u∈E,a < 4-L*distSq S w u:=by
 constructor
 ·intro hw
  obtain ⟨y,hy,hy'⟩:=(lt_csSup_iff (s:=values S E L w)
   ⟨4,value_bound hL w⟩ ⟨0,mem_insert _ _⟩).mp hw
  rcases hy with rfl|⟨u,hu,rfl⟩
  ·exact False.elim (ha.not_gt hy')
  ·exact ⟨u,hu,hy'⟩
 ·rintro ⟨u,hu,h⟩
  exact h.trans_le (bump_ge hL w hu)
def bump_pos (hL:0≤L) (w:Field):0 < bump S E L w↔w∈thick S E L:=by
 rw[bump_gt hL le_rfl]
 simp[thick,sub_pos]
def bump_meas (hL:0≤L):Measurable (bump S E L):=by
 apply measurable_of_Ioi
 intro a
 rcases le_or_gt 0 a with ha|ha
 ·apply IsOpen.measurableSet
  refine isOpen_iff_forall_mem_open.mpr fun w hw=>?_
  obtain ⟨u,hu,h⟩:=(bump_gt (S:=S) (E:=E) hL ha w).mp hw
  refine ⟨{v | a < 4-L*distSq S v u},fun v hv=>?_,?_,h⟩
  ·exact (bump_gt hL ha v).mpr ⟨u,hu,hv⟩
  ·exact isOpen_lt continuous_const (show Continuous (fun v=>4-L*distSq S v u)
    by unfold distSq;fun_prop)
 ·have he:bump S E L ⁻¹' Ioi a=univ:=eq_univ_of_forall fun w=>
   ha.trans_le (bump_nn hL w)
  rw[he]
  exact MeasurableSet.univ
def thick_meas (hL:0≤L):MeasurableSet (thick S E L):=by
 have he:thick S E L={w | 0 < bump S E L w}:=Set.ext fun w=>(bump_pos hL w).symm
 rw[he]
 exact measurableSet_lt ZP (bump_meas hL)
def bump_local (u v:Field) (h:∀z∈S,u z=v z):bump S E L u=bump S E L v:=by
 have he:distSq S u=distSq S v:=by
  funext w
  exact Finset.sum_congr rfl fun z hz=>by rw[h z hz]
 simp[bump,values,he]
noncomputable def testOf (S:Finset Site) (E:Set Field) (L:ℝ) (hL:0≤L):Test:=
 cylinder (bump S E L) (bump_meas hL) (bump_bound hL) S bump_local
def testOf_mass (hL:0≤L):
  (testOf S E L hL).massSq≤16*staticLaw.real (thick S E L):=by
 let A:=thick S E L
 have ha:MeasurableSet A:=thick_meas hL
 have hi:Integrable (fun w=>bump S E L w^2) staticLaw:=sq_int (bump_meas hL) 4 (bump_bound hL)
 have hc:Integrable (A.indicator fun _=>(16:ℝ)) staticLaw:=(integrable_const _).indicator ha
 calc
  _≤∫ w,A.indicator (fun _=>(16:ℝ)) w ∂staticLaw:=by
   refine integral_mono hi hc fun w=>?_
   by_cases hw:w∈A
   ·rw[Set.indicator_of_mem hw]
    exact (ZO (bump_nn hL w) (bump_le hL w) 2).trans (by norm_num)
   ·have hz:bump S E L w=0:=le_antisymm
     (not_lt.mp (mt (bump_pos hL w).mp hw)) (bump_nn hL w)
    change bump S E L w^2≤_
    rw[Set.indicator_of_notMem hw,hz]
    norm_num
  _=_:=by
   rw[integral_indicator ha,setIntegral_const,smul_eq_mul,mul_comm]
end DL
namespace DL
noncomputable def dip (F:Field→ℝ) (z:Site) (t:ℝ) (w:Field):=
 (max (F w-F (jump z t w)) 0)^2
def dip_nn (F:Field→ℝ) (z:Site) (t:ℝ) (w:Field):0≤dip F z t w:=sq_nonneg _
def dip_meas {F:Field→ℝ} (hm:Measurable F) (z:Site) (t:ℝ):
  Measurable (dip F z t):=
 (((hm.sub (hm.comp (jump_meas z t))).max ZP).pow_const 2)
def dip_bound {F:Field→ℝ} (hb:∀w,|F w|≤4) (z:Site) (t:ℝ) (w:Field):
  |dip F z t w|≤64:=by
 rw[abs_of_nonneg (dip_nn _ _ _ _)]
 have h:max (F w-F (jump z t w)) 0≤8:=by
  exact max_le ((le_abs_self _).trans ((abs_sub _ _).trans
   ((ZY (hb _) (hb _)).trans (by norm_num)))) (by norm_num)
 exact (ZO (le_max_right _ _) h 2).trans (by norm_num)
def dip_int {F:Field→ℝ} (hm:Measurable F) (hb:∀w,|F w|≤4) (z:Site) (t:ℝ):
  Integrable (dip F z t) staticLaw:=
 Integrable.of_bound (dip_meas hm z t).aestronglyMeasurable 64
  (Eventually.of_forall fun w=>by simpa using dip_bound hb z t w)
def L76 (z:Site) (t:ℝ) (w:Field):jump z (-t) (jump z t w)=w:=by
 simp[jump,Function.update_idem]
def dip_split (F:Field→ℝ) (z:Site) (t:ℝ) (w:Field):
  (F w-F (jump z t w))^2=dip F z t w+dip F z (-t) (jump z t w):=by
 unfold dip
 rw[L76]
 rcases le_total (F w) (F (jump z t w)) with h|h
 ·rw[max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
  ring
 ·rw[max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring
def distSq_jump {S:Finset Site} {z:Site} (hz:z∈S) (t:ℝ) (w u:Field):
  distSq S (jump z t w) u=distSq S w u+2*t*(w z-u z)+t^2:=by
 have he:distSq (S.erase z) (jump z t w) u=distSq (S.erase z) w u:=by
  refine Finset.sum_congr rfl fun i hi=>?_
  rw[jump,Function.update_of_ne (Finset.mem_erase.mp hi).1]
 unfold distSq at he ⊢
 rw[←Finset.add_sum_erase S (fun i=>(jump z t w i-u i)^2) hz,←Finset.add_sum_erase S (fun i=>(w i-u i)^2) hz,he]
 simp only[jump,Function.update_self]
 ring
def scalar_dip {x a b:ℝ} (h:x≤a+b):(max x 0)^2≤2*a^2+2*b^2:=by
 rcases le_total x 0 with hx|hx
 ·rw[max_eq_right hx]
  nlinarith [sq_nonneg a,sq_nonneg b]
 ·rw[max_eq_left hx]
  linarith only[ZO hx h 2,sq_nonneg (a-b)]
def slopeCost (S:Finset Site) (L t:ℝ):=32*L+8*L^2*t^2*S.card
def L154 (S:Finset Site) {L:ℝ} (hL:0≤L) (t:ℝ):0≤ slopeCost S L t:=by
 unfold slopeCost;positivity
def bump_dips {S:Finset Site} {E:Set Field} {L:ℝ} (hL:0 < L) (t:ℝ) (w:Field):
  ∑ z∈S,dip (bump S E L) z t w≤
   (thick S E L).indicator (fun _=>t^2*slopeCost S L t) w:=by
 by_cases hw:w∈thick S E L
 ·rw[Set.indicator_of_mem hw]
  by_cases ht:t=0
  ·subst t
   simp[dip,jump]
  have hp:=(bump_pos hL.le w).mpr hw
  let a:=max 0 (bump S E L w-L*t^2)
  have ha:a < bump S E L w:=max_lt hp (sub_lt_self _ (by positivity))
  obtain ⟨u,hu,hs⟩:=(bump_gt hL.le (le_max_left 0 _) w).mp ha
  have hu':L*distSq S w u≤4:=by
   have:=(le_max_left 0 _).trans hs.le
   linarith
  have ha':=(le_max_right _ _).trans hs.le
  calc
   _≤∑ z∈S,(8*L^2*t^2*(w z-u z)^2+8*L^2*t^4):=by
    refine Finset.sum_le_sum fun z hz=>?_
    have h:=bump_ge (S:=S) hL.le (jump z t w) hu
    rw[distSq_jump hz] at h
    refine (scalar_dip (x:=bump S E L w-bump S E L (jump z t w))
     (a:=2*L*t*(w z-u z)) (b:=2*L*t^2) (by linarith only[ha',h])).trans_eq ?_
    ring
   _=8*L*t^2*(L*distSq S w u)+8*L^2*t^4*S.card:=by
    rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    unfold distSq
    ring
   _≤_:=by
    unfold slopeCost
    linarith only[ZC hu' (by positivity:0≤8*L*t^2)]
 ·rw[Set.indicator_of_notMem hw]
  have hw':bump S E L w≤0:=not_lt.mp (mt (bump_pos hL.le w).mp hw)
  refine Finset.sum_nonpos fun z _=>?_
  unfold dip
  rw[max_eq_right (sub_nonpos.mpr (hw'.trans (bump_nn hL.le _)))]
  norm_num
def L13 {S:Finset Site} {E:Set Field} {L:ℝ} (hL:0 < L)
  {z:Site} (hz:z∈S) {t:ℝ} (ht:|t|≤1) (w:Field):
  dip (bump S E L) z t w≤ t^2*slopeCost S L 1:=by
 have hl:slopeCost S L t≤ slopeCost S L 1:=by
  have h:t^2≤(1:ℝ)^2:=by simpa using ZO (abs_nonneg _) ht 2
  unfold slopeCost
  gcongr
 refine (Finset.single_le_sum (f:=fun i=>dip (bump S E L) i t w)
  (fun i _=>dip_nn _ _ _ _) hz).trans ((bump_dips hL t w).trans ?_)
 by_cases hw:w∈thick S E L
 ·rw[Set.indicator_of_mem hw]
  exact ZC hl (sq_nonneg t)
 ·rw[Set.indicator_of_notMem hw]
  exact ZW (sq_nonneg t) (L154 S hL.le _)
end DL
namespace DL
def offset (F:Field→ℝ) (z:Site) (w:Field):=
 (F w-F (Function.update w z 0))^2
def offset_meas {F:Field→ℝ} (hm:Measurable F) (z:Site):Measurable (offset F z):=
 (hm.sub (hm.comp measurable_update_left)).pow_const 2
def L109 {F:Field→ℝ} (hb:∀w,|F w|≤4) (z:Site) (w:Field):
  |offset F z w|≤64:=by
 unfold offset
 rw[abs_pow]
 have h:|F w-F (Function.update w z 0)|≤8:=
  (abs_sub _ _).trans ((ZY (hb _) (hb _)).trans (by norm_num))
 exact (ZO (abs_nonneg _) h 2).trans (by norm_num)
def offset_int {F:Field→ℝ} (hm:Measurable F) (hb:∀w,|F w|≤4) (z:Site):
  Integrable (offset F z) staticLaw:=
 Integrable.of_bound (offset_meas hm z).aestronglyMeasurable 64
  (Eventually.of_forall fun w=>by simpa using L109 hb z w)
def L67 {F:Field→ℝ} (hm:Measurable F) (hb:∀w,|F w|≤4) (z:Site):
  infCost F z≤4*∫ w,offset F z w ∂staticLaw:=by
 let a:Code:=0
 let b:=bits {z}
 let H:=offset F z
 have h:∀m,Function.update (readField a m) z 0=Function.update (readField b m) z 0:=by
  intro m
  funext i
  by_cases hi:i=z
  ·subst i;simp
  ·simp[readField,a,b,bits,hi]
 have hs:∀m,(F (readField a m)-F (readField b m))^2≤
   2*(H (readField a m)+H (readField b m)):=by
  intro m
  unfold H offset
  rw[h]
  linarith only[sq_nonneg (F (readField a m)+F (readField b m) -
   2*F (Function.update (readField b m) z 0))]
 have hi:∀c,Integrable (fun m=>H (readField c m)) lawMarks:=
  fun c=>(read_mp c).integrable_comp_of_integrable (offset_int hm hb z)
 have hj:Integrable (fun m=>(F (readField a m)-F (readField b m))^2) lawMarks:=
  sq_int ((hm.comp (read_mp a).measurable).sub (hm.comp (read_mp b).measurable)) 8 fun m=>
   (abs_sub _ _).trans ((ZY (hb _) (hb _)).trans (by norm_num))
 have hk:Integrable (fun m=>2*(H (readField a m)+H (readField b m))) lawMarks:=
  ((hi a).add (hi b)).const_mul _
 have he:∀c,(∫ m,H (readField c m) ∂lawMarks)=∫ w,offset F z w ∂staticLaw:=
  fun c=>L68 (read_mp c) (offset_meas hm z)
 refine (integral_mono hj hk hs).trans_eq ?_
 rw[integral_const_mul,integral_add (hi a) (hi b),he a,he b]
 ring
def L110 {S:Finset Site} {E:Set Field} {L:ℝ} (hL:0 < L)
  {z:Site} (hz:z∈S) {δ:ℝ} (hδ:δ≤1) {w:Field}
  (hw:0≤w z) (hu:w z < δ):
  offset (bump S E L) z w≤2*δ^2*slopeCost S L 1:=by
 have he:Function.update w z 0=jump z (-(w z)) w:=by simp[jump]
 have ha:|w z|≤1:=by rw[abs_of_nonneg hw];exact hu.le.trans hδ
 unfold offset
 rw[he,dip_split,neg_neg]
 have h1:=L13 (E:=E) hL hz (show |-(w z)|≤1 by rwa [abs_neg]) w
 have h2:=L13 (E:=E) hL hz ha (jump z (-(w z)) w)
 linarith only[h1,h2,ZD (ZO hw hu.le 2)
  (L154 S hL.le 1)]
def offset_mean {S:Finset Site} {E:Set Field} {L:ℝ} (hL:0 < L)
  {z:Site} (hz:z∈S) {δ:ℝ} (hd:0 < δ) (hδ:δ≤1):
  (∫ w,offset (bump S E L) z w ∂staticLaw)≤
   ZI (-δ)*(∫ w,offset (bump S E L) z (jump z δ w) ∂staticLaw)+
   2*δ^2*slopeCost S L 1:=by
 let H:=offset (bump S E L) z
 let U:=upper z δ
 let C:=2*δ^2*slopeCost S L 1
 have hi:Integrable H staticLaw:=offset_int (bump_meas hL.le) (bump_bound hL.le) _
 have hu:MeasurableSet U:=upper_meas z δ
 have hk:Integrable (fun w=>U.indicator H w+C) staticLaw:=
  (hi.indicator hu).add (integrable_const C)
 have hp:∀ᵐ w ∂staticLaw,0 < w z:=
  (measurePreserving_eval_infinitePi (μ:=fun _:Site=>μE) z).quasiMeasurePreserving.ae ae_pos_μE
 calc
  _≤∫ w,U.indicator H w+C ∂staticLaw:=by
   apply integral_mono_ae hi hk
   filter_upwards [hp] with w hw
   by_cases he:w∈U
   ·rw[Set.indicator_of_mem he]
    exact le_add_of_nonneg_right (ZW (by positivity) (L154 _ hL.le _))
   ·rw[Set.indicator_of_notMem he,zero_add]
    exact L110 hL hz hδ hw.le (lt_of_not_ge he)
  _=_:=by
   rw[integral_add (hi.indicator hu) (integrable_const C),integral_indicator hu,
    L146 (offset_meas (bump_meas hL.le) z)
     (L109 (bump_bound hL.le) z) z hd.le]
   simp[C]
def L173 {t:ℝ} (ht:0 < t) (ht':t≤1) (x y:ℝ):
  2*t*ZI (-t)*y^2≤
   (2*t-t^2/2)*x^2+6*ZI (-t)*(x-y)^2:=by
 have hc:ZI (-t)*(2*t+t^2)≤2*t-t^2/2:=by
  rw[Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have hp:0≤2*t-t^2/2:=by nlinarith
  linarith only[ZD (Real.add_one_le_exp t) hp,
   ZC ht' (sq_nonneg t)]
 have h:2*t*y^2≤(2*t+t^2)*x^2+6*(x-y)^2:=by
  linarith only[sq_nonneg (t*x+2*(x-y)),ZD ht' (sq_nonneg (x-y))]
 linarith only[ZC h (Real.exp_pos (-t)).le,
  ZD hc (sq_nonneg x)]
end DL
namespace DL
def L147 {F:Field→ℝ} (hm:Measurable F) {C:ℝ} (hb:∀w,|F w|≤C)
  (z:Site) (t:ℝ):Integrable (fun w=>F (jump z t w)) staticLaw:=
 Integrable.of_bound (hm.comp (jump_meas z t)).aestronglyMeasurable C
  (Eventually.of_forall fun w=>by simpa using hb (jump z t w))
def L145 {F:Field→ℝ} (hm:Measurable F) (hb:∀w,|F w|≤4)
  (z:Site) {t:ℝ} (ht:0 < t) (ht':t≤1):
  2*t*ZI (-t)*(∫ w,offset F z (jump z t w) ∂staticLaw)≤
   (2*t-t^2/2)*(∫ w,offset F z w ∂staticLaw)+
   6*((∫ w,dip F z t w ∂staticLaw)+∫ w,dip F z (-t) w ∂staticLaw):=by
 let p:=ZI (-t)
 let A:=fun w=>offset F z (jump z t w)
 let B:=fun w=>dip F z (-t) (jump z t w)
 have hp:p≤1:=Real.exp_le_one_iff.mpr (by linarith)
 have hs:∀w,2*t*p*A w≤(2*t-t^2/2)*offset F z w+
   6*(dip F z t w+p*B w):=by
  intro w
  have he:Function.update (jump z t w) z 0=Function.update w z 0:=by
   simp[jump,Function.update_idem]
  unfold A offset
  rw[he]
  have h:=L173 ht ht' (F w-F (Function.update w z 0))
   (F (jump z t w)-F (Function.update w z 0))
  rw[sub_sub_sub_cancel_right,dip_split] at h
  unfold B p
  unfold p at hp
  linarith only[h,ZD hp (dip_nn F z t w)]
 have ha:Integrable A staticLaw:=
  L147 (offset_meas hm z) (L109 hb z) z t
 have hb':Integrable B staticLaw:=
  L147 (dip_meas hm z (-t)) (dip_bound hb z (-t)) z t
 have hi:Integrable (fun w=>dip F z t w+p*B w) staticLaw:=
  (dip_int hm hb z t).add (hb'.const_mul p)
 have hl:Integrable (fun w=>2*t*p*A w) staticLaw:=ha.const_mul _
 have hr:Integrable (fun w=>(2*t-t^2/2)*offset F z w+
   6*(dip F z t w+p*B w)) staticLaw:=
  ((offset_int hm hb z).const_mul _).add (hi.const_mul _)
 have hmono:=integral_mono hl hr hs
 rw[integral_const_mul,integral_add ((offset_int hm hb z).const_mul _) (hi.const_mul _),
  integral_const_mul,integral_const_mul,integral_add (dip_int hm hb z t) (hb'.const_mul p),
  integral_const_mul] at hmono
 have hsub:p*(∫ w,B w ∂staticLaw)≤∫ w,dip F z (-t) w ∂staticLaw:=by
  have h:=setIntegral_le_integral (s:=upper z t) (dip_int hm hb z (-t))
   (Eventually.of_forall fun _=>dip_nn _ _ _ _)
  rw[L146 (dip_meas hm z (-t)) (dip_bound hb z (-t)) z ht.le] at h
  exact h
 exact hmono.trans (ZY le_rfl (ZC
  (ZY le_rfl hsub) (by norm_num)))
def L12 {S:Finset Site} {E:Set Field} {L:ℝ} (hL:0 < L)
  {z:Site} (hz:z∈S) {t:ℝ} (ht:0 < t) (ht':t≤1):
  t^2*infCost (bump S E L) z≤32*t^3*slopeCost S L 1+
   48*((∫ w,dip (bump S E L) z t w ∂staticLaw)+
    ∫ w,dip (bump S E L) z (-t) w ∂staticLaw):=by
 have hm:=bump_meas (S:=S) (E:=E) hL.le
 have hb:=bump_bound (S:=S) (E:=E) hL.le
 have h:=L145 hm hb z ht ht'
 have hi:=offset_mean (E:=E) hL hz ht ht'
 linarith only[h,ZC hi ht.le,
  ZC (L67 hm hb z) (sq_nonneg t)]
def total_dips {S:Finset Site} {E:Set Field} {L:ℝ} (hL:0 < L) (t:ℝ):
  (∑ z∈S,∫ w,dip (bump S E L) z t w ∂staticLaw)≤
   t^2*slopeCost S L t*staticLaw.real (thick S E L):=by
 have hi:∀z∈S,Integrable (dip (bump S E L) z t) staticLaw:=
  fun z _=>dip_int (bump_meas hL.le) (bump_bound hL.le) z t
 have ha:=thick_meas (S:=S) (E:=E) hL.le
 have hc:Integrable ((thick S E L).indicator (fun _=>t^2*slopeCost S L t)) staticLaw:=
  (integrable_const _).indicator ha
 have h:=integral_mono (integrable_finsetSum _ hi) hc (bump_dips hL t)
 rw[integral_finsetSum _ hi,integral_indicator ha,setIntegral_const,smul_eq_mul,mul_comm] at h
 exact h
def L11 {S:Finset Site} {E:Set Field} {L:ℝ} (hL:0 < L)
  {t:ℝ} (ht:0 < t) (ht':t≤1):
  (testOf S E L hL.le).total≤S.card*(32*t*slopeCost S L 1)+
   96*slopeCost S L t*staticLaw.real (thick S E L):=by
 have h:=Finset.sum_le_sum (s:=S) (fun z hz=>L12 (E:=E) hL hz ht ht')
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,
  Finset.sum_add_distrib] at h
 have h1:=total_dips (S:=S) (E:=E) hL t
 have h2:=total_dips (S:=S) (E:=E) hL (-t)
 rw[neg_sq,show slopeCost S L (-t)=slopeCost S L t by simp[slopeCost]] at h2
 apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
 change t^2*(∑ z∈S,infCost (bump S E L) z)≤_
 linarith only[h,h1,h2]
def testOf_cost {S:Finset Site} {E:Set Field} {L:ℝ} (hL:0 < L):
  (testOf S E L hL.le).total≤3072*L*staticLaw.real (thick S E L):=by
 let g:=fun t:ℝ=>S.card*(32*t*slopeCost S L 1)+
   96*slopeCost S L t*staticLaw.real (thick S E L)
 have hg:Continuous g:=by unfold g slopeCost;fun_prop
 have h:(testOf S E L hL.le).total≤g 0:=by
  refine ge_of_tendsto (hg.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
   (gt_mem_nhds (by norm_num:(0:ℝ) < 1))] with t ht hu
  exact L11 hL ht (le_of_lt hu)
 refine h.trans_eq ?_
 unfold g slopeCost
 ring
end DL
namespace DL
def thick_hit {S:Finset Site} {E:Set Field} {L:ℝ} (hL:0 < L)
  {a b:ℝ} (hab:a < b):
  law {ω | ∃t∈Ico a b,weights ω t∈E}≤
   ZG (16+6144*L*(b-a))*staticLaw (thick S E L):=by
 let D:=testOf S E L hL.le
 have hs:{ω | ∃t∈Ico a b,weights ω t∈E}⊆testHit D a b:=by
  rintro ω ⟨t,ht,h⟩
  exact ⟨t,ht,bump_on hL.le h⟩
 refine (measure_mono hs).trans ((hit_bound D hab).trans ?_)
 have hb:D.massSq+2*(D.total*(b-a))≤
   (16+6144*L*(b-a))*staticLaw.real (thick S E L):=by
  have h1:D.massSq≤16*staticLaw.real (thick S E L):=testOf_mass hL.le
  have h2:D.total≤3072*L*staticLaw.real (thick S E L):=testOf_cost hL
  linarith only[h1,ZD h2 (sub_nonneg.mpr hab.le)]
 refine (ZK hb).trans_eq ?_
 have hp:0≤b-a:=sub_nonneg.mpr hab.le
 rw[ZS (by positivity),measureReal_def,
  ENNReal.ofReal_toReal (measure_ne_top _ _)]
def smallTube (P:Field→ Prop):=
 ∀s:ℝ≥0,0 < s→∃S:ℕ→ Finset Site,
  Tendsto (fun k:ℕ=>(2:ℝ≥0∞)^k*
   (staticLaw (thick (S k) {w | P w} ((2:ℝ)^k))*
    (((2:ℝ≥0∞)⁻¹)^k)^(s:ℝ))) atTop (𝓝 0)
def smallTube.energy {P:Field→ Prop} (h:smallTube P):smallEnergy P:=by
 intro s hs
 obtain ⟨S,hS⟩:=h s hs
 let E:={w | P w}
 let D:=fun k:ℕ=>testOf (S k) E ((2:ℝ)^k) (by positivity)
 refine ⟨D,fun k w hw=>bump_on (by positivity) hw,?_⟩
 let C:=ZG 6160
 have ht:=ENNReal.Tendsto.const_mul (a:=C) hS (Or.inr ENNReal.ofReal_ne_top)
 rw[mul_zero] at ht
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _=>bot_le) ?_
 intro k
 let L:=(2:ℝ)^k
 let T:=thick (S k) E L
 have hL:0 < L:=by unfold L;positivity
 have h1:(D k).massSq≤16*staticLaw.real T:=testOf_mass hL.le
 have h2:(D k).total≤3072*L*staticLaw.real T:=testOf_cost hL
 have h3:(D k).total*(1/L)≤3072*staticLaw.real T:=by
  refine (ZD h2 (by positivity:0≤1/L)).trans_eq ?_
  field_simp
 have h4:ZG ((D k).massSq+2*((D k).total*(1/L)))≤C*staticLaw T:=by
  have he:(D k).massSq+2*((D k).total*(1/L))≤6160*staticLaw.real T:=by
   linarith only[h1,h3]
  refine (ZK he).trans_eq ?_
  rw[ZS (by norm_num),measureReal_def,
   ENNReal.ofReal_toReal (measure_ne_top _ _)]
 calc
  _≤(2:ℝ≥0∞)^k*((C*staticLaw T)*(((2:ℝ≥0∞)⁻¹)^k)^(s:ℝ)):=
   mul_le_mul' le_rfl (mul_le_mul' h4 le_rfl)
  _=C*((2:ℝ≥0∞)^k*(staticLaw T*(((2:ℝ≥0∞)⁻¹)^k)^(s:ℝ))):=by ac_rfl
end DL
namespace DL
noncomputable def square (z:Site) (K:ℕ):Finset Site:=
 Finset.Icc (z-((K:ℤ),(K:ℤ))) (z+((K:ℤ),(K:ℤ)))
def directed (p:ℤ→ Site):=∀j,Step (p j) (p (j+1))
def center (z:Site) (p:ℤ→ Site):=
 p 0=z∧p 1-p (-1)=(1,1)∧directed p
def valid (q:ℕ→ Site) (n:ℕ):=∀i < n,Step (q i) (q (i+1))
def part (p:ℤ→ Site) (j:ℤ) (i:ℕ):=p (j+(i:ℤ))
def nearSegment (w:Field) (L:ℝ) (p:ℤ→ Site) (j:ℤ) (n:ℕ):=
 ∀q:ℕ→ Site,q 0=p j→ q n=p (j+n)→ valid q n→
  L*(max (weightSum w q n-weightSum w (part p j) n) 0)^2≤16*((n:ℝ)+1)
def nearTurn (z:Site) (K:ℕ) (L:ℝ):Set Field:=
 {w | ∃p,center z p∧∀j:ℤ,∀n:ℕ,
  -(K:ℤ)≤j→ j+(n:ℤ)≤K→ nearSegment w L p j n}
def valid_part {p:ℤ→ Site} (h:directed p) (j:ℤ) (n:ℕ):valid (part p j) n:=by
 intro i _
 simpa [part,add_assoc] using h (j+i)
def step_incr {x y:Site} (h:Step x y):x≤y∧y≤x+(1,1)∧
  y.1+y.2=x.1+x.2+1:=by
 rcases h with rfl|rfl<;>simp[Prod.le_def]<;>omega
def L168 {q:ℕ→ Site} {n:ℕ} (h:valid q n) {i:ℕ} (hi:i≤n):
  q 0≤q i∧q i≤q 0+((i:ℤ),(i:ℤ))∧
   (q i).1+(q i).2=(q 0).1+(q 0).2+i:=by
 induction i with
 | zero=>simp[Prod.le_def]
 | succ i ih=>
  obtain ⟨hl,hu,he⟩:=ih (by omega)
  obtain ⟨hl',hu',he'⟩:=step_incr (h i hi)
  refine ⟨hl.trans hl',hu'.trans ?_,by omega⟩
  simp only[Prod.le_def,Prod.fst_add,Prod.snd_add] at hu ⊢
  omega
def L167 {q:ℕ→ Site} {n:ℕ} (h:valid q n) {i:ℕ} (hi:i≤n):q i≤q n:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hi
 have h':valid (fun k=>q (i+k)) j:=
  fun k hk=>by simpa [add_assoc] using h (i+k) (by omega)
 simpa using (L168 h' le_rfl).1
def L24 {z:Site} {p:ℤ→ Site} (hp:center z p)
  {K:ℕ} {j:ℤ} (hl:-(K:ℤ)≤j) (hr:j≤K):p j∈square z K:=by
 rw[square,Finset.mem_Icc]
 by_cases hj:0≤j
 ·have h:=L168 (valid_part hp.2.2 0 j.toNat) le_rfl
  simp only[part,Int.toNat_of_nonneg hj,Nat.cast_zero,zero_add,hp.1,
   Prod.le_def,Prod.fst_add,Prod.snd_add] at h
  simp only[Prod.le_def,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  omega
 ·have h:=L168 (valid_part hp.2.2 j (-j).toNat) le_rfl
  rw[show part p j (-j).toNat=z by simp[part,Int.toNat_of_nonneg (by omega:0≤-j),hp.1]] at h
  simp only[part,Int.toNat_of_nonneg (by omega:0≤-j),Nat.cast_zero,add_zero,
   Prod.le_def,Prod.fst_add,Prod.snd_add] at h
  simp only[Prod.le_def,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  omega
def contained {p:ℤ→ Site} {z:Site} (hp:center z p)
  {K:ℕ} {j:ℤ} {n:ℕ} (hl:-(K:ℤ)≤j) (hr:j+(n:ℤ)≤K)
  {q:ℕ→ Site} (h0:q 0=p j) (hn:q n=p (j+n)) (hq:valid q n):
  ∀i≤n,q i∈square z K:=by
 have h1:=Finset.mem_Icc.mp (L24 hp hl (by omega))
 have h2:=Finset.mem_Icc.mp (L24 hp (by omega) hr)
 intro i hi
 have ha:=(L168 hq hi).1
 have hb:=L167 hq hi
 rw[h0] at ha
 rw[hn] at hb
 exact Finset.mem_Icc.mpr ⟨h1.1.trans ha,hb.trans h2.2⟩
def path_sq_le {q:ℕ→ Site} {n:ℕ} (h:valid q n)
  {S:Finset Site} (hq:∀i≤n,q i∈S) (w u:Field):
  (weightSum w q n-weightSum u q n)^2≤((n:ℝ)+1)*distSq S w u:=by
 let R:=ZH (n+1)
 have hi:Set.InjOn q (R:Set ℕ):=by
  intro i hi j hj he
  have ha:=(L168 h (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.2
  have hb:=(L168 h (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2.2
  rw[he] at ha
  omega
 have hs:R.image q⊆S:=by
  intro z hz
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
  exact hq _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
 have hsub:∑ i∈R,(w (q i)-u (q i))^2≤distSq S w u:=by
  unfold distSq
  rw[←Finset.sum_image (f:=fun z=>(w z-u z)^2) hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>sq_nonneg _)
 unfold weightSum
 rw[←Finset.sum_sub_distrib]
 have hl:=sq_sum_le_card_mul_sum_sq (s:=R) (f:=fun i=>w (q i)-u (q i))
 rw[show R.card=n+1 from Finset.card_range _,Nat.cast_add,Nat.cast_one] at hl
 exact hl.trans (ZC hsub (by positivity))
def L106 {w u:Field} {S:Finset Site} {L:ℝ} (hL:0 < L)
  (hd:L*distSq S w u < 4) {n:ℕ} {p q:ℕ→ Site}
  (hp:valid p n) (hq:valid q n) (sp:∀i≤n,p i∈S) (sq:∀i≤n,q i∈S)
  (hm:weightSum u q n≤weightSum u p n):
  L*(max (weightSum w q n-weightSum w p n) 0)^2≤16*((n:ℝ)+1):=by
 have hh:=scalar_dip (x:=weightSum w q n-weightSum w p n)
  (a:=weightSum w q n-weightSum u q n) (b:=-(weightSum w p n-weightSum u p n))
  (by linarith only[hm])
 rw[neg_sq] at hh
 have hu:(max (weightSum w q n-weightSum w p n) 0)^2≤
   4*(((n:ℝ)+1)*distSq S w u):=by
  linarith only[hh,path_sq_le hp sp w u,path_sq_le hq sq w u]
 linarith only[ZC hu hL.le,
  ZC hd.le (by positivity:0≤(n:ℝ)+1)]
end DL
namespace DL
def L161 {K:ℕ} {L:ℝ} (hL:0 < L) (z:Site):
  thick (square z K) {u | planarTurn z u} L⊆nearTurn z K L:=by
 rintro w ⟨u,⟨p,hp,i,hz,ht⟩,hd⟩
 let r:=fun j:ℤ=>p (i+j)
 have h:center z r:=by
  refine ⟨by simpa [r] using hz,by simpa [r,sub_eq_add_neg] using ht,?_⟩
  intro j
  simpa [r,add_assoc] using hp.1 (i+j)
 refine ⟨r,h,?_⟩
 intro j n hl hr q h0 hn hq
 have hpart:=valid_part h.2.2 j n
 have hin:=contained h hl hr (q:=part r j) (by simp[part]) rfl hpart
 refine L106 hL hd hpart hq hin (contained h hl hr h0 hn hq) ?_
 have hh:=hp.2.2.2 (i+j) n q h0 (by simpa [r,add_assoc] using hn) hq
 simpa [weightSum,part,r,add_assoc] using hh
def shiftField (z:Site) (w:Field) (x:Site):=w (x+z)
def L144 (z:Site):ZE (shiftField z) staticLaw staticLaw:=
 ⟨by unfold shiftField;fun_prop,
  ZQ (f:=fun x=>x+z) (fun _ _ h=>add_right_cancel h)⟩
def shift_step {x y:Site} (h:Step x y) (z:Site):Step (x+z) (y+z):=by
 rcases h with h|h
 ·left;rw[h];abel
 ·right;rw[h];abel
def shift_near {z:Site} {K:ℕ} {L:ℝ} {w:Field} (h:w∈nearTurn z K L):
  shiftField z w∈nearTurn 0 K L:=by
 obtain ⟨p,⟨h0,ht,hs⟩,hm⟩:=h
 let p':=fun j=>p j-z
 have hc:center 0 p':=by
  refine ⟨by simp[p',h0],by simpa [p',sub_sub_sub_cancel_right] using ht,?_⟩
  intro j
  simpa [p',sub_eq_add_neg] using shift_step (hs j) (-z)
 refine ⟨p',hc,?_⟩
 intro j n hl hr q hq he hstep
 have ha:=hm j n hl hr (fun k=>q k+z) (by simp[hq,p']) (by simp[he,p'])
  (fun k hk=>shift_step (hstep k hk) z)
 simpa [weightSum,part,shiftField,p'] using ha
def L105 (z:Site) (K:ℕ) (L:ℝ):
  staticLaw (nearTurn z K L)≤ staticLaw (nearTurn 0 K L):=by
 let A:=nearTurn 0 K L
 refine (measure_mono (t:=shiftField z ⁻¹' toMeasurable staticLaw A)
  (fun _ hw=>subset_toMeasurable _ _ (shift_near hw))).trans_eq ?_
 rw[(L144 z).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
  measure_toMeasurable]
def L149 {a b L:ℝ} (hab:a < b) (hL:0 < L) (K:ℕ) (z:Site):
  law {ω | ∃t∈Ico a b,planarTurn z (weights ω t)}≤
   ZG (16+6144*L*(b-a))*staticLaw (nearTurn 0 K L):=by
 have h:=thick_hit (S:=square z K) (E:={u | planarTurn z u}) hL hab
 exact h.trans (mul_le_mul' le_rfl
  ((measure_mono (L161 hL z)).trans (L105 _ _ _)))
end DL
namespace DL
def all_closed {X:Type*} [TopologicalSpace X] {ι:Sort*} {P:X→ι→ Prop}
  (h:∀i,IsClosed {x | P x i}):IsClosed {x | ∀i,P x i}:=by
 rw[Set.ofPred_forall]
 exact isClosed_iInter h
def imp_closed {X:Type*} [TopologicalSpace X] {P Q:X→ Prop}
  (hp:IsOpen {x | P x}) (hq:IsClosed {x | Q x}):IsClosed {x | P x→ Q x}:=by
 have he:{x | P x→ Q x}={x | P x}ᶜ∪{x | Q x}:=by
  ext x;simp[imp_iff_not_or]
 rw[he]
 exact hp.isClosed_compl.union hq
def L16 (z:Site):IsCompact {p | center z p}:=by
 let A:=fun j:ℤ=>(square z j.natAbs:Set Site)
 have ha:IsCompact (Set.pi univ A):=
  isCompact_univ_pi fun j=>(square z j.natAbs).finite_toSet.isCompact
 refine ha.of_isClosed_subset ?_ ?_
 ·unfold center directed
  rw[Set.ofPred_and,Set.ofPred_and]
  refine (isClosed_eq (continuous_apply _) continuous_const).inter
   ((isClosed_eq (show Continuous (fun p:ℤ→ Site=>p 1-p (-1)) by fun_prop) continuous_const).inter ?_)
  apply all_closed
  intro j
  exact (isClosed_discrete (s:={x:Site×Site | Step x.1 x.2})).preimage
   (show Continuous (fun p:ℤ→ Site=>(p j,p (j+1))) by fun_prop)
 ·intro p hp j _
  exact L24 hp (by omega) (by omega)
abbrev Paths (z:Site):={p:ℤ→ Site // center z p}
def allowed (z:Site) (K:ℕ) (L:ℝ):Set (Field×Paths z):=
 {x | ∀j:ℤ,∀n:ℕ,-(K:ℤ)≤j→ j+(n:ℤ)≤K→
  nearSegment x.1 L x.2.val j n}
def L1 (z:Site) (K:ℕ) (L:ℝ):IsClosed (allowed z K L):=by
 have hw:Continuous (fun x:Field×Site=>x.1 x.2):=
  continuous_prod_of_discrete_right.mpr fun i=>continuous_apply i
 have hc:∀j:ℤ,Continuous (fun x:Field×Paths z=>x.2.val j):=
  fun j=>(continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
 unfold allowed
 apply all_closed
 intro j
 apply all_closed
 intro n
 apply all_closed
 intro _
 apply all_closed
 intro _
 unfold nearSegment
 apply all_closed
 intro q
 apply imp_closed
 ·exact (isOpen_discrete (s:={v:Site | q 0=v})).preimage (hc j)
 apply imp_closed
 ·exact (isOpen_discrete (s:={v:Site | q n=v})).preimage (hc (j+n))
 apply all_closed
 intro _
 have hq:Continuous (fun x:Field×Paths z=>weightSum x.1 q n):=by
  unfold weightSum;fun_prop
 have hp:Continuous (fun x:Field×Paths z=>weightSum x.1 (part x.2.val j) n):=by
  unfold weightSum
  exact continuous_finsetSum _ fun k _=>hw.comp (continuous_fst.prodMk (hc (j+k)))
 exact isClosed_le (continuous_const.mul (((hq.sub hp).max continuous_const).pow 2)) continuous_const
def near_closed (z:Site) (K:ℕ) (L:ℝ):IsClosed (nearTurn z K L):=by
 have:CompactSpace (Paths z):=isCompact_iff_compactSpace.mp (L16 z)
 have he:nearTurn z K L=Prod.fst '' allowed z K L:=by
  ext w
  constructor
  ·rintro ⟨p,hp,h⟩
   exact ⟨(w,⟨p,hp⟩),h,rfl⟩
  ·rintro ⟨⟨w,⟨p,hp⟩⟩,h,rfl⟩
   exact ⟨p,hp,h⟩
 rw[he]
 exact isClosedMap_fst_of_compactSpace _ (L1 _ _ _)
def L2 (z:Site) (L:ℝ):Antitone (fun K=>allowed z K L):=by
 intro m n h x hx j l hl hr
 exact hx j l (by omega) (by omega)
def near_mono (z:Site) (L:ℝ):Antitone (fun K=>nearTurn z K L):=by
 rintro m n h w ⟨p,hp,hs⟩
 exact ⟨p,hp,fun j l hl hr=>hs j l (by omega) (by omega)⟩
def L103 (z:Site) (L:ℝ):Set Field:=
 {w | ∃p,center z p∧∀j n,nearSegment w L p j n}
def L104 (z:Site) (L:ℝ):L103 z L=⋂ K,nearTurn z K L:=by
 ext w
 rw[mem_iInter]
 constructor
 ·rintro ⟨p,hp,h⟩ K
  exact ⟨p,hp,fun j n _ _=>h j n⟩
 ·intro h
  have:CompactSpace (Paths z):=isCompact_iff_compactSpace.mp (L16 z)
  let T:=fun K=>(fun p:Paths z=>(w,p)) ⁻¹' allowed z K L
  have hc:∀K,IsClosed (T K):=fun K=>(L1 z K L).preimage
   (continuous_const.prodMk continuous_id)
  have hn:∀K,(T K).Nonempty:=by
   intro K
   obtain ⟨p,hp,hs⟩:=h K
   exact ⟨⟨p,hp⟩,hs⟩
  obtain ⟨p,hp⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
   (fun K=>preimage_mono (L2 z L (Nat.le_succ K))) hn (hc 0).isCompact hc
  refine ⟨p.val,p.property,fun j n=>?_⟩
  have hh:(w,p)∈allowed z (j.natAbs+n) L:=mem_iInter.mp hp _
  exact hh j n (by omega) (by omega)
end DL
namespace DL
def L148 {a b L:ℝ} (hab:a < b) (hL:0 < L) (z:Site):
  law {ω | ∃t∈Ico a b,planarTurn z (weights ω t)}≤
   ZG (16+6144*L*(b-a))*staticLaw (L103 0 L):=by
 rw[L104]
 have ht:=tendsto_measure_iInter_atTop (μ:=staticLaw)
  (fun K=>(near_closed 0 K L).measurableSet.nullMeasurableSet) (near_mono 0 L)
  ⟨0,measure_ne_top _ _⟩
 exact ge_of_tendsto (ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top))
  (Eventually.of_forall fun K=>L149 hab hL K z)
end DL
namespace DL
open ProbabilityTheory
def approximate:=L103
def L73 {a b L:ℝ} (hab:a < b) (hL:0 < L) (z:Site):
  law {ω | ∃t∈Ico a b,planarTurn z (weights ω t)}≤
   ZG (16+6144*L*(b-a))*staticLaw (approximate 0 L):=
 L148 hab hL z
def staticDecay (P:ℝ→ℝ≥0∞):Prop:=
 ∀s:ℝ≥0,0 < s→∃φ:ℕ→ℕ,Tendsto φ atTop atTop∧
  Tendsto (fun k:ℕ=>(2:ℝ≥0∞)^(φ k)*
   (P ((2:ℝ)^(φ k))*
    (((2:ℝ≥0∞)⁻¹)^(φ k))^(s:ℝ))) atTop (𝓝 0)
def L72 (P:ℝ→ℝ≥0∞):=
 ∀{a b L:ℝ},a < b→0 < L→∀z:Site,
  law {ω | ∃t∈Ico a b,planarTurn z (weights ω t)}≤
   ZG (16+6144*L*(b-a))*P L
def L3:=staticDecay (fun L=>staticLaw (approximate 0 L))
def L117 {P:ℝ→ℝ≥0∞} (h:staticDecay P) (hi:L72 P) (z:Site) (m:ℤ):
  ∀ᵐ ω ∂law,dimH (times (planarTurn z) ω∩Ico (m:ℝ) (m+1:ℝ))=0:=by
 apply L23
 intro s hs
 let A:=fun k (i:Fin (2^k))=>
  {ω | ∃t∈window m k i,planarTurn z (weights ω t)}
 let C:=ZG 6160
 let p:=fun k:ℕ=>P ((2:ℝ)^k)
 have hA:∀k i,law (A k i)≤C*p k:=by
  intro k i
  let a:=(m:ℝ)+i.val/(2:ℝ)^k
  let b:=(m:ℝ)+(i.val+1:ℝ)/(2:ℝ)^k
  have hw:b-a=1/(2:ℝ)^k:=by dsimp[a,b];ring
  have hab:a < b:=sub_pos.mp (by rw[hw];positivity)
  have hb:=hi hab (L:=(2:ℝ)^k) (by positivity) z
  rw[show 16+6144*(2:ℝ)^k*(b-a)=6160 by rw[hw];field_simp;ring] at hb
  exact hb
 obtain ⟨φ,hφ,hlim⟩:=h s hs
 refine L18 (m:=m) (fun _=>inter_subset_right) hs A
  (fun _ t ht _ _ hi=>⟨t,hi,ht.1⟩) φ hφ ?_
 have ht:=ENNReal.Tendsto.const_mul (a:=C) hlim (Or.inr ENNReal.ofReal_ne_top)
 rw[mul_zero] at ht
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _=>bot_le) ?_
 intro x
 let k:=φ x
 calc
  _≤∑ _i:Fin (2^k),(C*p k)*(((2:ℝ≥0∞)⁻¹)^k)^(s:ℝ):=
   Finset.sum_le_sum fun i _=>mul_le_mul' (hA k i) le_rfl
  _=C*((2:ℝ≥0∞)^k*(p k*(((2:ℝ≥0∞)⁻¹)^k)^(s:ℝ))):=by
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
   ac_rfl
def of_decay {P:ℝ→ℝ≥0∞} (bound:staticDecay P) (hi:L72 P):
  type_of% @OMA.S_arxiv_2504_12293.main:=by
 filter_upwards [ae_all_iff.mpr fun z=>ae_all_iff.mpr (L117 bound hi z)] with ω hω
 have he:exceptionalTimes ω⊆⋃ z,⋃ m:ℤ,times (planarTurn z) ω∩Ico (m:ℝ) (m+1:ℝ):=by
  rintro t ⟨p,hp⟩
  obtain ⟨j,hj⟩:=turn_exists hp
  exact mem_iUnion.mpr ⟨p j,mem_iUnion.mpr ⟨⌊t⌋,⟨p,hp,j,rfl,hj⟩,
   Int.floor_le _,Int.lt_floor_add_one _⟩⟩
 exact le_antisymm ((dimH_mono he).trans (by simp[dimH_iUnion,hω])) bot_le
def L108 (bound:L3):
  type_of% @OMA.S_arxiv_2504_12293.main:=
 of_decay (P:=fun L=>staticLaw (approximate 0 L)) bound L73
end DL
end RunOne
section RunTwo
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
namespace DL
noncomputable def st (a:ℕ→ℝ) (J0:ℝ) (w:ℕ→ℝ):ℕ→ℝ
 | 0=>J0
 | i+1=>w i+max (st a J0 w i-a i) 0
noncomputable def out (a:ℕ→ℝ) (J0:ℝ) (w:ℕ→ℝ) (i:ℕ):ℝ:=w i+max (a i-st a J0 w i) 0
noncomputable def du (a:ℕ→ℝ) (J0:ℝ) (w:ℕ→ℝ) (i:ℕ):ℝ:=min (a i) (st a J0 w i)
noncomputable def rows (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ):ℕ→ℕ→ℝ
 | 0=>a
 | j+1=>out (rows a b ω j) (b j) (ω j)
noncomputable def cols (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (i j:ℕ):ℝ:=st (rows a b ω j) (b j) (ω j) i
noncomputable def pot (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (i j:ℕ):ℝ:=∑ k∈ZH j,b k+∑ k∈ZH i,rows a b ω j k
def swap_step (a b w A B C D F:ℝ) (h1:D≤A) (h2:A+C=D+F) (h3:C≤B)
  (h4:C=B∨D=A):
  (min b B+max (D-a) 0≤b+max (A-a) 0)∧
  ((b+max (A-a) 0)+(w+max (C-(b+max (a-A) 0)) 0)=
   (min b B+max (D-a) 0)+((w+max (b-B) 0)+max (F-(min b B+max (a-D) 0)) 0))∧
  (w+max (C-(b+max (a-A) 0)) 0≤w+max (B-b) 0)∧
  (w+max (C-(b+max (a-A) 0)) 0=w+max (B-b) 0∨
   min b B+max (D-a) 0=b+max (A-a) 0)∧
  (w+max ((b+max (a-A) 0)-C) 0=
   (w+max (b-B) 0)+max ((min b B+max (a-D) 0)-F) 0):=by
 have hF:F=A+C-D:=by linarith
 subst hF
 rcases le_total b B with hb | hb<;>rcases le_total a A with ha | ha<;>
  rcases le_total a D with hd | hd<;>
  simp only[min_eq_left hb,min_eq_right hb,max_eq_left (sub_nonneg.2 hb),
   max_eq_right (sub_nonpos.2 hb),max_eq_left (sub_nonneg.2 ha),
   max_eq_right (sub_nonpos.2 ha),max_eq_left (sub_nonneg.2 hd),
   max_eq_right (sub_nonpos.2 hd)]<;>
  rcases h4 with h4 | h4<;>subst h4<;>grind
def swap_inv (a b w:ℕ→ℝ) {G P Q:ℝ} (hQP:Q≤P) (i:ℕ):
  st a G (du b P w) i≤ st a G b i∧
  st a G b i+st (out a G b) Q w i=
   st a G (du b P w) i+st (out a G (du b P w)) Q (out b P w) i∧
  st (out a G b) Q w i≤ st b P w i∧
  (st (out a G b) Q w i=st b P w i∨st a G (du b P w) i=st a G b i):=by
 induction i with
 | zero=>simp[st,hQP]
 | succ i ih=>
  obtain ⟨h1,h2,h3,h4⟩:=ih
  have h:=swap_step (a i) (b i) (w i) _ _ _ _ _ h1 h2 h3 h4
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
def swap (a b w:ℕ→ℝ) {G P Q:ℝ} (hQP:Q≤P) (i:ℕ):
  out (out a G b) Q w i=out (out a G (du b P w)) Q (out b P w) i:=by
 obtain ⟨h1,h2,h3,h4⟩:=swap_inv a b w (G:=G) hQP i
 exact (swap_step (a i) (b i) (w i) _ _ _ _ _ h1 h2 h3 h4).2.2.2.2
def lev (G:ℝ) (q:ℕ→ℝ):ℕ→ℝ
 | 0=>G
 | j+1=>q j
def plus_rows (a b p q:ℕ→ℝ) (G:ℝ) (ω:ℕ→ℕ→ℝ) (hqp:∀j,q j≤p j) (j:ℕ):
  rows (out a G b) q ω j=
   out (rows a (lev G q) (fun j=>du (rows b p ω j) (p j) (ω j)) j) (lev G q j)
    (rows b p ω j):=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  funext i
  show out (rows (out a G b) q ω j) (q j) (ω j) i=_
  rw[ih,swap _ _ _ (hqp j)]
  rfl
noncomputable def cell (x:ℝ×ℝ×ℝ):ℝ×ℝ×ℝ:=
 (x.2.2+max (x.1-x.2.1) 0,x.2.2+max (x.2.1-x.1) 0,min x.1 x.2.1)
def L81:Measurable cell:=by unfold cell;fun_prop
def shear_mp {β:Type*} [MeasurableSpace β] (μ:Measure β) [SFinite μ] {h:β→ℝ}
  (hh:Measurable h):
  ZE (fun x:ℝ×β=>(x.1+h x.2,x.2))
   ((volume:Measure ℝ).prod μ) ((volume:Measure ℝ).prod μ):=by
 have h1:ZE (fun x:β×ℝ=>(x.1,x.2+h x.1))
   (μ.prod (volume:Measure ℝ)) (μ.prod volume):=
  (MeasurePreserving.id μ).skew_product (g:=fun b t=>t+h b) (by unfold Function.uncurry;fun_prop)
   (ae_of_all _ fun b=>(measurePreserving_add_right volume (h b)).map_eq)
 exact Measure.measurePreserving_swap.comp (h1.comp Measure.measurePreserving_swap)
def cell_vol:ZE cell
  ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod (volume:Measure ℝ)))
  ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod (volume:Measure ℝ))):=by
 have h1:=shear_mp ((volume:Measure ℝ).prod (volume:Measure ℝ)) (h:=fun y=>- y.1)
  (by fun_prop)
 have h3:=shear_mp ((volume:Measure ℝ).prod (volume:Measure ℝ)) (h:=fun y=>y.1)
  (by fun_prop)
 have h2:ZE
   (fun x:ℝ×ℝ×ℝ=>(x.1,(x.2.2+max (-x.1) 0,x.2.1+min x.1 0)))
   ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod (volume:Measure ℝ)))
   ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod (volume:Measure ℝ))):=by
  refine (MeasurePreserving.id (volume:Measure ℝ)).skew_product
   (g:=fun (d:ℝ) (y:ℝ×ℝ)=>(y.2+max (-d) 0,y.1+min d 0))
   (by unfold Function.uncurry;fun_prop) (ae_of_all _ fun d=>?_)
  exact (((measurePreserving_add_right volume (max (-d) 0)).prod
   (measurePreserving_add_right volume (min d 0))).comp Measure.measurePreserving_swap).map_eq
 convert h3.comp (h2.comp h1) using 1
 funext ⟨I,J,w⟩
 simp only[cell,Function.comp,Prod.mk.injEq]
 rcases le_total I J with h | h
 ·refine ⟨?_,?_,?_⟩<;>simp[h,←sub_eq_add_neg]<;>ring
 ·refine ⟨?_,?_,?_⟩<;>simp[h,←sub_eq_add_neg]<;>ring
def L15 {p q:ℝ} (hp:0 < p) (hq:0 < q) (x:ℝ×ℝ×ℝ):
  exponentialPDF p (cell x).1*
    (exponentialPDF q (cell x).2.1*exponentialPDF (p+q) (cell x).2.2)=
   exponentialPDF p x.1*(exponentialPDF q x.2.1*exponentialPDF (p+q) x.2.2):=by
 obtain ⟨I,J,w⟩:=x
 simp only[cell]
 by_cases h:0≤I∧0≤J∧0≤w
 ·obtain ⟨hI,hJ,hw⟩:=h
  have h1:0≤w+max (I-J) 0:=by positivity
  have h2:0≤w+max (J-I) 0:=by positivity
  have h3:0≤ min I J:=le_min hI hJ
  rw[exponentialPDF_of_nonneg hI,exponentialPDF_of_nonneg hJ,exponentialPDF_of_nonneg hw,
   exponentialPDF_of_nonneg h1,exponentialPDF_of_nonneg h2,exponentialPDF_of_nonneg h3,
   ←ZS (by positivity),←ZS (by positivity),
   ←ZS (by positivity),←ZS (by positivity)]
  congr 1
  have e:∀x y z:ℝ,p*ZI (-(p*x))*(q*ZI (-(q*y))*
    ((p+q)*ZI (-((p+q)*z))))=
    p*q*(p+q)*ZI (-(p*x+q*y+(p+q)*z)):=by
   intro x y z
   rw[show -(p*x+q*y+(p+q)*z)=-(p*x)+(-(q*y)+-((p+q)*z)) by ring,
    Real.exp_add,Real.exp_add]
   ring
  rw[e,e]
  congr 3
  rcases le_total I J with h | h
  ·simp[h];ring
  ·simp[h];ring
 ·have hr:exponentialPDF p I*(exponentialPDF q J*exponentialPDF (p+q) w)=0:=by
   by_contra hne
   apply h
   refine ⟨?_,?_,?_⟩<;>by_contra hlt<;>apply hne<;>
    simp[exponentialPDF_of_neg (not_le.1 hlt)]
  rw[hr]
  by_contra hne
  have key:0≤w+max (I-J) 0∧0≤w+max (J-I) 0∧0≤ min I J:=by
   refine ⟨?_,?_,?_⟩<;>by_contra hlt<;>apply hne<;>
    simp only[exponentialPDF_of_neg (not_le.1 hlt),zero_mul,mul_zero]
  obtain ⟨h1,h2,h3⟩:=key
  apply h
  have hI:=h3.trans (min_le_left _ _)
  have hJ:=h3.trans (min_le_right _ _)
  refine ⟨hI,hJ,?_⟩
  rcases le_total I J with h' | h'
  ·simpa [h'] using h1
  ·simpa [h'] using h2
def L102 {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α→α}
  (hf:ZE f μ μ) {g:α→ℝ≥0∞} (hg:Measurable g) (hgf:∀x,g (f x)=g x):
  ZE f (μ.withDensity g) (μ.withDensity g):=by
 refine ⟨hf.measurable,?_⟩
 ext s hs
 rw[Measure.map_apply hf.measurable hs,withDensity_apply _ (hf.measurable hs),
  withDensity_apply _ hs,←hf.setLIntegral_comp_preimage hs hg]
 simp only[hgf]
def cell_mp {p q:ℝ} (hp:0 < p) (hq:0 < q):
  ZE cell
   ((ZB p).prod ((ZB q).prod (ZB (p+q))))
   ((ZB p).prod ((ZB q).prod (ZB (p+q)))):=by
 have hm:∀r:ℝ,Measurable (exponentialPDF r):=fun r=>
  (measurable_exponentialPDFReal r).ennreal_ofReal
 have e:∀r:ℝ,ZB r=(volume:Measure ℝ).withDensity (exponentialPDF r):=
  fun r=>rfl
 rw[e,e,e,prod_withDensity (hm q) (hm (p+q)),
  prod_withDensity (g:=fun z:ℝ×ℝ=>exponentialPDF q z.1*exponentialPDF (p+q) z.2)
   (hm p) (((hm q).comp measurable_fst).mul ((hm (p+q)).comp measurable_snd))]
 refine L102 cell_vol ?_ (L15 hp hq)
 exact ((hm p).comp measurable_fst).mul ((((hm q).comp measurable_fst).mul
  ((hm (p+q)).comp measurable_snd)).comp measurable_snd)
def resample_mp {ι:Type*} [DecidableEq ι] (μ:ι→ Measure ℝ) [∀i,ZN (μ i)]
  (i:ι):
  ZE (fun x:ℝ×(ι→ℝ)=>Function.update x.2 i x.1)
   ((μ i).prod (ZF μ)) (ZF μ):=by
 have hm:Measurable (fun x:ℝ×(ι→ℝ)=>Function.update x.2 i x.1):=by
  refine measurable_pi_lambda _ fun j=>?_
  by_cases h:j=i
  ·subst h;simpa using measurable_fst
  ·simp only[Function.update_of_ne h];fun_prop
 refine ⟨hm,Measure.eq_infinitePi _ fun s t ht=>?_⟩
 rw[Measure.map_apply hm (.pi s.countable_toSet fun j _=>ht j)]
 by_cases hi:i∈s
 ·have e:(fun x:ℝ×(ι→ℝ)=>Function.update x.2 i x.1) ⁻¹' (Set.pi s t)=
    t i×ˢ (Set.pi (s.erase i:Finset ι) t):=by
   ext ⟨u,x⟩
   simp only[mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,Finset.mem_erase]
   constructor
   ·intro h
    exact ⟨by simpa using h i hi,fun j hj=>by simpa [hj.1] using h j hj.2⟩
   ·rintro ⟨h1,h2⟩ j hj
    by_cases h:j=i
    ·subst h;simpa using h1
    ·simpa [h] using h2 j ⟨h,hj⟩
  rw[e,Measure.prod_prod,Measure.infinitePi_pi _ (fun j _=>ht j),
   Finset.mul_prod_erase s (fun j=>μ j (t j)) hi]
 ·have e:(fun x:ℝ×(ι→ℝ)=>Function.update x.2 i x.1) ⁻¹' (Set.pi s t)=
    univ×ˢ (Set.pi s t):=by
   ext ⟨u,x⟩
   simp only[mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,mem_univ,true_and]
   refine forall₂_congr fun j hj=>?_
   have h:j≠i:=fun h=>hi (h ▸ hj)
   simp[h]
  rw[e,Measure.prod_prod,Measure.infinitePi_pi _ (fun j _=>ht j),measure_univ,one_mul]
def L101 {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {m:Measure α}
  {Z:Measure β} [SFinite m] [SFinite Z] {U:α×β→β} (hU:ZE U (m.prod Z) Z)
  {c:α→α} (hc:ZE c m m) {Φ:β→β} (hΦ:Measurable Φ)
  (h:∀x,Φ (U x)=U (c x.1,x.2)):ZE Φ Z Z:=by
 refine ⟨hΦ,?_⟩
 have h1:(m.prod Z).map (Φ ∘ U)=Z.map Φ:=by
  rw[←Measure.map_map hΦ hU.measurable,hU.map_eq]
 have h2:=hU.comp (hc.prod (MeasurePreserving.id Z))
 rw[←h1,show Φ ∘ U=U ∘ Prod.map c id from funext h]
 exact h2.map_eq
def rearr {α β γ δ:Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] (μ:Measure α) (ν:Measure β) (ρ:Measure γ) (σ:Measure δ)
  [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ]:
  ZE (fun x:(α×β)×(γ×δ)=>((x.1.1,x.2.1),(x.1.2,x.2.2)))
   ((μ.prod ν).prod (ρ.prod σ)) ((μ.prod ρ).prod (ν.prod σ)):=by
 have h1:=measurePreserving_prodAssoc μ ν (ρ.prod σ)
 have h2:=(MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc ν ρ σ).symm)
 have h3:=(MeasurePreserving.id μ).prod
  ((Measure.measurePreserving_swap (μ:=ν) (ν:=ρ)).prod (MeasurePreserving.id σ))
 have h4:=(MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ ν σ)
 have h5:=(measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm
 exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
abbrev Fld:Type:=(ℕ→ℝ)×(ℕ→ℝ)×(ℕ×ℕ→ℝ)
noncomputable def fieldLaw (p q r:ℝ):Measure Fld:=
 (ZF fun _:ℕ=>ZB p).prod
  ((ZF fun _:ℕ=>ZB q).prod
   (ZF fun _:ℕ×ℕ=>ZB r))
def L47 {p q r:ℝ} (hp:0 < p) (hq:0 < q) (hr:0 < r):
  ZN (fieldLaw p q r):=by
 have:=ZA hp
 have:=ZA hq
 have:=ZA hr
 unfold fieldLaw
 infer_instance
def putCell (j i:ℕ) (c:ℝ×ℝ×ℝ) (x:Fld):Fld:=
 (Function.update x.1 i c.1,Function.update x.2.1 j c.2.1,Function.update x.2.2 (j,i) c.2.2)
noncomputable def cellAt2 (j i:ℕ) (x:Fld):Fld:=
 putCell j i (cell (x.1 i,x.2.1 j,x.2.2 (j,i))) x
def putCell_mp {p q r:ℝ} (hp:0 < p) (hq:0 < q) (hr:0 < r) (j i:ℕ):
  ZE (fun x:(ℝ×ℝ×ℝ)×Fld=>putCell j i x.1 x.2)
   (((ZB p).prod ((ZB q).prod (ZB r))).prod (fieldLaw p q r))
   (fieldLaw p q r):=by
 have:=ZA hp
 have:=ZA hq
 have:=ZA hr
 have u1:=resample_mp (fun _:ℕ=>ZB p) i
 have u2:=resample_mp (fun _:ℕ=>ZB q) j
 have u3:=resample_mp (fun _:ℕ×ℕ=>ZB r) (j,i)
 have r2:=rearr (ZB q) (ZB r) (ZF fun _:ℕ=>ZB q)
  (ZF fun _:ℕ×ℕ=>ZB r)
 have r1:=rearr (ZB p) ((ZB q).prod (ZB r))
  (ZF fun _:ℕ=>ZB p)
  ((ZF fun _:ℕ=>ZB q).prod
   (ZF fun _:ℕ×ℕ=>ZB r))
 exact (u1.prod ((u2.prod u3).comp r2)).comp r1
def cellAt_mp {p q:ℝ} (hp:0 < p) (hq:0 < q) (j i:ℕ):
  ZE (cellAt2 j i) (fieldLaw p q (p+q)) (fieldLaw p q (p+q)):=by
 have hr:=add_pos hp hq
 have:=ZA hp
 have:=ZA hq
 have:=ZA hr
 have:=L47 hp hq hr
 have hU:=putCell_mp hp hq hr j i
 refine L101 hU (cell_mp hp hq) ?_ ?_
 ·have h1:Measurable (fun x:Fld=>(cell (x.1 i,x.2.1 j,x.2.2 (j,i)),x)):=
   (L81.comp (by fun_prop)).prodMk measurable_id
  exact hU.measurable.comp h1
 ·rintro ⟨⟨s,t,u⟩,⟨a,b,w⟩⟩
  simp[cellAt2,putCell]
noncomputable def grid (X j i:ℕ) (x:Fld):Fld:=
 (fun k=>if k < X then
   (if k < i then rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) (j+1) k
    else rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) j k) else x.1 k,
  fun l=>if l < j then cols x.1 x.2.1 (fun j i=>x.2.2 (j,i)) X l
   else if l=j then cols x.1 x.2.1 (fun j i=>x.2.2 (j,i)) i j else x.2.1 l,
  fun k=>if k.2 < X∧(k.1 < j∨(k.1=j∧k.2 < i)) then
   du (rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) k.1) (x.2.1 k.1) (fun i=>x.2.2 (k.1,i)) k.2
   else x.2.2 k)
def grid_zero (X:ℕ) (x:Fld):grid X 0 0 x=x:=by
 refine Prod.ext ?_ (Prod.ext ?_ ?_)
 ·funext k;simp[grid,rows]
 ·funext k
  by_cases h:k=0
  ·subst h;simp[grid,cols,st]
  ·simp[grid,h]
 ·funext k;simp[grid]
def grid_row (X j:ℕ) (x:Fld):grid X (j+1) 0 x=grid X j X x:=by
 refine Prod.ext ?_ (Prod.ext ?_ ?_)
 ·funext k
  by_cases h:k < X<;>simp[grid,h]
 ·funext l
  rcases lt_trichotomy l j with h | h | h
  ·simp only[grid,h,h.trans (Nat.lt_succ_self j),if_true]
  ·subst h;simp[grid]
  ·have h1:¬ l < j+1:=by omega
   have h2:¬ l < j:=by omega
   have h3:l≠j:=by omega
   by_cases h4:l=j+1
   ·subst h4;simp[grid,cols,st]
   ·simp only[grid,h1,h2,h3,h4,if_false]
 ·funext k
  have h:(k.2 < X∧(k.1 < j+1∨(k.1=j+1∧k.2 < 0)))↔
    (k.2 < X∧(k.1 < j∨(k.1=j∧k.2 < X))):=by omega
  simp only[grid,h]
def grid_cell {X i:ℕ} (hi:i < X) (j:ℕ) (x:Fld):
  grid X j (i+1) x=cellAt2 j i (grid X j i x):=by
 have e1:(grid X j i x).1 i=rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) j i:=by simp[grid,hi]
 have e2:(grid X j i x).2.1 j=cols x.1 x.2.1 (fun j i=>x.2.2 (j,i)) i j:=by simp[grid]
 have e3:(grid X j i x).2.2 (j,i)=x.2.2 (j,i):=by simp[grid]
 unfold cellAt2
 rw[e1,e2,e3]
 refine Prod.ext ?_ (Prod.ext ?_ ?_)
 ·funext k
  by_cases h:k=i
  ·subst h
   simp only[putCell,Function.update_self]
   simp only[grid,hi,if_true,Nat.lt_succ_self]
   rfl
  ·simp only[putCell,Function.update_of_ne h]
   have h1:k < i+1↔k < i:=by omega
   simp only[grid,h1]
 ·funext l
  by_cases h:l=j
  ·subst h
   simp only[putCell,Function.update_self]
   simp only[grid,lt_irrefl,if_false,if_true]
   rfl
  ·simp only[putCell,Function.update_of_ne h]
   simp only[grid,h,if_false]
 ·funext k
  by_cases h:k=(j,i)
  ·subst h
   simp only[putCell,Function.update_self]
   simp only[grid,hi,lt_irrefl,false_or,Nat.lt_succ_self,and_self,if_true]
   rfl
  ·simp only[putCell,Function.update_of_ne h]
   have h1:(k.2 < X∧(k.1 < j∨(k.1=j∧k.2 < i+1)))↔
     (k.2 < X∧(k.1 < j∨(k.1=j∧k.2 < i))):=by
    have h2:¬ (k.1=j∧k.2=i):=fun h3=>h (Prod.ext h3.1 h3.2)
    omega
   simp only[grid,h1]
def grid_mp {p q:ℝ} (hp:0 < p) (hq:0 < q) (X j:ℕ):
  ∀i≤X,ZE (grid X j i) (fieldLaw p q (p+q)) (fieldLaw p q (p+q)):=by
 have row:∀j,ZE (grid X j 0) (fieldLaw p q (p+q)) (fieldLaw p q (p+q))→
   ∀i≤X,ZE (grid X j i) (fieldLaw p q (p+q)) (fieldLaw p q (p+q)):=by
  intro j h0 i
  induction i with
  | zero=>exact fun _=>h0
  | succ i ih=>
   intro hi
   rw[show grid X j (i+1)=cellAt2 j i ∘ grid X j i from funext (grid_cell hi j)]
   exact (cellAt_mp hp hq j i).comp (ih (by omega))
 apply row
 induction j with
 | zero=>
  rw[show grid X 0 0=id from funext (grid_zero X)]
  exact MeasurePreserving.id _
 | succ j ih=>
  rw[show grid X (j+1) 0=grid X j X from funext (grid_row X j)]
  exact row j ih X le_rfl
noncomputable def burkeMap (X N:ℕ) (x:Fld):Fld:=
 (fun i=>if i < X then rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) N i else x.1 i,
  fun j=>if j < N then cols x.1 x.2.1 (fun j i=>x.2.2 (j,i)) X j else x.2.1 j,
  fun k=>if k.2 < X∧k.1 < N then
   du (rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) k.1) (x.2.1 k.1) (fun i=>x.2.2 (k.1,i)) k.2
   else x.2.2 k)
def burke {p q:ℝ} (hp:0 < p) (hq:0 < q) (X N:ℕ):
  ZE (burkeMap X N) (fieldLaw p q (p+q)) (fieldLaw p q (p+q)):=by
 have h:burkeMap X N=grid X N 0:=by
  funext x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  ·funext k;simp[burkeMap,grid]
  ·funext l
   by_cases h1:l < N
   ·simp[burkeMap,grid,h1]
   ·by_cases h2:l=N
    ·subst h2;simp[burkeMap,grid,cols,st]
    ·simp[burkeMap,grid,h1,h2]
  ·funext k;simp[burkeMap,grid]
 rw[h]
 exact grid_mp hp hq X N 0 (Nat.zero_le _)
def st_congr {a a' w w':ℕ→ℝ} {J:ℝ} {i:ℕ} (ha:∀k < i,a k=a' k)
  (hw:∀k < i,w k=w' k):st a J w i=st a' J w' i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>
  simp only[st]
  rw[ih (fun k hk=>ha k (by omega)) (fun k hk=>hw k (by omega)),ha i (by omega),
   hw i (by omega)]
def out_congr {a a' w w':ℕ→ℝ} {J:ℝ} {i:ℕ} (ha:∀k≤ i,a k=a' k)
  (hw:∀k≤ i,w k=w' k):out a J w i=out a' J w' i:=by
 simp only[out]
 rw[st_congr (fun k hk=>ha k hk.le) (fun k hk=>hw k hk.le),ha i le_rfl,hw i le_rfl]
def rows_congr {a a' b:ℕ→ℝ} {ω ω':ℕ→ℕ→ℝ} {X N:ℕ} (ha:∀i < X,a i=a' i)
  (hω:∀j < N,∀i < X,ω j i=ω' j i):∀i < X,rows a b ω N i=rows a' b ω' N i:=by
 induction N with
 | zero=>exact ha
 | succ N ih=>
  intro i hi
  exact out_congr (fun k hk=>ih (fun j hj=>hω j (by omega)) k (by omega))
   (fun k hk=>hω N (by omega) k (by omega))
def L96 {α:Type*} [MeasurableSpace α] {a w:α→ℕ→ℝ} {J:α→ℝ}
  (ha:∀i,Measurable fun x=>a x i) (hJ:Measurable J)
  (hw:∀i,Measurable fun x=>w x i) (i:ℕ):Measurable fun x=>st (a x) (J x) (w x) i:=by
 induction i with
 | zero=>exact hJ
 | succ i ih=>exact (hw i).add ((ih.sub (ha i)).max ZP)
def L87 {α:Type*} [MeasurableSpace α] {a w:α→ℕ→ℝ} {J:α→ℝ}
  (ha:∀i,Measurable fun x=>a x i) (hJ:Measurable J)
  (hw:∀i,Measurable fun x=>w x i) (i:ℕ):
  Measurable fun x=>out (a x) (J x) (w x) i:=
 (hw i).add (((ha i).sub (L96 ha hJ hw i)).max ZP)
def L93 {α:Type*} [MeasurableSpace α] {a b:α→ℕ→ℝ} {ω:α→ℕ→ℕ→ℝ}
  (ha:∀i,Measurable fun x=>a x i) (hb:∀j,Measurable fun x=>b x j)
  (hω:∀j i,Measurable fun x=>ω x j i) (j:ℕ):
  ∀i,Measurable fun x=>rows (a x) (b x) (ω x) j i:=by
 induction j with
 | zero=>exact ha
 | succ j ih=>exact L87 ih (hb j) (hω j)
def L36 (r:ℝ):∀ᵐ x ∂(ZB r),0≤x:=by
 have h:ZB r (Iio 0)=0:=by
  rw[show ZB r=(volume:Measure ℝ).withDensity (exponentialPDF r) from rfl,
   withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl
 rw[ae_iff]
 simpa [Iio,not_le] using h
def indep_of_mp {Ω Ω' α β:Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
  [MeasurableSpace β] {μ:Measure Ω} {μ':Measure Ω'} {φ:Ω→Ω'}
  (hφ:ZE φ μ μ') {f:Ω'→α} {g:Ω'→β} (hf:Measurable f)
  (hg:Measurable g) (h:IndepFun f g μ'):IndepFun (f ∘ φ) (g ∘ φ) μ:=by
 rw[indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
 intro s t hs ht
 have:=h s t hs ht
 rw[←hφ.measure_preimage (hf hs).nullMeasurableSet,
  ←hφ.measure_preimage (hg ht).nullMeasurableSet,
  ←hφ.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet] at this
 exact this
noncomputable def plusRead (X N:ℕ) (v:(ℕ→ℝ)×(ℕ×ℕ→ℝ)×((ℕ→ℝ)×ℝ)):Fin X→ℝ:=
 fun i=>out (rows v.2.2.1 (lev v.2.2.2 fun _=>0) (fun j i=>v.2.1 (j,i)) N)
  (lev v.2.2.2 (fun _=>0) N) v.1 i
def L89 (X N:ℕ):Measurable (plusRead X N):=by
 have hl:∀j,Measurable fun v:(ℕ→ℝ)×(ℕ×ℕ→ℝ)×((ℕ→ℝ)×ℝ)=>
   lev v.2.2.2 (fun _=>0) j:=by
  intro j
  cases j with
  | zero=>simp only[lev];fun_prop
  | succ j=>simp only[lev];fun_prop
 refine measurable_pi_lambda _ fun i=>?_
 exact L87 (L93 (fun i=>by fun_prop) hl (fun j i=>by fun_prop) N) (hl N)
  (fun i=>by fun_prop) i
def plus_read (X N:ℕ) (x:Fld) (y:(ℕ→ℝ)×ℝ) (hx:∀j,0≤x.2.1 j):
  (fun i:Fin X=>rows (out y.1 y.2 x.1) (fun _=>0) (fun j i=>x.2.2 (j,i)) N i)=
   plusRead X N ((burkeMap X N x).1,(burkeMap X N x).2.2,y):=by
 funext i
 have hi:=i.2
 rw[plus_rows y.1 x.1 x.2.1 (fun _=>0) y.2 _ hx N]
 refine out_congr (fun k hk=>?_) (fun k hk=>?_)
 ·refine rows_congr (X:=X) (fun _ _=>rfl) (fun j hj l hl=>?_) k (by omega)
  simp[burkeMap,hj,hl]
 ·have h:k < X:=by omega
  simp[burkeMap,h]
def burke_one {p q:ℝ} (hp:0 < p) (hq:0 < q) (h:p+q=1) (X N:ℕ):
  ZE (burkeMap X N) (fieldLaw p q 1) (fieldLaw p q 1):=by
 have:=burke hp hq X N
 rwa [h] at this
def row_eval_mp (μ:Measure ℝ) [ZN μ]:
  ZE (fun (w:ℕ×ℕ→ℝ) (i:ℕ)=>w (0,i))
   (ZF fun _:ℕ×ℕ=>μ) (ZF fun _:ℕ=>μ):=by
 have hm:Measurable (fun (w:ℕ×ℕ→ℝ) (i:ℕ)=>w (0,i)):=by fun_prop
 refine ⟨hm,Measure.eq_infinitePi _ fun s t ht=>?_⟩
 rw[Measure.map_apply hm (.pi s.countable_toSet fun j _=>ht j)]
 have e:(fun (w:ℕ×ℕ→ℝ) (i:ℕ)=>w (0,i)) ⁻¹' (Set.pi s t)=
   Set.pi (s.map ⟨fun i:ℕ=>((0:ℕ),i),fun a b h=>(Prod.mk.inj h).2⟩:Finset (ℕ×ℕ))
    (fun k=>t k.2):=by
  ext w
  simp[Set.mem_pi]
  rfl
 rw[e,Measure.infinitePi_pi _ (fun j _=>ht j.2),Finset.prod_map]
 rfl
def row_law {p q:ℝ} (hp:0 < p) (hq:0 < q):
  ZE (fun x:(ℕ→ℝ)×ℝ×(ℕ→ℝ)=>out x.1 x.2.1 x.2.2)
   ((ZF fun _:ℕ=>ZB p).prod
    ((ZB q).prod (ZF fun _:ℕ=>ZB (p+q))))
   (ZF fun _:ℕ=>ZB p):=by
 have:=ZA hp
 have:=ZA hq
 have:=ZA (add_pos hp hq)
 have:=L47 hp hq (add_pos hp hq)
 have hm:Measurable (fun x:(ℕ→ℝ)×ℝ×(ℕ→ℝ)=>out x.1 x.2.1 x.2.2):=
  measurable_pi_lambda _ fun i=>L87 (fun i=>by fun_prop) (by fun_prop)
   (fun i=>by fun_prop) i
 have m1:ZE (fun x:Fld=>(x.1,x.2.1 0,fun i=>x.2.2 (0,i)))
   (fieldLaw p q (p+q)) ((ZF fun _:ℕ=>ZB p).prod
    ((ZB q).prod (ZF fun _:ℕ=>ZB (p+q)))):=
  (MeasurePreserving.id _).prod
   ((measurePreserving_eval_infinitePi (fun _:ℕ=>ZB q) 0).prod
    (row_eval_mp (ZB (p+q))))
 have m2:ZE (fun x:Fld=>x.1) (fieldLaw p q (p+q))
   (ZF fun _:ℕ=>ZB p):=measurePreserving_fst
 refine ⟨hm,Measure.eq_infinitePi _ fun s t ht=>?_⟩
 have hs:MeasurableSet (Set.pi (s:Set ℕ) t):=.pi s.countable_toSet fun j _=>ht j
 obtain ⟨X,hX⟩:∃X,∀i∈s,i < X:=
  ⟨s.sup id+1,fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)⟩
 rw[Measure.map_apply hm hs,←m1.measure_preimage (hm hs).nullMeasurableSet,
  ←Measure.infinitePi_pi (μ:=fun _:ℕ=>ZB p) (fun j _=>ht j),
  ←(m2.comp (burke hp hq X 1)).measure_preimage hs.nullMeasurableSet]
 congr 1
 ext x
 simp only[mem_preimage,Set.mem_pi,Finset.mem_coe,Function.comp]
 refine forall₂_congr fun i hi=>?_
 simp only[burkeMap,hX i hi,if_true]
 rfl
def h2_out_sub (a:ℕ→ℝ) (J0:ℝ) (w:ℕ→ℝ) (i:ℕ):
  out a J0 w i-a i=st a J0 w (i+1)-st a J0 w i:=by
 simp only[out,st]
 rcases le_total (a i) (st a J0 w i) with h | h
 ·rw[max_eq_right (by linarith),max_eq_left (by linarith)];ring
 ·rw[max_eq_left (by linarith),max_eq_right (by linarith)];ring
def h2_sum_rows (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (i j:ℕ):
  ∑ k∈ZH i,rows a b ω (j+1) k - ∑ k∈ZH i,rows a b ω j k
   =cols a b ω i j-b j:=by
 induction i with
 | zero=>simp[cols,st]
 | succ i ih=>
  have h:=h2_out_sub (rows a b ω j) (b j) (ω j) i
  have e:rows a b ω (j+1) i=out (rows a b ω j) (b j) (ω j) i:=rfl
  rw[Finset.sum_range_succ,Finset.sum_range_succ,e]
  unfold cols at ih ⊢
  linarith
def L127 (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (i j:ℕ):
  pot a b ω i (j+1)=pot a b ω i j+cols a b ω i j:=by
 have h:=h2_sum_rows a b ω i j
 simp only[pot,Finset.sum_range_succ _ j]
 linarith
def L126 (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (i j:ℕ):
  pot a b ω (i+1) j=pot a b ω i j+rows a b ω j i:=by
 simp only[pot,Finset.sum_range_succ _ i]
 ring
def L131 (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (i:ℕ):
  pot a b ω i 0=∑ k∈ZH i,a k:=by simp[pot,rows]
def L130 (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (j:ℕ):
  pot a b ω 0 j=∑ k∈ZH j,b k:=by simp[pot]
def pot_rec (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (i j:ℕ):
  pot a b ω (i+1) (j+1)=ω j i+max (pot a b ω (i+1) j) (pot a b ω i (j+1)):=by
 have h1:=L126 a b ω i (j+1)
 have h2:=L127 a b ω i j
 have h3:=L126 a b ω i j
 have e:rows a b ω (j+1) i=ω j i+max (rows a b ω j i-cols a b ω i j) 0:=rfl
 rw[e] at h1
 rcases le_total (rows a b ω j i) (cols a b ω i j) with h | h
 ·rw[max_eq_right (by linarith)] at h1
  rw[max_eq_right (by linarith)];linarith
 ·rw[max_eq_left (by linarith)] at h1
  rw[max_eq_left (by linarith)];linarith
def L119 (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (X N:ℕ):
  pot a b ω X N=∑ i∈ZH X,a i+∑ j∈ZH N,cols a b ω X j:=by
 induction N with
 | zero=>simp[L131]
 | succ N ih=>rw[L127,ih,Finset.sum_range_succ];ring
def L123 {a a' b b':ℕ→ℝ} {ω ω':ℕ→ℕ→ℝ} (ha:∀i,a i≤a' i)
  (hb:∀j,b j≤b' j) (hω:∀j i,ω j i≤ω' j i) (i j:ℕ):
  pot a b ω i j≤pot a' b' ω' i j:=by
 induction j generalizing i with
 | zero=>rw[L131,L131];exact Finset.sum_le_sum fun k _=>ha k
 | succ j ihj=>
  induction i with
  | zero=>rw[L130,L130];exact Finset.sum_le_sum fun k _=>hb k
  | succ i ihi=>
   rw[pot_rec,pot_rec]
   exact ZY (hω j i) (max_le_max (ihj (i+1)) ihi)
def pot_congr {a a' b b':ℕ→ℝ} {ω ω':ℕ→ℕ→ℝ} {X N:ℕ} (ha:∀i < X,a i=a' i)
  (hb:∀j < N,b j=b' j) (hω:∀j < N,∀i < X,ω j i=ω' j i):
  ∀j≤N,∀i≤X,pot a b ω i j=pot a' b' ω' i j:=by
 intro j
 induction j with
 | zero=>
  intro _ i hi
  rw[L131,L131]
  exact Finset.sum_congr rfl fun k hk=>ha k (lt_of_lt_of_le (Finset.mem_range.1 hk) hi)
 | succ j ihj=>
  intro hj i
  induction i with
  | zero=>
   intro _
   rw[L130,L130]
   exact Finset.sum_congr rfl fun k hk=>hb k (lt_of_lt_of_le (Finset.mem_range.1 hk) hj)
  | succ i ihi=>
   intro hi
   rw[pot_rec,pot_rec,ihj (by omega) (i+1) hi,ihi (by omega),hω j (by omega) i (by omega)]
def pot_nonneg {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} (ha:∀i,0≤a i)
  (hb:∀j,0≤b j) (hω:∀j i,0≤ω j i) (i j:ℕ):0≤pot a b ω i j:=by
 induction j generalizing i with
 | zero=>rw[L131];exact Finset.sum_nonneg fun k _=>ha k
 | succ j ihj=>
  induction i with
  | zero=>rw[L130];exact Finset.sum_nonneg fun k _=>hb k
  | succ i ihi=>
   rw[pot_rec]
   exact add_nonneg (hω j i) (le_max_of_le_right ihi)
def L124 {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} (ha:∀i,0≤a i)
  (hω:∀j i,0≤ω j i) (j:ℕ):Monotone fun i=>pot a b ω i j:=by
 refine monotone_nat_of_le_succ fun i=>?_
 cases j with
 | zero=>simp only[L131,Finset.sum_range_succ];linarith [ha i]
 | succ j=>
  simp only[pot_rec]
  linarith [hω j i,le_max_right (pot a b ω (i+1) j) (pot a b ω i (j+1))]
def L125 {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} (hb:∀j,0≤b j)
  (hω:∀j i,0≤ω j i) (i:ℕ):Monotone fun j=>pot a b ω i j:=by
 refine monotone_nat_of_le_succ fun j=>?_
 cases i with
 | zero=>simp only[L130,Finset.sum_range_succ];linarith [hb j]
 | succ i=>
  simp only[pot_rec]
  linarith [hω j i,le_max_left (pot a b ω (i+1) j) (pot a b ω i (j+1))]
def L128 (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (i j:ℕ):
  pot a b ω i j=pot b a (fun j i=>ω i j) j i:=by
 induction j generalizing i with
 | zero=>rw[L131,L130]
 | succ j ihj=>
  induction i with
  | zero=>rw[L131,L130]
  | succ i ihi=>rw[pot_rec,pot_rec,ihj,ihi,max_comm]
def L115 {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} (ha:∀i,0≤a i)
  (hb:∀j,0≤b j) (hω:∀j i,0≤ω j i) {X N:ℕ} (p:ℕ→ℕ×ℕ) (n:ℕ)
  (hstep:∀k < n,p (k+1)=p k+(1,0)∨p (k+1)=p k+(0,1))
  (hX:(p n).1 < X) (hN:(p n).2 < N):
  ∑ k∈ZH (n+1),ω (p k).2 (p k).1≤pot a b ω X N:=by
 have key:∀m≤n,∑ k∈ZH (m+1),ω (p k).2 (p k).1
   ≤pot a b ω ((p m).1+1) ((p m).2+1):=by
  intro m
  induction m with
  | zero=>
   intro _
   rw[pot_rec,Finset.sum_range_one]
   linarith [(pot_nonneg ha hb hω ((p 0).1+1) (p 0).2).trans
    (le_max_left _ (pot a b ω (p 0).1 ((p 0).2+1)))]
  | succ m ih=>
   intro hm
   have h:=ih (by omega)
   rw[Finset.sum_range_succ,pot_rec]
   rcases hstep m (by omega) with e | e
   ·have h1:(p (m+1)).1=(p m).1+1:=by rw[e];rfl
    have h2:(p (m+1)).2=(p m).2:=by rw[e];rfl
    rw[h1,h2]
    linarith [le_max_right (pot a b ω ((p m).1+1+1) (p m).2)
     (pot a b ω ((p m).1+1) ((p m).2+1))]
   ·have h1:(p (m+1)).1=(p m).1:=by rw[e];rfl
    have h2:(p (m+1)).2=(p m).2+1:=by rw[e];rfl
    rw[h1,h2]
    linarith [le_max_left (pot a b ω ((p m).1+1) ((p m).2+1))
     (pot a b ω (p m).1 ((p m).2+1+1))]
 exact (key n le_rfl).trans ((L124 ha hω _ (by omega:(p n).1+1≤X)).trans
  (L125 hb hω _ (by omega:(p n).2+1≤N)))
def L31 {ω:ℕ→ℕ→ℝ} (hω:∀j i,0≤ω j i) (i j:ℕ):
  ∃p:ℕ→ℕ×ℕ,p 0=(0,0)∧p (i+j)=(i,j)∧
   (∀k < i+j,p (k+1)=p k+(1,0)∨p (k+1)=p k+(0,1))∧
   pot 0 0 ω (i+1) (j+1)=∑ k∈ZH (i+j+1),ω (p k).2 (p k).1:=by
 have ext:∀(n:ℕ) (p:ℕ→ℕ×ℕ) (q:ℕ×ℕ),
   (∀k < n,p (k+1)=p k+(1,0)∨p (k+1)=p k+(0,1))→
   (q=p n+(1,0)∨q=p n+(0,1))→ p 0=(0,0)→
   ∃p':ℕ→ℕ×ℕ,p' 0=(0,0)∧p' (n+1)=q∧
    (∀k < n+1,p' (k+1)=p' k+(1,0)∨p' (k+1)=p' k+(0,1))∧
    ∑ k∈ZH (n+1+1),ω (p' k).2 (p' k).1
     =ω q.2 q.1+∑ k∈ZH (n+1),ω (p k).2 (p k).1:=by
  intro n p q hs hq h0
  refine ⟨fun k=>if k≤n then p k else q,by simp[h0],by simp,?_,?_⟩
  ·intro k hk
   rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
   ·have h1:k+1≤n:=h
    have h2:k≤n:=h.le
    simpa [h1,h2] using hs k h
   ·subst h
    simpa using hq
  ·rw[Finset.sum_range_succ,add_comm]
   congr 1
   ·simp
   ·refine Finset.sum_congr rfl fun k hk=>?_
    have:k≤n:=by have:=Finset.mem_range.1 hk;omega
    simp[this]
 have z0:∀j,(0:ℝ)≤(0:ℕ→ℝ) j:=fun _=>le_rfl
 have hr:∀i,pot 0 0 ω i 0=0:=fun i=>by simp[L131]
 have hl:∀i,pot 0 0 ω 0 i=0:=fun i=>by simp[L130]
 induction j generalizing i with
 | zero=>
  induction i with
  | zero=>exact ⟨fun _=>(0,0),rfl,rfl,by simp,by simp[pot_rec,hr,hl]⟩
  | succ i ih=>
   obtain ⟨p,h0,h1,h2,h3⟩:=ih
   obtain ⟨p',a0,a1,a2,a3⟩:=ext (i+0) p (i+1,0) h2 (Or.inl (by rw[h1];rfl)) h0
   have e:i+1+0=i+0+1:=by omega
   refine ⟨p',a0,by rw[e];exact a1,by rw[e];exact a2,?_⟩
   rw[e,a3,←h3,pot_rec,hr,max_eq_right (pot_nonneg z0 z0 hω _ _)]
 | succ j ihj=>
  induction i with
  | zero=>
   obtain ⟨p,h0,h1,h2,h3⟩:=ihj 0
   obtain ⟨p',a0,a1,a2,a3⟩:=ext (0+j) p (0,j+1) h2 (Or.inr (by rw[h1];rfl)) h0
   refine ⟨p',a0,a1,a2,?_⟩
   rw[←add_assoc,a3,←h3,pot_rec,hl,max_eq_left (pot_nonneg z0 z0 hω _ _)]
  | succ i ihi=>
   rw[pot_rec]
   rcases le_total (pot 0 0 ω (i+1+1) (j)) (pot 0 0 ω (i+1) (j+1)) with _ | _
   all_goals rcases le_total (pot 0 0 ω (i+1+1) (j+1)) (pot 0 0 ω (i+1) (j+1+1)) with h | h
   all_goals first
    |(rw[max_eq_right h]
      obtain ⟨p,h0,h1,h2,h3⟩:=ihi
      obtain ⟨p',a0,a1,a2,a3⟩:=ext (i+(j+1)) p (i+1,j+1) h2
       (Or.inl (by rw[h1];rfl)) h0
      have e:i+1+(j+1)=i+(j+1)+1:=by omega
      refine ⟨p',a0,by rw[e];exact a1,by rw[e];exact a2,?_⟩
      rw[e,a3,←h3])
    |(rw[max_eq_left h]
      obtain ⟨p,h0,h1,h2,h3⟩:=ihj (i+1)
      obtain ⟨p',a0,a1,a2,a3⟩:=ext (i+1+j) p (i+1,j+1) h2
       (Or.inr (by rw[h1];rfl)) h0
      refine ⟨p',a0,a1,a2,?_⟩
      rw[←add_assoc,a3,←h3])
def exit_top_le {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} (ha:∀i,0≤a i)
  (hω:∀j i,0≤ω j i) {X k:ℕ} (hk:k < X) (N:ℕ):
  ∑ i∈ZH (k+1),a i+pot 0 0 (fun j i=>ω j (i+k)) (X-k) N≤pot a b ω X N:=by
 have z0:∀j,(0:ℝ)≤(0:ℕ→ℝ) j:=fun _=>le_rfl
 obtain ⟨m,rfl⟩:∃m,X=m+1+k:=⟨X-k-1,by omega⟩
 clear hk
 rw[show m+1+k-k=m+1 by omega]
 induction N generalizing m with
 | zero=>
  rw[L131,L131]
  simp only[Pi.zero_apply,Finset.sum_const_zero,add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg
   (Finset.range_mono (by omega)) fun i _ _=>ha i
 | succ N ihN=>
  induction m with
  | zero=>
   have h:=ihN 0
   have e:(0+1+k)=k+1:=by omega
   rw[e] at h ⊢
   rw[pot_rec,pot_rec,L130]
   simp only[Pi.zero_apply,Finset.sum_const_zero,zero_add] at h ⊢
   rw[max_eq_left (pot_nonneg z0 z0 (fun j i=>hω j (i+k)) _ _)]
   linarith [le_max_left (pot a b ω (k+1) N) (pot a b ω k (N+1))]
  | succ m ihm=>
   have h:=ihN (m+1)
   have e:(m+1+1+k)=(m+1+k)+1:=by omega
   rw[e] at h ⊢
   rw[pot_rec 0 0 _ (m+1) N,pot_rec a b ω (m+1+k) N]
   rcases le_total (pot 0 0 (fun j i=>ω j (i+k)) (m+1+1) N)
    (pot 0 0 (fun j i=>ω j (i+k)) (m+1) (N+1)) with h' | h'
   ·rw[max_eq_right h']
    linarith [le_max_right (pot a b ω (m+1+k+1) N) (pot a b ω (m+1+k) (N+1))]
   ·rw[max_eq_left h']
    linarith [le_max_left (pot a b ω (m+1+k+1) N) (pot a b ω (m+1+k) (N+1))]
def L33 {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} (hb:∀j,0≤b j)
  (hω:∀j i,0≤ω j i) {N l:ℕ} (hl:l < N) (X:ℕ):
  ∑ j∈ZH (l+1),b j+pot 0 0 (fun j i=>ω (j+l) i) X (N-l)≤pot a b ω X N:=by
 rw[L128 a b,L128 0 0]
 exact exit_top_le hb (fun j i=>hω i j) hl X
def pot_ge_left (a b:ℕ→ℝ) (f:ℕ→ℕ→ℝ) (m n:ℕ):
  f n m+pot a b f (m+1) n≤pot a b f (m+1) (n+1):=by
 rw[pot_rec];linarith [le_max_left (pot a b f (m+1) n) (pot a b f m (n+1))]
def L120 (a b:ℕ→ℝ) (f:ℕ→ℕ→ℝ) (m n:ℕ):
  f n m+pot a b f m (n+1)≤pot a b f (m+1) (n+1):=by
 rw[pot_rec];linarith [le_max_right (pot a b f (m+1) n) (pot a b f m (n+1))]
def h2_gTN (ω:ℕ→ℕ→ℝ) {X k:ℕ} (hk:k < X+1) (N:ℕ):
  ω N X+pot 0 0 (fun j i=>ω j (i+k)) (X+1-k) N
   ≤pot 0 0 (fun j i=>ω j (i+k)) (X+1-k) (N+1):=by
 obtain ⟨m,rfl⟩:∃m,X=m+k:=⟨X-k,by omega⟩
 rw[show m+k+1-k=m+1 by omega]
 exact pot_ge_left 0 0 (fun j i=>ω j (i+k)) m N
def h2_gTX (ω:ℕ→ℕ→ℝ) {X k:ℕ} (hk:k < X+1) (N:ℕ):
  ω N X+pot 0 0 (fun j i=>ω j (i+k)) (X-k) (N+1)
   ≤pot 0 0 (fun j i=>ω j (i+k)) (X+1-k) (N+1):=by
 obtain ⟨m,rfl⟩:∃m,X=m+k:=⟨X-k,by omega⟩
 rw[show m+k+1-k=m+1 by omega,show m+k-k=m by omega]
 exact L120 0 0 (fun j i=>ω j (i+k)) m N
def h2_gRN (ω:ℕ→ℕ→ℝ) {N l:ℕ} (hl:l < N+1) (X:ℕ):
  ω N X+pot 0 0 (fun j i=>ω (j+l) i) (X+1) (N-l)
   ≤pot 0 0 (fun j i=>ω (j+l) i) (X+1) (N+1-l):=by
 obtain ⟨m,rfl⟩:∃m,N=m+l:=⟨N-l,by omega⟩
 rw[show m+l+1-l=m+1 by omega,show m+l-l=m by omega]
 exact pot_ge_left 0 0 (fun j i=>ω (j+l) i) X m
def h2_gRX (ω:ℕ→ℕ→ℝ) {N l:ℕ} (hl:l < N+1) (X:ℕ):
  ω N X+pot 0 0 (fun j i=>ω (j+l) i) X (N+1-l)
   ≤pot 0 0 (fun j i=>ω (j+l) i) (X+1) (N+1-l):=by
 obtain ⟨m,rfl⟩:∃m,N=m+l:=⟨N-l,by omega⟩
 rw[show m+l+1-l=m+1 by omega]
 exact L120 0 0 (fun j i=>ω (j+l) i) X m
def exists_exit (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ):∀s X N:ℕ,X+N=s→
  ((∃k < X+1,pot a b ω (X+1) (N+1)≤∑ i∈ZH (k+1),a i
    +pot 0 0 (fun j i=>ω j (i+k)) (X+1-k) (N+1))∨
  (∃l < N+1,pot a b ω (X+1) (N+1)≤∑ j∈ZH (l+1),b j
    +pot 0 0 (fun j i=>ω (j+l) i) (X+1) (N+1-l))):=by
 intro s
 induction s using Nat.strong_induction_on with
 | _ s ih=>
  intro X N hs
  have key:=pot_rec a b ω X N
  rcases le_total (pot a b ω X (N+1)) (pot a b ω (X+1) N) with h | h
  ·rw[max_eq_left h] at key
   rcases N with _ | N
   ·left
    refine ⟨X,by omega,?_⟩
    have g:=h2_gTN ω (show X < X+1 by omega) 0
    rw[L131 0 0] at g
    rw[L131 a b] at key
    simp only[Pi.zero_apply,Finset.sum_const_zero,add_zero] at g
    rw[key]
    linarith
   ·rcases ih (X+N) (by omega) X N rfl with ⟨k,hk,hle⟩ | ⟨l,hl,hle⟩
    ·left
     refine ⟨k,hk,?_⟩
     rw[key]
     linarith [h2_gTN ω hk (N+1)]
    ·right
     refine ⟨l,by omega,?_⟩
     rw[key]
     linarith [h2_gRN ω (show l < N+1+1 by omega) X]
  ·rw[max_eq_right h] at key
   rcases X with _ | X
   ·right
    refine ⟨N,by omega,?_⟩
    have g:=h2_gRX ω (show N < N+1 by omega) 0
    rw[L130 0 0] at g
    rw[L130 a b] at key
    simp only[Pi.zero_apply,Finset.sum_const_zero,add_zero] at g
    rw[key]
    linarith
   ·rcases ih (X+N) (by omega) X N rfl with ⟨k,hk,hle⟩ | ⟨l,hl,hle⟩
    ·left
     refine ⟨k,by omega,?_⟩
     rw[key]
     linarith [h2_gTX ω (show k < X+1+1 by omega) N]
    ·right
     refine ⟨l,hl,?_⟩
     rw[key]
     linarith [h2_gRX ω hl (X+1)]
def L32 {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} (ha:∀i,0≤a i)
  (hb:∀j,0≤b j) (hω:∀j i,0≤ω j i) (X N:ℕ):
  IsGreatest
   ({v | ∃k < X+1,v=∑ i∈ZH (k+1),a i
     +pot 0 0 (fun j i=>ω j (i+k)) (X+1-k) (N+1)}∪
    {v | ∃l < N+1,v=∑ j∈ZH (l+1),b j
     +pot 0 0 (fun j i=>ω (j+l) i) (X+1) (N+1-l)})
   (pot a b ω (X+1) (N+1)):=by
 constructor
 ·rcases exists_exit a b ω (X+N) X N rfl with ⟨k,hk,h⟩ | ⟨l,hl,h⟩
  ·exact Or.inl ⟨k,hk,le_antisymm h (exit_top_le ha hω hk _)⟩
  ·exact Or.inr ⟨l,hl,le_antisymm h (L33 hb hω hl _)⟩
 ·rintro v (⟨k,hk,rfl⟩ | ⟨l,hl,rfl⟩)
  ·exact exit_top_le ha hω hk _
  ·exact L33 hb hω hl _
noncomputable def expDens (p q x:ℝ):ℝ≥0∞:=ZG (q/p*ZI ((p-q)*x))
def L84 (p q:ℝ):Measurable (expDens p q):=by
 have h:Measurable fun x:ℝ=>q/p*ZI ((p-q)*x):=by fun_prop
 exact h.ennreal_ofReal
def L38 {p q:ℝ} (hp:0 < p) (hq:0 < q):
  (ZB p).withDensity (expDens p q)=ZB q:=by
 have e:∀r,ZB r=volume.withDensity (exponentialPDF r):=fun r=>rfl
 have hm:Measurable (exponentialPDF p):=(measurable_exponentialPDFReal p).ennreal_ofReal
 rw[e p,e q,←withDensity_mul _ hm (L84 p q)]
 congr 1
 funext x
 rw[Pi.mul_apply]
 rcases lt_or_ge x 0 with hx | hx
 ·rw[exponentialPDF_of_neg hx,exponentialPDF_of_neg hx,zero_mul]
 ·rw[exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,expDens,
   ←ZS (by positivity)]
  congr 1
  have h:ZI (-(q*x))=ZI (-(p*x))*ZI ((p-q)*x):=by
   rw[←Real.exp_add];congr 1;ring
  rw[h]
  field_simp
def L35 {r θ:ℝ} (hr:0 < r) (hθ:θ < r):
  ∫⁻ x,ZG (ZI (θ*x)) ∂ZB r=ZG (r/(r-θ)):=by
 have hq:0 < r-θ:=by linarith
 have:=ZA hq
 have h1:∫⁻ x,expDens r (r-θ) x ∂ZB r=1:=by
  have h:=congrArg (fun μ:Measure ℝ=>μ Set.univ) (L38 hr hq)
  simpa [withDensity_apply _ MeasurableSet.univ] using h
 have h2:∀x,expDens r (r-θ) x
   =ZG ((r-θ)/r)*ZG (ZI (θ*x)):=by
  intro x
  rw[expDens,ZS (by positivity),sub_sub_cancel]
 have hm:Measurable fun x:ℝ=>ZG (ZI (θ*x)):=
  (by fun_prop:Measurable fun x:ℝ=>ZI (θ*x)).ennreal_ofReal
 simp_rw[h2] at h1
 rw[lintegral_const_mul _ hm] at h1
 have h3:ZG (r/(r-θ))*ZG ((r-θ)/r)=1:=by
  rw[←ZS (by positivity),←ENNReal.ofReal_one]
  congr 1
  field_simp
 calc
  _=(ZG (r/(r-θ))*ZG ((r-θ)/r))
     *∫⁻ x,ZG (ZI (θ*x)) ∂ZB r:=by rw[h3,one_mul]
  _=_:=by rw[mul_assoc,h1,mul_one]
noncomputable def expSeq (r:ℝ):Measure (ℕ→ℝ):=ZF fun _:ℕ=>ZB r
def L74 {r:ℝ} (hr:0 < r):ZN (expSeq r):=by
 have:=ZA hr
 unfold expSeq;infer_instance
noncomputable def wLaw:Measure (ℕ×ℕ→ℝ):=ZF fun _:ℕ×ℕ=>ZB 1
instance isProb_wLaw:ZN wLaw:=by
 have:=ZA one_pos
 unfold wLaw;infer_instance
def fieldLaw_eq (p q:ℝ):
  fieldLaw p q 1=(expSeq p).prod ((expSeq q).prod wLaw):=rfl
def expSeq_tilt {p q:ℝ} (hp:0 < p) (hq:0 < q) (X:ℕ):
  (expSeq p).withDensity (fun a=>∏ i∈ZH X,expDens p q (a i))
   =ZF (fun i:ℕ=>if i∈ZH X then ZB q else ZB p):=by
 have:=ZA hp
 have:=ZA hq
 have:∀i:ℕ,ZN
   (if i∈ZH X then ZB q else ZB p):=by
  intro i;split_ifs<;>infer_instance
 apply Measure.eq_infinitePi
 intro s t ht
 have hbox:MeasurableSet (Set.pi (s:Set ℕ) t):=
  MeasurableSet.pi s.countable_toSet fun i _=>ht i
 let g:ℕ→ℝ→ℝ≥0∞:=fun i x=>
  (if i∈s then (t i).indicator (fun _=>(1:ℝ≥0∞)) x else 1)
   *(if i∈ZH X then expDens p q x else 1)
 have hg:∀i,Measurable (g i):=by
  intro i
  refine Measurable.mul ?_ ?_
  ·split_ifs
   ·exact measurable_const.indicator (ht i)
   ·exact ZP
  ·split_ifs
   ·exact L84 p q
   ·exact ZP
 have h1:∀a:ℕ→ℝ,(Set.pi (s:Set ℕ) t).indicator
   (fun a=>∏ i∈ZH X,expDens p q (a i)) a
    =∏ i∈s∪ZH X,g i (a i):=by
  intro a
  simp only[g]
  rw[Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.prod_ite_mem,
   Finset.union_inter_cancel_left,Finset.union_inter_cancel_right]
  by_cases ha:a∈Set.pi (s:Set ℕ) t
  ·have h1:∏ i∈s,(t i).indicator (fun _=>(1:ℝ≥0∞)) (a i)=1:=
    Finset.prod_eq_one fun i hi=>Set.indicator_of_mem (ha i hi) _
   rw[Set.indicator_of_mem ha,h1,one_mul]
  ·rw[Set.indicator_of_notMem ha]
   have:∃i∈s,a i∉t i:=by
    by_contra hcon
    push Not at hcon
    exact ha fun i hi=>hcon i hi
   obtain ⟨i,hi,hia⟩:=this
   rw[Finset.prod_eq_zero hi (Set.indicator_of_notMem hia _),zero_mul]
 have hind:iIndepFun (fun (i:ℕ) (a:ℕ→ℝ)=>g i (a i)) (expSeq p):=
  iIndepFun_infinitePi (P:=fun _:ℕ=>ZB p) (X:=g) hg
 have h2:∀i:ℕ,∫⁻ a,g i (a i) ∂expSeq p=∫⁻ x,g i x ∂ZB p:=fun i=>
  (measurePreserving_eval_infinitePi (fun _:ℕ=>ZB p) i).lintegral_comp (hg i)
 have h3:∀i∈s,∫⁻ x,g i x ∂ZB p
   =(if i∈ZH X then ZB q else ZB p) (t i):=by
  intro i hi
  have e:∀x,g i x=(t i).indicator
    (fun x=>if i∈ZH X then expDens p q x else 1) x:=by
   intro x
   by_cases hx:x∈t i
   ·simp only[g,if_pos hi,Set.indicator_of_mem hx,one_mul]
   ·simp only[g,if_pos hi,Set.indicator_of_notMem hx,zero_mul]
  simp_rw[e]
  rw[lintegral_indicator (ht i)]
  by_cases hX:i∈ZH X
  ·simp only[if_pos hX]
   rw[←withDensity_apply _ (ht i),L38 hp hq]
  ·simp only[if_neg hX]
   simp
 have h4:∀i∈s∪ZH X,i∉s→∫⁻ x,g i x ∂ZB p=1:=by
  intro i hi his
  have hX:i∈ZH X:=(Finset.mem_union.1 hi).resolve_left his
  have h:=congrArg (fun μ:Measure ℝ=>μ Set.univ) (L38 hp hq)
  simp only[g,if_neg his,if_pos hX,one_mul]
  simpa [withDensity_apply _ MeasurableSet.univ] using h
 rw[withDensity_apply _ hbox,←lintegral_indicator hbox]
 simp_rw[h1]
 rw[lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
  (fun i=>(hg i).comp (ZZ i))]
 simp_rw[h2]
 rw[←Finset.prod_subset Finset.subset_union_left h4]
 exact Finset.prod_congr rfl h3
def L59 {μ ν:ℕ→ Measure ℝ} [∀i,ZN (μ i)]
  [∀i,ZN (ν i)] {X:ℕ} (h:∀i < X,μ i=ν i)
  {G:(ℕ→ℝ)→ℝ≥0∞} (hG:Measurable G)
  (hdep:∀a a':ℕ→ℝ,(∀i < X,a i=a' i)→ G a=G a'):
  ∫⁻ a,G a ∂ZF μ=∫⁻ a,G a ∂ZF ν:=by
 let ex:(ZH X→ℝ)→(ℕ→ℝ):=fun y i=>
  if h:i∈ZH X then y ⟨i,h⟩ else 0
 have hex:Measurable ex:=by
  refine measurable_pi_lambda _ fun i=>?_
  by_cases hi:i∈ZH X
  ·simp only[ex,dif_pos hi];exact ZZ _
  ·simp only[ex,dif_neg hi];exact ZP
 have hr:∀a:ℕ→ℝ,G a=G (ex ((ZH X).restrict a)):=by
  intro a
  refine hdep _ _ fun i hi=>?_
  simp[ex,hi]
 have step:∀ρ:ℕ→ Measure ℝ,(∀i,ZN (ρ i))→
   ∫⁻ a,G a ∂ZF ρ
    =∫⁻ y,G (ex y) ∂Measure.pi (fun i:ZH X=>ρ i):=by
  intro ρ hρ
  have:=hρ
  have h:=lintegral_map (μ:=ZF ρ) (hG.comp hex)
   (Finset.measurable_restrict (X:=fun _:ℕ=>ℝ) (ZH X))
  rw[Measure.infinitePi_map_restrict] at h
  exact (lintegral_congr hr).trans h.symm
 rw[step μ inferInstance,step ν inferInstance]
 have:(fun i:ZH X=>μ i)=fun i:ZH X=>ν i:=by
  funext i
  exact h i (Finset.mem_range.1 i.2)
 rw[this]
def L41 {p q:ℝ} (hp:0 < p) (hq:0 < q) (X:ℕ)
  {G:(ℕ→ℝ)→ℝ≥0∞} (hG:Measurable G)
  (hdep:∀a a':ℕ→ℝ,(∀i < X,a i=a' i)→ G a=G a'):
  ∫⁻ a,G a ∂expSeq q
   =∫⁻ a,(∏ i∈ZH X,expDens p q (a i))*G a ∂expSeq p:=by
 have:=ZA hp
 have:=ZA hq
 have:∀i:ℕ,ZN
   (if i∈ZH X then ZB q else ZB p):=by
  intro i;split_ifs<;>infer_instance
 have hD:Measurable fun a:ℕ→ℝ=>∏ i∈ZH X,expDens p q (a i):=
  Finset.measurable_prod _ fun i _=>(L84 p q).comp (ZZ i)
 have h1:=lintegral_withDensity_eq_lintegral_mul (expSeq p) hD hG
 rw[expSeq_tilt hp hq X] at h1
 refine Eq.trans ?_ h1
 exact L59 (μ:=fun _=>ZB q) (fun i hi=>by simp[hi]) hG hdep
def L90 (i j:ℕ):
  Measurable fun s:Fld=>pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) i j:=by
 induction j generalizing i with
 | zero=>
  simp only[L131]
  exact Finset.measurable_sum _ fun k _=>(ZZ k).comp measurable_fst
 | succ j ihj=>
  induction i with
  | zero=>
   simp only[L130]
   exact Finset.measurable_sum _ fun k _=>
    (ZZ k).comp (measurable_fst.comp measurable_snd)
  | succ i ihi=>
   simp only[pot_rec]
   have hw:Measurable fun s:Fld=>s.2.2 (j,i):=
    (ZZ (j,i)).comp (measurable_snd.comp measurable_snd)
   exact hw.add ((ihj (i+1)).max ihi)
def L82 (i j:ℕ):
  Measurable fun s:Fld=>cols s.1 s.2.1 (fun j i=>s.2.2 (j,i)) i j:=by
 have h:(fun s:Fld=>cols s.1 s.2.1 (fun j i=>s.2.2 (j,i)) i j)
   =fun s=>pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) i (j+1)-pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) i j:=by
  funext s;rw[L127];ring
 rw[h]
 exact (L90 i (j+1)).sub (L90 i j)
def L46 {p p' q:ℝ} (hp:0 < p) (hp':0 < p') (hq:0 < q) (X:ℕ)
  {F:Fld→ℝ≥0∞} (hF:Measurable F)
  (hdep:∀(a a':ℕ→ℝ) r,(∀i < X,a i=a' i)→ F (a,r)=F (a',r)):
  ∫⁻ s,F s ∂fieldLaw p' q 1
   =∫⁻ s,(∏ i∈ZH X,expDens p p' (s.1 i))*F s ∂fieldLaw p q 1:=by
 have:=L74 hp
 have:=L74 hp'
 have:=L74 hq
 have hD:Measurable fun s:Fld=>
   ∏ i∈ZH X,expDens p p' (s.1 i):=
  Finset.measurable_prod _ fun i _=>
   (L84 p p').comp ((ZZ i).comp measurable_fst)
 rw[fieldLaw_eq,fieldLaw_eq]
 have e:=lintegral_prod_symm (μ:=expSeq p) (ν:=(expSeq q).prod wLaw) _
  (hD.mul hF).aemeasurable
 rw[lintegral_prod_symm _ hF.aemeasurable]
 refine Eq.trans ?_ e.symm
 refine lintegral_congr fun r=>?_
 exact L41 hp hp' X (hF.comp (measurable_id.prodMk ZP))
  fun a a' h=>hdep a a' r h
def BurkeLeft (z:ℝ) (X N:ℕ):Prop:=
 (fieldLaw (1-z) z 1).map
   (fun (s:Fld) (j:Fin N)=>cols s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X j)
  =Measure.pi fun _:Fin N=>ZB z
def L14 {z:ℝ} (hz0:0 < z) (hz1:z < 1) {X N:ℕ} {Φ:Fld→ Fld}
  (hΦ:ZE Φ (fieldLaw (1-z) z 1) (fieldLaw (1-z) z 1))
  (h:∀x:Fld,∀j < N,(Φ x).2.1 j=cols x.1 x.2.1 (fun j i=>x.2.2 (j,i)) X j):
  BurkeLeft z X N:=by
 have:=ZA hz0
 have:=L74 hz0
 have:=L74 (show 0 < 1-z by linarith)
 have hr:(expSeq z).map (fun (b:ℕ→ℝ) (j:Fin N)=>b j)
   =Measure.pi (fun _:Fin N=>ZB z):=by
  rw[←Measure.infinitePi_eq_pi]
  exact ZQ (P:=fun _:ℕ=>ZB z)
   Fin.val_injective
 have h1:ZE (fun (b:ℕ→ℝ) (j:Fin N)=>b j) (expSeq z)
   (Measure.pi fun _:Fin N=>ZB z):=⟨by fun_prop,hr⟩
 have h2:ZE (fun x:Fld=>x.2.1) (fieldLaw (1-z) z 1) (expSeq z):=
  (measurePreserving_fst (μ:=expSeq z) (ν:=wLaw)).comp
   (measurePreserving_snd (μ:=expSeq (1-z)) (ν:=(expSeq z).prod wLaw))
 have h3:=(h1.comp (h2.comp hΦ)).map_eq
 unfold BurkeLeft
 rw[←h3]
 congr 1
 funext x j
 exact (h x j j.2).symm
def L25 {w z:ℝ} (hw0:0 < w) (hw1:w < 1) (hz0:0 < z) (hz1:z < 1)
  (X N:ℕ) (hB:BurkeLeft z X N):
  ∫⁻ s,ZG (ZI ((z-w)*pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X N)) ∂fieldLaw (1-w) z 1
   =ZG (((1-w)/(1-z))^X*(z/w)^N):=by
 have hw:0 < 1-w:=by linarith
 have hz:0 < 1-z:=by linarith
 have:=ZA hz0
 have hE:Measurable fun x:ℝ=>ZG (ZI ((z-w)*x)):=
  (by fun_prop:Measurable fun x:ℝ=>ZI ((z-w)*x)).ennreal_ofReal
 have hF:Measurable fun s:Fld=>
   ZG (ZI ((z-w)*pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X N)):=hE.comp (L90 X N)
 rw[L46 hz hw hz0 X hF (by
  intro a a' r h
  dsimp only
  rw[pot_congr h (fun j _=>rfl) (fun j _ i _=>rfl) N le_rfl X le_rfl])]
 have pw:∀s:Fld,
   (∏ i∈ZH X,expDens (1-z) (1-w) (s.1 i))
    *ZG (ZI ((z-w)*pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X N))
   =ZG (((1-w)/(1-z))^X)
    *∏ j:Fin N,ZG (ZI ((z-w)*cols s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X j)):=by
  intro s
  simp only[expDens]
  rw[←ENNReal.ofReal_prod_of_nonneg (fun i _=>by positivity),
   ←ENNReal.ofReal_prod_of_nonneg (fun i _=>by positivity),
   ←ZS (Finset.prod_nonneg fun i _=>by positivity),
   ←ZS (by positivity)]
  congr 1
  rw[Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,←Real.exp_sum,
   ←Real.exp_sum,mul_assoc,←Real.exp_add,L119,←Finset.mul_sum,
   ←Finset.mul_sum,Finset.sum_range (n:=N)]
  congr 2
  ring
 simp_rw[pw]
 have hP:Measurable fun c:Fin N→ℝ=>
   ∏ j:Fin N,ZG (ZI ((z-w)*c j)):=
  Finset.measurable_prod _ fun j _=>hE.comp (ZZ j)
 have hC:Measurable fun (s:Fld) (j:Fin N)=>
   cols s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X j:=measurable_pi_lambda _ fun j=>L82 X j
 have h0:∫⁻ s,ZG (((1-w)/(1-z))^X)
    *∏ j:Fin N,ZG (ZI ((z-w)*cols s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X j))
     ∂fieldLaw (1-z) z 1
   =ZG (((1-w)/(1-z))^X)*∫⁻ s,∏ j:Fin N,
     ZG (ZI ((z-w)*cols s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X j)) ∂fieldLaw (1-z) z 1:=
  lintegral_const_mul _ (hP.comp hC)
 have h1:∫⁻ s,∏ j:Fin N,
     ZG (ZI ((z-w)*cols s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X j)) ∂fieldLaw (1-z) z 1
   =∫⁻ c,∏ j:Fin N,ZG (ZI ((z-w)*c j))
     ∂Measure.pi fun _:Fin N=>ZB z:=by
  unfold BurkeLeft at hB
  rw[←hB]
  exact (lintegral_map hP hC).symm
 rw[h0,h1,←Measure.infinitePi_eq_pi]
 have hind:iIndepFun (fun (j:Fin N) (c:Fin N→ℝ)=>ZG (ZI ((z-w)*c j)))
   (ZF fun _:Fin N=>ZB z):=
  iIndepFun_infinitePi (P:=fun _:Fin N=>ZB z)
   (X:=fun _ x=>ZG (ZI ((z-w)*x))) fun _=>hE
 rw[lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
  (fun j=>hE.comp (ZZ j))]
 have h2:∀j:Fin N,∫⁻ c,ZG (ZI ((z-w)*c j))
    ∂(ZF fun _:Fin N=>ZB z)
   =ZG (z/w):=by
  intro j
  have e:=(measurePreserving_eval_infinitePi (fun _:Fin N=>ZB z) j).lintegral_comp hE
  have m:=L35 (θ:=z-w) hz0 (by linarith)
  rw[sub_sub_cancel] at m
  exact e.trans m
 simp_rw[h2]
 rw[Finset.prod_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_pow (by positivity),
  ←ZS (by positivity)]
def h2_chernoff {α:Type*} [MeasurableSpace α] (μ:Measure α) {f:α→ℝ}
  (hf:Measurable f) (θ t:ℝ):
  μ {s | θ*t≤θ*f s}≤ZG (ZI (-(θ*t)))
   *∫⁻ s,ZG (ZI (θ*f s)) ∂μ:=by
 have hm:Measurable fun s=>ZG (ZI (θ*f s)):=
  (Real.measurable_exp.comp (hf.const_mul θ)).ennreal_ofReal
 rw[←lintegral_const_mul _ hm]
 refine meas_le_lintegral₀ (hm.const_mul _).aemeasurable fun s hs=>?_
 rw[←ZS (Real.exp_pos _).le,←Real.exp_add,←ENNReal.ofReal_one]
 refine ZK (Real.one_le_exp ?_)
 have h:θ*t≤θ*f s:=hs
 linarith
def L129 {w z:ℝ} (hw0:0 < w) (hwz:w < z) (hz1:z < 1)
  (X N:ℕ) (hB:BurkeLeft z X N) (t:ℝ):
  fieldLaw (1-w) z 1 {s | t≤pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X N}
   ≤ZG (ZI (-((z-w)*t))*(((1-w)/(1-z))^X*(z/w)^N)):=by
 have h:=h2_chernoff (fieldLaw (1-w) z 1) (L90 X N) (z-w) t
 rw[L25 hw0 (hwz.trans hz1) (hw0.trans hwz) hz1 X N hB,
  ←ZS (Real.exp_pos _).le] at h
 refine ZU (measure_mono fun s hs=>?_) h
 have hs':t≤pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X N:=hs
 exact ZC hs' (by linarith)
def L121 {w z:ℝ} (hz0:0 < z) (hzw:z < w) (hw1:w < 1)
  (X N:ℕ) (hB:BurkeLeft z X N) (t:ℝ):
  fieldLaw (1-w) z 1 {s | pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X N≤ t}
   ≤ZG (ZI ((w-z)*t)*(((1-w)/(1-z))^X*(z/w)^N)):=by
 have h:=h2_chernoff (fieldLaw (1-w) z 1) (L90 X N) (z-w) t
 rw[L25 (hz0.trans hzw) hw1 hz0 (hzw.trans hw1) X N hB,
  ←ZS (Real.exp_pos _).le,
  show -((z-w)*t)=(w-z)*t by ring] at h
 refine ZU (measure_mono fun s hs=>?_) h
 have hs':pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X N≤ t:=hs
 exact mul_le_mul_of_nonpos_left hs' (by linarith)
def L34 (r:ℝ):∀ᵐ x ∂ZB r,0≤x:=by
 have e:ZB r=volume.withDensity (exponentialPDF r):=rfl
 have h:{x:ℝ | ¬ 0≤x}=Iio 0:=by ext x;simp
 rw[ae_iff,h,e,withDensity_apply _ measurableSet_Iio]
 exact lintegral_exponentialPDF_of_nonpos le_rfl
def L40 {r:ℝ} (hr:0 < r):∀ᵐ a ∂expSeq r,∀i,0≤a i:=by
 have:=ZA hr
 refine ae_all_iff.2 fun i=>?_
 exact (measurePreserving_eval_infinitePi (fun _:ℕ=>ZB r) i).quasiMeasurePreserving.ae
  (L34 r)
def L170 {p q:ℝ} (hp:0 < p) (hq:0 < q) (X N:ℕ) (t:ℝ):
  wLaw {ω | t≤pot 0 0 (fun j i=>ω (j,i)) X N}≤fieldLaw p q 1 {s | t≤pot s.1 s.2.1 (fun j i=>s.2.2 (j,i)) X N}:=by
 have:=L74 hp
 have:=L74 hq
 have hT:MeasurableSet {ω:ℕ×ℕ→ℝ | t≤pot 0 0 (fun j i=>ω (j,i)) X N}:=by
  have h:Measurable fun ω:ℕ×ℕ→ℝ=>pot 0 0 (fun j i=>ω (j,i)) X N:=
   (L90 X N).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact measurableSet_le ZP h
 have hmp:ZE (fun s:Fld=>s.2.2)
   (fieldLaw p q 1) wLaw:=
  (measurePreserving_snd (μ:=expSeq q) (ν:=wLaw)).comp
   (measurePreserving_snd (μ:=expSeq p) (ν:=(expSeq q).prod wLaw))
 rw[←hmp.measure_preimage hT.nullMeasurableSet]
 have ha:∀ᵐ s ∂fieldLaw p q 1,∀i,0≤ s.1 i:=
  (Measure.quasiMeasurePreserving_fst (μ:=expSeq p)
   (ν:=(expSeq q).prod wLaw)).ae (L40 hp)
 have hb:∀ᵐ s ∂fieldLaw p q 1,∀i,0≤ s.2.1 i:=
  (Measure.quasiMeasurePreserving_snd (μ:=expSeq p) (ν:=(expSeq q).prod wLaw)).ae
   ((Measure.quasiMeasurePreserving_fst (μ:=expSeq q) (ν:=wLaw)).ae
    (L40 hq))
 refine measure_mono_ae ?_
 filter_upwards [ha,hb] with s h1 h2 hs
 exact ZU hs (L123 h1 h2 (fun _ _=>le_rfl) X N)
def L70 {w z:ℝ} (hw0:0 < w) (hwz:w < z) (hz1:z < 1)
  (X N:ℕ) (hB:BurkeLeft z X N) (t:ℝ):
  wLaw {ω | t≤pot 0 0 (fun j i=>ω (j,i)) X N}
   ≤ZG (ZI (-((z-w)*t))*(((1-w)/(1-z))^X*(z/w)^N)):=
 (L170 (by linarith) (hw0.trans hwz) X N t).trans
  (L129 hw0 hwz hz1 X N hB t)
def h2_log_le {u:ℝ} (h0:0≤u) (h1:u≤1/2):
  Real.log ((1+u)/(1-u))≤2*u+8/3*u^3:=by
 have h:1/2*Real.log ((1+u)/(1-u))≤u+u^3/(1-u^2):=by
  have h:=Real.log_div_le_sum_range_add h0 (by linarith) 1
  simpa using h
 have h2:u^3/(1-u^2)≤4/3*u^3:=by
  rw[ZX (by nlinarith)]
  nlinarith [ZW (pow_nonneg h0 3) (show 0≤1/4-u^2 by nlinarith)]
 linarith
def h2_le_log {u:ℝ} (h0:0≤u) (h1:u≤1/2):
  2*u≤Real.log ((1+u)/(1-u)):=by
 have h:u≤1/2*Real.log ((1+u)/(1-u)):=by
  have h:=Real.sum_range_le_log_div h0 (by linarith) 1
  simpa using h
 linarith
def h2_rates {x y σ:ℝ} (hx:1≤x) (hy:1≤y) (hσ:0 < σ)
  (hσ3:σ^3*(x*y)=(x+y)^4):
  ∃r d u v:ℝ,0 < d∧2*d*σ=1∧r=y/(x+y)∧0 < r-d∧r+d < 1∧
   0≤u∧u≤1/2∧0≤v∧v≤1/2∧u*x=d*(x+y)∧v*y=d*(x+y)∧
   (1-(r-d))/(1-(r+d))=(1+u)/(1-u)∧(r+d)/(r-d)=(1+v)/(1-v):=by
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have hD:0 < x+y:=by linarith
 have aux:∀x y:ℝ,1≤x→1≤y→σ^3*(x*y)=(x+y)^4→ x+y≤σ*x:=by
  intro x y hx hy h3
  have hx0:0 < x:=by linarith
  have hy0:0 < y:=by linarith
  rw[←ZV (by positivity) (by positivity) (three_ne_zero)]
  have e:(σ*x)^3*y=(x+y)^4*x^2:=by rw[←h3];ring
  have h1:(x+y)^3*y≤(σ*x)^3*y:=by
   rw[e]
   have h2:y≤(x+y)*x^2:=by nlinarith [mul_pos hx0 hy0]
   calc
    (x+y)^3*y≤(x+y)^3*((x+y)*x^2):=
      ZC h2 (by positivity)
    _=_:=by ring
  exact ZR h1 hy0
 have a1:=aux x y hx hy hσ3
 have a2:=aux y x hy hx (by rw[mul_comm y x,add_comm y x];exact hσ3)
 have hd2:2*(1/(2*σ))*σ=1:=by field_simp
 have hd:0 < 1/(2*σ):=by positivity
 generalize 1/(2*σ)=d at hd2 hd
 have b1:d*(x+y)≤x/2:=by nlinarith [ZC a1 hd.le]
 have b2:d*(x+y)≤y/2:=by nlinarith [ZC a2 hd.le]
 have hu:d*(x+y)/x≤1/2:=by rw[ZX hx0];linarith
 have hv:d*(x+y)/y≤1/2:=by rw[ZX hy0];linarith
 have c1:d < y/(x+y):=by rw[lt_div_iff₀ hD];linarith
 have c2:d < x/(x+y):=by rw[lt_div_iff₀ hD];linarith
 have c3:1-y/(x+y)=x/(x+y):=by field_simp;ring
 have ru:0 < 1-d*(x+y)/x:=by linarith
 have rv:0 < 1-d*(x+y)/y:=by linarith
 refine ⟨y/(x+y),d,d*(x+y)/x,d*(x+y)/y,hd,hd2,rfl,by linarith,by linarith,
  by positivity,hu,by positivity,hv,by field_simp,by field_simp,?_,?_⟩
 ·have e1:1-(y/(x+y)-d)=x/(x+y)*(1+d*(x+y)/x):=by
   rw[show 1-(y/(x+y)-d)=x/(x+y)+d by linarith];field_simp
  have e2:1-(y/(x+y)+d)=x/(x+y)*(1-d*(x+y)/x):=by
   rw[show 1-(y/(x+y)+d)=x/(x+y)-d by linarith];field_simp
  rw[e1,e2,mul_div_mul_left _ _ (by positivity)]
 ·have e1:y/(x+y)+d=y/(x+y)*(1+d*(x+y)/y):=by field_simp
  have e2:y/(x+y)-d=y/(x+y)*(1-d*(x+y)/y):=by field_simp
  rw[e1,e2,mul_div_mul_left _ _ (by positivity)]
def h2_pow_exp {A:ℝ} (hA:0 < A) (n:ℕ):A^n=ZI (n*Real.log A):=by
 rw[Real.exp_nat_mul,Real.exp_log hA]
def L71 {X N:ℕ} (hX:1≤X) (hN:1≤N) {σ:ℝ} (hσ:0 < σ)
  (hσ3:σ^3*(√(X:ℝ)*√(N:ℝ))=(√(X:ℝ)+√(N:ℝ))^4)
  (hB:∀z:ℝ,0 < z→ z < 1→ BurkeLeft z X N) (s:ℝ):
  wLaw {ω | (X:ℝ)+N+2*√((X:ℝ)*N)+s*σ≤pot 0 0 (fun j i=>ω (j,i)) X N}
   ≤ZG (ZI (1/3-s)):=by
 have hx:1≤√(X:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hX)
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 have ex:√(X:ℝ)^2=X:=ZL (ZJ X)
 have ey:√(N:ℝ)^2=N:=ZL (ZJ N)
 have exy:√((X:ℝ)*N)=√(X:ℝ)*√(N:ℝ):=Real.sqrt_mul (ZJ X) _
 obtain ⟨r,d,u,v,hd,hdσ,-,h1,h2,hu0,hu1,hv0,hv1,hux,hvy,hU,hV⟩:=
  h2_rates hx hy hσ hσ3
 refine (L70 h1 (by linarith) h2 X N (hB _ (by linarith) h2) _).trans
  (ZK ?_)
 have pU:0 < (1+u)/(1-u):=div_pos (by linarith) (by linarith)
 have pV:0 < (1+v)/(1-v):=div_pos (by linarith) (by linarith)
 rw[hU,hV,h2_pow_exp pU,h2_pow_exp pV,←Real.exp_add,←Real.exp_add]
 refine Real.exp_le_exp.2 ?_
 have l1:=ZC (h2_log_le hu0 hu1) (ZJ (α:=ℝ) X)
 have l2:=ZC (h2_log_le hv0 hv1) (ZJ (α:=ℝ) N)
 rw[exy]
 generalize √(X:ℝ)=x at*
 generalize √(N:ℝ)=y at*
 rw[←ex] at l1 ⊢
 rw[←ey] at l2 ⊢
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have q1:x^2*u=d*(x+y)*x:=by rw[←hux];ring
 have q2:y^2*v=d*(x+y)*y:=by rw[←hvy];ring
 have q3:x^2*u^3+y^2*v^3=1/8:=by
  have t1:x^2*u^3*x=(d*(x+y))^3:=by rw[←hux];ring
  have t2:y^2*v^3*y=(d*(x+y))^3:=by rw[←hvy];ring
  have t3:(x^2*u^3+y^2*v^3)*(x*y)=1/8*(x*y):=by
   calc
    (x^2*u^3+y^2*v^3)*(x*y)=(x^2*u^3*x)*y+(y^2*v^3*y)*x:=by ring
    _=d^3*(x+y)^4:=by rw[t1,t2];ring
    _=(2*d*σ)^3/8*(x*y):=by rw[←hσ3];ring
    _=_:=by rw[hdσ];ring
  exact mul_right_cancel₀ (by positivity) t3
 have q4:d*(s*σ)*2=s:=by
  calc
   d*(s*σ)*2=s*(2*d*σ):=by ring
   _=s:=by rw[hdσ,mul_one]
 nlinarith [l1,l2,q1,q2,q3,q4]
def L122 {X N:ℕ} (hX:1≤X) (hN:1≤N) {σ:ℝ} (hσ:0 < σ)
  (hσ3:σ^3*(√(X:ℝ)*√(N:ℝ))=(√(X:ℝ)+√(N:ℝ))^4)
  (hB:∀z:ℝ,0 < z→ z < 1→ BurkeLeft z X N):
  ∃r d:ℝ,r=√(N:ℝ)/(√(X:ℝ)+√(N:ℝ))∧2*d*σ=1∧0 < d∧0 < r-d∧r+d < 1∧
   ∀s:ℝ,fieldLaw (1-(r+d)) (r-d) 1
    {q | pot q.1 q.2.1 (fun j i=>q.2.2 (j,i)) X N≤(X:ℝ)+N+2*√((X:ℝ)*N)-s*σ}
    ≤ZG (ZI (-s)):=by
 have hx:1≤√(X:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hX)
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 have ex:√(X:ℝ)^2=X:=ZL (ZJ X)
 have ey:√(N:ℝ)^2=N:=ZL (ZJ N)
 have exy:√((X:ℝ)*N)=√(X:ℝ)*√(N:ℝ):=Real.sqrt_mul (ZJ X) _
 obtain ⟨r,d,u,v,hd,hdσ,hr,h1,h2,hu0,hu1,hv0,hv1,hux,hvy,hU,hV⟩:=
  h2_rates hx hy hσ hσ3
 refine ⟨r,d,hr,hdσ,hd,h1,h2,fun s=>?_⟩
 refine (L121 h1 (by linarith) h2 X N (hB _ h1 (by linarith)) _).trans
  (ZK ?_)
 have pU:0 < (1+u)/(1-u):=div_pos (by linarith) (by linarith)
 have pV:0 < (1+v)/(1-v):=div_pos (by linarith) (by linarith)
 have hU':(1-(r+d))/(1-(r-d))=((1+u)/(1-u))⁻¹:=by rw[←hU,inv_div]
 have hV':(r-d)/(r+d)=((1+v)/(1-v))⁻¹:=by rw[←hV,inv_div]
 rw[hU',hV',h2_pow_exp (inv_pos.2 pU),h2_pow_exp (inv_pos.2 pV),Real.log_inv,Real.log_inv,
  ←Real.exp_add,←Real.exp_add]
 refine Real.exp_le_exp.2 ?_
 have l1:=ZC (h2_le_log hu0 hu1) (ZJ (α:=ℝ) X)
 have l2:=ZC (h2_le_log hv0 hv1) (ZJ (α:=ℝ) N)
 rw[exy]
 generalize √(X:ℝ)=x at*
 generalize √(N:ℝ)=y at*
 rw[←ex] at l1 ⊢
 rw[←ey] at l2 ⊢
 have q1:x^2*u=d*(x+y)*x:=by rw[←hux];ring
 have q2:y^2*v=d*(x+y)*y:=by rw[←hvy];ring
 have q4:d*(s*σ)*2=s:=by
  calc
   d*(s*σ)*2=s*(2*d*σ):=by ring
   _=s:=by rw[hdσ,mul_one]
 nlinarith [l1,l2,q1,q2,q4]
def burkeLeft {z:ℝ} (hz0:0 < z) (hz1:z < 1) (X N:ℕ):BurkeLeft z X N:=
 L14 hz0 hz1 (burke_one (by linarith) hz0 (by ring) X N)
  fun x j hj=>by simp[burkeMap,hj]
noncomputable def passS (w:OMA.S_arxiv_2504_12293.Site→ℝ) (u v:OMA.S_arxiv_2504_12293.Site):ℝ:=
 pot 0 0 (fun j i=>w (v.1-(i:ℤ),v.2-(j:ℤ))) (v.1-u.1+1).toNat (v.2-u.2+1).toNat
noncomputable def gf (X N:ℕ):ℝ:=(√(X:ℝ)+√(N:ℝ))^2
noncomputable def sg (X N:ℕ):ℝ:=((√(X:ℝ)+√(N:ℝ))^4/(√(X:ℝ)*√(N:ℝ)))^(1/3:ℝ)
def Conc:Prop:=∀κ:ℝ,0 < κ→∀M:ℕ,∃n0:ℕ,∀n:ℕ,n0≤n→
 wLaw {ω | ∃X N:ℕ,1≤X∧X≤n∧1≤N∧N≤n∧
  (n:ℝ)^κ*sg X N < |pot 0 0 (fun j i=>ω (j,i)) X N-gf X N|}≤ZG ((n:ℝ)^(-(M:ℝ)))
def blockEvent (lo hi:ℤ) (N:ℕ) (ub ub' eb eb':ℤ) (Y:ℕ) (a:ℝ):
  Set (OMA.S_arxiv_2504_12293.Site→ℝ):=
 {w | ∃e e':ℤ,eb≤e∧e≤eb+Y∧eb'≤e'∧e'≤eb'+Y∧∀y:ℤ,|y|≤Y→
  passS w (e',lo-N+1) (ub'+y,lo)+passS w (ub+y,hi) (e,hi+N-1)≤
  passS w (e',lo-N+1) (ub',lo)+passS w (ub,hi) (e,hi+N-1)+a}
def OneScale:Prop:=∃C:ℝ,0 < C∧∀κ:ℝ,0 < κ→κ < 1/100→∃n0:ℕ,∀n:ℕ,n0≤n→
 ∀(lo hi:ℤ) (N X X' Y:ℕ) (ub ub' eb eb':ℤ) (a:ℝ),lo < hi→1≤N→ N≤X→ X≤n→
  (X:ℤ)=eb-ub→(X':ℤ)=ub'-eb'→|(X:ℝ)-X'|≤(n:ℝ)^κ*(sg X N)^2→
  (Y:ℝ)≤(sg X N)^2→1≤a→
  (ZF fun _:OMA.S_arxiv_2504_12293.Site=>ZB 1) (blockEvent lo hi N ub ub' eb eb' Y a)≤
   ZG ((n:ℝ)^(C*κ)*(a^2/Y+(n:ℝ)^(-(10:ℝ))))
def Cont:Prop:=∀κ:ℝ,0 < κ→∀M:ℕ,∃n0:ℕ,∀n:ℕ,n0≤n→
 wLaw {ω | ∃X X1 N:ℕ,1≤N∧N≤X∧X≤X1∧X1≤n∧((X1:ℝ)-X)≤(sg X N)^2∧
  (n:ℝ)^κ*(√((X1:ℝ)-X)+((X1:ℝ)-X)/sg X N+1) <
   |pot 0 0 (fun j i=>ω (j,i)) X1 N-pot 0 0 (fun j i=>ω (j,i)) X N -
    ((X1:ℝ)-X)*(1+√((N:ℝ)/X))|}≤ZG ((n:ℝ)^(-(M:ℝ)))
end DL
namespace DL.H3
open MeasureTheory.Measure
variable {α:Type*} [MeasurableSpace α]
noncomputable abbrev iid (ν:Measure α):=ZF (fun _:ℕ=>ν)
def prepend (p:α×(ℕ→α)):ℕ→α
 | 0=>p.1
 | n+1=>p.2 n
def prepend_mp (ν:Measure α) [ZN ν]:
  ZE prepend (ν.prod (iid ν)) (iid ν):=by
 have hm:Measurable (prepend (α:=α)):=by
  apply measurable_pi_lambda
  rintro (_|n)
  ·exact measurable_fst
  ·exact (ZZ _).comp measurable_snd
 refine ⟨hm,Measure.eq_infinitePi _ ?_⟩
 intro s t ht
 let q:=(s.erase 0).image Nat.pred
 have hq:∀n,n∈q↔n+1∈s:=by
  intro n
  simp only[q,Finset.mem_image,Finset.mem_erase]
  constructor
  ·rintro ⟨a,⟨ha,hs⟩,rfl⟩
   rwa [show a.pred+1=a from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero ha)]
  ·exact fun h=>⟨n+1,⟨by omega,h⟩,rfl⟩
 have he:q.image Nat.succ=s.erase 0:=by
  ext n
  cases n<;>simp[hq]
 have hp:prepend ⁻¹' (Set.pi (s:Set ℕ) t)=
   (if 0∈s then t 0 else univ)×ˢ (Set.pi (q:Set ℕ) fun i=>t (i+1)):=by
  ext p
  simp only[mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,hq]
  constructor
  ·intro h
   exact ⟨by split<;>[exact h 0 (by assumption);exact mem_univ _],fun i hi=>h (i+1) hi⟩
  ·rintro ⟨h0,h⟩ (_|n) hn
   ·rw[if_pos hn] at h0
    exact h0
   ·exact h n hn
 rw[Measure.map_apply hm (.pi (Finset.countable_toSet _) fun i _=>ht i),hp,prod_prod,
  iid,infinitePi_pi _ (fun i _=>ht (i+1))]
 have hpr:(∏ i∈q,ν (t (i+1)))=∏ i∈s.erase 0,ν (t i):=by
  rw[←he,Finset.prod_image Nat.succ_injective.injOn]
 rw[hpr]
 split
 ·exact Finset.mul_prod_erase s (fun i=>ν (t i)) (by assumption)
 ·simp[Finset.erase_eq_of_notMem (by assumption:0∉s)]
def under (a:ℝ) (n:ℕ):Set (ℕ→ℝ×ℝ):=
 {w | ∀k≤n,∑ i∈ZH k,((w i).1-(w i).2)≤a}
def meas_under (a:ℝ) (n:ℕ):MeasurableSet (under a n):=by
 have h:under a n=⋂ k∈Iic n,{w:ℕ→ℝ×ℝ | ∑ i∈ZH k,((w i).1-(w i).2)≤a}:=by
  ext w
  simp[under]
 rw[h]
 exact MeasurableSet.biInter (to_countable _) fun k _=>
  measurableSet_le (by fun_prop) ZP
def L132 {a:ℝ} {n:ℕ} {x:ℝ×ℝ} {w:ℕ→ℝ×ℝ}
  (h:prepend (x,w)∈under a (n+1)):x.1-x.2≤a∧w∈under (a-(x.1-x.2)) n:=by
 have key:∀k≤n,∑ i∈ZH k,((w i).1-(w i).2)≤a-(x.1-x.2):=by
  intro k hk
  have h1:=h (k+1) (by omega)
  rw[Finset.sum_range_succ'] at h1
  simp only[prepend] at h1
  linarith
 refine ⟨?_,key⟩
 have:=key 0 (Nat.zero_le _)
 simp at this
 linarith
def L43 (r:ℝ) (f:ℝ→ℝ≥0∞) (hf:Measurable f):
  ∫⁻ x,f x ∂ZB r=
   ∫⁻ x in Ici 0,ZG (r*ZI (-(r*x)))*f x:=by
 have h:ZB r=volume.withDensity (exponentialPDF r):=rfl
 have hd:Measurable (exponentialPDF r):=(measurable_exponentialPDFReal r).ennreal_ofReal
 rw[h,lintegral_withDensity_eq_lintegral_mul _ hd hf,←lintegral_indicator measurableSet_Ici]
 refine lintegral_congr fun x=>?_
 by_cases hx:0≤x
 ·rw[indicator_of_mem (show x∈Ici (0:ℝ) from hx),Pi.mul_apply,exponentialPDF_eq,if_pos hx]
 ·rw[indicator_of_notMem (show x∉Ici (0:ℝ) from hx),Pi.mul_apply,exponentialPDF_eq,
   if_neg hx,ENNReal.ofReal_zero,zero_mul]
def inner_int {p θ b:ℝ} (hp:0 < p) (h0:0≤θ) (hθ:θ≤p) (hb:0≤b):
  ∫⁻ u,ZG (if u≤b then 1-(1-θ/p)*ZI (-(θ*(b-u))) else 0) ∂ZB p
   =ZG (1-ZI (-(θ*b))):=by
 rw[L43 _ _ (Measurable.ite measurableSet_Iic (by fun_prop) ZP).ennreal_ofReal]
 let g:ℝ→ℝ:=fun x=>p*ZI (-(p*x))*(1-(1-θ/p)*ZI (-(θ*(b-x))))
 have h1:∫⁻ x in Ici 0,ZG (p*ZI (-(p*x)))*
   ZG (if x≤b then 1-(1-θ/p)*ZI (-(θ*(b-x))) else 0)=
   ∫⁻ x in Icc 0 b,ZG (g x):=by
  rw[←lintegral_indicator measurableSet_Ici,←lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun x=>?_
  by_cases hx:0≤x
  ·by_cases hx':x≤b
   ·rw[indicator_of_mem (show x∈Ici (0:ℝ) from hx),
     indicator_of_mem (show x∈Icc (0:ℝ) b from ⟨hx,hx'⟩),if_pos hx',
     ←ZS (by positivity)]
   ·rw[indicator_of_mem (show x∈Ici (0:ℝ) from hx),
     indicator_of_notMem (show x∉Icc (0:ℝ) b from fun h=>hx' h.2),if_neg hx',
     ENNReal.ofReal_zero,mul_zero]
  ·rw[indicator_of_notMem (show x∉Ici (0:ℝ) from hx),
     indicator_of_notMem (show x∉Icc (0:ℝ) b from fun h=>hx h.1)]
 have hg:Continuous g:=by unfold g;fun_prop
 have hk0:0≤1-θ/p:=by rw[sub_nonneg,div_le_one hp];exact hθ
 have hk1:1-θ/p≤1:=by have:=div_nonneg h0 hp.le;linarith
 rw[h1,←ofReal_integral_eq_lintegral_ofReal hg.continuousOn.integrableOn_Icc
  (ae_restrict_of_forall_mem measurableSet_Icc fun x hx=>?_)]
 ·congr 1
  rw[integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hb,
   intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x=>-ZI (-(p*x))+ZI (-(p*x)+-(θ*(b-x)))) ?_
    (hg.intervalIntegrable _ _)]
  ·simp
   ring_nf
  ·intro x _
   have e1:HasDerivAt (fun x:ℝ=>-(p*x)) (-p) x:=by
    exact (((hasDerivAt_id' x).const_mul p).fun_neg).congr_deriv (by ring)
   have e2:HasDerivAt (fun x:ℝ=>-(p*x)+-(θ*(b-x))) (-p+θ) x:=by
    exact (e1.fun_add ((((hasDerivAt_id' x).const_sub b).const_mul θ).fun_neg)).congr_deriv (by ring)
   refine (e1.exp.fun_neg.fun_add e2.exp).congr_deriv ?_
   simp only[g,Real.exp_add]
   field_simp
   ring
 ·have he:ZI (-(θ*(b-x)))≤1:=by
   rw[Real.exp_le_one_iff]
   have:=ZW h0 (sub_nonneg.mpr hx.2)
   linarith
  have:=mul_le_one₀ hk1 (Real.exp_pos _).le he
  exact ZW (by positivity) (sub_nonneg.mpr this)
def outer_int {q θ a:ℝ} (hq:0 < q) (h0:0≤θ) (ha:0≤a):
  ∫⁻ v in Ici 0,ZG (q*ZI (-(q*v)))*ZG (1-ZI (-(θ*(a+v))))
   =ZG (1-ZI (-(θ*a))*(q/(q+θ))):=by
 have hf:∀v:ℝ,ZG (q*ZI (-(q*v)))*ZG (1-ZI (-(θ*(a+v))))
   =ZG (q*ZI ((-q)*v)-q*ZI (-(θ*a))*ZI ((-(q+θ))*v)):=by
  intro v
  rw[←ZS (by positivity)]
  congr 1
  rw[mul_sub,mul_one,mul_assoc q,mul_assoc q,←Real.exp_add,←Real.exp_add]
  ring_nf
 simp_rw[hf]
 have i1:=(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q
 have i2:=(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by linarith:0 < q+θ)) 0).const_mul
  (q*ZI (-(θ*a)))
 have i3:IntegrableOn (fun x=>q*ZI ((-q)*x)-q*ZI (-(θ*a))*ZI ((-(q+θ))*x))
  (Ioi 0):=i1.sub i2
 rw[setLIntegral_congr Ioi_ae_eq_Ici.symm,←ofReal_integral_eq_lintegral_ofReal i3
  (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx=>?_)]
 ·congr 1
  rw[integral_sub i1 i2,integral_const_mul,integral_const_mul,
   integral_exp_mul_Ioi (neg_lt_zero.mpr hq),integral_exp_mul_Ioi (neg_lt_zero.mpr (by linarith:0 < q+θ))]
  have:q+θ≠0:=by linarith
  rw[mul_zero,mul_zero,Real.exp_zero,neg_div_neg_eq,neg_div_neg_eq]
  field_simp
 ·have hx0:0 < x:=hx
  have:ZI (-(θ*a))*ZI ((-(q+θ))*x)≤ZI ((-q)*x):=by
   rw[←Real.exp_add,Real.exp_le_exp]
   nlinarith [ZW h0 ha,ZW h0 hx0.le]
  simp only[Pi.zero_apply]
  nlinarith
def step_int {p q θ a:ℝ} (hp:0 < p) (hq:0 < q) (h0:0≤θ) (hθ:θ≤p) (ha:0≤a):
  ∫⁻ x:ℝ×ℝ,ZG (if x.1-x.2≤a then
    1-(1-θ/p)*ZI (-(θ*(a-(x.1-x.2)))) else 0) ∂(ZB p).prod (ZB q)
   =ZG (1-ZI (-(θ*a))*(q/(q+θ))):=by
 have:=ZA hp
 have:=ZA hq
 have hm:Measurable (fun x:ℝ×ℝ=>ZG (if x.1-x.2≤a then
   1-(1-θ/p)*ZI (-(θ*(a-(x.1-x.2)))) else 0)):=
  (Measurable.ite (measurableSet_le (by fun_prop) ZP) (by fun_prop)
   ZP).ennreal_ofReal
 rw[lintegral_prod_symm' _ hm,L43 _ _ hm.lintegral_prod_left',←outer_int hq h0 ha]
 refine setLIntegral_congr_fun measurableSet_Ici fun v hv=>?_
 have hv0:0≤v:=hv
 dsimp only
 rw[←inner_int hp h0 hθ (by linarith:0≤a+v)]
 congr 1
 refine lintegral_congr fun u=>?_
 have e:(u-v≤a)=(u≤a+v):=by rw[_root_.sub_le_iff_le_add]
 simp only[e,show a-(u-v)=a+v-u by ring]
def surv {p q θ:ℝ} (hp:0 < p) (hq:0 < q) (h0:0 < θ) (hθ:θ < p)
  (hs:(1-θ/p)*(1+θ/q)≤1) (n:ℕ):∀a:ℝ,0≤a→
  iid ((ZB p).prod (ZB q)) (under a n)≤
   ZG ((1-(1-θ/p)*ZI (-(θ*a)))/(1-(1-θ/p)*((1-θ/p)*(1+θ/q))^n)):=by
 have:=ZA hp
 have:=ZA hq
 have hk0:0 < 1-θ/p:=by rw[sub_pos,div_lt_one hp];exact hθ
 have hk1:1-θ/p < 1:=by have:=div_pos h0 hp;linarith
 have hr0:0 < q/(q+θ):=by positivity
 have hkr:1-θ/p=((1-θ/p)*(1+θ/q))*(q/(q+θ)):=by field_simp
 set κ:=1-θ/p with hκ
 set s:=κ*(1+θ/q) with hsdef
 have hs0:0 < s:=by positivity
 have hD:∀m:ℕ,0 < 1-κ*s^m:=fun m=>by
  have:=pow_le_one₀ (n:=m) hs0.le hs
  nlinarith
 induction n with
 | zero=>
  intro a ha
  refine prob_le_one.trans ?_
  rw[ENNReal.one_le_ofReal,ZBx (hD 0),one_mul]
  have:ZI (-(θ*a))≤1:=by
   rw[Real.exp_le_one_iff];nlinarith [ZW h0.le ha]
  simp only[pow_zero]
  nlinarith
 | succ n ih=>
  intro a ha
  by_cases hc:1-κ*s^(n+1)≤1-κ*ZI (-(θ*a))
  ·refine prob_le_one.trans ?_
   rw[ENNReal.one_le_ofReal,ZBx (hD (n+1)),one_mul]
   exact hc
  ·have hE:s^(n+1)≤ZI (-(θ*a)):=by
    by_contra h
    push Not at h
    exact hc (by nlinarith)
   rw[←(prepend_mp ((ZB p).prod (ZB q))).measure_preimage
    (meas_under a (n+1)).nullMeasurableSet,
    prod_apply ((prepend_mp ((ZB p).prod (ZB q))).measurable (meas_under a (n+1)))]
   have hle:∀x:ℝ×ℝ,iid ((ZB p).prod (ZB q))
     (Prod.mk x ⁻¹' (prepend ⁻¹' under a (n+1)))≤
     ZG (1/(1-κ*s^n))*ZG (if x.1-x.2≤a then
      1-κ*ZI (-(θ*(a-(x.1-x.2)))) else 0):=by
    intro x
    by_cases hx:x.1-x.2≤a
    ·rw[if_pos hx,←ZS (by have:=hD n;positivity)]
     refine (measure_mono fun w hw=>(L132 hw).2).trans
      ((ih _ (sub_nonneg.mpr hx)).trans_eq ?_)
     congr 1
     ring
    ·have:Prod.mk x ⁻¹' (prepend ⁻¹' under a (n+1))=∅:=
      eq_empty_of_forall_notMem fun w hw=>hx (L132 hw).1
     rw[this,measure_empty]
     exact zero_le
   refine (lintegral_mono hle).trans ?_
   rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,step_int hp hq h0.le hθ.le ha,
    ←ZS (by have:=hD n;positivity)]
   apply ZK
   rw[one_div_mul_eq_div,ZDx (hD n) (hD (n+1))]
   set E:=ZI (-(θ*a))
   set r:=q/(q+θ)
   have hfin:0≤r*(1-s)*(E-s^(n+1)):=
    ZW (ZW hr0.le (by linarith)) (by linarith)
   have e2:(1-κ*E)*(1-κ*s^n)-(1-E*r)*(1-κ*s^(n+1))=
     r*(1-s)*(E-s^(n+1)):=by
    rw[hkr,pow_succ]
    ring
   linarith
def L171 {p q a:ℝ} (hp:0 < p) (hq:0 < q) (ha:0≤a) {Y:ℕ} (hY:1≤Y):
  iid ((ZB p).prod (ZB q)) (under a Y)≤
   ZG (2*(a+1/p)*(√(p*q/Y)+max (p-q) 0)):=by
 have:=ZA hp
 have:=ZA hq
 have hYr:(0:ℝ) < Y:=by exact_mod_cast hY
 have hR:0 < √(p*q/Y):=Real.sqrt_pos.mpr (by positivity)
 have hR2:√(p*q/Y)*√(p*q/Y)=p*q/Y:=Real.mul_self_sqrt (by positivity)
 have hm0:=le_max_right (p-q) 0
 have hm1:=le_max_left (p-q) 0
 set R:=√(p*q/Y)
 set θ:=R+max (p-q) 0 with hθd
 have h0:0 < θ:=by linarith
 by_cases hθ:θ < p
 ·have hs1:(1-θ/p)*(1+θ/q)≤1-1/Y:=by
   have e:(1-θ/p)*(1+θ/q)=1-θ*(θ+q-p)/(p*q):=by field_simp;ring
   have h2:p*q/Y≤θ*(θ+q-p):=by rw[←hR2];nlinarith
   have h3:1/(Y:ℝ)≤θ*(θ+q-p)/(p*q):=by
    rw[ZBx (by positivity)]
    calc
     1/(Y:ℝ)*(p*q)=p*q/Y:=by ring
     _≤_:=h2
   rw[e];linarith
  have hYi:0 < 1/(Y:ℝ):=by positivity
  refine (surv hp hq h0 hθ (by linarith) Y a ha).trans (ZK ?_)
  have hk0:0 < 1-θ/p:=by rw[sub_pos,div_lt_one hp];exact hθ
  have hk1:1-θ/p≤1:=by have:=div_pos h0 hp;linarith
  have hs0:0 < (1-θ/p)*(1+θ/q):=by positivity
  have hpow:((1-θ/p)*(1+θ/q))^Y≤1/2:=by
   have h1:(1-θ/p)*(1+θ/q)≤ZI (-(1/Y)):=by
    have:=Real.add_one_le_exp (-(1/(Y:ℝ)))
    linarith
   calc
    _≤(ZI (-(1/(Y:ℝ))))^Y:=ZO hs0.le h1 Y
    _=ZI (-1):=by
     rw[←Real.exp_nat_mul];congr 1;field_simp
    _≤1/2:=by have:=Real.exp_neg_one_lt_d9;linarith
  have hden:1/2≤1-(1-θ/p)*((1-θ/p)*(1+θ/q))^Y:=by
   have:=pow_pos hs0 Y
   nlinarith
  have hexp:1-θ*a≤ZI (-(θ*a)):=by
   have:=Real.add_one_le_exp (-(θ*a));linarith
  have hnum:1-(1-θ/p)*ZI (-(θ*a))≤(a+1/p)*θ:=by
   have h1:(1-θ/p)*(1-θ*a)≤(1-θ/p)*ZI (-(θ*a)):=
    ZC hexp hk0.le
   have h2:0≤θ/p*(θ*a):=by positivity
   have h3:(1-θ/p)*(1-θ*a)=1-(a+1/p)*θ+θ/p*(θ*a):=by ring
   linarith
  rw[ZX (by linarith)]
  have:0≤(a+1/p)*θ:=by positivity
  nlinarith
 ·refine prob_le_one.trans ?_
  rw[ENNReal.one_le_ofReal]
  push Not at hθ
  have h1:1≤1/p*θ:=by rw[one_div_mul_eq_div,ZBx hp];linarith
  have h2:0≤a*θ:=by positivity
  nlinarith
end DL.H3
namespace DL.H5
def st_mono {a a' w:ℕ→ℝ} {J J':ℝ} (ha:∀i,a i≤a' i) (hJ:J'≤J) (i:ℕ):
  st a' J' w i≤ st a J w i:=by
 induction i with
 | zero=>exact hJ
 | succ i ih=>
  have h:=ha i
  exact ZY le_rfl (max_le_max (by linarith) le_rfl)
def out_mono {a a' w:ℕ→ℝ} {J J':ℝ} (ha:∀i,a i≤a' i) (hJ:J'≤J) (i:ℕ):
  out a J w i≤out a' J' w i:=by
 have h:=ha i
 have h2:=st_mono (w:=w) ha hJ i
 exact ZY le_rfl (max_le_max (by linarith) le_rfl)
def rows_mono {a a' b b':ℕ→ℝ} (ω:ℕ→ℕ→ℝ) (ha:∀i,a i≤a' i)
  (hb:∀j,b' j≤b j) (j:ℕ):∀i,rows a b ω j i≤rows a' b' ω j i:=by
 induction j with
 | zero=>exact ha
 | succ j ih=>exact fun i=>out_mono ih (hb j) i
def pot_sub (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) {i i':ℕ} (h:i≤ i') (N:ℕ):
  pot a b ω i' N-pot a b ω i N=∑ k∈Finset.Ico i i',rows a b ω N k:=by
 unfold pot
 rw[←Finset.sum_range_add_sum_Ico _ h]
 ring
def L100 {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} {K N:ℕ} (ha:∀i,0≤a i)
  (hb:∀j,0≤b j) (h:pot a b ω K N=pot 0 b ω K N) {i i':ℕ} (hi:i≤ i')
  (hK:i'≤K):
  ∑ k∈Finset.Ico i i',rows a b ω N k≤pot 0 0 ω i' N-pot 0 0 ω i N:=by
 have e1:=pot_sub a b ω hK N
 have e2:=pot_sub 0 b ω hK N
 have m1:∑ k∈Finset.Ico i' K,rows 0 b ω N k≤∑ k∈Finset.Ico i' K,rows a b ω N k:=
  Finset.sum_le_sum fun k _=>rows_mono ω ha (fun _=>le_rfl) N k
 have m2:pot 0 b ω i N≤pot a b ω i N:=
  L123 ha (fun _=>le_rfl) (fun _ _=>le_rfl) i N
 have m3:∑ k∈Finset.Ico i i',rows 0 b ω N k≤∑ k∈Finset.Ico i i',rows 0 0 ω N k:=
  Finset.sum_le_sum fun k _=>rows_mono ω (fun _=>le_rfl) hb N k
 rw[←pot_sub a b ω hi N]
 rw[←pot_sub 0 b ω hi N,←pot_sub 0 0 ω hi N] at m3
 linarith
def plus_agree {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} {i N:ℕ}
  (hb:∀j,0≤b j) (h:pot a b ω i N=pot a 0 ω i N) (k:ℕ) (hk:i≤k):
  pot a b ω k N=pot a 0 ω k N∧rows a b ω N k=rows a 0 ω N k:=by
 have key:∀k,i≤k→ pot a b ω k N=pot a 0 ω k N:=by
  intro k hk
  have e1:=pot_sub a b ω hk N
  have e2:=pot_sub a 0 ω hk N
  have m1:∑ k∈Finset.Ico i k,rows a b ω N k≤∑ k∈Finset.Ico i k,rows a 0 ω N k:=
   Finset.sum_le_sum fun k _=>rows_mono ω (fun _=>le_rfl) hb N k
  have m2:pot a 0 ω k N≤pot a b ω k N:=
   L123 (fun _=>le_rfl) hb (fun _ _=>le_rfl) k N
  linarith
 refine ⟨key k hk,?_⟩
 have e1:=L126 a b ω k N
 have e2:=L126 a 0 ω k N
 have:=key k hk
 have:=key (k+1) (by omega)
 linarith
def st_shift (a:ℕ→ℝ) (J:ℝ) (w:ℕ→ℝ) (s i:ℕ):
  st a J w (s+i)=st (fun k=>a (s+k)) (st a J w s) (fun k=>w (s+k)) i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>
  show w (s+i)+max (st a J w (s+i)-a (s+i)) 0=_
  rw[ih]
  rfl
def rows_shift (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (s j:ℕ):
  (fun i=>rows a b ω j (s+i))=
   rows (fun k=>a (s+k)) (cols a b ω s) (fun j k=>ω j (s+k)) j:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  funext i
  show out (rows a b ω j) (b j) (ω j) (s+i)=out _ (cols a b ω s j) (fun k=>ω j (s+k)) i
  rw[←ih]
  unfold out
  rw[st_shift]
  rfl
def cols_nonneg {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} (hb:∀j,0≤b j) (hω:∀j i,0≤ω j i)
  (s j:ℕ):0≤cols a b ω s j:=by
 cases s with
 | zero=>exact hb j
 | succ s=>exact add_nonneg (hω j s) (le_max_right _ _)
noncomputable def intr (ω:ℕ→ℕ→ℝ) (s i N:ℕ):ℝ:=pot 0 0 (fun j k=>ω j (s+k)) (i-s) N
def minusGood (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (Y K N:ℕ):Prop:=
 ∀s≤Y,pot (fun k=>a (s+k)) (cols a b ω s) (fun j k=>ω j (s+k)) (K-s) N=
  pot 0 (cols a b ω s) (fun j k=>ω j (s+k)) (K-s) N
def plusGood (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (Y K N:ℕ):Prop:=
 ∀s≤Y,pot (fun k=>a (s+k)) (cols a b ω s) (fun j k=>ω j (s+k)) (K-s) N=
  pot (fun k=>a (s+k)) 0 (fun j k=>ω j (s+k)) (K-s) N
def L157 (f:ℕ→ℝ) {s i i':ℕ} (hs:s≤ i) (hi:i≤ i'):
  ∑ k∈Finset.Ico i i',f k=∑ k∈Finset.Ico (i-s) (i'-s),f (s+k):=by
 rw[Finset.sum_Ico_add f (i-s) (i'-s) s]
 congr 2<;>omega
def minus_le {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} {Y K N:ℕ} (ha:∀i,0≤a i)
  (hb:∀j,0≤b j) (hω:∀j i,0≤ω j i) (h:minusGood a b ω Y K N) {s i i':ℕ}
  (hs:s≤Y) (hsi:s≤ i) (hi:i≤ i') (hK:i'≤K):
  ∑ k∈Finset.Ico i i',rows a b ω N k≤ intr ω s i' N-intr ω s i N:=by
 rw[L157 _ hsi hi]
 have:=L100 (fun k=>ha (s+k)) (cols_nonneg (a:=a) hb hω s) (h s hs)
  (i:=i-s) (i':=i'-s) (by omega) (by omega)
 rw[←rows_shift] at this
 exact this
def plus_ge {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} {Y K N:ℕ} (ha:∀i,0≤a i)
  (hb:∀j,0≤b j) (hω:∀j i,0≤ω j i) (h:plusGood a b ω Y K N) {s i i':ℕ}
  (hs:s≤Y) (hsK:s≤K) (hK:K≤ i) (hi:i≤ i'):
  intr ω s i' N-intr ω s i N≤∑ k∈Finset.Ico i i',rows a 0 ω N k:=by
 have h0:=h 0 (Nat.zero_le _)
 have e0:∀k,K≤k→ rows a b ω N k=rows a 0 ω N k:=by
  intro k hk
  have:=(plus_agree (b:=cols a b ω 0) (cols_nonneg (a:=a) hb hω 0) h0 k (by omega)).2
  have hc:cols a b ω 0=b:=rfl
  simp only[hc,Nat.zero_add] at this
  exact this
 rw[Finset.sum_congr rfl fun k hk=>(e0 k (hK.trans (Finset.mem_Ico.1 hk).1)).symm,
  L157 _ (hsK.trans hK) hi]
 unfold intr
 rw[pot_sub _ _ _ (by omega:i-s≤ i'-s)]
 refine Finset.sum_le_sum fun k hk=>?_
 have hk':=Finset.mem_Ico.1 hk
 have e1:=(plus_agree (cols_nonneg (a:=a) hb hω s) (h s hs) k (by omega)).2
 rw[←rows_shift] at e1
 rw[show rows a b ω N (s+k)=_ from e1]
 exact rows_mono _ (fun i=>ha (s+i)) (fun _=>le_rfl) N k
def pot_reverse {ω:ℕ→ℕ→ℝ} (hω:∀j i,0≤ω j i) (X N:ℕ):
  pot 0 0 (fun j i=>ω (N-1-j) (X-1-i)) X N=pot 0 0 ω X N:=by
 have key:∀(ω:ℕ→ℕ→ℝ),(∀j i,0≤ω j i)→∀x y:ℕ,
   pot 0 0 ω (x+1) (y+1)≤pot 0 0 (fun j i=>ω (y-j) (x-i)) (x+1) (y+1):=by
  intro ω hω x y
  obtain ⟨p,p0,pn,hs,e⟩:=L31 hω x y
  have bd:∀m≤x+y,(p m).1+(p m).2=m:=by
   intro m
   induction m with
   | zero=>intro _;simp[p0]
   | succ m ih=>
    intro hm
    have:=ih (by omega)
    rcases hs m (by omega) with h | h<;>rw[h]<;>simp<;>omega
  have mono:∀d m,m+d≤x+y→(p m).1≤(p (m+d)).1∧(p m).2≤(p (m+d)).2:=by
   intro d
   induction d with
   | zero=>intro m _;exact ⟨le_rfl,le_rfl⟩
   | succ d ih=>
    intro m hm
    have:=ih m (by omega)
    rcases hs (m+d) (by omega) with h | h<;>rw[←add_assoc,h]<;>simp<;>omega
  have box:∀m≤x+y,(p m).1≤x∧(p m).2≤y:=by
   intro m hm
   have:=mono (x+y-m) m (by omega)
   rw[show m+(x+y-m)=x+y by omega,pn] at this
   exact this
  have:=L115 (a:=0) (b:=0) (ω:=fun j i=>ω (y-j) (x-i)) (X:=x+1)
   (N:=y+1) (fun _=>le_rfl) (fun _=>le_rfl) (fun _ _=>hω _ _)
   (fun k=>(x-(p (x+y-k)).1,y-(p (x+y-k)).2)) (x+y) (by
    intro k hk
    have b1:=box (x+y-k) (by omega)
    have h:=hs (x+y-(k+1)) (by omega)
    rw[show x+y-(k+1)+1=x+y-k by omega] at h
    rcases h with h | h
    ·left
     rw[h] at b1 ⊢
     simp at b1 ⊢
     omega
    ·right
     rw[h] at b1 ⊢
     simp at b1 ⊢
     omega) (by simp) (by simp)
  refine ZU (le_of_eq ?_) this
  rw[e,←Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk=>?_
  have hk':=Finset.mem_range.1 hk
  have b1:=box (x+y-k) (by omega)
  simp only[show x+y+1-1-k=x+y-k by omega]
  rw[show y-(y-(p (x+y-k)).2)=(p (x+y-k)).2 by omega,
   show x-(x-(p (x+y-k)).1)=(p (x+y-k)).1 by omega]
 cases X with
 | zero=>simp[L130]
 | succ x=>
  cases N with
  | zero=>simp[L131]
  | succ y=>
   simp only[Nat.add_sub_cancel]
   refine le_antisymm ?_ (key ω hω x y)
   refine (key (fun j i=>ω (y-j) (x-i)) (fun _ _=>hω _ _) x y).trans (le_of_eq ?_)
   refine pot_congr (fun _ _=>rfl) (fun _ _=>rfl) (fun j hj i hi=>?_) _ le_rfl _ le_rfl
   show ω (y-(y-j)) (x-(x-i))=ω j i
   rw[show y-(y-j)=j by omega,show x-(x-i)=i by omega]
end DL.H5
namespace DL.H5
def comp_mp {ι κ:Type*} (μ:Measure ℝ) [ZN μ] {e:κ→ι}
  (he:Function.Injective e):
  ZE (fun (w:ι→ℝ) k=>w (e k)) (ZF fun _:ι=>μ)
   (ZF fun _:κ=>μ):=
 ⟨by fun_prop,ZQ (P:=fun _=>μ) he⟩
def glue_mp {ι:Type*} (μ:Measure ℝ) [ZN μ] (S:ι→ Prop)
  [DecidablePred S]:
  ZE (fun (x:(ι→ℝ)×(ι→ℝ)) i=>if S i then x.1 i else x.2 i)
   ((ZF fun _:ι=>μ).prod (ZF fun _:ι=>μ))
   (ZF fun _:ι=>μ):=by
 have hm:Measurable (fun (x:(ι→ℝ)×(ι→ℝ)) i=>if S i then x.1 i else x.2 i):=by
  refine measurable_pi_lambda _ fun i=>?_
  by_cases h:S i
  ·simp only[h,if_true];fun_prop
  ·simp only[h,if_false];fun_prop
 refine ⟨hm,Measure.eq_infinitePi _ fun s t ht=>?_⟩
 rw[Measure.map_apply hm (.pi s.countable_toSet fun j _=>ht j)]
 have e:(fun (x:(ι→ℝ)×(ι→ℝ)) i=>if S i then x.1 i else x.2 i) ⁻¹' (Set.pi s t)=
   (Set.pi ((s.filter S:Finset ι):Set ι) t)×ˢ
    (Set.pi ((s.filter fun i=>¬ S i:Finset ι):Set ι) t):=by
  ext x
  simp only[mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,Finset.mem_filter]
  constructor
  ·intro h
   exact ⟨fun i hi=>by have:=h i hi.1;rwa [if_pos hi.2] at this,
    fun i hi=>by have:=h i hi.1;rwa [if_neg hi.2] at this⟩
  ·rintro ⟨h1,h2⟩ i hi
   by_cases h:S i
   ·rw[if_pos h];exact h1 i ⟨hi,h⟩
   ·rw[if_neg h];exact h2 i ⟨hi,h⟩
 rw[e,Measure.prod_prod,Measure.infinitePi_pi _ (fun j _=>ht j),
  Measure.infinitePi_pi _ (fun j _=>ht j),Finset.prod_filter_mul_prod_filter_not]
def swap12 {α β γ:Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  (μ:Measure α) (ν:Measure β) (ρ:Measure γ) [SFinite μ] [SFinite ν] [SFinite ρ]:
  ZE (fun x:α×(β×γ)=>(x.2.1,(x.1,x.2.2)))
   (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)):=by
 have h1:=(measurePreserving_prodAssoc μ ν ρ).symm
 have h2:=(Measure.measurePreserving_swap (μ:=μ) (ν:=ν)).prod (MeasurePreserving.id ρ)
 have h3:=measurePreserving_prodAssoc ν μ ρ
 exact h3.comp (h2.comp h1)
def indep_to_mp {Ω Ω' α β:Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
  [MeasurableSpace β] {μ:Measure Ω} {μ':Measure Ω'} {φ:Ω→Ω'}
  (hφ:ZE φ μ μ') {f:Ω'→α} {g:Ω'→β} (hf:Measurable f)
  (hg:Measurable g) (h:IndepFun (fun x=>f (φ x)) (fun x=>g (φ x)) μ):
  IndepFun f g μ':=by
 rw[indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
 intro s t hs ht
 rw[←hφ.measure_preimage (hf hs).nullMeasurableSet,
  ←hφ.measure_preimage (hg ht).nullMeasurableSet,
  ←hφ.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet]
 exact h s t hs ht
noncomputable def topRow (z:Fld×((ℕ→ℝ)×ℝ)):ℕ→ℝ:=out z.2.1 z.2.2 z.1.1
noncomputable def mrow (K N:ℕ) (z:Fld×((ℕ→ℝ)×ℝ)) (k:ℕ):ℝ:=
 rows z.1.1 z.1.2.1 (fun j i=>z.1.2.2 (j,i)) N (K+k)
noncomputable def prow (K N:ℕ) (z:Fld×((ℕ→ℝ)×ℝ)) (k:ℕ):ℝ:=
 if k < K then rows (topRow z) (fun _=>0) (fun j i=>z.1.2.2 (j,i)) N (K-1-k) else 0
noncomputable def srow (K N:ℕ) (x:(Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)) (k:ℕ):ℝ:=
 rows (topRow x.1) x.2 (fun j i=>x.1.1.2.2 (j,i)) N (if k < K then K-1-k else k)
noncomputable def pread (K N:ℕ) (v:((ℕ→ℝ)×(ℕ×ℕ→ℝ))×((ℕ→ℝ)×ℝ)) (k:ℕ):ℝ:=
 if h:k < K then plusRead K N (v.1.1,v.1.2,v.2) ⟨K-1-k,by omega⟩ else 0
noncomputable def mread (K N:ℕ) (x:Fld) (k:ℕ):ℝ:=
 rows (fun i=>x.1 (K+i)) x.2.1 (fun j i=>x.2.2 (j,K+i)) N k
def L91 (K N:ℕ):Measurable (pread K N):=by
 refine measurable_pi_lambda _ fun k=>?_
 unfold pread
 by_cases h:k < K
 ·simp only[h,dif_pos]
  have hf:Measurable (fun v:((ℕ→ℝ)×(ℕ×ℕ→ℝ))×((ℕ→ℝ)×ℝ)=>
    (v.1.1,v.1.2,v.2)):=by fun_prop
  exact (ZZ (⟨K-1-k,by omega⟩:Fin K)).comp ((L89 K N).comp hf)
 ·simp only[h,dif_neg,not_false_iff]
  exact ZP
def L86 (K N:ℕ):Measurable (mread K N):=
 measurable_pi_lambda _ fun k=>L93 (fun i=>by fun_prop) (fun j=>by fun_prop)
  (fun j i=>by fun_prop) N k
def L97:Measurable topRow:=
 measurable_pi_lambda _ fun i=>L87 (fun i=>by fun_prop) (by fun_prop)
  (fun i=>by fun_prop) i
def L92 (K N:ℕ):Measurable (prow K N):=by
 refine measurable_pi_lambda _ fun k=>?_
 unfold prow
 by_cases h:k < K
 ·simp only[h,if_true]
  exact L93 (fun i=>(ZZ i).comp L97)
   (fun j=>ZP) (fun j i=>by fun_prop) N _
 ·simp only[h,if_false]
  exact ZP
noncomputable def glueF (K:ℕ) (x:(((ℕ→ℝ)×(ℕ×ℕ→ℝ))×((ℕ→ℝ)×ℝ))×Fld):
  Fld×((ℕ→ℝ)×ℝ):=
 ((fun i=>if i < K then x.1.1.1 i else x.2.1 i,x.2.2.1,
  fun k=>if k.2 < K then x.1.1.2 k else x.2.2.2 k),x.1.2)
def glueF_mp (A B:Measure ℝ) (C:Measure ℝ) [ZN A] [ZN B]
  [ZN C] (ν:Measure ((ℕ→ℝ)×ℝ)) [ZN ν] (K:ℕ):
  ZE (glueF K)
   ((((ZF fun _:ℕ=>A).prod (ZF fun _:ℕ×ℕ=>C)).prod ν).prod
    ((ZF fun _:ℕ=>A).prod ((ZF fun _:ℕ=>B).prod
     (ZF fun _:ℕ×ℕ=>C))))
   (((ZF fun _:ℕ=>A).prod ((ZF fun _:ℕ=>B).prod
     (ZF fun _:ℕ×ℕ=>C))).prod ν):=by
 set A':=ZF fun _:ℕ=>A
 set B':=ZF fun _:ℕ=>B
 set C':=ZF fun _:ℕ×ℕ=>C
 have r1:=measurePreserving_prodAssoc (A'.prod C') ν (A'.prod (B'.prod C'))
 have r2:=(MeasurePreserving.id (A'.prod C')).prod
  (Measure.measurePreserving_swap (μ:=ν) (ν:=A'.prod (B'.prod C')))
 have r3:=(measurePreserving_prodAssoc (A'.prod C') (A'.prod (B'.prod C')) ν).symm
 have s1:=measurePreserving_prodAssoc A' C' (A'.prod (B'.prod C'))
 have s2:=(MeasurePreserving.id A').prod (swap12 C' A' (B'.prod C'))
 have s3:=(MeasurePreserving.id A').prod ((MeasurePreserving.id A').prod (swap12 C' B' C'))
 have s4:=(measurePreserving_prodAssoc A' A' (B'.prod (C'.prod C'))).symm
 have s5:=(glue_mp A (fun i:ℕ=>i < K)).prod
  ((MeasurePreserving.id B').prod (glue_mp C (fun k:ℕ×ℕ=>k.2 < K)))
 have s:=(s5.comp (s4.comp (s3.comp (s2.comp s1)))).prod (MeasurePreserving.id ν)
 exact s.comp (r3.comp (r2.comp r1))
def L141 {a b b':ℕ→ℝ} {ω:ℕ→ℕ→ℝ} {N:ℕ} (h:∀j < N,b j=b' j):
  rows a b ω N=rows a b' ω N:=by
 induction N with
 | zero=>rfl
 | succ N ih=>
  show out (rows a b ω N) (b N) (ω N)=out (rows a b' ω N) (b' N) (ω N)
  rw[ih fun j hj=>h j (by omega),h N (by omega)]
def st_shift' (a:ℕ→ℝ) (J:ℝ) (w:ℕ→ℝ) (s i:ℕ):
  st a J w (s+i)=st (fun k=>a (s+k)) (st a J w s) (fun k=>w (s+k)) i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>
  show w (s+i)+max (st a J w (s+i)-a (s+i)) 0=_
  rw[ih]
  rfl
def rows_shift' (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (s j:ℕ):
  (fun i=>rows a b ω j (s+i))=
   rows (fun k=>a (s+k)) (cols a b ω s) (fun j k=>ω j (s+k)) j:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  funext i
  show out (rows a b ω j) (b j) (ω j) (s+i)=out _ (cols a b ω s j) (fun k=>ω j (s+k)) i
  rw[←ih]
  unfold out
  rw[st_shift']
  rfl
def side_indep {p q:ℝ} (hp:0 < p) (hq:0 < q) (hpq:p+q=1)
  (ν:Measure ((ℕ→ℝ)×ℝ)) [ZN ν] (K N:ℕ):
  IndepFun (prow K N) (mrow K N) ((fieldLaw p q 1).prod ν):=by
 have:=ZA hp
 have:=ZA hq
 have:=ZA one_pos
 have:=L47 hp hq one_pos
 have hP:Measurable (fun z:Fld×((ℕ→ℝ)×ℝ)=>pread K N ((z.1.1,z.1.2.2),z.2)):=
  (L91 K N).comp (by fun_prop)
 have hM:Measurable (fun z:Fld×((ℕ→ℝ)×ℝ)=>mread K N z.1):=
  (L86 K N).comp measurable_fst
 have h1:IndepFun (fun z:Fld×((ℕ→ℝ)×ℝ)=>pread K N ((z.1.1,z.1.2.2),z.2))
   (fun z=>mread K N z.1) ((fieldLaw p q 1).prod ν):=by
  refine indep_to_mp (glueF_mp (ZB p) (ZB q) (ZB 1) ν K) hP hM ?_
  have e1:(fun x=>pread K N (((glueF K x).1.1,(glueF K x).1.2.2),(glueF K x).2))=
    fun x=>pread K N x.1:=by
   funext x k
   unfold pread
   split
   ·rename_i hk
    refine out_congr (fun i hi=>?_) (fun i hi=>?_)
    ·refine rows_congr (X:=K) (fun _ _=>rfl) (fun j hj l hl=>?_) i (by simp at hi;omega)
     simp[glueF,hl]
    ·have:i < K:=by simp at hi;omega
     simp[glueF,this]
   ·rfl
  have e2:(fun x=>mread K N (glueF K x).1)=fun x=>mread K N x.2:=by
   funext x k
   simp[mread,glueF]
  rw[e1,e2]
  exact indepFun_prod (L91 K N) (L86 K N)
 have h2:=indep_of_mp ((burke_one hp hq hpq K N).prod (MeasurePreserving.id ν)) hP hM h1
 refine h2.congr ?_ ?_
 ·have h0:∀ᵐ z ∂((fieldLaw p q 1).prod ν),∀j,0≤z.1.2.1 j:=by
   rw[ae_all_iff]
   intro j
   have e:ZE (fun z:Fld×((ℕ→ℝ)×ℝ)=>z.1.2.1 j)
     ((fieldLaw p q 1).prod ν) (ZB q):=
    (measurePreserving_eval_infinitePi (fun _:ℕ=>ZB q) j).comp
     (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_fst))
   exact e.quasiMeasurePreserving.ae (L36 q)
  filter_upwards [h0] with z hz
  funext k
  show pread K N (((burkeMap K N z.1).1,(burkeMap K N z.1).2.2),z.2) k=prow K N z k
  unfold pread prow
  split
  ·rename_i hk
   have:=congrFun (plus_read K N z.1 z.2 hz) ⟨K-1-k,by omega⟩
   exact this.symm
  ·rfl
 ·refine ae_of_all _ fun z=>?_
  funext k
  show mread K N (burkeMap K N z.1) k=mrow K N z k
  unfold mrow
  rw[show rows z.1.1 z.1.2.1 (fun j i=>z.1.2.2 (j,i)) N (K+k)=_ from
   congrFun (rows_shift' z.1.1 z.1.2.1 (fun j i=>z.1.2.2 (j,i)) K N) k]
  unfold mread
  rw[L141 (b:=(burkeMap K N z.1).2.1)
   (b':=cols z.1.1 z.1.2.1 (fun j i=>z.1.2.2 (j,i)) K) (fun j hj=>by simp[burkeMap,hj])]
  simp[burkeMap]
def bottom_law {p q:ℝ} (hp:0 < p) (hq:0 < q) (hpq:p+q=1) (N:ℕ):
  ZE (fun x:Fld=>rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) N) (fieldLaw p q 1)
   (ZF fun _:ℕ=>ZB p):=by
 have:=ZA hp
 have:=ZA hq
 have:=ZA one_pos
 have hm:Measurable (fun x:Fld=>rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) N):=
  measurable_pi_lambda _ fun i=>L93 (fun i=>by fun_prop) (fun j=>by fun_prop)
   (fun j i=>by fun_prop) N i
 have m2:ZE (fun x:Fld=>x.1) (fieldLaw p q 1)
   (ZF fun _:ℕ=>ZB p):=measurePreserving_fst
 refine ⟨hm,Measure.eq_infinitePi _ fun s t ht=>?_⟩
 have hs:MeasurableSet (Set.pi (s:Set ℕ) t):=.pi s.countable_toSet fun j _=>ht j
 obtain ⟨X,hX⟩:∃X,∀i∈s,i < X:=
  ⟨s.sup id+1,fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)⟩
 rw[Measure.map_apply hm hs,
  ←Measure.infinitePi_pi (μ:=fun _:ℕ=>ZB p) (fun j _=>ht j),
  ←(m2.comp (burke_one hp hq hpq X N)).measure_preimage hs.nullMeasurableSet]
 congr 1
 ext x
 simp only[mem_preimage,Set.mem_pi,Finset.mem_coe,Function.comp]
 refine forall₂_congr fun i hi=>?_
 simp only[burkeMap,hX i hi,if_true]
noncomputable def sideLaw (α γ:ℝ):Measure (Fld×((ℕ→ℝ)×ℝ)):=
 (fieldLaw α (1-α) 1).prod ((ZF fun _:ℕ=>ZB γ).prod (ZB (α-γ)))
noncomputable def sideLaw' (α γ:ℝ):Measure ((Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)):=
 (sideLaw α γ).prod (ZF fun _:ℕ=>ZB (1-γ))
def L150 {α γ:ℝ} (hγ:0 < γ) (hγα:γ < α) (hα:α < 1):
  ZN (sideLaw α γ)∧ZN (sideLaw' α γ):=by
 have:=ZA hγ
 have:=ZA (sub_pos.2 hγα)
 have:=ZA (sub_pos.2 (hγα.trans hα))
 have:=L47 (hγ.trans hγα) (sub_pos.2 hα) one_pos
 have h1:ZN (sideLaw α γ):=by unfold sideLaw;infer_instance
 exact ⟨h1,by unfold sideLaw';infer_instance⟩
def mrow_law {α γ:ℝ} (hγ:0 < γ) (hγα:γ < α) (hα:α < 1) (K N:ℕ):
  ZE (mrow K N) (sideLaw α γ) (ZF fun _:ℕ=>ZB α):=by
 have:=ZA hγ
 have:=ZA (hγ.trans hγα)
 have:=ZA (sub_pos.2 hγα)
 have:=L47 (hγ.trans hγα) (sub_pos.2 hα) one_pos
 exact (comp_mp (ZB α) (e:=fun k:ℕ=>K+k) fun a b h=>Nat.add_left_cancel h).comp
  ((bottom_law (hγ.trans hγα) (sub_pos.2 hα) (by ring) N).comp measurePreserving_fst)
def L118 {α γ:ℝ} (hγ:0 < γ) (hγα:γ < α) (hα:α < 1):
  ZE (fun x:(Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)=>
   ((topRow x.1,x.2,x.1.1.2.2):Fld)) (sideLaw' α γ) (fieldLaw γ (1-γ) 1):=by
 have hα0:=hγ.trans hγα
 have:=ZA hγ
 have:=ZA hα0
 have:=ZA (sub_pos.2 hγα)
 have:=ZA (sub_pos.2 hα)
 have:=ZA (sub_pos.2 (hγα.trans hα))
 have:=ZA one_pos
 let A:=ZF fun _:ℕ=>ZB α
 let D:=ZF fun _:ℕ=>ZB (1-α)
 let W:=ZF fun _:ℕ×ℕ=>ZB 1
 let G:=ZF fun _:ℕ=>ZB γ
 let E:=ZB (α-γ)
 let C:=ZF fun _:ℕ=>ZB (1-γ)
 have hrow:=row_law hγ (sub_pos.2 hγα)
 rw[show γ+(α-γ)=α by ring] at hrow
 have t1:ZE (fun x:Fld=>(x.1,x.2.2)) (A.prod (D.prod W)) (A.prod W):=
  (MeasurePreserving.id A).prod measurePreserving_snd
 have t2:=t1.prod (MeasurePreserving.id (G.prod E))
 have t3:=Measure.measurePreserving_swap (μ:=A.prod W) (ν:=G.prod E)
 have t4:=(measurePreserving_prodAssoc (G.prod E) A W).symm
 have t5:=(hrow.comp (measurePreserving_prodAssoc G E A)).prod (MeasurePreserving.id W)
 have t6:=(t5.comp (t4.comp (t3.comp t2))).prod (MeasurePreserving.id C)
 have t7:=measurePreserving_prodAssoc G W C
 have t8:=(MeasurePreserving.id G).prod (Measure.measurePreserving_swap (μ:=W) (ν:=C))
 exact t8.comp (t7.comp t6)
def srow_law {α γ:ℝ} (hγ:0 < γ) (hγα:γ < α) (hα:α < 1) (K N:ℕ):
  ZE (srow K N) (sideLaw' α γ) (ZF fun _:ℕ=>ZB γ):=by
 have:=ZA hγ
 refine (comp_mp (ZB γ) (e:=fun k:ℕ=>if k < K then K-1-k else k) ?_).comp
  ((bottom_law hγ (sub_pos.2 (hγα.trans hα)) (by ring) N).comp (L118 hγ hγα hα))
 intro a b h
 dsimp only at h
 split at h<;>split at h<;>omega
end DL.H5
namespace DL.H5
open DL.H3 (iid under L171 meas_under)
def bool_mp {α:Type*} [MeasurableSpace α] (m:Bool→ Measure α) [∀b,ZN (m b)]:
  ZE (fun x:Bool→α=>(x true,x false)) (ZF m)
   ((m true).prod (m false)):=by
 have hm:Measurable (fun x:Bool→α=>(x true,x false)):=by fun_prop
 refine ⟨hm,(Measure.prod_eq fun s t hs ht=>?_).symm⟩
 rw[Measure.map_apply hm (hs.prod ht)]
 have e:(fun x:Bool→α=>(x true,x false)) ⁻¹' (s×ˢ t)=
   Set.pi ((Finset.univ:Finset Bool):Set Bool) (fun b=>if b then s else t):=by
  ext x
  simp
 rw[e,Measure.infinitePi_pi _ (fun b _=>by cases b<;>simp[hs,ht])]
 simp
def zip_mp (μ ν:Measure ℝ) [ZN μ] [ZN ν]:
  ZE (fun (x:(ℕ→ℝ)×(ℕ→ℝ)) (i:ℕ)=>(x.1 i,x.2 i))
   ((iid μ).prod (iid ν)) (iid (μ.prod ν)):=by
 let m:Bool→ Measure ℝ:=fun b=>if b then μ else ν
 have hmp:∀b,ZN (m b):=fun b=>by cases b<;>simp[m]<;>infer_instance
 let R:Measure (Bool×ℕ→ℝ):=ZF fun k:Bool×ℕ=>m k.1
 let R':Measure (ℕ×Bool→ℝ):=ZF fun k:ℕ×Bool=>m k.2
 have c1:ZE (fun (w:Bool×ℕ→ℝ) (b:Bool) (i:ℕ)=>w (b,i)) R
   (ZF fun b:Bool=>iid (m b)):=
  ⟨by fun_prop,Measure.infinitePi_map_curry (fun (b:Bool) (_:ℕ)=>m b)⟩
 have c2:ZE (fun (w:ℕ×Bool→ℝ) (i:ℕ) (b:Bool)=>w (i,b)) R'
   (ZF fun _:ℕ=>ZF m):=
  ⟨by fun_prop,Measure.infinitePi_map_curry (fun (_:ℕ) (b:Bool)=>m b)⟩
 have c3:ZE (fun (w:Bool×ℕ→ℝ) (k:ℕ×Bool)=>w (k.2,k.1)) R R':=
  ⟨by fun_prop,ZQ (P:=fun k:Bool×ℕ=>m k.1)
   (f:=fun k:ℕ×Bool=>(k.2,k.1)) (fun a b h=>by
    have h1:=congrArg Prod.fst h
    have h2:=congrArg Prod.snd h
    exact Prod.ext h2 h1)⟩
 have b1:=(bool_mp fun b=>iid (m b)).comp c1
 have b2:=bool_mp m
 have b3:ZE (fun (w:ℕ→ Bool→ℝ) (i:ℕ)=>(w i true,w i false))
   (ZF fun _:ℕ=>ZF m) (iid ((m true).prod (m false))):=by
  refine ⟨by fun_prop,?_⟩
  have:=Measure.infinitePi_map_pi (fun _:ℕ=>ZF m)
   (f:=fun _ x=>(x true,x false)) (fun _=>b2.measurable)
  rw[this]
  simp only[b2.map_eq]
 have b4:=b3.comp (c2.comp c3)
 have hz:Measurable (fun (x:(ℕ→ℝ)×(ℕ→ℝ)) (i:ℕ)=>(x.1 i,x.2 i)):=by fun_prop
 have m1:m true=μ:=if_pos rfl
 have m0:m false=ν:=if_neg (by simp)
 rw[m1,m0] at b1 b4
 refine ⟨hz,?_⟩
 rw[←b1.map_eq,Measure.map_map hz b1.measurable]
 exact b4.map_eq
def low (a:ℝ) (W:ℕ):Set ((ℕ→ℝ)×(ℕ→ℝ)):=
 {x | ∀y≤W,∑ k∈ZH y,(x.1 k-x.2 k)≤a}
def meas_low (a:ℝ) (W:ℕ):MeasurableSet (low a W):=by
 have hz:Measurable (fun (x:(ℕ→ℝ)×(ℕ→ℝ)) (i:ℕ)=>(x.1 i,x.2 i)):=by fun_prop
 exact hz (meas_under a W)
def low_exp {p q a:ℝ} (hp:0 < p) (hq:0 < q) (ha:0≤a) {W:ℕ} (hW:1≤W):
  ((iid (ZB p)).prod (iid (ZB q))) (low a W)≤
   ZG (2*(a+1/p)*(√(p*q/W)+max (p-q) 0)):=by
 have:=ZA hp
 have:=ZA hq
 have h:=(zip_mp (ZB p) (ZB q)).measure_preimage (meas_under a W).nullMeasurableSet
 exact (le_of_eq h).trans (L171 hp hq ha hW)
def low_err {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} {μ ν:Measure (ℕ→ℝ)}
  [ZN P] [ZN μ] [SFinite ν] {f g:Ω→ℕ→ℝ}
  (hf:Measurable f) (hg:ZE g P ν) {W:ℕ} {w:ℝ≥0∞}
  (hw:P {x | ∃k < W,f x k≠g x k}≤w) (a:ℝ):
  (μ.prod (P.map f)) (low a W)≤(μ.prod ν) (low a W)+w:=by
 have:ZN (P.map f):=Measure.isProbabilityMeasure_map hf.aemeasurable
 rw[Measure.prod_apply (meas_low a W),Measure.prod_apply (meas_low a W)]
 calc
  _≤∫⁻ u,(ν (Prod.mk u ⁻¹' low a W)+w) ∂μ:=by
    refine lintegral_mono fun u=>?_
    have hs:MeasurableSet (Prod.mk u ⁻¹' low a W):=measurable_prodMk_left (meas_low a W)
    rw[Measure.map_apply hf hs,←hg.measure_preimage hs.nullMeasurableSet]
    refine (measure_mono fun x hx=>?_).trans ((measure_union_le _ _).trans
     (ZY le_rfl hw))
    by_cases hb:∃k < W,f x k≠g x k
    ·exact Or.inr hb
    ·left
     push Not at hb
     intro y hy
     have h1:=hx y hy
     have e:∑ k∈ZH y,(u k-g x k)=∑ k∈ZH y,(u k-f x k):=
      Finset.sum_congr rfl fun k hk=>by
       rw[hb k ((Finset.mem_range.1 hk).trans_le hy)]
     show ∑ k∈ZH y,(u k-g x k)≤a
     rw[e]
     exact h1
  _=_:=by
    rw[lintegral_add_right _ ZP]
    simp
def L165 {Ω₁ Ω₂:Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁:Measure Ω₁} {P₂:Measure Ω₂} [ZN P₁] [ZN P₂]
  {p₁ m₁ g₁:Ω₁→ℕ→ℝ} {p₂ m₂ g₂:Ω₂→ℕ→ℝ} {α₁ α₂ γ₁ γ₂ a:ℝ} {W:ℕ} {w₁ w₂:ℝ≥0∞}
  (hα₁:0 < α₁) (hα₂:0 < α₂) (hγ₁:0 < γ₁) (hγ₂:0 < γ₂) (ha:0≤a) (hW:1≤W)
  (hp₁:Measurable p₁) (hp₂:Measurable p₂)
  (h₁:IndepFun p₁ m₁ P₁) (h₂:IndepFun p₂ m₂ P₂)
  (hm₁:ZE m₁ P₁ (iid (ZB α₁)))
  (hm₂:ZE m₂ P₂ (iid (ZB α₂)))
  (hg₁:ZE g₁ P₁ (iid (ZB γ₁)))
  (hg₂:ZE g₂ P₂ (iid (ZB γ₂)))
  (hw₁:P₁ {x | ∃k < W,p₁ x k≠g₁ x k}≤w₁) (hw₂:P₂ {x | ∃k < W,p₂ x k≠g₂ x k}≤w₂):
  (P₁.prod P₂) {x | (∀y≤W,∑ k∈ZH y,(m₂ x.2 k-p₁ x.1 k)≤a)∧
    ∀y≤W,∑ k∈ZH y,(m₁ x.1 k-p₂ x.2 k)≤a}≤
   (ZG (2*(a+1/α₂)*(√(α₂*γ₁/W)+max (α₂-γ₁) 0))+w₁)*
   (ZG (2*(a+1/α₁)*(√(α₁*γ₂/W)+max (α₁-γ₂) 0))+w₂):=by
 have:=ZA hα₁
 have:=ZA hα₂
 have:=ZA hγ₁
 have:=ZA hγ₂
 have:ZN (P₁.map p₁):=Measure.isProbabilityMeasure_map hp₁.aemeasurable
 have:ZN (P₂.map p₂):=Measure.isProbabilityMeasure_map hp₂.aemeasurable
 have f₁:ZE (fun x=>(p₁ x,m₁ x)) P₁ ((P₁.map p₁).prod (iid (ZB α₁))):=by
  refine ⟨hp₁.prodMk hm₁.measurable,?_⟩
  rw[(indepFun_iff_map_prod_eq_prod_map_map hp₁.aemeasurable hm₁.measurable.aemeasurable).1 h₁,
   hm₁.map_eq]
 have f₂:ZE (fun x=>(p₂ x,m₂ x)) P₂ ((P₂.map p₂).prod (iid (ZB α₂))):=by
  refine ⟨hp₂.prodMk hm₂.measurable,?_⟩
  rw[(indepFun_iff_map_prod_eq_prod_map_map hp₂.aemeasurable hm₂.measurable.aemeasurable).1 h₂,
   hm₂.map_eq]
 have t1:=(MeasurePreserving.id ((P₁.map p₁).prod (iid (ZB α₁)))).prod
  (Measure.measurePreserving_swap (μ:=P₂.map p₂) (ν:=iid (ZB α₂)))
 have t2:=rearr (P₁.map p₁) (iid (ZB α₁)) (iid (ZB α₂)) (P₂.map p₂)
 have t3:=(Measure.measurePreserving_swap (μ:=P₁.map p₁) (ν:=iid (ZB α₂))).prod
  (MeasurePreserving.id ((iid (ZB α₁)).prod (P₂.map p₂)))
 have t:=t3.comp (t2.comp (t1.comp (f₁.prod f₂)))
 have h:=t.measure_preimage ((meas_low a W).prod (meas_low a W)).nullMeasurableSet
 rw[Measure.prod_prod] at h
 refine (le_of_eq h).trans (mul_le_mul' ?_ ?_)
 ·exact (low_err hp₁ hg₁ hw₁ a).trans (ZY (low_exp hα₂ hγ₁ ha hW) le_rfl)
 ·exact (low_err hp₂ hg₂ hw₂ a).trans (ZY (low_exp hα₁ hγ₂ ha hW) le_rfl)
end DL.H5
namespace DL.H5
open DL.H3 (iid under L171 meas_under)
def sum_back (f:ℕ→ℝ) {y K:ℕ} (h:y≤K):
  ∑ k∈ZH y,f (K-1-k)=∑ k∈Finset.Ico (K-y) K,f k:=by
 rw[Finset.sum_Ico_eq_sum_range,show K-(K-y)=y by omega,
  ←Finset.sum_range_reflect]
 refine Finset.sum_congr rfl fun k hk=>?_
 have:=Finset.mem_range.1 hk
 congr 1
 omega
def sum_fwd (f:ℕ→ℝ) (K y:ℕ):
  ∑ k∈ZH y,f (K+k)=∑ k∈Finset.Ico K (K+y),f k:=by
 rw[Finset.sum_Ico_eq_sum_range,show K+y-K=y by omega]
def wt (x:(Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)):ℕ→ℕ→ℝ:=fun j i=>x.1.1.2.2 (j,i)
def nn (x:(Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)):Prop:=
 (∀i,0≤x.1.1.1 i)∧(∀j,0≤x.1.1.2.1 j)∧(∀j i,0≤wt x j i)∧(∀i,0≤ topRow x.1 i)∧
  ∀j,0≤x.2 j
def good (Y K W N:ℕ) (x:(Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)):Prop:=
 minusGood x.1.1.1 x.1.1.2.1 (wt x) Y (K+W) N∧plusGood (topRow x.1) x.2 (wt x) Y (K-W) N
def side_minus {Y K W N:ℕ} {x:(Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)} (h0:nn x)
  (h:good Y K W N x) {s y:ℕ} (hs:s≤Y) (hK:Y≤K) (hy:y≤W):
  ∑ k∈ZH y,mrow K N x.1 k≤ intr (wt x) s (K+y) N-intr (wt x) s K N:=by
 have:=minus_le h0.1 h0.2.1 h0.2.2.1 h.1 hs (hs.trans hK) (Nat.le_add_right K y)
  (Nat.add_le_add_left hy K)
 rw[←sum_fwd] at this
 exact this
def side_plus {Y K W N:ℕ} {x:(Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)} (h0:nn x)
  (h:good Y K W N x) {s y:ℕ} (hs:s≤Y) (hK:Y+W≤K) (hy:y≤W):
  intr (wt x) s K N-intr (wt x) s (K-y) N≤∑ k∈ZH y,prow K N x.1 k:=by
 have:=plus_ge h0.2.2.2.1 h0.2.2.2.2 h0.2.2.1 h.2 hs (by omega:s≤K-W)
  (by omega:K-W≤K-y) (Nat.sub_le K y)
 rw[←sum_back _ (by omega:y≤K)] at this
 refine this.trans (le_of_eq (Finset.sum_congr rfl fun k hk=>?_))
 have:=Finset.mem_range.1 hk
 unfold prow
 rw[if_pos (by omega)]
 rfl
def side_agree {Y K W N:ℕ} {x:(Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)} (h0:nn x)
  (h:good Y K W N x) (hK:Y+W≤K) (k:ℕ) (hk:k < W):prow K N x.1 k=srow K N x k:=by
 have h1:=h.2 0 (Nat.zero_le _)
 have h2:=(plus_agree (cols_nonneg (a:=topRow x.1) h0.2.2.2.2 h0.2.2.1 0) h1 (K-1-k)
  (by omega)).2
 have hc:cols (topRow x.1) x.2 (wt x) 0=x.2:=rfl
 simp only[hc,Nat.zero_add] at h2
 unfold prow srow
 rw[if_pos (by omega),if_pos (by omega)]
 exact h2.symm
def nn_ae {α γ:ℝ} (hγ:0 < γ) (hγα:γ < α) (hα:α < 1):∀ᵐ x ∂sideLaw' α γ,nn x:=by
 have hα0:=hγ.trans hγα
 have:=ZA hγ
 have:=ZA hα0
 have:=ZA (sub_pos.2 hγα)
 have:=ZA (sub_pos.2 hα)
 have:=ZA (sub_pos.2 (hγα.trans hα))
 have:=ZA one_pos
 have:=L47 hα0 (sub_pos.2 hα) one_pos
 have:=(L150 hγ hγα hα).1
 have f0:∀{ι:Type} [Countable ι] (r:ℝ),0 < r→
   ∀ᵐ a ∂(ZF fun _:ι=>ZB r),∀i,0≤a i:=by
  intro ι _ r hr
  have:=ZA hr
  rw[ae_all_iff]
  exact fun i=>(measurePreserving_eval_infinitePi (fun _:ι=>ZB r) i).quasiMeasurePreserving.ae
   (L36 r)
 have m1:ZE (fun x:(Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)=>x.1.1) (sideLaw' α γ)
   (fieldLaw α (1-α) 1):=measurePreserving_fst.comp measurePreserving_fst
 have m2:=L118 hγ hγα hα
 have fl:∀{p q:ℝ},0 < p→0 < q→∀ᵐ x ∂fieldLaw p q 1,
   (∀i,0≤x.1 i)∧(∀j,0≤x.2.1 j)∧∀k,0≤x.2.2 k:=by
  intro p q hp hq
  have:=ZA hp
  have:=ZA hq
  have g1:ZE (fun x:Fld=>x.1) (fieldLaw p q 1) _:=measurePreserving_fst
  have g2:ZE (fun x:Fld=>x.2.1) (fieldLaw p q 1) _:=
   measurePreserving_fst.comp measurePreserving_snd
  have g3:ZE (fun x:Fld=>x.2.2) (fieldLaw p q 1) _:=
   measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [g1.quasiMeasurePreserving.ae (f0 p hp),g2.quasiMeasurePreserving.ae (f0 q hq),
   g3.quasiMeasurePreserving.ae (f0 1 one_pos)] with x h1 h2 h3
  exact ⟨h1,h2,h3⟩
 filter_upwards [m1.quasiMeasurePreserving.ae (fl hα0 (sub_pos.2 hα)),
  m2.quasiMeasurePreserving.ae (fl hγ (sub_pos.2 (hγα.trans hα)))] with x h1 h2
 exact ⟨h1.1,h1.2.1,fun j i=>h1.2.2 (j,i),h2.1,h2.2.1⟩
def L85 {Ω:Type*} [MeasurableSpace Ω] {f:Ω→ℕ×ℕ→ℝ} (hf:Measurable f)
  (s i N:ℕ):Measurable fun x=>intr (fun j i=>f x (j,i)) s i N:=by
 unfold intr pot
 exact measurable_const.add (Finset.measurable_sum _ fun k _=>
  L93 (fun _=>ZP) (fun _=>ZP)
   (fun j i=>(ZZ _).comp hf) N k)
end DL.H5
namespace DL.H5
abbrev LSite:=OMA.S_arxiv_2504_12293.Site
def θne (hi eb:ℤ) (N Y:ℕ) (w:LSite→ℝ):ℕ×ℕ→ℝ:=
 fun k=>w (eb+Y-(k.2:ℤ),hi+N-1-(k.1:ℤ))
def θsw (lo eb':ℤ) (N:ℕ) (w:LSite→ℝ):ℕ×ℕ→ℝ:=
 fun k=>w (eb'+(k.2:ℤ),lo-N+1+(k.1:ℤ))
def ne_pass (w:LSite→ℝ) {hi eb e x:ℤ} {N Y s i:ℕ} (he:e=eb+Y-s) (hs:s≤ i)
  (hx:x=eb+Y+1-i):
  passS w (x,hi) (e,hi+N-1)=intr (fun j k=>θne hi eb N Y w (j,k)) s i N:=by
 unfold passS intr
 have h1:(e-x+1).toNat=i-s:=by omega
 have h2:(hi+N-1-hi+1).toNat=N:=by omega
 simp only[h1,h2]
 refine pot_congr (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _ k _=>?_) _ le_rfl _ le_rfl
 unfold θne
 congr 1
 refine Prod.ext ?_ ?_
 ·show e-(k:ℤ)=eb+Y-((s+k:ℕ):ℤ)
  push_cast;omega
 ·rfl
def sw_pass {w:LSite→ℝ} (hw:∀u,0≤w u) {lo eb' e' x:ℤ} {N s i:ℕ} (he:e'=eb'+s)
  (hs:s≤ i) (hx:x=eb'-1+i):
  passS w (e',lo-N+1) (x,lo)=intr (fun j k=>θsw lo eb' N w (j,k)) s i N:=by
 unfold passS intr
 have h1:(x-e'+1).toNat=i-s:=by omega
 have h2:(lo-(lo-N+1)+1).toNat=N:=by omega
 simp only[h1,h2]
 rw[←pot_reverse (ω:=fun j k=>θsw lo eb' N w (j,s+k)) (fun _ _=>hw _)]
 refine pot_congr (fun _ _=>rfl) (fun _ _=>rfl) (fun j hj k hk=>?_) _ le_rfl _ le_rfl
 unfold θsw
 congr 1
 refine Prod.ext ?_ ?_
 ·show x-(k:ℤ)=eb'+((s+(i-s-1-k):ℕ):ℤ)
  omega
 ·show lo-(j:ℤ)=lo-N+1+((N-1-j:ℕ):ℤ)
  omega
def intr_congr {ω ω':ℕ→ℕ→ℝ} {N:ℕ} (h:∀j < N,∀i,ω j i=ω' j i) (s i:ℕ):
  intr ω s i N=intr ω' s i N:=
 pot_congr (fun _ _=>rfl) (fun _ _=>rfl) (fun j hj k _=>h j hj _) _ le_rfl _ le_rfl
end DL.H5
namespace DL.H5
noncomputable def topExit (a:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (K N k:ℕ):ℝ:=
 ∑ i∈ZH (k+1),a i+pot 0 0 (fun j i=>ω j (i+k)) (K-k) N
noncomputable def rightExit (b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (K N l:ℕ):ℝ:=
 ∑ j∈ZH (l+1),b j+pot 0 0 (fun j i=>ω (j+l) i) K (N-l)
def pot_shift (a b:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) {s K:ℕ} (h:s≤K) (N:ℕ):
  pot a b ω K N=∑ i∈ZH s,a i+
   pot (fun k=>a (s+k)) (cols a b ω s) (fun j k=>ω j (s+k)) (K-s) N:=by
 have e1:=pot_sub a b ω h N
 rw[L157 _ le_rfl h,Nat.sub_self,←Finset.range_eq_Ico] at e1
 have e2:=L119 a b ω s N
 have e3:pot (fun k=>a (s+k)) (cols a b ω s) (fun j k=>ω j (s+k)) (K-s) N=
   ∑ j∈ZH N,cols a b ω s j+∑ k∈ZH (K-s),rows a b ω N (s+k):=by
  unfold pot
  rw[←rows_shift]
 linarith
def L162 (a:ℕ→ℝ) (ω:ℕ→ℕ→ℝ) (K N s k:ℕ):
  topExit a ω K N (s+k)=∑ i∈ZH s,a i+
   (∑ i∈ZH (k+1),a (s+i)+pot 0 0 (fun j i=>ω j (s+(i+k))) (K-s-k) N):=by
 unfold topExit
 rw[add_assoc s k 1,Finset.sum_range_add,Nat.sub_sub,add_assoc]
 congr 3
 funext j i
 congr 1
 omega
def L99 {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} {K N:ℕ} (Y:ℕ) (hN:1≤N) (ha:∀i,0≤a i)
  (hb:∀j,0≤b j) (hω:∀j i,0≤ω j i)
  (h:∀k < K,topExit a ω K N k < pot a b ω K N):minusGood a b ω Y K N:=by
 intro s _
 by_cases hs:s < K
 swap
 ·rw[show K-s=0 by omega,L130,L130]
 have hc:=cols_nonneg (a:=a) hb hω s
 refine le_antisymm ?_ (L123 (fun i=>ha (s+i)) (fun _=>le_rfl) (fun _ _=>le_rfl) _ _)
 obtain ⟨X,hX⟩:∃X,K-s=X+1:=⟨K-s-1,by omega⟩
 obtain ⟨M,rfl⟩:∃M,N=M+1:=⟨N-1,by omega⟩
 have hV:=pot_shift a b ω hs.le (M+1)
 rw[hX] at hV ⊢
 rcases (L32 (fun i=>ha (s+i)) hc (fun j i=>hω j (s+i)) X M).1 with
  ⟨k,hk,e⟩ | ⟨l,hl,e⟩
 ·exfalso
  have h1:=h (s+k) (by omega)
  rw[L162,hV,hX] at h1
  linarith
 ·rw[e]
  exact L33 (a:=0) hc (fun j i=>hω j (s+i)) hl (X+1)
def plusGood_of {a b:ℕ→ℝ} {ω:ℕ→ℕ→ℝ} {Y K N:ℕ} (hN:1≤N) (hK:1≤K) (hYK:Y≤K)
  (ha:∀i,0≤a i) (hb:∀j,0≤b j) (hω:∀j i,0≤ω j i)
  (h1:∀l < N,rightExit b ω K N l < pot a b ω K N)
  (h2:∀k < Y,topExit a ω K N k < pot a b ω K N):plusGood a b ω Y K N:=by
 intro s hs
 have hc:=cols_nonneg (a:=a) hb hω s
 refine le_antisymm ?_ (L123 (fun _=>le_rfl) hc (fun _ _=>le_rfl) _ _)
 have hV:=pot_shift a b ω (hs.trans hYK) N
 have hex:∃k < K,pot a b ω K N=topExit a ω K N k:=by
  obtain ⟨X,rfl⟩:∃X,K=X+1:=⟨K-1,by omega⟩
  obtain ⟨M,rfl⟩:∃M,N=M+1:=⟨N-1,by omega⟩
  rcases (L32 ha hb hω X M).1 with ⟨k,hk,e⟩ | ⟨l,hl,e⟩
  ·exact ⟨k,hk,e⟩
  ·exact absurd e.symm (h1 l hl).ne
 obtain ⟨k,hk,e⟩:=hex
 have hkY:Y≤k:=by
  by_contra hlt
  exact (h2 k (by omega)).ne e.symm
 obtain ⟨m,rfl⟩:∃m,k=s+m:=⟨k-s,by omega⟩
 rw[L162,hV] at e
 have:=exit_top_le (a:=fun i=>a (s+i)) (b:=0) (ω:=fun j i=>ω j (s+i)) (fun i=>ha (s+i))
  (fun j i=>hω j (s+i)) (X:=K-s) (k:=m) (by omega) N
 linarith
def exitTop (K N:ℕ):Set Fld:=
 {q | ∃k < K,pot q.1 q.2.1 (fun j i=>q.2.2 (j,i)) K N≤ topExit q.1 (fun j i=>q.2.2 (j,i)) K N k}
def exitEarly (Y K N:ℕ):Set Fld:=
 {q | (∃l < N,pot q.1 q.2.1 (fun j i=>q.2.2 (j,i)) K N≤
   rightExit q.2.1 (fun j i=>q.2.2 (j,i)) K N l)∨
  ∃k < Y,pot q.1 q.2.1 (fun j i=>q.2.2 (j,i)) K N≤ topExit q.1 (fun j i=>q.2.2 (j,i)) K N k}
def L57 {α γ:ℝ} {Y K W N:ℕ} {u v:ℝ≥0∞} (hγ:0 < γ) (hγα:γ < α) (hα:α < 1)
  (hN:1≤N) (hK:Y+W < K)
  (hu:fieldLaw α (1-α) 1 (exitTop (K+W) N)≤u)
  (hv:fieldLaw γ (1-γ) 1 (exitEarly Y (K-W) N)≤v):
  sideLaw' α γ {x | ¬ good Y K W N x}≤u+v:=by
 have:=(L150 hγ hγα hα).2
 have:=ZA hγ
 have:=ZA (sub_pos.2 hγα)
 have:=ZA (sub_pos.2 (hγα.trans hα))
 have m1:ZE (fun x:(Fld×((ℕ→ℝ)×ℝ))×(ℕ→ℝ)=>x.1.1) (sideLaw' α γ)
   (fieldLaw α (1-α) 1):=by
  have:=L47 (hγ.trans hγα) (sub_pos.2 hα) one_pos
  exact measurePreserving_fst.comp measurePreserving_fst
 have m2:=L118 hγ hγα hα
 have b1:=(Measure.le_map_apply m1.measurable.aemeasurable (exitTop (K+W) N)).trans
  ((le_of_eq (by rw[m1.map_eq])).trans hu)
 have b2:=(Measure.le_map_apply m2.measurable.aemeasurable (exitEarly Y (K-W) N)).trans
  ((le_of_eq (by rw[m2.map_eq])).trans hv)
 refine ZU (measure_mono_ae ?_) ((measure_union_le _ _).trans (ZY b1 b2))
 filter_upwards [nn_ae hγ hγα hα] with x n
 intro hx
 by_contra hc
 apply hx
 have c1:¬ x.1.1∈exitTop (K+W) N:=fun h=>hc (Or.inl h)
 have c2:¬ ((topRow x.1,x.2,x.1.1.2.2):Fld)∈exitEarly Y (K-W) N:=fun h=>hc (Or.inr h)
 simp only[exitTop,exitEarly,Set.mem_ofPred_eq,not_or,not_exists,not_and,not_le] at c1 c2
 exact ⟨L99 Y hN n.1 n.2.1 n.2.2.1 c1,
  plusGood_of hN (by omega) (by omega) n.2.2.2.1 n.2.2.2.2 n.2.2.1 c2.1 c2.2⟩
end DL.H5
namespace DL.H5
def sum_mgf {r θ:ℝ} (hr:0 < r) (hθ:θ < r) (m:ℕ):
  ∫⁻ a,ZG (ZI (θ*∑ i∈ZH m,a i)) ∂expSeq r=
   ZG ((r/(r-θ))^m):=by
 have hq:0 < r-θ:=by linarith
 have:=L74 hr
 have:=L74 hq
 have h:=L41 hr hq m (G:=fun _=>1) ZP (fun _ _ _=>rfl)
 have e:∀a:ℕ→ℝ,(∏ i∈ZH m,expDens r (r-θ) (a i))*1=
   ZG (((r-θ)/r)^m)*ZG (ZI (θ*∑ i∈ZH m,a i)):=by
  intro a
  unfold expDens
  rw[mul_one,←ENNReal.ofReal_prod_of_nonneg (fun i _=>by positivity),Finset.prod_mul_distrib,
   Finset.prod_const,Finset.card_range,←Real.exp_sum,←Finset.mul_sum,sub_sub_cancel,
   ZS (by positivity)]
 simp_rw[e] at h
 rw[lintegral_const_mul _ (by fun_prop),lintegral_const,measure_univ,mul_one] at h
 have c:ZG ((r/(r-θ))^m)*ZG (((r-θ)/r)^m)=1:=by
  rw[←ZS (by positivity),←mul_pow,div_mul_div_comm,mul_comm r,
   div_self (by positivity),one_pow,ENNReal.ofReal_one]
 calc
  _=(ZG ((r/(r-θ))^m)*ZG (((r-θ)/r)^m))*_:=by rw[c,one_mul]
  _=_:=by rw[mul_assoc,←h,mul_one]
def inv_le_exp {u:ℝ} (h1:u≤1/2):1/(1-u)≤ZI (u+u^2):=by
 rw[ZX (by linarith)]
 rcases le_total u 0 with h | h
 ·have:=Real.add_one_le_exp (u+u^2)
  have h3:0≤-u*u^2:=ZW (by linarith) (sq_nonneg u)
  nlinarith
 ·have:=Real.quadratic_le_exp_of_nonneg (x:=u+u^2) (by positivity)
  have h2:1≤(1+(u+u^2)+(u+u^2)^2/2)*(1-u):=by
   have h3:0≤u^2*(1-u-u^2-u^3):=by
    refine ZW (sq_nonneg u) ?_
    have a1:u^2≤1/4:=by nlinarith
    have a2:u^3≤1/8:=by nlinarith [ZW h (sq_nonneg u)]
    linarith
   nlinarith
  exact h2.trans (ZD this (by linarith))
def sum_dev_aux {r:ℝ} (hr:0 < r) {m:ℕ} (hm:1≤ m) (s σ:ℝ) (hσ:σ=1∨σ=-1):
  expSeq r {a | σ*r/(2*√m)*(m/r+σ*(2*s*√m/r))≤σ*r/(2*√m)*∑ i∈ZH m,a i}≤
   ZG (ZI (1/4-s)):=by
 have hy:1≤√(m:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hm)
 have ey:(m:ℝ)=√(m:ℝ)^2:=(ZL (ZJ m)).symm
 have hσ2:σ^2=1:=by rcases hσ with h | h<;>rw[h]<;>norm_num
 have hσ1:σ≤1:=by rcases hσ with h | h<;>rw[h]<;>norm_num
 have hu:σ/(2*√(m:ℝ))≤1/2:=by
  rw[ZX (by positivity)];linarith
 have hθ:σ*r/(2*√(m:ℝ)) < r:=by
  have:σ*r/(2*√(m:ℝ))=σ/(2*√(m:ℝ))*r:=by ring
  rw[this];nlinarith
 refine (h2_chernoff (expSeq r) (f:=fun a=>∑ i∈ZH m,a i) (by fun_prop) _ _).trans ?_
 rw[sum_mgf hr hθ m,←ZS (Real.exp_pos _).le]
 refine ZK ?_
 have e1:r/(r-σ*r/(2*√(m:ℝ)))=1/(1-σ/(2*√(m:ℝ))):=by
  rw[show r-σ*r/(2*√(m:ℝ))=r*(1-σ/(2*√(m:ℝ))) by ring]
  rw[←div_div,div_self hr.ne']
 have h0:0≤1/(1-σ/(2*√(m:ℝ))):=div_nonneg zero_le_one (by linarith)
 rw[e1]
 refine (ZC (ZO h0 (inv_le_exp hu) m) (Real.exp_pos _).le).trans ?_
 rw[←Real.exp_nat_mul,←Real.exp_add]
 refine Real.exp_le_exp.2 (le_of_eq ?_)
 generalize √(m:ℝ)=y at*
 rw[ey]
 have hy0:y≠0:=by linarith
 have hr0:r≠0:=hr.ne'
 field_simp
 ring_nf
 rw[hσ2]
 ring
def sum_dev {r:ℝ} (hr:0 < r) {m:ℕ} (hm:1≤ m) (s:ℝ):
  expSeq r {a | m/r+2*s*√m/r≤∑ i∈ZH m,a i}≤ZG (ZI (1/4-s))∧
  expSeq r {a | ∑ i∈ZH m,a i≤ m/r-2*s*√m/r}≤ZG (ZI (1/4-s)):=by
 have hy:0 < √(m:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hm)
 have hp:0 < r/(2*√(m:ℝ)):=by positivity
 constructor
 ·refine (measure_mono fun a ha=>?_).trans (sum_dev_aux hr hm s 1 (Or.inl rfl))
  have ha:m/r+2*s*√m/r≤∑ i∈ZH m,a i:=ha
  show 1*r/(2*√m)*(m/r+1*(2*s*√m/r))≤1*r/(2*√m)*∑ i∈ZH m,a i
  rw[one_mul,one_mul]
  exact ZC ha hp.le
 ·refine (measure_mono fun a ha=>?_).trans (sum_dev_aux hr hm s (-1) (Or.inr rfl))
  have ha:∑ i∈ZH m,a i≤ m/r-2*s*√m/r:=ha
  show -1*r/(2*√m)*(m/r+-1*(2*s*√m/r))≤-1*r/(2*√m)*∑ i∈ZH m,a i
  have:=ZC ha hp.le
  have e:∀x:ℝ,-1*r/(2*√(m:ℝ))*x=-(r/(2*√(m:ℝ))*x):=fun x=>by ring
  rw[e,e,neg_le_neg_iff]
  refine this.trans (le_of_eq (by ring))
end DL.H5
namespace DL.H5
def gf_comm (K N:ℕ):gf K N=gf N K:=by unfold gf;ring
end DL.H5
namespace DL
def shape_gain {x y z:ℝ} (hx:0 < x) (hy:0 < y) (hz:0≤z) (hzx:z≤x):
  (z+y)^2+(x^2-z^2)*(1+y/x)+(x^2-z^2)^2*y/(4*x^3)≤(x+y)^2:=by
 have e:(x+y)^2-(z+y)^2-(x^2-z^2)*(1+y/x)=y*(x-z)^2/x:=by field_simp;ring
 have h:(x^2-z^2)^2*y/(4*x^3)≤y*(x-z)^2/x:=by
  rw[ZDx (by positivity) hx]
  have h1:(x+z)^2≤4*x^2:=by nlinarith
  calc
   (x^2-z^2)^2*y*x=(y*(x-z)^2*x)*(x+z)^2:=by ring
   _≤(y*(x-z)^2*x)*(4*x^2):=ZC h1 (by positivity)
   _=_:=by ring
 linarith
def scale_le {x y σ:ℝ} (hx:1≤x) (hy:1≤y) (hσ:0 < σ)
  (h:σ^3*(x*y)=(x+y)^4):σ≤2*(x+y):=by
 have hp:0 < x*y:=by positivity
 rw[←ZV hσ.le (by positivity) three_ne_zero]
 refine ZR ?_ hp
 rw[h]
 have h2:x+y≤8*(x*y):=by nlinarith
 calc
  (x+y)^4=(x+y)^3*(x+y):=by ring
  _≤(x+y)^3*(8*(x*y)):=ZC h2 (by positivity)
  _=_:=by ring
def scale_half {x y z σ τ:ℝ} (hx:0 < x) (hy:0 < y) (hz:0 < z) (hσ:0 < σ) (hτ:0 < τ)
  (hzx:z≤x) (hh:x^2≤2*z^2) (h:σ^3*(x*y)=(x+y)^4) (h':τ^3*(z*y)=(z+y)^4):
  τ≤2*σ:=by
 have hxz:x≤2*z:=by nlinarith
 rw[←ZV hτ.le (by positivity) three_ne_zero]
 refine ZR ?_ (show 0 < z*y by positivity)
 rw[h']
 calc
  (z+y)^4≤(x+y)^4:=ZO (by positivity) (by linarith) 4
  _=σ^3*(x*y):=h.symm
  _≤σ^3*((2*z)*y):=by gcongr
  _≤(2*σ)^3*(z*y):=by
   have:0≤σ^3*(z*y):=by positivity
   nlinarith
set_option maxHeartbeats 1600000 in
def exit_real {x y z σ τ s c S T:ℝ} (hx:1≤x) (hy:1≤y) (hz:1≤z) (hzx:z≤x)
  (hσ:0 < σ) (hτ:0 < τ) (hs:1≤ s)
  (h:σ^3*(x*y)=(x+y)^4) (h':τ^3*(z*y)=(z+y)^4) (hc:c=1+y/x)
  (hxs:2176*s < x) (hys:2176*s < y)
  (h1:(x+y)^2-s*σ≤S+T) (h2:T≤(z+y)^2+s*τ)
  (h3:S≤c*(x^2-z^2+1)+4*c*(x^2-z^2+1)*(c/(2*σ))+4*(s*σ)):
  (x^2-z^2)^2*y≤144*(s*σ)*x^3∧(z+y)^2-16*(s*σ)≤T:=by
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have hz0:0 < z:=by linarith
 have hs0:0 < s:=by linarith
 set k:=x^2-z^2 with hk
 have hk0:0≤k:=by nlinarith
 have hc0:0 < c:=by rw[hc];positivity
 have hcx:c*x=x+y:=by rw[hc];field_simp
 obtain ⟨A,hA⟩:∃A,A=y/x^3:=⟨_,rfl⟩
 have hA0:0 < A:=by rw[hA];positivity
 have hAx:A*x^3=y:=by rw[hA];field_simp
 have hcA:c^4=σ^3*A:=by
  have:c^4*(x^4)=σ^3*A*x^4:=by
   calc
    c^4*x^4=(c*x)^4:=by ring
    _=σ^3*(x*y):=by rw[hcx,h]
    _=σ^3*(x*(A*x^3)):=by rw[hAx]
    _=_:=by ring
  exact mul_right_cancel₀ (by positivity) this
 have hc1:1≤c:=by rw[hc];exact le_add_of_nonneg_right (by positivity)
 have hA1:A≤c:=by
  have:A≤y/x:=by
   rw[hA];exact div_le_div_of_nonneg_left hy0.le hx0 (by nlinarith [mul_pos hx0 hx0])
  rw[hc];linarith
 have hcσ:c≤σ:=by
  rw[←ZV hc0.le hσ.le three_ne_zero]
  refine ZR ?_ hc0
  calc
   c^3*c=σ^3*A:=by rw[←hcA];ring
   _≤σ^3*c:=ZC hA1 (by positivity)
 have g:=shape_gain hx0 hy0 hz0.le hzx
 rw[←hk,←hc] at g
 have hAk:k^2*y/(4*x^3)=A*k^2/4:=by rw[hA];field_simp
 rw[hAk] at g
 have hq:2*(k*(c^2/σ))≤A*k^2/8+8*σ:=by
  have e:8*σ=8*(c^2/σ)^2/A:=by
   have:(c^2/σ)^2=σ*A:=by
    rw[div_pow,show (c^2)^2=c^4 by ring,hcA];field_simp
   rw[this];field_simp
  rw[e]
  have:0≤(A*k/8-(c^2/σ))^2*(8/A):=by positivity
  have e2:(A*k/8-(c^2/σ))^2*(8/A)=A*k^2/8+8*(c^2/σ)^2/A-2*(k*(c^2/σ)):=by
   field_simp;ring
  linarith
 have hS:S≤c*k+A*k^2/8+15*(s*σ):=by
  have e:4*c*(k+1)*(c/(2*σ))=2*(k*(c^2/σ))+2*c*(c/σ):=by field_simp;ring
  have e1:c/σ≤1:=by rw[div_le_one hσ];exact hcσ
  have e2:2*c*(c/σ)≤2*c:=mul_le_of_le_one_right (by positivity) e1
  have e3:σ≤ s*σ:=le_mul_of_one_le_left hσ.le hs
  rw[e] at h3
  linarith
 have key:A*k^2≤128*(s*σ)+8*(s*τ):=by linarith
 have hhalf:x^2≤2*z^2:=by
  by_contra hcon
  push Not at hcon
  have a1:=scale_le hx hy hσ h
  have a2:=scale_le hz hy hτ h'
  have b1:x*y/4≤A*k^2:=by
   have:(x^2/2)^2≤k^2:=ZO (by positivity) (by linarith) 2
   calc
    x*y/4=A*(x^2/2)^2:=by rw[←hAx];ring
    _≤A*k^2:=ZC this hA0.le
  have b2:s*σ≤ s*(2*(x+y)):=ZC a1 hs0.le
  have b3:s*τ≤ s*(2*(x+y)):=ZC (by linarith) hs0.le
  have b4:1088*(s*(x+y)) < x*y:=by
   have g1:=mul_lt_mul_of_pos_right hxs hy0
   have g2:=mul_lt_mul_of_pos_right hys hx0
   linarith
  linarith
 have hτσ:=scale_half hx0 hy0 hz0 hσ hτ hzx hhalf h h'
 have b3:s*τ≤ s*(2*σ):=ZC hτσ hs0.le
 refine ⟨?_,?_⟩
 ·have:A*k^2≤144*(s*σ):=by linarith
  calc
   k^2*y=(A*k^2)*x^3:=by rw[←hAx];ring
   _≤_:=ZD this (by positivity)
 ·have:0≤A*k^2:=by positivity
  linarith
def sqrt_defect {a b c d:ℝ} (ha:0 < a) (hb:0 < b) (hc:0 < c) (hd:0 < d):
  √((a+c)*(b+d))-√(a*b)-√(c*d)≤(a*d-b*c)^2/(√((a+c)*(b+d))*(a*d+b*c)):=by
 have hp:0 < √((a+c)*(b+d)):=Real.sqrt_pos.2 (by positivity)
 have hq:0 < a*d+b*c:=by positivity
 have e0:√((a+c)*(b+d))^2=(a+c)*(b+d):=ZL (by positivity)
 have e1:√(a*b)^2=a*b:=ZL (by positivity)
 have e2:√(c*d)^2=c*d:=ZL (by positivity)
 have e3:√(a*d)^2=a*d:=ZL (by positivity)
 have e4:√(b*c)^2=b*c:=ZL (by positivity)
 have e5:√(a*b)*√(c*d)=√(a*d)*√(b*c):=by
  rw[←Real.sqrt_mul (by positivity),←Real.sqrt_mul (by positivity)];congr 1;ring
 have p1:=ZAx (a*b)
 have p2:=ZAx (c*d)
 have p3:=ZAx (a*d)
 have p4:=ZAx (b*c)
 rw[ZBx (by positivity)]
 generalize √((a+c)*(b+d))=P at*
 generalize √(a*b)=q1 at*
 generalize √(c*d)=q2 at*
 generalize √(a*d)=q3 at*
 generalize √(b*c)=q4 at*
 have f1:P^2-(q1+q2)^2=(q3-q4)^2:=by nlinarith
 have f2:(P-(q1+q2))*P≤(q3-q4)^2:=by
  rcases le_total (q1+q2) P with h | h
  ·nlinarith [ZW (sub_nonneg.2 h) (add_nonneg p1 p2)]
  ·nlinarith [ZW (sub_nonneg.2 h) hp.le,sq_nonneg (q3-q4)]
 have f3:(q3-q4)^2*(a*d+b*c)≤(a*d-b*c)^2:=by
  rw[←e3,←e4]
  have:(q3^2-q4^2)^2=(q3-q4)^2*(q3+q4)^2:=by ring
  rw[this]
  exact ZC (by nlinarith [ZW p3 p4]) (sq_nonneg _)
 calc
  (P-q1-q2)*(P*(a*d+b*c))=(P-(q1+q2))*P*(a*d+b*c):=by ring
  _≤(q3-q4)^2*(a*d+b*c):=ZD f2 hq.le
  _≤_:=f3
def c_le_scale {x y σ:ℝ} (hx:1≤x) (hy:1≤y) (hσ:0 < σ)
  (h:σ^3*(x*y)=(x+y)^4):1+y/x≤σ:=by
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have e:1+y/x=(x+y)/x:=by field_simp
 rw[e,←ZV (by positivity) hσ.le three_ne_zero,div_pow,
  ZX (by positivity)]
 refine ZR ?_ hy0
 calc
  (x+y)^3*y≤(x+y)^3*((x+y)*x^2):=by
    refine ZC ?_ (by positivity)
    nlinarith [mul_pos hx0 hy0,one_le_pow₀ hx (n:=2)]
  _=(x+y)^4*x^2:=by ring
  _=σ^3*x^3*y:=by rw[←h];ring
def rate_conv {c σ s m p S:ℝ} (hc:0 < c) (hσ:0 < σ) (hs:0 < s) (hm:0≤ m)
  (hcσ:c≤σ) (hp:p=(1-c/(2*σ))/c)
  (hS:S≤(m*(1+c/(2*σ))+s/(c/(2*σ)))/p):
  S≤c*m+4*c*m*(c/(2*σ))+4*(s*σ):=by
 have hu:0 < c/(2*σ):=by positivity
 have hu1:c/(2*σ)≤1/2:=by rw[ZDx (by positivity) two_pos];linarith
 have e:s/(c/(2*σ))=2*(s*σ)/c:=by field_simp
 rw[e] at hS
 generalize c/(2*σ)=u at*
 have h1:0 < 1-u:=by linarith
 refine hS.trans ?_
 rw[hp,div_div_eq_mul_div,ZX h1]
 have e2:(m*(1+u)+2*(s*σ)/c)*c=c*m*(1+u)+2*(s*σ):=by field_simp
 rw[e2]
 have h2:0≤c*m*(u*(1-2*u)):=by
  have:0≤1-2*u:=by linarith
  positivity
 have h3:0≤(s*σ)*(1-2*u):=by
  have:0≤1-2*u:=by linarith
  positivity
 nlinarith
end DL
namespace DL
def sg_spec {X N:ℕ} (hX:1≤X) (hN:1≤N):
  0 < sg X N∧(sg X N)^3*(√(X:ℝ)*√(N:ℝ))=(√(X:ℝ)+√(N:ℝ))^4:=by
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX)
 have hy:0 < √(N:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hN)
 have hA:0 < (√(X:ℝ)+√(N:ℝ))^4/(√(X:ℝ)*√(N:ℝ)):=by positivity
 unfold sg
 refine ⟨Real.rpow_pos_of_pos hA _,?_⟩
 rw[←ZT,←Real.rpow_mul hA.le]
 norm_num
 field_simp
def gf_eq (X N:ℕ):gf X N=(X:ℝ)+N+2*√((X:ℝ)*N):=by
 unfold gf
 rw[Real.sqrt_mul (ZJ X),add_sq,ZL (ZJ X),
  ZL (ZJ N)]
 ring
def upper_one {X N:ℕ} (hX:1≤X) (hN:1≤N) (s:ℝ):
  wLaw {ω | gf X N+s*sg X N≤pot 0 0 (fun j i=>ω (j,i)) X N}
   ≤ZG (ZI (1/3-s)):=by
 obtain ⟨h1,h2⟩:=sg_spec hX hN
 rw[gf_eq]
 exact L71 hX hN h1 h2 (fun z h0 h1=>burkeLeft h0 h1 X N) s
def decay {κ:ℝ} (hκ:0 < κ) (M p:ℕ) {C:ℝ} (hC:0 < C):
  ∃n0:ℕ,∀n:ℕ,n0≤n→1≤n∧
   C*((n:ℝ)+1)^p*ZI (-(n:ℝ)^κ)≤(n:ℝ)^(-(M:ℝ)):=by
 have h1:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((M:ℝ)+p)/κ) 1 one_pos
 have h2:Tendsto (fun n:ℕ=>(n:ℝ)^κ) atTop atTop:=
  (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
 have h3:=(h1.comp h2).eventually (gt_mem_nhds (show 0 < 1/(C*2^p) by positivity))
 obtain ⟨n0,hn0⟩:=eventually_atTop.1 h3
 refine ⟨max n0 1,fun n hn=>?_⟩
 have hn1:1≤n:=ZU (le_max_right _ _) hn
 refine ⟨hn1,?_⟩
 have h:=hn0 n (ZU (le_max_left _ _) hn)
 have hr:(1:ℝ)≤n:=by exact_mod_cast hn1
 have hr0:(0:ℝ) < n:=by linarith
 simp only[Function.comp] at h
 rw[←Real.rpow_mul hr0.le,show κ*(((M:ℝ)+p)/κ)=(M:ℝ)+p by field_simp,
  Real.rpow_add hr0,neg_mul,one_mul,ZT,ZT,
  lt_div_iff₀ (by positivity)] at h
 rw[Real.rpow_neg hr0.le,ZT,le_inv_comm₀ (by positivity) (by positivity),
  ←one_div,ZBx (by positivity)]
 have h5:((n:ℝ)+1)^p≤2^p*(n:ℝ)^p:=by
  rw[←mul_pow];exact ZO (by positivity) (by linarith) p
 have hE:=Real.exp_pos (-(n:ℝ)^κ)
 calc
  (n:ℝ)^M*(C*((n:ℝ)+1)^p*ZI (-(n:ℝ)^κ))
   ≤(n:ℝ)^M*(C*(2^p*(n:ℝ)^p)*ZI (-(n:ℝ)^κ)):=by gcongr
  _=(n:ℝ)^M*(n:ℝ)^p*ZI (-(n:ℝ)^κ)*(C*2^p):=by ring
  _≤1:=h.le
def union_two {α:Type*} [MeasurableSpace α] (μ:Measure α) (n:ℕ) (E:ℕ→ℕ→ Set α)
  {p:ℝ} (hp:0≤p) (h:∀X N,X≤n→ N≤n→μ (E X N)≤ZG p):
  μ {ω | ∃X N,X≤n∧N≤n∧ω∈E X N}≤ZG (((n:ℝ)+1)^2*p):=by
 have hs:{ω | ∃X N,X≤n∧N≤n∧ω∈E X N}⊆
   ⋃ q∈ZH (n+1)×ˢ ZH (n+1),E q.1 q.2:=by
  rintro ω ⟨X,N,hX,hN,hω⟩
  simp only[mem_iUnion]
  exact ⟨(X,N),by simp;omega,hω⟩
 refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
 refine (Finset.sum_le_sum (g:=fun _=>ZG p) fun q hq=>?_).trans ?_
 ·simp only[Finset.mem_product,Finset.mem_range] at hq
  exact h q.1 q.2 (by omega) (by omega)
 ·rw[Finset.sum_const,Finset.card_product,Finset.card_range,nsmul_eq_mul,
   ZS (by positivity),←ENNReal.ofReal_natCast]
  refine le_of_eq ?_
  congr 2
  push_cast;ring
def conc_upper:∀κ:ℝ,0 < κ→∀M:ℕ,∃n0:ℕ,∀n:ℕ,n0≤n→
  wLaw {ω | ∃X N:ℕ,1≤X∧X≤n∧1≤N∧N≤n∧
   (n:ℝ)^κ*sg X N < pot 0 0 (fun j i=>ω (j,i)) X N-gf X N}
   ≤ZG ((n:ℝ)^(-(M:ℝ))):=by
 intro κ hκ M
 obtain ⟨n0,h0⟩:=decay hκ M 2 (Real.exp_pos (1/3))
 refine ⟨n0,fun n hn=>?_⟩
 have hd:=(h0 n hn).2
 let E:ℕ→ℕ→ Set (ℕ×ℕ→ℝ):=fun X N=>{ω | 1≤X∧1≤N∧
  gf X N+(n:ℝ)^κ*sg X N≤pot 0 0 (fun j i=>ω (j,i)) X N}
 have hE:∀X N,X≤n→ N≤n→ wLaw (E X N)≤ZG (ZI (1/3-(n:ℝ)^κ)):=by
  intro X N _ _
  by_cases hX:1≤X
  ·by_cases hN:1≤N
   ·exact (measure_mono fun ω hω=>hω.2.2).trans (upper_one hX hN _)
   ·have:E X N=∅:=by ext ω;simp[E,hN]
    rw[this];simp
  ·have:E X N=∅:=by ext ω;simp[E,hX]
   rw[this];simp
 refine (measure_mono ?_).trans ((union_two wLaw n E (Real.exp_pos _).le hE).trans
  (ZK ?_))
 ·rintro ω ⟨X,N,h1,h2,h3,h4,h5⟩
  exact ⟨X,N,h2,h4,h1,h3,by linarith⟩
 ·refine ZU (le_of_eq ?_) hd
  rw[sub_eq_add_neg,Real.exp_add];ring
def shift_mp (j0 i0:ℕ):
  ZE (fun (w:ℕ×ℕ→ℝ) (p:ℕ×ℕ)=>w (p.1+j0,p.2+i0)) wLaw wLaw:=by
 have:=ZA one_pos
 have hm:Measurable (fun (w:ℕ×ℕ→ℝ) (p:ℕ×ℕ)=>w (p.1+j0,p.2+i0)):=by fun_prop
 refine ⟨hm,Measure.eq_infinitePi _ fun s t ht=>?_⟩
 rw[Measure.map_apply hm (.pi s.countable_toSet fun j _=>ht j)]
 have hinj:Function.Injective fun p:ℕ×ℕ=>(p.1+j0,p.2+i0):=by
  intro p q h
  simp only[Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)
 have e:(fun (w:ℕ×ℕ→ℝ) (p:ℕ×ℕ)=>w (p.1+j0,p.2+i0)) ⁻¹' (Set.pi s t)=
   Set.pi (s.map ⟨_,hinj⟩:Finset (ℕ×ℕ)) (fun k=>t (k.1-j0,k.2-i0)):=by
  ext w
  simp only[Set.mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_map,
   Function.Embedding.coeFn_mk]
  constructor
  ·rintro h _ ⟨q,hq,rfl⟩
   simpa using h q hq
  ·intro h q hq
   simpa using h _ ⟨q,hq,rfl⟩
 unfold wLaw
 rw[e,Measure.infinitePi_pi _ (fun j _=>ht _),Finset.prod_map]
 simp
def L50 {p q:ℝ} (hp:0 < p) (hq:0 < q):
  ZE (fun s:Fld=>s.2.2) (fieldLaw p q 1) wLaw:=by
 have:=L74 hp
 have:=L74 hq
 exact (measurePreserving_snd (μ:=expSeq q) (ν:=wLaw)).comp
   (measurePreserving_snd (μ:=expSeq p) (ν:=(expSeq q).prod wLaw))
def L51 {p q:ℝ} (hp:0 < p) (hq:0 < q):
  ZE (fun s:Fld=>s.1) (fieldLaw p q 1) (expSeq p):=by
 have:=L74 hp
 have:=L74 hq
 exact measurePreserving_fst (μ:=expSeq p) (ν:=(expSeq q).prod wLaw)
def L48 {p q:ℝ} (hp:0 < p) (hq:0 < q):
  ZE (fun s:Fld=>s.2.1) (fieldLaw p q 1) (expSeq q):=by
 have:=L74 hp
 have:=L74 hq
 exact (measurePreserving_fst (μ:=expSeq q) (ν:=wLaw)).comp
   (measurePreserving_snd (μ:=expSeq p) (ν:=(expSeq q).prod wLaw))
def sum_upper {p u:ℝ} (hp:0 < p) (hu:0 < u) (hu1:u≤1/2) (m:ℕ) (s:ℝ):
  expSeq p {a | ((m:ℝ)*(1+u)+s/u)/p≤∑ i∈ZH m,a i}
   ≤ZG (ZI (-s)):=by
 have:=ZA hp
 have hf:Measurable fun a:ℕ→ℝ=>∑ i∈ZH m,a i:=
  Finset.measurable_sum _ fun i _=>ZZ i
 have h:=h2_chernoff (expSeq p) hf (p*u) (((m:ℝ)*(1+u)+s/u)/p)
 have hpu:0 < p*u:=by positivity
 have e:∫⁻ a,ZG (ZI ((p*u)*∑ i∈ZH m,a i)) ∂expSeq p
   =ZG ((1/(1-u))^m):=by
  have e1:∀a:ℕ→ℝ,ZG (ZI ((p*u)*∑ i∈ZH m,a i))
    =∏ i∈ZH m,ZG (ZI ((p*u)*a i)):=by
   intro a
   rw[Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg fun i _=>(Real.exp_pos _).le]
  simp_rw[e1]
  have hind:iIndepFun (fun (i:ℕ) (a:ℕ→ℝ)=>ZG (ZI ((p*u)*a i)))
    (expSeq p):=by
   unfold expSeq
   exact iIndepFun_infinitePi (P:=fun _:ℕ=>ZB p)
    (X:=fun _ x=>ZG (ZI ((p*u)*x)))
    (fun _=>(by fun_prop:Measurable fun x:ℝ=>ZI ((p*u)*x)).ennreal_ofReal)
  rw[lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
   (fun i=>(by fun_prop:Measurable fun a:ℕ→ℝ=>ZI ((p*u)*a i)).ennreal_ofReal)]
  have e2:∀i:ℕ,∫⁻ a,ZG (ZI ((p*u)*a i)) ∂expSeq p
    =ZG (1/(1-u)):=by
   intro i
   have hmp:=measurePreserving_eval_infinitePi (fun _:ℕ=>ZB p) i
   have hg:Measurable fun x:ℝ=>ZG (ZI ((p*u)*x)):=
    (by fun_prop:Measurable fun x:ℝ=>ZI ((p*u)*x)).ennreal_ofReal
   have:=hmp.lintegral_comp hg
   refine this.trans ?_
   rw[L35 hp (by nlinarith)]
   congr 1
   have:1-u≠0:=by linarith
   field_simp
  simp_rw[e2]
  rw[Finset.prod_const,Finset.card_range,ENNReal.ofReal_pow (by
   have:0 < 1-u:=by linarith
   positivity)]
 rw[e,←ZS (Real.exp_pos _).le] at h
 refine (measure_mono fun a ha=>?_).trans (h.trans (ZK ?_))
 ·exact ZC ha hpu.le
 ·have h1u:0 < 1-u:=by linarith
  rw[h2_pow_exp (by positivity),←Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hl:Real.log (1/(1-u))≤u+u^2:=by
   have h3:=Real.log_le_sub_one_of_pos (show 0 < 1/(1-u)*ZI (-u) by positivity)
   rw[Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at h3
   have h4:ZI (-u)≤1-u+u^2/2:=by
    have:=Real.exp_bound_div_one_sub_of_interval hu.le (by linarith)
    have h5:=Real.quadratic_le_exp_of_nonneg hu.le
    rw[Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by nlinarith)]
    refine ZU ?_ h5
    rw[inv_le_iff_one_le_mul₀ (by nlinarith)]
    nlinarith [pow_nonneg hu.le 3,pow_nonneg hu.le 4]
   have h6:1/(1-u)*ZI (-u)≤1+u^2:=by
    rw[one_div,inv_mul_le_iff₀ h1u]
    nlinarith [pow_nonneg hu.le 3]
   linarith
  have hm:=ZC hl (ZJ (α:=ℝ) m)
  have e3:p*u*((((m:ℝ)*(1+u)+s/u))/p)=m*(u+u^2)+s:=by field_simp
  rw[e3]
  linarith
end DL
namespace DL
def L143 {a b P Q σ τ:ℝ} (hP:0 < P) (hQ:0 < Q) (hσ:0 < σ) (hτ:0 < τ)
  (a1:0.49*P≤a) (a2:a≤0.55*P) (b1:0.49*Q≤b) (b2:b≤0.55*Q)
  (h:σ^3*(√P*√Q)=(√P+√Q)^4) (h':τ^3*(√a*√b)=(√a+√b)^4):τ≤0.9*σ:=by
 have hx:0 < √P:=Real.sqrt_pos.2 hP
 have hy:0 < √Q:=Real.sqrt_pos.2 hQ
 have ex:√P^2=P:=ZL hP.le
 have ey:√Q^2=Q:=ZL hQ.le
 have xa1:0.7*√P≤√a:=Real.le_sqrt_of_sq_le (by rw[mul_pow,ex];norm_num;linarith)
 have xa2:√a≤0.742*√P:=Real.sqrt_le_iff.2 ⟨by positivity,by rw[mul_pow,ex];norm_num;linarith⟩
 have xb1:0.7*√Q≤√b:=Real.le_sqrt_of_sq_le (by rw[mul_pow,ey];norm_num;linarith)
 have xb2:√b≤0.742*√Q:=Real.sqrt_le_iff.2 ⟨by positivity,by rw[mul_pow,ey];norm_num;linarith⟩
 have pa:0 < √a:=lt_of_lt_of_le (by positivity) xa1
 have pb:0 < √b:=lt_of_lt_of_le (by positivity) xb1
 rw[←ZV hτ.le (by positivity) three_ne_zero]
 refine ZR ?_ (mul_pos pa pb)
 rw[h']
 have h1:(√a+√b)^4≤(0.742*(√P+√Q))^4:=
  ZO (by positivity) (by linarith) 4
 have h2:(0.7*√P)*(0.7*√Q)≤√a*√b:=mul_le_mul xa1 xb1 (by positivity) pa.le
 have h3:(0.9*σ)^3*((0.7*√P)*(0.7*√Q))≤(0.9*σ)^3*(√a*√b):=
  ZC h2 (by positivity)
 have h4:(0.9*σ)^3*((0.7*√P)*(0.7*√Q))=0.9^3*0.49*(√P+√Q)^4:=by rw[←h];ring
 have h5:(0.742*(√P+√Q))^4=0.742^4*(√P+√Q)^4:=by ring
 have h6:0≤(√P+√Q)^4:=by positivity
 rw[h4] at h3
 rw[h5] at h1
 refine h1.trans (ZU ?_ h3)
 exact ZD (by norm_num) h6
def exit_short {P Q k s σ:ℝ} (hP:1≤√P) (hQ:1≤√Q) (hk:0≤k) (hs:1≤ s)
  (hσ:0 < σ) (h:σ^3*(√P*√Q)=(√P+√Q)^4)
  (hx:1000000*s < √P) (hy:1000000*s < √Q)
  (hkk:k^2*√Q≤144*(s*σ)*√P^3):k≤P/20:=by
 have hP0:0 < P:=Real.sqrt_pos.1 (by linarith)
 have ex:√P^2=P:=ZL hP0.le
 have a1:=scale_le hP hQ hσ h
 have hx0:0 < √P:=by linarith
 have hy0:0 < √Q:=by linarith
 have b1:s*σ≤ s*(2*(√P+√Q)):=ZC a1 (by linarith)
 have g1:=mul_lt_mul_of_pos_right hx hy0
 have g2:=mul_lt_mul_of_pos_right hy hx0
 have g3:0 < √P*√Q:=mul_pos hx0 hy0
 have b2:144*(s*σ)≤√P*√Q/1000:=by linarith
 have b3:k^2*√Q≤(√P*√Q/1000)*√P^3:=
  hkk.trans (ZD b2 (by positivity))
 have b4:k^2≤(P/20)^2:=by
  refine ZR ?_ hy0
  refine b3.trans ?_
  have h0:0≤√P^4*√Q:=by positivity
  calc
   (√P*√Q/1000)*√P^3=√P^4*√Q/1000:=by ring
   _≤√P^4*√Q/400:=by linarith
   _=√P^4/400*√Q:=by ring
   _=(P/20)^2*√Q:=by rw[show √P^4=(√P^2)^2 by ring,ex];ring
 exact (ZV hk (by positivity) two_ne_zero).1 b4
set_option maxHeartbeats 1600000 in
def defect_real {P Q P2 Q2 k s σ σ2:ℝ} (hP:100≤P) (hQ:100≤Q)
  (p1:P/2≤P2) (p2:P2≤P/2+1/2) (q1:Q/2≤Q2) (q2:Q2≤Q/2+1/2)
  (hk:0≤k) (hk1:k≤P2/20) (hs:1≤ s) (hσ:0 < σ) (hσ2:0 < σ2) (hσσ:σ2≤σ)
  (h:σ^3*(√P*√Q)=(√P+√Q)^4) (hkk:k^2*√Q2≤144*(s*σ2)*√P2^3):
  √(P*Q)-√((P-P2+k)*(Q-Q2))-√((P2-k)*Q2)≤3000*(s*σ):=by
 have hx:1≤√P:=Real.one_le_sqrt.2 (by linarith)
 have hy:1≤√Q:=Real.one_le_sqrt.2 (by linarith)
 have hx0:0 < √P:=by linarith
 have hy0:0 < √Q:=by linarith
 have ex:√P^2=P:=ZL (by linarith)
 have ey:√Q^2=Q:=ZL (by linarith)
 have exy:√(P*Q)=√P*√Q:=Real.sqrt_mul (by linarith) _
 have hd:=sqrt_defect (a:=P-P2+k) (b:=Q-Q2) (c:=P2-k) (d:=Q2)
  (by linarith) (by linarith) (by linarith) (by linarith)
 have e1:(P-P2+k+(P2-k))*(Q-Q2+Q2)=P*Q:=by ring
 rw[e1,exy] at hd
 rw[exy]
 refine hd.trans ?_
 have e2:(P-P2+k)*Q2-(Q-Q2)*(P2-k)=P*(Q2-Q/2)-Q*(P2-P/2)+k*Q:=by ring
 rw[e2]
 have hPQ:0 < P*Q:=by positivity
 have l1:P*Q/5≤(P-P2+k)*Q2+(Q-Q2)*(P2-k):=by
  have t1:(0.49*P)*(0.5*Q)≤(P-P2+k)*Q2:=
   mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have t2:0≤(Q-Q2)*(P2-k):=ZW (by linarith) (by linarith)
  linarith
 have l2:(P*(Q2-Q/2)-Q*(P2-P/2)+k*Q)^2≤2*(k*Q)^2+(P+Q)^2/2:=by
  have t1:|P*(Q2-Q/2)-Q*(P2-P/2)|≤(P+Q)/2:=by
   rw[abs_le]
   have u1:0≤P*(Q2-Q/2):=ZW (by linarith) (by linarith)
   have u2:0≤Q*(P2-P/2):=ZW (by linarith) (by linarith)
   have u3:P*(Q2-Q/2)≤P*(1/2):=ZC (by linarith) (by linarith)
   have u4:Q*(P2-P/2)≤Q*(1/2):=ZC (by linarith) (by linarith)
   constructor<;>linarith
  have t2:(P*(Q2-Q/2)-Q*(P2-P/2))^2≤((P+Q)/2)^2:=
   sq_le_sq' (abs_le.1 t1).1 (abs_le.1 t1).2
  have t3:=sq_nonneg (P*(Q2-Q/2)-Q*(P2-P/2)-k*Q)
  linarith
 have hden:0 < √P*√Q*(P*Q/5):=by positivity
 have l3:(P*(Q2-Q/2)-Q*(P2-P/2)+k*Q)^2/(√P*√Q*((P-P2+k)*Q2+(Q-Q2)*(P2-k)))
   ≤(2*(k*Q)^2+(P+Q)^2/2)/(√P*√Q*(P*Q/5)):=
  div_le_div₀ (by positivity) l2 hden (ZC l1 (by positivity))
 refine l3.trans ?_
 rw[ZX hden]
 have hs0:0 < s:=by linarith
 have hsσ:0 < s*σ:=mul_pos hs0 hσ
 have m1:k^2*√Q≤288*(s*σ)*√P^3:=by
  have y2:√Q≤2*√Q2:=by
   refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
   rw[mul_pow,ZL (by linarith)];linarith
  have x2:√P2≤√P:=Real.sqrt_le_sqrt (by linarith)
  calc
   k^2*√Q≤k^2*(2*√Q2):=ZC y2 (by positivity)
   _=2*(k^2*√Q2):=by ring
   _≤2*(144*(s*σ2)*√P2^3):=by linarith
   _≤2*(144*(s*σ)*√P^3):=by
     have t1:√P2^3≤√P^3:=ZO (ZAx _) x2 3
     have t2:s*σ2≤ s*σ:=ZC hσσ hs0.le
     have t3:(s*σ2)*√P2^3≤(s*σ)*√P^3:=
      mul_le_mul t2 t1 (pow_nonneg (ZAx _) 3) hsσ.le
     linarith
   _=_:=by ring
 have m2:2*(k*Q)^2≤2880*(s*σ)*(√P*√Q*(P*Q/5)):=by
  calc
   2*(k*Q)^2=2*(k^2*√Q)*√Q^3:=by
     nth_rewrite 1 [←ey];ring
   _≤2*(288*(s*σ)*√P^3)*√Q^3:=
     ZD (by linarith) (pow_nonneg hy0.le 3)
   _=2880*(s*σ)*(√P*√Q*(√P^2*√Q^2/5)):=by ring
   _=_:=by rw[ex,ey]
 have m3:(P+Q)^2/2≤40*(s*σ)*(√P*√Q*(P*Q/5)):=by
  have a1:=scale_le hx hy hσ h
  have n1:√P+√Q≤2*(√P*√Q):=by nlinarith
  have n2:σ≤4*(√P*√Q):=by linarith
  have n3:(P+Q)^2≤(√P+√Q)^4:=by
   have:P+Q≤(√P+√Q)^2:=by nlinarith [mul_pos hx0 hy0]
   calc
    (P+Q)^2≤((√P+√Q)^2)^2:=ZO (by linarith) this 2
    _=_:=by ring
  rw[←h] at n3
  have n4:σ^2≤(4*(√P*√Q))^2:=ZO hσ.le n2 2
  have n5:σ≤ s*σ:=le_mul_of_one_le_left hσ.le hs
  calc
   (P+Q)^2/2≤σ*σ^2*(√P*√Q)/2:=by linarith
   _≤(s*σ)*(4*(√P*√Q))^2*(√P*√Q)/2:=by
     have t1:=mul_le_mul n5 n4 (sq_nonneg σ) hsσ.le
     have t2:=ZD t1 (mul_pos hx0 hy0).le
     linarith
   _=40*(s*σ)*(√P*√Q*(√P^2*√Q^2/5)):=by ring
   _=_:=by rw[ex,ey]
 have m4:0≤(s*σ)*(√P*√Q*(P*Q/5)):=by positivity
 linarith
def thin_real {x y σ s:ℝ} (hx:1≤x) (hy:1≤y) (hyx:y≤x) (hσ:0 < σ) (hs:1≤ s)
  (h:σ^3*(x*y)=(x+y)^4) (hys:y≤3000000*s):
  (x+y)^2-10^14*(s^2*σ)≤x^2-2*s*x:=by
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have hs0:0 < s:=by linarith
 have h1:x≤3000000*s*σ:=by
  rw[←ZV hx0.le (by positivity) three_ne_zero]
  have h2:x^3≤σ^3*y:=by
   refine ZR ?_ hx0
   calc
    x^3*x=x^4:=by ring
    _≤(x+y)^4:=ZO hx0.le (by linarith) 4
    _=σ^3*y*x:=by rw[←h];ring
  have h3:y≤(3000000*s)^3:=by
   have:(1:ℝ)≤3000000*s:=by linarith
   exact hys.trans (le_self_pow₀ this three_ne_zero)
  calc
   x^3≤σ^3*y:=h2
   _≤σ^3*(3000000*s)^3:=ZC h3 (by positivity)
   _=_:=by ring
 have h2:2*(x*y)+y^2+2*s*x≤9000002*(s*x):=by
  have t1:x*y≤x*(3000000*s):=ZC hys hx0.le
  have t2:y^2≤x*y:=by nlinarith
  linarith
 have h3:s*x≤ s*(3000000*s*σ):=ZC h1 hs0.le
 have h4:0≤ s^2*σ:=by positivity
 nlinarith
end DL
namespace DL
def GoodStart (ω:ℕ×ℕ→ℝ) (X N:ℕ) (s:ℝ):Prop:=
 (∃k < X,(k:ℝ)^2*√(N:ℝ)≤144*(s*sg X N)*√(X:ℝ)^3∧
  gf (X-k) N-16*(s*sg X N)≤pot 0 0 (fun j i=>ω (j,i+k)) (X-k) N)∨
 (∃l < N,(l:ℝ)^2*√(X:ℝ)≤144*(s*sg X N)*√(N:ℝ)^3∧
  gf X (N-l)-16*(s*sg X N)≤pot 0 0 (fun j i=>ω (j+l,i)) X (N-l))
def L95 (j0 i0 X N:ℕ):
  Measurable fun ω:ℕ×ℕ→ℝ=>pot 0 0 (fun j i=>ω (j+j0,i+i0)) X N:=
 (L90 X N).comp
  (measurable_const.prodMk (measurable_const.prodMk (shift_mp j0 i0).measurable))
def L80 (X N:ℕ) (s:ℝ):MeasurableSet {ω | GoodStart ω X N s}:=by
 have h1:∀k,Measurable fun ω:ℕ×ℕ→ℝ=>pot 0 0 (fun j i=>ω (j,i+k)) (X-k) N:=
  fun k=>L95 0 k (X-k) N
 have h2:∀l,Measurable fun ω:ℕ×ℕ→ℝ=>pot 0 0 (fun j i=>ω (j+l,i)) X (N-l):=
  fun l=>L95 l 0 X (N-l)
 unfold GoodStart
 simp only[setOf_or,setOf_exists,setOf_and]
 refine (MeasurableSet.iUnion fun k=>?_).union (MeasurableSet.iUnion fun l=>?_)
 ·exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
   (measurableSet_le ZP (h1 k)))
 ·exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
   (measurableSet_le ZP (h2 l)))
def union_one {α:Type*} [MeasurableSpace α] (μ:Measure α) (n:ℕ) (E:ℕ→ Set α)
  {p:ℝ} (hp:0≤p) (h:∀k < n,μ (E k)≤ZG p):
  μ (⋃ k∈ZH n,E k)≤ZG (n*p):=by
 refine (measure_biUnion_finset_le _ _).trans ?_
 refine (Finset.sum_le_sum (g:=fun _=>ZG p) fun q hq=>
  h q (Finset.mem_range.1 hq)).trans ?_
 rw[Finset.sum_const,Finset.card_range,nsmul_eq_mul,ZS (by positivity),
  ENNReal.ofReal_natCast]
def upper_shift {X N:ℕ} (hX:1≤X) (hN:1≤N) (j0 i0:ℕ) (s:ℝ):
  wLaw {ω | gf X N+s*sg X N≤pot 0 0 (fun j i=>ω (j+j0,i+i0)) X N}
   ≤ZG (ZI (1/3-s)):=by
 refine ZU (le_of_eq ?_) (upper_one hX hN s)
 exact (shift_mp j0 i0).measure_preimage
  (measurableSet_le ZP (L95 0 0 X N)).nullMeasurableSet
def exit_det {X N k:ℕ} (hX:1≤X) (hN:1≤N) (hk:k < X) {s σ τ p S T:ℝ} (hs:1≤ s)
  (hσ:0 < σ) (hτ:0 < τ)
  (h:σ^3*(√(X:ℝ)*√(N:ℝ))=(√(X:ℝ)+√(N:ℝ))^4)
  (h':τ^3*(√((X-k:ℕ):ℝ)*√(N:ℝ))=(√((X-k:ℕ):ℝ)+√(N:ℝ))^4)
  (hxs:2176*s < √(X:ℝ)) (hys:2176*s < √(N:ℝ))
  (hp:p=(1-(1+√(N:ℝ)/√(X:ℝ))/(2*σ))/(1+√(N:ℝ)/√(X:ℝ)))
  (h1:(√(X:ℝ)+√(N:ℝ))^2-s*σ≤S+T) (h2:T≤(√((X-k:ℕ):ℝ)+√(N:ℝ))^2+s*τ)
  (h3:S≤(((k+1:ℕ):ℝ)*(1+(1+√(N:ℝ)/√(X:ℝ))/(2*σ))+s/((1+√(N:ℝ)/√(X:ℝ))/(2*σ)))/p):
  (k:ℝ)^2*√(N:ℝ)≤144*(s*σ)*√(X:ℝ)^3∧(√((X-k:ℕ):ℝ)+√(N:ℝ))^2-16*(s*σ)≤T:=by
 have hx:1≤√(X:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hX)
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 have hz:1≤√((X-k:ℕ):ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast (by omega:1≤X-k))
 have hzx:√((X-k:ℕ):ℝ)≤√(X:ℝ):=Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le X k)
 have ek:√(X:ℝ)^2-√((X-k:ℕ):ℝ)^2=k:=by
  rw[ZL (ZJ _),ZL (ZJ _),Nat.cast_sub hk.le]
  ring
 have hc:=c_le_scale hx hy hσ h
 have hc0:0 < 1+√(N:ℝ)/√(X:ℝ):=by positivity
 have h4:=rate_conv hc0 hσ (by linarith) (ZJ _) hc hp h3
 have h5:=exit_real hx hy hz hzx hσ hτ hs h h' rfl hxs hys h1 h2
  (by rw[ek];push_cast at h4;exact h4)
 rw[ek] at h5
 exact h5
def good_start {X N:ℕ} (hX:1≤X) (hN:1≤N) {s:ℝ} (hs:1≤ s)
  (hxs:2176*s < √(X:ℝ)) (hys:2176*s < √(N:ℝ)):
  wLaw {ω | ¬ GoodStart ω X N s}≤ZG (4*((X:ℝ)+N)*ZI (-s)):=by
 obtain ⟨hσ,h⟩:=sg_spec hX hN
 obtain ⟨r,d,hr,hdσ,hd,hq0,hp0,hlow⟩:=L122 hX hN hσ h
  (fun z h0 h1=>burkeLeft h0 h1 X N)
 have hp:0 < 1-(r+d):=by linarith
 have hx:1≤√(X:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hX)
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 have h_sym:(sg X N)^3*(√(N:ℝ)*√(X:ℝ))=(√(N:ℝ)+√(X:ℝ))^4:=by
  rw[mul_comm √(N:ℝ),add_comm √(N:ℝ)];exact h
 have hc:=c_le_scale hx hy hσ h
 have hc':=c_le_scale hy hx hσ h_sym
 have hd':d=1/(2*sg X N):=by field_simp;linarith
 have ep:1-(r+d)=(1-(1+√(N:ℝ)/√(X:ℝ))/(2*sg X N))/(1+√(N:ℝ)/√(X:ℝ)):=by
  rw[hr,hd'];field_simp;ring
 have eq:r-d=(1-(1+√(X:ℝ)/√(N:ℝ))/(2*sg X N))/(1+√(X:ℝ)/√(N:ℝ)):=by
  rw[hr,hd'];field_simp;ring
 have hu:0 < (1+√(N:ℝ)/√(X:ℝ))/(2*sg X N):=by positivity
 have hv:0 < (1+√(X:ℝ)/√(N:ℝ))/(2*sg X N):=by positivity
 have hu1:(1+√(N:ℝ)/√(X:ℝ))/(2*sg X N)≤1/2:=by
  rw[ZDx (by positivity) two_pos];linarith
 have hv1:(1+√(X:ℝ)/√(N:ℝ))/(2*sg X N)≤1/2:=by
  rw[ZDx (by positivity) two_pos];linarith
 set u:=(1+√(N:ℝ)/√(X:ℝ))/(2*sg X N) with hudef
 set v:=(1+√(X:ℝ)/√(N:ℝ))/(2*sg X N) with hvdef
 have m0:=L50 hp hq0
 have m1:=L51 hp hq0
 have m2:=L48 hp hq0
 set μ:=fieldLaw (1-(r+d)) (r-d) 1 with hμ
 let E0:Set Fld:={q | pot q.1 q.2.1 (fun j i=>q.2.2 (j,i)) X N≤(X:ℝ)+N+2*√((X:ℝ)*N)-s*sg X N}
 let A:ℕ→ Set Fld:=fun k=>(fun q:Fld=>q.2.2) ⁻¹'
  {ω | gf (X-k) N+s*sg (X-k) N≤pot 0 0 (fun j i=>ω (j+0,i+k)) (X-k) N}
 let B:ℕ→ Set Fld:=fun k=>(fun q:Fld=>q.1) ⁻¹'
  {a | (((k+1:ℕ):ℝ)*(1+u)+s/u)/(1-(r+d))≤∑ i∈ZH (k+1),a i}
 let A':ℕ→ Set Fld:=fun l=>(fun q:Fld=>q.2.2) ⁻¹'
  {ω | gf X (N-l)+s*sg X (N-l)≤pot 0 0 (fun j i=>ω (j+l,i+0)) X (N-l)}
 let B':ℕ→ Set Fld:=fun l=>(fun q:Fld=>q.2.1) ⁻¹'
  {a | (((l+1:ℕ):ℝ)*(1+v)+s/v)/(r-d)≤∑ i∈ZH (l+1),a i}
 have hsum:∀m:ℕ,Measurable fun a:ℕ→ℝ=>∑ i∈ZH m,a i:=
  fun m=>Finset.measurable_sum _ fun i _=>ZZ i
 have hex:ZI (1/3-s)≤2*ZI (-s):=by
  rw[sub_eq_add_neg,Real.exp_add]
  refine ZD ?_ (Real.exp_pos _).le
  have:=Real.exp_bound_div_one_sub_of_interval (x:=1/3) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith
 have hEs:=Real.exp_pos (-s)
 have bA:∀k < X,μ (A k)≤ZG (2*ZI (-s)):=fun k hk=>by
  rw[m0.measure_preimage (measurableSet_le ZP
   (L95 0 k (X-k) N)).nullMeasurableSet]
  exact (upper_shift (by omega) hN 0 k s).trans (ZK hex)
 have bA':∀l < N,μ (A' l)≤ZG (2*ZI (-s)):=fun l hl=>by
  rw[m0.measure_preimage (measurableSet_le ZP
   (L95 l 0 X (N-l))).nullMeasurableSet]
  exact (upper_shift hX (by omega) l 0 s).trans (ZK hex)
 have bB:∀k < X,μ (B k)≤ZG (ZI (-s)):=fun k hk=>by
  rw[m1.measure_preimage (measurableSet_le ZP (hsum _)).nullMeasurableSet]
  exact sum_upper hp hu hu1 (k+1) s
 have bB':∀l < N,μ (B' l)≤ZG (ZI (-s)):=fun l hl=>by
  rw[m2.measure_preimage (measurableSet_le ZP (hsum _)).nullMeasurableSet]
  exact sum_upper hq0 hv hv1 (l+1) s
 have hcompl:{ω | ¬ GoodStart ω X N s}={ω | GoodStart ω X N s}ᶜ:=by ext ω;simp
 rw[hcompl,←m0.measure_preimage (L80 X N s).compl.nullMeasurableSet]
 have hsub:(fun q:Fld=>q.2.2) ⁻¹' {ω | GoodStart ω X N s}ᶜ⊆
   E0∪((⋃ k∈ZH X,A k)∪(⋃ k∈ZH X,B k))∪
    ((⋃ l∈ZH N,A' l)∪(⋃ l∈ZH N,B' l)):=by
  intro q hq
  by_contra hcon
  simp only[mem_union,mem_iUnion,not_or,not_exists,Finset.mem_range] at hcon
  obtain ⟨⟨c0,cA,cB⟩,cA',cB'⟩:=hcon
  apply hq
  have c0':(√(X:ℝ)+√(N:ℝ))^2-s*sg X N < pot q.1 q.2.1 (fun j i=>q.2.2 (j,i)) X N:=by
   have e:=gf_eq X N
   unfold gf at e
   rw[e]
   exact not_le.1 c0
  obtain ⟨X',rfl⟩:∃X',X=X'+1:=⟨X-1,by omega⟩
  obtain ⟨N',rfl⟩:∃N',N=N'+1:=⟨N-1,by omega⟩
  rcases exists_exit q.1 q.2.1 (fun j i=>q.2.2 (j,i)) (X'+N') X' N' rfl with
   ⟨k,hk,hle⟩ | ⟨l,hl,hle⟩
  ·left
   obtain ⟨hτ,h'⟩:=sg_spec (show 1≤X'+1-k by omega) hN
   have g1:pot 0 0 (fun j i=>q.2.2 (j,i+k)) (X'+1-k) (N'+1)
     ≤gf (X'+1-k) (N'+1)+s*sg (X'+1-k) (N'+1):=by
    by_contra hh
    exact cA k hk (not_le.1 hh).le
   have g2:∑ i∈ZH (k+1),q.1 i≤(((k+1:ℕ):ℝ)*(1+u)+s/u)/(1-(r+d)):=by
    by_contra hh
    exact cB k hk (not_le.1 hh).le
   refine ⟨k,hk,exit_det hX hN hk hs hσ hτ h h' hxs hys ep (c0'.le.trans hle) g1 g2⟩
  ·right
   obtain ⟨hτ,h'⟩:=sg_spec hX (show 1≤N'+1-l by omega)
   rw[mul_comm √((X'+1:ℕ):ℝ),add_comm √((X'+1:ℕ):ℝ)] at h'
   have g1:pot 0 0 (fun j i=>q.2.2 (j+l,i)) (X'+1) (N'+1-l)
     ≤gf (X'+1) (N'+1-l)+s*sg (X'+1) (N'+1-l):=by
    by_contra hh
    exact cA' l hl (not_le.1 hh).le
   have g2:∑ i∈ZH (l+1),q.2.1 i≤(((l+1:ℕ):ℝ)*(1+v)+s/v)/(r-d):=by
    by_contra hh
    exact cB' l hl (not_le.1 hh).le
   unfold gf at g1
   rw[add_comm √((X'+1:ℕ):ℝ)] at g1 c0'
   refine ⟨l,hl,?_⟩
   unfold gf
   rw[add_comm √((X'+1:ℕ):ℝ)]
   exact (exit_det hN hX hl hs hσ hτ h_sym h' hys hxs eq (c0'.le.trans hle) g1 g2)
 refine (measure_mono hsub).trans ?_
 have t0:μ E0≤ZG (ZI (-s)):=hlow s
 have t1:=union_one μ X A (by positivity) bA
 have t2:=union_one μ X B hEs.le bB
 have t3:=union_one μ N A' (by positivity) bA'
 have t4:=union_one μ N B' hEs.le bB'
 have hXr:(1:ℝ)≤X:=by exact_mod_cast hX
 calc
  _≤(ZG (ZI (-s))+(ZG (X*(2*ZI (-s)))+ZG (X*ZI (-s))))
    +(ZG (N*(2*ZI (-s)))+ZG (N*ZI (-s))):=
    (measure_union_le _ _).trans (ZY ((measure_union_le _ _).trans
     (ZY t0 ((measure_union_le _ _).trans (ZY t1 t2))))
     ((measure_union_le _ _).trans (ZY t3 t4)))
  _=ZG (ZI (-s)+(X*(2*ZI (-s))+X*ZI (-s))
    +(N*(2*ZI (-s))+N*ZI (-s))):=by
    rw[ENNReal.ofReal_add (by positivity) (by positivity),
     ENNReal.ofReal_add (by positivity) (by positivity),
     ENNReal.ofReal_add (by positivity) (by positivity),
     ENNReal.ofReal_add (by positivity) (by positivity)]
  _≤_:=ZK (by nlinarith [ZJ (α:=ℝ) N])
end DL
namespace DL
def pot_super {ω:ℕ→ℕ→ℝ} (hω:∀j i,0≤ω j i) (a b:ℕ):∀d c:ℕ,
  pot 0 0 ω a b+pot 0 0 (fun j i=>ω (j+b) (i+a)) c d≤pot 0 0 ω (a+c) (b+d):=by
 have z0:∀j,(0:ℝ)≤(0:ℕ→ℝ) j:=fun _=>le_rfl
 have zz:∀m,∑ k∈ZH m,(0:ℕ→ℝ) k=0:=fun m=>by simp
 intro d
 induction d with
 | zero=>
  intro c
  rw[L131 0 0 _ c,zz,add_zero,add_zero]
  exact L124 z0 hω b (by omega:a≤a+c)
 | succ d ihd=>
  intro c
  induction c with
  | zero=>
   rw[L130 0 0 _ (d+1),zz,add_zero,add_zero]
   exact L125 z0 hω a (by omega:b≤b+(d+1))
  | succ c ihc=>
   have h1:=ihd (c+1)
   rw[←add_assoc a c 1,←add_assoc b d 1,pot_rec 0 0 _ c d,pot_rec 0 0 _ (a+c) (b+d),
    show d+b=b+d by omega,show c+a=a+c by omega]
   rw[←add_assoc a c 1] at h1
   rw[←add_assoc b d 1] at ihc
   rcases le_total (pot 0 0 (fun j i=>ω (j+b) (i+a)) (c+1) d)
    (pot 0 0 (fun j i=>ω (j+b) (i+a)) c (d+1)) with h | h
   ·rw[max_eq_right h]
    linarith [le_max_right (pot 0 0 ω (a+c+1) (b+d)) (pot 0 0 ω (a+c) (b+d+1))]
   ·rw[max_eq_left h]
    linarith [le_max_left (pot 0 0 ω (a+c+1) (b+d)) (pot 0 0 ω (a+c) (b+d+1))]
def row_le_pot {ω:ℕ→ℕ→ℝ} (hω:∀j i,0≤ω j i) (X:ℕ) {N:ℕ} (hN:1≤N):
  ∑ i∈ZH X,ω 0 i≤pot 0 0 ω X N:=by
 have z0:∀j,(0:ℝ)≤(0:ℕ→ℝ) j:=fun _=>le_rfl
 refine ZU ?_ (L125 z0 hω X hN)
 unfold pot
 have:(0:ℝ)≤∑ k∈ZH 1,(0:ℕ→ℝ) k:=by simp
 refine ZU (Finset.sum_le_sum fun i _=>?_) (le_add_of_nonneg_left this)
 change ω 0 i≤ω 0 i+max _ 0
 exact le_add_of_nonneg_right (le_max_right _ _)
def col_le_pot {ω:ℕ→ℕ→ℝ} (hω:∀j i,0≤ω j i) {X:ℕ} (hX:1≤X) (N:ℕ):
  ∑ j∈ZH N,ω j 0≤pot 0 0 ω X N:=by
 rw[L128]
 exact row_le_pot (fun j i=>hω i j) N hX
def sg_comm (X N:ℕ):sg X N=sg N X:=by
 unfold sg;rw[mul_comm √(X:ℝ),add_comm √(X:ℝ)]
def gf_comm (X N:ℕ):gf X N=gf N X:=by
 unfold gf;rw[add_comm]
def step_nat {X N k:ℕ} {s:ℝ} (hs:1≤ s) (hx:3000000*s < √(X:ℝ)) (hy:3000000*s < √(N:ℝ))
  (hk:(k:ℝ)^2*√((N-N/2:ℕ):ℝ)≤144*(s*sg (X-X/2) (N-N/2))*√((X-X/2:ℕ):ℝ)^3)
  (hkX:k < X-X/2):
  sg (X-X/2) (N-N/2)≤ sg X N∧sg (X/2+k) (N/2)≤0.9*sg X N∧
  gf X N-6000*(s*sg X N)≤gf (X/2+k) (N/2)+gf (X-X/2-k) (N-N/2):=by
 have big:∀Z:ℕ,3000000*s < √(Z:ℝ)→(1000:ℝ)≤Z∧1000000*s < √((Z-Z/2:ℕ):ℝ)∧
   1≤√((Z-Z/2:ℕ):ℝ)∧((Z-Z/2:ℕ):ℝ)=(Z:ℝ)-(Z/2:ℕ)∧
   (Z:ℝ)/2≤((Z-Z/2:ℕ):ℝ)∧((Z-Z/2:ℕ):ℝ)≤(Z:ℝ)/2+1/2:=by
  intro Z hZ
  have e:√(Z:ℝ)^2=Z:=ZL (ZJ Z)
  have e1:((Z-Z/2:ℕ):ℝ)=(Z:ℝ)-(Z/2:ℕ):=by rw[Nat.cast_sub (Nat.div_le_self Z 2)]
  have e2:((2*(Z/2):ℕ):ℝ)≤Z:=by exact_mod_cast Nat.mul_div_le Z 2
  have e3:(Z:ℝ)≤((2*(Z/2)+1:ℕ):ℝ):=by exact_mod_cast (by omega:Z≤2*(Z/2)+1)
  push_cast at e2 e3
  have h2:(Z:ℝ)/2≤((Z-Z/2:ℕ):ℝ):=by rw[e1];push_cast;linarith
  have h4:1000000*s < √((Z-Z/2:ℕ):ℝ):=by
   refine lt_of_lt_of_le (show 1000000*s < √(Z:ℝ)/2 by linarith) ?_
   refine Real.le_sqrt_of_sq_le ?_
   rw[div_pow,e];linarith [ZJ (α:=ℝ) Z]
  refine ⟨by nlinarith,h4,by linarith,e1,h2,?_⟩
  rw[e1];push_cast;linarith
 obtain ⟨X0,X1,X2,X3,X4,X5⟩:=big X hx
 obtain ⟨N0,N1,N2,N3,N4,N5⟩:=big N hy
 have hXn:1000≤X:=by exact_mod_cast X0
 have hNn:1000≤N:=by exact_mod_cast N0
 obtain ⟨hσ,h⟩:=sg_spec (show 1≤X by omega) (show 1≤N by omega)
 obtain ⟨hσ2,h2⟩:=sg_spec (show 1≤X-X/2 by omega) (show 1≤N-N/2 by omega)
 obtain ⟨hσ1,h1⟩:=sg_spec (show 1≤X/2+k by omega) (show 1≤N/2 by omega)
 have ks:=exit_short X2 N2 (ZJ k) hs hσ2 h2 X1 N1 hk
 have c1:((X/2+k:ℕ):ℝ)=(X:ℝ)-((X-X/2:ℕ):ℝ)+k:=by rw[X3,Nat.cast_add];ring
 have c2:((N/2:ℕ):ℝ)=(N:ℝ)-((N-N/2:ℕ):ℝ):=by rw[N3];ring
 have c3:((X-X/2-k:ℕ):ℝ)=((X-X/2:ℕ):ℝ)-k:=Nat.cast_sub hkX.le
 have k0:(0:ℝ)≤k:=ZJ k
 have s2:=L143 (a:=((X-X/2:ℕ):ℝ)) (b:=((N-N/2:ℕ):ℝ)) (P:=X) (Q:=N)
  (by linarith) (by linarith) hσ hσ2 (by linarith) (by linarith) (by linarith) (by linarith) h h2
 have s2':sg (X-X/2) (N-N/2)≤ sg X N:=by linarith
 have s1:=L143 (a:=((X/2+k:ℕ):ℝ)) (b:=((N/2:ℕ):ℝ)) (P:=X) (Q:=N)
  (by linarith) (by linarith) hσ hσ1 (by linarith) (by linarith) (by linarith) (by linarith) h h1
 refine ⟨s2',s1,?_⟩
 have d:=defect_real (P:=X) (Q:=N) (by linarith) (by linarith) X4 X5 N4 N5 k0 ks hs hσ hσ2
  s2' h hk
 rw[gf_eq,gf_eq,gf_eq,c1,c2,c3]
 linarith
def chain {ω:ℕ×ℕ→ℝ} (hω:∀p,0≤ω p) {s:ℝ} (hs:1≤ s) {n:ℕ}
  (hG:∀j0 i0 X N,j0≤n→ i0≤n→ X≤n→ N≤n→1≤X→1≤N→
   2176*s < √(X:ℝ)→2176*s < √(N:ℝ)→ GoodStart (fun p=>ω (p.1+j0,p.2+i0)) X N s)
  (hR:∀X≤n,(X:ℝ)-2*s*√(X:ℝ)≤∑ i∈ZH X,ω (0,i))
  (hC:∀N≤n,(N:ℝ)-2*s*√(N:ℝ)≤∑ j∈ZH N,ω (j,0)):
  ∀m X N:ℕ,X+N≤ m→1≤X→ X≤n→1≤N→ N≤n→
   gf X N-10^14*(s^2*sg X N)≤pot 0 0 (fun j i=>ω (j,i)) X N:=by
 intro m
 induction m with
 | zero=>intro X N h h1;omega
 | succ m ih=>
  intro X N hm hX hXn hN hNn
  obtain ⟨hσ,h⟩:=sg_spec hX hN
  have hx:1≤√(X:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hX)
  have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
  have ex:√(X:ℝ)^2=X:=ZL (ZJ X)
  have ey:√(N:ℝ)^2=N:=ZL (ZJ N)
  have hω':∀j i,0≤(fun j i=>ω (j,i)) j i:=fun j i=>hω (j,i)
  have hrow:√(N:ℝ)≤√(X:ℝ)→√(N:ℝ)≤3000000*s→
    gf X N-10^14*(s^2*sg X N)≤pot 0 0 (fun j i=>ω (j,i)) X N:=by
   intro h1 h2
   have t:=thin_real hx hy h1 hσ hs h h2
   rw[ex] at t
   exact t.trans ((hR X hXn).trans (row_le_pot hω' X hN))
  have hcol:√(X:ℝ)≤√(N:ℝ)→√(X:ℝ)≤3000000*s→
    gf X N-10^14*(s^2*sg X N)≤pot 0 0 (fun j i=>ω (j,i)) X N:=by
   intro h1 h2
   have h':=h
   rw[mul_comm √(X:ℝ),add_comm √(X:ℝ)] at h'
   have t:=thin_real hy hx h1 hσ hs h' h2
   rw[ey] at t
   rw[gf_comm]
   exact t.trans ((hC N hNn).trans (col_le_pot hω' hX N))
  by_cases hxs:3000000*s < √(X:ℝ)
  swap
  ·push Not at hxs
   rcases le_total √(X:ℝ) √(N:ℝ) with h1 | h1
   ·exact hcol h1 hxs
   ·exact hrow h1 (h1.trans hxs)
  by_cases hys:3000000*s < √(N:ℝ)
  swap
  ·push Not at hys
   rcases le_total √(X:ℝ) √(N:ℝ) with h1 | h1
   ·exact hcol h1 (h1.trans hys)
   ·exact hrow h1 hys
  have big:∀Z:ℕ,3000000*s < √(Z:ℝ)→2≤Z∧2176*s < √((Z-Z/2:ℕ):ℝ):=by
   intro Z hZ
   have e:√(Z:ℝ)^2=Z:=ZL (ZJ Z)
   have e1:((Z-Z/2:ℕ):ℝ)=(Z:ℝ)-(Z/2:ℕ):=by rw[Nat.cast_sub (Nat.div_le_self Z 2)]
   have e2:((2*(Z/2):ℕ):ℝ)≤Z:=by exact_mod_cast Nat.mul_div_le Z 2
   push_cast at e2
   have h3:(2:ℝ)≤Z:=by nlinarith
   refine ⟨by exact_mod_cast h3,?_⟩
   refine lt_of_lt_of_le (show 2176*s < √(Z:ℝ)/2 by linarith) ?_
   refine Real.le_sqrt_of_sq_le ?_
   rw[div_pow,e,e1];push_cast;linarith
  obtain ⟨X2,bX⟩:=big X hxs
  obtain ⟨N2,bN⟩:=big N hys
  have hs2:s≤ s^2:=by nlinarith
  have fin:∀A B T1 T2 G1 G2:ℝ,A≤ sg X N→ B≤0.9*sg X N→
    gf X N-6000*(s*sg X N)≤G1+G2→ G1-10^14*(s^2*B)≤T1→ G2-16*(s*A)≤T2→
    gf X N-10^14*(s^2*sg X N)≤T1+T2:=by
   intro A B T1 T2 G1 G2 hA hB h1 h2 h3
   have g1:s*A≤ s*sg X N:=ZC hA (by linarith)
   have g2:s*sg X N≤ s^2*sg X N:=ZD hs2 hσ.le
   have g3:s^2*B≤ s^2*(0.9*sg X N):=ZC hB (by positivity)
   have g4:0≤ s^2*sg X N:=by positivity
   linarith
  rcases hG (N/2) (X/2) (X-X/2) (N-N/2) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) bX bN with ⟨k,hk,hkk,hT⟩ | ⟨l,hl,hll,hT⟩
  ·obtain ⟨r1,r2,r3⟩:=step_nat hs hxs hys hkk hk
   have i1:=ih (X/2+k) (N/2) (by omega) (by omega) (by omega) (by omega) (by omega)
   have sup:=pot_super hω' (X/2+k) (N/2) (N-N/2) (X-X/2-k)
   rw[show X/2+k+(X-X/2-k)=X by omega,show N/2+(N-N/2)=N by omega] at sup
   have e:(fun j i=>ω (j+N/2,i+k+X/2))=fun j i=>ω (j+N/2,i+(X/2+k)):=by
    funext j i;rw[show i+k+X/2=i+(X/2+k) by omega]
   simp only at hT
   rw[e] at hT
   exact (fin _ _ _ _ _ _ r1 r2 r3 i1 hT).trans sup
  ·have hll':(l:ℝ)^2*√((X-X/2:ℕ):ℝ)≤144*(s*sg (N-N/2) (X-X/2))*√((N-N/2:ℕ):ℝ)^3:=by
    rw[sg_comm];exact hll
   obtain ⟨r1,r2,r3⟩:=step_nat hs hys hxs hll' hl
   rw[sg_comm,sg_comm N X] at r1
   rw[sg_comm,sg_comm N X] at r2
   rw[sg_comm N X,gf_comm N X,gf_comm (N/2+l),gf_comm (N-N/2-l)] at r3
   have i1:=ih (X/2) (N/2+l) (by omega) (by omega) (by omega) (by omega) (by omega)
   have sup:=pot_super hω' (X/2) (N/2+l) (N-N/2-l) (X-X/2)
   rw[show X/2+(X-X/2)=X by omega,show N/2+l+(N-N/2-l)=N by omega] at sup
   have e:(fun j i=>ω (j+l+N/2,i+X/2))=fun j i=>ω (j+(N/2+l),i+X/2):=by
    funext j i;rw[show j+l+N/2=j+(N/2+l) by omega]
   simp only at hT
   rw[e] at hT
   exact (fin _ _ _ _ _ _ r1 r2 r3 i1 hT).trans sup
end DL
namespace DL
def sum_mgf {p θ:ℝ} (hp:0 < p) (hθ:θ < p) (m:ℕ):
  ∫⁻ a,ZG (ZI (θ*∑ i∈ZH m,a i)) ∂expSeq p
   =ZG ((p/(p-θ))^m):=by
 have:=ZA hp
 have e1:∀a:ℕ→ℝ,ZG (ZI (θ*∑ i∈ZH m,a i))
   =∏ i∈ZH m,ZG (ZI (θ*a i)):=by
  intro a
  rw[Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg fun i _=>(Real.exp_pos _).le]
 simp_rw[e1]
 have hind:iIndepFun (fun (i:ℕ) (a:ℕ→ℝ)=>ZG (ZI (θ*a i)))
   (expSeq p):=by
  unfold expSeq
  exact iIndepFun_infinitePi (P:=fun _:ℕ=>ZB p)
   (X:=fun _ x=>ZG (ZI (θ*x)))
   (fun _=>(by fun_prop:Measurable fun x:ℝ=>ZI (θ*x)).ennreal_ofReal)
 rw[lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
  (fun i=>(by fun_prop:Measurable fun a:ℕ→ℝ=>ZI (θ*a i)).ennreal_ofReal)]
 have e2:∀i:ℕ,∫⁻ a,ZG (ZI (θ*a i)) ∂expSeq p
   =ZG (p/(p-θ)):=by
  intro i
  have hmp:=measurePreserving_eval_infinitePi (fun _:ℕ=>ZB p) i
  have hg:Measurable fun x:ℝ=>ZG (ZI (θ*x)):=
   (by fun_prop:Measurable fun x:ℝ=>ZI (θ*x)).ennreal_ofReal
  exact (hmp.lintegral_comp hg).trans (L35 hp hθ)
 simp_rw[e2]
 rw[Finset.prod_const,Finset.card_range,ENNReal.ofReal_pow (by
  have:0 < p-θ:=by linarith
  positivity)]
def sum_lower (m:ℕ) {s:ℝ} (hs:1≤ s):
  expSeq 1 {a | ∑ i∈ZH m,a i < (m:ℝ)-2*s*√(m:ℝ)}
   ≤ZG (ZI (-s)):=by
 rcases Nat.eq_zero_or_pos m with rfl | hm
 ·simp
 have hx:1≤√(m:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hm)
 have ex:√(m:ℝ)^2=m:=ZL (ZJ m)
 have hf:Measurable fun a:ℕ→ℝ=>∑ i∈ZH m,a i:=
  Finset.measurable_sum _ fun i _=>ZZ i
 obtain ⟨q,hq⟩:∃q,q=1/√(m:ℝ):=⟨_,rfl⟩
 have hq0:0 < q:=by rw[hq];positivity
 have hqx:q*√(m:ℝ)=1:=by rw[hq];field_simp
 have h:=h2_chernoff (expSeq 1) hf (-q) ((m:ℝ)-2*s*√(m:ℝ))
 rw[sum_mgf one_pos (by linarith) m,←ZS (Real.exp_pos _).le] at h
 refine (measure_mono fun a ha=>?_).trans (h.trans (ZK ?_))
 ·have ha':∑ i∈ZH m,a i < (m:ℝ)-2*s*√(m:ℝ):=ha
  exact mul_le_mul_of_nonpos_left ha'.le (by linarith)
 ·have h1q:0 < 1/(1 - -q):=div_pos one_pos (by linarith)
  rw[h2_pow_exp h1q,←Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hl:Real.log (1/(1 - -q))≤-q+q^2:=by
   have h3:=Real.log_le_sub_one_of_pos h1q
   refine h3.trans ?_
   have:1/(1 - -q)≤1-q+q^2:=by
    rw[ZX (by linarith)]
    nlinarith [pow_pos hq0 3]
   linarith
  have hm:=ZC hl (ZJ (α:=ℝ) m)
  have e1:(m:ℝ)*q^2=1:=by rw[←ex,←mul_pow,mul_comm,hqx,one_pow]
  have e2:q*(2*s*√(m:ℝ))=2*s:=by
   calc
    q*(2*s*√(m:ℝ))=2*s*(q*√(m:ℝ)):=by ring
    _=_:=by rw[hqx,mul_one]
  nlinarith
def col_eval_mp (μ:Measure ℝ) [ZN μ]:
  ZE (fun (w:ℕ×ℕ→ℝ) (i:ℕ)=>w (i,0))
   (ZF fun _:ℕ×ℕ=>μ) (ZF fun _:ℕ=>μ):=by
 have hm:Measurable (fun (w:ℕ×ℕ→ℝ) (i:ℕ)=>w (i,0)):=by fun_prop
 refine ⟨hm,Measure.eq_infinitePi _ fun s t ht=>?_⟩
 rw[Measure.map_apply hm (.pi s.countable_toSet fun j _=>ht j)]
 have e:(fun (w:ℕ×ℕ→ℝ) (i:ℕ)=>w (i,0)) ⁻¹' (Set.pi s t)=
   Set.pi (s.map ⟨fun i:ℕ=>(i,(0:ℕ)),fun a b h=>(Prod.mk.inj h).1⟩:Finset (ℕ×ℕ))
    (fun k=>t k.1):=by
  ext w
  simp[Set.mem_pi]
  rfl
 rw[e,Measure.infinitePi_pi _ (fun j _=>ht j.1),Finset.prod_map]
 rfl
def L169:∀ᵐ ω ∂wLaw,∀p,0≤ω p:=by
 have:=ZA one_pos
 refine ae_all_iff.2 fun p=>?_
 exact (measurePreserving_eval_infinitePi (fun _:ℕ×ℕ=>ZB 1) p).quasiMeasurePreserving.ae
  (L34 1)
def conc:Conc:=by
 intro κ hκ M
 obtain ⟨n1,h1⟩:=conc_upper κ hκ (M+1)
 obtain ⟨n2,h2⟩:=decay (show 0 < κ/4 by positivity) (M+1) 5 (show (0:ℝ) < 10 by norm_num)
 have t2:Tendsto (fun n:ℕ=>(n:ℝ)^(κ/4)) atTop atTop:=
  (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
 obtain ⟨n3,h3⟩:=eventually_atTop.1 (t2.eventually_ge_atTop (10^7))
 refine ⟨max (max n1 n2) (max n3 2),fun n hn=>?_⟩
 have g1:=h1 n (ZU (ZU (le_max_left _ _) (le_max_left _ _)) hn)
 have g2:=(h2 n (ZU (ZU (le_max_right _ _) (le_max_left _ _)) hn)).2
 have g3:=h3 n (ZU (ZU (le_max_left _ _) (le_max_right _ _)) hn)
 have hn2:2≤n:=ZU (ZU (le_max_right _ _) (le_max_right _ _)) hn
 have hr2:(2:ℝ)≤n:=by exact_mod_cast hn2
 have hr0:(0:ℝ) < n:=by linarith
 have e4:(n:ℝ)^κ=((n:ℝ)^(κ/4))^4:=by
  rw[←ZT,←Real.rpow_mul hr0.le]
  congr 1;push_cast;ring
 have hU:=g1
 rw[e4] at g1 ⊢
 generalize (n:ℝ)^(κ/4)=s at*
 have hs:1≤ s:=by linarith
 have hs4:10^14*s^2≤ s^4:=by
  have:(10^7:ℝ)^2≤ s^2:=ZO (by norm_num) g3 2
  have h0:0≤ s^2:=sq_nonneg s
  calc
   (10:ℝ)^14*s^2=(10^7)^2*s^2:=by norm_num
   _≤ s^2*s^2:=ZD this h0
   _=s^4:=by ring
 have hEs:=Real.exp_pos (-s)
 let E:ℕ→ℕ→ℕ→ℕ→ Set (ℕ×ℕ→ℝ):=fun j0 i0 X N=>{ω | 1≤X∧1≤N∧
  2176*s < √(X:ℝ)∧2176*s < √(N:ℝ)∧¬ GoodStart (fun p=>ω (p.1+j0,p.2+i0)) X N s}
 let GG:ℕ→ℕ→ Set (ℕ×ℕ→ℝ):=fun j0 i0=>{ω | ∃X N,X≤n∧N≤n∧ω∈E j0 i0 X N}
 let G:Set (ℕ×ℕ→ℝ):={ω | ∃j0 i0,j0≤n∧i0≤n∧ω∈GG j0 i0}
 let R:ℕ→ Set (ℕ×ℕ→ℝ):=fun X=>(fun (w:ℕ×ℕ→ℝ) (i:ℕ)=>w (0,i)) ⁻¹'
  {a | ∑ i∈ZH X,a i < (X:ℝ)-2*s*√(X:ℝ)}
 let C:ℕ→ Set (ℕ×ℕ→ℝ):=fun X=>(fun (w:ℕ×ℕ→ℝ) (i:ℕ)=>w (i,0)) ⁻¹'
  {a | ∑ i∈ZH X,a i < (X:ℝ)-2*s*√(X:ℝ)}
 have hP:=ZA one_pos
 have bE:∀j0 i0 X N,X≤n→ N≤n→
   wLaw (E j0 i0 X N)≤ZG (8*((n:ℝ)+1)*ZI (-s)):=by
  intro j0 i0 X N hXn hNn
  by_cases hc:1≤X∧1≤N∧2176*s < √(X:ℝ)∧2176*s < √(N:ℝ)
  ·obtain ⟨c1,c2,c3,c4⟩:=hc
   have hms:MeasurableSet {ω | ¬ GoodStart ω X N s}:=by
    have hcompl:{ω | ¬ GoodStart ω X N s}={ω | GoodStart ω X N s}ᶜ:=by ext ω;simp
    rw[hcompl];exact (L80 X N s).compl
   have hsub:E j0 i0 X N⊆(fun (w:ℕ×ℕ→ℝ) (p:ℕ×ℕ)=>w (p.1+j0,p.2+i0)) ⁻¹'
     {ω | ¬ GoodStart ω X N s}:=fun ω hω=>hω.2.2.2.2
   refine (measure_mono hsub).trans ?_
   rw[(shift_mp j0 i0).measure_preimage hms.nullMeasurableSet]
   refine (good_start c1 c2 hs c3 c4).trans (ZK ?_)
   have x1:(X:ℝ)≤n:=by exact_mod_cast hXn
   have x2:(N:ℝ)≤n:=by exact_mod_cast hNn
   exact ZD (by linarith) hEs.le
  ·have:E j0 i0 X N=∅:=by
    ext ω
    simp only[mem_empty_iff_false,iff_false]
    rintro ⟨c1,c2,c3,c4,-⟩
    exact hc ⟨c1,c2,c3,c4⟩
   rw[this];simp
 have bGG:∀j0 i0,j0≤n→ i0≤n→
   wLaw (GG j0 i0)≤ZG (((n:ℝ)+1)^2*(8*((n:ℝ)+1)*ZI (-s))):=
  fun j0 i0 _ _=>union_two wLaw n (E j0 i0) (by positivity) (bE j0 i0)
 have bG:wLaw G≤ZG (((n:ℝ)+1)^2*(((n:ℝ)+1)^2*(8*((n:ℝ)+1)*ZI (-s)))):=
  union_two wLaw n GG (by positivity) bGG
 have hmsum:∀X:ℕ,MeasurableSet {a:ℕ→ℝ | ∑ i∈ZH X,a i < (X:ℝ)-2*s*√(X:ℝ)}:=
  fun X=>measurableSet_lt (Finset.measurable_sum _ fun i _=>ZZ i)
   ZP
 have bR:=union_one wLaw (n+1) R hEs.le fun X _=>by
  have:=(row_eval_mp (ZB 1)).measure_preimage (hmsum X).nullMeasurableSet
  exact this.le.trans (sum_lower X hs)
 have bC:=union_one wLaw (n+1) C hEs.le fun X _=>by
  have:=(col_eval_mp (ZB 1)).measure_preimage (hmsum X).nullMeasurableSet
  exact this.le.trans (sum_lower X hs)
 let U:Set (ℕ×ℕ→ℝ):={ω | ∃X N:ℕ,1≤X∧X≤n∧1≤N∧N≤n∧
   s^4*sg X N < pot 0 0 (fun j i=>ω (j,i)) X N-gf X N}
 have hsub:∀ᵐ ω ∂wLaw,ω∈{ω:ℕ×ℕ→ℝ | ∃X N:ℕ,1≤X∧X≤n∧1≤N∧N≤n∧
   s^4*sg X N < |pot 0 0 (fun j i=>ω (j,i)) X N-gf X N|}→
   ω∈U∪(G∪((⋃ X∈ZH (n+1),R X)∪(⋃ X∈ZH (n+1),C X))):=by
  filter_upwards [L169] with ω hω hbad
  by_contra hcon
  simp only[mem_union,mem_iUnion,not_or,not_exists,Finset.mem_range] at hcon
  obtain ⟨cU,cG,cR,cC⟩:=hcon
  obtain ⟨X,N,x1,x2,x3,x4,x5⟩:=hbad
  have low:=chain hω hs (n:=n)
   (fun j0 i0 X N a1 a2 a3 a4 a5 a6 a7 a8=>by
    by_contra hg
    exact cG ⟨j0,i0,a1,a2,X,N,a3,a4,a5,a6,a7,a8,hg⟩)
   (fun X hX=>by by_contra hh;exact cR X (by omega) (not_le.1 hh))
   (fun X hX=>by by_contra hh;exact cC X (by omega) (not_le.1 hh))
   (X+N) X N le_rfl x1 x2 x3 x4
  obtain ⟨hσ,-⟩:=sg_spec x1 x3
  have h5:10^14*(s^2*sg X N)≤ s^4*sg X N:=by
   rw[←mul_assoc];exact ZD hs4 hσ.le
  rcases lt_abs.1 x5 with h6 | h6
  ·exact cU ⟨X,N,x1,x2,x3,x4,h6⟩
  ·linarith
 refine (measure_mono_ae hsub).trans ?_
 refine ((measure_union_le _ _).trans (ZY g1 ((measure_union_le _ _).trans
  (ZY bG ((measure_union_le _ _).trans (ZY bR bC)))))).trans ?_
 have q1:0≤(n:ℝ)^(-((M+1:ℕ):ℝ)):=by positivity
 rw[←ENNReal.ofReal_add (by positivity) (by positivity),
  ←ENNReal.ofReal_add (by positivity) (by positivity),
  ←ENNReal.ofReal_add q1 (by positivity)]
 refine ZK ?_
 have p1:((n:ℝ)+1)≤((n:ℝ)+1)^5:=le_self_pow₀ (by linarith) (by norm_num)
 have p2:((n:ℝ)+1)*ZI (-s)≤((n:ℝ)+1)^5*ZI (-s):=
  ZD p1 hEs.le
 have p3:((n:ℝ)+1)^2*(((n:ℝ)+1)^2*(8*((n:ℝ)+1)*ZI (-s)))
   +(((n+1:ℕ):ℝ)*ZI (-s)+((n+1:ℕ):ℝ)*ZI (-s))≤(n:ℝ)^(-((M+1:ℕ):ℝ)):=by
  refine ZU ?_ g2
  push_cast
  calc
   _=8*(((n:ℝ)+1)^5*ZI (-s))+2*(((n:ℝ)+1)*ZI (-s)):=by ring
   _≤10*(((n:ℝ)+1)^5*ZI (-s)):=by linarith
   _=_:=by ring
 have p4:(n:ℝ)^(-((M+1:ℕ):ℝ))+(n:ℝ)^(-((M+1:ℕ):ℝ))≤(n:ℝ)^(-(M:ℝ)):=by
  have e:-(M:ℝ)=-((M+1:ℕ):ℝ)+1:=by push_cast;ring
  rw[e,Real.rpow_add hr0,Real.rpow_one]
  nlinarith
 linarith
end DL
namespace DL.H5
noncomputable def bt (K N:ℕ):ℝ:=√(K:ℝ)/(√(K:ℝ)+√(N:ℝ))
def ExitBig (C1:ℝ):Prop:=∀κ:ℝ,0 < κ→κ < 1/(1000*C1)→∀M:ℕ,∃n0:ℕ,∀n:ℕ,n0≤n→
 ∀K N Y:ℕ,K≤9*n→ N≤4*K→(n:ℝ)^(100*C1*κ)≤N→(Y:ℝ)≤2*(sg K N)^2→
  fieldLaw (bt K N+(n:ℝ)^(C1*κ)/sg K N) (1-(bt K N+(n:ℝ)^(C1*κ)/sg K N)) 1 (exitTop K N)≤ZG ((n:ℝ)^(-(M:ℝ)))∧
  fieldLaw (bt K N-(n:ℝ)^(C1*κ)/sg K N) (1-(bt K N-(n:ℝ)^(C1*κ)/sg K N)) 1 (exitEarly Y K N)≤ZG ((n:ℝ)^(-(M:ℝ)))
def ExitSmall (C1:ℝ):Prop:=∀κ:ℝ,0 < κ→κ < 1/(1000*C1)→∀M:ℕ,∃n0:ℕ,∀n:ℕ,n0≤n→
 ∀K N Y:ℕ,1≤N→ K≤9*n→(N:ℝ)≤(n:ℝ)^(100*C1*κ)→(n:ℝ)^(900*C1*κ)≤K→(Y:ℝ)≤7*K/8→
  fieldLaw (bt K N-(n:ℝ)^(300*C1*κ)/√K) (1-(bt K N-(n:ℝ)^(300*C1*κ)/√K)) 1 (exitEarly Y K N)≤ZG ((n:ℝ)^(-(M:ℝ)))
end DL.H5
namespace DL.H7
open DL.H5
def ev_le {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {μ:Measure α} {ν:Measure β}
  {f:α→β} (hf:ZE f μ ν) {S:Set β} {e:ℝ≥0∞} (h:ν S≤e):
  μ {x | f x∈S}≤e:=
 (Measure.le_map_apply hf.measurable.aemeasurable S).trans ((le_of_eq (by rw[hf.map_eq])).trans h)
def field_ae {p q:ℝ} (hp:0 < p) (hq:0 < q):∀ᵐ x ∂fieldLaw p q 1,
  (∀i,0≤x.1 i)∧(∀j,0≤x.2.1 j)∧∀k,0≤x.2.2 k:=by
 filter_upwards [(L51 hp hq).quasiMeasurePreserving.ae (L40 hp),
  (L48 hp hq).quasiMeasurePreserving.ae (L40 hq),
  (L50 hp hq).quasiMeasurePreserving.ae L169] with x h1 h2 h3
 exact ⟨h1,h2,h3⟩
def ex13 (s:ℝ):ZI (1/3-s)≤2*ZI (-s):=by
 rw[sub_eq_add_neg,Real.exp_add]
 refine ZD ?_ (Real.exp_pos _).le
 have:=Real.exp_bound_div_one_sub_of_interval (x:=1/3) (by norm_num) (by norm_num)
 norm_num at this ⊢
 linarith
def ex14 (s:ℝ):ZI (1/4-s)≤2*ZI (-s):=
 (Real.exp_le_exp.2 (by linarith)).trans (ex13 s)
def bad_forall {α:Type*} [MeasurableSpace α] (μ:Measure α) (n:ℕ) (P:ℕ→α→ Prop)
  {p:ℝ} (hp:0≤p) (h:∀k < n,μ {x | ¬ P k x}≤ZG p):
  μ {x | ¬ ∀k < n,P k x}≤ZG (n*p):=by
 refine ZU (measure_mono fun x hx=>?_) (union_one μ n (fun k=>{x | ¬ P k x}) hp h)
 by_contra hc
 apply hx
 intro k hk
 by_contra hh
 apply hc
 simp only[mem_iUnion,Finset.mem_range]
 exact ⟨k,hk,hh⟩
def bad_and {α:Type*} [MeasurableSpace α] (μ:Measure α) {P Q:α→ Prop} {a b:ℝ}
  (ha:0≤a) (hb:0≤b) (h1:μ {x | ¬ P x}≤ZG a)
  (h2:μ {x | ¬ Q x}≤ZG b):μ {x | ¬ (P x∧Q x)}≤ZG (a+b):=by
 rw[ENNReal.ofReal_add ha hb]
 refine ZU (measure_mono fun x hx=>?_) ((measure_union_le _ _).trans (ZY h1 h2))
 by_contra hc
 exact hx ⟨by_contra fun h=>hc (Or.inl h),by_contra fun h=>hc (Or.inr h)⟩
def ev_not {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {μ:Measure α} {ν:Measure β}
  {f:α→β} (hf:ZE f μ ν) {F:β→ℝ} {G:α→ℝ} (hG:∀x,G x=F (f x))
  {u:ℝ} {e:ℝ≥0∞} (h:ν {y | u≤F y}≤e):μ {x | ¬ G x≤u}≤e:=by
 refine ZU (measure_mono fun x hx=>?_) (ev_le hf h)
 have h1:u≤G x:=(not_le.1 hx).le
 rw[hG] at h1
 exact h1
def L166 {p q s:ℝ} (hp:0 < p) (hq:0 < q) {K N:ℕ} (hK:1≤K) (hN:1≤N)
  (U V:ℕ→ℝ)
  (hU:∀k < K,expSeq p {a | U k≤∑ i∈ZH (k+1),a i}≤ZG (2*ZI (-s)))
  (hV:∀l < N,expSeq q {a | V l≤∑ i∈ZH (l+1),a i}≤ZG (2*ZI (-s))):
  fieldLaw p q 1 {x | ¬ ((∀k < K,∑ i∈ZH (k+1),x.1 i≤U k)∧
   (∀l < N,∑ j∈ZH (l+1),x.2.1 j≤V l)∧
   (∀k < K,pot 0 0 (fun j i=>x.2.2 (j,i+k)) (K-k) N≤gf (K-k) N+s*sg (K-k) N)∧
   (∀l < N,pot 0 0 (fun j i=>x.2.2 (j+l,i)) K (N-l)≤gf K (N-l)+s*sg K (N-l)))}≤
   ZG (4*((K:ℝ)+N)*ZI (-s)):=by
 have hE:0≤2*ZI (-s):=by positivity
 have t1:=bad_forall (fieldLaw p q 1) K (fun k x=>∑ i∈ZH (k+1),x.1 i≤U k) hE
  fun k hk=>ev_not (L51 hp hq) (F:=fun a=>∑ i∈ZH (k+1),a i)
   (fun _=>rfl) (hU k hk)
 have t2:=bad_forall (fieldLaw p q 1) N (fun l x=>∑ i∈ZH (l+1),x.2.1 i≤V l) hE
  fun l hl=>ev_not (L48 hp hq) (F:=fun a=>∑ i∈ZH (l+1),a i)
   (fun _=>rfl) (hV l hl)
 have t3:=bad_forall (fieldLaw p q 1) K (fun k x=>pot 0 0 (fun j i=>x.2.2 (j,i+k)) (K-k) N≤
   gf (K-k) N+s*sg (K-k) N) hE
  fun k hk=>ev_not (L50 hp hq) (F:=fun ω=>pot 0 0 (fun j i=>ω (j+0,i+k)) (K-k) N)
   (fun _=>rfl) ((upper_shift (by omega) hN 0 k s).trans (ZK (ex13 s)))
 have t4:=bad_forall (fieldLaw p q 1) N (fun l x=>pot 0 0 (fun j i=>x.2.2 (j+l,i)) K (N-l)≤
   gf K (N-l)+s*sg K (N-l)) hE
  fun l hl=>ev_not (L50 hp hq) (F:=fun ω=>pot 0 0 (fun j i=>ω (j+l,i+0)) K (N-l))
   (fun _=>rfl) ((upper_shift hK (by omega) l 0 s).trans (ZK (ex13 s)))
 have hKE:0≤(K:ℝ)*(2*ZI (-s)):=by positivity
 have hNE:0≤(N:ℝ)*(2*ZI (-s)):=by positivity
 refine (bad_and _ hKE (add_nonneg hNE (add_nonneg hKE hNE)) t1
  (bad_and _ hNE (add_nonneg hKE hNE) t2 (bad_and _ hKE hNE t3 t4))).trans
  (ZK (le_of_eq (by ring)))
def pw {n:ℕ} (a:ℝ) (m:ℕ) (c:ℝ) (hc:c=m*a):(n:ℝ)^c=((n:ℝ)^a)^m:=by
 rw[hc,mul_comm,Real.rpow_mul (ZJ n),ZT]
end DL.H7
namespace DL.H7
def exit_upper {x y z σ τ s c S T e:ℝ} (hx:1≤x) (hy:1≤y) (hz:1≤z) (hzx:z≤x)
  (hσ:0 < σ) (hτ:0 < τ) (hs:1≤ s)
  (h:σ^3*(x*y)=(x+y)^4) (h':τ^3*(z*y)=(z+y)^4) (hc:c=1+y/x)
  (hxs:2176*s < x) (hys:2176*s < y) (h2:T≤(z+y)^2+s*τ)
  (h3:S≤c*(x^2-z^2+1)+4*c*(x^2-z^2+1)*(c/(2*σ))+4*(s*σ)+e):
  S+T≤(x+y)^2+20*(s*σ)+e:=by
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have hz0:0 < z:=by linarith
 have hs0:0 < s:=by linarith
 obtain ⟨k,hk⟩:∃k,k=x^2-z^2:=⟨_,rfl⟩
 rw[←hk] at h3
 have hk0:0≤k:=by rw[hk];nlinarith
 have hc0:0 < c:=by rw[hc];positivity
 have hcx:c*x=x+y:=by rw[hc];field_simp
 obtain ⟨A,hA⟩:∃A,A=y/x^3:=⟨_,rfl⟩
 have hA0:0 < A:=by rw[hA];positivity
 have hAx:A*x^3=y:=by rw[hA];field_simp
 have hcA:c^4=σ^3*A:=by
  have:c^4*(x^4)=σ^3*A*x^4:=by
   calc
    c^4*x^4=(c*x)^4:=by ring
    _=σ^3*(x*y):=by rw[hcx,h]
    _=σ^3*(x*(A*x^3)):=by rw[hAx]
    _=_:=by ring
  exact mul_right_cancel₀ (by positivity) this
 have hcσ:c≤σ:=by rw[hc];exact c_le_scale hx hy hσ h
 have g:=shape_gain hx0 hy0 hz0.le hzx
 rw[←hk,←hc] at g
 have hAk:k^2*y/(4*x^3)=A*k^2/4:=by rw[hA];field_simp
 rw[hAk] at g
 have hq:2*(k*(c^2/σ))≤A*k^2/8+8*σ:=by
  have e:8*σ=8*(c^2/σ)^2/A:=by
   have:(c^2/σ)^2=σ*A:=by
    rw[div_pow,show (c^2)^2=c^4 by ring,hcA];field_simp
   rw[this];field_simp
  rw[e]
  have:0≤(A*k/8-(c^2/σ))^2*(8/A):=by positivity
  have e2:(A*k/8-(c^2/σ))^2*(8/A)=A*k^2/8+8*(c^2/σ)^2/A-2*(k*(c^2/σ)):=by
   field_simp;ring
  linarith
 have hS:S≤c*k+A*k^2/8+15*(s*σ)+e:=by
  have e':4*c*(k+1)*(c/(2*σ))=2*(k*(c^2/σ))+2*c*(c/σ):=by field_simp;ring
  have e1:c/σ≤1:=by rw[div_le_one hσ];exact hcσ
  have e2:2*c*(c/σ)≤2*c:=mul_le_of_le_one_right (by positivity) e1
  have e3:σ≤ s*σ:=le_mul_of_one_le_left hσ.le hs
  rw[e'] at h3
  linarith
 have hsσ:0 < s*σ:=mul_pos hs0 hσ
 have hAk0:0≤A*k^2:=by positivity
 suffices hh:s*τ≤A*k^2/8+2*(s*σ) by linarith
 by_cases hhalf:x^2≤2*z^2
 ·have hτσ:=scale_half hx0 hy0 hz0 hσ hτ hzx hhalf h h'
  have b3:s*τ≤ s*(2*σ):=ZC hτσ hs0.le
  linarith
 ·push Not at hhalf
  have a2:=scale_le hz hy hτ h'
  have b1:x*y/4≤A*k^2:=by
   have:(x^2/2)^2≤k^2:=ZO (by positivity) (by rw[hk];linarith) 2
   calc
    x*y/4=A*(x^2/2)^2:=by rw[←hAx];ring
    _≤A*k^2:=ZC this hA0.le
  have b3:s*τ≤ s*(2*(x+y)):=ZC (by linarith) hs0.le
  have g1:=mul_lt_mul_of_pos_right hxs hy0
  have g2:=mul_lt_mul_of_pos_right hys hx0
  linarith
set_option maxHeartbeats 800000 in
def exit_lower {K:ℕ} {y σ t p:ℝ} (hx:1≤√(K:ℝ)) (hy:1≤y) (hσ:0 < σ) (ht:5≤ t)
  (h:σ^3*(√(K:ℝ)*y)=(√(K:ℝ)+y)^4) (hp:p=√(K:ℝ)/(√(K:ℝ)+y)-t/σ)
  (hH:8*(t/σ)*(√(K:ℝ)+y)^2≤√(K:ℝ)*y):
  0 < p∧p < 1∧∃m:ℕ,m < K∧√(K:ℝ)^2≤2*√((K-m:ℕ):ℝ)^2∧
   (√(K:ℝ)+y)^2+t^2*σ/2≤ m/p+(√((K-m:ℕ):ℝ)+y)^2∧√((m+1:ℕ):ℝ)/p≤4*(t*σ):=by
 have ex:√(K:ℝ)^2=K:=ZL (ZJ K)
 generalize hxd:√(K:ℝ)=x at*
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have hsc:=scale_le hx hy hσ h
 obtain ⟨L,hL⟩:∃L,L=x+y:=⟨_,rfl⟩
 rw[←hL] at h hp hH hsc ⊢
 have hL0:0 < L:=by linarith
 obtain ⟨δ,hδ⟩:∃δ,δ=t/σ:=⟨_,rfl⟩
 rw[←hδ] at hp hH
 have hδ0:0 < δ:=by rw[hδ];positivity
 have hδσ:δ*σ=t:=by rw[hδ];field_simp
 have d1:8*(δ*L)≤x:=by
  refine ZR ?_ hL0
  calc
   8*(δ*L)*L=8*δ*L^2:=by ring
   _≤x*y:=hH
   _≤x*L:=ZC (by linarith) hx0.le
 have d2:8*(δ*L)≤y:=by
  refine ZR ?_ hL0
  calc
   8*(δ*L)*L=8*δ*L^2:=by ring
   _≤y*x:=by linarith
   _≤y*L:=ZC (by linarith) hy0.le
 have pL:p*L=x-δ*L:=by rw[hp];field_simp
 have qL:(1-p)*L=y+δ*L:=by linear_combination hL-pL
 have hp0:0 < p:=by
  by_contra hc
  have:=ZW (by linarith:0≤-p) hL0.le
  linarith
 have hδL:0 < δ*L:=by positivity
 have hq0:0 < 1-p:=by
  by_contra hc
  have:=ZW (by linarith:0≤-(1-p)) hL0.le
  linarith
 refine ⟨hp0,by linarith,?_⟩
 obtain ⟨D,hD⟩:∃D,D=δ*L/(1-p):=⟨_,rfl⟩
 have hDq:D*(1-p)=δ*L:=by rw[hD];field_simp
 have hD0:0 < D:=by rw[hD];positivity
 have hDy:D*(y+δ*L)=δ*L^2:=by rw[←qL,←mul_assoc,hDq];ring
 have hDy':=hDy
 rw[mul_add] at hDy'
 have hDu:D*y≤δ*L^2:=by linarith [mul_pos hD0 hδL]
 have hDl:δ*L^2≤9/8*(D*y):=by
  have:=ZC (show δ*L≤y/8 by linarith) hD0.le
  linarith
 have hDx:8*D≤x:=by
  refine ZR ?_ hy0
  linarith
 have hD2:2≤D:=by
  have a1:t≤2*(δ*L):=by
   have:=ZC hsc hδ0.le
   rw[←hδσ];linarith
  have a2:δ*L*y≤9/8*D*y:=by
   refine ZU ?_ (hDl.trans (le_of_eq (by ring)))
   calc
    δ*L*y≤δ*L*L:=ZC (by linarith) hδL.le
    _=_:=by ring
  have a3:=ZR a2 hy0
  linarith
 obtain ⟨w,hw⟩:∃w,w=x-D:=⟨_,rfl⟩
 have hw0:0 < w:=by linarith
 have hyp:y*p=w*(1-p):=by
  have:y*p*L=w*(1-p)*L:=by
   calc
    y*p*L=y*(p*L):=by ring
    _=y*(x-δ*L):=by rw[pL]
    _=x*(y+δ*L)-D*(y+δ*L):=by rw[hDy,hL];ring
    _=w*((1-p)*L):=by rw[qL,hw];ring
    _=_:=by ring
  exact mul_right_cancel₀ hL0.ne' this
 have hM0:0≤x^2-w^2:=sub_nonneg.2 (ZO hw0.le (by linarith) 2)
 have m1:=Nat.floor_le hM0
 have m2:=Nat.lt_floor_add_one (x^2-w^2)
 obtain ⟨m,hm⟩:∃m,m=⌊x^2-w^2⌋₊:=⟨_,rfl⟩
 rw[←hm] at m1 m2
 have hmK:m < K:=by
  have:(m:ℝ) < K:=by rw[←ex];linarith [pow_pos hw0 2]
  exact_mod_cast this
 have ez:√((K-m:ℕ):ℝ)^2=x^2-m:=by
  rw[ZL (ZJ _),Nat.cast_sub hmK.le,ex]
 refine ⟨m,hmK,?_⟩
 have hz0:=ZAx ((K-m:ℕ):ℝ)
 generalize √((K-m:ℕ):ℝ)=z at*
 have zw:w≤z:=by
  by_contra hc
  push Not at hc
  linarith [pow_lt_pow_left₀ hc hz0 two_ne_zero]
 have zw1:z≤w+1:=by
  by_contra hc
  push Not at hc
  linarith [pow_lt_pow_left₀ hc (by linarith) two_ne_zero]
 refine ⟨?_,?_,?_⟩
 ·linarith [ZO (by positivity) (show 7/8*x≤z by linarith) 2,sq_nonneg x]
 ·have em:(m:ℝ)=x^2-z^2:=by linarith
  have key:m/p+(z+y)^2-L^2=(1-p)/p*(D^2-(z-w)^2):=by
   have ey:y=w*(1-p)/p:=by rw[←hyp];field_simp
   have eD:D=x-w:=by linarith
   rw[em,eD,hL,ey]
   field_simp
   ring
  have k1:(z-w)^2≤1:=pow_le_one₀ (by linarith) (by linarith)
  have k2:3/4*D^2≤D^2-(z-w)^2:=by
   linarith [ZO (by norm_num) hD2 2]
  have k3:(1-p)/p*(3/4*D^2)≤(1-p)/p*(D^2-(z-w)^2):=
   ZC k2 (by positivity)
  have k4:t^2*σ/2≤(1-p)/p*(3/4*D^2):=by
   have e1:(1-p)/p*(3/4*D^2)=3/4*D*(δ*L)/p:=by rw[←hDq];ring
   rw[e1,ZBx hp0]
   refine ZR ?_ (show 0 < L*y*x by positivity)
   have e2:t^2*σ*(x*y)=δ^2*L^4:=by rw[←h,←hδσ];ring
   have e3:p*L≤x:=by rw[pL];linarith
   calc
    t^2*σ/2*p*(L*y*x)=(t^2*σ*(x*y))/2*(p*L):=by ring
    _=δ^2*L^4/2*(p*L):=by rw[e2]
    _≤δ^2*L^4/2*x:=ZC e3 (by positivity)
    _=1/2*(δ*L^2)*(δ*L^2*x):=by ring
    _≤1/2*(9/8*(D*y))*(δ*L^2*x):=
      ZD (by linarith) (by positivity)
    _=9/16*(D*y*(δ*L^2*x)):=by ring
    _≤3/4*(D*y*(δ*L^2*x)):=by
      have:0≤D*y*(δ*L^2*x):=by positivity
      linarith
    _=3/4*D*(δ*L)*(L*y*x):=by ring
  linarith
 ·rw[ZX hp0]
  refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
  have p1:x≤8/7*(p*L):=by rw[pL];linarith
  have b1:((m+1:ℕ):ℝ)≤3*x*D:=by
   push_cast
   have f1:x^2-w^2=D*(x+w):=by rw[hw];ring
   have f2:D*(x+w)≤D*(2*x):=ZC (by linarith) hD0.le
   have f3:1*1≤x*D:=mul_le_mul hx (by linarith) zero_le_one hx0.le
   linarith
  refine b1.trans ?_
  refine ZR ?_ (show 0 < y*L^2 by positivity)
  have e2:t^2*σ^2*(x*y)=t*δ*L^4:=by rw[←h,←hδσ];ring
  have hpL:0 < p*L:=by positivity
  have p2:x^2≤2*(p*L)^2:=by
   linarith [ZO hx0.le p1 2,sq_nonneg (p*L)]
  calc
   3*x*D*(y*L^2)=3*x*(D*y)*L^2:=by ring
   _≤3*x*(δ*L^2)*L^2:=
     ZD (ZC hDu (by positivity)) (by positivity)
   _=3*x*(δ*L^4):=by ring
   _≤3*x*(t*δ*L^4):=by
     have:1*(δ*L^4)≤ t*(δ*L^4):=ZD (by linarith) (by positivity)
     exact ZC (by linarith) (by positivity)
   _=3*x*(t^2*σ^2*(x*y)):=by rw[e2]
   _=3*t^2*σ^2*y*x^2:=by ring
   _≤3*t^2*σ^2*y*(2*(p*L)^2):=ZC p2 (by positivity)
   _≤(4*(t*σ)*p)^2*(y*L^2):=by
     have:0≤ t^2*σ^2*y*(p*L)^2:=by positivity
     linarith
end DL.H7
namespace DL.H7
open DL.H5
def small_real {x y t W θ β γ K':ℝ} (ht:1000≤ t) (htW:t≤W) (hy:1≤y) (hyW:y≤W)
  (hx:W^9≤x) (hK:K'=x^2) (hθ:θ=W^6/x) (hγ:γ=x/(x+y)-θ) (hβ:β=1-γ):
  1/2≤γ∧γ < 1∧θ*x=W^6∧0 < θ∧θ≤β∧θ≤1/γ-1∧1/γ≤2∧y≤x∧
   8*(1+16*t+5*W) < W^6∧(y^2+2*t*y)/β≤x:=by
 have hW:1000≤W:=by linarith
 have hW0:0 < W:=by linarith
 have w2:1000*W≤W^2:=by
  have:=ZD hW hW0.le
  rw[sq];exact this
 have w6:W^2*1000≤W^6:=by
  calc
   W^2*1000≤W^2*W^4:=ZC
     (hW.trans (le_self_pow₀ (by linarith) (by norm_num))) (by positivity)
   _=W^6:=by ring
 have w9:W^6*1000≤W^9:=by
  calc
   W^6*1000≤W^6*W^3:=ZC
     (hW.trans (le_self_pow₀ (by linarith) (by norm_num))) (by positivity)
   _=W^9:=by ring
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have hθx:θ*x=W^6:=by rw[hθ];field_simp
 have hθ0:0 < θ:=by rw[hθ];positivity
 have hyx:1000*y≤x:=by linarith
 have hθ1:θ≤1/1000:=by rw[hθ,ZX hx0];linarith
 have e:x/(x+y)=1-y/(x+y):=by field_simp;ring
 have h1:0 < y/(x+y):=by positivity
 have h2:y/(x+y)≤1/1000:=by rw[ZX (by positivity)];linarith
 have g1:1/2≤γ:=by rw[hγ,e];linarith
 have g2:θ≤β:=by rw[hβ,hγ,e];linarith
 have hg0:0 < γ:=by linarith
 refine ⟨g1,by linarith,hθx,hθ0,g2,?_,?_,by linarith,by linarith,?_⟩
 ·rw[le_sub_iff_add_le,ZBx hg0]
  have a0:γ≤1-θ:=by linarith
  have a1:=ZC a0 (show 0≤θ+1 by linarith)
  have a2:=sq_nonneg θ
  linarith only[a1,a2]
 ·rw[ZX hg0];linarith
 ·rw[ZX (by linarith)]
  have h3:y^2+2*t*y≤3*W^2:=by
   have a1:y^2≤W^2:=ZO hy0.le hyW 2
   have a2:t*y≤W*W:=mul_le_mul htW hyW hy0.le hW0.le
   linarith only[a1,a2]
  calc
   y^2+2*t*y≤θ*x:=by rw[hθx];linarith
   _≤x*β:=by rw[mul_comm];exact ZC g2 hx0.le
def gf_sg_le {X K N:ℕ} {t:ℝ} (ht:0≤ t) (hX:1≤X) (hXK:X≤K) (hN:1≤N)
  (hNK:√(N:ℝ)≤√(K:ℝ)):gf X N+t*sg X N≤X+3*(√(K:ℝ)*√(N:ℝ))+4*t*√(K:ℝ):=by
 obtain ⟨hσ,h⟩:=sg_spec hX hN
 have h1:=scale_le (Real.one_le_sqrt.2 (by exact_mod_cast hX)) (Real.one_le_sqrt.2 (by exact_mod_cast hN)) hσ h
 have h2:√(X:ℝ)≤√(K:ℝ):=Real.sqrt_le_sqrt (by exact_mod_cast hXK)
 have h3:t*sg X N≤ t*(4*√(K:ℝ)):=ZC (by linarith) ht
 have ey:√(N:ℝ)^2=N:=ZL (ZJ N)
 rw[gf_eq,Real.sqrt_mul (ZJ X)]
 have h4:=ZD h2 (ZAx (N:ℝ))
 have h5:=ZD hNK (ZAx (N:ℝ))
 linarith only[h3,ey,h4,h5]
def small_det {q:Fld} {K N Y:ℕ} {γ t W:ℝ} (ht:1000≤ t) (htW:t≤W) (hN:1≤N)
  (hNW:√(N:ℝ)≤W) (hKW:W^9≤√(K:ℝ)) (hY:(Y:ℝ)≤7*K/8)
  (hγ:γ=bt K N-W^6/√(K:ℝ))
  (ha:∀i,0≤q.1 i) (hω:∀k,0≤q.2.2 k)
  (hlow:(K:ℝ)/γ-2*t*√(K:ℝ)/γ≤∑ i∈ZH K,q.1 i)
  (hup:(∀k < K,∑ i∈ZH (k+1),q.1 i≤((k+1:ℕ):ℝ)/γ+2*t*√((k+1:ℕ):ℝ)/γ)∧
   (∀l < N,∑ j∈ZH (l+1),q.2.1 j≤((l+1:ℕ):ℝ)/(1-γ)+2*t*√((l+1:ℕ):ℝ)/(1-γ))∧
   (∀k < K,pot 0 0 (fun j i=>q.2.2 (j,i+k)) (K-k) N≤gf (K-k) N+t*sg (K-k) N)∧
   (∀l < N,pot 0 0 (fun j i=>q.2.2 (j+l,i)) K (N-l)≤gf K (N-l)+t*sg K (N-l))):
  q∉exitEarly Y K N:=by
 obtain ⟨u1,u2,u3,u4⟩:=hup
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 have ex:√(K:ℝ)^2=K:=ZL (ZJ K)
 have ey:√(N:ℝ)^2=N:=ZL (ZJ N)
 obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10⟩:=small_real ht htW hy hNW hKW ex.symm rfl
  (show γ=√(K:ℝ)/(√(K:ℝ)+√(N:ℝ))-W^6/√(K:ℝ) from hγ) rfl
 have hx0:0 < √(K:ℝ):=by linarith
 have ht0:0≤ t:=by linarith
 have hK:1≤K:=by
  have:0 < (K:ℝ):=Real.sqrt_pos.1 hx0
  exact_mod_cast this
 have hg0:0 < γ:=by linarith
 have hdiv:∀z:ℝ,0≤z→ z≤√(K:ℝ)→2*t*z/γ≤4*t*√(K:ℝ):=by
  intro z h0 hz
  calc
   2*t*z/γ=2*t*z*(1/γ):=by ring
   _≤2*t*z*2:=ZC g7 (by positivity)
   _≤2*t*√(K:ℝ)*2:=by gcongr
   _=_:=by ring
 have hpot:(K:ℝ)*(1/γ)-4*t*√(K:ℝ)≤pot q.1 q.2.1 (fun j i=>q.2.2 (j,i)) K N:=by
  have e:=exit_top_le (b:=q.2.1) ha (fun j i=>hω (j,i)) (show K-1 < K by omega) N
  rw[show K-1+1=K by omega] at e
  have e2:=pot_nonneg (a:=0) (b:=0) (fun _=>le_rfl) (fun _=>le_rfl)
   (fun j i=>hω (j,i+(K-1))) (K-(K-1)) N
  have e3:=hdiv √(K:ℝ) hx0.le le_rfl
  have e4:(K:ℝ)/γ=K*(1/γ):=by ring
  linarith
 have xw:√(K:ℝ)*√(N:ℝ)≤√(K:ℝ)*W:=ZC hNW hx0.le
 have big:√(K:ℝ)*(8*(1+16*t+5*W)) < √(K:ℝ)*W^6:=mul_lt_mul_of_pos_left g9 hx0
 have hx1:1≤√(K:ℝ):=by linarith
 have hKθ:(K:ℝ)*(W^6/√(K:ℝ))=√(K:ℝ)*W^6:=by
  rw[←mul_div_assoc,div_eq_iff hx0.ne'];linear_combination (-W^6)*ex
 have i1:0≤ t*√(K:ℝ):=by positivity
 have i2:0≤√(K:ℝ)*W:=ZW hx0.le (by linarith)
 have hK0:(0:ℝ)≤K:=ZJ K
 rintro (⟨l,hl,h⟩ | ⟨k,hk,h⟩)
 ·unfold rightExit at h
  have h1:=u2 l hl
  have h2:=u4 l hl
  have hNl:√((N-l:ℕ):ℝ)≤√(N:ℝ):=Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N l)
  have h3:=gf_sg_le ht0 hK le_rfl (show 1≤N-l by omega) (hNl.trans g8)
  have h4:((l+1:ℕ):ℝ)/(1-γ)+2*t*√((l+1:ℕ):ℝ)/(1-γ)≤√(K:ℝ):=by
   rw[←add_div]
   refine ZU (div_le_div_of_nonneg_right ?_ (by linarith)) g10
   have a1:((l+1:ℕ):ℝ)≤N:=by exact_mod_cast hl
   have a2:√((l+1:ℕ):ℝ)≤√(N:ℝ):=Real.sqrt_le_sqrt a1
   have a3:2*t*√((l+1:ℕ):ℝ)≤2*t*√(N:ℝ):=ZC a2 (by linarith)
   rw[ey];linarith
  have h5:√(K:ℝ)*√((N-l:ℕ):ℝ)≤√(K:ℝ)*W:=ZC (hNl.trans hNW) hx0.le
  have h6:=ZC g6 hK0
  rw[hKθ] at h6
  linarith
 ·unfold topExit at h
  have hkr:(k:ℝ)≤7*K/8:=ZU (by exact_mod_cast hk.le) hY
  have hkK:k < K:=by
   have:(k:ℝ) < K:=by
    have:(0:ℝ) < K:=by exact_mod_cast hK
    linarith
   exact_mod_cast this
  have h1:=u1 k hkK
  have h2:=u3 k hkK
  have h3:=gf_sg_le ht0 (show 1≤K-k by omega) (Nat.sub_le K k) hN g8
  have h4:=hdiv √((k+1:ℕ):ℝ) (ZAx _) (Real.sqrt_le_sqrt (by exact_mod_cast hkK))
  have h5:((k+1:ℕ):ℝ)/γ=k*(1/γ)+1/γ:=by push_cast;ring
  rw[h5] at h1
  have h6:((K-k:ℕ):ℝ)=K-k:=Nat.cast_sub hkK.le
  rw[h6] at h3
  have h7:(K:ℝ)/8*(W^6/√(K:ℝ))≤(K-k)*(1/γ-1):=
   mul_le_mul (by linarith) g6 g4.le (by linarith)
  have h8:(K:ℝ)/8*(W^6/√(K:ℝ))=√(K:ℝ)*W^6/8:=by rw[←hKθ];ring
  rw[h8] at h7
  have h9:√(K:ℝ)*(1+16*t+5*W)=√(K:ℝ)+16*(t*√(K:ℝ))+5*(√(K:ℝ)*W):=by ring
  have h10:0≤ t*√(K:ℝ):=by positivity
  have h11:1000*√(K:ℝ)≤ t*√(K:ℝ):=ZD ht hx0.le
  linarith
def exitSmall {C1:ℝ} (hC:1≤C1):ExitSmall C1:=by
 intro κ hκ hκ1 M
 have hC0:0 < C1:=by linarith
 have ha:0 < C1*κ:=by positivity
 obtain ⟨n1,h1⟩:=decay ha M 1 (show (0:ℝ) < 42 by norm_num)
 have t2:Tendsto (fun n:ℕ=>(n:ℝ)^(C1*κ)) atTop atTop:=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
 obtain ⟨n2,h2⟩:=eventually_atTop.1 (t2.eventually_ge_atTop 1000)
 refine ⟨max n1 n2,fun n hn K N Y hN hK hNt hKt hY=>?_⟩
 obtain ⟨hn1,g1⟩:=h1 n (ZU (le_max_left _ _) hn)
 have g2:=h2 n (ZU (le_max_right _ _) hn)
 have hn1r:(1:ℝ)≤n:=by exact_mod_cast hn1
 have hNn:(N:ℝ)≤n:=by
  refine hNt.trans ((ZM hn1r ?_).trans (Real.rpow_one _).le)
  have:=(lt_div_iff₀ (by positivity)).1 hκ1
  linarith only[this,ha]
 have htW:(n:ℝ)^(C1*κ)≤(n:ℝ)^(50*C1*κ):=
  ZM hn1r (by linarith only[ha])
 rw[pw (50*C1*κ) 2 (100*C1*κ) (by push_cast;ring)] at hNt
 rw[pw (50*C1*κ) 18 (900*C1*κ) (by push_cast;ring)] at hKt
 rw[pw (50*C1*κ) 6 (300*C1*κ) (by push_cast;ring)]
 generalize (n:ℝ)^(C1*κ)=t at*
 generalize (n:ℝ)^(50*C1*κ)=W at*
 rw[show W^18=(W^9)^2 by ring] at hKt
 have hW0:0 < W:=by linarith
 have hNW:√(N:ℝ)≤W:=Real.sqrt_le_iff.2 ⟨hW0.le,hNt⟩
 have hKW:W^9≤√(K:ℝ):=Real.le_sqrt_of_sq_le hKt
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 obtain ⟨γ,hγ⟩:∃γ,γ=bt K N-W^6/√(K:ℝ):=⟨_,rfl⟩
 rw[←hγ]
 obtain ⟨c1,c2,-⟩:=small_real g2 htW hy hNW hKW rfl rfl
  (show γ=√(K:ℝ)/(√(K:ℝ)+√(N:ℝ))-W^6/√(K:ℝ) from hγ) rfl
 have hp:0 < γ:=by linarith
 have hq:0 < 1-γ:=by linarith
 have hK1:1≤K:=by
  have h0:0 < W^9:=by positivity
  have:0 < (K:ℝ):=Real.sqrt_pos.1 (by linarith)
  exact_mod_cast this
 have up:=L166 (s:=t) hp hq hK1 hN
  (fun k=>((k+1:ℕ):ℝ)/γ+2*t*√((k+1:ℕ):ℝ)/γ)
  (fun l=>((l+1:ℕ):ℝ)/(1-γ)+2*t*√((l+1:ℕ):ℝ)/(1-γ))
  (fun k _=>(sum_dev hp (show 1≤k+1 by omega) t).1.trans (ZK (ex14 t)))
  (fun l _=>(sum_dev hq (show 1≤l+1 by omega) t).1.trans (ZK (ex14 t)))
 have low:=ev_le (L51 hp hq) ((sum_dev hp hK1 t).2.trans (ZK (ex14 t)))
 have hE:=Real.exp_pos (-t)
 refine ZU (measure_mono_ae ?_) ((measure_union_le _ _).trans ((ZY up low).trans ?_))
 ·filter_upwards [field_ae hp hq] with x hx hbad
  by_contra hc
  refine small_det g2 htW hN hNW hKW hY hγ hx.1 hx.2.2 ?_ (by_contra fun hh=>hc (Or.inl hh)) hbad
  by_contra hh
  exact hc (Or.inr (not_le.1 hh).le)
 ·rw[←ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ZK (ZU ?_ g1)
  have hKr:(K:ℝ)≤9*n:=by exact_mod_cast hK
  have:4*((K:ℝ)+N)+2≤42*((n:ℝ)+1)^1:=by rw[pow_one];linarith
  calc
   _=(4*((K:ℝ)+N)+2)*ZI (-t):=by ring
   _≤_:=ZD this hE.le
end DL.H7
namespace DL.H7
open DL.H5
def big_H {x y σ t:ℝ} (hx:1≤x) (hy:1≤y) (hyx:y≤2*x) (hσ:0 < σ) (ht:1000≤ t)
  (hyt:t^5≤y^2) (h:σ^3*(x*y)=(x+y)^4):8*(t/σ)*(x+y)^2≤x*y:=by
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have ht0:0 < t:=by linarith
 have e:8*(t/σ)*(x+y)^2=8*t*(x+y)^2/σ:=by ring
 rw[e,ZX hσ,←ZV (by positivity) (by positivity) three_ne_zero]
 have h1:4608*t^3≤y^2:=by
  refine ZU ?_ hyt
  have:4608≤ t^2:=by
   have:=ZO (by norm_num) ht 2
   linarith only[this]
  calc
   4608*t^3≤ t^2*t^3:=ZD this (by positivity)
   _=t^5:=by ring
 have h2:(x+y)^2≤9*x^2:=by
  calc
   (x+y)^2≤(3*x)^2:=ZO (by positivity) (by linarith) 2
   _=_:=by ring
 have h3:512*t^3*(x+y)^2≤x^2*y^2:=by
  calc
   512*t^3*(x+y)^2≤512*t^3*(9*x^2):=ZC h2 (by positivity)
   _=x^2*(4608*t^3):=by ring
   _≤_:=ZC h1 (by positivity)
 calc
  (8*t*(x+y)^2)^3=(x+y)^4*(512*t^3*(x+y)^2):=by ring
  _≤(x+y)^4*(x^2*y^2):=ZC h3 (by positivity)
  _=(x*y*σ)^3:=by rw[←h];ring
def up_side {K N k:ℕ} (hK:1≤K) (hN:1≤N) (hk:k < K) {s S T p g:ℝ} (hs:1≤ s)
  (hxs:2176*s < √(K:ℝ)) (hys:2176*s < √(N:ℝ)) (hp:0 < p)
  (hpg:1/p≤(1+√(N:ℝ)/√(K:ℝ))+g)
  (hT:T≤gf (K-k) N+s*sg (K-k) N)
  (hS:S≤(((k+1:ℕ):ℝ)*(1+(1+√(N:ℝ)/√(K:ℝ))/(2*sg K N))+s/((1+√(N:ℝ)/√(K:ℝ))/(2*sg K N)))/p):
  S+T≤gf K N+20*(s*sg K N)+
   g*(((k+1:ℕ):ℝ)*(1+(1+√(N:ℝ)/√(K:ℝ))/(2*sg K N))+s/((1+√(N:ℝ)/√(K:ℝ))/(2*sg K N))):=by
 obtain ⟨hσ,h⟩:=sg_spec hK hN
 obtain ⟨hτ,h'⟩:=sg_spec (show 1≤K-k by omega) hN
 have hx:1≤√(K:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hK)
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 have hz:1≤√((K-k:ℕ):ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast (by omega:1≤K-k))
 have hzx:√((K-k:ℕ):ℝ)≤√(K:ℝ):=Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le K k)
 have ek:√(K:ℝ)^2-√((K-k:ℕ):ℝ)^2=k:=by
  rw[ZL (ZJ _),ZL (ZJ _),Nat.cast_sub hk.le]
  ring
 obtain ⟨c,hc⟩:∃c,c=1+√(N:ℝ)/√(K:ℝ):=⟨_,rfl⟩
 rw[←hc] at hpg hS ⊢
 have hc0:0 < c:=by rw[hc];positivity
 have hu:0 < c/(2*sg K N):=by positivity
 have hs0:0 < s:=by linarith
 obtain ⟨B,hB⟩:∃B,B=((k+1:ℕ):ℝ)*(1+c/(2*sg K N))+s/(c/(2*sg K N)):=⟨_,rfl⟩
 rw[←hB] at hS ⊢
 have hB0:0≤B:=by rw[hB];positivity
 have h1:S≤c*B+g*B:=by
  calc
   S≤B/p:=hS
   _=(1/p)*B:=by ring
   _≤(c+g)*B:=ZD hpg hB0
   _=_:=by ring
 have h2:c*B=c*((k:ℝ)+1)+c*((k:ℝ)+1)*(c/(2*sg K N))+2*(s*sg K N):=by
  have:c*(s/(c/(2*sg K N)))=2*(s*sg K N):=by field_simp
  rw[hB,mul_add,this];push_cast;ring
 have h3:0≤c*((k:ℝ)+1)*(c/(2*sg K N)):=by positivity
 have h4:0≤ s*sg K N:=by positivity
 exact exit_upper hx hy hz hzx hσ hτ hs h h' hc hxs hys hT (by rw[ek];linarith)
def low_side {K N:ℕ} (hK:1≤K) (hN:1≤N) {s t p:ℝ} (hs:1≤ s) (ht:1000≤ t)
  (hH:8*(t/sg K N)*(√(K:ℝ)+√(N:ℝ))^2≤√(K:ℝ)*√(N:ℝ))
  (hp:p=√(K:ℝ)/(√(K:ℝ)+√(N:ℝ))-t/sg K N):
  0 < p∧p < 1∧∃m:ℕ,m < K∧∀S T:ℝ,
   ((m+1:ℕ):ℝ)/p-2*s*√((m+1:ℕ):ℝ)/p≤S→ gf (K-m) N-9*s*sg (K-m) N≤T→
   gf K N+t^2*sg K N/2-8*(s*(t*sg K N))-18*(s*sg K N)≤S+T:=by
 obtain ⟨hσ,h⟩:=sg_spec hK hN
 have hx:1≤√(K:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hK)
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 obtain ⟨p0,p1,m,hm,h2,h3,h4⟩:=exit_lower hx hy hσ (by linarith) h hp hH
 refine ⟨p0,p1,m,hm,fun S T hS hT=>?_⟩
 obtain ⟨hτ,h'⟩:=sg_spec (show 1≤K-m by omega) hN
 have hz:0 < √((K-m:ℕ):ℝ):=Real.sqrt_pos.2 (by exact_mod_cast (by omega:0 < K-m))
 have hzx:√((K-m:ℕ):ℝ)≤√(K:ℝ):=Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le K m)
 have h5:=scale_half (by linarith) (by linarith:0 < √(N:ℝ)) hz hσ hτ hzx h2 h h'
 have h6:9*s*sg (K-m) N≤9*s*(2*sg K N):=ZC h5 (by linarith)
 have h7:2*s*√((m+1:ℕ):ℝ)/p≤2*s*(4*(t*sg K N)):=by
  rw[mul_div_assoc];exact ZC h4 (by linarith)
 have h8:((m+1:ℕ):ℝ)/p=m/p+1/p:=by push_cast;ring
 have h9:0 < 1/p:=by positivity
 rw[h8] at hS
 unfold gf at hT ⊢
 linarith
def inv_rate {x y δ p c:ℝ} (hx:1≤x) (hy:1≤y) (hδ:0≤δ) (hc:c=1+y/x)
  (hH:8*δ*(x+y)^2≤x*y) (hp:p=x/(x+y)-δ):1/p≤c+2*c^2*δ:=by
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have hc0:0 < c:=by rw[hc];positivity
 have hcx:c*x=x+y:=by rw[hc];field_simp
 have e:p*c=1-c*δ:=by
  have:x/(x+y)*c=1:=by rw[←hcx];field_simp
  rw[hp,sub_mul,this];ring
 have h1:8*(c*δ)≤1:=by
  refine ZR ?_ (show 0 < x*(x+y) by positivity)
  calc
   8*(c*δ)*(x*(x+y))=8*δ*((c*x)*(x+y)):=by ring
   _=8*δ*(x+y)^2:=by rw[hcx];ring
   _≤x*y:=hH
   _≤1*(x*(x+y)):=by
     rw[one_mul];exact ZC (by linarith) hx0.le
 have hp0:0 < p:=by
  by_contra hh
  have:=ZW (by linarith:0≤-p) hc0.le
  linarith
 rw[ZX hp0]
 have h2:0≤c*δ:=by positivity
 calc
  (1:ℝ)≤(1-c*δ)*(1+2*(c*δ)):=by
    have:=ZW h2 (show 0≤1-2*(c*δ) by linarith)
    linarith only[this]
  _=(c+2*c^2*δ)*p:=by rw[←e];ring
def big_final {G P s t σ e:ℝ} (hσ:0 < σ) (hs:1≤ s) (hts:1000*s≤ t)
  (h1:G+t^2*σ/2-8*(s*(t*σ))-18*(s*σ)≤P) (h2:P≤G+20*(s*σ)+e)
  (he:e≤144*(s*(t*σ))):False:=by
 have ht:0 < t:=by linarith
 have a1:1000*s*(t*σ)≤ t*(t*σ):=ZD hts (by positivity)
 have a2:s*σ*1≤ s*σ*t:=ZC (by linarith) (by positivity)
 have a3:0 < s*(t*σ):=by positivity
 linarith
def excess_le {c σ s t M:ℝ} (hc1:1≤c) (hc3:c≤3) (hσ:0 < σ) (hcσ:c≤σ) (hs:1≤ s)
  (ht:0 < t) (hM0:0≤M) (hM:M≤2*σ^2+1):
  2*c^2*(t/σ)*(M*(1+c/(2*σ))+s/(c/(2*σ)))≤144*(s*(t*σ)):=by
 have hc0:0 < c:=by linarith
 have hσ1:1≤σ:=by linarith
 have hs0:0 < s:=by linarith
 have u1:c/(2*σ)≤1:=by rw[div_le_one (by positivity)];linarith
 have e1:s/(c/(2*σ))=2*(s*σ)/c:=by field_simp
 have e2:2*(s*σ)/c≤2*(s*σ):=div_le_self (by positivity) hc1
 have sq1:σ≤σ^2:=le_self_pow₀ hσ1 two_ne_zero
 have b1:M*(1+c/(2*σ))≤(3*σ^2)*2:=
  mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
 have b2:s*σ≤ s*σ^2:=ZC sq1 hs0.le
 have b3:1*σ^2≤ s*σ^2:=ZD hs (by positivity)
 have b4:M*(1+c/(2*σ))+s/(c/(2*σ))≤8*(s*σ^2):=by rw[e1];linarith
 have b5:c^2≤9:=by
  have:=ZO hc0.le hc3 2
  linarith only[this]
 calc
  2*c^2*(t/σ)*(M*(1+c/(2*σ))+s/(c/(2*σ)))≤2*c^2*(t/σ)*(8*(s*σ^2)):=
    ZC b4 (by positivity)
  _=c^2*(16*(s*(t*σ))):=by field_simp;ring
  _≤9*(16*(s*(t*σ))):=ZD b5 (by positivity)
  _=_:=by ring
def window_lt {x y σ:ℝ} (hx:1≤x) (hy:1000000≤y) (hyx:y≤2*x) (hσ:0 < σ)
  (h:σ^3*(x*y)=(x+y)^4):2*σ^2 < x^2:=by
 have hx0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have h1:2*σ < x:=by
  rw[←pow_lt_pow_iff_left₀ (by positivity) hx0.le three_ne_zero]
  refine lt_of_mul_lt_mul_right ?_ (show 0≤x*y by positivity)
  calc
   (2*σ)^3*(x*y)=8*(x+y)^4:=by rw[←h];ring
   _≤8*(3*x)^4:=by
     have:=ZO (by positivity) (show x+y≤3*x by linarith) 4
     linarith
   _=x^4*648:=by ring
   _ < x^4*y:=mul_lt_mul_of_pos_left (by linarith) (by positivity)
   _=x^3*(x*y):=by ring
 have:=pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
 linarith only[this,sq_nonneg σ]
def conc_shift {n:ℕ} {r e:ℝ} (h:wLaw {ω | ∃X N:ℕ,1≤X∧X≤n∧1≤N∧N≤n∧
  r*sg X N < |pot 0 0 (fun j i=>ω (j,i)) X N-gf X N|}≤ZG e)
  (j0 i0:ℕ) {X N:ℕ} (hX:1≤X) (hXn:X≤n) (hN:1≤N) (hNn:N≤n):
  wLaw {ω | pot 0 0 (fun j i=>ω (j+j0,i+i0)) X N < gf X N-r*sg X N}≤ZG e:=by
 refine ZU (measure_mono fun ω hω=>?_) (ev_le (shift_mp j0 i0) h)
 have hω':pot 0 0 (fun j i=>ω (j+j0,i+i0)) X N < gf X N-r*sg X N:=hω
 exact ⟨X,N,hX,hXn,hN,hNn,lt_abs.2 (Or.inr (by linarith))⟩
end DL.H7
namespace DL.H7
open DL.H5
noncomputable def lvl (s u p:ℝ) (k:ℕ):ℝ:=(((k+1:ℕ):ℝ)*(1+u)+s/u)/p
def lvl_ev {p u s:ℝ} (hp:0 < p) (hu:0 < u) (hu1:u≤1/2) (k:ℕ):
  expSeq p {a | lvl s u p k≤∑ i∈ZH (k+1),a i}≤ZG (2*ZI (-s)):=
 (sum_upper hp hu hu1 (k+1) s).trans (ZK (by linarith [Real.exp_pos (-s)]))
def half_le {K N:ℕ} (hK:1≤K) (hN:1≤N):
  0 < (1+√(N:ℝ)/√(K:ℝ))/(2*sg K N)∧(1+√(N:ℝ)/√(K:ℝ))/(2*sg K N)≤1/2∧
   1+√(N:ℝ)/√(K:ℝ)≤ sg K N:=by
 obtain ⟨hσ,h⟩:=sg_spec hK hN
 have hc:=c_le_scale (Real.one_le_sqrt.2 (by exact_mod_cast hK))
  (Real.one_le_sqrt.2 (by exact_mod_cast hN)) hσ h
 refine ⟨by positivity,?_,hc⟩
 rw[ZDx (by positivity) two_pos];linarith
def early_bound {K N Y:ℕ} {s t p r e:ℝ} (hs:1≤ s) (hts:1000*s≤ t) (ht:1000≤ t)
  (hK:1≤K) (hN:1≤N) (hNK:√(N:ℝ)≤2*√(K:ℝ)) (hxs:2176*s < √(K:ℝ))
  (hy6:1000000≤√(N:ℝ)) (hys:2176*s < √(N:ℝ)) (hY:(Y:ℝ)≤2*(sg K N)^2)
  (hH:8*(t/sg K N)*(√(K:ℝ)+√(N:ℝ))^2≤√(K:ℝ)*√(N:ℝ))
  (hp:p=√(K:ℝ)/(√(K:ℝ)+√(N:ℝ))-t/sg K N) (hr:r≤9*s)
  (hC:∀m < K,wLaw {ω | pot 0 0 (fun j i=>ω (j+0,i+m)) (K-m) N < gf (K-m) N-r*sg (K-m) N}
   ≤ZG e) (he:0≤e):
  fieldLaw p (1-p) 1 (exitEarly Y K N)≤
   ZG (4*((K:ℝ)+N)*ZI (-s)+(2*ZI (-s)+e)):=by
 obtain ⟨hσ,h⟩:=sg_spec hK hN
 have hx:1≤√(K:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hK)
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 have hx0:0 < √(K:ℝ):=by linarith
 have hy0:0 < √(N:ℝ):=by linarith
 obtain ⟨p0,p1,m,hm,low⟩:=low_side hK hN hs ht hH hp
 have q0:0 < 1-p:=by linarith
 obtain ⟨u0,u1,u2⟩:=half_le hK hN
 obtain ⟨v0,v1,-⟩:=half_le hN hK
 have hδ:0≤ t/sg K N:=by positivity
 have hip:=inv_rate hx hy hδ rfl hH hp
 have hiq:1/(1-p)≤(1+√(K:ℝ)/√(N:ℝ))+0:=by
  have e1:1+√(K:ℝ)/√(N:ℝ)=1/(√(N:ℝ)/(√(K:ℝ)+√(N:ℝ))):=by field_simp;ring
  have e2:√(N:ℝ)/(√(K:ℝ)+√(N:ℝ))=1-√(K:ℝ)/(√(K:ℝ)+√(N:ℝ)):=by field_simp;ring
  rw[add_zero,e1]
  exact one_div_le_one_div_of_le (by positivity) (by rw[e2,hp];linarith)
 have up:=L166 (s:=s) p0 q0 hK hN
  (lvl s ((1+√(N:ℝ)/√(K:ℝ))/(2*sg K N)) p) (lvl s ((1+√(K:ℝ)/√(N:ℝ))/(2*sg N K)) (1-p))
  (fun k _=>lvl_ev p0 u0 u1 k) (fun l _=>lvl_ev q0 v0 v1 l)
 have l1:=ev_le (L51 p0 q0) ((sum_dev p0 (show 1≤ m+1 by omega) s).2.trans
  (ZK (ex14 s)))
 have l2:=ev_le (L50 p0 q0) (hC m hm)
 have hE:=Real.exp_pos (-s)
 refine ZU (measure_mono_ae ?_) ((measure_union_le _ _).trans ((ZY up
  ((measure_union_le _ _).trans (ZY l1 l2))).trans (le_of_eq ?_)))
 ·filter_upwards [field_ae p0 q0] with q hq hbad
  by_contra hc
  have c0:=fun h=>hc (Or.inl h)
  have c1:=fun h=>hc (Or.inr (Or.inl h))
  have c2:=fun h=>hc (Or.inr (Or.inr h))
  obtain ⟨a1,a2,a3,a4⟩:=by_contra fun hh=>c0 hh
  have b1:((m+1:ℕ):ℝ)/p-2*s*√((m+1:ℕ):ℝ)/p≤∑ i∈ZH (m+1),q.1 i:=by
   by_contra hh
   exact c1 (not_le.1 hh).le
  have b2:gf (K-m) N-r*sg (K-m) N≤pot 0 0 (fun j i=>q.2.2 (j,i+m)) (K-m) N:=by
   by_contra hh
   exact c2 (not_le.1 hh)
  have b3:=(sg_spec (show 1≤K-m by omega) hN).1
  have b4:r*sg (K-m) N≤9*s*sg (K-m) N:=ZD hr b3.le
  have b5:=low _ _ b1 (show gf (K-m) N-9*s*sg (K-m) N≤_ by linarith)
  have b6:=exit_top_le (b:=q.2.1) hq.1 (fun j i=>hq.2.2 (j,i)) hm N
  have b7:=b5.trans b6
  rcases hbad with ⟨l,hl,hh⟩ | ⟨k,hk,hh⟩
  ·unfold rightExit at hh
   have d1:=a4 l hl
   rw[gf_comm K,sg_comm K] at d1
   have d2:=up_side hN hK hl hs hys hxs q0 hiq d1 (a2 l hl)
   rw[gf_comm N,sg_comm N,zero_mul] at d2
   refine big_final hσ hs hts b7 (hh.trans d2) ?_
   positivity
  ·unfold topExit at hh
   have hkK:k < K:=by
    have w:=window_lt hx hy6 hNK hσ h
    rw[ZL (ZJ K)] at w
    have:(k:ℝ) < K:=lt_of_le_of_lt (ZU (by exact_mod_cast hk.le) hY) w
    exact_mod_cast this
   have d2:=up_side hK hN hkK hs hxs hys p0 hip (a3 k hkK) (a1 k hkK)
   refine big_final hσ hs hts b7 (hh.trans d2) ?_
   have c3:1+√(N:ℝ)/√(K:ℝ)≤3:=by
    have:√(N:ℝ)/√(K:ℝ)≤2:=by rw[ZX hx0];exact hNK
    linarith
   have c4:1≤1+√(N:ℝ)/√(K:ℝ):=by
    have:0 < √(N:ℝ)/√(K:ℝ):=by positivity
    linarith
   have c5:(k:ℝ)≤2*(sg K N)^2:=ZU (by exact_mod_cast hk.le) hY
   exact excess_le c4 c3 hσ u2 hs (by linarith) (ZJ _) (by push_cast;linarith)
 ·rw[←ENNReal.ofReal_add (by positivity) he,←ENNReal.ofReal_add (by positivity) (by positivity)]
def top_bound {K N:ℕ} {s t p r e:ℝ} (hs:1≤ s) (hts:1000*s≤ t) (ht:1000≤ t)
  (hK:1≤K) (hN:1≤N) (hxs:2176*s < √(K:ℝ)) (hys:2176*s < √(N:ℝ))
  (hH:8*(t/sg K N)*(√(K:ℝ)+√(N:ℝ))^2≤√(K:ℝ)*√(N:ℝ))
  (hp:p=√(K:ℝ)/(√(K:ℝ)+√(N:ℝ))+t/sg K N) (hr:r≤9*s)
  (hC:∀m < N,wLaw {ω | pot 0 0 (fun j i=>ω (j+m,i+0)) K (N-m) < gf K (N-m)-r*sg K (N-m)}
   ≤ZG e) (he:0≤e):
  fieldLaw p (1-p) 1 (exitTop K N)≤
   ZG (4*((K:ℝ)+N)*ZI (-s)+(2*ZI (-s)+e)):=by
 obtain ⟨hσ,h⟩:=sg_spec hK hN
 have hx0:0 < √(K:ℝ):=by linarith
 have hy0:0 < √(N:ℝ):=by linarith
 have hH':8*(t/sg N K)*(√(N:ℝ)+√(K:ℝ))^2≤√(N:ℝ)*√(K:ℝ):=by
  rw[sg_comm N K,add_comm √(N:ℝ),mul_comm √(N:ℝ)];exact hH
 have hp':1-p=√(N:ℝ)/(√(N:ℝ)+√(K:ℝ))-t/sg N K:=by
  have:√(N:ℝ)/(√(N:ℝ)+√(K:ℝ))=1-√(K:ℝ)/(√(K:ℝ)+√(N:ℝ)):=by
   rw[add_comm √(N:ℝ)];field_simp;ring
  rw[this,sg_comm N K,hp];ring
 obtain ⟨q0,q1,m,hm,low⟩:=low_side hN hK hs ht hH' hp'
 have p0:0 < p:=by linarith
 obtain ⟨u0,u1,u2⟩:=half_le hK hN
 obtain ⟨v0,v1,-⟩:=half_le hN hK
 have hδ:0≤ t/sg K N:=by positivity
 have hip:1/p≤(1+√(N:ℝ)/√(K:ℝ))+0:=by
  have e1:1+√(N:ℝ)/√(K:ℝ)=1/(√(K:ℝ)/(√(K:ℝ)+√(N:ℝ))):=by field_simp
  rw[add_zero,e1]
  exact one_div_le_one_div_of_le (by positivity) (by rw[hp];linarith)
 have up:=L166 (s:=s) p0 q0 hK hN
  (lvl s ((1+√(N:ℝ)/√(K:ℝ))/(2*sg K N)) p) (lvl s ((1+√(K:ℝ)/√(N:ℝ))/(2*sg N K)) (1-p))
  (fun k _=>lvl_ev p0 u0 u1 k) (fun l _=>lvl_ev q0 v0 v1 l)
 have l1:=ev_le (L48 p0 q0) ((sum_dev q0 (show 1≤ m+1 by omega) s).2.trans
  (ZK (ex14 s)))
 have l2:=ev_le (L50 p0 q0) (hC m hm)
 have hE:=Real.exp_pos (-s)
 refine ZU (measure_mono_ae ?_) ((measure_union_le _ _).trans ((ZY up
  ((measure_union_le _ _).trans (ZY l1 l2))).trans (le_of_eq ?_)))
 ·filter_upwards [field_ae p0 q0] with q hq hbad
  by_contra hc
  have c0:=fun h=>hc (Or.inl h)
  have c1:=fun h=>hc (Or.inr (Or.inl h))
  have c2:=fun h=>hc (Or.inr (Or.inr h))
  obtain ⟨a1,a2,a3,a4⟩:=by_contra fun hh=>c0 hh
  have b1:((m+1:ℕ):ℝ)/(1-p)-2*s*√((m+1:ℕ):ℝ)/(1-p)≤∑ i∈ZH (m+1),q.2.1 i:=by
   by_contra hh
   exact c1 (not_le.1 hh).le
  have b2:gf K (N-m)-r*sg K (N-m)≤pot 0 0 (fun j i=>q.2.2 (j+m,i)) K (N-m):=by
   by_contra hh
   exact c2 (not_le.1 hh)
  have b3:=(sg_spec hK (show 1≤N-m by omega)).1
  have b4:r*sg K (N-m)≤9*s*sg K (N-m):=ZD hr b3.le
  have b5:=low _ _ b1 (show gf (N-m) K-9*s*sg (N-m) K≤pot 0 0 (fun j i=>q.2.2 (j+m,i)) K (N-m) by
   rw[gf_comm (N-m),sg_comm (N-m)];linarith)
  rw[gf_comm N,sg_comm N] at b5
  have b6:=L33 (a:=q.1) hq.2.1 (fun j i=>hq.2.2 (j,i)) hm K
  have b7:=b5.trans b6
  obtain ⟨k,hk,hh⟩:=hbad
  unfold topExit at hh
  have d2:=up_side hK hN hk hs hxs hys p0 hip (a3 k hk) (a1 k hk)
  rw[zero_mul] at d2
  refine big_final hσ hs hts b7 (hh.trans d2) ?_
  positivity
 ·rw[←ENNReal.ofReal_add (by positivity) he,←ENNReal.ofReal_add (by positivity) (by positivity)]
def exitBig2:ExitBig 2:=by
 intro κ hκ hκ1 M
 obtain ⟨n1,h1⟩:=decay hκ (M+1) 1 (show (0:ℝ) < 182 by norm_num)
 obtain ⟨n3,h3⟩:=DL.conc κ hκ (M+1)
 have t2:Tendsto (fun n:ℕ=>(n:ℝ)^κ) atTop atTop:=
  (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
 obtain ⟨n2,h2⟩:=eventually_atTop.1 (t2.eventually_ge_atTop 1000)
 refine ⟨max (max n1 n2) (max n3 2),fun n hn K N Y hK hNK hNt hY=>?_⟩
 obtain ⟨-,g1⟩:=h1 n (ZU (ZU (le_max_left _ _) (le_max_left _ _)) hn)
 have g2:=h2 n (ZU (ZU (le_max_right _ _) (le_max_left _ _)) hn)
 have hn3:n3≤n:=ZU (ZU (le_max_left _ _) (le_max_right _ _)) hn
 have hn2:2≤n:=ZU (ZU (le_max_right _ _) (le_max_right _ _)) hn
 have g3:=h3 (36*n) (by omega)
 have hr2:(2:ℝ)≤n:=by exact_mod_cast hn2
 have hr0:(0:ℝ) < n:=by linarith
 have hr:(((36*n:ℕ):ℝ))^κ≤9*(n:ℝ)^κ:=by
  have k1:κ≤1/2:=by
   have:=(lt_div_iff₀ (by norm_num:(0:ℝ) < 1000*2)).1 hκ1
   linarith
  have e36:(36:ℝ)^κ≤9:=by
   calc
    (36:ℝ)^κ≤(36:ℝ)^(1/2:ℝ):=ZM (by norm_num) k1
    _=6:=by rw[←Real.sqrt_eq_rpow,show (36:ℝ)=6^2 by norm_num];exact Real.sqrt_sq (by norm_num)
    _≤9:=by norm_num
  push_cast
  rw[Real.mul_rpow (by norm_num) hr0.le]
  exact ZD e36 (Real.rpow_nonneg hr0.le _)
 have hrp:((36*n:ℕ):ℝ)^(-((M+1:ℕ):ℝ))≤(n:ℝ)^(-((M+1:ℕ):ℝ)):=
  Real.rpow_le_rpow_of_nonpos hr0 (by push_cast;linarith) (by
   have:(0:ℝ)≤((M+1:ℕ):ℝ):=ZJ _
   linarith)
 have g3':=g3.trans (ZK hrp)
 have he0:0≤(n:ℝ)^(-((M+1:ℕ):ℝ)):=Real.rpow_nonneg hr0.le _
 have p4:(n:ℝ)^(-((M+1:ℕ):ℝ))+(n:ℝ)^(-((M+1:ℕ):ℝ))≤(n:ℝ)^(-(M:ℝ)):=by
  have e:-(M:ℝ)=-((M+1:ℕ):ℝ)+1:=by push_cast;ring
  rw[e,Real.rpow_add hr0,Real.rpow_one]
  have:=ZC hr2 he0
  linarith only[this]
 replace hNt:=(ZM (show (1:ℝ)≤n by linarith)
  (show 10*κ≤100*2*κ by linarith)).trans hNt
 rw[pw κ 10 (10*κ) (by push_cast;ring)] at hNt
 rw[pw κ 2 (2*κ) (by push_cast;ring)]
 generalize (n:ℝ)^κ=s at*
 generalize ((36*n:ℕ):ℝ)^κ=r at*
 generalize (n:ℝ)^(-((M+1:ℕ):ℝ))=e at*
 have hs1:1≤ s:=by linarith
 have hs0:0 < s:=by linarith
 have hts:1000*s≤ s^2:=by
  rw[sq];exact ZD g2 hs0.le
 have ht:1000≤ s^2:=by linarith
 have hy4:s^4≤√(N:ℝ):=Real.le_sqrt_of_sq_le (ZU (by
  rw[←pow_mul];exact ZCx hs1 (by norm_num)) hNt)
 have hs4:1000000*s^2≤ s^4:=by
  have:(1000:ℝ)^2≤ s^2:=ZO (by norm_num) g2 2
  calc
   1000000*s^2≤ s^2*s^2:=ZD (by linarith) (by positivity)
   _=s^4:=by ring
 have hy0:0 < √(N:ℝ):=by linarith
 have hN0:0 < (N:ℝ):=Real.sqrt_pos.1 hy0
 have hN:1≤N:=by exact_mod_cast hN0
 have hK1:1≤K:=by omega
 have hyx:√(N:ℝ)≤2*√(K:ℝ):=by
  refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
  rw[mul_pow,ZL (ZJ K)]
  have:(N:ℝ)≤4*K:=by exact_mod_cast hNK
  linarith
 obtain ⟨hσ,h⟩:=sg_spec hK1 hN
 have hyt:(s^2)^5≤√(N:ℝ)^2:=by
  rw[ZL hN0.le,←pow_mul]
  exact hNt
 have hH:=big_H (Real.one_le_sqrt.2 (by exact_mod_cast hK1)) (Real.one_le_sqrt.2 (by exact_mod_cast hN))
  hyx hσ ht hyt h
 have hC:=fun (j0 i0 X N':ℕ) (a:1≤X) (b:X≤36*n) (c:1≤N') (d:N'≤36*n)=>
  conc_shift g3' j0 i0 a b c d
 have hE:=Real.exp_pos (-s)
 have fin:4*((K:ℝ)+N)*ZI (-s)+(2*ZI (-s)+e)≤(n:ℝ)^(-(M:ℝ)):=by
  refine ZU ?_ p4
  have a1:(K:ℝ)≤9*n:=by exact_mod_cast hK
  have a2:(N:ℝ)≤4*K:=by exact_mod_cast hNK
  have a3:4*((K:ℝ)+N)+2≤182*((n:ℝ)+1)^1:=by rw[pow_one];linarith
  have a4:=(ZD a3 hE.le).trans g1
  linarith
 constructor
 ·exact (top_bound hs1 hts ht hK1 hN (by linarith) (by linarith) hH rfl hr
   (fun m hm=>hC m 0 K (N-m) hK1 (by omega) (by omega) (by omega)) he0).trans
   (ZK fin)
 ·exact (early_bound hs1 hts ht hK1 hN hyx (by linarith) (by linarith) (by linarith) hY hH rfl hr
   (fun m hm=>hC 0 m (K-m) N (by omega) (by omega) hN (by omega)) he0).trans
   (ZK fin)
end DL.H7
namespace DL
open OMA.S_arxiv_2504_12293
def blockEvent2 (lo hi:ℤ) (N N':ℕ) (ub ub' eb eb':ℤ) (Y:ℕ) (a:ℝ):Set Field:=
 {w | ∃e e':ℤ,eb≤e∧e≤eb+Y∧eb'≤e'∧e'≤eb'+Y∧∀y:ℤ,|y|≤Y→
  passS w (e',lo-N'+1) (ub'+y,lo)+passS w (ub+y,hi) (e,hi+N-1)≤
  passS w (e',lo-N'+1) (ub',lo)+passS w (ub,hi) (e,hi+N-1)+a}
structure Blk where
 lo:ℤ
 hi:ℤ
 N:ℕ
 N':ℕ
 X:ℕ
 X':ℕ
 Y:ℕ
 ub:ℤ
 ub':ℤ
 eb:ℤ
 eb':ℤ
 a:ℝ
def Blk.ev (b:Blk):Set Field:=blockEvent2 b.lo b.hi b.N b.N' b.ub b.ub' b.eb b.eb' b.Y b.a
def Blk.basic (b:Blk) (κ:ℝ) (n:ℕ):Prop:=
 b.lo < b.hi∧1≤b.N∧1≤b.N'∧(b.N'=b.N∨((b.N:ℝ)≤(n:ℝ)^κ∧(b.N':ℝ)≤(n:ℝ)^κ))∧b.N≤2*b.X∧b.X≤n∧(b.X:ℤ)=b.eb-b.ub∧(b.X':ℤ)=b.ub'-b.eb'∧
  |(b.X:ℝ)-b.X'|≤(n:ℝ)^κ*(sg b.X b.N)^2∧(b.Y:ℝ)≤(sg b.X b.N)^2∧1≤b.Y∧1≤b.a
def Blk.ok (b:Blk) (κ:ℝ) (n:ℕ):Prop:=b.basic κ n∧2*b.Y≤b.X'
noncomputable def Blk.val (b:Blk) (n:ℕ):ℝ:=b.a^2/b.Y+(n:ℝ)^(-(10:ℝ))
def OneScale':Prop:=∃C:ℝ,0 < C∧∀κ:ℝ,0 < κ→κ < 1/100→∃n0:ℕ,∀n:ℕ,n0≤n→
 ∀b:Blk,b.ok κ n→ staticLaw b.ev≤ZG ((n:ℝ)^(C*κ)*b.val n)
end DL
namespace DL.H5
open DL.H3 (iid)
def sideEv (K N Y W:ℕ) (ω:ℕ×ℕ→ℝ) (p m g:ℕ→ℝ):Prop:=
 (∀s≤Y,∀y≤W,
  (∑ k∈ZH y,m k≤ intr (fun j i=>ω (j,i)) s (K+y) N-intr (fun j i=>ω (j,i)) s K N)∧
  (intr (fun j i=>ω (j,i)) s K N-intr (fun j i=>ω (j,i)) s (K-y) N≤∑ k∈ZH y,p k))∧
 ∀k < W,p k=g k
def SideOK (K N Y W:ℕ) (α γ:ℝ) (w:ℝ≥0∞):Prop:=
 ∃(Ω:Type) (_:MeasurableSpace Ω) (P:Measure Ω) (_:ZN P)
  (ω:Ω→ℕ×ℕ→ℝ) (p m g:Ω→ℕ→ℝ),ZE ω P wLaw∧Measurable p∧
  IndepFun p m P∧ZE m P (iid (ZB α))∧
  ZE g P (iid (ZB γ))∧P {x | ¬ sideEv K N Y W (ω x) (p x) (m x) (g x)}≤w
def sideOK_big {α γ:ℝ} {Y K W N:ℕ} {u v:ℝ≥0∞} (hγ:0 < γ) (hγα:γ < α) (hα:α < 1)
  (hN:1≤N) (hK:Y+W < K)
  (hu:fieldLaw α (1-α) 1 (exitTop (K+W) N)≤u)
  (hv:fieldLaw γ (1-γ) 1 (exitEarly Y (K-W) N)≤v):SideOK K N Y W α γ (u+v):=by
 have hα0:=hγ.trans hγα
 have:=(L150 hγ hγα hα).1
 have:=(L150 hγ hγα hα).2
 have:=ZA hγ
 have:=ZA (sub_pos.2 hγα)
 have:=ZA (sub_pos.2 (hγα.trans hα))
 have:=ZA one_pos
 have f1:ZE Prod.fst (sideLaw' α γ) (sideLaw α γ):=measurePreserving_fst
 have g0:ZE (fun x:Fld=>x.2) (fieldLaw γ (1-γ) 1)
   ((ZF fun _:ℕ=>ZB (1-γ)).prod
    (ZF fun _:ℕ×ℕ=>ZB 1)):=
  measurePreserving_snd (μ:=ZF fun _:ℕ=>ZB γ)
 have g:ZE (fun x:Fld=>x.2.2) (fieldLaw γ (1-γ) 1) wLaw:=
  (measurePreserving_snd (μ:=ZF fun _:ℕ=>ZB (1-γ))).comp g0
 have h:=MeasurePreserving.comp (g:=fun x:Fld=>x.2.2) g (L118 hγ hγα hα)
 refine ⟨_,inferInstance,sideLaw' α γ,inferInstance,fun x=>x.1.1.2.2,fun x=>prow K N x.1,
  fun x=>mrow K N x.1,srow K N,h,(L92 K N).comp measurable_fst,
  indep_of_mp f1 (L92 K N) (mrow_law hγ hγα hα K N).measurable
   (side_indep hα0 (sub_pos.2 hα) (by ring) _ K N),
  (mrow_law hγ hγα hα K N).comp f1,srow_law hγ hγα hα K N,?_⟩
 refine (measure_mono_ae ?_).trans (L57 hγ hγα hα hN hK hu hv)
 filter_upwards [nn_ae hγ hγα hα] with x hx
 intro hn hg
 exact hn ⟨fun s hs y hy=>⟨side_minus hx hg hs (by omega) hy,side_plus hx hg hs (by omega) hy⟩,
  side_agree hx hg (by omega)⟩
def L151 {γ:ℝ} {Y K W N:ℕ} {v:ℝ≥0∞} (hγ:0 < γ) (hγ1:γ < 1)
  (hN:1≤N) (hK:Y+W < K)
  (hv:fieldLaw γ (1-γ) 1 (exitEarly Y (K-W) N)≤v):SideOK K N Y W 1 γ v:=by
 have:=ZA hγ
 have:=ZA (sub_pos.2 hγ1)
 have:=ZA one_pos
 have:=L47 hγ (sub_pos.2 hγ1) one_pos
 let A:=ZF fun _:ℕ=>ZB γ
 let C:=ZF fun _:ℕ=>ZB (1-γ)
 let p:Fld→ℕ→ℝ:=fun x k=>
  if k < K then rows x.1 (fun _=>0) (fun j i=>x.2.2 (j,i)) N (K-1-k) else 0
 let m:Fld→ℕ→ℝ:=fun x k=>x.2.2 (N-1,K+k)
 let g:Fld→ℕ→ℝ:=fun x k=>
  rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) N (if k < K then K-1-k else k)
 have g0:ZE (fun x:Fld=>x.2) (fieldLaw γ (1-γ) 1) (C.prod wLaw):=
  measurePreserving_snd (μ:=A)
 have hω:ZE (fun x:Fld=>x.2.2) (fieldLaw γ (1-γ) 1) wLaw:=
  (measurePreserving_snd (μ:=C)).comp g0
 have hp:Measurable p:=by
  refine measurable_pi_lambda _ fun k=>?_
  by_cases h:k < K
  ·simp only[p,h,if_true]
   exact L93 (fun i=>by fun_prop) (fun j=>ZP) (fun j i=>by fun_prop) N _
  ·simp only[p,h,if_false]
   exact ZP
 have hm:ZE m (fieldLaw γ (1-γ) 1) (iid (ZB 1)):=
  (comp_mp (ZB 1) (e:=fun k:ℕ=>(N-1,K+k)) fun a b h=>by
   have:=congrArg Prod.snd h
   simp only at this
   omega).comp hω
 have hg:ZE g (fieldLaw γ (1-γ) 1) (iid (ZB γ)):=by
  refine (comp_mp (ZB γ) (e:=fun k:ℕ=>if k < K then K-1-k else k) ?_).comp
   (bottom_law hγ (sub_pos.2 hγ1) (by ring) N)
  intro a b h
  dsimp only at h
  split at h<;>split at h<;>omega
 have hi:IndepFun p m (fieldLaw γ (1-γ) 1):=by
  have q1:=measurePreserving_prodAssoc (A.prod C) wLaw wLaw
  have q2:=(MeasurePreserving.id (A.prod C)).prod (glue_mp (ZB 1) (fun k:ℕ×ℕ=>k.2 < K))
  have q3:=measurePreserving_prodAssoc A C wLaw
  have q:=q3.comp (q2.comp q1)
  refine indep_to_mp q hp hm.measurable ?_
  let p':((ℕ→ℝ)×(ℕ→ℝ))×(ℕ×ℕ→ℝ)→ℕ→ℝ:=fun x=>p (x.1.1,x.1.2,x.2)
  let m':(ℕ×ℕ→ℝ)→ℕ→ℝ:=fun x k=>x (N-1,K+k)
  have hp':Measurable p':=hp.comp (by fun_prop)
  have hm':Measurable m':=by fun_prop
  refine (indepFun_prod (μ:=(A.prod C).prod wLaw) (ν:=wLaw) hp' hm').congr
   (ae_of_all _ fun x=>?_) (ae_of_all _ fun x=>?_)
  ·funext k
   show (if k < K then _ else _)=(if k < K then _ else _)
   split
   ·refine rows_congr (X:=K) (fun _ _=>rfl) (fun j hj l hl=>?_) _ (by omega)
    show _=(if l < K then _ else _)
    rw[if_pos hl]
   ·rfl
  ·funext k
   show _=(if K+k < K then _ else _)
   rw[if_neg (by omega)]
 refine ⟨_,inferInstance,fieldLaw γ (1-γ) 1,inferInstance,fun x=>x.2.2,p,m,g,hω,hp,hi,
  hm,hg,(measure_mono_ae ?_).trans hv⟩
 have f0:∀{ι:Type} [Countable ι] (r:ℝ),0 < r→
   ∀ᵐ a ∂(ZF fun _:ι=>ZB r),∀i,0≤a i:=by
  intro ι _ r hr
  have:=ZA hr
  rw[ae_all_iff]
  exact fun i=>(measurePreserving_eval_infinitePi (fun _:ι=>ZB r) i).quasiMeasurePreserving.ae
   (L36 r)
 have a1:ZE (fun x:Fld=>x.1) (fieldLaw γ (1-γ) 1) A:=measurePreserving_fst
 have a2:ZE (fun x:Fld=>x.2.1) (fieldLaw γ (1-γ) 1) C:=
  (measurePreserving_fst (ν:=wLaw)).comp g0
 filter_upwards [a1.quasiMeasurePreserving.ae (f0 γ hγ),a2.quasiMeasurePreserving.ae
  (f0 (1-γ) (sub_pos.2 hγ1)),hω.quasiMeasurePreserving.ae (f0 1 one_pos)] with x n1 n2 n3
 intro hn
 by_contra hc
 apply hn
 have hc:¬ x∈exitEarly Y (K-W) N:=hc
 simp only[exitEarly,Set.mem_ofPred_eq,not_or,not_exists,not_and,not_le] at hc
 have hg:=plusGood_of hN (by omega) (by omega) n1 n2 (fun j i=>n3 (j,i)) hc.1 hc.2
 refine ⟨fun s hs y hy=>⟨?_,?_⟩,fun k hk=>?_⟩
 ·unfold intr
  rw[pot_sub _ _ _ (by omega:K-s≤K+y-s),Finset.sum_Ico_eq_sum_range,
   show K+y-s-(K-s)=y by omega]
  refine Finset.sum_le_sum fun k _=>?_
  obtain ⟨M,rfl⟩:∃M,N=M+1:=⟨N-1,by omega⟩
  show x.2.2 (M+1-1,K+k)≤x.2.2 (M,s+(K-s+k))+max _ 0
  rw[show M+1-1=M by omega,show s+(K-s+k)=K+k by omega]
  exact le_add_of_nonneg_right (le_max_right _ _)
 ·have:=plus_ge n1 n2 (fun j i=>n3 (j,i)) hg hs (by omega:s≤K-W)
   (by omega:K-W≤K-y) (Nat.sub_le K y)
  rw[←sum_back _ (by omega:y≤K)] at this
  refine this.trans (le_of_eq (Finset.sum_congr rfl fun k hk=>?_))
  have:=Finset.mem_range.1 hk
  show _=if k < K then _ else _
  rw[if_pos (by omega)]
  rfl
 ·have h1:=hg 0 (Nat.zero_le _)
  have h2:=(plus_agree (cols_nonneg (a:=x.1) n2 (fun j i=>n3 (j,i)) 0) h1 (K-1-k)
   (by omega)).2
  have hcc:cols x.1 x.2.1 (fun j i=>x.2.2 (j,i)) 0=x.2.1:=rfl
  simp only[hcc,Nat.zero_add] at h2
  show (if k < K then _ else _)=rows _ _ _ N (if k < K then K-1-k else k)
  rw[if_pos (by omega),if_pos (by omega)]
  exact h2.symm
def Bt2 (N N' K K' Y W:ℕ) (a:ℝ):Set ((ℕ×ℕ→ℝ)×(ℕ×ℕ→ℝ)):=
 {v | ∃s∈ZH (Y+1),∃s'∈ZH (Y+1),∀y∈ZH (W+1),
  ((intr (fun j i=>v.2 (j,i)) s' (K'+y) N'-intr (fun j i=>v.2 (j,i)) s' K' N') -
   (intr (fun j i=>v.1 (j,i)) s K N-intr (fun j i=>v.1 (j,i)) s (K-y) N)≤a)∧
  ((intr (fun j i=>v.1 (j,i)) s (K+y) N-intr (fun j i=>v.1 (j,i)) s K N) -
   (intr (fun j i=>v.2 (j,i)) s' K' N'-intr (fun j i=>v.2 (j,i)) s' (K'-y) N')≤a)}
def meas_Bt2 (N N' K K' Y W:ℕ) (a:ℝ):MeasurableSet (Bt2 N N' K K' Y W a):=by
 have e:Bt2 N N' K K' Y W a=⋃ s∈ZH (Y+1),⋃ s'∈ZH (Y+1),
   ⋂ y∈ZH (W+1),{v |
  ((intr (fun j i=>v.2 (j,i)) s' (K'+y) N'-intr (fun j i=>v.2 (j,i)) s' K' N') -
   (intr (fun j i=>v.1 (j,i)) s K N-intr (fun j i=>v.1 (j,i)) s (K-y) N)≤a)∧
  ((intr (fun j i=>v.1 (j,i)) s (K+y) N-intr (fun j i=>v.1 (j,i)) s K N) -
   (intr (fun j i=>v.2 (j,i)) s' K' N'-intr (fun j i=>v.2 (j,i)) s' (K'-y) N')≤a)}:=by
  ext v
  simp only[Bt2,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,exists_prop]
 have m1:=fun s i=>L85 (f:=fun v:(ℕ×ℕ→ℝ)×(ℕ×ℕ→ℝ)=>v.1) measurable_fst s i N
 have m2:=fun s i=>L85 (f:=fun v:(ℕ×ℕ→ℝ)×(ℕ×ℕ→ℝ)=>v.2) measurable_snd s i N'
 rw[e]
 refine Finset.measurableSet_biUnion _ fun s _=>Finset.measurableSet_biUnion _ fun s' _=>
  Finset.measurableSet_biInter _ fun y _=>?_
 exact (measurableSet_le (((m2 _ _).sub (m2 _ _)).sub ((m1 _ _).sub (m1 _ _))) ZP).inter
  (measurableSet_le (((m1 _ _).sub (m1 _ _)).sub ((m2 _ _).sub (m2 _ _))) ZP)
def Bt2_bound {α₁ α₂ γ₁ γ₂ a:ℝ} {N N' K K' Y W:ℕ} {w₁ w₂:ℝ≥0∞}
  (hα₁:0 < α₁) (hα₂:0 < α₂) (hγ₁:0 < γ₁) (hγ₂:0 < γ₂) (ha:0≤a) (hW:1≤W)
  (s1:SideOK K N Y W α₁ γ₁ w₁) (s2:SideOK K' N' Y W α₂ γ₂ w₂):
  (wLaw.prod wLaw) (Bt2 N N' K K' Y W a)≤
   (ZG (2*(a+1/α₂)*(√(α₂*γ₁/W)+max (α₂-γ₁) 0))+w₁)*
   (ZG (2*(a+1/α₁)*(√(α₁*γ₂/W)+max (α₁-γ₂) 0))+w₂)+(w₁+w₂):=by
 obtain ⟨Ω₁,_,P₁,_,ω₁,p₁,m₁,g₁,hω₁,hp₁,i1,hm₁,hg₁,b1⟩:=s1
 obtain ⟨Ω₂,_,P₂,_,ω₂,p₂,m₂,g₂,hω₂,hp₂,i2,hm₂,hg₂,b2⟩:=s2
 have c1:P₁ {x | ∃k < W,p₁ x k≠g₁ x k}≤w₁:=
  (measure_mono fun x ⟨k,hk,hne⟩ hc=>hne (hc.2 k hk)).trans b1
 have c2:P₂ {x | ∃k < W,p₂ x k≠g₂ x k}≤w₂:=
  (measure_mono fun x ⟨k,hk,hne⟩ hc=>hne (hc.2 k hk)).trans b2
 have main:=L165 (a:=a) (W:=W) hα₁ hα₂ hγ₁ hγ₂ ha hW hp₁ hp₂ i1 i2 hm₁ hm₂ hg₁ hg₂ c1 c2
 rw[←(hω₁.prod hω₂).measure_preimage (meas_Bt2 N N' K K' Y W a).nullMeasurableSet]
 have d1:=(Measure.le_map_apply (μ:=P₁.prod P₂) (f:=Prod.fst) measurable_fst.aemeasurable
  {x | ¬ sideEv K N Y W (ω₁ x) (p₁ x) (m₁ x) (g₁ x)}).trans
  ((le_of_eq (by rw[(measurePreserving_fst (μ:=P₁) (ν:=P₂)).map_eq])).trans b1)
 have d2:=(Measure.le_map_apply (μ:=P₁.prod P₂) (f:=Prod.snd) measurable_snd.aemeasurable
  {x | ¬ sideEv K' N' Y W (ω₂ x) (p₂ x) (m₂ x) (g₂ x)}).trans
  ((le_of_eq (by rw[(measurePreserving_snd (μ:=P₁) (ν:=P₂)).map_eq])).trans b2)
 refine ZU (measure_mono fun x hx=>?_) ((measure_union_le _ _).trans
  (ZY main ((measure_union_le _ _).trans (ZY d1 d2))))
 by_cases g1:sideEv K N Y W (ω₁ x.1) (p₁ x.1) (m₁ x.1) (g₁ x.1)
 ·by_cases g2:sideEv K' N' Y W (ω₂ x.2) (p₂ x.2) (m₂ x.2) (g₂ x.2)
  ·left
   obtain ⟨s,hs,s',hs',h⟩:=hx
   have hs:=Finset.mem_range.1 hs
   have hs':=Finset.mem_range.1 hs'
   refine ⟨fun y hy=>?_,fun y hy=>?_⟩
   ·have c:=(h y (Finset.mem_range.2 (by omega))).1
    rw[Finset.sum_sub_distrib]
    exact (sub_le_sub (g2.1 s' (by omega) y hy).1 (g1.1 s (by omega) y hy).2).trans c
   ·have c:=(h y (Finset.mem_range.2 (by omega))).2
    rw[Finset.sum_sub_distrib]
    exact (sub_le_sub (g1.1 s (by omega) y hy).1 (g2.1 s' (by omega) y hy).2).trans c
  ·exact Or.inr (Or.inr g2)
 ·exact Or.inr (Or.inl g1)
def Bt2_congr {N N' K K' Y W:ℕ} {a:ℝ} {v v':(ℕ×ℕ→ℝ)×(ℕ×ℕ→ℝ)}
  (h1:∀j < N,∀i,v.1 (j,i)=v'.1 (j,i)) (h2:∀j < N',∀i,v.2 (j,i)=v'.2 (j,i)):
  v∈Bt2 N N' K K' Y W a↔v'∈Bt2 N N' K K' Y W a:=by
 have e1:=intr_congr (ω:=fun j i=>v.1 (j,i)) (ω':=fun j i=>v'.1 (j,i)) h1
 have e2:=intr_congr (ω:=fun j i=>v.2 (j,i)) (ω':=fun j i=>v'.2 (j,i)) h2
 simp only[Bt2,Set.mem_ofPred_eq,e1,e2]
end DL.H5
namespace DL.H5
open OMA.S_arxiv_2504_12293
def block2_le {lo hi ub ub' eb eb':ℤ} {N N' X X' Y W:ℕ} {a:ℝ} (hlh:lo < hi)
  (hX:(X:ℤ)=eb-ub) (hX':(X':ℤ)=ub'-eb') (hWY:W≤Y) (hW:W≤X+1)
  (hW':Y+W≤X'+1):
  staticLaw (blockEvent2 lo hi N N' ub ub' eb eb' Y a)≤
   (wLaw.prod wLaw) (Bt2 N N' (X+Y+1) (X'+1) Y W a):=by
 have:=ZA one_pos
 have p1:ZE (θne hi eb N Y) (ZF fun _:LSite=>ZB 1) wLaw:=
  comp_mp (ZB 1) (e:=fun k:ℕ×ℕ=>((eb+Y-(k.2:ℤ),hi+N-1-(k.1:ℤ)):LSite))
   (fun k l h=>by
    have h1:=congrArg Prod.fst h
    have h2:=congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (by omega) (by omega))
 have p2:ZE (θsw lo eb' N') (ZF fun _:LSite=>ZB 1) wLaw:=
  comp_mp (ZB 1) (e:=fun k:ℕ×ℕ=>((eb'+(k.2:ℤ),lo-N'+1+(k.1:ℤ)):LSite))
   (fun k l h=>by
    have h1:=congrArg Prod.fst h
    have h2:=congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (by omega) (by omega))
 have g:=glue_mp (ZB 1) (fun u:LSite=>hi≤u.2)
 have hB:=meas_Bt2 N N' (X+Y+1) (X'+1) Y W a
 have hB':MeasurableSet ((fun w=>(θne hi eb N Y w,θsw lo eb' N' w)) ⁻¹'
   Bt2 N N' (X+Y+1) (X'+1) Y W a):=(p1.measurable.prodMk p2.measurable) hB
 rw[←(p1.prod p2).measure_preimage hB.nullMeasurableSet]
 have key:(ZF fun _:LSite=>ZB 1) (blockEvent2 lo hi N N' ub ub' eb eb' Y a)≤
   (ZF fun _:LSite=>ZB 1)
    ((fun w=>(θne hi eb N Y w,θsw lo eb' N' w)) ⁻¹' Bt2 N N' (X+Y+1) (X'+1) Y W a):=by
  have h0:∀ᵐ w ∂(ZF fun _:LSite=>ZB 1),∀u,0≤w u:=by
   rw[ae_all_iff]
   exact fun u=>(measurePreserving_eval_infinitePi (fun _:LSite=>ZB 1) u).quasiMeasurePreserving.ae
    (L36 1)
  refine measure_mono_ae ?_
  filter_upwards [h0] with w hw
  rintro ⟨e,e',he1,he2,he1',he2',h⟩
  refine ⟨(eb+Y-e).toNat,Finset.mem_range.2 (by omega),(e'-eb').toNat,
   Finset.mem_range.2 (by omega),fun y hy=>?_⟩
  have hy:=Finset.mem_range.1 hy
  have es:e=eb+Y-((eb+Y-e).toNat:ℤ):=by omega
  have es':e'=eb'+((e'-eb').toNat:ℤ):=by omega
  generalize (eb+Y-e).toNat=s at es ⊢
  generalize (e'-eb').toNat=s' at es' ⊢
  have n0:=ne_pass w (hi:=hi) (N:=N) (i:=X+Y+1) (x:=ub) es (by omega) (by push_cast;omega)
  have s0:=sw_pass hw (lo:=lo) (N:=N') (i:=X'+1) (x:=ub') es' (by omega) (by push_cast;omega)
  constructor
  ·have n1:=ne_pass w (hi:=hi) (N:=N) (i:=X+Y+1-y) (x:=ub+y) es (by omega) (by omega)
   have s1:=sw_pass hw (lo:=lo) (N:=N') (i:=X'+1+y) (x:=ub'+y) es' (by omega)
    (by push_cast;omega)
   have:=h y (by rw[abs_le];omega)
   dsimp only
   linarith
  ·have n1:=ne_pass w (hi:=hi) (N:=N) (i:=X+Y+1+y) (x:=ub+(-(y:ℤ))) es (by omega)
    (by push_cast;omega)
   have s1:=sw_pass hw (lo:=lo) (N:=N') (i:=X'+1-y) (x:=ub'+(-(y:ℤ))) es' (by omega)
    (by omega)
   have:=h (-(y:ℤ)) (by rw[abs_le];omega)
   dsimp only
   linarith
 refine key.trans (le_of_eq ?_)
 rw[←g.measure_preimage hB'.nullMeasurableSet]
 congr 1
 ext x
 refine Bt2_congr (fun j hj i=>?_) (fun j hj i=>?_)
 ·show (if hi≤hi+N-1-(j:ℤ) then _ else _)=_
  rw[if_pos (by omega)]
  rfl
 ·show (if hi≤lo-N'+1+(j:ℤ) then _ else _)=_
  rw[if_neg (by omega)]
  rfl
def factor_le' {a α γ D W ε:ℝ} (ha:1≤a) (hα:1/3≤α) (hα1:α≤1) (hγ0:0 < γ)
  (hγ1:γ≤1) (hD:0≤D) (hW:1≤W) (hd:α-γ≤D/√W) (hε:0≤ε):
  ZG (2*(a+1/α)*(√(α*γ/W)+max (α-γ) 0))+ZG ε≤
   ZG (8*a*(1+D)/√W+ε):=by
 have hW0:0 < √W:=Real.sqrt_pos.2 (by linarith)
 have h1:1/α≤3:=by rw[ZX (by linarith)];linarith
 have h2:√(α*γ/W)≤1/√W:=by
  rw[Real.sqrt_div' _ (by linarith)]
  refine div_le_div_of_nonneg_right ?_ hW0.le
  have:α*γ≤1:=by nlinarith
  exact Real.sqrt_le_iff.2 ⟨zero_le_one,by linarith⟩
 have h3:max (α-γ) 0≤D/√W:=max_le hd (by positivity)
 have h4:0≤√(α*γ/W)+max (α-γ) 0:=add_nonneg (ZAx _) (le_max_right _ _)
 have h5:0 < 1/α:=one_div_pos.2 (by linarith)
 rw[ENNReal.ofReal_add (by positivity) hε]
 refine ZY (ZK ?_) le_rfl
 calc
  2*(a+1/α)*(√(α*γ/W)+max (α-γ) 0)≤(8*a)*(1/√W+D/√W):=
    mul_le_mul (by linarith) (ZY h2 h3) h4 (by linarith)
  _=_:=by ring
def L8 {lo hi ub ub' eb eb':ℤ} {N N' X X' Y W:ℕ} {a α₁ α₂ γ₁ γ₂ D ε:ℝ}
  (hlh:lo < hi) (hX:(X:ℤ)=eb-ub) (hX':(X':ℤ)=ub'-eb') (hW1:1≤W)
  (hWY:W≤Y) (hW:W≤X+1) (hW':Y+W≤X'+1) (ha:1≤a) (hD:0≤D) (hε:0≤ε)
  (hε1:ε≤1) (hγ₁:0 < γ₁) (hγ₁1:γ₁≤1) (hγ₂:0 < γ₂) (hγ₂1:γ₂≤1)
  (hh₁:1/3≤α₁) (hα₁:α₁≤1) (hh₂:1/3≤α₂) (hα₂:α₂≤1) (hd₁:α₂-γ₁≤D/√(W:ℝ))
  (hd₂:α₁-γ₂≤D/√(W:ℝ)) (s1:SideOK (X+Y+1) N Y W α₁ γ₁ (ZG ε))
  (s2:SideOK (X'+1) N' Y W α₂ γ₂ (ZG ε)):
  staticLaw (blockEvent2 lo hi N N' ub ub' eb eb' Y a)≤
   ZG (128*(1+D)^2*(a^2/W)+4*ε):=by
 have hWr:(1:ℝ)≤W:=by exact_mod_cast hW1
 have hs:0 < √(W:ℝ):=Real.sqrt_pos.2 (by linarith)
 have es:√(W:ℝ)^2=W:=ZL (by linarith)
 refine (block2_le hlh hX hX' hWY hW hW').trans ((Bt2_bound (by linarith) (by linarith) hγ₁ hγ₂
  (by linarith) hW1 s1 s2).trans ?_)
 have f1:=factor_le' ha hh₂ hα₂ hγ₁ hγ₁1 hD hWr hd₁ hε
 have f2:=factor_le' ha hh₁ hα₁ hγ₂ hγ₂1 hD hWr hd₂ hε
 refine (ZY (mul_le_mul' f1 f2) le_rfl).trans ?_
 have hx:0≤8*a*(1+D)/√(W:ℝ):=by positivity
 rw[←ZS (by positivity),←ENNReal.ofReal_add hε hε,
  ←ENNReal.ofReal_add (by positivity) (by positivity)]
 refine ZK ?_
 have e:128*(1+D)^2*(a^2/W)=2*(8*a*(1+D)/√(W:ℝ))^2:=by
  rw[div_pow,es];ring
 rw[e]
 nlinarith [sq_nonneg (8*a*(1+D)/√(W:ℝ)-ε),ZW hε (sub_nonneg.2 hε1)]
end DL.H5
namespace DL.H5
def sg_pos {X N:ℕ} (hX:1≤X) (hN:1≤N):0 < sg X N:=by
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX)
 have hy:0 < √(N:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hN)
 unfold sg
 positivity
def sg_cube {X N:ℕ} (hX:1≤X) (hN:1≤N):
  sg X N^3*(√(X:ℝ)*√(N:ℝ))=(√(X:ℝ)+√(N:ℝ))^4:=by
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX)
 have hy:0 < √(N:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hN)
 have hA:0 < (√(X:ℝ)+√(N:ℝ))^4/(√(X:ℝ)*√(N:ℝ)):=by positivity
 unfold sg
 rw[←ZT,←Real.rpow_mul hA.le]
 norm_num
 field_simp
def L155 {X N:ℕ} (hNX:N≤2*X):√(N:ℝ)≤3/2*√(X:ℝ):=by
 rw[Real.sqrt_le_left (by positivity),mul_pow,ZL (ZJ X)]
 have:(N:ℝ)≤2*X:=by exact_mod_cast hNX
 have:=ZJ (α:=ℝ) X
 linarith
def sg_small {X N:ℕ} {P:ℝ} (hX:1≤X) (hN:1≤N) (hNX:N≤2*X) (hP:1000≤P)
  (hPN:P^10≤N):P*sg X N^2≤X/100:=by
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX)
 have hy:0 < √(N:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hN)
 have hS:=sg_pos hX hN
 have hc:=sg_cube hX hN
 have hyx:=L155 hNX
 have ex:=ZL (ZJ (α:=ℝ) X)
 have ey:=ZL (ZJ (α:=ℝ) N)
 rw[←ex]
 rw[←ey] at hPN
 generalize √(X:ℝ)=x at*
 generalize √(N:ℝ)=y at*
 generalize sg X N=S at*
 refine le_of_pow_le_pow_left₀ (n:=3) (by norm_num) (by positivity) ?_
 have h1:(x+y)^8≤1526*x^8:=by
  calc
   (x+y)^8≤(5/2*x)^8:=ZO (by positivity) (by linarith) 8
   _=(5/2)^8*x^8:=by ring
   _≤_:=ZD (by norm_num) (by positivity)
 have h2:(S^2)^3*(x*y)^2=(x+y)^8:=by
  calc
   _=(S^3*(x*y))^2:=by ring
   _=_:=by rw[hc];ring
 have h3:1526*10^6*P^3≤y^2:=by
  refine ZU ?_ hPN
  have:(1000:ℝ)^7≤P^7:=ZO (by norm_num) hP 7
  calc
   1526*10^6*P^3≤P^7*P^3:=ZD (by linarith) (by positivity)
   _=_:=by ring
 have h4:(P*S^2)^3*(x*y)^2≤(x^2/100)^3*(x*y)^2:=by
  calc
   (P*S^2)^3*(x*y)^2=P^3*((S^2)^3*(x*y)^2):=by ring
   _≤P^3*(1526*x^8):=by rw[h2];exact ZC h1 (by positivity)
   _=(1526*10^6*P^3)*(x^8/10^6):=by ring
   _≤y^2*(x^8/10^6):=ZD h3 (by positivity)
   _=_:=by ring
 exact ZR h4 (by positivity)
def tilt_small {X N:ℕ} {P:ℝ} (hX:1≤X) (hN:1≤N) (hP:1000≤P)
  (hPN:P^10≤N):40*P*√(X:ℝ)≤ sg X N*√(N:ℝ):=by
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX)
 have hy:0 < √(N:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hN)
 have hS:=sg_pos hX hN
 have hc:=sg_cube hX hN
 have ey:=ZL (ZJ (α:=ℝ) N)
 rw[←ey] at hPN
 generalize √(X:ℝ)=x at*
 generalize √(N:ℝ)=y at*
 generalize sg X N=S at*
 refine le_of_pow_le_pow_left₀ (n:=3) (by norm_num) (by positivity) ?_
 have h1:x^4≤(x+y)^4:=ZO hx.le (by linarith) 4
 have h3:64000*P^3≤y^2:=by
  refine ZU ?_ hPN
  have:(1000:ℝ)^7≤P^7:=ZO (by norm_num) hP 7
  calc
   64000*P^3≤P^7*P^3:=ZD (by linarith) (by positivity)
   _=_:=by ring
 refine ZR (a:=x) ?_ hx
 calc
  (40*P*x)^3*x=(64000*P^3)*x^4:=by ring
  _≤y^2*(x+y)^4:=mul_le_mul h3 h1 (by positivity) (by positivity)
  _=_:=by rw[←hc];ring
def sqrt_cmp {X K:ℕ} (h1:81*X≤100*K) (h2:100*K≤121*X):
  9/10*√(X:ℝ)≤√(K:ℝ)∧√(K:ℝ)≤11/10*√(X:ℝ):=by
 have h1':(81:ℝ)*X≤100*K:=by exact_mod_cast h1
 have h2':(100:ℝ)*K≤121*X:=by exact_mod_cast h2
 constructor
 ·refine Real.le_sqrt_of_sq_le ?_
  rw[mul_pow,ZL (ZJ X)];linarith
 ·rw[Real.sqrt_le_left (by positivity),mul_pow,ZL (ZJ X)];linarith
def sg_cmp {X K N:ℕ} (hX:1≤X) (hN:1≤N) (h1:81*X≤100*K) (h2:100*K≤121*X):
  4/5*sg X N≤ sg K N:=by
 have hK:1≤K:=by omega
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX)
 have hy:0 < √(N:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hN)
 have hS:=sg_pos hX hN
 have hc:=sg_cube hX hN
 have hS':=sg_pos hK hN
 have hc':=sg_cube hK hN
 obtain ⟨k1,k2⟩:=sqrt_cmp h1 h2
 generalize √(X:ℝ)=x at*
 generalize √(N:ℝ)=y at*
 generalize √(K:ℝ)=k at*
 generalize sg X N=S at*
 generalize sg K N=R at*
 refine le_of_pow_le_pow_left₀ (n:=3) (by norm_num) hS'.le ?_
 have a1:(9/10*(x+y))^4≤(k+y)^4:=ZO (by positivity) (by linarith) 4
 have hk:0 < k:=by linarith
 refine ZR (a:=k*y) ?_ (by positivity)
 calc
  (4/5*S)^3*(k*y)=64/125*S^3*y*k:=by ring
  _≤64/125*S^3*y*(11/10*x):=ZC k2 (by positivity)
  _=64/125*(11/10)*(x+y)^4:=by rw[←hc];ring
  _≤(9/10*(x+y))^4:=by
    rw[mul_pow]
    exact ZD (by norm_num) (by positivity)
  _≤_:=by rw[hc'];exact a1
def bt_diff {X K K' N:ℕ} {Q:ℝ} (hX:1≤X) (hN:1≤N) (hNX:N≤2*X)
  (h1:81*X≤100*K) (h2:100*K≤121*X) (h1':81*X≤100*K') (h2':100*K'≤121*X)
  (hQ:0≤Q) (hd:(K:ℝ)-K'≤Q*sg X N^2):bt K N-bt K' N≤50*Q/sg X N:=by
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX)
 have hy:0 < √(N:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hN)
 have hS:=sg_pos hX hN
 have hc:=sg_cube hX hN
 have hyx:=L155 hNX
 obtain ⟨k1,k2⟩:=sqrt_cmp h1 h2
 obtain ⟨l1,l2⟩:=sqrt_cmp h1' h2'
 have ek:=ZL (ZJ (α:=ℝ) K)
 have el:=ZL (ZJ (α:=ℝ) K')
 unfold bt
 rw[←ek,←el] at hd
 generalize √(X:ℝ)=x at*
 generalize √(N:ℝ)=y at*
 generalize √(K:ℝ)=k at*
 generalize √(K':ℝ)=l at*
 generalize sg X N=S at*
 have hk:0 < k:=by linarith
 have hl:0 < l:=by linarith
 have e:k/(k+y)-l/(l+y)=y*(k-l)/((k+y)*(l+y)):=by field_simp;ring
 rw[e,ZDx (by positivity) hS]
 have d1:(k-l)*x≤Q*S^2:=by
  by_cases h:k≤l
  ·exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le).trans (by positivity)
  ·push Not at h
   calc
    (k-l)*x≤(k-l)*(k+l):=ZC (by linarith) (by linarith)
    _=k^2-l^2:=by ring
    _≤_:=hd
 have d2:(x+y)^4≤625/16*x^4:=by
  calc
   (x+y)^4≤(5/2*x)^4:=ZO (by positivity) (by linarith) 4
   _=_:=by ring
 have d3:S^3*y≤625/16*x^3:=by
  refine ZR (a:=x) ?_ hx
  calc
   S^3*y*x=(x+y)^4:=by rw[←hc];ring
   _≤_:=d2
   _=_:=by ring
 have d4:81/100*x^2≤(k+y)*(l+y):=by
  calc
   81/100*x^2=(9/10*x)*(9/10*x):=by ring
   _≤_:=mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
 refine ZR (a:=x) ?_ hx
 calc
  y*(k-l)*S*x=(y*S)*((k-l)*x):=by ring
  _≤(y*S)*(Q*S^2):=ZC d1 (by positivity)
  _=Q*(S^3*y):=by ring
  _≤Q*(625/16*x^3):=ZC d3 hQ
  _≤50*Q*(81/100*x^2)*x:=by nlinarith [ZW hQ (pow_nonneg hx.le 3)]
  _≤50*Q*((k+y)*(l+y))*x:=by gcongr
end DL.H5
namespace DL.H5
open OMA.S_arxiv_2504_12293
def two_half {z:ℝ} (h:z≤1/2):2*z≤1:=by linarith
def rate_facts {X K N:ℕ} {P:ℝ} (hX:1≤X) (hN:1≤N) (hNX:N≤2*X) (hP:1000≤P)
  (hPN:P^10≤N) (h1:81*X≤100*K) (h2:100*K≤121*X):
  0 < P/sg K N∧P/sg K N≤5/4*P/sg X N∧0 < bt K N-P/sg K N∧
   bt K N+P/sg K N < 1∧1/3≤bt K N+P/sg K N:=by
 have hK:1≤K:=by omega
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX)
 have hy:0 < √(N:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hN)
 have hS:=sg_pos hX hN
 have hR:=sg_pos hK hN
 have hcmp:=sg_cmp hX hN h1 h2
 have ht:=tilt_small hX hN hP hPN
 have hyx:=L155 hNX
 obtain ⟨k1,k2⟩:=sqrt_cmp h1 h2
 unfold bt
 generalize √(X:ℝ)=x at*
 generalize √(N:ℝ)=y at*
 generalize √(K:ℝ)=k at*
 generalize sg X N=S at*
 generalize sg K N=R at*
 have hP0:0 < P:=by linarith
 have hk:0 < k:=by linarith
 have a1:P/R≤5/4*P/S:=by
  rw[ZDx hR hS]
  have:=ZC hcmp hP0.le
  linarith
 have a2:5/4*P/S≤y/(32*x):=by
  rw[ZDx hS (by positivity)]
  linarith
 have a3:y/(32*x)≤1/20:=by
  rw[ZDx (by positivity) (by norm_num)]
  linarith
 have a4:3/8≤k/(k+y):=by
  rw[ZDx (by norm_num) (by positivity)]
  linarith
 have a5:y/(32*x) < 1-k/(k+y):=by
  have e:1-k/(k+y)=y/(k+y):=by field_simp;ring
  rw[e]
  exact div_lt_div_of_pos_left hy (by positivity) (by linarith)
 have a6:0 < P/R:=by positivity
 exact ⟨a6,a1,by linarith,by linarith,by linarith⟩
def L111 {C1:ℝ} (hC:1≤C1) (h1:ExitBig C1) {κ:ℝ} (hκ:0 < κ)
  (hκ1:κ < 1/(1000*C1)):∃n0:ℕ,∀n:ℕ,n0≤n→∀b:Blk,b.basic κ n→ b.N'=b.N→
   (n:ℝ)^(100*C1*κ)≤b.N→ staticLaw b.ev≤ZG ((n:ℝ)^(5*C1*κ)*b.val n):=by
 have hC0:0 < C1:=by linarith
 have hpos:0 < C1*κ:=by positivity
 obtain ⟨n1,hn1⟩:=h1 κ hκ hκ1 11
 obtain ⟨n2,hn2⟩:=eventually_atTop.1 (((tendsto_rpow_atTop hpos).comp
  (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1000)
 refine ⟨max (max n1 n2) 2,fun n hn b hb hNN hbig=>?_⟩
 have hn2':2≤n:=ZU (le_max_right _ _) hn
 have hE:=hn1 n (ZU (ZU (le_max_left _ _) (le_max_left _ _)) hn)
 have hP:1000≤(n:ℝ)^(C1*κ):=hn2 n (ZU (ZU (le_max_right _ _) (le_max_left _ _)) hn)
 have hnr:(2:ℝ)≤n:=by exact_mod_cast hn2'
 have hn0:(0:ℝ)≤n:=by linarith
 have hL:(n:ℝ)^κ≤(n:ℝ)^(C1*κ):=ZM (by linarith)
  (le_mul_of_one_le_left hκ.le hC)
 have e100:(n:ℝ)^(100*C1*κ)=((n:ℝ)^(C1*κ))^100:=by
  rw[←ZT,←Real.rpow_mul hn0];congr 1;push_cast;ring
 have e5:(n:ℝ)^(5*C1*κ)=((n:ℝ)^(C1*κ))^5:=by
  rw[←ZT,←Real.rpow_mul hn0];congr 1;push_cast;ring
 have hbig':=hbig
 rw[e100] at hbig'
 rw[e5]
 obtain ⟨lo,hi,N,N',X,X',Y,ub,ub',eb,eb',a⟩:=b
 obtain ⟨hlh,hN,-,-,hNX,hXn,hX,hX',hXX,hY,hY1,ha⟩:=hb
 simp only at*
 have hNN:=hNN.symm
 subst hNN
 unfold Blk.ev Blk.val
 simp only
 generalize hPd:(n:ℝ)^(C1*κ)=P at*
 have hP0:0 < P:=by linarith
 have hX1:1≤X:=by omega
 have hPN:P^10≤N:=(ZCx (by linarith) (by norm_num)).trans hbig'
 have hS:=sg_pos hX1 hN
 have hsm:=sg_small hX1 hN hNX hP hPN
 have hS2:1000*sg X N^2≤P*sg X N^2:=ZD hP (by positivity)
 have hXX':|(X:ℝ)-X'|≤P*sg X N^2:=
  hXX.trans (ZD hL (by positivity))
 obtain ⟨x1,x2⟩:=abs_le.1 hXX'
 have hY1r:(1:ℝ)≤Y:=by exact_mod_cast hY1
 have g1:1000*Y≤X:=by
  have:(1000:ℝ)*Y≤X:=by linarith
  exact_mod_cast this
 have g2:100*X'≤101*X:=by
  have:(100:ℝ)*X'≤101*X:=by linarith
  exact_mod_cast this
 have g3:99*X≤100*X':=by
  have:(99:ℝ)*X≤100*X':=by linarith
  exact_mod_cast this
 have sz:∀K:ℕ,(K=X+Y+1+Y∨K=X+Y+1-Y∨K=X'+1+Y∨K=X'+1-Y)→
   81*X≤100*K∧100*K≤121*X:=by
  clear*- g1 g2 g3 hY1
  intro K hK
  omega
 have z1:=sz _ (Or.inl rfl)
 have z2:=sz _ (Or.inr (Or.inl rfl))
 have z3:=sz _ (Or.inr (Or.inr (Or.inl rfl)))
 have z4:=sz _ (Or.inr (Or.inr (Or.inr rfl)))
 have ex:∀K:ℕ,81*X≤100*K→100*K≤121*X→
   fieldLaw (bt K N+P/sg K N) (1-(bt K N+P/sg K N)) 1 (exitTop K N)≤
    ZG ((n:ℝ)^(-((11:ℕ):ℝ)))∧
   fieldLaw (bt K N-P/sg K N) (1-(bt K N-P/sg K N)) 1 (exitEarly Y K N)≤
    ZG ((n:ℝ)^(-((11:ℕ):ℝ))):=by
  intro K k1 k2
  refine hE K N Y (by omega) (by omega) hbig ?_
  have hc:=sg_cmp hX1 hN k1 k2
  have h7:(4/5*sg X N)^2≤(sg K N)^2:=ZO (by positivity) hc 2
  have h8:(4/5*sg X N)^2=16/25*sg X N^2:=by ring
  have h9:0≤ sg X N^2:=sq_nonneg _
  rw[h8] at h7
  clear*- h7 h9 hY
  linarith
 have hε0:0≤(n:ℝ)^(-((11:ℕ):ℝ)):=Real.rpow_nonneg hn0 _
 have hε1:(n:ℝ)^(-((11:ℕ):ℝ))≤1/2:=by
  refine (ZM (by linarith) (by norm_num:-((11:ℕ):ℝ)≤-1)).trans ?_
  rw[Real.rpow_neg_one,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) hnr
 have hε2:(n:ℝ)^(-((11:ℕ):ℝ))≤(n:ℝ)^(-(10:ℝ)):=
  ZM (by linarith) (by norm_num)
 have side:∀K:ℕ,2*Y < K→81*X≤100*(K+Y)→100*(K+Y)≤121*X→81*X≤100*(K-Y)→
   100*(K-Y)≤121*X→ SideOK K N Y Y (bt (K+Y) N+P/sg (K+Y) N) (bt (K-Y) N-P/sg (K-Y) N)
    (ZG (2*(n:ℝ)^(-((11:ℕ):ℝ)))):=by
  intro K hK k1 k2 k3 k4
  obtain ⟨r1,r2,r3,r4,r5⟩:=rate_facts hX1 hN hNX hP hPN k1 k2
  obtain ⟨t1,t2,t3,t4,t5⟩:=rate_facts hX1 hN hNX hP hPN k3 k4
  have hd:=bt_diff hX1 hN hNX k3 k4 k1 k2 le_rfl (by
   have:((K-Y:ℕ):ℝ)≤((K+Y:ℕ):ℝ):=by exact_mod_cast (by omega:K-Y≤K+Y)
   linarith)
  rw[mul_zero,zero_div] at hd
  rw[two_mul,ENNReal.ofReal_add hε0 hε0]
  exact sideOK_big t3 (by linarith) r4 hN (by omega) (ex _ k1 k2).1 (ex _ k3 k4).2
 have hsq:√(Y:ℝ)≤ sg X N:=by
  rw[Real.sqrt_le_left hS.le];exact hY
 have hsq0:0 < √(Y:ℝ):=Real.sqrt_pos.2 (by linarith)
 have tilt:∀K K':ℕ,81*X≤100*K→100*K≤121*X→81*X≤100*K'→100*K'≤121*X→
   (K:ℝ)-K'≤2*P*sg X N^2→
   (bt K N+P/sg K N)-(bt K' N-P/sg K' N)≤103*P/√(Y:ℝ):=by
  intro K K' k1 k2 k3 k4 hd
  obtain ⟨r1,r2,r3,r4,r5⟩:=rate_facts hX1 hN hNX hP hPN k1 k2
  obtain ⟨t1,t2,t3,t4,t5⟩:=rate_facts hX1 hN hNX hP hPN k3 k4
  have hd:=bt_diff hX1 hN hNX k1 k2 k3 k4 (by positivity) hd
  have e:103*P/sg X N≤103*P/√(Y:ℝ):=div_le_div_of_nonneg_left (by positivity) hsq0 hsq
  have e2:50*(2*P)/sg X N+(5/4*P/sg X N+5/4*P/sg X N)=102.5*P/sg X N:=by ring
  have e3:102.5*P/sg X N≤103*P/sg X N:=by gcongr;norm_num
  linarith
 have s1:=side (X+Y+1) (by clear*- g1 hY1;omega) z1.1 z1.2 z2.1 z2.2
 have s2:=side (X'+1) (by clear*- g1 g3 hY1;omega) z3.1 z3.2 z4.1 z4.2
 obtain ⟨a1,a2,a3,a4,a5⟩:=rate_facts (K:=X+Y+1+Y) hX1 hN hNX hP hPN z1.1 z1.2
 obtain ⟨b1,b2,b3,b4,b5⟩:=rate_facts (K:=X+Y+1-Y) hX1 hN hNX hP hPN z2.1 z2.2
 obtain ⟨c1,c2,c3,c4,c5⟩:=rate_facts (K:=X'+1+Y) hX1 hN hNX hP hPN z3.1 z3.2
 obtain ⟨d1,d2,d3,d4,d5⟩:=rate_facts (K:=X'+1-Y) hX1 hN hNX hP hPN z4.1 z4.2
 have dd1:=tilt (X'+1+Y) (X+Y+1-Y) z3.1 z3.2 z2.1 z2.2 (by
  rw[show X+Y+1-Y=X+1 by omega];push_cast;linarith)
 have dd2:=tilt (X+Y+1+Y) (X'+1-Y) z1.1 z1.2 z4.1 z4.2 (by
  rw[Nat.cast_sub (by omega)];push_cast;linarith)
 refine (L8 (D:=103*P) (W:=Y) hlh hX hX' hY1 le_rfl (by omega) (by omega) ha (by positivity)
  (by positivity) (two_half hε1) b3 (by linarith) d3 (by linarith) a5 a4.le c5 c4.le dd1 dd2 s1 s2).trans
  (ZK ?_)
 have hP3:(1000:ℝ)^3≤P^3:=ZO (by norm_num) hP 3
 have f1:128*(1+103*P)^2≤P^5:=by
  calc
   128*(1+103*P)^2≤128*(104*P)^2:=by gcongr;linarith
   _=1384448*P^2:=by ring
   _≤P^3*P^2:=ZD (by linarith) (by positivity)
   _=_:=by ring
 have f2:8≤P^5:=by
  have:(1000:ℝ)^5≤P^5:=ZO (by norm_num) hP 5
  linarith
 have hv:0≤a^2/(Y:ℝ):=by positivity
 have hw:0≤(n:ℝ)^(-(10:ℝ)):=Real.rpow_nonneg hn0 _
 rw[mul_add]
 refine ZY (ZD f1 hv) ?_
 calc
  4*(2*(n:ℝ)^(-((11:ℕ):ℝ)))=8*(n:ℝ)^(-((11:ℕ):ℝ)):=by ring
  _≤8*(n:ℝ)^(-(10:ℝ)):=by linarith
  _≤_:=ZD f2 hw
end DL.H5
namespace DL.H5
open OMA.S_arxiv_2504_12293
def sg_two {X N:ℕ} (hX:1≤X) (hN:1≤N) (h:10*√(N:ℝ)≤√(X:ℝ)):sg X N^2≤2*X:=by
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX)
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 have hS:=sg_pos hX hN
 have hc:=sg_cube hX hN
 have ex:=ZL (ZJ (α:=ℝ) X)
 rw[←ex]
 generalize √(X:ℝ)=x at*
 generalize √(N:ℝ)=y at*
 generalize sg X N=S at*
 refine le_of_pow_le_pow_left₀ (n:=3) (by norm_num) (by positivity) ?_
 have h1:(x+y)^8≤8*x^8:=by
  calc
   (x+y)^8≤(11/10*x)^8:=ZO (by positivity) (by linarith) 8
   _=(11/10)^8*x^8:=by ring
   _≤_:=ZD (by norm_num) (by positivity)
 have h2:(S^2)^3*(x*y)^2=(x+y)^8:=by
  calc
   _=(S^3*(x*y))^2:=by ring
   _=_:=by rw[hc];ring
 refine ZR (a:=x^2) ?_ (by positivity)
 calc
  (S^2)^3*x^2=(S^2)^3*x^2*1:=by ring
  _≤(S^2)^3*x^2*y^2:=ZC (one_le_pow₀ hy) (by positivity)
  _=(S^2)^3*(x*y)^2:=by ring
  _≤8*x^8:=by rw[h2];exact h1
  _=_:=by ring
def sg_twelve {X N:ℕ} (hX:1≤X) (hN:1≤N) (hNX:N≤2*X):sg X N^2≤12*X:=by
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX)
 have hy:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 have hS:=sg_pos hX hN
 have hc:=sg_cube hX hN
 have hyx:=L155 hNX
 have ex:=ZL (ZJ (α:=ℝ) X)
 rw[←ex]
 generalize √(X:ℝ)=x at*
 generalize √(N:ℝ)=y at*
 generalize sg X N=S at*
 refine le_of_pow_le_pow_left₀ (n:=3) (by norm_num) (by positivity) ?_
 have h1:(x+y)^8≤1728*x^8:=by
  calc
   (x+y)^8≤(5/2*x)^8:=ZO (by positivity) (by linarith) 8
   _=(5/2)^8*x^8:=by ring
   _≤_:=ZD (by norm_num) (by positivity)
 have h2:(S^2)^3*(x*y)^2=(x+y)^8:=by
  calc
   _=(S^3*(x*y))^2:=by ring
   _=_:=by rw[hc];ring
 refine ZR (a:=x^2) ?_ (by positivity)
 calc
  (S^2)^3*x^2=(S^2)^3*x^2*1:=by ring
  _≤(S^2)^3*x^2*y^2:=ZC (one_le_pow₀ hy) (by positivity)
  _=(S^2)^3*(x*y)^2:=by ring
  _≤1728*x^8:=by rw[h2];exact h1
  _=_:=by ring
def h18 {P:ℝ} (hP:1000≤P):18432≤P*P:=by nlinarith
def small_rate {k y P:ℝ} (hP:1000≤P) (hy0:0 < y) (hy:y≤P^50) (hk:P^450≤k):
  0 < k/(k+y)-P^300/k∧k/(k+y)-P^300/k < 1∧1-(k/(k+y)-P^300/k)≤2*P^300/k:=by
 have hP0:0 < P:=by linarith
 have hP1:1≤P:=by linarith
 have hk0:0 < k:=lt_of_lt_of_le (by positivity) hk
 have p1:4*P^300≤k:=by
  calc
   4*P^300≤P*P^300:=ZD (by linarith) (by positivity)
   _=P^301:=by ring
   _≤P^450:=ZCx hP1 (by norm_num)
   _≤k:=hk
 have p2:y≤P^300:=hy.trans (ZCx hP1 (by norm_num))
 have a1:1/2≤k/(k+y):=by
  rw[ZDx (by norm_num) (by positivity)]
  have:0 < P^300:=by positivity
  linarith
 have a2:P^300/k≤1/4:=by
  rw[ZDx hk0 (by norm_num)]
  linarith
 have a3:0 < P^300/k:=by positivity
 have a4:k/(k+y)≤1:=by rw[div_le_one (by positivity)];linarith
 have a5:1-k/(k+y)≤P^300/k:=by
  have e:1-k/(k+y)=y/(k+y):=by field_simp;ring
  rw[e]
  exact div_le_div₀ (by positivity) p2 hk0 (by linarith)
 refine ⟨by linarith,by linarith,?_⟩
 have e:2*P^300/k=P^300/k+P^300/k:=by ring
 linarith
def L112 {C1:ℝ} (hC:1≤C1) (h2:ExitSmall C1) {κ:ℝ} (hκ:0 < κ)
  (hκ1:κ < 1/(1000*C1)):∃n0:ℕ,∀n:ℕ,n0≤n→∀b:Blk,b.basic κ n→
   (b.N:ℝ)≤(n:ℝ)^(100*C1*κ)→(b.N':ℝ)≤(n:ℝ)^(100*C1*κ)→
   (2*b.Y≤b.X'∨(b.Y:ℝ)≤(n:ℝ)^(901*C1*κ))→
   staticLaw b.ev≤ZG ((n:ℝ)^(902*C1*κ)*b.val n):=by
 have hC0:0 < C1:=by linarith
 have hpos:0 < C1*κ:=by positivity
 have hC1κ:C1*κ≤1:=by
  rw[lt_div_iff₀ (by positivity)] at hκ1
  nlinarith
 have:=ZA one_pos
 obtain ⟨n1,hn1⟩:=h2 (κ/2) (by positivity) (by linarith) 6
 obtain ⟨n2,hn2⟩:=eventually_atTop.1 (((tendsto_rpow_atTop hpos).comp
  (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1000)
 refine ⟨max (max n1 n2) 2,fun n hn b hb hNs hNs' hgeo=>?_⟩
 have hn2':2≤n:=ZU (le_max_right _ _) hn
 have hE:=hn1 (n^2) ((ZU (ZU (le_max_left _ _) (le_max_left _ _)) hn).trans
  (Nat.le_self_pow (by norm_num) n))
 have hP:1000≤(n:ℝ)^(C1*κ):=hn2 n (ZU (ZU (le_max_right _ _) (le_max_left _ _)) hn)
 have hnr:(2:ℝ)≤n:=by exact_mod_cast hn2'
 have hn0:(0:ℝ)≤n:=by linarith
 have hL:(n:ℝ)^κ≤(n:ℝ)^(C1*κ):=ZM (by linarith)
  (le_mul_of_one_le_left hκ.le hC)
 have hPn:(n:ℝ)^(C1*κ)≤n:=by
  calc
   (n:ℝ)^(C1*κ)≤(n:ℝ)^(1:ℝ):=ZM (by linarith) hC1κ
   _=n:=Real.rpow_one _
 have conv:∀c:ℝ,((n^2:ℕ):ℝ)^(c*C1*(κ/2))=(n:ℝ)^(c*C1*κ):=by
  intro c
  rw[Nat.cast_pow,←ZT,←Real.rpow_mul hn0]
  congr 1;push_cast;ring
 have pw:∀c:ℕ,(n:ℝ)^((c:ℝ)*C1*κ)=((n:ℝ)^(C1*κ))^c:=by
  intro c
  rw[←ZT,←Real.rpow_mul hn0];congr 1;ring
 have e100:=pw 100
 have e300:=pw 300
 have e900:=pw 900
 have e901:=pw 901
 have e902:=pw 902
 push_cast at e100 e300 e900 e901 e902
 simp only[conv,e100,e300,e900] at hE
 rw[e100] at hNs hNs'
 rw[e901] at hgeo
 rw[e902]
 obtain ⟨lo,hi,N,N',X,X',Y,ub,ub',eb,eb',a⟩:=b
 obtain ⟨hlh,hN,hN',-,hNX,hXn,hX,hX',hXX,hY,hY1,ha⟩:=hb
 simp only at*
 unfold Blk.ev Blk.val
 simp only
 generalize hPd:(n:ℝ)^(C1*κ)=P at*
 have hP0:0 < P:=by linarith
 have hP1:1≤P:=by linarith
 have hY1r:(1:ℝ)≤Y:=by exact_mod_cast hY1
 have hY0:(0:ℝ) < Y:=by linarith
 have hw:0≤(n:ℝ)^(-(10:ℝ)):=Real.rpow_nonneg hn0 _
 have ha2:1≤a^2:=one_le_pow₀ ha
 by_cases hYs:(Y:ℝ)≤P^901
 ·refine prob_le_one.trans ?_
  rw[ENNReal.one_le_ofReal]
  have h3:1/(Y:ℝ)≤a^2/Y:=div_le_div_of_nonneg_right ha2 hY0.le
  have h4:1≤P^902*(1/(Y:ℝ)):=by
   rw[mul_one_div,one_le_div hY0]
   exact hYs.trans (ZCx hP1 (by norm_num))
  calc
   1≤P^902*(1/(Y:ℝ)):=h4
   _≤_:=ZC (by linarith) (by positivity)
 have hgeo:2*Y≤X':=hgeo.resolve_right hYs
 push Not at hYs
 have hX1:1≤X:=by omega
 have hS:=sg_pos hX1 hN
 have hXbig:P^900≤X:=by
  have:=sg_twelve hX1 hN hNX
  have h5:P*P^900≤12*X:=by
   calc
    P*P^900=P^901:=by ring
    _≤_:=by linarith
  have h6:1000*P^900≤P*P^900:=ZD hP (by positivity)
  have:0 < P^900:=by positivity
  linarith
 have sq:∀K:ℕ,P^900≤K→ P^450≤√(K:ℝ):=fun K hK=>
  Real.le_sqrt_of_sq_le (le_of_eq_of_le (by ring) hK)
 have sN:∀M:ℕ,(M:ℝ)≤P^100→√(M:ℝ)≤P^50:=fun M hM=>by
  rw[Real.sqrt_le_left (by positivity)]
  exact le_of_le_of_eq hM (by ring)
 have hS2:sg X N^2≤2*X:=by
  refine sg_two hX1 hN ?_
  calc
   10*√(N:ℝ)≤P*P^50:=mul_le_mul (by linarith) (sN N hNs) (ZAx _) hP0.le
   _=P^51:=by ring
   _≤P^450:=ZCx hP1 (by norm_num)
   _≤_:=sq X hXbig
 have hYX:Y≤2*X:=by exact_mod_cast hY.trans hS2
 have hX'n:(X':ℝ)≤n+n*(2*n):=by
  have h3:=(abs_le.1 hXX).1
  have h4:(n:ℝ)^κ*sg X N^2≤n*(2*X):=mul_le_mul (hL.trans hPn) hS2 (by positivity) hn0
  have h5:(X:ℝ)≤n:=by exact_mod_cast hXn
  have h6:(n:ℝ)*(2*X)≤n*(2*n):=ZC (by linarith) hn0
  linarith
 have hX'n':X'≤n+n*(2*n):=by exact_mod_cast hX'n
 have hnn:2*n≤n*n:=Nat.mul_le_mul_right n hn2'
 have hn22:n*(2*n)=2*(n*n):=by ring
 have hn23:n^2=n*n:=by ring
 obtain ⟨W,hWd⟩:∃W,W=Y/16+1:=⟨_,rfl⟩
 have hW1:1≤W:=by omega
 have hYb:1000≤Y:=by
  have:(1000:ℝ)≤Y:=by
   calc
    (1000:ℝ)≤P:=hP
    _=P^1:=(pow_one P).symm
    _≤P^901:=ZCx hP1 (by norm_num)
    _≤Y:=hYs.le
  exact_mod_cast this
 have hW16:Y≤16*W:=by omega
 have hWY:W≤Y:=by omega
 have hY9:P^900≤Y:=(ZCx hP1 (by norm_num)).trans hYs.le
 have hW1r:(1:ℝ)≤W:=by exact_mod_cast hW1
 have hε0:0≤((n^2:ℕ):ℝ)^(-((6:ℕ):ℝ)):=Real.rpow_nonneg (ZJ _) _
 have hεe:((n^2:ℕ):ℝ)^(-((6:ℕ):ℝ))=(n:ℝ)^(-(12:ℝ)):=by
  rw[Nat.cast_pow,←ZT,←Real.rpow_mul hn0]
  congr 1;push_cast;norm_num
 have hε2:(n:ℝ)^(-(12:ℝ))≤(n:ℝ)^(-(10:ℝ)):=
  ZM (by linarith) (by norm_num)
 have hε1:(n:ℝ)^(-(12:ℝ))≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
 have side:∀K M:ℕ,1≤M→(M:ℝ)≤P^100→ Y+W < K→8*Y≤7*(K-W)→ K≤9*n^2→
   ∃γ:ℝ,0 < γ∧γ < 1∧1-γ≤2*P^300/√(W:ℝ)∧
    SideOK K M Y W 1 γ (ZG ((n:ℝ)^(-(12:ℝ)))):=by
  intro K M hM hMs hK hKY hKn
  have hKY':(8:ℝ)*Y≤7*((K-W:ℕ):ℝ):=by exact_mod_cast hKY
  have hKb:P^900≤((K-W:ℕ):ℝ):=by linarith
  have hM0:0 < √(M:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hM)
  obtain ⟨r1,r2,r3⟩:=small_rate hP hM0 (sN M hMs) (sq (K-W) hKb)
  refine ⟨_,r1,r2,r3.trans ?_,?_⟩
  ·refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by linarith)) ?_
   exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega:W≤K-W))
  ·rw[←hεe]
   exact L151 r1 r2 hM hK (hE (K-W) M Y hM (by omega) hMs hKb (by linarith))
 obtain ⟨γ₁,p1,p2,p3,s1⟩:=side (X+Y+1) N hN hNs (by omega) (by omega) (by omega)
 obtain ⟨γ₂,q1,q2,q3,s2⟩:=side (X'+1) N' hN' hNs' (by omega) (by omega) (by omega)
 refine (L8 (D:=2*P^300) (W:=W) hlh hX hX' hW1 hWY (by omega) (by omega) ha (by positivity)
  (by positivity) hε1 p1 p2.le q1 q2.le (by norm_num) le_rfl (by norm_num) le_rfl p3 q3 s1 s2).trans
  (ZK ?_)
 have hW16r:(Y:ℝ)≤16*W:=by exact_mod_cast hW16
 have v1:a^2/(W:ℝ)≤16*(a^2/Y):=by
  rw[←mul_div_assoc,ZDx (by linarith) hY0]
  calc
   a^2*(Y:ℝ)≤a^2*(16*W):=ZC hW16r (sq_nonneg a)
   _=_:=by ring
 have f0:1≤P^300:=one_le_pow₀ hP1
 have f1:128*(1+2*P^300)^2*16≤P^902:=by
  calc
   128*(1+2*P^300)^2*16≤128*(3*P^300)^2*16:=by gcongr;linarith
   _=18432*P^600:=by ring
   _≤(P*P)*P^600:=ZD (h18 hP) (by positivity)
   _=P^602:=by ring
   _≤_:=ZCx hP1 (by norm_num)
 have f2:4≤P^902:=by
  calc
   (4:ℝ)≤P^1:=by rw[pow_one];linarith
   _≤_:=ZCx hP1 (by norm_num)
 have hv:0≤a^2/(Y:ℝ):=by positivity
 rw[mul_add]
 refine ZY ?_ ((ZC hε2 (by norm_num)).trans
  (ZD f2 hw))
 calc
  128*(1+2*P^300)^2*(a^2/(W:ℝ))≤128*(1+2*P^300)^2*(16*(a^2/Y)):=
    ZC v1 (by positivity)
  _=(128*(1+2*P^300)^2*16)*(a^2/Y):=by ring
  _≤_:=ZD f1 hv
end DL.H5
namespace DL.H5
open OMA.S_arxiv_2504_12293
def val_mono {b:Blk} {n:ℕ} {c C κ:ℝ} (hn:1≤n) (hκ:0 < κ) (h:c≤C):
  ZG ((n:ℝ)^(c*κ)*b.val n)≤ZG ((n:ℝ)^(C*κ)*b.val n):=by
 have hnr:(1:ℝ)≤n:=by exact_mod_cast hn
 have hv:0≤b.val n:=by unfold Blk.val;positivity
 exact ZK (ZD
  (ZM hnr (ZD h hκ.le)) hv)
def trivial_big {b:Blk} {n:ℕ} {κ x:ℝ} (hn:4≤n) (hb:b.basic κ n) (hx:3≤x):
  staticLaw b.ev≤ZG ((n:ℝ)^x*b.val n):=by
 have:=ZA one_pos
 obtain ⟨hlh,hN,hN',-,hNX,hXn,hX,hX',hXX,hY,hY1,ha⟩:=hb
 refine prob_le_one.trans ?_
 rw[ENNReal.one_le_ofReal]
 have hnr:(4:ℝ)≤n:=by exact_mod_cast hn
 have hY0:(0:ℝ) < b.Y:=by exact_mod_cast hY1
 have h1:(b.Y:ℝ)≤12*n:=by
  refine hY.trans ((sg_twelve (by omega) hN hNX).trans ?_)
  have:(b.X:ℝ)≤n:=by exact_mod_cast hXn
  linarith
 have h2:(n:ℝ)^3≤(n:ℝ)^x:=by
  rw[←ZT]
  exact ZM (by linarith) (by push_cast;exact hx)
 have h3:1/(b.Y:ℝ)≤b.a^2/b.Y:=div_le_div_of_nonneg_right (one_le_pow₀ ha) hY0.le
 have hw:0≤(n:ℝ)^(-(10:ℝ)):=Real.rpow_nonneg (by linarith) _
 have h4:(b.Y:ℝ)≤(n:ℝ)^3:=by
  have h5:(4:ℝ)*4≤n*n:=mul_le_mul hnr hnr (by norm_num) (by linarith)
  calc
   (b.Y:ℝ)≤12*n:=h1
   _≤(n*n)*n:=ZD (by linarith) (by linarith)
   _=_:=by ring
 calc
  (1:ℝ)≤(n:ℝ)^3*(1/(b.Y:ℝ)):=by rw[mul_one_div,one_le_div hY0];exact h4
  _≤(n:ℝ)^x*b.val n:=by
    unfold Blk.val
    exact mul_le_mul h2 (by linarith) (by positivity) (by positivity)
def oneScale {C1:ℝ} (hC:1≤C1) (h1:ExitBig C1) (h2:ExitSmall C1)
  :OneScale':=by
 let C3:ℝ:=1
 have hC3:0 < C3:=one_pos
 have hC0:0 < C1:=by linarith
 refine ⟨3000*C1+C3,by positivity,fun κ hκ _=>?_⟩
 by_cases hs:κ < 1/(1000*C1)
 swap
 ·refine ⟨4,fun n hn b hb=>trivial_big hn hb.1 ?_⟩
  push Not at hs
  rw[ZX (by positivity)] at hs
  have h5:0 < C3*κ:=mul_pos hC3 hκ
  have h6:(3000*C1+C3)*κ=3*(κ*(1000*C1))+C3*κ:=by ring
  rw[h6]
  linarith
 obtain ⟨n1,e1⟩:=L111 hC h1 hκ hs
 obtain ⟨n2,e2⟩:=L112 hC h2 hκ hs
 refine ⟨n1+n2+1,fun n hn b ⟨hb,hg⟩=>?_⟩
 obtain ⟨-,-,-,hh,-⟩:=id hb
 have hn1:(1:ℝ)≤n:=by exact_mod_cast (by omega:1≤n)
 have hle:(n:ℝ)^κ≤(n:ℝ)^(100*C1*κ):=ZM hn1
  (le_mul_of_one_le_left hκ.le (by linarith))
 by_cases hsm:(b.N:ℝ)≤(n:ℝ)^(100*C1*κ)∧(b.N':ℝ)≤(n:ℝ)^(100*C1*κ)
 ·exact (e2 n (by omega) b hb hsm.1 hsm.2 (Or.inl hg)).trans (val_mono (by omega) hκ (by linarith))
 ·have he:b.N'=b.N:=by
   rcases hh with h | h
   ·exact h
   ·exact absurd ⟨h.1.trans hle,h.2.trans hle⟩ hsm
  have hT:(n:ℝ)^(100*C1*κ)≤b.N:=by
   by_contra hc
   push Not at hc
   exact hsm ⟨hc.le,by rw[he];exact hc.le⟩
  exact (e1 n (by omega) b hb he hT).trans (val_mono (by omega) hκ (by linarith))
end DL.H5
namespace DL
def Cont':Prop:=∀κ:ℝ,0 < κ→∀M:ℕ,∃n0:ℕ,∀n:ℕ,n0≤n→
 wLaw {ω | ∃X X1 N:ℕ,1≤N∧N≤2*X∧X≤X1∧X1≤n∧((X1:ℝ)-X)≤(sg X N)^2∧
  (n:ℝ)^κ*(√((X1:ℝ)-X)+((X1:ℝ)-X)/sg X N+1) <
   |pot 0 0 (fun j i=>ω (j,i)) X1 N-pot 0 0 (fun j i=>ω (j,i)) X N -
    ((X1:ℝ)-X)*(1+√((N:ℝ)/X))|}≤ZG ((n:ℝ)^(-(M:ℝ)))
end DL
namespace DL.H5
def c_diff (ω:ℕ→ℕ→ℝ) {X X1:ℕ} (h:X≤X1) (N:ℕ):
  pot 0 0 ω X1 N-pot 0 0 ω X N=∑ k∈Finset.Ico X X1,rows 0 0 ω N k:=by
 unfold pot
 rw[Finset.sum_Ico_eq_sub _ h];ring
def c_window {r:ℝ} (hr:0 < r) (X:ℕ):
  ZE (fun (f:ℕ→ℝ) (k:ℕ)=>f (X+k)) (expSeq r) (expSeq r):=by
 have:=ZA hr
 exact ⟨by fun_prop,ZQ (P:=fun _:ℕ=>ZB r)
  (f:=fun k:ℕ=>X+k) fun a b h=>Nat.add_left_cancel h⟩
def c_row {r:ℝ} (hr:0 < r) (hr1:r < 1) (X N:ℕ):
  ZE (fun (x:Fld) (k:ℕ)=>rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) N (X+k))
   (fieldLaw r (1-r) 1) (expSeq r):=
 (c_window hr X).comp (bottom_law hr (sub_pos.2 hr1) (by ring) N)
def c_nn {r:ℝ} (hr:0 < r) (hr1:r < 1):∀ᵐ x ∂(fieldLaw r (1-r) 1),
  (∀i,0≤x.1 i)∧(∀j,0≤x.2.1 j)∧∀k,0≤x.2.2 k:=by
 have h1:=(L51 hr (sub_pos.2 hr1)).quasiMeasurePreserving.ae (L40 hr)
 have h2:=(L48 hr (sub_pos.2 hr1)).quasiMeasurePreserving.ae
  (L40 (sub_pos.2 hr1))
 have h3:∀ᵐ w ∂wLaw,∀k,0≤w k:=by
  have:=ZA one_pos
  rw[ae_all_iff]
  intro k
  exact (measurePreserving_eval_infinitePi (fun _:ℕ×ℕ=>ZB 1) k).quasiMeasurePreserving.ae
   (L34 1)
 have h4:=(L50 hr (sub_pos.2 hr1)).quasiMeasurePreserving.ae h3
 filter_upwards [h1,h2,h4] with x a b c using ⟨a,b,c⟩
def c_mpot (X N:ℕ):Measurable fun ω:ℕ×ℕ→ℝ=>pot 0 0 (fun j i=>ω (j,i)) X N:=
 (L90 X N).comp
  (measurable_const.prodMk (measurable_const.prodMk measurable_id):
   Measurable fun ω:ℕ×ℕ→ℝ=>((0:ℕ→ℝ),((0:ℕ→ℝ),ω)))
def c_lower {α:ℝ} (h0:0 < α) (h1:α < 1) {X X1 N:ℕ} (hX:X < X1) (hN:1≤N)
  {ε:ℝ≥0∞} (he:fieldLaw α (1-α) 1 (exitTop X1 N)≤ε) (s:ℝ):
  wLaw {ω | pot 0 0 (fun j i=>ω (j,i)) X1 N-pot 0 0 (fun j i=>ω (j,i)) X N≤
   ((X1-X:ℕ):ℝ)/α-2*s*√((X1-X:ℕ):ℝ)/α}≤ε+ZG (ZI (1/4-s)):=by
 have m:=L50 h0 (sub_pos.2 h1)
 refine (m.measure_preimage (measurableSet_le ((c_mpot X1 N).sub (c_mpot X N)) ZP).nullMeasurableSet).symm.le.trans ?_
 have r:=c_row h0 h1 X N
 have b:=(Measure.le_map_apply (μ:=fieldLaw α (1-α) 1) r.measurable.aemeasurable _).trans
  ((le_of_eq (by rw[r.map_eq])).trans (sum_dev h0 (m:=X1-X) (by omega) s).2)
 refine ZU (measure_mono_ae ?_) ((measure_union_le _ _).trans (ZY he b))
 filter_upwards [c_nn h0 h1] with x n
 intro hx
 by_contra hc
 have c1:¬ x∈exitTop X1 N:=fun h=>hc (Or.inl h)
 have c2:¬ _:=fun h=>hc (Or.inr h)
 apply c2
 simp only[exitTop,Set.mem_ofPred_eq,not_exists,not_and,not_le] at c1
 have g:=minus_le n.1 n.2.1 (fun j i=>n.2.2 (j,i))
  (L99 0 hN n.1 n.2.1 (fun j i=>n.2.2 (j,i)) c1) (le_refl 0) (Nat.zero_le X) hX.le le_rfl
 have hx':pot 0 0 (fun j i=>x.2.2 (j,i)) X1 N-pot 0 0 (fun j i=>x.2.2 (j,i)) X N≤
   ((X1-X:ℕ):ℝ)/α-2*s*√((X1-X:ℕ):ℝ)/α:=hx
 rw[Finset.sum_Ico_eq_sum_range] at g
 refine ZU g (ZU (le_of_eq ?_) hx')
 simp[intr]
def c_upper {γ:ℝ} (h0:0 < γ) (h1:γ < 1) {X X1 N:ℕ} (hX0:1≤X) (hX:X < X1) (hN:1≤N)
  {ε:ℝ≥0∞} (he:fieldLaw γ (1-γ) 1 (exitEarly 0 X N)≤ε) (s:ℝ):
  wLaw {ω | ((X1-X:ℕ):ℝ)/γ+2*s*√((X1-X:ℕ):ℝ)/γ≤
   pot 0 0 (fun j i=>ω (j,i)) X1 N-pot 0 0 (fun j i=>ω (j,i)) X N}
   ≤ε+ZG (ZI (1/4-s)):=by
 have m:=L50 h0 (sub_pos.2 h1)
 refine (m.measure_preimage (measurableSet_le ZP ((c_mpot X1 N).sub (c_mpot X N))).nullMeasurableSet).symm.le.trans ?_
 have r:=c_row h0 h1 X N
 have b:=(Measure.le_map_apply (μ:=fieldLaw γ (1-γ) 1) r.measurable.aemeasurable _).trans
  ((le_of_eq (by rw[r.map_eq])).trans (sum_dev h0 (m:=X1-X) (by omega) s).1)
 refine ZU (measure_mono_ae ?_) ((measure_union_le _ _).trans (ZY he b))
 filter_upwards [c_nn h0 h1] with x n
 intro hx
 by_contra hc
 have c1:¬ x∈exitEarly 0 X N:=fun h=>hc (Or.inl h)
 have c2:¬ _:=fun h=>hc (Or.inr h)
 apply c2
 simp only[exitEarly,Set.mem_ofPred_eq,not_or,not_exists,not_and,not_le] at c1
 have pg:=plusGood_of hN (by omega) (by omega) n.1 n.2.1 (fun j i=>n.2.2 (j,i)) c1.1 c1.2
 have g:=plus_ge n.1 n.2.1 (fun j i=>n.2.2 (j,i)) pg (le_refl 0) (Nat.zero_le X) (le_refl X) hX.le
 have e0:∀k,X≤k→ rows x.1 x.2.1 (fun j i=>x.2.2 (j,i)) N k=
   rows x.1 0 (fun j i=>x.2.2 (j,i)) N k:=by
  intro k hk
  have:=(plus_agree (b:=cols x.1 x.2.1 (fun j i=>x.2.2 (j,i)) 0)
   (cols_nonneg (a:=x.1) n.2.1 (fun j i=>n.2.2 (j,i)) 0) (pg 0 (Nat.zero_le _)) k (by omega)).2
  have hc:cols x.1 x.2.1 (fun j i=>x.2.2 (j,i)) 0=x.2.1:=rfl
  simp only[hc,Nat.zero_add] at this
  exact this
 rw[←Finset.sum_congr rfl fun k hk=>e0 k (Finset.mem_Ico.1 hk).1,
  Finset.sum_Ico_eq_sum_range] at g
 have hx':((X1-X:ℕ):ℝ)/γ+2*s*√((X1-X:ℕ):ℝ)/γ≤
   pot 0 0 (fun j i=>x.2.2 (j,i)) X1 N-pot 0 0 (fun j i=>x.2.2 (j,i)) X N:=hx
 refine ZU hx' (ZU (le_of_eq ?_) g)
 simp[intr]
def c_few {X X1 N:ℕ} (hX:X < X1) (hN:1≤N) (s:ℝ):
  wLaw {ω | pot 0 0 (fun j i=>ω (j,i)) X1 N-pot 0 0 (fun j i=>ω (j,i)) X N≤
   ((X1-X:ℕ):ℝ)-2*s*√((X1-X:ℕ):ℝ)}≤ZG (ZI (1/4-s)):=by
 have:=ZA one_pos
 have r:ZE (fun (w:ℕ×ℕ→ℝ) (k:ℕ)=>w (N-1,X+k)) wLaw (expSeq 1):=
  ⟨by fun_prop,ZQ (P:=fun _:ℕ×ℕ=>ZB 1)
   (f:=fun k:ℕ=>(N-1,X+k)) fun a b h=>by simpa using h⟩
 refine ZU (measure_mono ?_) ((Measure.le_map_apply r.measurable.aemeasurable _).trans
  ((le_of_eq (by rw[r.map_eq])).trans (sum_dev one_pos (m:=X1-X) (by omega) s).2))
 intro w hw
 have hw':pot 0 0 (fun j i=>w (j,i)) X1 N-pot 0 0 (fun j i=>w (j,i)) X N≤
   ((X1-X:ℕ):ℝ)-2*s*√((X1-X:ℕ):ℝ):=hw
 rw[c_diff _ hX.le,Finset.sum_Ico_eq_sum_range] at hw'
 show ∑ k∈ZH (X1-X),w (N-1,X+k)≤((X1-X:ℕ):ℝ)/1-2*s*√((X1-X:ℕ):ℝ)/1
 rw[div_one,div_one]
 refine ZU (Finset.sum_le_sum fun k _=>?_) hw'
 obtain ⟨m,rfl⟩:∃m,N=m+1:=⟨N-1,by omega⟩
 exact le_add_of_nonneg_right (le_max_right _ _)
end DL.H5
namespace DL.H5
def r_scale {x y s:ℝ} (hx:0 < x) (hy:0 < y) (hyx:y^2≤2*x^2) (hs:0 < s)
  (h:s^3*(x*y)=(x+y)^4):s^3*y≤34*x^3∧x^3≤ s^3*y:=by
 have h1:y≤1.4143*x:=by
  by_contra hc
  nlinarith [not_le.1 hc]
 constructor
 ·refine ZR ?_ hx
  calc
   s^3*y*x=(x+y)^4:=by rw[←h];ring
   _≤(2.4143*x)^4:=by gcongr;linarith
   _≤34*x^3*x:=by nlinarith [pow_pos hx 4]
 ·refine ZR ?_ hx
  calc
   x^3*x=x^4:=by ring
   _≤(x+y)^4:=by gcongr;linarith
   _=s^3*y*x:=by rw[←h];ring
def r_le {x y s:ℝ} (hx:0 < x) (hy:1≤y) (hs:0 < s) (h:s^3*y≤34*x^3):s≤3.3*x:=by
 rw[←ZV hs.le (by positivity) three_ne_zero]
 nlinarith [pow_pos hs 3,pow_pos hx 3]
def r_low {x y z s s1 P d:ℝ} (hx:0 < x) (hy:0 < y) (hyx:y^2≤2*x^2) (hxz:x≤z)
  (hs:0 < s) (hs1:0 < s1) (h:s^3*(x*y)=(x+y)^4) (h1:s1^3*(z*y)=(z+y)^4)
  (hP:0≤P) (hd:d=z^2-x^2) (hds:d≤ s^2):
  1+y/x-(20*P+17)/s≤1/(z/(z+y)+P/s1)∧1/(z/(z+y)+P/s1)≤2.5:=by
 have hz:0 < z:=hx.trans_le hxz
 have hyz:y^2≤2*z^2:=by nlinarith
 have hy1:y≤1.4143*z:=by
  by_contra hc
  nlinarith [not_le.1 hc]
 have a1:=(r_scale hx hy hyx hs h).1
 have a2:=(r_scale hz hy hyz hs1 h1).2
 have b:s≤3.3*s1:=by
  rw[←ZV hs.le (by positivity) three_ne_zero]
  refine ZR ?_ hy
  have:x^3≤z^3:=by gcongr
  nlinarith [mul_pos (pow_pos hs1 3) hy]
 have c:P/s1≤3.3*P/s:=by
  rw[ZDx hs1 hs];nlinarith
 have hb:0 < z/(z+y):=by positivity
 have hq:0≤P/s1:=by positivity
 have e1:1/(z/(z+y))=1+y/z:=by field_simp
 have hyz1:y/z≤1.4143:=by rw[ZX hz];exact hy1
 have hyz0:0 < y/z:=by positivity
 constructor
 ·have f1:1+y/z-5.9*(P/s1)≤1/(z/(z+y)+P/s1):=by
   have e2:z/(z+y)=1/(1+y/z):=by rw[←e1,one_div_one_div]
   rw[e2]
   set u:=1+y/z with hu
   set q:=P/s1
   have hu1:0 < u:=by positivity
   have hu2:u≤2.4143:=by linarith
   rw[show 1/(1/u+q)=u/(1+q*u) by field_simp,ZBx (by positivity)]
   have:u^2≤5.9:=by nlinarith
   nlinarith [ZW hq hu1.le,ZW hq (sub_nonneg.2 this),ZW (ZW hq hq) hu1.le]
  have f2:y/x-y/z≤17/s:=by
   have g1:(z-x)*(2*x)≤d:=by rw[hd];nlinarith [sq_nonneg (z-x)]
   have g2:y/x-y/z=y*(z-x)/(x*z):=by field_simp
   rw[g2,ZDx (by positivity) hs]
   have g3:y*(z-x)*s*(2*x^2)≤17*(x*z)*(2*x^2):=by
    have g4:y*s*((z-x)*(2*x))≤y*s*s^2:=ZC (g1.trans hds) (by positivity)
    calc
     y*(z-x)*s*(2*x^2)=x*(y*s*((z-x)*(2*x))):=by ring
     _≤x*(y*s*s^2):=ZC g4 hx.le
     _=x*(s^3*y):=by ring
     _≤x*(34*x^3):=ZC a1 hx.le
     _≤17*(x*z)*(2*x^2):=by nlinarith [ZW (pow_pos hx 3).le (sub_nonneg.2 hxz)]
   exact ZR g3 (by positivity)
  have f3:5.9*(P/s1)≤20*P/s:=by
   calc
    5.9*(P/s1)≤5.9*(3.3*P/s):=by linarith
    _=19.47*P/s:=by ring
    _≤20*P/s:=by gcongr;norm_num
  rw[add_div]
  linarith
 ·calc
   1/(z/(z+y)+P/s1)≤1/(z/(z+y)):=by gcongr;linarith
   _=1+y/z:=e1
   _≤2.5:=by linarith
def r_up {x y t:ℝ} (hx:0 < x) (hy:0 < y) (hyx:y^2≤2*x^2) (ht:0≤ t) (ht1:t≤0.2):
  0.2≤x/(x+y)-t∧1/(x/(x+y)-t)≤1+y/x+12*t:=by
 have hy1:y≤1.4143*x:=by
  by_contra hc
  nlinarith [not_le.1 hc]
 have hb:0.414≤x/(x+y):=by rw[ZBx (by positivity)];nlinarith
 refine ⟨by linarith,?_⟩
 have e1:1+y/x=1/(x/(x+y)):=by field_simp
 rw[e1]
 set b:=x/(x+y)
 have h2:0 < b-t:=by linarith
 have h3:0 < b:=by linarith
 have e2:1/b+12*t=(1+12*t*b)/b:=by field_simp
 rw[e2,ZDx h2 h3]
 have:1≤12*b*(b-t):=by nlinarith
 nlinarith [ZW ht (sub_nonneg.2 this)]
def r_final {D d u s Q v a c:ℝ} (hd:1≤d) (hs:0 < s) (hv:0≤v) (hQ:0≤Q)
  (h1:d*a-2*v*√d*a≤D) (h2:D≤d*c+2*v*√d*c) (ha:u-Q/s≤a) (ha1:a≤2.5)
  (hc:c≤u+Q/s) (hc1:c≤5) (hv1:10*v≤Q):|D-d*u|≤Q*(√d+d/s+1):=by
 have hr:0≤√d:=ZAx _
 have e:Q*(√d+d/s+1)=Q*√d+d*(Q/s)+Q:=by ring
 have k1:10*(v*√d)≤Q*√d:=by nlinarith
 have k2:d*(u-Q/s)≤d*a:=ZC ha (by linarith)
 have k3:d*c≤d*(u+Q/s):=ZC hc (by linarith)
 have k4:v*√d*a≤v*√d*2.5:=ZC ha1 (by positivity)
 have k5:v*√d*c≤v*√d*5:=ZC hc1 (by positivity)
 have k6:0≤v*√d:=by positivity
 rw[e,abs_le]
 constructor<;>nlinarith
end DL.H5
namespace DL.H5
def r_y {N X:ℕ} (h:N≤2*X):√(N:ℝ)^2≤2*√(X:ℝ)^2:=by
 rw[ZL (ZJ _),ZL (ZJ _)];exact_mod_cast h
def c_pair {X X1 N:ℕ} {a c u Q σ v:ℝ} {p q:ℝ≥0∞} (hX:X < X1) (hσ:0 < σ) (hv:0≤v)
  (hQ:0≤Q) (ha:u-Q/σ≤a) (ha1:a≤2.5) (hc:c≤u+Q/σ) (hc1:c≤5) (hv1:10*v≤Q)
  (h1:wLaw {ω | pot 0 0 (fun j i=>ω (j,i)) X1 N-pot 0 0 (fun j i=>ω (j,i)) X N≤
   ((X1-X:ℕ):ℝ)*a-2*v*√((X1-X:ℕ):ℝ)*a}≤p)
  (h2:wLaw {ω | ((X1-X:ℕ):ℝ)*c+2*v*√((X1-X:ℕ):ℝ)*c≤
   pot 0 0 (fun j i=>ω (j,i)) X1 N-pot 0 0 (fun j i=>ω (j,i)) X N}≤q):
  wLaw {ω | Q*(√((X1:ℝ)-X)+((X1:ℝ)-X)/σ+1) <
   |pot 0 0 (fun j i=>ω (j,i)) X1 N-pot 0 0 (fun j i=>ω (j,i)) X N-((X1:ℝ)-X)*u|}≤p+q:=by
 refine (measure_mono ?_).trans ((measure_union_le _ _).trans (ZY h1 h2))
 intro w hw
 by_contra hcon
 simp only[mem_union,mem_ofPred_eq,not_or,not_le] at hcon hw
 have e:((X1-X:ℕ):ℝ)=(X1:ℝ)-X:=Nat.cast_sub hX.le
 rw[e] at hcon
 have hd:(1:ℝ)≤(X1:ℝ)-X:=by
  have:(X:ℝ)+1≤X1:=by exact_mod_cast hX
  linarith
 exact absurd (r_final hd hσ hv hQ hcon.1.le hcon.2.le ha ha1 hc hc1 hv1) (not_le.2 hw)
def c_big {X X1 N:ℕ} {P Q v:ℝ} {p:ℝ≥0∞} (hN:1≤N) (hNX:N≤2*X) (hX:X < X1)
  (hd:((X1:ℝ)-X)≤(sg X N)^2) (hP:400≤P) (hNP:P^4≤N) (hv:0≤v) (hv1:10*v≤Q)
  (hQ:20*P+17≤Q)
  (e1:fieldLaw (bt X1 N+P/sg X1 N) (1-(bt X1 N+P/sg X1 N)) 1 (exitTop X1 N)≤p)
  (e2:fieldLaw (bt X N-P/sg X N) (1-(bt X N-P/sg X N)) 1 (exitEarly 0 X N)≤p):
  wLaw {ω | Q*(√((X1:ℝ)-X)+((X1:ℝ)-X)/sg X N+1) <
   |pot 0 0 (fun j i=>ω (j,i)) X1 N-pot 0 0 (fun j i=>ω (j,i)) X N -
    ((X1:ℝ)-X)*(1+√((N:ℝ)/X))|}≤
   (p+ZG (ZI (1/4-v)))+(p+ZG (ZI (1/4-v))):=by
 have hX0:1≤X:=by omega
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX0)
 have hz:0 < √(X1:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast (by omega:0 < X1))
 have hy:0 < √(N:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hN)
 have hxz:√(X:ℝ)≤√(X1:ℝ):=Real.sqrt_le_sqrt (by exact_mod_cast hX.le)
 obtain ⟨s0,s1⟩:=sg_spec hX0 hN
 obtain ⟨t0,t1⟩:=sg_spec (by omega:1≤X1) hN
 have yx:=r_y hNX
 have yz:=r_y (by omega:N≤2*X1)
 have ys:√(N:ℝ)^2=N:=ZL (ZJ _)
 have P0:0 < P:=by linarith
 have low:=r_low hx hy yx hxz s0 t0 s1 t1 P0.le (d:=(X1:ℝ)-X)
  (by rw[ZL (ZJ _),ZL (ZJ _)]) hd
 have hNP3:400*P^3≤√(N:ℝ)^2:=by
  rw[ys];refine ZU ?_ hNP;nlinarith [pow_pos P0 3]
 have ht:P/sg X N≤0.2:=by
  rw[ZX s0]
  have h5:5*P≤ sg X N:=by
   rw[←ZV (by positivity) s0.le three_ne_zero]
   refine ZR ?_ hy
   refine ZU ?_ (r_scale hx hy yx s0 s1).2
   have y1:√(N:ℝ)≤1.4143*√(X:ℝ):=by
    by_contra hc
    nlinarith [not_le.1 hc]
   have y3:√(N:ℝ)^3≤(1.4143*√(X:ℝ))^3:=by gcongr
   have y4:400*P^3*√(N:ℝ)≤√(N:ℝ)^2*√(N:ℝ):=ZD hNP3 hy.le
   nlinarith [pow_pos hx 3]
  linarith
 have up:=r_up hx hy yx (by positivity:0≤P/sg X N) ht
 have hα1:bt X1 N+P/sg X1 N < 1:=by
  have h6:P*(√(X1:ℝ)+√(N:ℝ)) < √(N:ℝ)*sg X1 N:=by
   rw[←pow_lt_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero]
   have y1:√(N:ℝ)≤1.4143*√(X1:ℝ):=by
    by_contra hc
    nlinarith [not_le.1 hc]
   have g1:(P*(√(X1:ℝ)+√(N:ℝ)))^3≤(P*(2.4143*√(X1:ℝ)))^3:=by gcongr;linarith
   have g2:=(r_scale hz hy yz t0 t1).2
   have g3:400*P^3*(sg X1 N^3*√(N:ℝ))≤√(N:ℝ)^2*(sg X1 N^3*√(N:ℝ)):=
    ZD hNP3 (by positivity)
   have g4:P^3*√(X1:ℝ)^3≤P^3*(sg X1 N^3*√(N:ℝ)):=ZC g2 (by positivity)
   have g5:0 < P^3*√(X1:ℝ)^3:=by positivity
   nlinarith
  have h7:P/sg X1 N < √(N:ℝ)/(√(X1:ℝ)+√(N:ℝ)):=by
   rw[div_lt_div_iff₀ t0 (by positivity)];exact h6
  have h8:bt X1 N+√(N:ℝ)/(√(X1:ℝ)+√(N:ℝ))=1:=by unfold bt;field_simp
  linarith
 have hα0:0 < bt X1 N+P/sg X1 N:=by unfold bt;positivity
 have hγ0:0 < bt X N-P/sg X N:=by have:=up.1;unfold bt;linarith
 have hγ1:bt X N-P/sg X N < 1:=by
  have:bt X N≤1:=by unfold bt;rw[div_le_one (by positivity)];linarith
  have:0 < P/sg X N:=by positivity
  linarith
 have hu:√((N:ℝ)/X)=√(N:ℝ)/√(X:ℝ):=Real.sqrt_div (ZJ _) _
 rw[hu]
 have q1:(20*P+17)/sg X N≤Q/sg X N:=by gcongr
 have q2:12*(P/sg X N)≤Q/sg X N:=by
  rw[←mul_div_assoc];gcongr;linarith
 have q3:1/(bt X N-P/sg X N)≤5:=by
  rw[ZX hγ0];have:=up.1;unfold bt;linarith
 refine c_pair (a:=1/(bt X1 N+P/sg X1 N)) (c:=1/(bt X N-P/sg X N)) hX s0 hv (by linarith)
  (by have:=low.1;unfold bt;linarith) (by have:=low.2;unfold bt;linarith)
  (by have:=up.2;unfold bt at*;linarith) q3 hv1 ?_ ?_
 ·simpa only[mul_one_div] using c_lower hα0 hα1 hX hN e1 v
 ·simpa only[mul_one_div] using c_upper hγ0 hγ1 hX0 hX hN e2 v
def c_small {X X1 N:ℕ} {R Q H v:ℝ} {p:ℝ≥0∞} (hN:1≤N) (hNX:N≤2*X) (hX:X < X1)
  (hR:0 < R) (hRX:(5*R)^2≤X) (hH:(N:ℝ)≤H^2) (hH0:0≤H) (hHQ:4*H≤Q)
  (hv:0≤v) (hv1:10*v≤Q) (hQ:40*R≤Q)
  (e2:fieldLaw (bt X N-R/√(X:ℝ)) (1-(bt X N-R/√(X:ℝ))) 1 (exitEarly 0 X N)≤p):
  wLaw {ω | Q*(√((X1:ℝ)-X)+((X1:ℝ)-X)/sg X N+1) <
   |pot 0 0 (fun j i=>ω (j,i)) X1 N-pot 0 0 (fun j i=>ω (j,i)) X N -
    ((X1:ℝ)-X)*(1+√((N:ℝ)/X))|}≤
   ZG (ZI (1/4-v))+(p+ZG (ZI (1/4-v))):=by
 have hX0:1≤X:=by omega
 have hx:0 < √(X:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hX0)
 have hy1:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
 have hy:0 < √(N:ℝ):=by linarith
 obtain ⟨s0,s1⟩:=sg_spec hX0 hN
 have yx:=r_y hNX
 have sx:=r_le hx hy1 s0 (r_scale hx hy yx s0 s1).1
 have hR1:5*R≤√(X:ℝ):=Real.le_sqrt_of_sq_le hRX
 have hyH:√(N:ℝ)≤H:=Real.sqrt_le_iff.2 ⟨hH0,hH⟩
 have ht:R/√(X:ℝ)≤0.2:=by rw[ZX hx];linarith
 have up:=r_up hx hy yx (by positivity:0≤R/√(X:ℝ)) ht
 have hγ0:0 < bt X N-R/√(X:ℝ):=by have:=up.1;unfold bt;linarith
 have hγ1:bt X N-R/√(X:ℝ) < 1:=by
  have:bt X N≤1:=by unfold bt;rw[div_le_one (by positivity)];linarith
  have:0 < R/√(X:ℝ):=by positivity
  linarith
 have hu:√((N:ℝ)/X)=√(N:ℝ)/√(X:ℝ):=Real.sqrt_div (ZJ _) _
 rw[hu]
 have q2:12*(R/√(X:ℝ))≤Q/sg X N:=by
  rw[←mul_div_assoc,ZDx hx s0]
  nlinarith [ZC sx hR.le,ZD hQ hx.le]
 have q3:1/(bt X N-R/√(X:ℝ))≤5:=by
  rw[ZX hγ0];have:=up.1;unfold bt;linarith
 have q4:√(N:ℝ)/√(X:ℝ)≤Q/sg X N:=by
  rw[ZDx hx s0]
  have:√(N:ℝ)*sg X N≤H*(3.3*√(X:ℝ)):=mul_le_mul hyH sx s0.le hH0
  nlinarith [ZD hHQ hx.le,ZW hH0 hx.le]
 refine c_pair (a:=1) (c:=1/(bt X N-R/√(X:ℝ))) hX s0 hv (by linarith)
  (by linarith) (by norm_num) (by have:=up.2;unfold bt at*;linarith) q3 hv1 ?_ ?_
 ·simpa only[mul_one] using c_few hX hN v
 ·simpa only[mul_one_div] using c_upper hγ0 hγ1 hX0 hX hN e2 v
end DL.H5
namespace DL.H5
def c_crude {X X1 N:ℕ} {v a b:ℝ} (hN:1≤N) (hNX:N≤2*X) (hX:X≤X1)
  (hd:((X1:ℝ)-X)≤(sg X N)^2) (hv:1≤v) (ha:0≤a) (hab:a≤b)
  (hb:|b-gf X1 N|≤v*sg X1 N):
  |b-a-((X1:ℝ)-X)*(1+√((N:ℝ)/X))|≤216*(v*(X:ℝ)^2):=by
 have crude:∀Z:ℕ,1≤Z→0 < sg Z N∧gf Z N≤2*((Z:ℝ)+N)∧sg Z N≤2*((Z:ℝ)+N):=by
  intro Z hZ
  obtain ⟨s0,s1⟩:=sg_spec hZ hN
  have x1:1≤√(Z:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hZ)
  have y1:1≤√(N:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hN)
  have x2:=ZL (ZJ (α:=ℝ) Z)
  have y2:=ZL (ZJ (α:=ℝ) N)
  have hs:(√(Z:ℝ)+√(N:ℝ))^2≤2*((Z:ℝ)+N):=by nlinarith [sq_nonneg (√(Z:ℝ)-√(N:ℝ))]
  refine ⟨s0,hs,ZU ?_ hs⟩
  by_contra h
  have h:=not_le.1 h
  have t1:1≤(√(Z:ℝ)+√(N:ℝ))^2:=by nlinarith
  have t2:((√(Z:ℝ)+√(N:ℝ))^2)^3 < (sg Z N)^3:=by gcongr
  have t3:1≤√(Z:ℝ)*√(N:ℝ):=by nlinarith
  have t4:(sg Z N)^3≤(sg Z N)^3*(√(Z:ℝ)*√(N:ℝ)):=le_mul_of_one_le_right (by positivity) t3
  have t5:(√(Z:ℝ)+√(N:ℝ))^4≤((√(Z:ℝ)+√(N:ℝ))^2)^3:=by
   rw[←pow_mul];exact ZCx (by linarith) (by norm_num)
  linarith
 have hX0:1≤X:=by omega
 obtain ⟨s0,-,s2⟩:=crude X hX0
 obtain ⟨t0,t1,t2⟩:=crude X1 (by omega)
 have hx1:(1:ℝ)≤X:=by exact_mod_cast hX0
 have hn2:(N:ℝ)≤2*X:=by exact_mod_cast hNX
 have hxx:(X:ℝ)≤X1:=by exact_mod_cast hX
 have xx:(X:ℝ)≤(X:ℝ)^2:=by nlinarith
 have s3:(sg X N)^2≤36*(X:ℝ)^2:=by
  calc
   _≤(6*(X:ℝ))^2:=by gcongr;linarith
   _=_:=by ring
 have hr:√((N:ℝ)/X)≤2:=by
  rw[Real.sqrt_le_left (by norm_num),ZX (by linarith)];linarith
 have hr0:=ZAx ((N:ℝ)/X)
 have h1:((X1:ℝ)-X)*(1+√((N:ℝ)/X))≤36*(X:ℝ)^2*3:=by
  refine mul_le_mul (hd.trans s3) (by linarith) (by linarith) (by positivity)
 have h0:0≤((X1:ℝ)-X)*(1+√((N:ℝ)/X)):=ZW (by linarith) (by linarith)
 have h2:=(abs_le.1 hb).2
 have h3:2*((X1:ℝ)+N)≤78*(X:ℝ)^2:=by linarith
 have h4:v*sg X1 N≤v*(78*(X:ℝ)^2):=by gcongr;linarith
 have h5:(X:ℝ)^2≤v*(X:ℝ)^2:=le_mul_of_one_le_left (by positivity) hv
 rw[abs_le];constructor<;>nlinarith
end DL.H5
namespace DL.H5
set_option maxHeartbeats 3200000 in
def cont' (hc:Conc) {C1:ℝ} (hC:1≤C1) (hB:ExitBig C1) (hS:ExitSmall C1):Cont':=by
 intro κ hκ M
 have hC0:0 < C1:=by linarith
 set κ0:=min κ 1 with hκ0
 have k0:0 < κ0:=lt_min hκ one_pos
 set δ:=κ0/(2000*C1) with hδ
 have d0:0 < δ:=by positivity
 have dC:C1*δ=κ0/2000:=by rw[hδ];field_simp
 have d1:δ < 1/(1000*C1):=by
  rw[hδ,div_lt_div_iff₀ (by positivity) (by positivity)]
  have:κ0≤1:=min_le_right _ _
  nlinarith
 have dk:δ≤κ0/2000:=by rw[←dC];nlinarith
 obtain ⟨n1,h1⟩:=hB δ d0 d1 (M+5)
 obtain ⟨n2,h2⟩:=hS δ d0 d1 (M+5)
 obtain ⟨n3,h3⟩:=hc δ d0 (M+1)
 obtain ⟨n4,h4⟩:=decay d0 (M+5) 0 (Real.exp_pos (1/4))
 have t1:Tendsto (fun n:ℕ=>(n:ℝ)^(C1*δ)) atTop atTop:=
  (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
 have t2:Tendsto (fun n:ℕ=>(n:ℝ)^(κ0/2)) atTop atTop:=
  (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
 obtain ⟨n5,h5⟩:=eventually_atTop.1 (t1.eventually_ge_atTop 400)
 obtain ⟨n6,h6⟩:=eventually_atTop.1 (t2.eventually_ge_atTop 400)
 refine ⟨n1+n2+n3+n4+n5+n6+100,fun n hn=>?_⟩
 have g1:=h1 n (by omega)
 have g2:=h2 n (by omega)
 have g3:=h3 n (by omega)
 have g4:=(h4 n (by omega)).2
 have hP:=h5 n (by omega)
 have hH:=h6 n (by omega)
 have hn1:(1:ℝ)≤n:=by exact_mod_cast (by omega:1≤n)
 have hn100:(100:ℝ)≤n:=by exact_mod_cast (by omega:100≤n)
 have n0:(0:ℝ) < n:=by linarith
 set H:=(n:ℝ)^(κ0/2) with hHd
 set Q:=(n:ℝ)^κ with hQd
 have H0:0 < H:=by linarith
 have hHQ:H*H≤Q:=by
  rw[hHd,hQd,←Real.rpow_add n0]
  exact ZM hn1 (by linarith [min_le_left κ 1])
 have hQ400:400*H≤Q:=by nlinarith
 have pw:∀e:ℝ,e≤κ0/2→(n:ℝ)^e≤H:=fun e he=>ZM hn1 he
 have v0:0≤(n:ℝ)^δ:=by positivity
 have pv:(n:ℝ)^δ≤H:=pw _ (by linarith)
 have pP:(n:ℝ)^(C1*δ)≤H:=pw _ (by rw[dC];linarith)
 have pR:(n:ℝ)^(300*C1*δ)≤H:=pw _ (by rw[show 300*C1*δ=300*(C1*δ) by ring,dC];linarith)
 set p:=(n:ℝ)^(-((M+5:ℕ):ℝ)) with hp
 have p0:0≤p:=by positivity
 have he:ZG (ZI (1/4-(n:ℝ)^δ))≤ZG p:=by
  refine ZK ?_
  rw[pow_zero,mul_one] at g4
  rwa [sub_eq_add_neg,Real.exp_add]
 let E:ℕ×ℕ×ℕ→ Set (ℕ×ℕ→ℝ):=fun q=>
  {ω | Q*(√((q.2.1:ℝ)-q.1)+((q.2.1:ℝ)-q.1)/sg q.1 q.2.2+1) <
   |pot 0 0 (fun j i=>ω (j,i)) q.2.1 q.2.2-pot 0 0 (fun j i=>ω (j,i)) q.1 q.2.2 -
    ((q.2.1:ℝ)-q.1)*(1+√((q.2.2:ℝ)/q.1))|}
 let G:ℕ×ℕ×ℕ→ Prop:=fun q=>1≤q.2.2∧q.2.2≤2*q.1∧q.1 < q.2.1∧q.2.1≤n∧
  ((q.2.1:ℝ)-q.1)≤(sg q.1 q.2.2)^2∧((n:ℝ)^(100*C1*δ)≤q.2.2∨(n:ℝ)^(900*C1*δ)≤q.1)
 have one:∀q,G q→ wLaw (E q)≤ZG (4*p):=by
  rintro ⟨X,X1,N⟩ ⟨a1,a2,a3,a4,a5,a6⟩
  simp only at a1 a2 a3 a4 a5 a6
  have four:(ZG p+ZG p)+(ZG p+ZG p)=
    ZG (4*p):=by
   rw[←ENNReal.ofReal_add p0 p0,←ENNReal.ofReal_add (by positivity) (by positivity)]
   congr 1;ring
  by_cases hb:(n:ℝ)^(100*C1*δ)≤N
  ·refine (c_big a1 a2 a3 a5 hP ?_ v0 (by linarith) (by linarith)
    (g1 X1 N 0 (by omega) (by omega) hb (by simp;positivity)).1
    (g1 X N 0 (by omega) (by omega) hb (by simp;positivity)).2).trans ?_
   ·refine ZU ?_ hb
    rw[←ZT,←Real.rpow_mul n0.le]
    refine ZM hn1 ?_
    push_cast;nlinarith [mul_pos hC0 d0]
   ·rw[←four];gcongr
  ·have hx9:=a6.resolve_left hb
   have hb':=(not_le.1 hb).le
   refine (c_small (R:=(n:ℝ)^(300*C1*δ)) (H:=H) a1 a2 a3 (by positivity) ?_ ?_ H0.le (by linarith)
    v0 (by linarith) (by linarith) (g2 X N 0 a1 (by omega) hb' hx9 (by simp;positivity))).trans ?_
   ·refine ZU ?_ hx9
    have e:(n:ℝ)^(900*C1*δ)=((n:ℝ)^(300*C1*δ))^2*(n:ℝ)^(300*C1*δ):=by
     rw[←ZT,←Real.rpow_mul n0.le,←Real.rpow_add n0];congr 1;push_cast;ring
    rw[e,mul_pow,mul_comm]
    have:400≤(n:ℝ)^(300*C1*δ):=hP.trans
     (ZM hn1 (by nlinarith [mul_pos hC0 d0]))
    gcongr;linarith
   ·refine hb'.trans ?_
    have h3:=pw (100*C1*δ) (by rw[show 100*C1*δ=100*(C1*δ) by ring,dC];linarith)
    nlinarith
   ·rw[←four]
    calc
     _≤ZG p+(ZG p+ZG p):=by gcongr
     _≤_:=by rw[add_assoc];gcongr;exact le_add_self
 have hnn:∀ᵐ w ∂wLaw,∀k,0≤w k:=by
  have:=ZA one_pos
  rw[ae_all_iff]
  intro k
  exact (measurePreserving_eval_infinitePi (fun _:ℕ×ℕ=>ZB 1) k).quasiMeasurePreserving.ae
   (L34 1)
 classical
 let F:=(ZH (n+1)×ˢ (ZH (n+1)×ˢ ZH (2*n+1))).filter G
 refine ZU (measure_mono_ae (t:={ω | ∃X N:ℕ,1≤X∧X≤n∧1≤N∧N≤n∧
  (n:ℝ)^δ*sg X N < |pot 0 0 (fun j i=>ω (j,i)) X N-gf X N|}∪⋃ q∈F,E q) ?_) ?_
 ·filter_upwards [hnn] with w hw
  rintro ⟨X,X1,N,b1,b2,b3,b4,b5,b6⟩
  rcases eq_or_lt_of_le b3 with rfl | b3
  ·exfalso
   simp only[sub_self,Real.sqrt_zero,zero_div,zero_add,zero_mul,abs_zero,mul_one] at b6
   linarith [show 0 < Q by positivity]
  by_cases hG:(n:ℝ)^(100*C1*δ)≤N∨(n:ℝ)^(900*C1*δ)≤X
  ·right
   simp only[mem_iUnion]
   exact ⟨(X,X1,N),Finset.mem_filter.2 ⟨by simp;omega,b1,b2,b3,b4,b5,hG⟩,b6⟩
  ·left
   by_contra hno
   rw[not_or,not_le,not_le] at hG
   have hA:=hG.1.le.trans (pw (100*C1*δ) (by rw[show 100*C1*δ=100*(C1*δ) by ring,dC];linarith))
   have hx1:(1:ℝ)≤X:=by exact_mod_cast (by omega:1≤X)
   have hNn:N≤n:=by
    have:(N:ℝ)≤(n:ℝ)^(1:ℝ):=hG.1.le.trans (ZM hn1 (by
     rw[show 100*C1*δ=100*(C1*δ) by ring,dC];linarith [min_le_right κ 1]))
    rw[Real.rpow_one] at this;exact_mod_cast this
   have d:=not_lt.1 fun h=>hno ⟨X1,N,by omega,b4,b1,hNn,h⟩
   have hr:∀j i,0≤w (j,i):=fun j i=>hw _
   have z0:=pot_nonneg (a:=0) (b:=0) (ω:=fun j i=>w (j,i)) (fun _=>le_refl _) (fun _=>le_refl _) hr X N
   have z1:pot 0 0 (fun j i=>w (j,i)) X N≤pot 0 0 (fun j i=>w (j,i)) X1 N:=
    L124 (a:=0) (b:=0) (ω:=fun j i=>w (j,i)) (fun _=>le_refl _) hr N b3.le
   have v1:1≤(n:ℝ)^δ:=Real.one_le_rpow hn1 d0.le
   have hv:216*((n:ℝ)^δ*(X:ℝ)^2)≤Q:=by
    have x2:(X:ℝ)^2≤((n:ℝ)^(900*C1*δ))^2:=by gcongr;exact hG.2.le
    have e:(n:ℝ)^(C1*δ)*((n:ℝ)^(C1*δ)*((n:ℝ)^(900*C1*δ))^2)≤Q:=by
     rw[←ZT,←Real.rpow_mul n0.le,←Real.rpow_add n0,←Real.rpow_add n0]
     refine ZM hn1 ?_
     have:C1*δ+(C1*δ+900*C1*δ*((2:ℕ):ℝ))=1802*(C1*δ):=by push_cast;ring
     rw[this,dC];linarith [min_le_left κ 1]
    have hvP:(n:ℝ)^δ≤(n:ℝ)^(C1*δ):=ZM hn1 (by nlinarith)
    refine ZU ?_ e
    gcongr;linarith
   have key:=c_crude b1 b2 b3.le b5 v1 z0 z1 d
   have r0:0≤√((X1:ℝ)-X)+((X1:ℝ)-X)/sg X N:=by
    have:=sub_nonneg.2 (Nat.cast_le (α:=ℝ).2 b3.le)
    have:=(sg_spec (X:=X) (N:=N) (by omega) b1).1
    positivity
   have:Q≤Q*(√((X1:ℝ)-X)+((X1:ℝ)-X)/sg X N+1):=by nlinarith
   linarith
 ·have cF:(F.card:ℝ)≤16*(n:ℝ)^3:=by
   have c1:F.card≤(n+1)*((n+1)*(2*n+1)):=(Finset.card_filter_le _ _).trans (by simp)
   have c2:(F.card:ℝ)≤((n:ℝ)+1)*(((n:ℝ)+1)*(2*n+1)):=by exact_mod_cast c1
   refine c2.trans ?_
   calc
    ((n:ℝ)+1)*(((n:ℝ)+1)*(2*n+1))≤(2*(n:ℝ))*((2*(n:ℝ))*(4*n)):=by gcongr<;>linarith
    _=16*(n:ℝ)^3:=by ring
  have hU:wLaw (⋃ q∈F,E q)≤ZG (64*(n:ℝ)^3*p):=by
   refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun q hq=>
    one q (Finset.mem_filter.1 hq).2).trans ?_)
   rw[Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ZS (by positivity)]
   refine ZK ?_
   nlinarith
  refine (measure_union_le _ _).trans ((ZY g3 hU).trans ?_)
  rw[←ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ZK ?_
  set q:=(n:ℝ)^(-(M:ℝ)) with hq
  have q0:0 < q:=by positivity
  have q1:(n:ℝ)^(-((M+1:ℕ):ℝ))*n=q:=by
   rw[←Real.rpow_add_one n0.ne'];congr 1;push_cast;ring
  have q5:(n:ℝ)^3*p*(n:ℝ)^2=q:=by
   rw[hp,←ZT,←ZT,←Real.rpow_add n0,←Real.rpow_add n0]
   congr 1;push_cast;ring
  have i1:(n:ℝ)^(-((M+1:ℕ):ℝ))≤q/100:=by
   rw[ZBx (by norm_num),←q1];gcongr
  have i5:(n:ℝ)^3*p≤q/10000:=by
   rw[ZBx (by norm_num),←q5];gcongr;nlinarith
  nlinarith
end DL.H5
namespace DL
def ready:Conc∧Cont'∧OneScale':=by
 have hc:=conc
 have hb:=H7.exitBig2
 have hs:H5.ExitSmall 2:=H7.exitSmall (by norm_num)
 exact ⟨hc,H5.cont' hc (by norm_num:(1:ℝ)≤2) hb hs,H5.oneScale (by norm_num:(1:ℝ)≤2) hb hs⟩
end DL
end RunTwo
section RunThree
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
namespace DL
open OMA.S_arxiv_2504_12293
def PowerBound:Prop:=∀δ:ℝ,0 < δ→∃k0:ℕ,∀k:ℕ,k0≤k→
 staticLaw (approximate 0 ((2:ℝ)^k))≤ZG (((2:ℝ)^k)^(-1+δ))
def h6_two_pow (k:ℕ):(2:ℝ≥0∞)^k=ZG ((2:ℝ)^k):=by
 rw[ENNReal.ofReal_pow (by norm_num)];norm_num
def L61 (k:ℕ) (s:ℝ):
  (((2:ℝ≥0∞)⁻¹)^k)^s=ZG (((2:ℝ)^k)^(-s)):=by
 have h:(0:ℝ) < (2:ℝ)^k:=by positivity
 rw[←ENNReal.inv_pow,h6_two_pow,←ENNReal.ofReal_rpow_of_pos h,ENNReal.rpow_neg,
  ENNReal.inv_rpow]
def L60 (h:PowerBound):L3:=by
 intro s hs
 have hs':(0:ℝ) < s:=by exact_mod_cast hs
 obtain ⟨k0,hk0⟩:=h ((s:ℝ)/2) (by positivity)
 refine ⟨id,tendsto_id,?_⟩
 have key:∀k≥k0,(2:ℝ≥0∞)^k*(staticLaw (approximate 0 ((2:ℝ)^k))*
   (((2:ℝ≥0∞)⁻¹)^k)^(s:ℝ))≤ZG (((2:ℝ)^(-((s:ℝ)/2)))^k):=by
  intro k hk
  have hp:(0:ℝ) < (2:ℝ)^k:=by positivity
  calc
   _≤ZG ((2:ℝ)^k)*(ZG (((2:ℝ)^k)^(-1+(s:ℝ)/2))*
     ZG (((2:ℝ)^k)^(-(s:ℝ)))):=by
     rw[L61,h6_two_pow]
     gcongr
     exact hk0 k hk
   _=ZG (((2:ℝ)^(-((s:ℝ)/2)))^k):=by
     rw[←ZS (by positivity),←ZS (by positivity)]
     congr 1
     rw[←Real.rpow_add hp]
     nth_rewrite 1 [←Real.rpow_one ((2:ℝ)^k)]
     rw[←Real.rpow_add hp,←ZT,←ZT,←Real.rpow_mul (by norm_num),
      ←Real.rpow_mul (by norm_num)]
     congr 1
     ring
 have hlim:Tendsto (fun k:ℕ=>ZG (((2:ℝ)^(-((s:ℝ)/2)))^k)) atTop (𝓝 0):=by
  rw[←ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp
   (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  (Eventually.of_forall fun _=>bot_le) ?_
 filter_upwards [eventually_ge_atTop k0] with k hk
 exact key k hk
instance h6_prob_exp:ZN (ZB 1):=ZA one_pos
noncomputable def rowsOnly (S:Set ℤ) (w:Field):Field:=by
 classical exact fun z=>if z.2∈S then w z else 0
def rowAlg (S:Set ℤ):MeasurableSpace Field:=
 ⨆ z∈{z:Site | z.2∈S},MeasurableSpace.comap (fun w:Field=>w z) inferInstance
def rowAlg_le (S:Set ℤ):rowAlg S≤(inferInstance:MeasurableSpace Field):=
 iSup₂_le fun z _=>(ZZ z).comap_le
def rowAlg_mono {S T:Set ℤ} (h:S⊆T):rowAlg S≤rowAlg T:=
 biSup_mono fun _ hz=>h hz
def L94 (S:Set ℤ):@Measurable _ _ (rowAlg S) _ (rowsOnly S):=by
 letI:MeasurableSpace Field:=rowAlg S
 refine @measurable_pi_iff _ _ _ (rowAlg S) _ _ |>.2 fun z=>?_
 by_cases hz:z.2∈S
 ·have:(fun w:Field=>rowsOnly S w z)=fun w=>w z:=by
   funext w;simp[rowsOnly,hz]
  rw[this]
  exact measurable_iff_comap_le.2 (le_iSup₂_of_le (f:=fun (z:Site) (_:z∈{z:Site | z.2∈S})=>
   MeasurableSpace.comap (fun w:Field=>w z) inferInstance) z hz le_rfl)
 ·have:(fun w:Field=>rowsOnly S w z)=fun _=>0:=by
   funext w;simp[rowsOnly,hz]
  rw[this]
  exact @ZP _ _ _ (rowAlg S) _
def RowEvent (S:Set ℤ) (A:Set Field):Prop:=
 MeasurableSet A∧∀w,rowsOnly S w∈A↔w∈A
def RowEvent.meas {S:Set ℤ} {A:Set Field} (h:RowEvent S A):MeasurableSet[rowAlg S] A:=by
 have:A=rowsOnly S ⁻¹' A:=by ext w;exact (h.2 w).symm
 rw[this]
 exact L94 S h.1
def L140 {S T:Set ℤ} (h:Disjoint S T):Indep (rowAlg S) (rowAlg T) staticLaw:=by
 have hi:iIndepFun (fun (z:Site) (w:Field)=>w z) staticLaw:=
  iIndepFun_infinitePi (X:=fun _ x=>x) (fun _=>measurable_id)
 refine indep_iSup_of_disjoint (fun z=>(ZZ z).comap_le) hi.iIndep ?_
 rw[Set.disjoint_left] at h ⊢
 exact fun z hz hz'=>h hz hz'
def row_prod (S:ℕ→ Set ℤ) (A:ℕ→ Set Field) (J:ℕ)
  (hA:∀j < J,RowEvent (S j) (A j)) (hS:∀i < J,∀j < i,Disjoint (S j) (S i)):
  staticLaw (⋂ j∈ZH J,A j)=∏ j∈ZH J,staticLaw (A j):=by
 have key:∀m≤J,MeasurableSet[rowAlg (⋃ j∈ZH m,S j)] (⋂ j∈ZH m,A j)∧
   staticLaw (⋂ j∈ZH m,A j)=∏ j∈ZH m,staticLaw (A j):=by
  intro m
  induction m with
  | zero=>
   intro _
   refine ⟨by simp,?_⟩
   simp only[Finset.range_zero,Finset.notMem_empty,iInter_of_empty,iInter_univ,Finset.prod_empty]
   exact measure_univ
  | succ m ih=>
   intro hm
   obtain ⟨h1,h2⟩:=ih (by omega)
   have e:(⋂ j∈ZH (m+1),A j)=(⋂ j∈ZH m,A j)∩A m:=by
    rw[Finset.range_add_one,Finset.set_biInter_insert,inter_comm]
   have hd:Disjoint (⋃ j∈ZH m,S j) (S m):=by
    simp only[Set.disjoint_iUnion_left,Finset.mem_range]
    exact fun j hj=>hS m (by omega) j hj
   constructor
   ·rw[e]
    refine @MeasurableSet.inter _ (rowAlg _) _ _ ?_ ?_
    ·exact rowAlg_mono (Set.biUnion_subset_biUnion_left (by
      intro x hx;simp at hx ⊢;omega)) _ h1
    ·exact rowAlg_mono (Set.subset_biUnion_of_mem (u:=S) (by simp)) _ (hA m (by omega)).meas
   ·rw[e,Finset.prod_range_succ,←h2]
    exact (Indep_iff _ _ _).1 (L140 hd) _ _ h1 (hA m (by omega)).meas
 exact (key J le_rfl).2
def L88 (u v:Site):Measurable fun w:Field=>passS w u v:=by
 have h:Measurable fun w:Field=>
   ((0,0,fun x=>w (v.1-(x.2:ℤ),v.2-(x.1:ℤ))):Fld):=by
  refine measurable_const.prodMk (measurable_const.prodMk ?_)
  exact measurable_pi_lambda _ fun x=>ZZ _
 exact (L90 _ _).comp h
def passS_rows (S:Set ℤ) (w:Field) (u v:Site) (h:∀r,u.2≤r→ r≤v.2→ r∈S):
  passS (rowsOnly S w) u v=passS w u v:=by
 unfold passS
 refine pot_congr (fun _ _=>rfl) (fun _ _=>rfl) (fun j hj i _=>?_) _ le_rfl _ le_rfl
 have:v.2-(j:ℤ)∈S:=h _ (by omega) (by omega)
 simp[rowsOnly,this]
def blockRows (lo hi:ℤ) (N N':ℕ):Set ℤ:=Icc (lo-N'+1) lo∪Icc hi (hi+N-1)
def L9 (lo hi:ℤ) (N N':ℕ) (ub ub' eb eb':ℤ) (Y:ℕ) (a:ℝ):
  RowEvent (blockRows lo hi N N') (blockEvent2 lo hi N N' ub ub' eb eb' Y a):=by
 constructor
 ·have:blockEvent2 lo hi N N' ub ub' eb eb' Y a=⋃ (e:ℤ) (e':ℤ),
    {w | eb≤e∧e≤eb+Y∧eb'≤e'∧e'≤eb'+Y}∩⋂ (y:ℤ) (_:|y|≤Y),
    {w | passS w (e',lo-N'+1) (ub'+y,lo)+passS w (ub+y,hi) (e,hi+N-1)≤
     passS w (e',lo-N'+1) (ub',lo)+passS w (ub,hi) (e,hi+N-1)+a}:=by
   ext w;simp[blockEvent2,and_assoc]
  rw[this]
  refine MeasurableSet.iUnion fun e=>MeasurableSet.iUnion fun e'=>
   (MeasurableSet.const _).inter (MeasurableSet.iInter fun y=>MeasurableSet.iInter fun _=>
    measurableSet_le ?_ ?_)
  ·exact (L88 _ _).add (L88 _ _)
  ·exact ((L88 _ _).add (L88 _ _)).add_const _
 ·intro w
  have h1:∀a b:ℤ,passS (rowsOnly (blockRows lo hi N N') w) (a,lo-N'+1) (b,lo)=
    passS w (a,lo-N'+1) (b,lo):=fun a b=>
   passS_rows _ _ _ _ fun r h1 h2=>Or.inl ⟨h1,h2⟩
  have h2:∀a b:ℤ,passS (rowsOnly (blockRows lo hi N N') w) (a,hi) (b,hi+N-1)=
    passS w (a,hi) (b,hi+N-1):=fun a b=>
   passS_rows _ _ _ _ fun r h1 h2=>Or.inr ⟨h1,h2⟩
  simp only[blockEvent2,mem_setOf_eq,h1,h2]
def flat (L:ℝ) (n:ℕ):Set Field:=
 {w | ∃p,center 0 p∧(∀j n,nearSegment w L p j n)∧(p n).2-(p (-n)).2≤(p n).1-(p (-n)).1}
def swapF (w:Field):Field:=fun z=>w z.swap
def swapF_mp:ZE swapF staticLaw staticLaw:=by
 haveI:ZN (ZB 1):=ZA one_pos
 refine ⟨measurable_pi_lambda _ fun z=>ZZ _,?_⟩
 exact ZQ (P:=fun _:Site=>ZB 1)
  (f:=Prod.swap) Prod.swap_injective
noncomputable def swapE:Field ≃ᵐ Field where
 toFun:=swapF
 invFun:=swapF
 left_inv w:=by funext z;simp[swapF]
 right_inv w:=by funext z;simp[swapF]
 measurable_toFun:=swapF_mp.measurable
 measurable_invFun:=swapF_mp.measurable
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/arxiv-2504.12293.R1.lean#L56-L63 (via LTS Wiki)
def step_swap {x y:Site} (h:Step x y):Step x.swap y.swap:=by
 rcases h with h | h
 ·right;rw[h];rfl
 ·left;rw[h];rfl
def L4 (L:ℝ) (n:ℕ):
  approximate 0 L⊆flat L n∪swapF ⁻¹' flat L n:=by
 rintro w ⟨p,hc,hn⟩
 by_cases h:(p n).2-(p (-n)).2≤(p n).1-(p (-n)).1
 ·exact Or.inl ⟨p,hc,hn,h⟩
 ·right
  refine ⟨fun j=>(p j).swap,⟨?_,?_,fun j=>step_swap (hc.2.2 j)⟩,?_,?_⟩
  ·simp[hc.1]
  ·have:=hc.2.1
   rw[Prod.ext_iff] at this ⊢
   exact ⟨this.2,this.1⟩
  ·intro j m q h0 h1 hv
   have:=hn j m (fun i=>(q i).swap) (by simp[h0]) (by simp[h1])
    (fun i hi=>step_swap (hv i hi))
   simpa [weightSum,swapF,part] using this
  ·simpa using (not_le.1 h).le
def L5 (L:ℝ) (n:ℕ):
  staticLaw (approximate 0 L)≤2*staticLaw (flat L n):=by
 have h:staticLaw (swapF ⁻¹' flat L n)=staticLaw (flat L n):=
  MeasurePreserving.measure_preimage_equiv (f:=swapE) swapF_mp _
 calc
  _≤ staticLaw (flat L n)+staticLaw (swapF ⁻¹' flat L n):=
    (measure_mono (L4 L n)).trans (measure_union_le _ _)
  _=_:=by rw[h,two_mul]
def Blk.rows (b:Blk):Set ℤ:=blockRows b.lo b.hi b.N b.N'
def FlatCover:Prop:=∃C:ℝ,0 < C∧∀ε:ℝ,0 < ε→ε < 1/10→∃(J0:ℕ) (κ0:ℝ),0 < κ0∧
 ∀κ:ℝ,0 < κ→κ < κ0→∃k0:ℕ,∀k:ℕ,k0≤k→
 ∃(n m:ℕ) (ι:Type) (T:Finset ι) (J:ι→ℕ) (b:ι→ℕ→ Blk) (B:Set Field),
  2^k≤n∧n≤2^(3*k)∧
  (∀t∈T,J t≤J0∧(∀j < J t,(b t j).ok κ n)∧
   ∀i < J t,∀j < i,Disjoint (b t j).rows (b t i).rows)∧
  staticLaw B≤ZG (((2:ℝ)^k)^(-(1:ℝ)))∧
  flat ((2:ℝ)^k) m⊆B∪⋃ t∈T,⋂ j∈ZH (J t),(b t j).ev∧
  ∑ t∈T,∏ j∈ZH (J t),(b t j).val n≤
   ((2:ℝ)^k)^(-1+C*ε+C*J0*κ)
def chain_prob {A:ℝ} (hA:1≤A) {n J J0:ℕ} (hJ:J≤J0) (b:ℕ→ Blk)
  (hd:∀i < J,∀j < i,Disjoint (b j).rows (b i).rows)
  (h:∀j < J,staticLaw (b j).ev≤ZG (A*(b j).val n)):
  staticLaw (⋂ j∈ZH J,(b j).ev)≤
   ZG (A^J0*∏ j∈ZH J,(b j).val n):=by
 have hv:∀j,0≤(b j).val n:=fun j=>by unfold Blk.val;positivity
 rw[row_prod (fun j=>(b j).rows) (fun j=>(b j).ev) J (fun j _=>L9 _ _ _ _ _ _ _ _ _ _) hd]
 calc
  _≤∏ j∈ZH J,ZG (A*(b j).val n):=
    Finset.prod_le_prod' fun j hj=>h j (Finset.mem_range.1 hj)
  _=ZG (∏ j∈ZH J,(A*(b j).val n)):=
    (ENNReal.ofReal_prod_of_nonneg fun j _=>ZW (by linarith) (hv j)).symm
  _≤_:=by
    refine ZK ?_
    rw[Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
    exact ZD (ZCx hA hJ)
     (Finset.prod_nonneg fun j _=>hv j)
def L17 (h1:OneScale') (hf:FlatCover):PowerBound:=by
 obtain ⟨C0,hC0,h1⟩:=h1
 obtain ⟨C,hC,hf⟩:=hf
 intro δ hδ
 obtain ⟨ε,hε0,hε1,hε2⟩:∃ε:ℝ,0 < ε∧ε < 1/10∧C*ε≤δ/4:=by
  refine ⟨min (δ/(4*C)) (1/20),by positivity,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  calc
   C*_≤C*(δ/(4*C)):=by gcongr;exact min_le_left _ _
   _=δ/4:=by field_simp
 obtain ⟨J0,κ0,hκ00,hf⟩:=hf ε hε0 hε1
 obtain ⟨κ,hκ0,hκ1,hκ3,hκ2⟩:∃κ:ℝ,0 < κ∧κ < 1/100∧κ < κ0∧(C+3*C0)*((J0:ℝ)+1)*κ≤δ/4:=by
  refine ⟨min (δ/(4*((C+3*C0)*((J0:ℝ)+1)))) (min (1/200) (κ0/2)),by positivity,
   (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num)),
   (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith)),?_⟩
  calc
   (C+3*C0)*((J0:ℝ)+1)*_≤(C+3*C0)*((J0:ℝ)+1)*(δ/(4*((C+3*C0)*((J0:ℝ)+1)))):=by
     gcongr;exact min_le_left _ _
   _=δ/4:=by field_simp
 obtain ⟨n0,h1⟩:=h1 κ hκ0 hκ1
 obtain ⟨k0,hf⟩:=hf κ hκ0 hκ3
 refine ⟨max (max k0 n0) ⌈4/δ⌉₊,fun k hk=>?_⟩
 have hk1:k0≤k:=(le_max_left _ _).trans ((le_max_left _ _).trans hk)
 have hk2:n0≤k:=(le_max_right _ _).trans ((le_max_left _ _).trans hk)
 have hk3:4/δ≤k:=(Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
 obtain ⟨n,m,ι,T,J,b,B,hn1,hn2,hb,hB,hcov,hsum⟩:=hf k hk1
 have hnn:n0≤n:=hk2.trans ((Nat.lt_two_pow_self).le.trans hn1)
 set L:ℝ:=(2:ℝ)^k with hLdef
 have hL1:1≤L:=one_le_pow₀ (by norm_num)
 have hL0:0 < L:=by linarith
 have hnR:(1:ℝ)≤n:=hL1.trans (by rw[hLdef];exact_mod_cast hn1)
 have hnL:(n:ℝ)≤L^3:=by
  have:(n:ℝ)≤(2:ℝ)^(3*k):=by exact_mod_cast hn2
  rwa [mul_comm,pow_mul] at this
 set A:ℝ:=(n:ℝ)^(C0*κ) with hAdef
 have hA:1≤A:=Real.one_le_rpow hnR (by positivity)
 have hAJ:A^J0≤L^(3*C0*κ*J0):=by
  calc
   A^J0≤((L^3)^(C0*κ))^J0:=ZO (by positivity)
     (Real.rpow_le_rpow (by positivity) hnL (by positivity)) _
   _=L^(3*C0*κ*J0):=by
    rw[←ZT,←ZT,←Real.rpow_mul hL0.le,←Real.rpow_mul hL0.le]
    congr 1;push_cast;ring
 have hchain:∀t∈T,staticLaw (⋂ j∈ZH (J t),(b t j).ev)≤
   ZG (A^J0*∏ j∈ZH (J t),(b t j).val n):=by
  intro t ht
  obtain ⟨g1,g2,g3⟩:=hb t ht
  exact chain_prob hA g1 (b t) g3 fun j hj=>h1 n hnn _ (g2 j hj)
 have hv:∀t,0≤∏ j∈ZH (J t),(b t j).val n:=fun t=>
  Finset.prod_nonneg fun j _=>by unfold Blk.val;positivity
 have hflat:staticLaw (flat L m)≤ZG (L^(-(1:ℝ))+L^(-1+δ/2)):=by
  calc
   _≤ staticLaw B+∑ t∈T,staticLaw (⋂ j∈ZH (J t),(b t j).ev):=
     (measure_mono hcov).trans ((measure_union_le _ _).trans
      (ZY le_rfl (measure_biUnion_finset_le _ _)))
   _≤ZG (L^(-(1:ℝ)))+∑ t∈T,
     ZG (A^J0*∏ j∈ZH (J t),(b t j).val n):=
     ZY hB (Finset.sum_le_sum hchain)
   _=ZG (L^(-(1:ℝ)))+ZG (A^J0*
     ∑ t∈T,∏ j∈ZH (J t),(b t j).val n):=by
     rw[Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun t _=>
      ZW (by positivity) (hv t)]
   _≤ZG (L^(-(1:ℝ)))+ZG (L^(-1+δ/2)):=by
     refine ZY le_rfl (ZK ?_)
     calc
      _≤L^(3*C0*κ*J0)*L^(-1+C*ε+C*J0*κ):=
        mul_le_mul hAJ hsum (Finset.sum_nonneg fun t _=>hv t) (by positivity)
      _=L^(3*C0*κ*J0+(-1+C*ε+C*J0*κ)):=(Real.rpow_add hL0 _ _).symm
      _≤_:=by
        refine ZM hL1 ?_
        have:0≤(C+3*C0)*κ:=by positivity
        nlinarith
   _=_:=(ENNReal.ofReal_add (by positivity) (by positivity)).symm
 have h4:4≤L^(δ/2):=by
  have h2:(2:ℝ)≤k*(δ/2):=by
   rw[ZX hδ] at hk3;linarith
  calc
   (4:ℝ)=2^(2:ℝ):=by norm_num
   _≤2^((k:ℝ)*(δ/2)):=ZM (by norm_num) h2
   _=L^(δ/2):=by rw[hLdef,←ZT,←Real.rpow_mul (by norm_num)]
 calc
  _≤2*staticLaw (flat L m):=L5 L m
  _≤ZG 2*ZG (L^(-(1:ℝ))+L^(-1+δ/2)):=by
    rw[ENNReal.ofReal_ofNat];gcongr
  _=ZG (2*(L^(-(1:ℝ))+L^(-1+δ/2))):=(ZS (by norm_num)).symm
  _≤_:=by
    refine ZK ?_
    have e1:L^(-(1:ℝ))≤L^(-1+δ/2):=ZM hL1 (by linarith)
    have e2:L^(-1+δ)=L^(-1+δ/2)*L^(δ/2):=by
     rw[←Real.rpow_add hL0];congr 1;ring
    have e3:0 < L^(-1+δ/2):=by positivity
    rw[e2];nlinarith
def view (s:ℤ) (v:Site) (w:Field):ℕ×ℕ→ℝ:=fun x=>w (v.1+s*x.2,v.2+s*x.1)
def view_mp (s:ℤ) (hs:s≠0) (v:Site):ZE (view s v) staticLaw wLaw:=by
 haveI:ZN (ZB 1):=ZA one_pos
 refine ⟨measurable_pi_lambda _ fun z=>ZZ _,?_⟩
 refine ZQ (P:=fun _:Site=>ZB 1)
  (f:=fun x:ℕ×ℕ=>(v.1+s*x.2,v.2+s*x.1)) ?_
 intro x y h
 simp only[Prod.mk.injEq,add_right_inj,mul_eq_mul_left_iff,hs,or_false,Nat.cast_inj] at h
 exact Prod.ext h.2 h.1
def mp_le {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {μ:Measure α} {ν:Measure β}
  {f:α→β} (hf:ZE f μ ν) (A:Set β):μ (f ⁻¹' A)≤ν A:=by
 calc
  _≤μ (f ⁻¹' toMeasurable ν A):=measure_mono (preimage_mono (subset_toMeasurable _ _))
  _=ν (toMeasurable ν A):=hf.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
  _=ν A:=measure_toMeasurable _
def box_union (A:ℕ→ Set (ℕ×ℕ→ℝ)) (hA:∀M:ℕ,∃n0:ℕ,∀n:ℕ,n0≤n→
   wLaw (A n)≤ZG ((n:ℝ)^(-(M:ℝ)))) (M:ℕ):
  ∃n0:ℕ,∀n:ℕ,n0≤n→
   staticLaw {w | ∃v:Site,|v.1|≤2*n∧|v.2|≤2*n∧(view (-1) v w∈A n∨view 1 v w∈A n)}≤
    ZG ((n:ℝ)^(-(M:ℝ))):=by
 obtain ⟨n0,h⟩:=hA (M+3)
 refine ⟨max n0 50,fun n hn=>?_⟩
 have hn1:n0≤n:=(le_max_left _ _).trans hn
 have hn2:50≤n:=(le_max_right _ _).trans hn
 have hn3:(50:ℝ)≤n:=by exact_mod_cast hn2
 have hn0:(0:ℝ) < n:=by linarith
 set Q:Finset Site:=Finset.Icc (-(2*(n:ℤ))) (2*n)×ˢ Finset.Icc (-(2*(n:ℤ))) (2*n) with hQ
 have hcard:(Q.card:ℝ)=(4*n+1)^2:=by
  rw[hQ,Finset.card_product,Int.card_Icc]
  have:((2*(n:ℤ)+1 - -(2*(n:ℤ))).toNat)=4*n+1:=by omega
  rw[this];push_cast;ring
 calc
  _≤ staticLaw (⋃ v∈Q,(view (-1) v ⁻¹' A n∪view 1 v ⁻¹' A n)):=by
    refine measure_mono ?_
    rintro w ⟨v,h1,h2,h3⟩
    simp only[mem_iUnion]
    exact ⟨v,by simp only[hQ,Finset.mem_product,Finset.mem_Icc];exact ⟨abs_le.1 h1,abs_le.1 h2⟩,h3⟩
  _≤∑ v∈Q,(staticLaw (view (-1) v ⁻¹' A n)+staticLaw (view 1 v ⁻¹' A n)):=
    (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _=>measure_union_le _ _)
  _≤∑ v∈Q,ZG (2*(n:ℝ)^(-((M+3:ℕ):ℝ))):=by
    refine Finset.sum_le_sum fun v _=>?_
    rw[two_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ZY ((mp_le (view_mp _ (by norm_num) v) _).trans (h n hn1))
     ((mp_le (view_mp _ (by norm_num) v) _).trans (h n hn1))
  _=ZG ((4*n+1)^2*(2*(n:ℝ)^(-((M+3:ℕ):ℝ)))):=by
    rw[Finset.sum_const,nsmul_eq_mul,←hcard,ZS (ZJ _),
     ENNReal.ofReal_natCast]
  _≤_:=by
    refine ZK ?_
    have e:(n:ℝ)^(-(M:ℝ))=n^3*(n:ℝ)^(-((M+3:ℕ):ℝ)):=by
     rw[←ZT,←Real.rpow_add hn0];congr 1;push_cast;ring
    rw[e,←mul_assoc]
    refine ZD ?_ (by positivity)
    nlinarith [mul_pos hn0 hn0]
def Geometry:Prop:=∃C:ℕ,0 < C∧∀ε:ℝ,0 < ε→ε < 1/10→∃(J0:ℕ) (κ0:ℝ),0 < κ0∧
 ∀κ:ℝ,0 < κ→κ < κ0→∃k0:ℕ,∀k:ℕ,k0≤k→
 ∃(n m:ℕ) (x:ℝ) (J T:ℕ→ℕ) (l:ℕ→ℕ→ℕ) (b:ℕ→ℕ→ℕ→ Blk) (B:Set Field),
  2^k≤n∧n≤2^(3*k)∧((2:ℝ)^k)^(3-4*ε)≤n∧1≤x∧x^3≤((2:ℝ)^k)^ε∧n*x^6≤((2:ℝ)^k)^3∧
  staticLaw B≤ZG (((2:ℝ)^k)^(-(1:ℝ)))∧
  flat ((2:ℝ)^k) m⊆B∪⋃ t∈(ZH (3*k+1)).sigma (fun i=>ZH (T i)),
   ⋂ j∈ZH (l t.1 t.2),(b t.1 t.2 j).ev∧
  ∀i < 3*k+1,0 < T i→ J i≤J0∧(T i:ℝ)≤((n:ℝ)^(C*κ))^J0*x^C*x^(J i)∧
   n≤(2:ℝ)^i*x^(3*J i+C)∧(2:ℝ)^i*x^(3*J i)≤n∧
   ∀t < T i,l i t≤J0∧(∀j < l i t,(b i t j).ok κ n)∧
    (∀i' < l i t,∀j < i',Disjoint (b i t j).rows (b i t i').rows)∧
    ∏ j∈ZH (l i t),(b i t j).val n≤((n:ℝ)^(C*κ))^J0*
     ((1/2^i+1/2^k)*∏ j∈ZH (J i),((x^2)⁻¹+x^(j+1)/2^k))
def slope_sum {L ε q x D n Tr:ℝ} {C J J0:ℕ} (hL:1≤L) (hε:0 < ε) (hq:1≤q)
  (hx:1≤x) (hD:1≤D) (hJ:J≤J0) (hn:L^(3-4*ε)≤n) (hx3:x^3≤L^ε) (hnx:n*x^6≤L^3)
  (hT:Tr≤D^J0*x^C*x^J) (h1:n≤q*x^(3*J+C)) (h2:q*x^(3*J)≤n):
  Tr*(D^J0*((1/q+1/L)*∏ j∈ZH J,((x^2)⁻¹+x^(j+1)/L)))≤
   D^(2*J0)*(2^J0*2)*L^(-1+(2*C+2)*ε):=by
 have hL0:0 < L:=by linarith
 have hx0:0 < x:=by linarith
 have hq0:0 < q:=by linarith
 have hD0:0 < D:=by linarith
 have hxL:x≤L^ε:=(le_self_pow₀ hx (by norm_num)).trans hx3
 have hxC:x^C≤L^(C*ε):=by
  calc
   x^C≤(L^ε)^C:=ZO hx0.le hxL _
   _=_:=by rw[←ZT,←Real.rpow_mul hL0.le];congr 1;ring
 have hxJ:x^(J+2)≤L:=by
  have:(x^(J+2))^3≤L^3:=by
   calc
    (x^(J+2))^3=1*x^(3*J)*x^6:=by ring
    _≤q*x^(3*J)*x^6:=by gcongr
    _≤n*x^6:=by gcongr
    _≤_:=hnx
  exact (ZV (by positivity) hL0.le (by norm_num)).1 this
 have hprod:∏ j∈ZH J,((x^2)⁻¹+x^(j+1)/L)≤2^J0*((x^J)^2)⁻¹:=by
  calc
   _≤∏ j∈ZH J,(2*(x^2)⁻¹):=by
     refine Finset.prod_le_prod (fun j _=>by positivity) fun j hj=>?_
     have hj':=Finset.mem_range.1 hj
     have:x^(j+1)/L≤(x^2)⁻¹:=by
      rw[ZX hL0,inv_mul_eq_div,ZBx (by positivity),←pow_add]
      exact (ZCx hx (by omega)).trans hxJ
     linarith
   _=2^J*((x^J)^2)⁻¹:=by
     rw[Finset.prod_const,Finset.card_range,mul_pow,inv_pow,←pow_mul,←pow_mul,mul_comm 2 J]
   _≤_:=by gcongr;norm_num
 have hA:L^(1-(C+2)*ε)≤q*x^J:=by
  refine (ZV (by positivity) (by positivity) (by norm_num:3≠0)).1 ?_
  have e1:L^(3-4*ε)≤(q*x^(3*J))*L^(C*ε):=by
   calc
    _≤n:=hn
    _≤q*x^(3*J+C):=h1
    _=q*x^(3*J)*x^C:=by rw[pow_add];ring
    _≤_:=by gcongr
  have e2:L^(3-4*ε)=L^(3-4*ε-C*ε)*L^(C*ε):=by
   rw[←Real.rpow_add hL0];congr 1;ring
  rw[e2] at e1
  have e3:=ZR e1 (by positivity)
  calc
   (L^(1-(C+2)*ε))^3=L^(3*(1-(C+2)*ε)):=by
     rw[←ZT,←Real.rpow_mul hL0.le];congr 1;push_cast;ring
   _≤L^(3-4*ε-C*ε):=by
     refine ZM hL ?_
     have:0≤(C:ℝ)*ε:=by positivity
     nlinarith
   _≤q*x^(3*J):=e3
   _≤q^3*x^(3*J):=by gcongr;exact le_self_pow₀ hq (by norm_num)
   _=_:=by ring
 have hB:(x^J)⁻¹*(1/q+1/L)≤2*L^(-1+(C+2)*ε):=by
  have e1:(x^J)⁻¹*(1/q)≤L^(-1+(C+2)*ε):=by
   have:L^(-1+(C+2)*ε)=(L^(1-(C+2)*ε))⁻¹:=by
    rw[←Real.rpow_neg hL0.le];congr 1;ring
   rw[this,one_div,←mul_inv,mul_comm]
   exact inv_anti₀ (by positivity) hA
  have e2:(x^J)⁻¹*(1/L)≤L^(-1+(C+2)*ε):=by
   calc
    _≤1*(1/L):=by gcongr;exact inv_le_one_of_one_le₀ (one_le_pow₀ hx)
    _=L^(-1:ℝ):=by rw[Real.rpow_neg_one];ring
    _≤_:=ZM hL (by nlinarith [ZW (ZJ C:(0:ℝ)≤C) hε.le])
  rw[mul_add];linarith
 calc
  _≤(D^J0*x^C*x^J)*(D^J0*((1/q+1/L)*(2^J0*((x^J)^2)⁻¹))):=by
    gcongr
  _=D^(2*J0)*2^J0*x^C*((x^J)⁻¹*(1/q+1/L)):=by
    field_simp;ring
  _≤D^(2*J0)*2^J0*L^(C*ε)*(2*L^(-1+(C+2)*ε)):=by gcongr
  _=_:=by
    have:L^(-1+(2*C+2)*ε)=L^(C*ε)*L^(-1+(C+2)*ε):=by
     rw[←Real.rpow_add hL0];congr 1;ring
    rw[this];ring
def few_slopes (ε:ℝ) (hε:0 < ε) (J0:ℕ):∃k1:ℕ,∀k:ℕ,k1≤k→
  ((3*k+1:ℕ):ℝ)*(2^J0*2)≤((2:ℝ)^k)^ε:=by
 have hr:|(2:ℝ)^(-ε)| < 1:=by
  rw[abs_of_pos (by positivity)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
 have h:=tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr
 have hc:(0:ℝ) < 1/(4*(2^J0*2)):=by positivity
 obtain ⟨k1,hk1⟩:=eventually_atTop.1 (h.eventually (gt_mem_nhds hc))
 refine ⟨max k1 1,fun k hk=>?_⟩
 have h2:=hk1 k ((le_max_left _ _).trans hk)
 have h3:(1:ℝ)≤k:=by exact_mod_cast (le_max_right _ _).trans hk
 have e:((2:ℝ)^(-ε))^k=(((2:ℝ)^k)^ε)⁻¹:=by
  rw[←ZT,←ZT,←Real.rpow_mul (by norm_num),
   ←Real.rpow_mul (by norm_num),←Real.rpow_neg (by norm_num)]
  congr 1;ring
 rw[e,pow_one,←div_eq_mul_inv,div_lt_div_iff₀ (by positivity) (by positivity)] at h2
 have h4:(0:ℝ) < 2^J0*2:=by positivity
 push_cast
 nlinarith
def L53 (h:Geometry):FlatCover:=by
 obtain ⟨C,hC,h⟩:=h
 refine ⟨6*C+3,by positivity,fun ε hε hε1=>?_⟩
 obtain ⟨J0,κ0,hκ0,h⟩:=h ε hε hε1
 refine ⟨J0,κ0,hκ0,fun κ hκ hκ1=>?_⟩
 obtain ⟨k0,h⟩:=h κ hκ hκ1
 obtain ⟨k1,hk1⟩:=few_slopes ε hε J0
 refine ⟨max k0 k1,fun k hk=>?_⟩
 have hs:=hk1 k ((le_max_right _ _).trans hk)
 obtain ⟨n,m,x,J,T,l,b,B,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩:=h k ((le_max_left _ _).trans hk)
 refine ⟨n,m,_,(ZH (3*k+1)).sigma (fun i=>ZH (T i)),fun t=>l t.1 t.2,
  fun t=>b t.1 t.2,B,a1,a2,?_,a7,a8,?_⟩
 ·rintro ⟨i,t⟩ ht
  simp only[Finset.mem_sigma,Finset.mem_range] at ht
  obtain ⟨_,_,_,_,g⟩:=a9 i ht.1 (by omega)
  obtain ⟨g1,g2,g3,_⟩:=g t ht.2
  exact ⟨g1,g2,g3⟩
 set L:ℝ:=(2:ℝ)^k with hLdef
 have hL1:1≤L:=one_le_pow₀ (by norm_num)
 have hL0:0 < L:=by linarith
 have hnR:(1:ℝ)≤n:=hL1.trans (by rw[hLdef];exact_mod_cast a1)
 have hnL:(n:ℝ)≤L^3:=by
  have:(n:ℝ)≤(2:ℝ)^(3*k):=by exact_mod_cast a2
  rwa [mul_comm,pow_mul] at this
 set D:ℝ:=(n:ℝ)^(C*κ) with hDdef
 have hD:1≤D:=Real.one_le_rpow hnR (by positivity)
 have hDJ:D^(2*J0)≤L^(6*C*J0*κ):=by
  calc
   D^(2*J0)≤((L^3)^(C*κ))^(2*J0):=ZO (by positivity)
     (Real.rpow_le_rpow (by positivity) hnL (by positivity)) _
   _=_:=by
    rw[←ZT,←ZT,←Real.rpow_mul hL0.le,←Real.rpow_mul hL0.le]
    congr 1;push_cast;ring
 rw[Finset.sum_sigma]
 calc
  _≤∑ i∈ZH (3*k+1),D^(2*J0)*(2^J0*2)*L^(-1+(2*C+2)*ε):=by
    refine Finset.sum_le_sum fun i hi=>?_
    rcases Nat.eq_zero_or_pos (T i) with hT | hT
    ·rw[hT,Finset.range_zero,Finset.sum_empty];positivity
    obtain ⟨g1,g2,g3,g4,g⟩:=a9 i (Finset.mem_range.1 hi) hT
    calc
     _≤∑ t∈ZH (T i),D^J0*((1/2^i+1/L)*
        ∏ j∈ZH (J i),((x^2)⁻¹+x^(j+1)/L)):=
       Finset.sum_le_sum fun t ht=>(g t (Finset.mem_range.1 ht)).2.2.2
     _=(T i:ℝ)*(D^J0*((1/2^i+1/L)*
        ∏ j∈ZH (J i),((x^2)⁻¹+x^(j+1)/L))):=by
       rw[Finset.sum_const,Finset.card_range,nsmul_eq_mul]
     _≤_:=slope_sum hL1 hε (one_le_pow₀ (by norm_num)) a4 hD g1 a3 a5 a6 g2 g3 g4
  _=D^(2*J0)*(((3*k+1:ℕ):ℝ)*(2^J0*2))*L^(-1+(2*C+2)*ε):=by
    rw[Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
  _≤L^(6*C*J0*κ)*L^ε*L^(-1+(2*C+2)*ε):=by gcongr
  _=L^(6*C*J0*κ+ε+(-1+(2*C+2)*ε)):=by rw[←Real.rpow_add hL0,←Real.rpow_add hL0]
  _≤_:=by
    refine ZM hL1 ?_
    have h1:0≤(C:ℝ)*ε:=by positivity
    have h2:0≤(J0:ℝ)*κ:=by positivity
    nlinarith
def L6 (h1:OneScale') (hg:Geometry):L3:=
 L60 (L17 h1 (L53 hg))
def valid_mono {q:ℕ→ Site} {n:ℕ} (h:valid q n):∀k≤n,q (n-k)≤q n:=by
 intro k
 induction k with
 | zero=>intro _;simp
 | succ k ih=>
  intro hk
  refine ZU ?_ (ih (by omega))
  have:=h (n-(k+1)) (by omega)
  rw[show n-(k+1)+1=n-k by omega] at this
  rcases this with e | e<;>rw[e,Prod.le_def]<;>simp
def L114 {w:Field} (hw:∀z,0≤w z) {q:ℕ→ Site} {n:ℕ} (h:valid q n):
  weightSum w q n≤passS w (q 0) (q n):=by
 have hm:=valid_mono h
 set v:=q n with hv
 have hz:∀i,(0:ℝ)≤(0:ℕ→ℝ) i:=fun _=>le_rfl
 have:=L115 (a:=0) (b:=0) (ω:=fun j i=>w (v.1-(i:ℤ),v.2-(j:ℤ))) hz hz
  (fun _ _=>hw _) (X:=(v.1-(q 0).1+1).toNat) (N:=(v.2-(q 0).2+1).toNat)
  (fun k=>((v.1-(q (n-k)).1).toNat,(v.2-(q (n-k)).2).toNat)) n ?_ ?_ ?_
 ·refine ZU (le_of_eq ?_) this
  unfold weightSum
  rw[←Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk=>?_
  have hk':k≤n:=by have:=Finset.mem_range.1 hk;omega
  obtain ⟨h1,h2⟩:=Prod.le_def.1 (hm k hk')
  rw[show n+1-1-k=n-k by omega]
  congr 1
  ext<;>simp only[]<;>omega
 ·intro k hk
  have e:=h (n-(k+1)) (by omega)
  rw[show n-(k+1)+1=n-k by omega] at e
  obtain ⟨h1,h2⟩:=Prod.le_def.1 (hm k (by omega))
  obtain ⟨h3,h4⟩:=Prod.le_def.1 (hm (k+1) (by omega))
  rcases e with e | e
  ·left
   have e1:=congrArg Prod.fst e
   have e2:=congrArg Prod.snd e
   simp only[Prod.fst_add,Prod.snd_add] at e1 e2
   ext<;>simp only[Prod.fst_add,Prod.snd_add]<;>omega
  ·right
   have e1:=congrArg Prod.fst e
   have e2:=congrArg Prod.snd e
   simp only[Prod.fst_add,Prod.snd_add] at e1 e2
   ext<;>simp only[Prod.fst_add,Prod.snd_add]<;>omega
 ·obtain ⟨h1,h2⟩:=Prod.le_def.1 (hm n le_rfl)
  simp only[Nat.sub_self] at h1 h2 ⊢;omega
 ·obtain ⟨h1,h2⟩:=Prod.le_def.1 (hm n le_rfl)
  simp only[Nat.sub_self] at h1 h2 ⊢;omega
def L30 {w:Field} (hw:∀z,0≤w z) {u v:Site} (h:u≤v):
  ∃q:ℕ→ Site,q 0=u∧q ((v.1-u.1).toNat+(v.2-u.2).toNat)=v∧
   valid q ((v.1-u.1).toNat+(v.2-u.2).toNat)∧
   passS w u v=weightSum w q ((v.1-u.1).toNat+(v.2-u.2).toNat):=by
 obtain ⟨h1,h2⟩:=Prod.le_def.1 h
 obtain ⟨p,p0,p1,p2,p3⟩:=L31 (ω:=fun j i=>w (v.1-(i:ℤ),v.2-(j:ℤ)))
  (fun _ _=>hw _) (v.1-u.1).toNat (v.2-u.2).toNat
 set n:=(v.1-u.1).toNat+(v.2-u.2).toNat with hn
 refine ⟨fun k=>(v.1-((p (n-k)).1:ℤ),v.2-((p (n-k)).2:ℤ)),?_,?_,?_,?_⟩
 ·simp only[Nat.sub_zero,p1];ext<;>simp only[]<;>omega
 ·simp[p0]
 ·intro k hk
  have e:=p2 (n-(k+1)) (by omega)
  rw[show n-(k+1)+1=n-k by omega] at e
  rcases e with e | e
  ·left;simp only[e];ext<;>simp only[Prod.fst_add,Prod.snd_add]<;>push_cast<;>ring
  ·right;simp only[e];ext<;>simp only[Prod.fst_add,Prod.snd_add]<;>push_cast<;>ring
 ·unfold passS
  rw[show (v.1-u.1+1).toNat=(v.1-u.1).toNat+1 by omega,
   show (v.2-u.2+1).toNat=(v.2-u.2).toNat+1 by omega,p3]
  unfold weightSum
  rw[←Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k _=>?_
  rw[show n+1-1-k=n-k by omega]
def passS_super {w:Field} (hw:∀z,0≤w z) {A B C D:Site} (h1:A≤B) (h2:Step B C)
  (h3:C≤D):passS w A B+passS w C D≤passS w A D:=by
 obtain ⟨q,q0,q1,q2,q3⟩:=L30 hw h1
 obtain ⟨r,r0,r1,r2,r3⟩:=L30 hw h3
 generalize (B.1-A.1).toNat+(B.2-A.2).toNat=m at*
 generalize (D.1-C.1).toNat+(D.2-C.2).toNat=l at*
 set g:ℕ→ Site:=fun k=>if k≤ m then q k else r (k-(m+1)) with hg
 have g0:g 0=A:=by simp[hg,q0]
 have g1:g (m+1+l)=D:=by
  simp only[hg];rw[if_neg (by omega),show m+1+l-(m+1)=l by omega,r1]
 have gv:valid g (m+1+l):=by
  intro k hk
  simp only[hg]
  rcases lt_trichotomy k m with h | h | h
  ·rw[if_pos h.le,if_pos (by omega)];exact q2 k h
  ·subst h
   rw[if_pos le_rfl,if_neg (by omega),Nat.sub_self,q1,r0];exact h2
  ·rw[if_neg (by omega),if_neg (by omega),show k+1-(m+1)=k-(m+1)+1 by omega]
   exact r2 _ (by omega)
 have e:weightSum w g (m+1+l)=weightSum w q m+weightSum w r l:=by
  unfold weightSum
  rw[show m+1+l+1=(m+1)+(l+1) by ring,Finset.sum_range_add]
  congr 1
  ·refine Finset.sum_congr rfl fun k hk=>?_
   simp only[hg];rw[if_pos (by have:=Finset.mem_range.1 hk;omega)]
  ·refine Finset.sum_congr rfl fun k _=>?_
   simp only[hg];rw[if_neg (by omega),show m+1+k-(m+1)=k by omega]
 have:=L114 hw gv
 rw[g0,g1,e] at this
 rw[q3,r3];exact this
def near_passS {w:Field} (hw:∀z,0≤w z) {L:ℝ} (hL:0 < L) {p:ℤ→ Site} (hp:directed p)
  {j:ℤ} {n:ℕ} (hn:nearSegment w L p j n):
  passS w (p j) (p (j+n))≤weightSum w (part p j) n+4*√(((n:ℝ)+1)/L):=by
 have hv:valid (part p j) n:=fun i _=>by
  have:=hp (j+i);simp only[part];push_cast;rwa [←add_assoc]
 have hle:p j≤p (j+n):=by simpa [part] using valid_mono hv n le_rfl
 have hlen:∀m:ℕ,((p (j+m)).1-(p j).1)+((p (j+m)).2-(p j).2)=m:=by
  intro m
  induction m with
  | zero=>simp
  | succ m ih=>
   have:=hp (j+m)
   push_cast;rw[←add_assoc]
   rcases this with e | e<;>rw[e]<;>simp only[Prod.fst_add,Prod.snd_add]<;>omega
 obtain ⟨h1,h2⟩:=Prod.le_def.1 hle
 obtain ⟨q,q0,q1,q2,q3⟩:=L30 hw hle
 have e:((p (j+n)).1-(p j).1).toNat+((p (j+n)).2-(p j).2).toNat=n:=by
  have:=hlen n;omega
 rw[e] at q1 q2 q3
 have h:=hn q q0 q1 q2
 rw[q3]
 have h3:(max (weightSum w q n-weightSum w (part p j) n) 0)^2≤(4*√(((n:ℝ)+1)/L))^2:=by
  rw[mul_pow,ZL (by positivity),←mul_div_assoc,ZBx hL]
  linarith
 have h4:=(ZV (le_max_right _ _) (by positivity) (by norm_num:2≠0)).1 h3
 linarith [(le_max_left _ _).trans h4]
def L172 (w:Field) (p:ℤ→ Site) (j:ℤ) (m l:ℕ):
  weightSum w (part p j) (m+1+l)=weightSum w (part p j) m+weightSum w (part p (j+m+1)) l:=by
 unfold weightSum
 rw[show m+1+l+1=(m+1)+(l+1) by ring,Finset.sum_range_add]
 congr 1
 refine Finset.sum_congr rfl fun k _=>?_
 simp only[part];congr 2;push_cast;ring
def part_le {w:Field} (hw:∀z,0≤w z) {p:ℤ→ Site} (hp:directed p) (j:ℤ) (n:ℕ):
  weightSum w (part p j) n≤passS w (p j) (p (j+n)):=by
 have hv:valid (part p j) n:=fun i _=>by
  have:=hp (j+i);simp only[part];push_cast;rwa [←add_assoc]
 simpa [part] using L114 hw hv
def step_add {x y:Site} (h:Step x y) (d:Site):Step (x+d) (y+d):=by
 rcases h with h | h
 ·left;rw[h];abel
 ·right;rw[h];abel
def two_piece {w:Field} (hw:∀z,0≤w z) {L:ℝ} (hL:0 < L) {p:ℤ→ Site} (hp:directed p)
  {s:ℤ} {m1 m2:ℕ} (hn:nearSegment w L p s (m1+1+m2)) {A B C D:Site} (hA:p s=A)
  (hB:p (s+m1)=B) (hC:p (s+m1+1)=C) (hD:p (s+m1+1+m2)=D) (d:Site)
  (h1:A≤B+d) (h2:C+d≤D):
  passS w A (B+d)+passS w (C+d) D≤passS w A B+passS w C D+4*√(((m1+1+m2:ℕ):ℝ)+1)/√L:=by
 have hs:Step B C:=by rw[←hB,←hC];exact hp _
 have e1:=passS_super hw h1 (step_add hs d) h2
 have e2:=near_passS hw hL hp hn
 have e3:=part_le hw hp s m1
 have e4:=part_le hw hp (s+m1+1) m2
 rw[L172,show s+((m1+1+m2:ℕ):ℤ)=s+m1+1+m2 by push_cast;ring,hA,hD,
  Real.sqrt_div (by positivity)] at e2
 rw[hA,hB] at e3
 rw[hC,hD] at e4
 rw[mul_div_assoc]
 linarith
def three_piece {w:Field} (hw:∀z,0≤w z) {L:ℝ} (hL:0 < L) {p:ℤ→ Site} (hp:directed p)
  {s:ℤ} {m1 m2 m3:ℕ} (hn:nearSegment w L p s (m1+1+(m2+1+m3))) {A B C D E F:Site}
  (hA:p s=A) (hB:p (s+m1)=B) (hC:p (s+m1+1)=C) (hD:p (s+m1+1+m2)=D)
  (hE:p (s+m1+1+m2+1)=E) (hF:p (s+m1+1+m2+1+m3)=F) (d:Site)
  (h1:A≤B+d) (h2:E+d≤F):
  passS w A (B+d)+passS w (C+d) (D+d)+passS w (E+d) F≤
   passS w A B+passS w C D+passS w E F+4*√(((m1+1+(m2+1+m3):ℕ):ℝ)+1)/√L:=by
 have hs:Step B C:=by rw[←hB,←hC];exact hp _
 have hs':Step D E:=by rw[←hD,←hE];exact hp _
 have hCD:C≤D:=by
  have hv:valid (part p (s+m1+1)) m2:=fun i _=>by
   have:=hp (s+m1+1+i);simp only[part];push_cast;rwa [←add_assoc]
  have:=valid_mono hv m2 le_rfl
  simpa [part,hC,hD] using this
 have step_le:∀{x y:Site},Step x y→ x≤y:=by
  rintro x y (h | h)<;>rw[h,Prod.le_def]<;>simp
 have hCD':C+d≤D+d:=add_le_add_left hCD d
 have e1:=passS_super hw h1 (step_add hs d) hCD'
 have e1':=passS_super hw ((h1.trans (step_le (step_add hs d))).trans hCD') (step_add hs' d) h2
 have e2:=near_passS hw hL hp hn
 have e3:=part_le hw hp s m1
 have e4:=part_le hw hp (s+m1+1) m2
 have e5:=part_le hw hp (s+m1+1+m2+1) m3
 rw[L172,L172,
  show s+((m1+1+(m2+1+m3):ℕ):ℤ)=s+m1+1+m2+1+m3 by push_cast;ring,hA,hF,
  Real.sqrt_div (by positivity)] at e2
 rw[hA,hB] at e3
 rw[hC,hD] at e4
 rw[hE,hF] at e5
 rw[mul_div_assoc]
 linarith
def L113 {w:Field} (hw:∀z,0≤w z) {u v:Site} (h:u≤v):
  passS w u v≤passS (fun z=>w (-z)) (-v) (-u):=by
 obtain ⟨q,q0,q1,q2,q3⟩:=L30 hw h
 generalize (v.1-u.1).toNat+(v.2-u.2).toNat=n at*
 have hv:valid (fun k=>-q (n-k)) n:=by
  intro k hk
  have e:=q2 (n-(k+1)) (by omega)
  rw[show n-(k+1)+1=n-k by omega] at e
  rcases e with e | e
  ·left;simp only[e];abel
  ·right;simp only[e];abel
 have:=L114 (w:=fun z=>w (-z)) (fun z=>hw _) hv
 simp only[Nat.sub_zero,Nat.sub_self,q0,q1] at this
 rw[q3]
 refine ZU (le_of_eq ?_) this
 unfold weightSum
 rw[←Finset.sum_range_reflect]
 refine Finset.sum_congr rfl fun k _=>?_
 rw[show n+1-1-k=n-k by omega]
 simp only[neg_neg]
def passS_rev {w:Field} (hw:∀z,0≤w z) {u v:Site} (h:u≤v):
  passS w u v=passS (fun z=>w (-z)) (-v) (-u):=by
 refine le_antisymm (L113 hw h) ?_
 have:=L113 (w:=fun z=>w (-z)) (fun z=>hw _) (neg_le_neg h)
 simpa using this
def passS_left (w:Field) (v:Site) (X N:ℕ):
  passS w (v.1-X+1,v.2-N+1) v=pot 0 0 (fun j i=>view (-1) v w (j,i)) X N:=by
 unfold passS view
 rw[show (v.1-(v.1-(X:ℤ)+1)+1).toNat=X by omega,show (v.2-(v.2-(N:ℤ)+1)+1).toNat=N by omega]
 congr 1
 funext j i
 congr 2<;>ring
def passS_right {w:Field} (hw:∀z,0≤w z) (u:Site) {X N:ℕ} (hX:1≤X) (hN:1≤N):
  passS w u (u.1+X-1,u.2+N-1)=pot 0 0 (fun j i=>view 1 u w (j,i)) X N:=by
 rw[passS_rev hw (Prod.le_def.2 ⟨by simp only[];omega,by simp only[];omega⟩)]
 unfold passS view
 simp only[Prod.fst_neg,Prod.snd_neg]
 rw[show (-u.1 - -(u.1+(X:ℤ)-1)+1).toNat=X by omega,show (-u.2 - -(u.2+(N:ℤ)-1)+1).toNat=N by omega]
 congr 1
 funext j i
 congr 1
 ext<;>simp only[Prod.fst_neg,Prod.snd_neg]<;>ring
def Good (κ:ℝ) (n:ℕ):Set Field:=
 {w | (∀z,0≤w z)∧∀v:Site,|v.1|≤2*n→|v.2|≤2*n→
  (∀X N:ℕ,1≤X→ X≤n→1≤N→ N≤n→
   |passS w (v.1-X+1,v.2-N+1) v-gf X N|≤(n:ℝ)^κ*sg X N)∧
  (∀X X1 N:ℕ,1≤N→ N≤2*X→ X≤X1→ X1≤n→(X1:ℝ)-X≤(sg X N)^2→
   |passS w (v.1-X1+1,v.2-N+1) v-passS w (v.1-X+1,v.2-N+1) v-((X1:ℝ)-X)*(1+√((N:ℝ)/X))|≤
    (n:ℝ)^κ*(√((X1:ℝ)-X)+((X1:ℝ)-X)/sg X N+1))∧
  (∀X X1 N:ℕ,1≤N→ N≤2*X→ X≤X1→ X1≤n→(X1:ℝ)-X≤(sg X N)^2→
   |passS w v (v.1+X1-1,v.2+N-1)-passS w v (v.1+X-1,v.2+N-1)-((X1:ℝ)-X)*(1+√((N:ℝ)/X))|≤
    (n:ℝ)^κ*(√((X1:ℝ)-X)+((X1:ℝ)-X)/sg X N+1))}
def good_event (hc:Conc) (ht:Cont') {κ:ℝ} (hκ:0 < κ):
  ∃n0:ℕ,∀n:ℕ,n0≤n→ staticLaw (Good κ n)ᶜ≤ZG ((n:ℝ)^(-(1:ℝ))):=by
 haveI hP:ZN (ZB 1):=ZA one_pos
 obtain ⟨n1,h1⟩:=box_union _ (hc κ hκ) 2
 obtain ⟨n2,h2⟩:=box_union _ (ht κ hκ) 2
 refine ⟨max (max n1 n2) 2,fun n hn=>?_⟩
 have g1:=h1 n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
 have g2:=h2 n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
 have g3:(2:ℝ)≤n:=by exact_mod_cast (le_max_right _ _).trans hn
 have hnull:staticLaw {w:Field | ¬ ∀z,0≤w z}=0:=by
  have:∀ᵐ w ∂staticLaw,∀z,0≤w z:=by
   rw[ae_all_iff]
   intro z
   have hm:ZE (fun w:Field=>w z) staticLaw (ZB 1):=
    measurePreserving_eval_infinitePi _ z
   exact hm.quasiMeasurePreserving.ae (L34 1)
  exact ae_iff.1 this
 refine ZU (measure_mono (t:={w:Field | ¬ ∀z,0≤w z}∪(_∪_)) ?_)
  ((measure_union_le _ _).trans (ZY hnull.le ((measure_union_le _ _).trans (ZY g1 g2)))) |>.trans ?_
 ·intro w hw
  by_contra hcon
  simp only[mem_union,not_or] at hcon
  obtain ⟨b1,b2,b3⟩:=hcon
  have hw0:∀z,0≤w z:=by
   by_contra h;exact b1 h
  refine hw ⟨hw0,fun v hv1 hv2=>⟨fun X N p1 p2 p3 p4=>?_,fun X X1 N p1 p2 p3 p4 p5=>?_,
   fun X X1 N p1 p2 p3 p4 p5=>?_⟩⟩
  ·by_contra h
   refine b2 ⟨v,hv1,hv2,Or.inl ⟨X,N,p1,p2,p3,p4,?_⟩⟩
   rw[passS_left] at h;exact not_le.1 h
  ·by_contra h
   refine b3 ⟨v,hv1,hv2,Or.inl ⟨X,X1,N,p1,p2,p3,p4,p5,?_⟩⟩
   rw[passS_left,passS_left] at h;exact not_le.1 h
  ·by_contra h
   refine b3 ⟨v,hv1,hv2,Or.inr ⟨X,X1,N,p1,p2,p3,p4,p5,?_⟩⟩
   rw[passS_right hw0 v (by omega) p1,passS_right hw0 v (by omega) p1] at h;exact not_le.1 h
 ·rw[zero_add,←ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ZK ?_
  have e:(n:ℝ)^(-(1:ℝ))=n*(n:ℝ)^(-((2:ℕ):ℝ)):=by
   nth_rewrite 2 [←Real.rpow_one (n:ℝ)]
   rw[←Real.rpow_add (by linarith)];congr 1;norm_num
  rw[e]
  nlinarith [Real.rpow_nonneg (by linarith:(0:ℝ)≤n) (-((2:ℕ):ℝ))]
def Paths2:Prop:=∃C:ℕ,0 < C∧∀ε:ℝ,0 < ε→ε < 1/10→∃(J0:ℕ) (κ0:ℝ),0 < κ0∧
 ∀κ:ℝ,0 < κ→κ < κ0→∃k0:ℕ,∀k:ℕ,k0≤k→
 ∃(n m:ℕ) (x:ℝ) (J T:ℕ→ℕ) (l:ℕ→ℕ→ℕ) (b:ℕ→ℕ→ℕ→ Blk),
  2^k≤n∧n≤2^(3*k)∧((2:ℝ)^k)^(3-4*ε)≤n∧1≤x∧x^3≤((2:ℝ)^k)^ε∧n*x^6≤((2:ℝ)^k)^3∧
  (∀w∈Good (κ/C) n,∀p:ℤ→ Site,center 0 p→(∀j m,nearSegment w ((2:ℝ)^k) p j m)→
   (p m).2-(p (-m)).2≤(p m).1-(p (-m)).1→∃i < 3*k+1,∃t < T i,∀j < l i t,w∈(b i t j).ev)∧
  ∀i < 3*k+1,0 < T i→ J i≤J0∧(T i:ℝ)≤((n:ℝ)^(C*κ))^J0*x^C*x^(J i)∧
   n≤(2:ℝ)^i*x^(3*J i+C)∧(2:ℝ)^i*x^(3*J i)≤n∧
   ∀t < T i,l i t≤J0∧(∀j < l i t,(b i t j).ok κ n)∧
    (∀i' < l i t,∀j < i',Disjoint (b i t j).rows (b i t i').rows)∧
    ∏ j∈ZH (l i t),(b i t j).val n≤((n:ℝ)^(C*κ))^J0*
     ((1/2^i+1/2^k)*∏ j∈ZH (J i),((x^2)⁻¹+x^(j+1)/2^k))
def L55 (hc:Conc) (ht:Cont') (h:Paths2):Geometry:=by
 obtain ⟨C,hC,h⟩:=h
 refine ⟨C,hC,fun ε hε hε1=>?_⟩
 obtain ⟨J0,κ0,hκ0,h⟩:=h ε hε hε1
 refine ⟨J0,κ0,hκ0,fun κ hκ hκ1=>?_⟩
 obtain ⟨k0,h⟩:=h κ hκ hκ1
 obtain ⟨n0,hg⟩:=good_event hc ht (κ:=κ/C) (by positivity)
 refine ⟨max k0 n0,fun k hk=>?_⟩
 obtain ⟨n,m,x,J,T,l,b,a1,a2,a3,a4,a5,a6,a8,a9⟩:=h k ((le_max_left _ _).trans hk)
 have hn:n0≤n:=((le_max_right _ _).trans hk).trans ((Nat.lt_two_pow_self).le.trans a1)
 refine ⟨n,m,x,J,T,l,b,(Good (κ/C) n)ᶜ,a1,a2,a3,a4,a5,a6,?_,?_,a9⟩
 ·refine (hg n hn).trans (ZK ?_)
  have:((2:ℝ)^k)≤n:=by exact_mod_cast a1
  exact Real.rpow_le_rpow_of_nonpos (by positivity) this (by norm_num)
 ·rintro w ⟨p,p1,p3,p4⟩
  by_cases hw:w∈Good (κ/C) n
  ·right
   obtain ⟨i,hi,t,ht',hj⟩:=a8 w hw p p1 p3 p4
   simp only[mem_iUnion,mem_iInter,Finset.mem_sigma,Finset.mem_range]
   exact ⟨⟨i,t⟩,⟨hi,ht'⟩,hj⟩
  ·exact Or.inl hw
def L7 (hc:Conc) (ht:Cont') (h1:OneScale') (hp:Paths2):L3:=
 L6 h1 (L55 hc ht hp)
def gf_split (X1 X2 N1 N2:ℕ):
  gf (X1+X2) (N1+N2)-gf X1 N1-gf X2 N2=
   2*(√(((X1:ℝ)+X2)*((N1:ℝ)+N2))-√((X1:ℝ)*N1)-√((X2:ℝ)*N2)):=by
 unfold gf
 have h:∀a b:ℝ,0≤a→0≤b→(√a+√b)^2=a+b+2*√(a*b):=by
  intro a b ha hb
  rw[Real.sqrt_mul ha]
  nlinarith [ZL ha,ZL hb]
 rw[h _ _ (ZJ _) (ZJ _),h _ _ (ZJ _) (ZJ _),
  h _ _ (ZJ _) (ZJ _)]
 push_cast;ring
def gf_gap {X1 X2 N1 N2:ℕ} (h1:1≤X1) (h2:1≤X2) (h3:1≤N1) (h4:1≤N2):
  ((X1:ℝ)*N2-X2*N1)^2/(4*(((X1:ℝ)+X2)*((N1:ℝ)+N2))*√(((X1:ℝ)+X2)*((N1:ℝ)+N2)))≤
   gf (X1+X2) (N1+N2)-gf X1 N1-gf X2 N2:=by
 rw[gf_split]
 have a1:(1:ℝ)≤X1:=by exact_mod_cast h1
 have a2:(1:ℝ)≤X2:=by exact_mod_cast h2
 have a3:(1:ℝ)≤N1:=by exact_mod_cast h3
 have a4:(1:ℝ)≤N2:=by exact_mod_cast h4
 generalize (X1:ℝ)=a at*
 generalize (X2:ℝ)=b at*
 generalize (N1:ℝ)=c at*
 generalize (N2:ℝ)=d at*
 have p1:0 < a:=by linarith
 have p2:0 < b:=by linarith
 have p3:0 < c:=by linarith
 have p4:0 < d:=by linarith
 set S:=(a+b)*(c+d) with hS
 have hS0:0 < S:=by positivity
 set s:=√S with hs
 set u:=√(a*c) with hu
 set v:=√(b*d) with hv
 have es:s^2=S:=ZL hS0.le
 have eu:u^2=a*c:=ZL (by positivity)
 have ev:v^2=b*d:=ZL (by positivity)
 have hs0:0 < s:=Real.sqrt_pos.2 hS0
 have hu0:0 < u:=Real.sqrt_pos.2 (by positivity)
 have hv0:0 < v:=Real.sqrt_pos.2 (by positivity)
 set m:=a*d+b*c with hm
 have hm0:0 < m:=by positivity
 have huv:(2*u*v)^2=4*(a*c)*(b*d):=by rw[mul_pow,mul_pow,eu,ev];ring
 have e1:(m-2*u*v)*(m+2*u*v)=(a*d-b*c)^2:=by
  have:(m-2*u*v)*(m+2*u*v)=m^2-(2*u*v)^2:=by ring
  rw[this,huv,hm];ring
 have e2:(s-u-v)*(s+u+v)=m-2*u*v:=by
  have:(s-u-v)*(s+u+v)=s^2-u^2-v^2-2*u*v:=by ring
  rw[this,es,eu,ev,hS,hm];ring
 have e3:2*u*v≤ m:=by
  have:=abs_le_of_sq_le_sq (a:=2*u*v) (b:=m) (by rw[huv,hm];nlinarith [sq_nonneg (a*d-b*c)]) hm0.le
  exact (abs_le.1 this).2
 have e4:u+v≤ s:=by nlinarith [mul_pos hu0 hv0]
 have e5:m≤S:=by rw[hS,hm];nlinarith [mul_pos p1 p3,mul_pos p2 p4]
 rw[ZX (by positivity),←e1,←e2]
 have t1:0≤ s-u-v:=by linarith
 have t2:m+2*u*v≤2*S:=by linarith
 have t3:s+u+v≤2*s:=by linarith
 calc
  (s-u-v)*(s+u+v)*(m+2*u*v)≤(s-u-v)*(2*s)*(2*S):=by gcongr
  _≤2*(s-u-v)*(4*S*s):=by nlinarith [ZW t1 (mul_pos hS0 hs0).le]
def good_conc {κ:ℝ} {n:ℕ} {w:Field} (hw:w∈Good κ n) {C D:Site} {X N:ℕ}
  (hX:D.1=C.1+X-1) (hN:D.2=C.2+N-1) (h1:|D.1|≤2*n) (h2:|D.2|≤2*n)
  (hX1:1≤X) (hXn:X≤n) (hN1:1≤N) (hNn:N≤n):
  |passS w C D-gf X N|≤(n:ℝ)^κ*sg X N:=by
 have:=(hw.2 D h1 h2).1 X N hX1 hXn hN1 hNn
 rwa [show ((D.1-X+1,D.2-N+1):Site)=C by ext<;>simp only[]<;>omega] at this
def mid_shift {κ:ℝ} {n:ℕ} {w:Field} (hw:w∈Good κ n) {C D:Site} {X N:ℕ} (d:Site)
  (hX:D.1=C.1+X-1) (hN:D.2=C.2+N-1) (h1:|D.1|≤2*n) (h2:|D.2|≤2*n)
  (h1':|(D+d).1|≤2*n) (h2':|(D+d).2|≤2*n)
  (hX1:1≤X) (hXn:X≤n) (hN1:1≤N) (hNn:N≤n):
  passS w C D≤passS w (C+d) (D+d)+2*((n:ℝ)^κ*sg X N):=by
 have a1:=abs_le.1 (good_conc hw hX hN h1 h2 hX1 hXn hN1 hNn)
 have a2:=abs_le.1 (good_conc hw (C:=C+d) (D:=D+d) (by simp only[Prod.fst_add];omega)
  (by simp only[Prod.snd_add];omega) h1' h2' hX1 hXn hN1 hNn)
 linarith [a1.1,a1.2,a2.1,a2.2]
def scale_ineq {κ:ℝ} {n:ℕ} {w:Field} (hw:w∈Good κ n) {L:ℝ} (hL:0 < L) {p:ℤ→ Site}
  (hp:directed p) {s:ℤ} {m1 m2 m3:ℕ} (hn:nearSegment w L p s (m1+1+(m2+1+m3)))
  {lo hi e e' u u':ℤ} {N N' X M Y:ℕ}
  (hA:p s=(e',lo-N'+1)) (hB:p (s+m1)=(u',lo)) (hC:p (s+m1+1)=(u',lo+1))
  (hD:p (s+m1+1+m2)=(u,hi-1)) (hE:p (s+m1+1+m2+1)=(u,hi))
  (hF:p (s+m1+1+m2+1+m3)=(e,hi+N-1))  (hN:1≤N) (hN':1≤N')
  (hX:u=u'+X-1) (hM:hi=lo+1+M) (hX1:1≤X) (hXn:X≤n) (hM1:1≤M) (hMn:M≤n)
  (hu:|u|+Y≤2*n) (hhi:|hi-1|≤2*n) (h1:e'+Y≤u') (h2:u+Y≤e):
  ∀y:ℤ,|y|≤Y→
   passS w (e',lo-N'+1) (u'+y,lo)+passS w (u+y,hi) (e,hi+N-1)≤
    passS w (e',lo-N'+1) (u',lo)+passS w (u,hi) (e,hi+N-1)+
    (2*((n:ℝ)^κ*sg X M)+4*√(((m1+1+(m2+1+m3):ℕ):ℝ)+1)/√L):=by
 intro y hy
 obtain ⟨y1,y2⟩:=abs_le.1 hy
 have t:=three_piece hw.1 hL hp hn hA hB hC hD hE hF ((y,0):Site)
  (Prod.le_def.2 ⟨by simp only[Prod.fst_add];omega,by simp only[Prod.snd_add];omega⟩)
  (Prod.le_def.2 ⟨by simp only[Prod.fst_add];omega,by simp only[Prod.snd_add];omega⟩)
 have g:=mid_shift hw (C:=(u',lo+1)) (D:=(u,hi-1)) (X:=X) (N:=M) ((y,0):Site)
  (by simp only[];omega) (by simp only[];omega)
  (by simp only[];have:=abs_nonneg y;omega) hhi
  (by simp only[Prod.fst_add];have:=abs_add_le u y;omega)
  (by simpa using hhi) hX1 hXn hM1 hMn
 simp only[Prod.mk_add_mk,add_zero] at t g
 linarith
def L10 {w:Field} {lo hi e e' u u' ub ub' eb eb':ℤ} {N N' Y:ℕ} {a r σ σ':ℝ}
  (he:eb≤e∧e≤eb+Y∧eb'≤e'∧e'≤eb'+Y)
  (hF:∀y:ℤ,|y|≤Y→
   passS w (e',lo-N'+1) (u'+y,lo)+passS w (u+y,hi) (e,hi+N-1)≤
    passS w (e',lo-N'+1) (u',lo)+passS w (u,hi) (e,hi+N-1)+a)
  (hr:∀y:ℤ,|y|≤Y→
   |passS w (ub+y,hi) (e,hi+N-1)-passS w (u+y,hi) (e,hi+N-1)-σ|≤r)
  (hr':∀y:ℤ,|y|≤Y→
   |passS w (e',lo-N'+1) (ub'+y,lo)-passS w (e',lo-N'+1) (u'+y,lo)-σ'|≤r):
  w∈blockEvent2 lo hi N N' ub ub' eb eb' Y (a+4*r):=by
 refine ⟨e,e',he.1,he.2.1,he.2.2.1,he.2.2.2,fun y hy=>?_⟩
 have h0:|(0:ℤ)|≤Y:=by simp
 have a1:=abs_le.1 (hr y hy)
 have a2:=abs_le.1 (hr' y hy)
 have a3:=abs_le.1 (hr 0 h0)
 have a4:=abs_le.1 (hr' 0 h0)
 rw[add_zero,add_zero] at a3 a4
 linarith [hF y hy,a1.1,a1.2,a2.1,a2.2,a3.1,a3.2,a4.1,a4.2]
def gap_le {κ:ℝ} {n:ℕ} {w:Field} (hw:w∈Good κ n) {L:ℝ} (hL:0 < L) {p:ℤ→ Site}
  (hp:directed p) {s:ℤ} {m1 m2:ℕ} (hn:nearSegment w L p s (m1+1+m2))
  {A B C D:Site} (hA:p s=A) (hB:p (s+m1)=B) (hC:p (s+m1+1)=C)
  (hD:p (s+m1+1+m2)=D) (hBC:C=B+(0,1)) {X1 X2 N1 N2:ℕ}
  (hx1:B.1=A.1+X1-1) (hy1:B.2=A.2+N1-1) (hx2:D.1=C.1+X2-1) (hy2:D.2=C.2+N2-1)
  (b1:|B.1|≤2*n) (b2:|B.2|≤2*n) (d1:|D.1|≤2*n) (d2:|D.2|≤2*n)
  (x1:1≤X1) (x2:1≤X2) (y1:1≤N1) (y2:1≤N2) (hX:X1+X2-1≤n) (hN:N1+N2≤n):
  gf (X1+X2-1) (N1+N2)-gf X1 N1-gf X2 N2≤
   (n:ℝ)^κ*(sg (X1+X2-1) (N1+N2)+sg X1 N1+sg X2 N2)+4*√(((m1+1+m2:ℕ):ℝ)+1)/√L:=by
 have c1:=congrArg Prod.fst hBC
 have c2:=congrArg Prod.snd hBC
 simp only[Prod.fst_add,Prod.snd_add] at c1 c2
 have e2:=near_passS hw.1 hL hp hn
 have e3:=part_le hw.1 hp s m1
 have e4:=part_le hw.1 hp (s+m1+1) m2
 rw[L172,show s+((m1+1+m2:ℕ):ℤ)=s+m1+1+m2 by push_cast;ring,hA,hD,
  Real.sqrt_div (by positivity)] at e2
 rw[hA,hB] at e3
 rw[hC,hD] at e4
 have g1:=abs_le.1 (good_conc hw hx1 hy1 b1 b2 x1 (by omega) y1 (by omega))
 have g2:=abs_le.1 (good_conc hw hx2 hy2 d1 d2 x2 (by omega) y2 (by omega))
 have g3:=abs_le.1 (good_conc hw (C:=A) (D:=D) (X:=X1+X2-1) (N:=N1+N2) (by omega) (by omega)
  d1 d2 (by omega) hX (by omega) hN)
 rw[mul_div_assoc,mul_add,mul_add]
 linarith [g1.1,g1.2,g2.1,g2.2,g3.1,g3.2]
def L164 {p:ℤ→ Site} (h:center 0 p):
  ∃s:ℤ,(s=-1∨s=0)∧p s=(0,s)∧p (s+1)=(0,s+1):=by
 obtain ⟨h0,h1,h2⟩:=h
 have e1:=congrArg Prod.fst h1
 have e2:=congrArg Prod.snd h1
 simp only[Prod.fst_sub,Prod.snd_sub] at e1 e2
 rcases h2 0 with e | e
 ·refine ⟨-1,Or.inl rfl,?_,by rw[show (-1:ℤ)+1=0 by norm_num,h0];rfl⟩
  rw[zero_add] at e
  rw[e,h0] at e1 e2
  simp at e1 e2
  ext<;>simp only[]<;>omega
 ·exact ⟨0,Or.inr rfl,by rw[h0];rfl,by rw[e,h0];simp⟩
def gf_secant {X d N:ℕ} (hX:1≤X):
  (d:ℝ)*(1+√((N:ℝ)/((X:ℝ)+d)))≤gf (X+d) N-gf X N∧
   gf (X+d) N-gf X N≤(d:ℝ)*(1+√((N:ℝ)/X)):=by
 have hx:(1:ℝ)≤X:=by exact_mod_cast hX
 have hd:(0:ℝ)≤d:=ZJ d
 have hN:(0:ℝ)≤N:=ZJ N
 unfold gf
 push_cast
 generalize (X:ℝ)=a at*
 generalize (d:ℝ)=d at*
 generalize (N:ℝ)=c at*
 have ha0:0 < √a:=Real.sqrt_pos.2 (by linarith)
 have hb0:0 < √(a+d):=Real.sqrt_pos.2 (by linarith)
 have hab:√a≤√(a+d):=Real.sqrt_le_sqrt (by linarith)
 have ea:=ZL (by linarith:0≤a)
 have eb:=ZL (by linarith:0≤a+d)
 have hc0:=ZAx c
 have e:(√(a+d)+√c)^2-(√a+√c)^2=d+2*√c*(√(a+d)-√a):=by nlinarith
 have ed:d=(√(a+d)-√a)*(√(a+d)+√a):=by nlinarith
 rw[e,Real.sqrt_div hN,Real.sqrt_div hN,mul_add,mul_add,mul_one]
 constructor
 ·have:d*(√c/√(a+d))≤2*√c*(√(a+d)-√a):=by
   rw[←mul_div_assoc,ZX hb0]
   nth_rewrite 1 [ed]
   nlinarith [ZW hc0 (ZW (sub_nonneg.2 hab) (sub_nonneg.2 hab))]
  linarith
 ·have:2*√c*(√(a+d)-√a)≤d*(√c/√a):=by
   rw[←mul_div_assoc,ZBx ha0]
   nth_rewrite 2 [ed]
   nlinarith [ZW hc0 (ZW (sub_nonneg.2 hab) (sub_nonneg.2 hab))]
  linarith
def descent' (q:ℕ→ℝ) (R r0:ℕ) {B:ℝ} (hB:0≤B) (hq:0≤q R) (h0:1≤r0)
  (hr0:64*B≤(r0:ℝ)^(1/3:ℝ))
  (h:∀ρ M:ℕ,r0≤ρ→2*ρ≤M→ M≤4*ρ→ M≤R→3*q R/4≤q M→
   |q ρ-q M|≤B*q M/(M:ℝ)^(1/3:ℝ)):
  ∀ρ:ℕ,r0≤ρ→2*ρ≤R→|q ρ-q R|≤16*B*q R/(ρ:ℝ)^(1/3:ℝ):=by
 classical
 have key:∀m ρ:ℕ,R-ρ=m→ r0≤ρ→2*ρ≤R→|q ρ-q R|≤16*B*q R/(ρ:ℝ)^(1/3:ℝ):=by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih=>
   intro ρ hm h1 h2
   have hρ:(1:ℝ)≤ρ:=by exact_mod_cast h0.trans h1
   have hc0:0 < (ρ:ℝ)^(1/3:ℝ):=by positivity
   have hh:0≤B*q R:=ZW hB hq
   by_cases h4:R≤4*ρ
   ·refine (h ρ R h1 h2 h4 le_rfl (by linarith)).trans ?_
    have:(ρ:ℝ)^(1/3:ℝ)≤(R:ℝ)^(1/3:ℝ):=Real.rpow_le_rpow (by linarith)
     (by exact_mod_cast (by omega:ρ≤R)) (by norm_num)
    calc
     B*q R/(R:ℝ)^(1/3:ℝ)≤B*q R/(ρ:ℝ)^(1/3:ℝ):=by gcongr
     _≤_:=by gcongr;linarith
   ·have i1:=ih (R-2*ρ) (by omega) (2*ρ) rfl (by omega) (by omega)
    have hc2:(5/4:ℝ)*(ρ:ℝ)^(1/3:ℝ)≤((2*ρ:ℕ):ℝ)^(1/3:ℝ):=by
     push_cast
     rw[Real.mul_rpow (by norm_num) (by linarith)]
     gcongr
     rw[show (5/4:ℝ)=((5/4:ℝ)^3)^(1/3:ℝ) by
      rw[←ZT,←Real.rpow_mul (by norm_num)];norm_num]
     exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hBc:64*B≤((2*ρ:ℕ):ℝ)^(1/3:ℝ):=hr0.trans (Real.rpow_le_rpow (by positivity)
     (by exact_mod_cast (by omega:r0≤2*ρ)) (by norm_num))
    set c:=(ρ:ℝ)^(1/3:ℝ) with hc
    set c2:=((2*ρ:ℕ):ℝ)^(1/3:ℝ) with hc2'
    have hc3:0 < c2:=by linarith
    have i3:16*B*q R/c2≤q R/4:=by
     rw[ZX hc3];nlinarith
    have i6:=abs_le.1 i1
    have i2:=h ρ (2*ρ) h1 le_rfl (by omega) (by omega) (by linarith [i6.1])
    have i4:q (2*ρ)≤2*q R:=by linarith [i6.2]
    have i5:B*q (2*ρ)/c2≤2*(B*q R)/c2:=by
     gcongr ?_/c2;nlinarith
    calc
     |q ρ-q R|≤|q ρ-q (2*ρ)|+|q (2*ρ)-q R|:=abs_sub_le _ _ _
     _≤2*(B*q R)/c2+16*B*q R/c2:=ZY (i2.trans i5) i1
     _=18*(B*q R)/c2:=by ring
     _≤18*(B*q R)/(5/4*c):=by gcongr
     _≤_:=by
       rw[ZDx (by positivity) hc0]
       nlinarith [ZW hh hc0.le]
 exact fun ρ h1 h2=>key _ ρ rfl h1 h2
def hop {x y ρ M S b:ℝ} (hρ:0 < ρ) (hM4:M≤4*ρ) (hM:1≤M) (hb:0 < b) (hbM:b^6=M)
  (hS:0≤S) (hy:1/2≤y/M) (h:(x*M-(y+1)*ρ)^2≤(S*y*b^4)^2):
  |x/ρ-y/M|≤(4*S+2)*(y/M)/M^(1/3:ℝ):=by
 have hM0:0 < M:=by linarith
 have hy0:0 < y:=by
  have:=(div_pos_iff.1 (by linarith:0 < y/M));rcases this with t | t<;>linarith [t.1,t.2]
 have hM3:M^(1/3:ℝ)=b^2:=by
  rw[←hbM,←ZT,←Real.rpow_mul hb.le,←ZT];norm_num
 have hb1:1≤b:=by
  by_contra hc
  have:b^6 < 1:=pow_lt_one₀ hb.le (not_le.1 hc) (by norm_num)
  linarith
 have h1:=abs_le_of_sq_le_sq h (by positivity)
 have e:x/ρ-y/M=((x*M-(y+1)*ρ)+ρ)/(ρ*M):=by field_simp;ring
 rw[e,abs_div,abs_of_pos (mul_pos hρ hM0),hM3,ZX (by positivity)]
 have h2:|x*M-(y+1)*ρ+ρ|≤S*y*b^4+ρ:=by
  refine (abs_add_le _ _).trans (ZY h1 (abs_of_pos hρ).le)
 have h3:M≤2*y:=by rw[ZBx hM0] at hy;linarith
 refine h2.trans ?_
 have e2:(4*S+2)*(y/M)/b^2*(ρ*M)=(4*S+2)*y*ρ/b^2:=by field_simp
 rw[e2,ZBx (by positivity)]
 have h4:S*y*b^4*b^2≤4*S*y*ρ:=by
  calc
   S*y*b^4*b^2=S*y*b^6:=by ring
   _≤S*y*(4*ρ):=by rw[hbM];gcongr
   _=_:=by ring
 have h5:b^2≤2*y:=by
  calc
   b^2≤b^6:=ZCx hb1 (by norm_num)
   _≤_:=by rw[hbM];exact h3
 nlinarith [ZC h5 hρ.le]
def sg_cube {X N:ℕ}:(sg X N)^3=(√(X:ℝ)+√(N:ℝ))^4/(√(X:ℝ)*√(N:ℝ)):=by
 unfold sg
 rw[←ZT,←Real.rpow_mul (by positivity)]
 norm_num
def sg_nonneg' (X N:ℕ):0≤ sg X N:=by unfold sg;positivity
def sg_crude {X1 N1:ℕ} {X:ℝ} (hX1:1≤X1) (hN1:1≤N1) (h1:(X1:ℝ)≤X) (h2:(N1:ℝ)≤2*X):
  sg X1 N1≤4*√X:=by
 have a1:(1:ℝ)≤X1:=by exact_mod_cast hX1
 have a2:(1:ℝ)≤N1:=by exact_mod_cast hN1
 refine (ZV (sg_nonneg' _ _) (by positivity) (by norm_num:3≠0)).1 ?_
 rw[sg_cube]
 have e1:1≤√(X1:ℝ):=Real.one_le_sqrt.2 a1
 have e2:1≤√(N1:ℝ):=Real.one_le_sqrt.2 a2
 have e3:√(X1:ℝ)≤√X:=Real.sqrt_le_sqrt h1
 have e4:√(N1:ℝ)≤3/2*√X:=by
  rw[Real.sqrt_le_left (by positivity),mul_pow,ZL (by linarith)];nlinarith
 generalize √(X1:ℝ)=a at*
 generalize √(N1:ℝ)=b at*
 generalize √X=A at*
 have hA:1≤A:=by linarith
 rw[ZX (by positivity)]
 have t1:(a+b)^4≤8*(a^4+b^4):=by nlinarith [sq_nonneg (a-b),sq_nonneg (a^2-b^2),sq_nonneg (a+b),ZW (sq_nonneg (a-b)) (sq_nonneg (a+b)),ZW (sq_nonneg (a-b)) (sq_nonneg (a-b))]
 have t2:a^3≤A^3:=by gcongr
 have t3:b^3≤(3/2*A)^3:=by gcongr
 have t4:a≤a*b:=by nlinarith
 have t5:b≤a*b:=by nlinarith
 have t6:a^4≤A^3*(a*b):=by
  calc
   a^4=a^3*a:=by ring
   _≤A^3*(a*b):=by gcongr
 have t7:b^4≤(3/2*A)^3*(a*b):=by
  calc
   b^4=b^3*b:=by ring
   _≤_:=by gcongr
 have t8:0≤A^3*(a*b):=by positivity
 nlinarith
def sg_fine {X1 N1:ℕ} {b:ℝ} (hX1:1≤X1) (hN1:1≤N1) (hb:0 < b) (h1:(N1:ℝ)≤16*X1)
  (h2:b^6≤4*N1):sg X1 N1≤18*√(X1:ℝ)/b:=by
 have a1:(1:ℝ)≤X1:=by exact_mod_cast hX1
 have a2:(1:ℝ)≤N1:=by exact_mod_cast hN1
 refine (ZV (sg_nonneg' _ _) (by positivity) (by norm_num:3≠0)).1 ?_
 rw[sg_cube]
 have e1:1≤√(X1:ℝ):=Real.one_le_sqrt.2 a1
 have e2:1≤√(N1:ℝ):=Real.one_le_sqrt.2 a2
 have e4:√(N1:ℝ)≤4*√(X1:ℝ):=by
  rw[Real.sqrt_le_left (by positivity),mul_pow,ZL (by linarith)];linarith
 have e5:b^3≤2*√(N1:ℝ):=by
  refine (ZV (by positivity) (by positivity) (by norm_num:2≠0)).1 ?_
  rw[mul_pow,ZL (by linarith)]
  calc
   (b^3)^2=b^6:=by ring
   _≤_:=by linarith
 generalize √(X1:ℝ)=a at*
 generalize √(N1:ℝ)=c at*
 rw[div_pow,ZDx (by positivity) (by positivity)]
 have t1:(a+c)^4≤(5*a)^4:=by gcongr;linarith
 calc
  (a+c)^4*b^3≤(5*a)^4*(2*c):=by gcongr
  _=1250*a^4*c:=by ring
  _≤5832*a^4*c:=by gcongr;norm_num
  _=_:=by ring
def path_len {p:ℤ→ Site} (hp:directed p) (j:ℤ) (m:ℕ):
  ((p (j+m)).1-(p j).1)+((p (j+m)).2-(p j).2)=m:=by
 induction m with
 | zero=>simp
 | succ m ih=>
  push_cast;rw[←add_assoc]
  rcases hp (j+m) with e | e<;>rw[e]<;>simp only[Prod.fst_add,Prod.snd_add]<;>omega
def sg_lower {X N:ℕ} {g:ℝ} (hX:1≤X) (hN:1≤N) (hg:0≤g) (h:g^6*N≤(X:ℝ)^3):g≤ sg X N:=by
 have a1:(0:ℝ) < X:=by exact_mod_cast hX
 have a2:(0:ℝ) < N:=by exact_mod_cast hN
 refine (ZV hg (sg_nonneg' _ _) (by norm_num:3≠0)).1 ?_
 rw[sg_cube]
 have ha:0 < √(X:ℝ):=Real.sqrt_pos.2 a1
 have hc:0 < √(N:ℝ):=Real.sqrt_pos.2 a2
 have ea:=ZL a1.le
 have ec:=ZL a2.le
 rw[ZBx (by positivity)]
 have h1:g^3*√(N:ℝ)≤√(X:ℝ)^3:=by
  refine (ZV (by positivity) (by positivity) (by norm_num:2≠0)).1 ?_
  calc
   (g^3*√(N:ℝ))^2=g^6*(√(N:ℝ))^2:=by ring
   _≤(X:ℝ)^3:=by rw[ec];exact h
   _=((√(X:ℝ))^2)^3:=by rw[ea]
   _=_:=by ring
 calc
  g^3*(√(X:ℝ)*√(N:ℝ))=√(X:ℝ)*(g^3*√(N:ℝ)):=by ring
  _≤√(X:ℝ)*√(X:ℝ)^3:=by gcongr
  _=√(X:ℝ)^4:=by ring
  _≤_:=by gcongr;linarith
def L153 {X X0 N Y:ℕ} (hX0:1≤X0) (hY:16*Y≤X0) (h1:X≤X0+Y) (h2:X0≤X+Y):
  |√((N:ℝ)/X)-√((N:ℝ)/X0)|≤√(N:ℝ)*Y/(X0*√(X0:ℝ)):=by
 have a0:(1:ℝ)≤X0:=by exact_mod_cast hX0
 have aY:16*(Y:ℝ)≤X0:=by exact_mod_cast hY
 have a1:(X:ℝ)≤X0+Y:=by exact_mod_cast h1
 have a2:(X0:ℝ)≤X+Y:=by exact_mod_cast h2
 have hY0:(0:ℝ)≤Y:=ZJ _
 have hN:(0:ℝ)≤N:=ZJ _
 have hXp:(0:ℝ) < X:=by linarith
 rw[Real.sqrt_div hN,Real.sqrt_div hN]
 have hb:0 < √(X0:ℝ):=Real.sqrt_pos.2 (by linarith)
 have ha:3/4*√(X0:ℝ)≤√(X:ℝ):=by
  refine (ZV (by positivity) (by positivity) (by norm_num:2≠0)).1 ?_
  rw[mul_pow,ZL hXp.le,ZL (by linarith)];linarith
 have eb:=ZL (by linarith:(0:ℝ)≤X0)
 have ea:=ZL hXp.le
 have hc:=ZAx (N:ℝ)
 have ha0:0 < √(X:ℝ):=by linarith
 have key:|√(X0:ℝ)-√(X:ℝ)| *√(X0:ℝ)≤3/4*Y:=by
  have h3:|√(X0:ℝ)-√(X:ℝ)| *(√(X0:ℝ)+√(X:ℝ))≤Y:=by
   rw[←abs_of_pos (by linarith:0 < √(X0:ℝ)+√(X:ℝ)),←abs_mul]
   rw[show (√(X0:ℝ)-√(X:ℝ))*(√(X0:ℝ)+√(X:ℝ))=X0-X by nlinarith,abs_le]
   constructor<;>linarith
  nlinarith [abs_nonneg (√(X0:ℝ)-√(X:ℝ))]
 have e:√(N:ℝ)/√(X:ℝ)-√(N:ℝ)/√(X0:ℝ)=√(N:ℝ)*(√(X0:ℝ)-√(X:ℝ))/(√(X:ℝ)*√(X0:ℝ)):=by
  field_simp
 rw[e,abs_div,abs_mul,abs_of_nonneg hc,abs_of_pos (mul_pos ha0 hb),ZDx (by positivity) (by positivity)]
 calc
  √(N:ℝ)*|√(X0:ℝ)-√(X:ℝ)| *(X0*√(X0:ℝ))=√(N:ℝ)*X0*( |√(X0:ℝ)-√(X:ℝ)| *√(X0:ℝ)):=by ring
  _≤√(N:ℝ)*X0*(3/4*Y):=by gcongr
  _=√(N:ℝ)*Y*(3/4*(√(X0:ℝ)*√(X0:ℝ))):=by rw[←sq,eb];ring
  _≤√(N:ℝ)*Y*(√(X:ℝ)*√(X0:ℝ)):=by
    apply ZC _ (by positivity)
    rw[←mul_assoc]
    exact ZD ha hb.le
def base_up {κ:ℝ} {n:ℕ} {w:Field} (hw:w∈Good κ n) {e hi u:ℤ} {N X0 δ Y:ℕ} {g:ℝ}
  (he:e=u+X0-1) (hN:1≤N) (hX0:1≤X0) (hY:16*Y≤X0) (hNX:2*N≤3*X0) (hXn:X0+Y+δ≤n)
  (h1:|e|≤2*n) (h2:|hi+N-1|≤2*n) (hg:0 < g) (hgX:g^6*N≤((X0:ℝ)/2)^3) (hδ:(δ:ℝ)≤g^2):
  ∀y:ℤ,|y|≤Y→
   |passS w (u-δ+y,hi) (e,hi+N-1)-passS w (u+y,hi) (e,hi+N-1)-(δ:ℝ)*(1+√((N:ℝ)/X0))|≤
    (n:ℝ)^κ*(√(δ:ℝ)+(δ:ℝ)/g+1)+(δ:ℝ)*(√(N:ℝ)*Y/(X0*√(X0:ℝ))):=by
 intro y hy
 obtain ⟨y1,y2⟩:=abs_le.1 hy
 obtain ⟨X,hX⟩:∃X:ℕ,(X:ℤ)=X0-y:=⟨(X0-y).toNat,by omega⟩
 have hXr:(X0:ℝ)/2≤X:=by
  have:X0≤2*X:=by omega
  have:(X0:ℝ)≤2*X:=by exact_mod_cast this
  linarith
 have hs:g≤ sg X N:=sg_lower (by omega) hN hg.le (hgX.trans (by gcongr))
 have g3:=((hw.2 (e,hi+N-1) h1 h2).2.1 X (X+δ) N hN (by omega) (by omega) (by omega)
  (by push_cast;rw[add_sub_cancel_left];exact hδ.trans (by gcongr)))
 rw[show ((e-((X+δ:ℕ):ℤ)+1,hi+N-1-(N:ℤ)+1):Site)=(u-δ+y,hi) by ext<;>simp only[]<;>push_cast<;>omega,
  show ((e-(X:ℤ)+1,hi+N-1-(N:ℤ)+1):Site)=(u+y,hi) by ext<;>simp only[]<;>omega,
  show ((X+δ:ℕ):ℝ)-X=δ by push_cast;ring] at g3
 have sc:=L153 (N:=N) hX0 hY (X:=X) (by omega) (by omega)
 have hP:0≤(n:ℝ)^κ:=by positivity
 have hd0:(0:ℝ)≤δ:=ZJ _
 have g4:(n:ℝ)^κ*(√(δ:ℝ)+(δ:ℝ)/sg X N+1)≤(n:ℝ)^κ*(√(δ:ℝ)+(δ:ℝ)/g+1):=by gcongr
 have e1:passS w (u-δ+y,hi) (e,hi+N-1)-passS w (u+y,hi) (e,hi+N-1)-(δ:ℝ)*(1+√((N:ℝ)/X0))=
   (passS w (u-δ+y,hi) (e,hi+N-1)-passS w (u+y,hi) (e,hi+N-1)-(δ:ℝ)*(1+√((N:ℝ)/X)))+
    (δ:ℝ)*(√((N:ℝ)/X)-√((N:ℝ)/X0)):=by ring
 rw[e1]
 refine (abs_add_le _ _).trans (ZY (g3.trans g4) ?_)
 rw[abs_mul,abs_of_nonneg hd0]
 gcongr
def base_down {κ:ℝ} {n:ℕ} {w:Field} (hw:w∈Good κ n) {e' lo u':ℤ} {N X0 δ Y:ℕ} {g:ℝ}
  (he:u'-δ=e'+X0-1) (hN:1≤N) (hX0:1≤X0) (hY:16*Y≤X0) (hNX:2*N≤3*X0) (hXn:X0+Y+δ≤n)
  (h1:|e'|≤2*n) (h2:|lo-N+1|≤2*n) (hg:0 < g) (hgX:g^6*N≤((X0:ℝ)/2)^3) (hδ:(δ:ℝ)≤g^2):
  ∀y:ℤ,|y|≤Y→
   |passS w (e',lo-N+1) (u'-δ+y,lo)-passS w (e',lo-N+1) (u'+y,lo)-(-((δ:ℝ)*(1+√((N:ℝ)/X0))))|≤
    (n:ℝ)^κ*(√(δ:ℝ)+(δ:ℝ)/g+1)+(δ:ℝ)*(√(N:ℝ)*Y/(X0*√(X0:ℝ))):=by
 intro y hy
 obtain ⟨y1,y2⟩:=abs_le.1 hy
 obtain ⟨X,hX⟩:∃X:ℕ,(X:ℤ)=X0+y:=⟨(X0+y).toNat,by omega⟩
 have hXr:(X0:ℝ)/2≤X:=by
  have:X0≤2*X:=by omega
  have:(X0:ℝ)≤2*X:=by exact_mod_cast this
  linarith
 have hs:g≤ sg X N:=sg_lower (by omega) hN hg.le (hgX.trans (by gcongr))
 have g3:=((hw.2 (e',lo-N+1) h1 h2).2.2 X (X+δ) N hN (by omega) (by omega) (by omega)
  (by push_cast;rw[add_sub_cancel_left];exact hδ.trans (by gcongr)))
 rw[show ((e'+((X+δ:ℕ):ℤ)-1,lo-N+1+(N:ℤ)-1):Site)=(u'+y,lo) by ext<;>simp only[]<;>push_cast<;>omega,
  show ((e'+(X:ℤ)-1,lo-N+1+(N:ℤ)-1):Site)=(u'-δ+y,lo) by ext<;>simp only[]<;>omega,
  show ((X+δ:ℕ):ℝ)-X=δ by push_cast;ring] at g3
 have sc:=L153 (N:=N) hX0 hY (X:=X) (by omega) (by omega)
 have hP:0≤(n:ℝ)^κ:=by positivity
 have hd0:(0:ℝ)≤δ:=ZJ _
 have g4:(n:ℝ)^κ*(√(δ:ℝ)+(δ:ℝ)/sg X N+1)≤(n:ℝ)^κ*(√(δ:ℝ)+(δ:ℝ)/g+1):=by gcongr
 have e1:passS w (e',lo-N+1) (u'-δ+y,lo)-passS w (e',lo-N+1) (u'+y,lo)-(-((δ:ℝ)*(1+√((N:ℝ)/X0))))=
   -(passS w (e',lo-N+1) (u'+y,lo)-passS w (e',lo-N+1) (u'-δ+y,lo)-(δ:ℝ)*(1+√((N:ℝ)/X))) -
    (δ:ℝ)*(√((N:ℝ)/X)-√((N:ℝ)/X0)):=by ring
 rw[e1]
 refine (abs_sub _ _).trans (ZY ((abs_neg _).le.trans (g3.trans g4)) ?_)
 rw[abs_mul,abs_of_nonneg hd0]
 gcongr
set_option maxHeartbeats 2600000 in
def coarse {X1 X2 N1 N2:ℕ} {η b E:ℝ} (h1:1≤X1) (h2:1≤X2) (h3:1≤N1) (h4:1≤N2)
  (hη:1≤η) (hb:0 < b) (hbN:b^6=(N1:ℝ)+N2) (hflat:(N1:ℝ)+N2≤2*((X1:ℝ)+X2-1))
  (hbal:|(X1:ℝ)*N2-X2*N1|≤((X1:ℝ)+X2-1)*((N1:ℝ)+N2)/8→
   (N1:ℝ)+N2≤4*N1∧(N1:ℝ)+N2≤4*N2) (hbig:200000*η≤b^3)
  (hE:E≤√((X1:ℝ)+X2-1)/b)
  (hgap:gf (X1+X2-1) (N1+N2)-gf X1 N1-gf X2 N2≤
   η*(sg (X1+X2-1) (N1+N2)+sg X1 N1+sg X2 N2)+E):
  ((X1:ℝ)*N2-X2*N1)^2≤2000*η*((X1:ℝ)+X2-1)^2*b^8:=by
 have a1:(1:ℝ)≤X1:=by exact_mod_cast h1
 have a2:(1:ℝ)≤X2:=by exact_mod_cast h2
 have a3:(1:ℝ)≤N1:=by exact_mod_cast h3
 have a4:(1:ℝ)≤N2:=by exact_mod_cast h4
 set X:ℝ:=(X1:ℝ)+X2-1 with hX
 have hXc:((X1+X2-1:ℕ):ℝ)=X:=by rw[Nat.cast_sub (by omega)];push_cast;rfl
 have hX1:1≤X:=by linarith
 have hb3:1≤b^3:=by linarith
 have hb1:1≤b:=by
  by_contra hc
  have:b^3 < 1:=pow_lt_one₀ hb.le (not_le.1 hc) (by norm_num)
  linarith
 set A:=√X with hA
 have hA0:1≤A:=Real.one_le_sqrt.2 hX1
 have hA2:A^2=X:=ZL (by linarith)
 have g0:=gf_gap h1 h2 h3 h4
 have g1:=(gf_secant (X:=X1+X2-1) (d:=1) (N:=N1+N2) (by omega)).2
 rw[show X1+X2-1+1=X1+X2 by omega,hXc] at g1
 have g2:√(((N1+N2:ℕ):ℝ)/X)≤2:=by
  rw[Real.sqrt_le_left (by norm_num),ZX (by linarith)];push_cast;linarith
 set S:ℝ:=((X1:ℝ)+X2)*((N1:ℝ)+N2) with hS
 have hS2:S≤(3/2*(A*b^3))^2:=by
  rw[hS,←hbN,mul_pow,mul_pow,hA2]
  have:(X1:ℝ)+X2≤2*X:=by linarith
  have hh:0≤b^6:=by positivity
  calc
   ((X1:ℝ)+X2)*b^6≤2*X*b^6:=by gcongr
   _≤(3/2)^2*(X*(b^3)^2):=by nlinarith [ZW (by linarith:(0:ℝ)≤X) hh]
 have hS0:0 < S:=by positivity
 have hSs:√S≤3/2*(A*b^3):=(Real.sqrt_le_left (by positivity)).2 hS2
 have hden:4*S*√S≤14*(A*b^3)^3:=by
  calc
   4*S*√S≤4*(3/2*(A*b^3))^2*(3/2*(A*b^3)):=by gcongr
   _≤_:=by nlinarith [(by positivity:0≤(A*b^3)^3)]
 have main:∀Z:ℝ,0≤Z→η*(sg (X1+X2-1) (N1+N2)+sg X1 N1+sg X2 N2)+E+3≤Z→
   ((X1:ℝ)*N2-X2*N1)^2≤Z*(14*(A*b^3)^3):=by
  intro Z hZ hZ2
  have:((X1:ℝ)*N2-X2*N1)^2/(4*S*√S)≤Z:=by
   refine g0.trans ?_
   simp only[Nat.cast_one,one_mul] at g1
   linarith
  rw[ZX (by positivity)] at this
  exact this.trans (by gcongr)
 have hAb:E≤A:=hE.trans (div_le_self (by linarith) hb1)
 have s1:=sg_crude (X1:=X1+X2-1) (N1:=N1+N2) (X:=X) (by omega) (by omega) hXc.le (by push_cast;linarith)
 have s2:=sg_crude (X:=X) h1 h3 (by linarith) (by linarith)
 have s3:=sg_crude (X:=X) h2 h4 (by linarith) (by linarith)
 have p1:=main (16*η*A) (by positivity) (by nlinarith [ZW (by linarith:0≤η-1) (by linarith:0≤A)])
 have p2:((X1:ℝ)*N2-X2*N1)^2≤(X*b^6/8)^2:=by
  refine p1.trans ?_
  have e:16*η*A*(14*(A*b^3)^3)=224*η*((A^2)^2*b^9):=by ring
  have e':(X*b^6/8)^2=b^3*(X^2*b^9)/64:=by ring
  rw[e,e',hA2]
  have:0≤X^2*b^9:=by positivity
  nlinarith
 have p3:=abs_le.1 (abs_le_of_sq_le_sq p2 (by positivity))
 obtain ⟨hN1,hN2⟩:=hbal (by rw[←hbN];exact abs_le.mpr p3)
 have hb6:0 < b^6:=by positivity
 have q1:X≤8*X1:=by
  have:X*b^6≤8*X1*b^6:=by
   rw[hbN] at p3 ⊢
   nlinarith [p3.1,ZW (by linarith:0≤X) (by linarith:0≤4*(N1:ℝ)-(N1+N2))]
  exact ZR this hb6
 have q2:X≤8*X2:=by
  have:X*b^6≤8*X2*b^6:=by
   rw[hbN] at p3 ⊢
   nlinarith [p3.2,ZW (by linarith:0≤X) (by linarith:0≤4*(N2:ℝ)-(N1+N2))]
  exact ZR this hb6
 have r1:=sg_fine (X1:=X1+X2-1) (N1:=N1+N2) (b:=b) (by omega) (by omega) hb
  (by rw[hXc];push_cast;linarith) (by push_cast;linarith)
 have r2:=sg_fine (b:=b) h1 h3 hb (by linarith) (by linarith)
 have r3:=sg_fine (b:=b) h2 h4 hb (by linarith) (by linarith)
 rw[hXc] at r1
 have mono:∀Y:ℝ,Y≤X→18*√Y/b≤18*(A/b):=fun Y hY=>by
  rw[mul_div_assoc,hA];gcongr
 have r2':=r2.trans (mono _ (by linarith))
 have r3':=r3.trans (mono _ (by linarith))
 have r1':=r1.trans (mono _ le_rfl)
 have hAb1:1≤A/b:=by
  rw[one_le_div hb]
  refine (ZV hb.le (by linarith) (by norm_num:2≠0)).1 ?_
  rw[hA2]
  have h5:2*b^2≤b^6:=by
   have:(2:ℝ)≤b^4:=by nlinarith [ZW (by linarith:0≤b-1) (by positivity:0≤b^3)]
   nlinarith [sq_nonneg b,ZW (sq_nonneg b) (by linarith:0≤b^4-2)]
  linarith
 have p4:=main (60*η*(A/b)) (by positivity) (by nlinarith [ZW (by linarith:0≤η-1) (by linarith:0≤A/b)])
 refine p4.trans (le_of_eq_of_le ?_ (?_:840*η*X^2*b^8≤_))
 ·rw[←hA2];field_simp;ring
 ·have:0≤η*X^2*b^8:=by positivity
  nlinarith
def cross_dev {κ:ℝ} {n:ℕ} {w:Field} (hw:w∈Good κ n) (hκ:0≤κ) (hn1:1≤n)
  {L:ℝ} (hL:0 < L) {p:ℤ→ Site}
  (hp:directed p) {s:ℤ} {m1 m2:ℕ} (hn:nearSegment w L p s (m1+1+m2))
  {A B C D:Site} (hA:p s=A) (hB:p (s+m1)=B) (hC:p (s+m1+1)=C)
  (hD:p (s+m1+1+m2)=D) (hBC:C=B+(0,1)) {X1 X2 N1 N2:ℕ} {b:ℝ}
  (hx1:B.1=A.1+X1-1) (hy1:B.2=A.2+N1-1) (hx2:D.1=C.1+X2-1) (hy2:D.2=C.2+N2-1)
  (b1:|B.1|≤2*n) (b2:|B.2|≤2*n) (d1:|D.1|≤2*n) (d2:|D.2|≤2*n)
  (x1:1≤X1) (x2:1≤X2) (y1:1≤N1) (y2:1≤N2) (hX:X1+X2-1≤n) (hN:N1+N2≤n)
  (hb:0 < b) (hbN:b^6=(N1:ℝ)+N2) (hflat:(N1:ℝ)+N2≤2*((X1:ℝ)+X2-1))
  (hbal:|(X1:ℝ)*N2-X2*N1|≤((X1:ℝ)+X2-1)*((N1:ℝ)+N2)/8→
   (N1:ℝ)+N2≤4*N1∧(N1:ℝ)+N2≤4*N2) (hbig:200000*(n:ℝ)^κ≤b^3) (hbL:48*b^2≤L):
  ((X1:ℝ)*N2-X2*N1)^2≤2000*(n:ℝ)^κ*((X1:ℝ)+X2-1)^2*b^8:=by
 have a1:(1:ℝ)≤X1:=by exact_mod_cast x1
 have a2:(1:ℝ)≤X2:=by exact_mod_cast x2
 refine coarse x1 x2 y1 y2 (Real.one_le_rpow (by exact_mod_cast hn1) hκ) hb hbN hflat hbal hbig ?_
  (gap_le hw hL hp hn hA hB hC hD hBC hx1 hy1 hx2 hy2 b1 b2 d1 d2 x1 x2 y1 y2 hX hN)
 have c1:=congrArg Prod.fst hBC
 have c2:=congrArg Prod.snd hBC
 simp only[Prod.fst_add,Prod.snd_add] at c1 c2
 have l1:=path_len hp s (m1+1+m2)
 rw[show s+((m1+1+m2:ℕ):ℤ)=s+m1+1+m2 by push_cast;ring,hA,hD] at l1
 have l2:((m1+1+m2:ℕ):ℤ)+1=X1+X2-1+(N1+N2)-1:=by omega
 have l3:((m1+1+m2:ℕ):ℝ)+1=(X1:ℝ)+X2-1+(N1+N2)-1:=by exact_mod_cast l2
 rw[l3,ZBx hb,div_mul_eq_mul_div,ZX (Real.sqrt_pos.2 hL)]
 refine (ZV (by positivity) (by positivity) (by norm_num:2≠0)).1 ?_
 rw[mul_pow,mul_pow,mul_pow,ZL (by linarith),ZL (by linarith),ZL hL.le]
 have:(X1:ℝ)+X2-1+(N1+N2)-1≤3*((X1:ℝ)+X2-1):=by linarith
 calc
  _≤4^2*(3*((X1:ℝ)+X2-1))*b^2:=by gcongr
  _=((X1:ℝ)+X2-1)*(48*b^2):=by ring
  _≤_:=by gcongr;linarith
def V (p:ℤ→ Site) (x y:ℤ):=p (x+y)=(x,y)
def E (p:ℤ→ Site) (x y:ℤ):=V p x y∧V p x (y+1)
def Box (n:ℕ) (x y:ℤ):=|x|≤2*n∧|y|≤2*n
structure Run (n:ℕ) (κ L:ℝ) (w:Field) (p:ℤ→ Site):Prop where
 kn:0≤κ
 one:1≤n
 big:48*(n:ℝ)^(1/3:ℝ)≤L
 env:w∈Good κ n
 dir:directed p
 near:∀j m,nearSegment w L p j m
variable {n:ℕ} {κ L:ℝ} {w:Field} {p:ℤ→ Site}
def Run.lp (H:Run n κ L w p):0 < L:=
 lt_of_lt_of_le (by have:=H.one;positivity) H.big
def Run.oneP (H:Run n κ L w p):1≤(n:ℝ)^κ:=
 Real.one_le_rpow (by exact_mod_cast H.one) H.kn
def pathMono (hp:directed p):Monotone p:=by
 apply monotone_int_of_le_succ
 intro j
 rcases hp j with h|h<;>rw[h]<;>exact le_add_of_nonneg_right (by decide)
def vle (hp:directed p) {x y u v:ℤ} (a:V p x y) (b:V p u v) (h:y < v):
  x≤u:=by
 unfold V at a b
 rcases le_total (x+y) (u+v) with e|e
 ·have hh:=pathMono hp e
  rw[a,b] at hh
  exact hh.1
 ·have hh:=pathMono hp e
  rw[a,b] at hh
  exact False.elim ((not_le.mpr h) hh.2)
def cutRow (hp:directed p) {x y u v t:ℤ} (a:V p x y) (b:V p u v) (h:y≤ t) (h':t < v):
  ∃z,x≤z∧z≤u∧E p z t:=by
 unfold V at a b
 have mono:=pathMono hp
 obtain ⟨i,hi,hi'⟩:=Int.exists_greatest_of_bdd (P:=fun i=>(p i).2≤ t)
  ⟨u+v,fun j hj=>by
   by_contra! hn
   have hm:=mono hn.le
   rw[b] at hm
   exact (not_le.mpr h') (hm.2.trans hj)⟩ ⟨x+y,by rw[a];exact h⟩
 have hi1:=hi' (x+y) (by rw[a];exact h)
 have hi2:i < u+v:=by
  by_contra! hn
  have hm:=mono hn
  rw[b] at hm
  exact (not_le.mpr h') (hm.2.trans hi)
 have hi3:t < (p (i+1)).2:=by
  by_contra! hn
  have:=hi' _ hn
  omega
 have ver:p (i+1)=p i+(0,1):=by
  rcases hp i with e|e
  ·rw[e] at hi3;simp only[Prod.snd_add] at hi3;omega
  ·exact e
 have q:=mono hi1
 have r:=mono hi2.le
 rw[a] at q
 rw[b] at r
 rw[ver] at hi3
 simp only[Prod.snd_add] at hi3
 have he:(p i).2=t:=by omega
 have la:=path_len hp (x+y) (i-(x+y)).toNat
 rw[show x+y+((i-(x+y)).toNat:ℤ)=i by omega,a,he] at la
 simp only at la
 have eq:(p i).1+t=i:=by omega
 refine ⟨(p i).1,q.1,r.1,?_,?_⟩
 ·unfold V;rw[eq,←he]
 ·unfold V;rw[←add_assoc,eq,ver];ext<;>simp[he]
def sixth {m:ℝ} (hm:0 < m):∃b:ℝ,0 < b∧b^6=m∧b^2=m^(1/3:ℝ):=by
 refine ⟨m^(1/6:ℝ),by positivity,?_,?_⟩<;>
  rw[←ZT,←Real.rpow_mul hm.le]<;>norm_num
def Balanced (X1 X2 N1 N2:ℕ):Prop:=
 |(X1:ℝ)*N2-X2*N1|≤((X1:ℝ)+X2-1)*((N1:ℝ)+N2)/8→
  (N1:ℝ)+N2≤4*N1∧(N1:ℝ)+N2≤4*N2
def Balanced.symm {X1 X2 N1 N2:ℕ} (h:Balanced X1 X2 N1 N2):
  Balanced X2 X1 N2 N1:=by
 intro h1
 rw[abs_sub_comm,add_comm (X2:ℝ),add_comm (N2:ℝ)] at h1
 rw[add_comm (N2:ℝ)]
 exact (h h1).symm
set_option maxHeartbeats 900000 in
def pin (H:Run n κ L w p) {x y u v z t:ℤ} {X1 X2 N1 N2:ℕ}
  (a:V p x y) (b:E p z t) (d:V p u v) (hb:Box n z t) (hd:Box n u v)
  (hx1:z=x+X1-1) (hx2:u=z+X2-1) (hy1:t=y+N1-1) (hy2:v=t+N2)
  (x1:1≤X1) (x2:1≤X2) (y1:1≤N1) (y2:1≤N2) (hX:X1+X2-1≤n)
  (hN:N1+N2≤n) (hf:N1+N2≤2*(X1+X2-1)) (hbala:Balanced X1 X2 N1 N2)
  (hbig:200000*(n:ℝ)^κ≤((N1:ℝ)+N2)^(1/3:ℝ)):
  |(X1:ℝ)*N2-X2*N1|≤50*(n:ℝ)^κ*((X1:ℝ)+X2-1)*(((N1:ℝ)+N2)^(1/3:ℝ))^2:=by
 obtain ⟨r,rp,r6,r2⟩:=sixth (show (0:ℝ) < N1+N2 by positivity)
 have rk:1≤r^2:=by rw[r2];linarith [H.oneP]
 have r1:1≤r:=by nlinarith
 have r3:200000*(n:ℝ)^κ≤r^3:=hbig.trans (r2.ge.trans (ZCx r1 (by decide)))
 have rL:48*r^2≤L:=by
  rw[r2]
  exact ZU (ZC (Real.rpow_le_rpow (by positivity)
   (by exact_mod_cast hN:(N1:ℝ)+N2≤n) (by norm_num:(0:ℝ)≤1/3)) (by norm_num)) H.big
 let m1:=(z+t-(x+y)).toNat
 let m2:=(u+v-(z+t+1)).toNat
 have hf':(N1:ℝ)+N2≤2*((X1:ℝ)+X2-1):=by
  have:(N1:ℝ)+N2+2≤2*((X1:ℝ)+X2):=by exact_mod_cast (show N1+N2+2≤2*(X1+X2) by omega)
  linarith
 have g:=cross_dev H.env H.kn H.one H.lp H.dir (s:=x+y) (m1:=m1) (m2:=m2)
  (H.near _ _) a (B:=(z,t)) (C:=(z,t+1)) (D:=(u,v))
  (by rw[show x+y+m1=z+t by dsimp[m1];omega];exact b.1)
  (by rw[show x+y+m1+1=z+(t+1) by dsimp[m1];omega];exact b.2)
  (by rw[show x+y+m1+1+m2=u+v by dsimp[m1,m2];omega];exact d)
  (by simp) hx1 hy1 hx2 (by simp only[];omega) hb.1 hb.2 hd.1 hd.2
  x1 x2 y1 y2 hX hN rp r6 hf' hbala r3 rL
 have h0:0≤(X1:ℝ)+X2-1:=by linarith [ZJ (α:=ℝ) N1,ZJ (α:=ℝ) N2]
 rw[←r2]
 apply abs_le_of_sq_le_sq _ (by positivity)
 refine g.trans ?_
 have hP:=H.oneP
 calc
  _≤2500*((n:ℝ)^κ)^2*((X1:ℝ)+X2-1)^2*r^8:=by
     gcongr<;>nlinarith
  _=_:=by ring
def Tip (p:ℤ→ Site) (s:ℤ) (up:Bool) (r a:ℕ):=
 if up then V p (a-1) (s+r) else V p (1-a) (s+1-r)
def EndEdge (p:ℤ→ Site) (s:ℤ) (up:Bool) (r a:ℕ):=
 if up then E p (a-1) (s+r) else E p (1-a) (s-r)
def tips {s:ℤ} (hp:directed p) (hs:E p 0 s) {R A:ℕ}
  (ha:1≤A) (hR:1≤R) (up:Bool) (h:Tip p s up R A):
  ∃f:ℕ→ℕ,f R=A∧
  (∀r,1≤r→ r≤R→1≤f r∧f r≤A∧Tip p s up r (f r)∧(r < R→ EndEdge p s up r (f r)))∧
  (∀r m,1≤r→ r < m→ m≤R→ f r≤f m):=by
 have aux:∀r:ℕ,∃a,(r=R→ a=A)∧
   (1≤r→ r≤R→1≤a∧a≤A∧Tip p s up r a∧(r < R→ EndEdge p s up r a)):=by
  intro r
  by_cases hr:1≤r∧r < R
  ·cases up
   ·obtain ⟨z,z1,z2,he⟩:=cutRow hp (t:=s-r) h hs.1 (by omega) (by omega)
    refine ⟨(1-z).toNat,by omega,fun _ _=>⟨by omega,by omega,?_,fun _=>?_⟩⟩
    ·simp only[Tip,Bool.false_eq_true,if_false,show (1:ℤ)-(1-z).toNat=z by omega,
      show s+1-r=s-r+1 by omega];exact he.2
    ·simp only[EndEdge,Bool.false_eq_true,if_false,show (1:ℤ)-(1-z).toNat=z by omega];exact he
   ·obtain ⟨z,z1,z2,he⟩:=cutRow hp (t:=s+r) hs.2 h (by omega) (by omega)
    refine ⟨(z+1).toNat,by omega,fun _ _=>⟨by omega,by omega,?_,fun _=>?_⟩⟩
    ·simp only[Tip,if_true,show ((z+1).toNat:ℤ)-1=z by omega];exact he.1
    ·simp only[EndEdge,if_true,show ((z+1).toNat:ℤ)-1=z by omega];exact he
  ·refine ⟨A,fun _=>rfl,fun h1 h2=>?_⟩
   have er:r=R:=by omega
   exact ⟨ha,le_rfl,er.symm ▸ h,by omega⟩
 choose f e g using aux
 refine ⟨f,e _ rfl,g,?_⟩
 intro r m hr hrm hm
 have h1:=(g r hr (by omega)).2.2.1
 have h2:=(g m (by omega) hm).2.2.1
 cases up<;>simp only[Tip,Bool.false_eq_true,if_false,if_true] at h1 h2
 ·have:=vle hp h2 h1 (by omega);omega
 ·have:=vle hp h1 h2 (by omega);omega
def cubeRoot {a:ℝ} (ha:0≤a):(a^3)^(1/3:ℝ)=a:=by
 rw[←ZT,←Real.rpow_mul ha];norm_num
def rootCube {a:ℝ} (ha:0≤a):(a^(1/3:ℝ))^3=a:=by
 rw[←ZT,←Real.rpow_mul ha];norm_num
def hop2 {r m x y:ℕ} {P:ℝ} (hr:1≤r) (hm:2*r≤ m) (hm':m≤4*r) (hy:1/2≤(y:ℝ)/m)
  (hP:1≤P) (h:|(x:ℝ)*(m-r:ℕ)-((y+1-x:ℕ):ℝ)*r|≤50*P*(y:ℝ)*((m:ℝ)^(1/3:ℝ))^2)
  (hxy:x≤y):
  |(x:ℝ)/r-(y:ℝ)/m|≤(4*(50*P)+2)*((y:ℝ)/m)/(m:ℝ)^(1/3:ℝ):=by
 have hm1:1≤ m:=by omega
 obtain ⟨b,hb,hb6,hb2⟩:=sixth (show (0:ℝ) < m by positivity)
 refine hop (by positivity) (by exact_mod_cast hm') (by exact_mod_cast hm1) hb hb6
  (by positivity) hy ?_
 rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,←hb2,
  show (x:ℝ)*(m-r)-((y:ℝ)+1-x)*r=x*m-((y:ℝ)+1)*r by ring,
  show (b^2)^2=b^4 by ring] at h
 exact sq_le_sq.mpr (h.trans (le_abs_self _))
set_option maxHeartbeats 1200000 in
def trace (H:Run n κ L w p) {s:ℤ} (hs:E p 0 s) (hs':s=-1∨s=0)
  {R A:ℕ} (ha:1≤A) (hR:1≤R) (han:A≤n) (hrn:R≤n)
  (hq:4/5≤(A:ℝ)/R) (up:Bool) (h:Tip p s up R A) {r:ℕ}
  (hr:1≤r) (h2:2*r≤R) (hbig:200000*(n:ℝ)^κ≤(r:ℝ)^(1/3:ℝ)):
  ∃a,1≤a∧a≤A∧EndEdge p s up r a∧
   |(a:ℝ)/r-(A:ℝ)/R|≤4000*(n:ℝ)^κ*((A:ℝ)/R)/(r:ℝ)^(1/3:ℝ):=by
 obtain ⟨f,fe,g,mono⟩:=tips H.dir hs ha hR up h
 have hP:=H.oneP
 have hq':0≤(A:ℝ)/R:=by positivity
 have key:=descent' (fun i=>(f i:ℝ)/i) R r (B:=4*(50*(n:ℝ)^κ)+2)
  (by positivity) (by positivity) hr (by linarith)
 simp only[fe] at key
 obtain ⟨a1,a2,_,a4⟩:=g r hr (by omega)
 refine ⟨_,a1,a2,a4 (by omega),ZU (key ?_ r le_rfl h2) (by gcongr ?_*_/_;linarith)⟩
 intro ρ M hρ hM hM' hm hy
 have hρ1:1≤ρ:=by omega
 have hm1:1≤M:=by omega
 have hfm:1/2≤(f M:ℝ)/M:=by linarith
 have hmf:M≤2*f M:=by
  have:=(ZBx (by positivity:(0:ℝ)< M)).mp hfm
  exact_mod_cast (show (M:ℝ)≤2*f M by linarith)
 have hxy:=mono ρ M hρ1 (by omega) hm
 obtain ⟨x1,x2,_,x4⟩:=g ρ hρ1 (by omega)
 obtain ⟨y1,y2,y3,_⟩:=g M hm1 hm
 have xe:=x4 (by omega)
 refine hop2 hρ1 hM hM' hfm hP ?_ hxy
 let X:=f M+1-f ρ
 let N:=M-ρ
 have hX:1≤X:=by dsimp[X];omega
 have hN:1≤N:=by dsimp[N];omega
 have ex:f ρ+X-1=f M:=by dsimp[X];omega
 have en:ρ+N=M:=by dsimp[N];omega
 have ex':(f ρ:ℝ)+X-1=f M:=by
  have:(f ρ:ℝ)+X=f M+1:=by exact_mod_cast (show f ρ+X=f M+1 by omega)
  linarith
 have en':(ρ:ℝ)+N=M:=by exact_mod_cast en
 have bal:Balanced (f ρ) X ρ N:=fun _=>by
  constructor<;>exact_mod_cast (by omega:_)
 have hn:200000*(n:ℝ)^κ≤((ρ:ℝ)+N)^(1/3:ℝ):=by
  rw[en']
  exact hbig.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show r≤M by omega)) (by norm_num))
 have hxM:f ρ+X-1≤n:=by omega
 have hyM:ρ+N≤n:=by omega
 have hf:ρ+N≤2*(f ρ+X-1):=by omega
 change |(f ρ:ℝ)*N-X*ρ|≤_
 cases up<;>simp only[Tip,EndEdge,Bool.false_eq_true,if_false,if_true] at y3 xe
 ·have e:=pin H y3 xe hs.1 (by constructor<;>rw[abs_le]<;>omega) (by constructor<;>rw[abs_le]<;>omega)
   (X1:=X) (X2:=f ρ) (N1:=N) (N2:=ρ) (by dsimp[X];omega) (by omega)
   (by omega) (by omega) hX x1 hN hρ1 (by omega) (by omega) (by omega) bal.symm
   (by rw[add_comm (N:ℝ)];exact hn)
  rw[abs_sub_comm,add_comm (X:ℝ),add_comm (N:ℝ),ex',en'] at e
  exact e
 ·have e:=pin H hs.2 xe y3 (by constructor<;>rw[abs_le]<;>omega) (by constructor<;>rw[abs_le]<;>omega)
   (X1:=f ρ) (X2:=X) (N1:=ρ) (N2:=N) (by omega) (by dsimp[X];omega)
   (by omega) (by omega) x1 hX hρ1 hN hxM hyM hf bal hn
  rw[ex',en'] at e
  exact e
structure Frame (p:ℤ→ Site) (m:ℕ) (s:ℤ) (A B I J:ℕ):Prop where
 loc:s=-1∨s=0
 edge:E p 0 s
 low:Tip p s false I A
 high:Tip p s true J B
 a:1≤A
 b:1≤B
 i:1≤I
 j:1≤J
 al:m+1≤A+I
 ah:A+I≤ m+2
 bl:m+1≤B+J
 bh:B+J≤ m+2
 flat:I+J≤A+B
def makeFrame (hp:center 0 p) {m:ℕ} (hm:1≤ m)
  (hf:(p m).2-(p (-m)).2≤(p m).1-(p (-m)).1):
  ∃s A B I J,Frame p m s A B I J:=by
 obtain ⟨s,hs,he,he'⟩:=L164 hp
 have a:=pathMono hp.2.2 (show -(m:ℤ)≤ s by omega)
 have b:=pathMono hp.2.2 (show s+1≤(m:ℤ) by omega)
 have c:=path_len hp.2.2 (-(m:ℤ)) m
 have d:=path_len hp.2.2 0 m
 rw[he] at a
 rw[he'] at b
 rw[neg_add_cancel,hp.1] at c
 rw[zero_add,hp.1] at d
 obtain ⟨a1,a2⟩:=Prod.le_def.mp a
 obtain ⟨b1,b2⟩:=Prod.le_def.mp b
 simp only[Prod.fst_zero,Prod.snd_zero] at a1 a2 b1 b2 c d
 refine ⟨s,(1-(p (-m)).1).toNat,((p m).1+1).toNat,(s+1-(p (-m)).2).toNat,
  ((p m).2-s).toNat,hs,⟨by simpa [V] using he,by simpa [V] using he'⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·simp only[Tip,Bool.false_eq_true,if_false,V]
  rw[show (1:ℤ)-(1-(p (-m)).1).toNat=(p (-m)).1 by omega,
    show s+1-(s+1-(p (-m)).2).toNat=(p (-m)).2 by omega,
    show (p (-m)).1+(p (-m)).2=-m by omega]
 ·simp only[Tip,if_true,V]
  rw[show (((p m).1+1).toNat:ℤ)-1=(p m).1 by omega,
    show s+((p m).2-s).toNat=(p m).2 by omega,
    show (p m).1+(p m).2=m by omega]
 all_goals omega
def frameBal {A B I J m:ℕ} {s:ℤ} (F:Frame p m s A B I J):Balanced A B I J:=by
 obtain ⟨_,_,_,_,a,b,i,j,a1,a2,b1,b2,h⟩:=F
 intro hD
 obtain ⟨d1,d2⟩:=abs_le.mp hD
 have a0:(1:ℝ)≤A:=by exact_mod_cast a
 have b0:(1:ℝ)≤B:=by exact_mod_cast b
 have i0:(1:ℝ)≤I:=by exact_mod_cast i
 have j0:(1:ℝ)≤J:=by exact_mod_cast j
 constructor
 ·by_contra! ht
  have h':4*I < I+J:=by exact_mod_cast ht
  have e:(B:ℝ)≤A:=by exact_mod_cast (show B≤A by omega)
  nlinarith only[d2,mul_pos (by linarith:(0:ℝ) < A+B) (sub_pos.mpr ht),
   ZW (sub_nonneg.mpr e) (by positivity:(0:ℝ)≤I+J),i0,j0]
 ·by_contra! ht
  have h':4*J < I+J:=by exact_mod_cast ht
  have e:(A:ℝ)≤B:=by exact_mod_cast (show A≤B by omega)
  nlinarith only[d1,mul_pos (by linarith:(0:ℝ) < A+B) (sub_pos.mpr ht),
   ZW (sub_nonneg.mpr e) (by positivity:(0:ℝ)≤I+J),i0,j0]
def L133 {A B I J h t:ℝ} (hI:0 < I) (hJ:0 < J)
  (hl:I+J≤A+B) (he:I+J≤4*I) (hh:1≤h) (ht:200000*h≤ t)
  (ht3:t^3=I+J)
  (hd:|A*J-B*I|≤50*h*(A+B-1)*t^2):
  4/5≤A/I∧|A/I-(A+B)/(I+J)|≤200*h*((A+B)/(I+J))/t:=by
 have hp:0 < h:=by linarith
 have tp:0 < t:=by linarith
 have sp:0 < A+B:=by linarith
 have jp:0 < I+J:=by linarith
 have hq:1≤(A+B)/(I+J):=(one_le_div jp).mpr hl
 have hp':0 < (A+B)/(I+J):=by positivity
 have hh':|A/I-(A+B)/(I+J)|≤200*h*((A+B)/(I+J))/t:=by
  rw[show A/I-(A+B)/(I+J)=(A*J-B*I)/(I*(I+J)) by field_simp;ring,
   abs_div,abs_of_pos (by positivity:0 < I*(I+J)),ZDx (by positivity) tp]
  calc
   _≤50*h*(A+B)*t^2*t:=by
     refine ZD (hd.trans ?_) tp.le
     gcongr;linarith
   _=50*h*(A+B)*(I+J):=by rw[←ht3];ring
   _≤50*h*(A+B)*(4*I):=by gcongr
   _=_:=by field_simp;ring
 have z:200*h*((A+B)/(I+J))/t≤((A+B)/(I+J))/5:=by
  rw[ZDx tp (by norm_num)]
  nlinarith only[ZW (by linarith:0≤ t-1000*h) hp'.le]
 exact ⟨by linarith [(abs_le.mp (hh'.trans z)).1],hh'⟩
set_option maxHeartbeats 900000 in
def ratioFrame (H:Run n κ L w p) {A B I J m:ℕ} {s:ℤ} (F:Frame p m s A B I J)
  (hm:2*m+4≤n) (hbig:200000*(n:ℝ)^κ≤((I:ℝ)+J)^(1/3:ℝ)):
  (I+J≤4*I∧I+J≤4*J)∧
  (4/5≤(A:ℝ)/I∧|(A:ℝ)/I-((A:ℝ)+B)/(I+J)|≤
   200*(n:ℝ)^κ*(((A:ℝ)+B)/(I+J))/((I:ℝ)+J)^(1/3:ℝ))∧
  (4/5≤(B:ℝ)/J∧|(B:ℝ)/J-((A:ℝ)+B)/(I+J)|≤
   200*(n:ℝ)^κ*(((A:ℝ)+B)/(I+J))/((I:ℝ)+J)^(1/3:ℝ)):=by
 have hbal:=frameBal F
 obtain ⟨hs,he,lo,hi,ha,hb,hi1,hj1,al,ah,bl,bh,hf⟩:=F
 simp only[Tip,Bool.false_eq_true,if_false,if_true] at lo hi
 have d:=pin H lo he hi (by constructor<;>rw[abs_le]<;>omega)
  (by constructor<;>rw[abs_le]<;>omega) (X1:=A) (X2:=B) (N1:=I) (N2:=J)
  (by omega) (by omega) (by omega) (by omega) ha hb hi1 hj1 (by omega) (by omega) (by omega) hbal hbig
 have e:=rootCube (show (0:ℝ)≤I+J by positivity)
 have hP:=H.oneP
 have hs0:(0:ℝ)≤A+B-1:=sub_nonneg.mpr (by exact_mod_cast (show 1≤A+B by omega))
 have hq:=hbal (d.trans (by
  set t:=((I:ℝ)+J)^(1/3:ℝ)
  calc
   _=50*(n:ℝ)^κ*t^2*(A+B-1):=by ring
   _≤ t^3/8*(A+B-1):=by
    apply ZD _ hs0
    nlinarith only[ZW (by linarith:0≤ t-400*(n:ℝ)^κ) (sq_nonneg t)]
   _=_:=by rw[e];ring))
 refine ⟨by exact_mod_cast hq,L133 (by positivity) (by positivity) (by exact_mod_cast hf) hq.1 hP hbig e d,?_⟩
 rw[add_comm (A:ℝ),add_comm (I:ℝ)]
 rw[abs_sub_comm,add_comm (A:ℝ)] at d
 rw[add_comm (I:ℝ)] at hbig e d hq
 exact L133 (by positivity) (by positivity) (by exact_mod_cast (show J+I≤B+A by omega)) hq.2 hP hbig e d
def rad (k:ℕ):=64*k^3
def win (q k:ℕ):=q*k^2
def spanX (q k:ℕ):=q*k^3
noncomputable def fee (P L:ℝ) (q b k:ℕ):ℝ:=
 1+2000*P*√(q:ℝ)*b+100*√((spanX q k:ℝ)/L)
noncomputable def shell (P L:ℝ) (s:ℤ) (q b k N N':ℕ) (u d e f:ℤ):Blk:=
 ⟨s-rad b,s+rad b+1,N,N',(e-u).toNat,(d-f).toNat,win q k,u,d,e,f,fee P L q b k⟩
def castSpan (q k:ℕ):(spanX q k:ℝ)=(q:ℝ)*k^3:=by simp[spanX]
def castWin (q k:ℕ):(win q k:ℝ)=(q:ℝ)*k^2:=by simp[win]
def castRad (k:ℕ):(rad k:ℝ)=64*(k:ℝ)^3:=by simp[rad]
def win_facts {q k:ℕ} (hq:1≤q) (hk:1≤k):
  1≤win q k∧win q k≤ spanX q k∧rad k≤64*spanX q k∧1≤ spanX q k:=by
 unfold win spanX rad
 exact ⟨by exact Nat.one_le_iff_ne_zero.mpr (by positivity),by gcongr;norm_num,by rw[←mul_assoc];gcongr;omega,by exact Nat.one_le_iff_ne_zero.mpr (by positivity)⟩
def sg_win {X N q k:ℕ} (hq:1≤q) (hk:1≤k) (hN:1≤N) (hn:N≤rad k)
  (hx:48*spanX q k≤X):
  (√(q:ℝ)*k)^6*N≤((X:ℝ)/2)^3∧(win q k:ℝ)≤(sg X N)^2:=by
 obtain ⟨_,_,_,hp⟩:=win_facts hq hk
 have hx':48*((q:ℝ)*k^3)≤X:=by rw[←castSpan];exact_mod_cast hx
 have hn':(N:ℝ)≤64*k^3:=by rw[←castRad];exact_mod_cast hn
 have e:(√(q:ℝ)*k)^2=(win q k:ℝ):=by rw[mul_pow,ZL (by positivity),castWin]
 have g:(√(q:ℝ)*k)^6*N≤((X:ℝ)/2)^3:=by
  rw[show (√(q:ℝ)*k)^6=((√(q:ℝ)*k)^2)^3 by ring,e,castWin]
  calc
   _≤((q:ℝ)*k^2)^3*(64*k^3):=by gcongr
   _=(4*((q:ℝ)*k^3))^3:=by ring
   _≤_:=by gcongr;linarith [show (0:ℝ)≤q*k^3 by positivity]
 have h:=sg_lower (X:=X) (by omega) hN (g:=√(q:ℝ)*k) (by positivity)
  (g.trans (by gcongr;linarith [ZJ (α:=ℝ) X]))
 exact ⟨g,e.ge.trans (ZO (by positivity) h _)⟩
def shell_ok {s u d e f:ℤ} {q b k N N':ℕ} {P α:ℝ}
  (hp:1≤P) (hq:1≤q) (hk:1≤k) (hn:1024*spanX q k≤n)
  (hN:1≤N) (hN':1≤N') (hr:N≤rad k) (heq:N'=N∨((N:ℝ)≤(n:ℝ)^α∧(N':ℝ)≤(n:ℝ)^α))
  (hx:48*(spanX q k:ℤ)≤e-u) (hxn:e-u≤256*(spanX q k:ℤ))
  (hx':48*(spanX q k:ℤ)≤d-f)
  (hd:|((e:ℝ)-u)-((d:ℝ)-f)|≤(n:ℝ)^α*win q k):
  (shell P L s q b k N N' u d e f).ok α n:=by
 obtain ⟨hy,hyx,hrx,hx1⟩:=win_facts hq hk
 have hW:=(sg_win (X:=(e-u).toNat) hq hk hN hr (by omega)).2
 have e1:((e-u).toNat:ℝ)=(e:ℝ)-u:=by exact_mod_cast (show ((e-u).toNat:ℤ)=e-u by omega)
 have e2:((d-f).toNat:ℝ)=(d:ℝ)-f:=by exact_mod_cast (show ((d-f).toNat:ℤ)=d-f by omega)
 have hfee:1≤fee P L q b k:=by
  unfold fee
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
 simp only[Blk.ok,Blk.basic,shell]
 refine ⟨⟨by omega,hN,hN',heq,by omega,by omega,by omega,by omega,?_,hW,hy,hfee⟩,by omega⟩
 rw[e1,e2];exact hd.trans (ZC hW (by positivity))
def fee_err {M S:ℕ} (hL:0 < L) (hlen:M+1≤512*S):
  4*√((M:ℝ)+1)/√L≤100*√((S:ℝ)/L):=by
 rw[Real.sqrt_div (by positivity),←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (by positivity)
 apply (ZV (by positivity) (by positivity) two_ne_zero).mp
 rw[mul_pow,mul_pow,ZL (by positivity),ZL (by positivity)]
 have h:(M:ℝ)+1≤512*S:=by exact_mod_cast hlen
 linarith [ZJ (α:=ℝ) S]
set_option maxHeartbeats 800000 in
def seed (H:Run n κ L w p) {s e f x y:ℤ} {q k N N':ℕ}
  (he:E p 0 s) (h1:V p y (s-N'+1)) (h2:V p x (s+N))
  (hN:1≤N) (hN':1≤N') (hn:N≤rad k) (hn':N'≤rad k)
  (hq:1≤q) (hk:1≤k)
  (hxy:e≤x∧x≤e+win q k∧f≤y∧y≤f+win q k)
  (hu:48*(spanX q k:ℤ)≤x) (hv:48*(spanX q k:ℤ)≤-y)
  (hub:x≤160*(spanX q k:ℤ)) (hvb:-y≤160*(spanX q k:ℤ)):
  w∈(shell ((n:ℝ)^κ) L s q 0 k N N' 0 0 e f).ev:=by
 obtain ⟨hy,hyx,hrx,hx1⟩:=win_facts hq hk
 let a:=y+(s-N'+1)
 let m₁:=(s-a).toNat
 let m₂:=(x+(s+N)-(s+1)).toNat
 have eq1:a+m₁=0+s:=by dsimp[a,m₁];omega
 have eq2:a+m₁+1=0+(s+1):=by omega
 have eq3:a+m₁+1+m₂=x+(s+N):=by dsimp[m₂];omega
 have hlen:m₁+1+m₂+1≤512*spanX q k:=by dsimp[m₁,m₂,a];omega
 have h0:rad 0=0:=by norm_num [rad]
 simp only[Blk.ev,shell,blockEvent2,Set.mem_ofPred_eq,h0,Nat.cast_zero,sub_zero,add_zero,show s+1+(N:ℤ)-1=s+N by ring]
 refine ⟨x,y,hxy.1,hxy.2.1,hxy.2.2.1,hxy.2.2.2,fun z hz=>?_⟩
 rw[abs_le] at hz
 have r:=two_piece H.env.1 H.lp H.dir (m1:=m₁) (m2:=m₂) (s:=a) (H.near _ _)
  (A:=(y,s-N'+1)) (B:=(0,s)) (C:=(0,s+1)) (D:=(x,s+N)) h1
  (by rw[eq1];exact he.1) (by rw[eq2];exact he.2) (by rw[eq3];exact h2)
  (z,0) (by simp only[Prod.le_def,Prod.fst_add,Prod.snd_add];constructor<;>omega)
  (by simp only[Prod.le_def,Prod.fst_add,Prod.snd_add];constructor<;>omega)
 simp only[Prod.mk_add_mk,add_zero] at r
 refine r.trans (ZY le_rfl ?_)
 simp only[fee,Nat.cast_zero,mul_zero,add_zero]
 exact (fee_err H.lp hlen).trans (le_add_of_nonneg_left zero_le_one)
def L152 {X N q k b δ:ℕ} {P:ℝ}
  (hq:1≤q) (hb:1≤b) (hbk:b≤k) (hP:1≤P)
  (hN:N≤rad k) (hX:48*spanX q k≤X) (hd:δ≤win q b):
  P*(√(δ:ℝ)+(δ:ℝ)/(√(q:ℝ)*k)+1)+
  (δ:ℝ)*(√(N:ℝ)*win q k/(X*√(X:ℝ)))≤4*P*√(q:ℝ)*b:=by
 have hk:=hb.trans hbk
 have hX1:1≤X:=by have:=(win_facts hq hk).2.2.2;omega
 have k1:(1:ℝ)≤k:=by exact_mod_cast hk
 have q1:(1:ℝ)≤q:=by exact_mod_cast hq
 have b1:(1:ℝ)≤b:=by exact_mod_cast hb
 have bk:(b:ℝ)≤k:=by exact_mod_cast hbk
 have hr:(X:ℝ)≥48*((q:ℝ)*k^3):=by rw[←castSpan];exact_mod_cast hX
 have nr:(N:ℝ)≤64*k^3:=by rw[←castRad];exact_mod_cast hN
 have dr:(δ:ℝ)≤(q:ℝ)*b^2:=by rw[←castWin];exact_mod_cast hd
 have hp:0 < √(q:ℝ)*k:=by positivity
 have g1:(δ:ℝ)≤√(q:ℝ)*b*(√(q:ℝ)*k):=by
  rw[show √(q:ℝ)*b*(√(q:ℝ)*k)=(√(q:ℝ))^2*b*k by ring,ZL (by positivity)]
  exact dr.trans (by rw[sq,←mul_assoc];gcongr)
 have g2:√(δ:ℝ)≤√(q:ℝ)*b:=by
  rw[Real.sqrt_le_left (by positivity),mul_pow,ZL (by positivity)];exact dr
 have g3:(δ:ℝ)/(√(q:ℝ)*k)≤√(q:ℝ)*b:=(ZX hp).mpr g1
 have g4:1≤√(q:ℝ)*b:=one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr q1) b1
 have g5:√(N:ℝ)*√(q:ℝ)≤2*√(X:ℝ):=by
  apply (ZV (by positivity) (by positivity) two_ne_zero).mp
  rw[mul_pow,mul_pow,ZL (by positivity),ZL (by positivity),ZL (by positivity)]
  linarith [ZD nr (by positivity:(0:ℝ)≤q)]
 have g6:√(N:ℝ)*win q k/(X*√(X:ℝ))≤1/(√(q:ℝ)*k):=by
  rw[ZDx (by positivity) hp,one_mul,castWin]
  calc
   _=√(N:ℝ)*√(q:ℝ)*((q:ℝ)*k^3):=by ring
   _≤2*√(X:ℝ)*((q:ℝ)*k^3):=by gcongr
   _=(2*((q:ℝ)*k^3))*√(X:ℝ):=by ring
   _≤_:=by gcongr;linarith [show (0:ℝ)≤q*k^3 by positivity]
 have g7:=ZC g6 (ZJ δ)
 rw[←mul_div_assoc _ (1:ℝ),mul_one] at g7
 have h9:=ZC (by linarith:√(δ:ℝ)+(δ:ℝ)/(√(q:ℝ)*k)+1≤3*(√(q:ℝ)*b)) (by linarith:0≤P)
 linarith only[h9,g7,g3,le_mul_of_one_le_left (show 0≤√(q:ℝ)*b by positivity) hP]
def midCost {X q b:ℕ} (hq:1≤q) (hb:1≤b)
  (h1:2*rad b≤16*X) (h2:X≤512*spanX q b):
  sg X (2*rad b)≤500*√(q:ℝ)*b:=by
 have hr:1≤rad b:=by unfold rad;exact Nat.one_le_iff_ne_zero.mpr (by positivity)
 have eb:(√(b:ℝ))^2=b:=ZL (by positivity)
 have eb3:(√(b:ℝ))^6=(b:ℝ)^3:=by rw[show (√(b:ℝ))^6=((√(b:ℝ))^2)^3 by ring,eb]
 have g:=sg_fine (X1:=X) (N1:=2*rad b) (b:=√(b:ℝ)) (by omega) (by omega)
  (by positivity) (by exact_mod_cast h1) (by rw[eb3];push_cast;rw[castRad];nlinarith [pow_nonneg (by positivity:(0:ℝ)≤b) 3])
 refine g.trans ?_
 rw[ZX (by positivity)]
 apply (ZV (by positivity) (by positivity) two_ne_zero).mp
 simp only[mul_pow,ZL (by positivity:(0:ℝ)≤X),ZL (by positivity:(0:ℝ)≤q),eb]
 have h:(X:ℝ)≤512*((q:ℝ)*b^3):=by rw[←castSpan];exact_mod_cast h2
 linarith [show (0:ℝ)≤q*b^3 by positivity]
def Tile (p:ℤ→ Site) (s:ℤ) (q k:ℕ) (W:ℝ) (e f:ℤ):=
 ∃x y:ℤ,E p x (s+rad k)∧E p y (s-rad k)∧
  e≤x∧x≤e+win q k∧f≤y∧y≤f+win q k∧
  60*(spanX q k:ℤ)≤x∧x≤140*(spanX q k:ℤ)∧
  60*(spanX q k:ℤ)≤-y∧-y≤140*(spanX q k:ℤ)∧
  |(e:ℝ)+f|≤W*win q k
def Tile.ok {s u d e f:ℤ} {q k b:ℕ} {W P α:ℝ}
  (T:Tile p s q k W e f) (hp:1≤P) (hq:1≤q) (hk:1≤k)
  (hw:0≤W) (ha:2*W≤(n:ℝ)^α) (hn:1024*spanX q k≤n)
  (prev:(b=0∧u=0∧d=0)∨
   (Tile p s q b W u d∧1≤b∧8*b≤k)):
  (shell P L s q b k (rad k-rad b) (rad k-rad b) u d e f).ok α n:=by
 obtain ⟨x,y,_,_,x1,x2,y1,y2,x3,x4,y3,y4,hz⟩:=T
 obtain ⟨_,hY,hR,hS⟩:=win_facts hq hk
 have pre:rad b < rad k∧0≤u∧u≤4*(spanX q k:ℤ)∧-4*(spanX q k:ℤ)≤d∧d≤0∧
   |(u:ℝ)+d|≤W*win q k:=by
  rcases prev with ⟨rfl,rfl,rfl⟩ | ⟨⟨v,z,_,_,a,c,i,j,l,o,r,t,h⟩,hb,hk8⟩
  ·simp only[rad,pow_succ,Int.cast_zero,mul_zero,zero_add,abs_zero]
   have hr:0 < 64*(k^2*k):=by positivity
   exact ⟨hr,le_rfl,by omega,by omega,le_rfl,by positivity⟩
  have bs:=(win_facts hq hb).2.1
  have sk:512*spanX q b≤ spanX q k:=by
   unfold spanX
   calc
    _=q*(8*b)^3:=by ring
    _≤_:=by gcongr
  have br:rad b < rad k:=by unfold rad;gcongr<;>omega
  exact ⟨br,by omega,by omega,by omega,by omega,h.trans (by unfold win;gcongr;omega)⟩
 obtain ⟨br,a,c,i,j,h⟩:=pre
 apply shell_ok hp hq hk hn (by omega) (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega)
 rw[show ((e:ℝ)-u)-((d:ℝ)-f)=((e:ℝ)+f)-(u+d) by ring]
 refine (abs_sub _ _).trans ((ZY hz h).trans ?_)
 rw[←add_mul,←two_mul]
 gcongr
def Tile.first (H:Run n κ L w p) {s e f:ℤ} {q k:ℕ} {W:ℝ}
  (hs:E p 0 s) (T:Tile p s q k W e f) (hq:1≤q) (hk:1≤k):
  w∈(shell ((n:ℝ)^κ) L s q 0 k (rad k-rad 0) (rad k-rad 0) 0 0 e f).ev:=by
 obtain ⟨x,y,hx,hy,x1,x2,y1,y2,x3,x4,y3,y4,_⟩:=T
 rw[show rad 0=0 by norm_num [rad],Nat.sub_zero]
 have hr:1≤rad k:=Nat.one_le_iff_ne_zero.mpr (by unfold rad;positivity)
 exact seed H hs hy.2 hx.1 hr hr le_rfl le_rfl hq hk ⟨x1,x2,y1,y2⟩ (by omega) (by omega) (by omega) (by omega)
def b_rebase {X N q b k δ:ℕ} (hq:1≤q) (hb:1≤b) (hbk:b≤k)
  (hN:1≤N) (hr:N≤rad k) (hn:1024*spanX q k≤n) (hX:48*spanX q k≤X)
  (hx:X≤256*spanX q k) (hd:δ≤win q b):
  1≤X∧16*win q k≤X∧2*N≤3*X∧X+win q k+δ≤n∧
   (√(q:ℝ)*k)^6*N≤((X:ℝ)/2)^3∧(δ:ℝ)≤(√(q:ℝ)*k)^2:=by
 have hk:=hb.trans hbk
 obtain ⟨_,hY,hR,hS⟩:=win_facts hq hk
 have hW:δ≤win q k:=hd.trans (by unfold win;gcongr)
 refine ⟨by omega,by omega,by omega,by omega,(sg_win hq hk hN hr hX).1,?_⟩
 rw[mul_pow,ZL (by positivity),←castWin]
 exact_mod_cast hW
def addNat {x y:ℤ} (h:x≤y):∃m:ℕ,x+m=y:=⟨(y-x).toNat,by omega⟩
set_option maxHeartbeats 1400000 in
def Tile.next (H:Run n κ L w p) {s e f c a:ℤ} {q k b:ℕ} {W:ℝ}
  (hs:s=-1∨s=0) (T:Tile p s q k W e f) (T':Tile p s q b W c a)
  (hq:1≤q) (hb:1≤b) (hbk:8*b≤k) (hn:1024*spanX q k≤n):
  w∈(shell ((n:ℝ)^κ) L s q b k (rad k-rad b) (rad k-rad b) c a e f).ev:=by
 have hk:1≤k:=by clear*- hbk hb;omega
 obtain ⟨x,y,hx,hy,x1,x2,y1,y2,x3,x4,y3,y4,_⟩:=T
 obtain ⟨u,v,hu,hv,u1,u2,v1,v2,u3,u4,v3,v4,_⟩:=T'
 obtain ⟨_,hY,hR,hS⟩:=win_facts hq hk
 obtain ⟨_,hY',hR',hS'⟩:=win_facts hq hb
 have sk:512*spanX q b≤ spanX q k:=by
  unfold spanX
  calc
   _=q*(8*b)^3:=by ring
   _≤_:=by gcongr
 have br:rad b < rad k:=by unfold rad;gcongr<;>omega
 have bp:1≤rad b:=Nat.one_le_iff_ne_zero.mpr (by unfold rad;positivity)
 let N:=rad k-rad b
 have hN:1≤N:=by dsimp[N];clear*- br;omega
 have hr:N≤rad k:=Nat.sub_le _ _
 let lo:=s-rad b
 let hi:=s+rad b+1
 have en:(N:ℤ)=(rad k:ℤ)-rad b:=Nat.cast_sub br.le
 have hix:hi+N-1=s+rad k:=by dsimp[hi];clear*- en;omega
 have loy:lo-N+1=s-rad k+1:=by dsimp[lo];clear*- en;omega
 let j:=y+(lo-N+1)
 have j0:j=y+(lo-N+1):=rfl
 have lo0:lo=s-rad b:=rfl
 have hi0:hi=s+rad b+1:=rfl
 obtain ⟨m₁,eq1⟩:=addNat (show j≤v+lo by clear*- hN y3 v4 sk hS j0;omega)
 obtain ⟨m₂,eq2⟩:=addNat (show j+m₁+1≤u+(hi-1) by clear*- eq1 lo0 hi0 bp u3 v3;omega)
 obtain ⟨m₃,eq3⟩:=addNat (show j+m₁+1+m₂+1≤x+(hi+N-1) by clear*- eq2 hr hN u4 x3 sk hS;omega)
 obtain ⟨X,hX⟩:=addNat (show v≤u+1 by clear*- u3 v3;omega)
 have hlen:m₁+1+(m₂+1+m₃)+1≤512*spanX q k:=by clear*- eq1 eq2 eq3 j0 en hi0 lo0 hR x4 y4 hS;omega
 have hu':|u|+win q k≤2*n:=by rw[abs_of_nonneg (by clear*- u3;omega:0≤u)];clear*- u4 sk hY hn;omega
 have hhi:|hi-1|≤2*n:=by rw[abs_le];dsimp[hi];clear*- hs hn hR hS sk hR';omega
 have g:=scale_ineq H.env H.lp H.dir (s:=j) (m1:=m₁) (m2:=m₂) (m3:=m₃)
  (lo:=lo) (hi:=hi) (N:=N) (N':=N) (X:=X) (M:=2*rad b)
  (u:=u) (u':=v) (e:=x) (e':=y) (Y:=win q k)
  (H.near _ _) (by change V p y (lo-N+1);rw[loy];exact hy.2)
  (by rw[eq1];exact hv.1) (by rw[eq1,add_assoc];exact hv.2)
  (by rw[eq2];change V p u (hi-1);rw[show hi-1=s+rad b by dsimp[hi];omega];exact hu.1)
  (by rw[eq2,add_assoc,sub_add_cancel];exact hu.2)
  (by rw[eq3];change V p x (hi+N-1);rw[hix];exact hx.1)
  hN hN (by clear*- hX;omega) (by dsimp[lo,hi];omega) (by clear*- hX u3 v3;omega) (by clear*- hX u4 v4 hn sk hS';omega) (by clear*- bp;omega) (by clear*- hR' sk hn;omega)
  hu' hhi (by clear*- y3 hY v4 sk;omega) (by clear*- u4 hY x3 sk;omega)
 obtain ⟨U,hue⟩:=addNat (show u≤x+1 by clear*- u4 x3 sk;omega)
 obtain ⟨D,hde⟩:=addNat (show y≤a+1 by clear*- v2 hY' v4 y3 sk;omega)
 obtain ⟨δ,dc⟩:=addNat u1
 obtain ⟨δ',da⟩:=addNat v1
 have d1:u-δ=c:=by clear*- dc;omega
 have d2:v-δ'=a:=by clear*- da;omega
 have hd:δ≤win q b:=by clear*- dc u2;omega
 have hd':δ'≤win q b:=by clear*- da v2;omega
 have hU:48*spanX q k≤U:=by clear*- hue u4 x3 sk;omega
 have hD:48*spanX q k≤D:=by clear*- hde v4 v2 y3 sk hY';omega
 obtain ⟨a1,a2,a3,a4,a5,a6⟩:=b_rebase hq hb (by clear*- hbk;omega) hN hr hn hU (by clear*- hue u3 x4 hS;omega) hd
 obtain ⟨b1,b2,b3,b4,b5,b6⟩:=b_rebase hq hb (by clear*- hbk;omega) hN hr hn hD (by clear*- hde y4 v1 v3 hS;omega) hd'
 have ga:=base_up H.env (e:=x) (u:=u) (hi:=hi) (X0:=U) (δ:=δ) (g:=√(q:ℝ)*k) (by clear*- hue;omega) hN a1 a2 a3 a4
  (by rw[abs_le];clear*- x3 x4 hn;omega) (by rw[abs_le,hix];clear*- hs hR hS hn;omega) (by positivity) a5 a6
 have gb:=base_down H.env (e':=y) (u':=v) (lo:=lo) (X0:=D) (δ:=δ') (g:=√(q:ℝ)*k) (by clear*- d2 hde;omega) hN b1 b2 b3 b4
  (by rw[abs_le];clear*- y3 y4 hn;omega) (by rw[abs_le,loy];clear*- hs hR hS hn;omega) (by positivity) b5 b6
 rw[d1] at ga
 rw[d2] at gb
 have P:=H.oneP
 have key:=L10 (eb:=e) (eb':=f) (ub:=c) (ub':=a) ⟨x1,x2,y1,y2⟩ g
  (fun z hz=>(ga z hz).trans (L152 hq hb (by clear*- hbk;omega) P hr hU hd))
  (fun z hz=>(gb z hz).trans (L152 hq hb (by clear*- hbk;omega) P hr hD hd'))
 obtain ⟨i,o,l,t,r,q1',key⟩:=key
 refine ⟨i,o,l,t,r,q1',fun z hz=>(key z hz).trans (ZY le_rfl ?_)⟩
 have mm:=midCost (X:=X) hq hb (by clear*- hX u3 v3 hR';omega) (by clear*- hX u4 v4 hS';omega)
 have ae:=fee_err H.lp hlen
 simp only[shell,fee]
 linarith only[ae,ZC mm (by positivity:(0:ℝ)≤(n:ℝ)^κ),
  show 0≤(n:ℝ)^κ*√(q:ℝ)*b by positivity]
def fee_sq {M q b k:ℕ} {P:ℝ} (hL:0 < L) (hq:1≤q) (hk:1≤k)
  (hn:spanX q k≤M):
  (fee P L q b k)^2/win q k+(M:ℝ)^(-(10:ℝ))≤
   4/((q:ℝ)*k^2)+12000000*P^2*(b:ℝ)^2/k^2+30000*k/L:=by
 obtain ⟨hy,hyk,_,hs⟩:=win_facts hq hk
 have hl:=hs.trans hn
 have hmr:(1:ℝ)≤M:=by exact_mod_cast hl
 have hmk:(win q k:ℝ)≤M:=by exact_mod_cast hyk.trans hn
 have z:(M:ℝ)^(-(10:ℝ))≤1/win q k:=by
  calc
   _≤(M:ℝ)^(-(1:ℝ)):=ZM hmr (by norm_num)
   _=1/(M:ℝ):=by rw[Real.rpow_neg (by positivity),Real.rpow_one,one_div]
   _≤_:=by gcongr
 have h:∀a b:ℝ,(1+a+b)^2≤3+3*a^2+3*b^2:=fun a b=>by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-1),sq_nonneg (b-1)]
 unfold fee
 refine (ZY (div_le_div_of_nonneg_right (h _ _) (by positivity)) z).trans_eq ?_
 rw[castWin,castSpan]
 simp only[mul_pow,ZL (show (0:ℝ)≤q by positivity),
  ZL (show (0:ℝ)≤q*k^3/L by positivity)]
 field_simp
 <;>ring
def fee_first {s u d e f:ℤ} {q k N N':ℕ} {P D Z Q:ℝ}
  (hL:0 < L) (hq:1≤q) (hk:1≤k) (hn:spanX q k≤n)
  (hQ:0 < Q) (hz:1000000000≤Z) (hd:Z^20≤D) (h1:Q≤Z^16*q) (h2:(k:ℝ)≤Z^6):
  (shell P L s q 0 k N N' u d e f).val n≤D*(1/Q+1/L):=by
 have z1:1≤Z:=by linarith
 have kd:(1:ℝ)≤k:=by exact_mod_cast hk
 have d0:0≤D:=ZU (by positivity) hd
 refine (fee_sq (P:=P) (b:=0) hL hq hk hn).trans ?_
 simp only[Nat.cast_zero,zero_pow two_ne_zero,mul_zero,zero_div,add_zero]
 rw[mul_add,←mul_div_assoc,←mul_div_assoc,mul_one]
 apply ZY
 ·rw[ZDx (by positivity) hQ]
  calc
   _≤Z^4*(Z^16*q):=mul_le_mul (by exact ZU (by linarith:4≤Z) (le_self_pow₀ z1 (by norm_num))) h1 hQ.le (by positivity)
   _=Z^20*((q:ℝ)*1):=by ring
   _≤_:=by gcongr;exact one_le_pow₀ kd
 ·apply div_le_div_of_nonneg_right _ hL.le
  calc
   _≤Z^14*Z^6:=mul_le_mul ((by linarith:30000≤Z).trans (le_self_pow₀ z1 (by norm_num))) h2 (by positivity) (by positivity)
   _=Z^20:=by ring
   _≤_:=hd
def fee_next {s u d e f:ℤ} {q b k N N':ℕ} {P D Z x t:ℝ}
  (hL:0 < L) (hq:1≤q) (hb:1≤b) (hk:1≤k) (hn:spanX q k≤n)
  (hx:1≤x) (hz:1000000000≤Z) (hd:Z^20≤D) (hP:1≤P) (hp:P≤Z)
  (h1:(k:ℝ)=b*x) (h2:(k:ℝ)=Z^4*t):
  (shell P L s q b k N N' u d e f).val n≤D*((x^2)⁻¹+t/L):=by
 have z1:1≤Z:=by linarith
 have b1:(1:ℝ)≤b:=by exact_mod_cast hb
 have q1:(1:ℝ)≤q:=by exact_mod_cast hq
 have h0:0 < x:=by linarith
 have ht:0≤ t:=by
  by_contra! ht
  linarith [mul_neg_of_pos_of_neg (by positivity:0 < Z^4) ht,ZJ (α:=ℝ) k]
 refine (fee_sq hL hq hk hn).trans ?_
 rw[mul_add,←mul_div_assoc]
 apply ZY
 ·rw[h1]
  calc
   _≤4/(x^2)+12000000*P^2*(b:ℝ)^2/((b:ℝ)*x)^2:=by
        gcongr ?_+_
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact (ZO h0.le (le_mul_of_one_le_left h0.le b1) 2).trans
         (le_mul_of_one_le_left (by positivity) q1)
   _=(4+12000000*P^2)*(x^2)⁻¹:=by field_simp
   _≤_:=by
    apply ZD _ (by positivity)
    calc
     _≤12000004*Z^2:=by nlinarith [one_le_pow₀ z1 (n:=2)]
     _≤Z^18*Z^2:=by gcongr;exact (by linarith:12000004≤Z).trans (le_self_pow₀ z1 (by norm_num))
     _=Z^20:=by ring
     _≤_:=hd
 ·apply div_le_div_of_nonneg_right _ hL.le
  rw[h2,←mul_assoc]
  apply ZD _ ht
  calc
   _≤Z^16*Z^4:=by gcongr;exact (by linarith:30000≤Z).trans (le_self_pow₀ z1 (by norm_num))
   _=Z^20:=by ring
   _≤_:=hd
noncomputable def baseCol (a:ℝ) (Y:ℕ) (i:ℤ):=⌊a+i*Y⌋
def offsetIx {a:ℝ} {Y z:ℕ} {x:ℤ} (hY:1≤Y) (hz:1≤z)
  (hx:|(x:ℝ)-a|≤(z:ℝ)*Y):
  ∃i:ℤ,|i|≤z∧baseCol a Y i≤x∧x≤baseCol a Y i+Y:=by
 have y:(0:ℝ)<Y:=by positivity
 set i:ℤ:=⌊((x:ℝ)-a)/Y⌋
 have e1:=(ZBx y).mp (Int.floor_le (((x:ℝ)-a)/Y))
 have e2:=(div_lt_iff₀ y).mp (Int.lt_floor_add_one (((x:ℝ)-a)/Y))
 have e3:-(z:ℝ)≤((x:ℝ)-a)/Y:=(ZBx y).mpr (by linarith [(abs_le.mp hx).1])
 have e4:((x:ℝ)-a)/Y≤z:=(ZX y).mpr (abs_le.mp hx).2
 refine ⟨i,abs_le.mpr ⟨Int.le_floor.mpr (by push_cast;exact e3),?_⟩,?_,?_⟩
 ·exact_mod_cast ((Int.floor_le _).trans e4:(i:ℝ)≤z)
 ·have h:=Int.floor_le (a+i*Y)
  exact_mod_cast (show (baseCol a Y i:ℝ)≤x by unfold baseCol;linarith)
 ·have h:=Int.lt_floor_add_one (a+i*Y)
  have h':(x:ℝ) < (baseCol a Y i:ℝ)+Y+1:=by unfold baseCol;linarith
  have:x < baseCol a Y i+(Y:ℤ)+1:=by exact_mod_cast h'
  omega
noncomputable def dirVal (q top d:ℕ):ℝ:=d*q/(top:ℝ)
def roundDir {q top:ℕ} {Q:ℝ} (hq:1≤q) (ht:1≤ top)
  (h1:(q:ℝ)≤Q) (h2:Q≤2*q):
  ∃d:ℕ,d≤2*top∧|Q-dirVal q top d|≤(q:ℝ)/top:=by
 let d:=⌊Q*top/q⌋₊
 have qp:(0:ℝ)<q:=by positivity
 have tp:(0:ℝ)< top:=by positivity
 have Qp:0 < Q:=by linarith
 have a:=(ZBx qp).mp (Nat.floor_le (show 0≤Q*top/q by positivity))
 have b:=(div_lt_iff₀ qp).mp (Nat.lt_floor_add_one (Q*top/q))
 have c:(d:ℝ)≤2*top:=by
  apply ZR _ qp
  nlinarith only[a,ZD h2 tp.le]
 refine ⟨d,by exact_mod_cast c,?_⟩
 rw[dirVal,abs_of_nonneg (sub_nonneg.mpr ((ZX tp).mpr a)),sub_le_iff_le_add,
  ←add_div,ZBx tp]
 linarith
def rayFit {q k top z:ℕ} {P Q D a t h:ℝ} (hv:1000000000≤(z:ℝ)) (hp:1≤P)
  (hpz:P≤z) (hk:z^4≤k) (ht:k≤ top) (hq:1≤q)
  (h1:(q:ℝ)≤Q) (h2:Q≤2*q) (he:|Q-D|≤(q:ℝ)/top)
  (hh:4*(k:ℝ)≤h)
  (h3:|t-Q|≤200*P*Q/h)
  (h4:|a/(rad k:ℝ)-t|≤4000*P*t/(4*k)):
  60*(spanX q k:ℝ)≤a-1∧a-1≤140*(spanX q k:ℝ)∧
  |(a-1)-D*rad k|≤(z:ℝ)^2*win q k:=by
 have z1:(1:ℝ)≤z:=by linarith
 have z0:1≤z:=by exact_mod_cast z1
 have k1:1≤k:=(one_le_pow₀ z0).trans hk
 have k4:(z:ℝ)^4≤k:=by exact_mod_cast hk
 have k2:(z:ℝ)^2≤k:=(ZCx z1 (by norm_num:2≤4)).trans k4
 have zk:2000000*(z:ℝ)≤k:=ZU (by nlinarith only[hv]) k2
 have kp:(0:ℝ) < k:=by positivity
 have qp:(0:ℝ) < q:=by positivity
 have hp':0 < h:=by linarith
 have qt:|t-Q|≤200*(z:ℝ)*q/k:=h3.trans (by
  rw[ZDx hp' kp]
  calc
   _≤200*(z:ℝ)*(2*q)*k:=by gcongr;linarith
   _≤_:=by linarith only[ZC (show 2*(k:ℝ)≤h by linarith) (by positivity:(0:ℝ)≤200*z*q)])
 have ht3:t≤3*q:=by
  have c:200*(z:ℝ)*q/k≤q:=(ZX kp).mpr
   (by linarith only[ZD (by linarith:200*(z:ℝ)≤k) qp.le])
  linarith [(abs_le.mp qt).2]
 have hA:|a/(rad k:ℝ)-Q|≤4000*(z:ℝ)*q/k:=by
  have h7:4000*P*t/(4*k)≤3000*(z:ℝ)*q/k:=by
   have g:=(ZC ht3 (by linarith:0≤P)).trans
    (ZD hpz (by positivity))
   rw[ZDx (by positivity) kp]
   linarith only[ZD g kp.le]
  refine (abs_sub_le _ t _).trans ((ZY (h4.trans h7) qt).trans ?_)
  rw[←add_div];apply div_le_div_of_nonneg_right _ kp.le;linarith [show (0:ℝ)≤z*q by positivity]
 have hR:0 < (rad k:ℝ):=by rw[castRad];positivity
 have hB:|a-Q*rad k|≤256000*(z:ℝ)*win q k:=by
  rw[show a-Q*rad k=(a/(rad k:ℝ)-Q)*rad k by field_simp,abs_mul,abs_of_pos hR]
  refine (ZD hA hR.le).trans_eq ?_
  rw[castRad,castWin];field_simp;ring
 have ws:(win q k:ℝ)*k=spanX q k:=by rw[castSpan,castWin];ring
 have w1:(1:ℝ)≤win q k:=by exact_mod_cast (win_facts hq k1).1
 have zw:256000*(z:ℝ)*win q k≤ spanX q k:=by
  rw[←ws,mul_comm];gcongr;linarith
 have r1:=ZD h1 hR.le
 have r2:=ZD h2 hR.le
 rw[show (q:ℝ)*rad k=64*spanX q k by rw[castRad,castSpan];ring] at r1
 rw[show 2*(q:ℝ)*rad k=128*spanX q k by rw[castRad,castSpan];ring] at r2
 have s1:(1:ℝ)≤ spanX q k:=by exact_mod_cast (win_facts hq k1).2.2.2
 refine ⟨by linarith [(abs_le.mp hB).1],by linarith [(abs_le.mp hB).2],?_⟩
 have hD:|Q*rad k-D*rad k|≤64*win q k:=by
  rw[←sub_mul,abs_mul,abs_of_pos hR]
  have ee:|Q-D|≤(q:ℝ)/k:=he.trans (by gcongr)
  refine (ZD ee hR.le).trans_eq ?_
  rw[castRad,castWin];field_simp
 have hC:=(abs_sub_le a (Q*rad k) (D*rad k)).trans (ZY hB hD)
 have hZ:256000*(z:ℝ)+65≤(z:ℝ)^2:=by nlinarith only[hv]
 rw[abs_le]
 constructor<;>linarith only[(abs_le.mp hC).1,(abs_le.mp hC).2,w1,
  ZD hZ (by positivity:(0:ℝ)≤win q k)]
noncomputable def anchors (q k:ℕ) (D:ℝ) (a:ℤ×ℤ):ℤ×ℤ:=
 (baseCol (D*rad k) (win q k) a.1,baseCol (-(D*rad k)) (win q k) a.2)
set_option maxHeartbeats 1200000 in
def chooseTile (H:Run n κ L w p) {A B I J m q k z top:ℕ} {s:ℤ} {D:ℝ}
  (F:Frame p m s A B I J) (hm:1≤ m) (hn:n=16*m)
  (hv:1000000000≤(z:ℝ)) (hpz:(n:ℝ)^κ≤z) (hk:z^4≤k) (ht:k≤ top)
  (hq:1≤q) (hnk:65536*spanX q k≤n)
  (h1:(q:ℝ)≤((A:ℝ)+B)/(I+J)) (h2:((A:ℝ)+B)/(I+J)≤2*q)
  (he:|((A:ℝ)+B)/(I+J)-D|≤(q:ℝ)/top):
  ∃a:ℤ×ℤ,|a.1|≤(z:ℤ)^2∧|a.2|≤(z:ℤ)^2∧
   Tile p s q k (4*(z:ℝ)^2) (anchors q k D a).1 (anchors q k D a).2:=by
 have fp:=F.i
 have fq:=F.j
 have qa:A+B≤2*q*(I+J):=by
  exact_mod_cast (ZX (by positivity:(0:ℝ) < I+J)).mp h2
 have sa:=F.al
 have sb:=F.bl
 have sc:=F.ah
 have sd:=F.bh
 have sf:=F.flat
 have hz:1≤z:=by exact_mod_cast (by linarith:(1:ℝ)≤z)
 have k1:1≤k:=(one_le_pow₀ hz).trans hk
 have hr:1≤rad k:=Nat.one_le_iff_ne_zero.mpr (by unfold rad;positivity)
 have r1:8*rad k≤I+J:=by
  apply le_of_mul_le_mul_left _ (show 0 < q by omega)
  simp only[spanX,rad] at*
  rw[mul_assoc 2] at qa
  rw[←mul_assoc 8,mul_comm q,mul_assoc,mul_comm (k^3)]
  omega
 have e:(rad k:ℝ)^(1/3:ℝ)=4*k:=by
  rw[castRad,show 64*(k:ℝ)^3=(4*k)^3 by ring,cubeRoot (by positivity)]
 have eh:4*(k:ℝ)≤((I:ℝ)+J)^(1/3:ℝ):=by
  rw[←e]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact_mod_cast (show rad k≤I+J by omega)
 have kz:(z:ℝ)^2≤k:=(ZCx (by linarith:(1:ℝ)≤z) (by norm_num:2≤4)).trans (by exact_mod_cast hk)
 have big:200000*(n:ℝ)^κ≤4*k:=by nlinarith only[hpz,hv,kz]
 obtain ⟨⟨ri,rj⟩,⟨la,la'⟩,⟨lb,lb'⟩⟩:=ratioFrame H F (by omega) (big.trans eh)
 have hbig:=big.trans_eq e.symm
 obtain ⟨u,_,_,eu,hu⟩:=trace H F.edge F.loc F.b fq (by omega) (by omega) lb true F.high hr (by omega) hbig
 obtain ⟨v,_,_,ev,hv'⟩:=trace H F.edge F.loc F.a fp (by omega) (by omega) la false F.low hr (by omega) hbig
 rw[e] at hu hv'
 obtain ⟨up,uq,ue⟩:=rayFit hv H.oneP hpz hk ht hq h1 h2 he eh lb' hu
 obtain ⟨vp,vq,ve⟩:=rayFit hv H.oneP hpz hk ht hq h1 h2 he eh la' hv'
 have y1:=(win_facts hq k1).1
 have z1:=one_le_pow₀ (n:=2) hz
 obtain ⟨a,ha,ax,ay⟩:=offsetIx (x:=(u:ℤ)-1) (a:=D*rad k) y1 z1 (by push_cast;exact ue)
 obtain ⟨b,hb,bx,by'⟩:=offsetIx (x:=1-(v:ℤ)) (a:=-(D*rad k)) y1 z1
  (by push_cast;rw[show 1-(v:ℝ) - -(D*rad k)=-((v-1)-D*rad k) by ring,abs_neg];exact ve)
 refine ⟨(a,b),by simpa using ha,by simpa using hb,_,_,eu,ev,ax,ay,bx,by',by exact_mod_cast up,
  by exact_mod_cast uq,?_,?_,?_⟩
 ·rw[neg_sub];exact_mod_cast vp
 ·rw[neg_sub];exact_mod_cast vq
 simp only[anchors]
 have a1:=(Int.cast_le (R:=ℝ)).mpr ax
 have a2:=(Int.cast_le (R:=ℝ)).mpr ay
 have b1:=(Int.cast_le (R:=ℝ)).mpr bx
 have b2:=(Int.cast_le (R:=ℝ)).mpr by'
 push_cast at a1 a2 b1 b2
 have y2:(win q k:ℝ)≤(z:ℝ)^2*win q k:=le_mul_of_one_le_left (by positivity) (by exact_mod_cast z1)
 rw[abs_le]
 constructor<;>linarith only[a1,a2,b1,b2,y2,(abs_le.mp ue).1,(abs_le.mp ue).2,
  (abs_le.mp ve).1,(abs_le.mp ve).2,show (0:ℝ)≤win q k by positivity]
def levelK (x z j:ℕ):=z^4*x^j
def limitK (n x z q j:ℕ):=65536*spanX q (levelK x z j)≤n
noncomputable def tax (n:ℕ) (a:ℝ):=(n:ℝ)^(1024*a)
structure Params (n m z x B:ℕ) (a L:ℝ):Prop where
 hn:n=16*m
 hm:1≤ m
 hz:1000000000≤z
 hx:z^100≤x
 hb:n < x^B
 ha:0 < a
 hP:(n:ℝ)^(a/1024)≤z
 ht:(z:ℝ)^100≤(n:ℝ)^a
 htn:(n:ℝ)^a≤n
 hl:48*(n:ℝ)^(1/3:ℝ)≤L
variable {m z x B q j:ℕ} {a:ℝ}
def Params.z1 (S:Params n m z x B a L):1≤z:=by have:=S.hz;omega
def Params.z9 (S:Params n m z x B a L):1000000000≤(z:ℝ):=by exact_mod_cast S.hz
def Params.x8 (S:Params n m z x B a L):8≤x:=
 ZU (by have:=S.hz;omega:8≤z) ((le_self_pow₀ S.z1 (by norm_num)).trans S.hx)
def Params.x1 (S:Params n m z x B a L):1≤x:=ZU (by norm_num) S.x8
def Params.n1 (S:Params n m z x B a L):1≤n:=by have:=S.hn;have:=S.hm;omega
def Params.tax100 (S:Params n m z x B a L):(z:ℝ)^100≤ tax n a:=
 S.ht.trans (ZM (by exact_mod_cast S.n1) (by linarith [S.ha]))
def Params.tax20 (S:Params n m z x B a L):(z:ℝ)^20≤ tax n a:=
 (ZCx (by exact_mod_cast S.z1:(1:ℝ)≤z) (by norm_num:20≤100)).trans S.tax100
def Params.tax1 (S:Params n m z x B a L):1≤ tax n a:=
 (one_le_pow₀ (by exact_mod_cast S.z1:(1:ℝ)≤z)).trans S.tax20
def Params.zn (S:Params n m z x B a L):z^100≤n:=by exact_mod_cast S.ht.trans S.htn
def Params.lp (S:Params n m z x B a L):0 < L:=
 lt_of_lt_of_le (by have:=S.n1;positivity) S.hl
def Params.k0 (S:Params n m z x B a L) (j:ℕ):z^4≤levelK x z j:=
 Nat.le_mul_of_pos_right _ (one_le_pow₀ S.x1)
def Params.k1 (S:Params n m z x B a L) (j:ℕ):1≤levelK x z j:=
 (one_le_pow₀ S.z1).trans (S.k0 j)
def Params.kmono (S:Params n m z x B a L):Monotone (levelK x z):=by
 intro i j hij
 unfold levelK
 have:=S.x1
 gcongr
def level_succ (x z j:ℕ):levelK x z (j+1)=levelK x z j*x:=by
 rw[levelK,levelK,pow_succ x,mul_assoc]
def Params.stepK (S:Params n m z x B a L) (j:ℕ):8*levelK x z j≤levelK x z (j+1):=by
 rw[level_succ,mul_comm 8];gcongr;exact S.x8
def Params.fits (S:Params n m z x B a L) {J:ℕ}
  (h:limitK n x z q J) (hj:j≤J):65536*spanX q (levelK x z j)≤n:=by
 refine ZU ?_ h
 unfold spanX
 gcongr
 exact S.kmono hj
def limitNorm (x z q j:ℕ):65536*spanX q (levelK x z j)=65536*z^12*(q*x^(3*j)):=by
 unfold spanX levelK
 rw[mul_pow,←pow_mul,mul_comm 3 j,pow_mul]
 ring
def Params.chooseJ (S:Params n m z x B a L) (hq:1≤q) (h:limitK n x z q 0):
  ∃J:ℕ,J < B∧limitK n x z q J∧n≤q*x^(3*J+1024)∧q*x^(3*J)≤n:=by
 classical
 let l:=(ZH (B+1)).filter (limitK n x z q)
 have ne:l.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨by simp,h⟩⟩
 let J:=l.max' ne
 have hj:limitK n x z q J:=(Finset.mem_filter.mp (l.max'_mem ne)).2
 have hx:=S.x1
 have hz:=S.z1
 have h2:q*x^(3*J)≤n:=by
  unfold limitK at hj;rw[limitNorm] at hj
  exact ZU (Nat.le_mul_of_pos_left _ (by positivity)) hj
 have hu:J < B:=by
  by_contra! hh
  have:x^B≤q*x^(3*J):=
   (ZCx hx (show B≤3*J by omega)).trans (Nat.le_mul_of_pos_left _ hq)
  exact (not_le.mpr S.hb) (this.trans h2)
 refine ⟨J,hu,hj,?_,h2⟩
 have h3:¬limitK n x z q (J+1):=fun he=>by
  have hh:J+1≤J:=Finset.le_max' l _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),he⟩)
  omega
 unfold limitK at h3;rw[limitNorm] at h3
 have hx1:65536*z^12≤x:=
  calc
   _≤z*z^12:=by gcongr;have:=S.hz;omega
   _=z^13:=by ring
   _≤x:=(ZCx hz (by norm_num:13≤100)).trans S.hx
 calc
  n≤_:=(lt_of_not_ge h3).le
  _≤x*(q*x^(3*(J+1))):=Nat.mul_le_mul_right _ hx1
  _=q*x^(3*(J+1)+1):=by rw[pow_succ];ring
  _≤_:=by apply Nat.mul_le_mul_left;apply ZCx hx;omega
def seedK (z:ℕ):=16*z^4
def seedQ (m z:ℕ):=m/rad (seedK z)
def smallRad (S:Params n m z x B a L):
  65536*z^12≤rad (seedK z)∧rad (seedK z)≤z^13∧1≤ seedK z∧seedK z≤z^6:=by
 have h:=S.hz
 have h1:=S.z1
 rw[show rad (seedK z)=262144*z^12 by unfold rad seedK;ring]
 refine ⟨by omega,?_,Nat.one_le_iff_ne_zero.mpr (by unfold seedK;positivity),?_⟩
 ·rw[pow_succ z 12,mul_comm (z^12)];gcongr;omega
 ·unfold seedK
  calc
   _≤z*z^4:=by gcongr;omega
   _=z^5:=by ring
   _≤_:=ZCx h1 (by norm_num)
def smallDim (S:Params n m z x B a L):
  1≤ seedQ m z∧rad (seedK z)≤win (seedQ m z) (seedK z)∧
  64*spanX (seedQ m z) (seedK z)≤ m∧m≤128*spanX (seedQ m z) (seedK z)∧
  n≤z^16*seedQ m z:=by
 obtain ⟨h0,h1,h2,h3⟩:=smallRad S
 set k:=seedK z
 set q:=seedQ m z
 have hz:=S.z1
 have hm:=S.hn
 have hr:1≤rad k:=Nat.one_le_iff_ne_zero.mpr (by unfold rad;positivity)
 have he:rad k*rad k≤ m:=by
  have hc:16*rad k*rad k≤n:=
   calc
    _≤z*z^13*z^13:=by gcongr;have:=S.hz;omega
    _=z^27:=by ring
    _≤_:=(ZCx hz (by norm_num:27≤100)).trans S.zn
  rw[mul_assoc] at hc;omega
 have hq:rad k≤q:=(Nat.le_div_iff_mul_le hr).mpr he
 have hv:1≤q:=hr.trans hq
 have hm1:q*rad k≤ m:=Nat.div_mul_le_self _ _
 have hm2:m≤2*(q*rad k):=by
  have ht:m < (q+1)*rad k:=Nat.lt_mul_div_succ _ hr |>.trans_eq (mul_comm _ _)
  rw[add_mul,one_mul] at ht
  have:rad k≤q*rad k:=Nat.le_mul_of_pos_left _ hv
  omega
 have hrq:q*rad k=64*spanX q k:=by unfold rad spanX;ring
 refine ⟨hv,hq.trans (Nat.le_mul_of_pos_right _ (by positivity:0 < k^2)),hrq ▸ hm1,by omega,?_⟩
 calc
  n≤32*(q*rad k):=by omega
  _≤z*(q*z^13):=by gcongr;have:=S.hz;omega
  _=z^14*q:=by ring
  _≤_:=by gcongr;norm_num
noncomputable def smallBlk (n m z:ℕ) (a L:ℝ) (s:ℤ) (I J:ℕ):Blk:=
 shell ((n:ℝ)^(a/1024)) L s (seedQ m z) 0 (seedK z) J I 0 0 ((m:ℤ)-win (seedQ m z) (seedK z)) (-(m:ℤ))
def smallHit (S:Params n m z x B a L) (H:Run n (a/1024) L w p)
  {s:ℤ} {A C I J:ℕ} (F:Frame p m s A C I J) (hs:I+J≤65536*z^12)
  (hq:1≤q) (hqn:q≤n):
  (smallBlk n m z a L s I J).ok a n∧w∈(smallBlk n m z a L s I J).ev∧
  (smallBlk n m z a L s I J).val n≤ tax n a*(1/q+1/L):=by
 obtain ⟨h0,h1,h2,h3⟩:=smallRad S
 obtain ⟨h4,h5,h6,h7,h8⟩:=smallDim S
 have h9:=(win_facts h4 h2).2.1
 have hn:=S.hn
 have hz:=S.z1
 have hz1:(I:ℝ)+J≤(n:ℝ)^a:=ZU
  (by exact_mod_cast ((hs.trans h0).trans h1).trans (ZCx hz (by norm_num:13≤100))) S.ht
 have hi:=F.i
 have hj:=F.j
 unfold smallBlk
 refine ⟨shell_ok H.oneP h4 h2 (by omega) hj hi (by omega) (.inr ⟨by linarith,by linarith⟩)
  (by omega) (by omega) (by omega) ?_,?_,fee_first H.lp h4 h2 (by omega) (by positivity)
  S.z9 S.tax20 (by exact_mod_cast hqn.trans h8) (by exact_mod_cast h3)⟩
 ·push_cast
  rw[show (m:ℝ)-win (seedQ m z) (seedK z)-0-(0- -m)=-(win (seedQ m z) (seedK z):ℝ) by ring,abs_neg,abs_of_nonneg (by positivity)]
  apply le_mul_of_one_le_left (by positivity)
  exact (one_le_pow₀ (by exact_mod_cast hz:(1:ℝ)≤z)).trans S.ht
 have al:=F.al
 have ah:=F.ah
 have bl:=F.bl
 have bh:=F.bh
 have lo:=F.low
 have hi':=F.high
 simp only[Tip,Bool.false_eq_true,if_false,if_true] at lo hi'
 rw[show s+1-I=s-I+1 by ring] at lo
 exact seed H F.edge lo hi' hj hi (by omega) (by omega) h4 h2
  ⟨by omega,by omega,by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)
structure Legit (n q x J:ℕ) (a L:ℝ) (b:ℕ→ Blk):Prop where
 ok:∀j≤J,(b j).ok a n
 sep:∀i≤J,∀j < i,Disjoint (b j).rows (b i).rows
 first:(b 0).val n≤ tax n a*(1/q+1/L)
 next:∀j < J,(b (j+1)).val n≤ tax n a*((((x:ℝ)^2)⁻¹)+(x:ℝ)^(j+1)/L)
def Hits (w:Field) (J:ℕ) (b:ℕ→ Blk):=∀j≤J,w∈(b j).ev
noncomputable def ladder (n z x q:ℕ) (a L:ℝ) (s:ℤ) (g:ℕ→ℤ×ℤ) (j:ℕ):Blk:=
 let k:=levelK x z j
 let r:=if j=0 then 0 else levelK x z (j-1)
 let t:=if j=0 then (0,0) else g (j-1)
 shell ((n:ℝ)^(a/1024)) L s q r k (rad k-rad r) (rad k-rad r) t.1 t.2 (g j).1 (g j).2
def ladder_sep (S:Params n m z x B a L) (q:ℕ) (s:ℤ) (g:ℕ→ℤ×ℤ) {j i:ℕ} (h:j < i):
  Disjoint (ladder n z x q a L s g j).rows (ladder n z x q a L s g i).rows:=by
 cases i with
 | zero=>omega
 | succ i=>
  have r1:rad (if j=0 then 0 else levelK x z (j-1))≤rad (levelK x z j):=by
   unfold rad
   gcongr
   split
   ·omega
   ·exact S.kmono (Nat.sub_le _ _)
  have r2:rad (levelK x z j)≤rad (levelK x z i):=by
   unfold rad;gcongr;exact S.kmono (by omega)
  have r3:rad (levelK x z i)≤rad (levelK x z (i+1)):=by
   unfold rad;gcongr;exact S.kmono (by omega)
  simp only[Set.disjoint_left,ladder,Blk.rows,shell,blockRows,Set.mem_union,Set.mem_Icc,
   Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  intro t u v
  omega
set_option maxHeartbeats 800000 in
def ladderHit (S:Params n m z x B a L) (H:Run n (a/1024) L w p)
  (hq:1≤q) {s:ℤ} (hs:s=-1∨s=0) (he:E p 0 s)
  {J:ℕ} (hJ:limitK n x z q J) (g:ℕ→ℤ×ℤ)
  (hg:∀j≤J,Tile p s q (levelK x z j) (4*(z:ℝ)^2) (g j).1 (g j).2):
  Legit n q x J a L (ladder n z x q a L s g)∧Hits w J (ladder n z x q a L s g):=by
 have hz:(1:ℝ)≤z:=by exact_mod_cast S.z1
 have hz9:=S.z9
 have ht:2*(4*(z:ℝ)^2)≤(n:ℝ)^a:=
  calc
   _≤(z:ℝ)^3:=by nlinarith only[ZW (by linarith:(0:ℝ)≤z-8) (sq_nonneg (z:ℝ))]
   _≤_:=(ZCx hz (by norm_num:3≤100)).trans S.ht
 have fit:∀j≤J,1024*spanX q (levelK x z j)≤n:=fun j hj=>by have:=S.fits hJ hj;omega
 have ok:∀j≤J,(ladder n z x q a L s g j).ok a n∧w∈(ladder n z x q a L s g j).ev:=by
  intro j hj
  have T:=hg j hj
  have k1:=S.k1 j
  have hk:=fit j hj
  cases j with
  | zero=>
   simp only[ladder,if_true]
   exact ⟨T.ok H.oneP hq k1 (by positivity) ht hk (.inl ⟨rfl,rfl,rfl⟩),Tile.first H he T hq k1⟩
  | succ j=>
   have T':=hg j (by omega)
   have b1:=S.k1 j
   have b8:=S.stepK j
   simp only[ladder,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
   exact ⟨T.ok H.oneP hq k1 (by positivity) ht hk (.inr ⟨T',b1,b8⟩),Tile.next H hs T T' hq b1 b8 hk⟩
 refine ⟨⟨fun j hj=>(ok j hj).1,fun _ _ _ hij=>ladder_sep S q s g hij,?_,?_⟩,fun j hj=>(ok j hj).2⟩
 ·simp only[ladder,if_true]
  apply fee_first S.lp hq (S.k1 0) (by have:=fit 0 (by omega);omega) (by positivity) hz9 S.tax20
  ·exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hz)
  ·simp only[levelK,pow_zero,mul_one,Nat.cast_pow]
   exact ZCx hz (by norm_num)
 ·intro j hj
  simp only[ladder,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  apply fee_next S.lp hq (S.k1 j) (S.k1 (j+1)) (by have:=fit (j+1) hj;omega)
   (by exact_mod_cast S.x1) hz9 S.tax20 H.oneP S.hP
  ·rw[level_succ,Nat.cast_mul]
  ·simp only[levelK,Nat.cast_mul,Nat.cast_pow]
abbrev Slot (z:ℕ):=Fin (2*z^14+1)
abbrev Tag (z x J:ℕ):=
 Bool×Fin (2*levelK x z J+1)×(Fin (J+1)→ Slot z×Slot z)
def readS (s:Bool):ℤ:=if s then 0 else -1
def readS_surj {s:ℤ} (hs:s=-1∨s=0):∃b,readS b=s:=by
 rcases hs with rfl|rfl
 ·exact ⟨false,rfl⟩
 ·exact ⟨true,rfl⟩
def wordZ {z:ℕ} (v:Slot z×Slot z):ℤ×ℤ:=
 ((v.1.val:ℤ)-(z:ℤ)^14,(v.2.val:ℤ)-(z:ℤ)^14)
def word1 {i:ℤ} (hi:|i|≤(z:ℤ)^14):∃b:Slot z,(b.val:ℤ)-(z:ℤ)^14=i:=by
 rw[abs_le] at hi
 have e:(z:ℤ)^14=(z^14:ℕ):=by push_cast;rfl
 refine ⟨⟨(i+(z:ℤ)^14).toNat,by omega⟩,?_⟩
 dsimp;omega
def wordZ_surj {u:ℤ×ℤ} (h:|u.1|≤(z:ℤ)^14) (h':|u.2|≤(z:ℤ)^14):
  ∃b:Slot z×Slot z,wordZ b=u:=by
 obtain ⟨v,hv⟩:=word1 h
 obtain ⟨w,hw⟩:=word1 h'
 exact ⟨(v,w),Prod.ext hv hw⟩
noncomputable def upperBlocks (n z x q J:ℕ) (a L:ℝ) (t:Tag z x J):ℕ→ Blk:=
 ladder n z x q a L (readS t.1) fun j=>
  anchors q (levelK x z j) (dirVal q (levelK x z J) t.2.1.val)
   (if h:j < J+1 then wordZ (t.2.2 ⟨j,h⟩) else (0,0))
noncomputable def lowerBlocks (n m z x:ℕ) (a L:ℝ) (t:Tag z x 0) (_:ℕ):Blk:=
 let v:=wordZ (t.2.2 0)
 smallBlk n m z a L (readS t.1) v.1.toNat v.2.toNat
def coverFew (S:Params n m z x B a L) (H:Run n (a/1024) L w p)
  {s:ℤ} {A C I J:ℕ} (F:Frame p m s A C I J) (hs:I+J≤65536*z^12)
  (hq:1≤q) (hqn:q≤n):
  ∃t:Tag z x 0,Legit n q x 0 a L (lowerBlocks n m z x a L t)∧Hits w 0 (lowerBlocks n m z x a L t):=by
 obtain ⟨b,rfl⟩:=readS_surj F.loc
 have h14:=((hs.trans (smallRad S).1).trans (smallRad S).2.1).trans (ZCx S.z1 (by norm_num:13≤14))
 obtain ⟨v,hv⟩:=wordZ_surj (z:=z) (u:=((I:ℤ),(J:ℤ)))
  (by simp only[Nat.abs_cast];exact_mod_cast (by omega:I≤z^14))
  (by simp only[Nat.abs_cast];exact_mod_cast (by omega:J≤z^14))
 obtain ⟨ho,hh,hc⟩:=smallHit S H F hs hq hqn
 refine ⟨(b,0,fun _=>v),⟨fun j _=>?_,fun i hi j hj=>by omega,?_,fun j hj=>by omega⟩,fun j _=>?_⟩
 ·simpa only[lowerBlocks,hv,Int.toNat_natCast] using ho
 ·simpa only[lowerBlocks,hv,Int.toNat_natCast] using hc
 ·simpa only[lowerBlocks,hv,Int.toNat_natCast] using hh
def coverMany (S:Params n m z x B a L) (H:Run n (a/1024) L w p)
  {s:ℤ} {A C I R J:ℕ} (F:Frame p m s A C I R) (hJ:limitK n x z q J)
  (hq:1≤q) (h1:(q:ℝ)≤((A:ℝ)+C)/(I+R)) (h2:((A:ℝ)+C)/(I+R)≤2*q):
  ∃t:Tag z x J,Legit n q x J a L (upperBlocks n z x q J a L t)∧Hits w J (upperBlocks n z x q J a L t):=by
 obtain ⟨b,rfl⟩:=readS_surj F.loc
 obtain ⟨d,hd,he⟩:=roundDir hq (S.k1 J) h1 h2
 let D:=dirVal q (levelK x z J) d
 have hz:=ZCx (by exact_mod_cast S.z1:(1:ℤ)≤z) (by norm_num:2≤14)
 have key:∀j:Fin (J+1),∃v:Slot z×Slot z,
   Tile p (readS b) q (levelK x z j.val) (4*(z:ℝ)^2)
    (anchors q (levelK x z j.val) D (wordZ v)).1 (anchors q (levelK x z j.val) D (wordZ v)).2:=by
  intro j
  have hj:=Nat.le_of_lt_succ j.isLt
  obtain ⟨u,ui,uj,tu⟩:=chooseTile H F S.hm S.hn S.z9 S.hP (S.k0 j) (S.kmono hj)
   hq (S.fits hJ hj) h1 h2 he
  obtain ⟨v,rfl⟩:=wordZ_surj (ui.trans hz) (uj.trans hz)
  exact ⟨v,tu⟩
 choose v hv using key
 refine ⟨(b,⟨d,by omega⟩,v),ladderHit S H hq F.loc F.edge hJ _ ?_⟩
 intro j hj
 simpa only[dif_pos (show j < J+1 by omega)] using hv ⟨j,by omega⟩
def tagCount (S:Params n m z x B a L) {J:ℕ} (hj:J≤B):
  (Fintype.card (Tag z x J):ℝ)≤ tax n a^(B+2)*(x:ℝ)^J:=by
 have hz:=S.z9
 have hz1:(1:ℝ)≤z:=by linarith
 have hx:(1:ℝ)≤x:=by exact_mod_cast S.x1
 have k1:(1:ℝ)≤levelK x z J:=by exact_mod_cast S.k1 J
 have c1:2*(2*(levelK x z J:ℝ)+1)≤ tax n a*(x:ℝ)^J:=
  calc
   _≤(z:ℝ)*levelK x z J:=by nlinarith
   _=(z:ℝ)^5*x^J:=by unfold levelK;push_cast;ring
   _≤_:=ZD ((ZCx hz1 (by norm_num:5≤100)).trans S.tax100) (by positivity)
 have c2:(2*(z:ℝ)^14+1)*(2*(z:ℝ)^14+1)≤ tax n a:=by
  have h:2*(z:ℝ)^14+1≤(z:ℝ)^15:=by
   rw[pow_succ' _ 14];nlinarith [one_le_pow₀ (n:=14) hz1]
  calc
   _≤(z:ℝ)^15*z^15:=by gcongr
   _=(z:ℝ)^30:=by ring
   _≤_:=(ZCx hz1 (by norm_num:30≤100)).trans S.tax100
 simp only[Tag,Slot,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin,
  Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow]
 rw[←mul_assoc]
 refine (mul_le_mul c1 (ZO (by positivity) c2 (J+1)) (by positivity) (by have:=S.tax1;positivity)).trans ?_
 rw[mul_right_comm,←pow_succ']
 exact ZD (ZCx S.tax1 (by omega)) (by positivity)
def Demand (n m z x q:ℕ) (a L:ℝ) (w:Field):Prop:=
 ∃p s A C I R,Run n (a/1024) L w p∧Frame p m s A C I R∧
  ((limitK n x z q 0∧q*(I+R)≤A+C∧A+C≤2*q*(I+R))∨
   (¬ limitK n x z q 0∧q≤n∧n≤2*q∧I+R≤65536*z^12))
def Group (n m z x B q:ℕ) (a L:ℝ) (J T:ℕ) (b:ℕ→ℕ→ Blk):=
 (∀w,Demand n m z x q a L w→∃t < T,Hits w J (b t))∧
 (0 < T→ J≤B∧(T:ℝ)≤ tax n a^(B+2)*(x:ℝ)^J∧
  n≤q*x^(3*J+1024)∧q*x^(3*J)≤n∧∀t < T,Legit n q x J a L (b t))
def tabulate (S:Params n m z x B a L) {J:ℕ}
  (hj:J≤B) (h1:n≤q*x^(3*J+1024)) (h2:q*x^(3*J)≤n)
  (g:Tag z x J→ℕ→ Blk)
  (hc:∀w,Demand n m z x q a L w→∃t,Legit n q x J a L (g t)∧Hits w J (g t)):
  ∃T b,Group n m z x B q a L J T b:=by
 classical
 let l:=Finset.univ.filter fun t=>Legit n q x J a L (g t)
 let b:ℕ→ℕ→ Blk:=fun i=>if h:i < l.card then g (l.equivFin.symm ⟨i,h⟩).1 else g default
 refine ⟨l.card,b,?_,fun _=>⟨hj,?_,h1,h2,?_⟩⟩
 ·intro w hw
  obtain ⟨t,ht,hh⟩:=hc w hw
  let v:↥l:=⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  refine ⟨(l.equivFin v).val,(l.equivFin v).isLt,?_⟩
  simpa only[b,dif_pos (l.equivFin v).isLt,Fin.eta,Equiv.symm_apply_apply] using hh
 ·exact ZU (by exact_mod_cast Finset.card_le_univ l) (tagCount S hj)
 ·intro t ht
  simp only[b,dif_pos ht]
  exact (Finset.mem_filter.mp (l.equivFin.symm ⟨t,ht⟩).2).2
def makeGroup (S:Params n m z x B a L) (hq:1≤q):
  ∃J T b,Group n m z x B q a L J T b:=by
 by_cases h:limitK n x z q 0
 ·obtain ⟨J,hj,fit,h1,h2⟩:=S.chooseJ hq h
  refine ⟨J,tabulate S hj.le h1 h2 (upperBlocks n z x q J a L) ?_⟩
  rintro w ⟨p,s,A,C,I,R,H,F,hc⟩
  obtain ⟨_,l,u⟩:=hc.resolve_right (fun e=>e.1 h)
  have:=F.i
  have y:(0:ℝ) < I+R:=by positivity
  exact coverMany S H F fit hq ((ZBx y).mpr (by exact_mod_cast l))
   ((ZX y).mpr (by exact_mod_cast u))
 by_cases hf:q≤n∧n≤2*q
 ·have h1:n≤q*x^(3*0+1024):=by
   rw[mul_comm]
   exact hf.2.trans (Nat.mul_le_mul_right _ ((by have:=S.x8;omega:2≤x).trans
    (le_self_pow₀ S.x1 (by norm_num))))
  refine ⟨0,tabulate S (by omega) h1 (by simpa using hf.1) (lowerBlocks n m z x a L) ?_⟩
  rintro w ⟨p,s,A,C,I,R,H,F,hc⟩
  exact coverFew S H F (hc.resolve_left (fun e=>h e.1)).2.2.2 hq hf.1
 refine ⟨0,0,fun _ _=>smallBlk n m z a L 0 1 1,?_,by omega⟩
 rintro w ⟨p,s,A,C,I,R,H,F,hc⟩
 obtain ⟨_,h1,h2,_⟩:=hc.resolve_left (fun e=>h e.1)
 exact (hf ⟨h1,h2⟩).elim
def dyadic {t X Y:ℕ} (hy:1≤Y) (h:Y≤X) (ht:X≤2^t):
  ∃i < t+1,2^i*Y≤X∧X≤2*2^i*Y:=by
 let l:=(ZH (t+1)).filter (fun i=>2^i*Y≤X)
 have ne:l.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨by simp,by simpa using h⟩⟩
 let i:=l.max' ne
 obtain ⟨hl,h1⟩:=Finset.mem_filter.mp (l.max'_mem ne)
 have hi:i < t+1:=Finset.mem_range.mp hl
 refine ⟨i,hi,h1,?_⟩
 by_cases e:i=t
 ·rw[e]
  exact ht.trans (ZU (by omega:2^t≤2*2^t) (Nat.le_mul_of_pos_right _ hy))
 by_contra! h'
 have h2:i+1≤ i:=Finset.le_max' l _ (Finset.mem_filter.mpr
  ⟨Finset.mem_range.mpr (by omega),by rw[pow_succ'];exact h'.le⟩)
 omega
def inDemand (S:Params n m z x B a L) {t:ℕ} (ht:n≤2^t)
  (H:Run n (a/1024) L w p) (hp:center 0 p)
  (hf:(p m).2-(p (-m)).2≤(p m).1-(p (-m)).1):
  ∃i < t+1,Demand n m z x (2^i) a L w:=by
 obtain ⟨s,A,C,I,R,F⟩:=makeFrame hp S.hm hf
 have i1:=F.i
 have h1:=F.ah
 have h2:=F.bh
 have h3:=S.hm
 have h4:=S.hn
 have hc:A+C≤n:=by omega
 obtain ⟨i,hi,l,u⟩:=dyadic (by omega) F.flat (hc.trans ht)
 by_cases he:limitK n x z (2^i) 0
 ·exact ⟨i,hi,p,s,A,C,I,R,H,F,Or.inl ⟨he,l,u⟩⟩
 unfold limitK at he
 rw[limitNorm,mul_zero,pow_zero,mul_one,mul_comm] at he
 have hm:I+R≤65536*z^12:=
  le_of_mul_le_mul_left ((l.trans hc).trans (le_of_not_ge he)) (by positivity:0 < 2^i)
 obtain ⟨k,hk,hg,hf⟩:=dyadic le_rfl S.n1 ht
 rw[mul_one] at hg hf
 refine ⟨k,hk,p,s,A,C,I,R,H,F,Or.inr ⟨?_,hg,hf,hm⟩⟩
 unfold limitK
 rw[limitNorm,mul_zero,pow_zero,mul_one]
 have hz:1≤z^12:=one_le_pow₀ S.z1
 exact not_le.mpr (lt_of_le_of_lt hf (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)))
def Legit.price (S:Params n m z x B a L) {J:ℕ} {b:ℕ→ Blk} (hq:1≤q)
  (hj:J≤B) (h:Legit n q x J a L b):
  ∏ j∈ZH (J+1),(b j).val n≤ tax n a^(B+2)*
   ((1/q+1/L)*∏ j∈ZH J,(((x:ℝ)^2)⁻¹+(x:ℝ)^(j+1)/L)):=by
 rw[Finset.prod_range_succ']
 have hl:=S.lp
 have hd:=S.tax1
 calc
  _≤(∏ j∈ZH J,(tax n a*(((x:ℝ)^2)⁻¹+(x:ℝ)^(j+1)/L)))*
    (tax n a*(1/q+1/L)):=by
    refine mul_le_mul (Finset.prod_le_prod (fun j _=>by unfold Blk.val;positivity) fun j hj=>
     h.next j (Finset.mem_range.mp hj)) h.first (by unfold Blk.val;positivity)
     (Finset.prod_nonneg fun j _=>by positivity)
  _=tax n a^(J+1)*((1/q+1/L)*∏ j∈ZH J,
    (((x:ℝ)^2)⁻¹+(x:ℝ)^(j+1)/L)):=by
    rw[Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range];ring
  _≤_:=ZD (ZCx hd (by omega))
     (ZW (by positivity) (Finset.prod_nonneg fun j _=>by positivity))
def Scales:Prop:=∀ε:ℝ,0 < ε→ε < 1/10→∃(B:ℕ) (a0:ℝ),0 < a0∧
 ∀a:ℝ,0 < a→ a < a0→∃k0:ℕ,∀k:ℕ,k0≤k→
  ∃n m z x,Params n m z x B a ((2:ℝ)^k)∧
  2^k≤n∧n≤2^(3*k)∧((2:ℝ)^k)^(3-4*ε)≤n∧(x:ℝ)^3≤((2:ℝ)^k)^ε∧
  n*(x:ℝ)^6≤((2:ℝ)^k)^3
def L116 (sc:Scales):Paths2:=by
 refine ⟨1024,by decide,fun ε he he'=>?_⟩
 obtain ⟨B,a0,ha0,r⟩:=sc ε he he'
 refine ⟨B+2,a0,ha0,fun a ha ha'=>?_⟩
 obtain ⟨k0,u⟩:=r a ha ha'
 refine ⟨k0,fun k hk=>?_⟩
 obtain ⟨n,m,z,x,S,r1,r2,r3,r4,r5⟩:=u k hk
 choose J T b hb using fun i:ℕ=>makeGroup S (q:=2^i) Nat.one_le_two_pow
 have hx:(1:ℝ)≤x:=by exact_mod_cast S.x1
 refine ⟨n,m,x,J,T,fun i _=>J i+1,b,r1,r2,r3,hx,r4,r5,?_,?_⟩
 ·intro w hw p hp hn hf
  norm_num only[Nat.cast_ofNat] at hw
  have H:Run n (a/1024) ((2:ℝ)^k) w p:=⟨by positivity,S.n1,S.hl,hw,hp.2.2,hn⟩
  obtain ⟨i,hi,h⟩:=inDemand S r2 H hp hf
  obtain ⟨t,ht,hit⟩:=(hb i).1 w h
  exact ⟨i,hi,t,ht,fun j hj=>hit j (Nat.le_of_lt_succ hj)⟩
 intro i hi h
 obtain ⟨hj,ht,h1,h2,hb'⟩:=(hb i).2 h
 norm_num only[Nat.cast_ofNat]
 refine ⟨by omega,?_,by exact_mod_cast h1,by exact_mod_cast h2,fun t ht'=>?_⟩
 ·refine ht.trans (ZD ?_ (by positivity))
  exact le_mul_of_one_le_right (by have:=S.tax1;positivity) (one_le_pow₀ hx)
 ·have H:=hb' t ht'
  refine ⟨by omega,fun j hj'=>H.ok j (by omega),fun j hj'=>H.sep j (by omega),?_⟩
  simpa only[Nat.cast_pow,Nat.cast_ofNat,tax] using H.price S Nat.one_le_two_pow hj
def pickZ {a:ℝ} (ha:0 < a) (hn:1≤n) (h:1000000000≤(n:ℝ)^(a/1024)):
  ∃z:ℕ,1000000000≤z∧(n:ℝ)^(a/1024)≤z∧(z:ℝ)^100≤(n:ℝ)^a:=by
 let z:=⌈(n:ℝ)^(a/1024)⌉₊
 have hz:(n:ℝ)^(a/1024)≤z:=Nat.le_ceil _
 have h1:(z:ℝ)≤((n:ℝ)^(a/1024))^2:=by
  have h2:(z:ℝ) < (n:ℝ)^(a/1024)+1:=Nat.ceil_lt_add_one (by positivity)
  nlinarith only[h,h2]
 refine ⟨z,by exact_mod_cast (h.trans hz),hz,?_⟩
 calc
  _≤(((n:ℝ)^(a/1024))^2)^100:=by gcongr
  _≤_:=by
   rw[←pow_mul,←ZT,←Real.rpow_mul (by positivity)]
   apply ZM (by exact_mod_cast hn)
   push_cast;linarith
set_option maxHeartbeats 600000 in
def pickScales {ε a:ℝ} {B:ℕ} (he:0 < ε) (he':ε < 1/10)
  (ha:0 < a) (ha':a < ε/64) (hb:24 < ε*(B:ℝ))
  (hL:1 < L) (hg:1000000000≤L^(ε/8)) (hg':1000000000≤L^(a/1024)):
  ∃n m z x,Params n m z x B a L∧L≤n∧(n:ℝ)≤L^3∧
   L^(3-4*ε)≤n∧(x:ℝ)^3≤L^ε∧n*(x:ℝ)^6≤L^3:=by
 let m:=⌊L^(3-3*ε)/16⌋₊
 let n:=16*m
 let x:=⌊L^(ε/4)⌋₊
 have l0:0 < L:=by linarith
 have e:(n:ℝ)=16*m:=by unfold n;push_cast;rfl
 have hn:(n:ℝ)≤L^(3-3*ε):=by
  have:(m:ℝ)≤L^(3-3*ε)/16:=Nat.floor_le (by positivity)
  linarith
 have hu:(n:ℝ)≤L^3:=hn.trans (by
  rw[←ZT]
  apply ZM hL.le;push_cast;linarith)
 have hl:L^(3-4*ε)≤n:=by
  have h1:(32:ℝ)≤L^ε:=(by linarith:(32:ℝ)≤L^(ε/8)).trans
   (ZM hL.le (by linarith))
  have h2:1≤L^(3-4*ε):=Real.one_le_rpow hL.le (by linarith)
  have h3:=ZC h1 (by linarith:0≤L^(3-4*ε))
  rw[←Real.rpow_add l0,show 3-4*ε+ε=3-3*ε by ring] at h3
  have h4:L^(3-3*ε)/16 < (m:ℝ)+1:=Nat.lt_floor_add_one _
  linarith
 have hl1:L≤n:=ZU (by
  nth_rw 1 [←Real.rpow_one L]
  exact ZM hL.le (by linarith)) hl
 have n1:1≤n:=by exact_mod_cast (hL.le.trans hl1)
 have hnf:n=16*m:=rfl
 have xu:(x:ℝ)≤L^(ε/4):=Nat.floor_le (by positivity)
 have xl:L^(ε/8)≤x:=by
  have h1:L^(ε/4) < (x:ℝ)+1:=Nat.lt_floor_add_one _
  rw[show ε/4=ε/8+ε/8 by ring,Real.rpow_add l0] at h1
  nlinarith only[h1,hg]
 have h3:(x:ℝ)^3≤L^ε:=
  calc
   _≤(L^(ε/4))^3:=by gcongr
   _≤_:=by
    rw[←ZT,←Real.rpow_mul l0.le]
    apply ZM hL.le;push_cast;linarith
 have h6:(n:ℝ)*x^6≤L^3:=
  calc
   _≤L^(3-3*ε)*(L^(ε/4))^6:=by gcongr
   _≤_:=by
    rw[←ZT,←Real.rpow_mul l0.le,←Real.rpow_add l0,←ZT]
    apply ZM hL.le;push_cast;linarith
 obtain ⟨z,z9,z1,z2⟩:=pickZ ha n1 (hg'.trans (Real.rpow_le_rpow l0.le hl1 (by positivity)))
 refine ⟨n,m,z,x,⟨hnf,by omega,z9,?_,?_,ha,z1,z2,?_,?_⟩,hl1,hu,hl,h3,h6⟩
 ·have hxn:(n:ℝ)^a≤x:=
   calc
    _≤(L^3)^a:=Real.rpow_le_rpow (by positivity) hu ha.le
    _≤L^(ε/8):=by
     rw[←ZT,←Real.rpow_mul l0.le]
     apply ZM hL.le;push_cast;linarith
    _≤_:=xl
  exact_mod_cast z2.trans hxn
 ·have hB:(n:ℝ) < (x:ℝ)^B:=
   calc
    _≤L^3:=hu
    _ < (L^(ε/8))^B:=by
     rw[←ZT,←ZT,←Real.rpow_mul l0.le]
     apply Real.rpow_lt_rpow_of_exponent_lt hL;push_cast;linarith
    _≤_:=by gcongr
  exact_mod_cast hB
 ·exact (ZM (hL.le.trans hl1) (by linarith:a≤1)).trans_eq (Real.rpow_one _)
 ·apply (ZV (by positivity) l0.le (by norm_num:(3:ℕ)≠0)).mp
  rw[mul_pow,rootCube (by positivity),mul_comm]
  exact (ZC (show (48:ℝ)^3≤(x:ℝ)^6 from
   ZU (by norm_num:(48:ℝ)^3≤8^6) (by gcongr;linarith)) (by positivity)).trans h6
def allScales:Scales:=by
 intro ε he he'
 obtain ⟨B,hB⟩:=exists_nat_gt (24/ε)
 have hb:=(div_lt_iff₀ he).mp hB
 rw[mul_comm] at hb
 refine ⟨B,ε/64,by positivity,fun a ha ha'=>?_⟩
 have ht:Tendsto (fun k:ℕ=>(2:ℝ)^k) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
 obtain ⟨k0,h⟩:=eventually_atTop.mp ((ht.eventually (eventually_gt_atTop 1)).and
  ((((tendsto_rpow_atTop (by positivity:0 < ε/8)).comp ht).eventually (eventually_ge_atTop 1000000000)).and
   (((tendsto_rpow_atTop (by positivity:0 < a/1024)).comp ht).eventually (eventually_ge_atTop 1000000000))))
 refine ⟨k0,fun k hk=>?_⟩
 obtain ⟨hl,hg,hg'⟩:=h k hk
 obtain ⟨n,m,z,x,S,l,u,t,g,d⟩:=pickScales he he' ha ha' hb hl hg hg'
 refine ⟨n,m,z,x,S,by exact_mod_cast l,?_,t,g,d⟩
 rw[mul_comm,pow_mul]
 exact_mod_cast u
end DL
end RunThree
namespace DL
def closeGoal:type_of% @OMA.S_arxiv_2504_12293.main:=by
 have hc:=ready.1
 have ht:=ready.2.1
 have hs:=ready.2.2
 have hp:=L116 allScales
 have ha:=L7 hc ht hs hp
 exact L108 ha
end DL
open OMA.S_arxiv_2504_12293
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_12293.main := by
  exact DL.closeGoal
