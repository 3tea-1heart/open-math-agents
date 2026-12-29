import OMAReductions.R_mo_273412_R2
import Mathlib

/-!
# Proof of `mo-273412.R2.H2` (Karatsuba's strong conjecture 3 under RH)

The Hadamard partial-fraction representation of `ξ'/ξ` and unit-interval zero-density bound `Qbr`
in `OMA.RobinHadamard` are adapted under Apache License 2.0 from `lefttosolve2/open-math-agents`
(`proofs/RiemannHypothesis.robin_criterion.lean`, Credit: `@GusEllerm`, PR #371220).
The half-disk two-constants theorem (`OMA.HalfDisk273412`), critical-strip polynomial upper bound
(`OMA.ZetaStrip273412`), Fejér-kernel contour-shift and Fourier evaluation (`OMA.FejerZeroCount273412`,
`OMA.ShortZeroCount273412`, `OMA.ShortZeroCountMain273412`), 3-shell integrated lower bound on
`log ‖ζ(1/2 + δ + it)‖`, and deduction of Karatsuba's strong conjecture (`OMA.Karatsuba273412`) are original.
-/

open _root_ renaming AnalyticOnNhd->An,Bool.and_eq_true->Bo,Continuous->Cn,ContinuousOn->Co,
 Differentiable->De,DifferentiableAt->Df,DifferentiableOn->Di,Filter.Eventually.of_forall->Fi,
 HasDerivAt->Ha,HurwitzZeta.evenKernel->Hu,IntervalIntegrable->It,LSeries.term->LS,
 MeasureTheory.MeasureSpace.volume->Me,Or.inl->Oi,RiemannHypothesis->Ri,Summable->Su,
 ZetaAsymptotics.term->Ze,abs_le->al,abs_mul->au,abs_nonneg->ao,abs_of_nonneg->af,abs_of_pos->ab,
 analyticOn_riemannZeta->ay,analyticOrderAt->an,completedRiemannZeta₀->cm,congrArg->cn,
 continuousOn_const->cO,continuousOn_id->c0,continuous_const->ct,continuous_id->c1,deriv->de,
 differentiableAt_const->dr,differentiableAt_id->di,differentiableAt_riemannZeta->dA,
 differentiableOn_id->dO,differentiable_const->dt,differentiable_id->db,
 differentiable_riemannZeta₁->da,dist_zero_right->ds,div_eq_mul_inv->dq,div_le_div_iff₀->dv,
 div_le_div_of_nonneg_left->d1,div_le_div_of_nonneg_right->dd,div_le_iff₀->df,
 div_mul_eq_mul_div->dm,div_nonneg->dn,div_pos->d0,harmonic->ag,hasDerivAt_id->aa,
 hasDerivAt_iff_tendsto_slope->ak,hasDerivAt_pow->aj,hasSum_iff_tendsto_nat_of_nonneg->aq,
 if_neg->ie,integrableOn_Ioi_rpow_of_lt->ir,interior_subset->iu,intervalIntegrable_const->iI,
 intervalIntegrable_iff_integrableOn_Ioc_of_le->i8,inv_lt_one_of_one_lt₀->iv,
 isOpen_compl_singleton->ip,isOpen_lt->iO,le_div_iff₀->lv,le_trans->lr,logDeriv_apply->lD,
 lt_of_lt_of_le->lf,measurableSet_Ioc->ma,measurableSet_Ioi->me,mem_ball_iff_norm->mb,
 monotoneOn_of_deriv_nonneg->mO,mul_assoc->m1,mul_comm->mc,mul_div_cancel_left₀->m7,mul_le_mul->m2,
 mul_le_mul_of_nonneg_left->mf,mul_le_mul_of_nonneg_right->ml,mul_lt_mul_of_pos_right->mh,
 mul_ne_zero->mn,mul_nonneg->mg,mul_one->m0,ne_of_gt->ng,neg_add_cancel->n2,nhdsWithin_le_nhds->nh,
 norm_add_le->nd,norm_div->nm,norm_mul->n0,norm_nonneg->nn,norm_sub_le->nb,
 norm_tsum_le_tsum_norm->nt,of_decide_eq_true->oi,one_div->oe,one_div_le_one_div_of_le->od,
 one_lt_pow₀->ow,one_mul->om,pow_ne_zero->pw,pow_nonneg->pe,riemannZeta->ri,
 riemannZeta_eq_inv_sub_mul->rq,riemannZeta_ne_zero_of_one_le_re->rZ,riemannZeta₁->rm,
 self_mem_nhdsWithin->sh,smul_eq_mul->sm,squeeze_zero_norm'->s6,starRingEnd->sa,sub_eq_zero->s3,
 sub_ne_zero->sb,summable_nat_add_iff->si,tendsto_const_nhds->te,tendsto_natCast_atTop_atTop->tn,
 tendsto_nhds_unique->td,tendsto_rpow_neg_atTop->tp,tendsto_zero_iff_norm_tendsto_zero->tz,
 zero_add->ze,zero_le_one->zr,ContinuousOn.div->d2,ENNReal.ofReal->o0,MeromorphicOn.divisor->d4,
 Set.Finite.mem_toFinset->mF
open ArithmeticFunction renaming LSeries_vonMangoldt_eq_deriv_riemannZeta_div->Lr,
 vonMangoldt_apply_prime->vn,vonMangoldt_nonneg->vo
open Complex renaming Gamma->ga,Gammaℝ->Ga,Gammaℝ_def->Gd,Gammaℝ_ne_zero_of_re_pos->Gn,I->I0,
 abs_im_le_norm->ai,abs_re_le_norm->a1,continuous_ofReal->cf,continuous_re->cr,
 cpow_def_of_ne_zero->c2,cpow_ne_zero_iff->cw,
 differentiableOn_compl_singleton_and_continuousAt_iff->dc,digamma->dg,dist_eq->d3,exp->e3,log->l3,
 natCast_re->n3,neg_re->n1,normSq_apply->nq,normSq_eq_norm_sq->nS,norm_cpow_eq_rpow_re_of_pos->nc,
 norm_le_abs_re_add_abs_im->n4,norm_natCast->nC,norm_real->na,ofReal_cpow->oc,ofReal_im->o2,
 ofReal_log->oo,ofReal_mul->ou,ofReal_natCast->ot,ofReal_ne_zero->oR,ofReal_neg->og,
 ofReal_ofNat->oN,ofReal_re->oa,ofReal_sub->os,one_re->o1,re->r7,sub_re->s4
open Filter renaming Tendsto->Te,atTop->aT,eventually_ge_atTop->ee
open Finset renaming Icc->Ic,Icc_subset_Icc_right->Ib,filter_subset->fi,mem_Icc->mI,mem_coe->m3,
 mem_filter->mm,mem_insert->mi,mem_insert_of_mem->m4,mem_insert_self->m8,mem_range->mr,
 not_nonempty_iff_eq_empty->np,range->ra,sum_add_distrib->sj,sum_congr->su,
 sum_filter_add_sum_filter_not->sg,sum_insert->s7,sum_le_sum->ss,
 sum_le_sum_of_subset_of_nonneg->sf,sum_range_succ->sn,sum_sub_distrib->s8,sum_subset->s5
open MeasureTheory renaming AEStronglyMeasurable->AE,Integrable->Ie,IntegrableOn->In,
 ae_restrict_mem->ar,integral_const_mul->ig,integral_indicator->i3,integral_sub->ib,
 intervalIntegral_tendsto_integral_Ioi->i7,norm_integral_le_integral_norm->ni,
 setIntegral_congr_fun->se,setIntegral_mono_on->sI
open Metric renaming ball->ba,ball_subset_closedBall->bl,closedBall->cd,mem_ball->m6,
 mem_closedBall->md,mem_closedBall_self->mB,tendsto_atTop->ta
open Nat renaming Prime->Pr,cast_nonneg->ca,cast_pos->cp,cast_sub->cb,cast_zero->cz,
 dvd_iff_mod_eq_zero->dz,floor_le->fl,floor_mono->fo,floor_natCast->fa,log->l1,
 lt_floor_add_one->la,pos_of_ne_zero->po,prime_of_mem_primeFactors->pr,succ_ne_zero->s9
open Real renaming GammaIntegral_convergent->Gm,continuousOn_log->cu,continuous_exp->cx,
 eulerMascheroniConstant->eu,exp->ep,exp_one_gt_d9->en,exp_one_lt_d9->el,exp_pos->eo,
 hasDerivAt_log->ah,log->lg,log_div->ld,log_exp->lx,log_le_iff_le_exp->l8,log_le_log->ll,
 log_le_sub_one_of_pos->lu,log_mul->l5,log_nonneg->ln,log_pos->l0,log_pow->l4,log_rpow->l6,
 log_two_lt_d9->l7,mul_self_sqrt->mq,norm_eq_abs->nr,norm_of_nonneg->nf,pi->p0,pi_pos->ps,
 rpow_add->ro,rpow_le_one_of_one_le_of_nonpos->r9,rpow_le_rpow->rr,rpow_le_rpow_of_exponent_le->rl,
 rpow_le_rpow_of_nonpos->rd,rpow_mul->ru,rpow_natCast->rt,rpow_neg->rn,rpow_nonneg->rp,
 rpow_one->r8,rpow_pos_of_pos->rf,rpow_sub->rb,rpow_zero->rz,sqrt->s0,sqrt_eq_rpow->sw,
 summable_nat_rpow_inv->sv
open Set renaming Icc->I1,Ioc->ic,Ioc_subset_Icc_self->Il,Ioc_subset_Ioi_self->Iu,Ioi->Io,
 Ioi_subset_Ioi->Ii,Ioo->I2,indicator->ia,mem_Ioi->mo,mem_compl_singleton_iff->m5,mem_univ->mv,
 uIcc->uc,uIcc_of_le->uI,uIoc_of_le->uo
open Summable renaming of_norm_bounded->ob,tsum_le_tsum->ts
open intervalIntegral renaming integral_add_adjacent_intervals->ij,integral_congr->i0,
 integral_congr_ae->i9,integral_const->i4,integral_const_mul->i1,integral_eq_sub_of_hasDerivAt->il,
 integral_mono_on->i5,integral_of_le->i2,integral_sub->i6,norm_integral_le_of_norm_le_const->n5
namespace OMA
open Finset ArithmeticFunction
noncomputable def Qb (x:ℝ):ℝ:=
 ∑ n∈Ic 1 ⌊x⌋₊,Λ n
noncomputable def Qm (x:ℝ):ℝ:=
 ∑ n∈Ic 1 ⌊x⌋₊,Λ n/((n:ℝ)*lg n)
noncomputable def Qp (x:ℝ):ℝ:=
 ∫ u in (0:ℝ)..x,Qb u
noncomputable def Qau (x:ℝ):ℝ:=
 ∫ u in Io x,(Qb u-u)/u^2
end OMA
namespace OMA.RobinHadamard
open Real MeasureTheory Filter Topology ArithmeticFunction Finset
open scoped BigOperators
private lemma QdA:(1144/1000:ℝ)<lg p0:=by
 rw [Real.lt_log_iff_exp_lt ps]
 have h1:ep (1144/1000:ℝ)=ep 1*ep (144/1000:ℝ):=by
  rw [←Real.exp_add]; ring_nf
 have h2:ep (144/1000:ℝ)≤1+(144/1000:ℝ)+(144/1000:ℝ)^2/2+
  (144/1000:ℝ)^3/6+(144/1000:ℝ)^4:=by
  have hb:=Real.exp_bound (x:=(144/1000:ℝ)) (n:=4)
   (by norm_num) (by norm_num)
  rw [sn,sn,sn,
   sn,Finset.sum_range_zero] at hb
  simp only [Nat.factorial] at hb
  have hfu:=(abs_sub_le_iff.mp hb).1
  norm_num at hfu ⊢
  linarith
 have he:ep 1<2718281829/1000000000:=by
  have:=el; linarith
 have hpi:(31415/10000:ℝ)<p0:=by
  have:=Real.pi_gt_d4; linarith
 rw [h1]
 have hJ:0<ep 1:=eo 1
 nlinarith
private lemma Qc3:(ag 16:ℝ)=2436559/720720:=by
 have h:ag 16=(2436559/720720:ℚ):=by
  simp only [ag,sn,Finset.sum_range_zero]
  norm_num
 rw [h]
 norm_num
private lemma Qc0 (k:ℕ) (hk:1≤k):
 (1:ℝ)/(2*((k:ℝ)+1)*((k:ℝ)+2))≤Ze k 1:=by
 have hJ:(0:ℝ)<k:=cp.mpr hk
 have h1:(1:ℝ)/(2*((k:ℝ)+1)^2)≤Ze k 1:=by
  rw [Ze,i2 (by linarith : (k : ℝ)≤k+1)]
  have hco:(1:ℝ)/(2*((k:ℝ)+1)^2)=
   ∫ x:ℝ in ic (k:ℝ) (k+1),(x-k)/((k:ℝ)+1)^2:=by
   rw [←i2 (by linarith : (k : ℝ)≤k+1),
    intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun x:ℝ=>x) (k:ℝ)]
   simp only [sub_self,add_sub_cancel_left]
   rw [integral_id]
   norm_num
   ring
  rw [hco]
  refine sI ?_ ?_ ma fun x hx=>?_
  ·exact ((c1.sub ct).div_const _).continuousOn.integrableOn_Icc.mono_set
    Il
  ·exact (ZetaAsymptotics.term_welldef hk zero_lt_one).1
  ·have hxk:0≤x-k:=sub_nonneg.mpr hx.1.le
   have hgT:0<x:=hJ.trans hx.1
   have hsq:x^((1:ℝ)+1)=x^2:=by
    rw [show (1:ℝ)+1=(2:ℕ) by norm_num,rt]
   rw [hsq]
   exact d1 hxk (sq_pos_of_pos hgT)
    (sq_le_sq' (by linarith) hx.2)
 refine lr ?_ h1
 have hk1:(0:ℝ)<(k:ℝ)+1:=by positivity
 have hk2:(0:ℝ)<(k:ℝ)+2:=by positivity
 rw [one_div_le_one_div (by positivity) (by positivity)]
 nlinarith
private lemma QbU:
 eu≤(ag 16:ℝ)-lg 16-1/34:=by
 have hvO:∑' n:ℕ,Ze (n+1) 1=1-eu:=
  ZetaAsymptotics.term_tsum_one.tsum_eq
 have hfF:=ZetaAsymptotics.term_tsum_one.summable
 have had:∑ n∈ra 15,Ze (n+1) 1+
  ∑' n:ℕ,Ze (n+15+1) 1=
  ∑' n:ℕ,Ze (n+1) 1:=
  hfF.sum_add_tsum_nat_add 15
 have hrR:∑ n∈ra 15,Ze (n+1) 1=
  lg 16-(ag 16:ℝ)+1:=by
  have:=ZetaAsymptotics.termSum_one 15
  unfold ZetaAsymptotics.termSum at this
  simpa [show (15:ℝ)+1=16 by norm_num] using this
 have hsN:(1/34:ℝ)≤∑' n:ℕ,Ze (n+15+1) 1:=by
  have hau:HasSum (fun n:ℕ=>
   (1/2:ℝ)*(1/((n:ℝ)+17)-1/((n:ℝ)+18))) (1/34):=by
   rw [aq]
   ·have haV:∀ N:ℕ,
     ∑ n∈ra N,(1/2:ℝ)*(1/((n:ℝ)+17)-1/((n:ℝ)+18))=
      1/34-(1/2)*(1/((N:ℝ)+17)):=by
     intro N
     induction N with
     | zero=>norm_num
     | succ N ih=>
      rw [sn,ih]
      push_cast
      ring
    simp_rw [haV]
    have hay:Te (fun N:ℕ=>(1/2:ℝ)*(1/((N:ℝ)+17))) aT (𝓝 (0:ℝ)):=by
     have h1:Te (fun N:ℕ=>(N:ℝ)+17) aT aT:=
      tn.atTop_add te
     have h2:Te (fun N:ℕ=>(1:ℝ)/((N:ℝ)+17)) aT (𝓝 0):=
      te.div_atTop h1
     simpa using te.mul h2
    simpa using te.sub hay
   ·intro n
    have h1:(0:ℝ)<(n:ℝ)+17:=by positivity
    have h2:(n:ℝ)+17≤(n:ℝ)+18:=by linarith
    have:=od h1 h2
    linarith
  rw [←hau.tsum_eq]
  refine ts (fun n=>?_) hau.summable
   ((si 15).mpr hfF)
  have hge:=Qc0 (n+15+1) (by omega)
  refine lr (le_of_eq ?_) hge
  push_cast
  have h1:((n:ℝ)+17)≠0:=by positivity
  have h2:((n:ℝ)+18)≠0:=by positivity
  field_simp
  ring
 linarith
private lemma Qbm:
 2+eu-lg (4*p0)<49/1000:=by
 have hpK:lg 16=4*lg 2:=by
  rw [show (16:ℝ)=(2:ℝ)^(4:ℕ) by norm_num,l4]
  norm_num
 have hmD:lg (4*p0)=2*lg 2+lg p0:=by
  rw [l5 (by norm_num) ps.ne',
   show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,l4]
  norm_num
 have haA:(693147/1000000:ℝ)<lg 2:=by
  have:=Real.log_two_gt_d9; linarith
 have hpi:=QdA
 have hew:=QbU
 rw [Qc3,hpK] at hew
 rw [hmD]
 linarith
noncomputable def xi (s:ℂ):ℂ:=
 s*(s-1)*cm s+1
lemma QaM:De ℂ xi:=by
 unfold xi
 exact ((db.mul (db.sub_const 1)).mul
  differentiable_completedZeta₀).add_const 1
private lemma QaA (S:Set ℂ):An ℂ xi S:=
 QaM.differentiableOn.analyticOnNhd isOpen_univ |>.mono (Set.subset_univ S)
private lemma QaN:xi 0=1:=by
 simp [xi]
private lemma Qc4:xi 1=1:=by
 simp [xi]
private lemma Qa7 (s:ℂ):xi (1-s)=xi s:=by
 simp only [xi,completedRiemannZeta₀_one_sub]
 ring
lemma QaK {s:ℂ} (hs0:s≠0) (hs1:s≠1):
 xi s=s*(s-1)*completedRiemannZeta s:=by
 rw [xi,completedRiemannZeta_eq]
 have h1s:(1:ℂ)-s≠0:=sb.mpr hs1.symm
 field_simp [hs0,h1s]
 ring
lemma Qu {s:ℂ} (hs0:s≠0) (hs1:s≠1)
 (hG:Ga s≠0):
 xi s=s*(s-1)*Ga s*ri s:=by
 rw [QaK hs0 hs1,riemannZeta_def_of_ne_zero hs0]
 field_simp [hG]
private lemma Qct:
 de xi 0=-((eu-l3 (4*p0))/2+1):=by
 have hd:Ha xi (-cm 0) 0:=by
  unfold xi
  have h1:Ha (fun s:ℂ=>s*(s-1)) (-1) 0:=by
   have:=(aa (0:ℂ)).fun_mul ((aa (0:ℂ)).sub_const 1)
   simpa using this
  have h2:Ha cm (de cm 0) 0:=
   (differentiable_completedZeta₀ 0).hasDerivAt
  have h3:=(h1.fun_mul h2).add_const (1:ℂ)
  simpa using h3
 rw [hd.deriv,completedRiemannZeta₀_zero]
private lemma Qdq:
 de xi 1=(eu-l3 (4*p0))/2+1:=by
 have hcomp:Ha (fun s:ℂ=>xi (1-s)) (-de xi 1) 0:=by
  have h1:Ha (fun s:ℂ=>(1:ℂ)-s) (-1) 0:=by
   simpa using (hasDerivAt_const (0:ℂ) (1:ℂ)).fun_sub (aa (0:ℂ))
  have h2:Ha xi (de xi 1) (1-(0:ℂ)):=by
   simpa using (QaM 1).hasDerivAt
  simpa [Function.comp_def] using h2.comp (0:ℂ) h1
 have heq:(fun s:ℂ=>xi (1-s))=xi:=funext Qa7
 rw [heq] at hcomp
 have h:=hcomp.deriv
 rw [Qct] at h
 exact neg_inj.mp h.symm
private lemma Qdv (s:ℂ):
 Ga (sa ℂ s)=sa ℂ (Ga s):=by
 simp only [Gd,map_mul,←Complex.Gamma_conj]
 congr 1
 ·have hkR:((p0:ℂ)).arg≠p0:=by
   rw [Complex.arg_ofReal_of_nonneg ps.le]
   exact ps.ne
  have hcp:=Complex.conj_cpow (p0:ℂ) (-(sa ℂ s)/2) hkR
  rw [Complex.conj_ofReal,map_div₀,map_neg,RingHomCompTriple.comp_apply,
   RingHom.id_apply,map_ofNat] at hcp
  exact hcp
 ·simp [map_div₀,map_ofNat]
private lemma QdP (s:ℂ):xi (sa ℂ s)=sa ℂ (xi s):=by
 rcases eq_or_ne s 0 with rfl | hs0
 ·simp [QaN]
 rcases eq_or_ne s 1 with rfl | hs1
 ·simp [Qc4]
 have hwe:sa ℂ s≠0:=by simpa using hs0
 have heh:sa ℂ s≠1:=by
  intro h; apply hs1; simpa using cn (sa ℂ) h
 have hne:∀ z:ℂ,z≠0→z≠1→0<z.re→
  xi (sa ℂ z)=sa ℂ (xi z):=by
  intro z hz0 hz1 hbD
  have hlA:sa ℂ z≠1:=by
   intro h; apply hz1; simpa using cn (sa ℂ) h
  have hG:Ga z≠0:=Gn hbD
  have hG':Ga (sa ℂ z)≠0:=
   Gn (by simpa using hbD)
  rw [Qu (by simpa using hz0) hlA hG',
   Qu hz0 hz1 hG,Qdv,riemannZeta_conj]
  simp
 by_cases hre:0<s.re
 ·exact hne s hs0 hs1 hre
 ·have htj:0<(1-s).re:=by simp; linarith
  have h1:=hne (1-s) (sb.mpr hs1.symm)
   (by intro h; apply hs0; linear_combination -h) htj
  have hE:sa ℂ (1-s)=1-sa ℂ s:=by simp
  rw [hE,Qa7,Qa7] at h1
  exact h1
private lemma QaO {s:ℂ} (hs:1≤ s.re):
 completedRiemannZeta s≠0:=by
 have hs0:s≠0:=by intro h; rw [h] at hs; norm_num at hs
 have hz:ri s≠0:=rZ hs
 intro h
 rw [riemannZeta_def_of_ne_zero hs0,h,zero_div] at hz
 exact hz rfl
lemma QR {s:ℂ} (hs:s.re≤0):xi s≠0:=by
 rcases eq_or_ne s 0 with rfl | hs0
 ·rw [QaN]; exact one_ne_zero
 have hs1:s≠1:=by intro h; rw [h] at hs; norm_num at hs
 rw [QaK hs0 hs1,←completedRiemannZeta_one_sub]
 refine mn (mn hs0 (sb.mpr hs1)) ?_
 exact QaO (by simp; linarith)
lemma Qbd {s:ℂ} (hs:1≤ s.re):xi s≠0:=by
 rw [←Qa7]
 exact QR (by simp; linarith)
lemma Qaq {s:ℂ} (h0:0<s.re) (h1:s.re<1):
 xi s=0↔ri s=0:=by
 have hs0:s≠0:=by intro h; rw [h] at h0; norm_num at h0
 have hs1:s≠1:=by intro h; rw [h] at h1; norm_num at h1
 have hG:Ga s≠0:=Gn h0
 rw [Qu hs0 hs1 hG]
 simp [hs0,sb.mpr hs1,hG]
lemma Qo (hRH:Ri) {ρ:ℂ} (hρ:xi ρ=0):
 ρ.re=1/2:=by
 have h0:0<ρ.re:=by
  by_contra h; push Not at h; exact QR h hρ
 have h1:ρ.re<1:=by
  by_contra h; push Not at h; exact Qbd h hρ
 have hz:ri ρ=0:=(Qaq h0 h1).mp hρ
 refine hRH ρ hz ?_ (by intro h; rw [h] at h1; norm_num at h1)
 rintro ⟨n,rfl⟩
 have hre:((-2:ℂ)*((n:ℂ)+1)).re=-2*((n:ℝ)+1):=by simp
 rw [hre] at h0
 linarith [ca (α:=ℝ) n]
private lemma QbA {t:ℝ} (ht:1≤t):
 0≤Hu 0 t-1∧
  Hu 0 t-1≤4*ep (-t):=by
 have ht0:0<t:=by linarith
 have hkC:HasSum (fun n:ℕ=>2*ep (-p0*((n:ℝ)+1)^2*t))
  (Hu 0 t-1):=by
  have h:=HurwitzZeta.hasSum_nat_cosKernel₀ 0 ht0
  simp only [QuotientAddGroup.mk_zero,←HurwitzZeta.evenKernel_eq_cosKernel_of_zero,
   mul_zero,zero_mul,Real.cos_zero,m0] at h
  exact h
 constructor
 ·rw [←hkC.tsum_eq]
  exact tsum_nonneg fun n=>by positivity
 ·have hpQ:0<ep (-t):=eo (-t)
  have hvf:ep (-t)≤1/2:=by
   have h1:ep (-t)≤ep (-1):=Real.exp_le_exp.mpr (by linarith)
   have h2:(2:ℝ)≤ep 1:=by
    have:=en; linarith
   calc ep (-t)≤ep (-1):=h1
    _=(ep 1)⁻¹:=Real.exp_neg 1
    _≤1/2:=by rw [oe]; exact inv_anti₀ (by norm_num) h2
  have haY:HasSum (fun n:ℕ=>2*(ep (-t))^(n+1))
   (2*ep (-t)/(1-ep (-t))):=by
   have hg:=(hasSum_geometric_of_lt_one hpQ.le (by linarith : ep (-t)<1)).mul_left
    (2*ep (-t))
   refine hg.congr_fun fun n=>?_
   rw [pow_succ']; ring
  have hle:Hu 0 t-1≤2*ep (-t)/(1-ep (-t)):=by
   rw [←hkC.tsum_eq,←haY.tsum_eq]
   refine ts (fun n=>?_) hkC.summable haY.summable
   rw [←Real.exp_nat_mul]
   refine mf (Real.exp_le_exp.mpr ?_) (by norm_num)
   have hpi:(1:ℝ)≤p0:=by linarith [Real.two_le_pi]
   have hn1:(1:ℝ)≤(n:ℝ)+1:=by linarith [ca (α:=ℝ) n]
   have hsq:((n:ℝ)+1)≤((n:ℝ)+1)^2:=by nlinarith
   push_cast
   have hse:((n:ℝ)+1)*t≤p0*((n:ℝ)+1)^2*t:=by
    have haT:((n:ℝ)+1)≤p0*((n:ℝ)+1)^2:=by nlinarith
    nlinarith
   linarith
  refine hle.trans ?_
  rw [df (by linarith : 0<1-ep (-t))]
  nlinarith
private lemma QbI (σ:ℝ):
 ∫ x in Io (1:ℝ),ep (-x)*x^(σ-1)≤
  ep ((|σ| +2)*lg (|σ| +2)):=by
 by_cases hσ:σ≤1
 ·have hcH:∀ x∈Io (1:ℝ),ep (-x)*x^(σ-1)≤ep (-x):=by
   intro x hx
   have hx1:(1:ℝ)≤x:=hx.out.le
   exact mul_le_of_le_one_right (eo _).le
    (r9 hx1 (by linarith))
  have hcu:In (fun x:ℝ=>ep (-x)) (Io 1):=by
   simpa using integrableOn_exp_mul_Ioi (a:=-1) (by norm_num) 1
  have hbu:In (fun x:ℝ=>ep (-x)*x^(σ-1)) (Io 1):=by
   refine hcu.mono' ?_ ?_
   ·exact ((cx.comp continuous_neg).aestronglyMeasurable.mul
     ((c0.rpow_const (fun x hx=>Oi (by
      have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
      me))
   ·filter_upwards [ar me] with x hx
    rw [nf (mg (eo _).le (rp (by linarith [hx.out]) _))]
    exact hcH x hx
  calc ∫ x in Io (1:ℝ),ep (-x)*x^(σ-1)≤∫ x in Io (1:ℝ),ep (-x):=
        sI hbu hcu me hcH
   _=ep (-1):=by
        have:=integral_exp_mul_Ioi (a:=-1) (by norm_num) (1 : ℝ)
        simpa using this
   _≤1:=by
        rw [Real.exp_le_one_iff]; norm_num
   _≤ep ((|σ| +2)*lg (|σ| +2)):=by
        rw [Real.one_le_exp_iff]
        exact mg (by positivity) (ln (by linarith [ao σ]))
 ·push Not at hσ
  set m:ℕ:=⌈σ⌉₊
  have hvz:(σ:ℝ)≤(m:ℝ):=Nat.le_ceil σ
  have haQ:0< m:=Nat.ceil_pos.mpr (by linarith)
  have hhm:(m:ℝ)≤ |σ| +2:=by
   have h1:(m:ℝ)<σ+1:=Nat.ceil_lt_add_one (by linarith)
   linarith [le_abs_self σ]
  have hl5:∀ x∈Io (1:ℝ),
   ep (-x)*x^(σ-1)≤ep (-x)*x^((m:ℝ)-1):=by
   intro x hx
   gcongr
   exact hx.out.le
  have hjl:In (fun x:ℝ=>ep (-x)*x^((m:ℝ)-1)) (Io 0):=
   Gm (cp.mpr haQ)
  have hgk:In (fun x:ℝ=>ep (-x)*x^((m:ℝ)-1)) (Io 1):=
   hjl.mono_set (Ii zr)
  have hbu:In (fun x:ℝ=>ep (-x)*x^(σ-1)) (Io 1):=by
   refine hgk.mono' ?_ ?_
   ·exact ((cx.comp continuous_neg).aestronglyMeasurable.mul
     ((c0.rpow_const (fun x hx=>Oi (by
      have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
      me))
   ·filter_upwards [ar me] with x hx
    rw [nf (mg (eo _).le (rp (by linarith [hx.out]) _))]
    exact hl5 x hx
  have hjv:∫ x in Io (0:ℝ),ep (-x)*x^((m:ℝ)-1)=
   ((m-1).factorial:ℝ):=by
   have hm1:(m:ℝ)=((m-1:ℕ):ℝ)+1:=by
    rw [cb haQ]; simp
   have h:=Real.Gamma_eq_integral (cp.mpr haQ)
   rw [←h,hm1,Real.Gamma_nat_eq_factorial]
  have hnu:((m-1).factorial:ℝ)≤(|σ| +2)^m:=by
   have h1:(m-1).factorial≤ m^m:=by
    calc (m-1).factorial≤ m.factorial:=Nat.factorial_le (Nat.sub_le m 1)
     _≤ m^m:=Nat.factorial_le_pow m
   calc ((m-1).factorial:ℝ)≤((m^m:ℕ):ℝ):=by exact_mod_cast h1
    _=(m:ℝ)^m:=by push_cast; rfl
    _≤(|σ| +2)^m:=pow_le_pow_left₀ (ca m) hhm m
  calc ∫ x in Io (1:ℝ),ep (-x)*x^(σ-1)≤∫ x in Io (1:ℝ),ep (-x)*x^((m:ℝ)-1):=
        sI hbu hgk me hl5
   _≤∫ x in Io (0:ℝ),ep (-x)*x^((m:ℝ)-1):=by
        refine setIntegral_mono_set hjl ?_ (Ii zr).eventuallyLE
        filter_upwards [ar me] with x hx
        exact mg (eo _).le (rp hx.out.le _)
   _=((m-1).factorial:ℝ):=hjv
   _≤(|σ| +2)^m:=hnu
   _=ep ((m:ℝ)*lg (|σ| +2)):=by
        rw [←rt,Real.rpow_def_of_pos (by linarith [ao σ])]
        ring_nf
   _≤ep ((|σ| +2)*lg (|σ| +2)):=by
        gcongr
        exact ln (by linarith [ao σ])
private lemma QbC (s:ℂ):
 ‖cm s‖≤4*ep ((‖s‖+3)*lg (‖s‖+3)):=by
 let P:=HurwitzZeta.hurwitzEvenFEPair 0
 have hqz:cm s=mellin P.f_modif (s/2)/2:=rfl
 rw [hqz,nm,Complex.norm_ofNat]
 have hct:MellinConvergent P.f_modif (s/2):=
  (P.isStrongFEPair_toStrongFEPair.hasMellin (s/2)).1
 have had:mellin P.f_modif (s/2)=
  (∫ x in I2 (0:ℝ) 1,(x:ℂ)^(s/2-1)*P.f_modif x)+
  (∫ x in Io (1:ℝ),(x:ℂ)^(s/2-1)*P.f_modif x):=by
  have haG:Io (0:ℝ)=I2 0 1∪{1}∪Io 1:=by
   ext x; simp only [mo,Set.mem_union,Set.mem_Ioo,Set.mem_singleton_iff]
   constructor
   ·intro hx; rcases lt_trichotomy x 1 with h | rfl | h<;>tauto
   ·rintro ((⟨h,_⟩ | rfl) | h)<;>linarith
  have hint:In (fun x:ℝ=>(x:ℂ)^(s/2-1)*P.f_modif x) (Io 0):=by
   simpa only [MellinConvergent,sm] using hct
  have hoT:Disjoint (I2 (0:ℝ) 1) {1}:=by
   rw [Set.disjoint_singleton_right]; simp
  have hnY:Disjoint (I2 (0:ℝ) 1∪{1}) (Io 1):=by
   rw [Set.disjoint_union_left]
   exact ⟨Set.disjoint_left.mpr fun x hx1 hx2=>not_lt_of_ge hx1.2.le hx2,
    Set.disjoint_singleton_left.mpr (by simp)⟩
  have hbZ:I2 (0:ℝ) 1⊆Io 0:=fun x hx=>hx.1
  have hcC:({1}:Set ℝ)⊆Io 0:=Set.singleton_subset_iff.mpr (mo.mpr zero_lt_one)
  have hrz:Io (1:ℝ)⊆Io 0:=Ii zr
  rw [mellin]
  simp_rw [sm]
  rw [haG,setIntegral_union hnY me
   (hint.mono_set (Set.union_subset hbZ hcC)) (hint.mono_set hrz),
   setIntegral_union hoT (measurableSet_singleton 1)
    (hint.mono_set hbZ) (hint.mono_set hcC),
   setIntegral_measure_zero _ (measure_singleton (1:ℝ)),add_zero]
 have heB:∫ x in I2 (0:ℝ) 1,(x:ℂ)^(s/2-1)*P.f_modif x=
  ∫ y in Io (1:ℝ),(y:ℂ)^((1-s)/2-1)*P.f_modif y:=by
  have har:MeasurableSet (Io (1:ℝ)):=me
  have hQ:∀ y∈Io (1:ℝ),HasDerivWithinAt (fun y:ℝ=>y⁻¹) (-(y^2)⁻¹) (Io 1) y:=
   fun y hy=>(hasDerivAt_inv (by linarith [hy.out]:y≠0)).hasDerivWithinAt
  have hinj:Set.InjOn (fun y:ℝ=>y⁻¹) (Io (1:ℝ)):=fun x _ y _ h=>inv_injective h
  have htC:(fun y:ℝ=>y⁻¹) '' Io (1:ℝ)=I2 (0:ℝ) 1:=by
   ext x; simp only [Set.mem_image,mo,Set.mem_Ioo]
   constructor
   ·rintro ⟨y,hy,rfl⟩; exact ⟨inv_pos.mpr (by linarith),iv hy⟩
   ·rintro ⟨hx0,hx1⟩; exact ⟨x⁻¹,one_lt_inv₀ hx0 |>.mpr hx1,inv_inv x⟩
  rw [←htC,integral_image_eq_integral_abs_deriv_smul har hQ hinj]
  refine se me fun y hy=>?_
  have hy0:0<y:=by linarith [hy.out]
  have hnH:P.g_modif y=P.f_modif y:=by
   simp only [WeakFEPair.g_modif,WeakFEPair.f_modif,P,HurwitzZeta.hurwitzEvenFEPair,
    HurwitzZeta.evenKernel_eq_cosKernel_of_zero,inv_one,if_true]
  have hfe:P.f_modif (y⁻¹)=((y^(1/2:ℝ):ℝ):ℂ)*P.f_modif y:=by
   have h:=P.hf_modif_FE y hy0
   rw [oe,hnH] at h
   simpa [P,HurwitzZeta.hurwitzEvenFEPair] using h
  rw [hfe,abs_neg,ab (inv_pos.mpr (sq_pos_of_pos hy0)),Complex.real_smul]
  have hi4:((y:ℂ)⁻¹)^(s/2-1)=(y:ℂ)^(-(s/2-1)):=by
   have hyc:(y:ℂ)≠0:=oR.mpr hy0.ne'
   rw [c2 (inv_ne_zero hyc),c2 hyc]
   congr 1
   rw [←Complex.ofReal_inv,←oo (inv_pos.mpr hy0).le,
    ←oo hy0.le,Real.log_inv,og]
   ring
  have hpow:(((y^2)⁻¹:ℝ):ℂ)*((y⁻¹:ℝ):ℂ)^(s/2-1)*((y^(1/2:ℝ):ℝ):ℂ)=
   (y:ℂ)^((1-s)/2-1):=by
   rw [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_inv,
    oc hy0.le,
    show ((y:ℂ)^2)⁻¹=(y:ℂ)^(-2:ℂ) by
     rw [Complex.cpow_neg,Complex.cpow_two],
    hi4,
    ←Complex.cpow_add _ _ (oR.mpr hy0.ne'),
    ←Complex.cpow_add _ _ (oR.mpr hy0.ne')]
   congr 1
   push_cast
   ring
  calc (((y^2)⁻¹:ℝ):ℂ)*(((y⁻¹:ℝ):ℂ)^(s/2-1)*(((y^(1/2:ℝ):ℝ):ℂ)*P.f_modif y))=((((y^2)⁻¹:ℝ):ℂ)*((y⁻¹:ℝ):ℂ)^(s/2-1)*((y^(1/2:ℝ):ℝ):ℂ))*P.f_modif y:=by ring
   _=(y:ℂ)^((1-s)/2-1)*P.f_modif y:=by rw [hpow]
 have hdE:∀ w:ℂ,
  ‖∫ x in Io (1:ℝ),(x:ℂ)^(w-1)*P.f_modif x‖≤
   4*ep ((|w.re| +2)*lg (|w.re| +2)):=by
  intro w
  have hkP:∀ x∈Io (1:ℝ),
   ‖(x:ℂ)^(w-1)*P.f_modif x‖≤4*(ep (-x)*x^(w.re-1)):=by
   intro x hx
   have hx1:1<x:=hx.out
   have hx0:0<x:=by linarith
   have hf:P.f_modif x=((Hu 0 x-1:ℝ):ℂ):=by
    simp [WeakFEPair.f_modif,P,HurwitzZeta.hurwitzEvenFEPair,mo.mpr hx1,
     Set.notMem_Ioo_of_ge hx1.le]
   rw [hf,n0,nc hx0,na,
    nr,s4,o1]
   have hk:=QbA hx1.le
   rw [af hk.1]
   calc x^(w.re-1)*(Hu 0 x-1)≤x^(w.re-1)*(4*ep (-x)):=
         mf hk.2 (rp hx0.le _)
    _=4*(ep (-x)*x^(w.re-1)):=by ring
  have hdu:In (fun x:ℝ=>4*(ep (-x)*x^(w.re-1))) (Io 1):=by
   refine Integrable.const_mul ?_ 4
   by_cases hw:w.re≤1
   ·have hcu:In (fun x:ℝ=>ep (-x)) (Io 1):=by
     simpa using integrableOn_exp_mul_Ioi (a:=-1) (by norm_num) 1
    refine hcu.mono' ?_ ?_
    ·exact ((cx.comp continuous_neg).aestronglyMeasurable.mul
      ((c0.rpow_const (fun x hx=>Oi (by
       have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
       me))
    ·filter_upwards [ar me] with x hx
     rw [nf (mg (eo _).le (rp (by linarith [hx.out]) _))]
     exact mul_le_of_le_one_right (eo _).le
      (r9 hx.out.le (by linarith))
   ·push Not at hw
    have hJ:0<w.re:=by linarith
    exact (Gm hJ).mono_set (Ii zr)
  calc ‖∫ x in Io (1:ℝ),(x:ℂ)^(w-1)*P.f_modif x‖≤∫ x in Io (1:ℝ),‖(x:ℂ)^(w-1)*P.f_modif x‖:=
        ni _
   _≤∫ x in Io (1:ℝ),4*(ep (-x)*x^(w.re-1)):=by
        refine sI ?_ hdu me hkP
        have hn3:MellinConvergent P.f_modif w:=
         (P.isStrongFEPair_toStrongFEPair.hasMellin w).1
        have hq1:In (fun x:ℝ=>(x:ℂ)^(w-1)*P.f_modif x) (Io 1):=
         (by simpa only [MellinConvergent,sm] using hn3:
          IntegrableOn (fun x:ℝ=>(x:ℂ)^(w-1)*P.f_modif x) (Io (0:ℝ))).mono_set
          (Ii zr)
        exact hq1.norm
   _=4*∫ x in Io (1:ℝ),ep (-x)*x^(w.re-1):=
        ig _ _
   _≤4*ep ((|w.re| +2)*lg (|w.re| +2)):=
        mf (QbI w.re) (by norm_num)
 have h1:=hdE (s/2)
 have h2:=hdE ((1-s)/2)
 have hef: |(s/2).re| +2≤‖s‖+3:=by
  have: |(s/2).re| ≤‖s/2‖:=a1 (s/2)
  rw [nm,Complex.norm_ofNat] at this
  linarith [nn s]
 have hha: |((1-s)/2).re| +2≤‖s‖+3:=by
  have: |((1-s)/2).re| ≤‖(1-s)/2‖:=a1 _
  rw [nm,Complex.norm_ofNat] at this
  have ha4:‖(1:ℂ)-s‖≤1+‖s‖:=by simpa using nb (1:ℂ) s
  linarith [nn s]
 have hve:ep ((|(s/2).re| +2)*lg (|(s/2).re| +2))≤
  ep ((‖s‖+3)*lg (‖s‖+3)):=by
  gcongr
  exact ln (by linarith [ao (s/2).re])
 have hvi:ep ((|((1-s)/2).re| +2)*lg (|((1-s)/2).re| +2))≤
  ep ((‖s‖+3)*lg (‖s‖+3)):=by
  gcongr
  exact ln (by linarith [ao ((1-s)/2).re])
 rw [had,heB]
 have ha4:=nd
  (∫ y in Io (1:ℝ),(y:ℂ)^((1-s)/2-1)*P.f_modif y)
  (∫ x in Io (1:ℝ),(x:ℂ)^(s/2-1)*P.f_modif x)
 linarith
private lemma Qc8 (s:ℂ):
 ‖xi s‖≤ep (3*(‖s‖+4)*lg (‖s‖+4)):=by
 have h1:‖xi s‖≤‖s‖*(‖s‖+1)*‖cm s‖+1:=by
  calc ‖xi s‖=‖s*(s-1)*cm s+1‖:=rfl
   _≤‖s*(s-1)*cm s‖+‖(1:ℂ)‖:=nd _ _
   _=‖s‖*‖s-1‖*‖cm s‖+1:=by simp
   _≤‖s‖*(‖s‖+1)*‖cm s‖+1:=by
        gcongr
        simpa using nb s (1:ℂ)
 have h2:=QbC s
 set u:=‖s‖+4
 have hu:4≤u:=by linarith [nn s]
 have hbL:1≤lg u:=by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have:=el; linarith
 have hda:4*(‖s‖*(‖s‖+1))+1≤u^2*4:=by
  have:0≤‖s‖:=nn s
  nlinarith
 have hwd:4*u^2≤ep (2*u*lg u):=by
  have h4:(4:ℝ)≤u:=hu
  have hrw:4*u^2≤u^3:=by nlinarith
  have hg1:u^3=ep (3*lg u):=by
   rw [←rt,Real.rpow_def_of_pos (by linarith)]; norm_cast; ring_nf
  refine hrw.trans ?_
  rw [hg1]
  gcongr
  nlinarith
 have hrO:(‖s‖+3)*lg (‖s‖+3)≤u*lg u:=by
  have:‖s‖+3≤u:=by linarith
  gcongr
  exact ln (by linarith [nn s])
 have hui:1≤ep (u*lg u):=by
  rw [Real.one_le_exp_iff]; exact mg (by linarith) (by linarith)
 calc ‖xi s‖≤‖s‖*(‖s‖+1)*(4*ep ((‖s‖+3)*lg (‖s‖+3)))+1:=by
       have hJ:0≤‖s‖*(‖s‖+1):=by positivity
       nlinarith [mf h2 hJ]
  _≤‖s‖*(‖s‖+1)*(4*ep (u*lg u))+ep (u*lg u):=by
       have hJ:0≤‖s‖*(‖s‖+1):=by positivity
       have hgh:ep ((‖s‖+3)*lg (‖s‖+3))≤ep (u*lg u):=
        Real.exp_le_exp.mpr hrO
       nlinarith
  _=(4*(‖s‖*(‖s‖+1))+1)*ep (u*lg u):=by ring
  _≤(4*u^2)*ep (u*lg u):=by
       gcongr; linarith
  _≤ep (2*u*lg u)*ep (u*lg u):=by gcongr
  _=ep (3*u*lg u):=by rw [←Real.exp_add]; ring_nf
noncomputable def Qa (ρ:ℂ):ℕ:=
 (an xi ρ).toNat
private lemma Qag (z:ℂ):an xi z≠⊤:=by
 intro h
 have heq:Set.EqOn xi 0 Set.univ:=by
  refine (QaA Set.univ).eqOn_of_preconnected_of_eventuallyEq
   analyticOnNhd_const isPreconnected_univ (mv z) ?_
  exact analyticOrderAt_eq_top.mp h
 have h0:xi 0=0:=heq (mv 0)
 rw [QaN] at h0
 exact one_ne_zero h0
lemma Qk (ρ:ℂ):0<Qa ρ↔xi ρ=0:=by
 have han:AnalyticAt ℂ xi ρ:=QaA Set.univ ρ (mv ρ)
 have hne:an xi ρ≠⊤:=Qag ρ
 constructor
 ·intro hJ
  by_contra hnz
  have h0:an xi ρ=0:=han.analyticOrderAt_eq_zero.mpr hnz
  rw [Qa,h0] at hJ
  simp at hJ
 ·intro hz
  by_contra h0
  have h0':(an xi ρ).toNat=0:=Nat.eq_zero_of_not_pos h0
  have hb7:an xi ρ=0:=by
   rw [←ENat.natCast_toNat hne,h0']; rfl
  exact (han.analyticOrderAt_eq_zero.mp hb7) hz
private lemma Qdj {ρ:ℂ} (hρ:xi ρ≠0):Qa ρ=0:=by
 by_contra h
 exact hρ ((Qk ρ).mp (po h))
private lemma Qbj (U:Set ℂ) {z:ℂ} (hz:z∈U):
 d4 xi U z=(Qa z:ℤ):=by
 rw [MeromorphicOn.divisor_apply (QaA U).meromorphicOn hz,
  (QaA U z hz).meromorphicOrderAt_eq]
 have hne:an xi z≠⊤:=Qag z
 rw [Qa,←ENat.natCast_toNat hne]
 rfl
lemma Qc (c:ℂ) (R:ℝ):
 {ρ∈cd c R | 0<Qa ρ}.Finite:=by
 have hbM:=(d4 xi (cd c R)).finiteSupport (isCompact_closedBall c R)
 refine hbM.subset fun ρ hρ=>?_
 simp only [Function.mem_support,Qbj (cd c R) hρ.1,ne_eq,
  Nat.cast_eq_zero]
 exact hρ.2.ne'
lemma QbD {R:ℝ} (hR:1≤R):
 ∑ ρ∈(Qc 0 R).toFinset,(Qa ρ:ℝ)≤
  (3/lg 2)*(2*R+4)*lg (2*R+4):=by
 set M:ℝ:=ep (3*(2*R+4)*lg (2*R+4))
 have hqZ:1≤M:=by
  rw [Real.one_le_exp_iff]
  exact mg (by positivity) (ln (by linarith))
 have hj:=(QaA (cd 0 |2*R|)).sum_divisor_le
  (c:=0) (r:=R) (R:=2*R) (M:=M)
  (by rw [ab (by linarith)]; linarith)
  (by rw [ab (by linarith),ab (by linarith)]; linarith)
  hqZ
  (by rw [QaN]; exact one_ne_zero)
  (fun z hz=>by
   have hzn:‖z‖=2*R:=by
    simpa [Metric.mem_sphere,ds,ab (by linarith : 0<2*R)] using hz
   exact (Qc8 z).trans (by rw [hzn]))
 have hm3:((∑ᶠ u,d4 xi (cd 0 |R|) u:ℤ):ℝ)=
  ∑ ρ∈(Qc 0 R).toFinset,(Qa ρ:ℝ):=by
  rw [ab (by linarith : 0<R)]
  have hhj:Function.support (d4 xi (cd 0 R))⊆
   (Qc 0 R).toFinset:=by
   intro u hu
   rw [m3,mF]
   have haf:u∈cd 0 R:=
    (d4 xi (cd 0 R)).supportWithinDomain hu
   refine ⟨haf,?_⟩
   simp only [Function.mem_support,Qbj _ haf,ne_eq,Nat.cast_eq_zero] at hu
   exact po hu
  rw [finsum_eq_sum_of_support_subset _ hhj,Int.cast_sum]
  refine su rfl fun ρ hρ=>?_
  rw [mF] at hρ
  rw [Qbj _ hρ.1,Int.cast_natCast]
 rw [hm3,QaN,norm_one,div_one,lx,
  show 2*R/R=2 by field_simp] at hj
 refine hj.trans (le_of_eq ?_)
 ring
lemma Qy:
 Su (fun ρ:ℂ=>(Qa ρ:ℝ)/‖ρ‖^2):=by
 have hot:∀ k:ℕ,
  ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
   (fun ρ=>(2:ℝ)^k<‖ρ‖),
   (Qa ρ:ℝ)/‖ρ‖^2≤
   (3/lg 2)*(2*(2:ℝ)^(k+1)+4)*lg (2*(2:ℝ)^(k+1)+4)/
    ((2:ℝ)^k)^2:=by
  intro k
  calc ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2
   ≤∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/((2:ℝ)^k)^2:=by
        refine ss fun ρ hρ=>?_
        have hgt:(2:ℝ)^k<‖ρ‖:=(mm.mp hρ).2
        exact d1 (ca _) (by positivity)
         (sq_le_sq' (by linarith [pow_pos (by norm_num : (0 : ℝ)<2) k]) hgt.le)
   _=(∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ))/((2:ℝ)^k)^2:=by
        rw [Finset.sum_div]
   _≤(∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset,
        (Qa ρ:ℝ))/((2:ℝ)^k)^2:=by
        refine dd ?_ (sq_nonneg _)
        exact sf
         (fi (fun ρ:ℂ=>(2:ℝ)^k<‖ρ‖) _)
         fun _ _ _=>ca (α:=ℝ) _
   _≤_:=by
        gcongr
        exact QbD (one_le_pow₀ (n:=k+1) (by norm_num : (1 : ℝ)≤2))
 have hf8:Su (fun k:ℕ=>
  (3/lg 2)*(2*(2:ℝ)^(k+1)+4)*lg (2*(2:ℝ)^(k+1)+4)/
   ((2:ℝ)^k)^2):=by
  have haY:Su (fun k:ℕ=>((3/lg 2)*32)*((3/4:ℝ)^k)):=
   (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun k=>by
   have:(1:ℝ)≤2*(2:ℝ)^(k+1)+4:=by
    have:=one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1); linarith
   have hag:0≤lg (2*(2:ℝ)^(k+1)+4):=ln this
   have haA:0<lg 2:=l0 (by norm_num)
   positivity) (fun k=>?_) haY
  have h2k:(1:ℝ)≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
  have haI:2*(2:ℝ)^(k+1)+4≤8*(2:ℝ)^k:=by
   rw [pow_succ]; linarith
  have hav:lg (2*(2:ℝ)^(k+1)+4)≤4*((3/2:ℝ)^k):=by
   have h1:lg (2*(2:ℝ)^(k+1)+4)≤lg (8*(2:ℝ)^k):=
    ll (by positivity) haI
   have h2:lg (8*(2:ℝ)^k)=(k+3:ℝ)*lg 2:=by
    rw [l5 (by norm_num) (by positivity),l4,
     show (8:ℝ)=(2:ℝ)^(3:ℕ) by norm_num,l4]
    push_cast; ring
   have htz:lg 2≤1:=by
    rw [l8 (by norm_num)]
    have:=en; linarith
   have heY:∀ m:ℕ,(m+3:ℝ)≤4*(3/2:ℝ)^m:=by
    intro m
    induction m with
    | zero=>norm_num
    | succ m ih=>
     rw [pow_succ]
     push_cast
     have hpow:(1:ℝ)≤(3/2:ℝ)^m:=one_le_pow₀ (by norm_num)
     nlinarith
   calc lg (2*(2:ℝ)^(k+1)+4)≤(k+3:ℝ)*lg 2:=h2▸h1
    _≤(k+3:ℝ)*1:=by gcongr
    _=(k+3:ℝ):=m0 _
    _≤4*(3/2:ℝ)^k:=heY k
  have haA:0<lg 2:=l0 (by norm_num)
  have hcg:0≤lg (2*(2:ℝ)^(k+1)+4):=
   ln (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1)])
  calc (3/lg 2)*(2*(2:ℝ)^(k+1)+4)*lg (2*(2:ℝ)^(k+1)+4)/
        ((2:ℝ)^k)^2
   ≤(3/lg 2)*(8*(2:ℝ)^k)*(4*(3/2:ℝ)^k)/((2:ℝ)^k)^2:=by
        gcongr
   _=((3/lg 2)*32)*((3/4:ℝ)^k):=by
        have hdiv:((3/2:ℝ)^k)/((2:ℝ)^k)=(3/4:ℝ)^k:=by
         rw [←div_pow]; norm_num
        have hrZ:(2:ℝ)^k≠0:=by positivity
        rw [←hdiv]
        field_simp [hrZ]
        ring
 refine summable_of_sum_le (fun ρ=>dn (ca _) (sq_nonneg _)) (c:=
  (∑ ρ∈(Qc 0 1).toFinset,(Qa ρ:ℝ)/‖ρ‖^2)+
  ∑' k:ℕ,(3/lg 2)*(2*(2:ℝ)^(k+1)+4)*
   lg (2*(2:ℝ)^(k+1)+4)/((2:ℝ)^k)^2) fun F=>?_
 let F0:=F.filter (fun ρ=>‖ρ‖≤1)
 let F1:=F.filter (fun ρ=>1<‖ρ‖)
 have hjy:∑ ρ∈F,(Qa ρ:ℝ)/‖ρ‖^2=
  (∑ ρ∈F0,(Qa ρ:ℝ)/‖ρ‖^2)+∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2:=by
  rw [←sg F (fun ρ=>‖ρ‖≤1)]
  congr 2; ext ρ; simp [F1]
 rw [hjy]
 refine add_le_add ?_ ?_
 ·calc ∑ ρ∈F0,(Qa ρ:ℝ)/‖ρ‖^2=∑ ρ∈F0.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)/‖ρ‖^2:=by
        symm
        refine s5 (fi _ _) fun ρ _ hnot=>?_
        have hm:Qa ρ=0:=by
         by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
        simp [hm]
   _≤∑ ρ∈(Qc 0 1).toFinset,(Qa ρ:ℝ)/‖ρ‖^2:=by
        refine sf (fun ρ hρ=>?_)
         (fun _ _ _=>dn (ca _) (sq_nonneg _))
        rw [mF]
        rcases mm.mp hρ with ⟨hF0,hJ⟩
        have haf:=(mm.mp hF0).2
        exact ⟨by simpa [md,ds] using haf,hJ⟩
 ·obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F1,‖ρ‖≤(2:ℝ)^N:=by
   by_cases hne:F1.Nonempty
   ·let M:=F1.sup' hne (fun ρ=>‖ρ‖)
    obtain ⟨N,hNM⟩:=exists_nat_gt M
    refine ⟨N,fun ρ hρ=>(Finset.le_sup' (f:=fun ρ=>‖ρ‖) hρ).trans ?_⟩
    exact hNM.le.trans (by
     have:=Nat.lt_two_pow_self (n:=N)
     exact_mod_cast this.le)
   ·rw [np] at hne
    exact ⟨0,by simp [hne]⟩
  have hga:∀ (s:Finset ℕ) (t:ℕ→Finset ℂ) (f:ℂ→ℝ),
   (∀ x,0≤f x)→∑ x∈s.biUnion t,f x≤∑ k∈s,∑ x∈t k,f x:=by
   intro s t f hf
   classical
   induction s using Finset.induction_on with
   | empty=>simp
   | insert a s ha ih=>
    rw [Finset.biUnion_insert,s7 ha]
    have haG:∑ x∈t a∪s.biUnion t,f x≤(∑ x∈t a,f x)+∑ x∈s.biUnion t,f x:=by
     rw [←Finset.sum_union_inter]
     linarith [Finset.sum_nonneg (s:=t a∩s.biUnion t) fun x _=>hf x]
    exact haG.trans (add_le_add_right ih _)
  have hfW:∀ (M:ℕ) (r:ℝ),1<r→ r≤(2:ℝ)^M→
   ∃ k<M,(2:ℝ)^k<r∧r≤(2:ℝ)^(k+1):=by
   intro M
   induction M with
   | zero=>intro r h1 h2; rw [pow_zero] at h2; linarith
   | succ m ih=>
    intro r h1 h2
    by_cases hm:(2:ℝ)^m<r
    ·exact ⟨m,Nat.lt_succ_self m,hm,h2⟩
    ·push Not at hm
     obtain ⟨k,hkm,hk1,hk2⟩:=ih r h1 hm
     exact ⟨k,hkm.trans (Nat.lt_succ_self m),hk1,hk2⟩
  have hql:∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2≤
   ∑ k∈ra N,
    ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
     (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2:=by
   calc ∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2=∑ ρ∈F1.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)/‖ρ‖^2:=by
         symm
         refine s5 (fi _ _) fun ρ _ hnot=>?_
         have:Qa ρ=0:=by
          by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
         simp [this]
    _≤∑ ρ∈(ra N).biUnion (fun k=>
         (Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
          (fun ρ=>(2:ℝ)^k<‖ρ‖)),(Qa ρ:ℝ)/‖ρ‖^2:=by
         refine sf (fun ρ hρ=>?_)
          fun _ _ _=>dn (ca _) (sq_nonneg _)
         rcases mm.mp hρ with ⟨hF1ρ,hJ⟩
         have hsv:1<‖ρ‖:=(mm.mp hF1ρ).2
         have hsZ:‖ρ‖≤(2:ℝ)^N:=hN ρ hF1ρ
         obtain ⟨k,hkN,hk1,hk2⟩:=hfW N ‖ρ‖ hsv hsZ
         rw [Finset.mem_biUnion]
         refine ⟨k,mr.mpr hkN,mm.mpr ⟨?_,hk1⟩⟩
         rw [mF]
         exact ⟨by simpa [md,ds] using hk2,hJ⟩
    _≤∑ k∈ra N,
         ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
          (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2:=
         hga _ _ _ fun _=>dn (ca _) (sq_nonneg _)
  refine hql.trans ((ss fun k _=>hot k).trans ?_)
  exact hf8.sum_le_tsum (ra N) fun k _=>by
   have:(1:ℝ)≤2*(2:ℝ)^(k+1)+4:=by
    have:=one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1); linarith
   have hag:0≤lg (2*(2:ℝ)^(k+1)+4):=ln this
   have haA:0<lg 2:=l0 (by norm_num)
   positivity
private noncomputable def QaB (k:ℕ) (z:ℂ):ℂ:=
 ∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)
private lemma Qc1 {k:ℕ} (hk:1≤k) {z:ℂ} (hz0:z≠0) (hz1:z≠1):
 QaB k z=
  (((k:ℂ)+1)^(1-z)-(k:ℂ)^(1-z))/(1-z)-
  (k:ℂ)*((((k:ℂ)+1)^(-z)-(k:ℂ)^(-z))/(-z)):=by
 have hc4:(0:ℝ)<(k:ℝ):=cp.mpr hk
 have hv:∀ x∈uc (k:ℝ) ((k:ℝ)+1),0<x:=by
  intro x hx
  rw [uI (by linarith : (k : ℝ)≤k+1)] at hx
  exact hc4.trans_le hx.1
 have heZ:(0:ℝ)∉uc (k:ℝ) ((k:ℝ)+1):=fun h=>(hv 0 h).ne rfl
 have hak:QaB k z=
  ∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),
   ((x:ℂ)^(-z)-(k:ℂ)*(x:ℂ)^(-(z+1))):=by
  refine i0 fun x hx=>?_
  have hx0:0<x:=hv x hx
  have hxc:(x:ℂ)≠0:=oR.mpr hx0.ne'
  have hl3:(x:ℂ)^(z+1)=(x:ℂ)^z*(x:ℂ):=by
   rw [Complex.cpow_add _ _ hxc,Complex.cpow_one]
  rw [os,ot,sub_div,hl3,Complex.cpow_neg,
   Complex.cpow_neg,hl3]
  field_simp [hxc,cw.mpr (Oi hxc)]
 rw [hak,i6,i1]
 ·have h1:=integral_cpow (a:=(k:ℝ)) (b:=(k:ℝ)+1) (r:=-z)
   (Or.inr ⟨by intro h; apply hz1; linear_combination -h,heZ⟩)
  have h2:=integral_cpow (a:=(k:ℝ)) (b:=(k:ℝ)+1) (r:=-(z+1))
   (Or.inr ⟨by intro h; apply hz0; linear_combination -h,heZ⟩)
  rw [h1,h2]
  push_cast
  have he1:-z+1=1-z:=by ring
  have he2:-(z+1)+1=-z:=by ring
  rw [he1,he2]
 ·exact intervalIntegral.intervalIntegrable_cpow (Or.inr heZ)
 ·exact (intervalIntegral.intervalIntegrable_cpow (Or.inr heZ)).const_mul _
private lemma Qba {k:ℕ} (hk:1≤k) {z:ℂ} (hz:0<z.re):
 ‖QaB k z‖≤((k:ℝ))^(-(z.re+1)):=by
 have hc4:(0:ℝ)<(k:ℝ):=cp.mpr hk
 rw [QaB]
 have hle:∀ x∈ic (k:ℝ) ((k:ℝ)+1),
  ‖((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)‖≤((k:ℝ))^(-(z.re+1)):=by
  intro x hx
  have hgT:0<x:=hc4.trans hx.1
  rw [nm,na,nr,af (sub_nonneg.mpr hx.1.le),
   nc hgT,Complex.add_re,o1,
   rn hc4.le,←oe]
  calc (x-k)/x^(z.re+1)≤1/x^(z.re+1):=by
        gcongr; linarith [hx.2]
   _≤1/(k:ℝ)^(z.re+1):=by
        exact od (rf hc4 _)
         (rr hc4.le hx.1.le (by linarith))
 calc ‖∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)‖≤((k:ℝ))^(-(z.re+1))* |((k:ℝ)+1)-(k:ℝ)| :=
       n5 fun x hx=>by
        rw [uo (by linarith : (k : ℝ)≤k+1)] at hx
        exact hle x hx
  _=((k:ℝ))^(-(z.re+1)):=by
       rw [show ((k:ℝ)+1)-(k:ℝ)=1 by ring,abs_one,m0]
private lemma QbE {z:ℂ} (hbD:1/5<z.re) (hz1:z≠1):
 ri z=1/(z-1)+1-z*∑' n:ℕ,QaB (n+1) z:=by
 let U:Set ℂ:={w:ℂ | 1/5<w.re} \ {1}
 have hgg:IsOpen U:=
  (iO ct cr).sdiff isClosed_singleton
 have hoF:IsPreconnected U:=by
  have hqQ:IsPathConnected U:=by
   refine ⟨2,⟨by norm_num,by norm_num⟩,fun w hw=>?_⟩
   by_cases him:w.im=0
   ·have h1:JoinedIn U 2 (2+I0):=by
     refine JoinedIn.ofLine (f:=fun t:ℝ=>(2:ℂ)+(t:ℂ)*I0)
      (by fun_prop) (by simp) (by simp) ?_
     rintro _ ⟨t,_,rfl⟩
     refine ⟨by simp; norm_num,?_⟩
     intro heq
     have hre:=cn r7 heq
     simp at hre
    have h2:JoinedIn U (2+I0) w:=by
     refine JoinedIn.ofLine
      (f:=fun t:ℝ=>((1-t:ℝ):ℂ)*(2+I0)+(t:ℂ)*w)
      (by fun_prop) (by simp) (by simp) ?_
     rintro _ ⟨t,ht,rfl⟩
     have hre:(((1-t:ℝ):ℂ)*(2+I0)+(t:ℂ)*w).re=
      (1-t)*2+t*w.re:=by simp
     have hjH:(((1-t:ℝ):ℂ)*(2+I0)+(t:ℂ)*w).im=1-t:=by
      simp [him]
     have hhL:1/5<w.re:=hw.1
     have ht0:0≤t:=ht.1
     have ht1:t≤1:=ht.2
     have hhV:0≤t*(w.re-1/5):=mg ht0 (by linarith)
     have hr9:0≤(1-t)*(9/5):=mg (by linarith) (by norm_num)
     have haL:(1-t)*2+t*w.re-1/5=(1-t)*(9/5)+t*(w.re-1/5):=by ring
     have hmZ:0<(1-t)*(9/5)+t*(w.re-1/5):=by
      rcases eq_or_lt_of_le ht0 with rfl | htp
      ·norm_num
      ·linarith [mul_pos htp (by linarith : 0<w.re-1/5)]
     refine ⟨by change 1/5<(((1-t : ℝ) : ℂ)*(2+I0)+(t:ℂ)*w).re; rw [hre]; linarith,fun heq=>?_⟩
     have hi:=cn Complex.im heq
     rw [hjH,Complex.one_im] at hi
     have hsH:t=1:=by linarith
     subst hsH
     simp at heq
     exact hw.2 heq
    exact h1.trans h2
   ·refine JoinedIn.ofLine
     (f:=fun t:ℝ=>((1-t:ℝ):ℂ)*2+(t:ℂ)*w)
     (by fun_prop) (by simp) (by simp) ?_
    rintro _ ⟨t,ht,rfl⟩
    have hre:(((1-t:ℝ):ℂ)*2+(t:ℂ)*w).re=(1-t)*2+t*w.re:=by simp
    have hjH:(((1-t:ℝ):ℂ)*2+(t:ℂ)*w).im=t*w.im:=by simp
    have hhL:1/5<w.re:=hw.1
    have ht0:0≤t:=ht.1
    have ht1:t≤1:=ht.2
    have hhV:0≤t*(w.re-1/5):=mg ht0 (by linarith)
    have hr9:0≤(1-t)*(9/5):=mg (by linarith) (by norm_num)
    have haL:(1-t)*2+t*w.re-1/5=(1-t)*(9/5)+t*(w.re-1/5):=by ring
    have hmZ:0<(1-t)*(9/5)+t*(w.re-1/5):=by
     rcases eq_or_lt_of_le ht0 with rfl | htp
     ·norm_num
     ·linarith [mul_pos htp (by linarith : 0<w.re-1/5)]
    refine ⟨by change 1/5<(((1-t : ℝ) : ℂ)*2+(t:ℂ)*w).re; rw [hre]; linarith,fun heq=>?_⟩
    have hi:=cn Complex.im heq
    rw [hjH,Complex.one_im] at hi
    have ht0:t=0:=by
     rcases mul_eq_zero.mp hi with h | h
     ·exact h
     ·exact absurd h him
    subst ht0
    simp at heq
  exact hqQ.isConnected.isPreconnected
 have hiF:Di ℂ (fun w:ℂ=>∑' n:ℕ,QaB (n+1) w) U:=by
  refine Complex.differentiableOn_tsum_of_summable_norm
   (u:=fun n:ℕ=>((n+1:ℝ))^(-(6/5:ℝ))) ?_ ?_ hgg ?_
  ·have:=sv.mpr (by norm_num : (1 : ℝ)<6/5)
   rw [←si 1] at this
   refine this.congr fun n=>?_
   rw [rn (by positivity),Nat.cast_add_one]
  ·intro n w hw
   have hw0:w≠0:=by intro h; have:=hw.1; rw [h] at this; norm_num at this
   have hw1:w≠1:=hw.2
   have hev:(fun u:ℂ=>QaB (n+1) u)=ᶠ[𝓝 w]
    (fun u:ℂ=>
     ((((n+1:ℕ):ℂ)+1)^(1-u)-((n+1:ℕ):ℂ)^(1-u))/(1-u)-
     ((n+1:ℕ):ℂ)*
      (((((n+1:ℕ):ℂ)+1)^(-u)-((n+1:ℕ):ℂ)^(-u))/(-u))):=by
    filter_upwards [(isOpen_ne.inter ip).mem_nhds ⟨hw0,hw1⟩] with u hu
    exact Qc1 (by omega) hu.1 hu.2
   refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
   have hbC:0<(((n+1:ℕ):ℂ)).re:=by simp; positivity
   have hfg:0<(((n+1:ℕ):ℂ)+1).re:=by simp; positivity
   have h1w:(1:ℂ)-w≠0:=sb.mpr hw1.symm
   have hnw:-w≠0:=neg_ne_zero.mpr hw0
   refine DifferentiableAt.sub
    (DifferentiableAt.div
     (DifferentiableAt.sub
      ((dr _).cpow ((dr _).sub di) (Oi hfg))
      ((dr _).cpow ((dr _).sub di) (Oi hbC)))
     ((dr _).sub di) h1w)
    ((dr _).mul
     (DifferentiableAt.div
      (DifferentiableAt.sub
       ((dr _).cpow di.neg (Oi hfg))
       ((dr _).cpow di.neg (Oi hbC)))
      di.neg hnw))
  ·intro n w hw
   have hhL:1/5<w.re:=hw.1
   have hle:=Qba (k:=n+1) (z:=w) (by omega) (by linarith)
   refine hle.trans ?_
   have h1:(1:ℝ)≤(n:ℝ)+1:=by linarith [ca (α:=ℝ) n]
   push_cast
   exact rl h1 (by linarith)
 let g:ℂ→ℂ:=fun w=>1/(w-1)+1-w*∑' n:ℕ,QaB (n+1) w
 have hdc:An ℂ g U:=by
  refine (DifferentiableOn.analyticOnNhd ?_ hgg)
  refine (((differentiableOn_const 1).div (dO.sub_const 1)
   fun w hw=>sb.mpr hw.2).add_const 1).sub
   (dO.mul hiF)
 have hg2:An ℂ ri U:=
  ay.mono fun w hw=>hw.2
 have hjC:∀ s:ℝ,1<s→ ri (s:ℂ)=g (s:ℂ):=by
  intro s hs
  have haR:∀ n:ℕ,QaB (n+1) (s:ℂ)=(Ze (n+1) s:ℂ):=by
   intro n
   rw [QaB,Ze,←intervalIntegral.integral_ofReal]
   refine i0 fun x hx=>?_
   rw [uI (by linarith : ((n+1 : ℕ) : ℝ)≤(n+1:ℕ)+1)] at hx
   have hx0:0<x:=lf (by positivity) hx.1
   push_cast
   rw [oc hx0.le]
   push_cast
   rfl
  have hsu:=ZetaAsymptotics.zeta_limit_aux1 hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  simp only [g,haR,←Complex.ofReal_tsum]
  have haW:(∑' n:ℕ,(1:ℂ)/((n:ℂ)+1)^(s:ℂ))=
   ((∑' n:ℕ,(1:ℝ)/((n:ℝ)+1)^s:ℝ):ℂ):=by
   rw [Complex.ofReal_tsum]
   congr 1 with n
   rw [Complex.ofReal_div,Complex.ofReal_one,oc (by positivity)]
   push_cast; rfl
  rw [haW]
  have hlN:((∑' n:ℕ,(1:ℝ)/((n:ℝ)+1)^s:ℝ):ℂ)-1/((s:ℂ)-1)=
   1-(s:ℂ)*((ZetaAsymptotics.termTSum s:ℝ):ℂ):=by
   exact_mod_cast hsu
  unfold ZetaAsymptotics.termTSum at hlN
  linear_combination hlN
 have hcw:∃ᶠ w in 𝓝[≠] (2:ℂ),ri w=g w:=by
  rw [Filter.frequently_iff]
  intro S hS
  rw [mem_nhdsWithin] at hS
  obtain ⟨V,hbg,h2V,hVS⟩:=hS
  obtain ⟨ε,hε,hhn⟩:=Metric.isOpen_iff.mp hbg 2 h2V
  refine ⟨((2+ε/2:ℝ):ℂ),hVS ⟨hhn ?_,?_⟩,hjC (2+ε/2) (by linarith)⟩
  ·rw [m6,d3,show ((2+ε/2:ℝ):ℂ)-2=((ε/2:ℝ):ℂ) by
    push_cast; ring,na,nr,ab (by linarith)]
   linarith
  ·intro h
   have hre:=cn r7 h
   simp at hre
   linarith
 exact hg2.eqOn_of_preconnected_of_frequently_eq hdc hoF ⟨by norm_num,by norm_num⟩ hcw
  ⟨hbD,hz1⟩
private lemma QbN {z:ℂ} (hbD:3/10≤z.re) (hz1:1≤‖z-1‖):
 ‖ri z‖≤2+5*‖z‖:=by
 have hlA:z≠1:=by
  intro h; rw [h,sub_self,norm_zero] at hz1; norm_num at hz1
 rw [QbE (by linarith) hlA]
 have hqB:‖∑' n:ℕ,QaB (n+1) z‖≤5:=by
  have haM:Su (fun n:ℕ=>((n+1:ℝ))^(-(13/10:ℝ))):=by
   have:=sv.mpr (by norm_num : (1 : ℝ)<13/10)
   rw [←si 1] at this
   refine this.congr fun n=>?_
   rw [rn (by positivity),Nat.cast_add_one]
  have hcH:‖∑' n:ℕ,QaB (n+1) z‖≤∑' n:ℕ,((n+1:ℝ))^(-(13/10:ℝ)):=by
   refine (nt ?_).trans (ts (fun n=>?_) ?_ haM)
   ·exact haM.of_nonneg_of_le (fun _=>nn _) fun n=>
     (Qba (by omega) (by linarith)).trans (by
      push_cast
      exact rl (by linarith [ca (α:=ℝ) n])
       (by linarith))
   ·exact (Qba (by omega) (by linarith)).trans (by
     push_cast
     exact rl (by linarith [ca (α:=ℝ) n])
      (by linarith))
   ·exact haM.of_nonneg_of_le (fun _=>nn _) fun n=>
     (Qba (by omega) (by linarith)).trans (by
      push_cast
      exact rl (by linarith [ca (α:=ℝ) n])
       (by linarith))
  refine hcH.trans ?_
  have had:∑' n:ℕ,((n+1:ℝ))^(-(13/10:ℝ))=
   1+∑' n:ℕ,((n+2:ℝ))^(-(13/10:ℝ)):=by
   rw [haM.tsum_eq_zero_add]
   simp only [cz,ze,Real.one_rpow]
   congr 1; apply tsum_congr; intro n; push_cast; ring_nf
  rw [had]
  have hcA:∑' n:ℕ,((n+2:ℝ))^(-(13/10:ℝ))≤10/3:=by
   have haB:∀ n:ℕ,((n+2:ℝ))^(-(13/10:ℝ))≤
    ∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(13/10:ℝ)):=by
    intro n
    rw [i2 (by linarith : (n : ℝ)+1≤(n:ℝ)+2)]
    have hc:((n+2:ℝ))^(-(13/10:ℝ))=
     ∫ _ in ic ((n:ℝ)+1) ((n:ℝ)+2),((n+2:ℝ))^(-(13/10:ℝ)):=by
     rw [setIntegral_const,sm,Real.volume_real_Ioc_of_le (by linarith)]
     ring
    rw [hc]
    refine sI (integrableOn_const (by simp)) ?_ ma fun x hx=>?_
    ·exact (intervalIntegral.intervalIntegrable_rpow
      (Or.inr (Set.notMem_uIcc_of_lt (by positivity) (by positivity)))).1
    ·exact rd (by linarith [hx.1]) hx.2 (by norm_num)
   have hjg:∀ n:ℕ,
    ∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(13/10:ℝ))=
     (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ))):=by
    intro n
    rw [integral_rpow (Or.inr ⟨by norm_num,
     Set.notMem_uIcc_of_lt (by positivity) (by positivity)⟩)]
    ring
   have hau:HasSum (fun n:ℕ=>
    (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ))))
    (10/3):=by
    rw [aq]
    ·have haV:∀ N:ℕ,
      ∑ n∈ra N,
       (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ)))=
       (10/3:ℝ)*(1-((N:ℝ)+1)^(-(3/10:ℝ))):=by
      intro N
      induction N with
      | zero=>simp
      | succ N ih=>
       rw [sn,ih]
       push_cast; ring
     simp_rw [haV]
     have hay:Te (fun N:ℕ=>((N:ℝ)+1)^(-(3/10:ℝ))) aT (𝓝 0):=
      (tp (by norm_num : (0 : ℝ)<3/10)).comp
       (tn.atTop_add te)
     have hq4:Te (fun N:ℕ=>(10/3:ℝ)*(1-((N:ℝ)+1)^(-(3/10:ℝ))))
      aT (𝓝 ((10/3:ℝ)*(1-0))):=
      te.mul (te.sub hay)
     simpa using hq4
    ·intro n
     refine mg (by norm_num) (sub_nonneg.mpr ?_)
     exact rd (by positivity) (by linarith) (by norm_num)
   rw [←hau.tsum_eq]
   refine ts (fun n=>(haB n).trans (le_of_eq (hjg n))) ?_
    hau.summable
   have:=(si 1).mpr haM
   refine this.congr fun n=>?_
   push_cast; ring_nf
  linarith
 have hinv:‖(1:ℂ)/(z-1)‖≤1:=by
  rw [nm,norm_one]
  exact div_le_one_of_le₀ hz1 (nn _)
 calc ‖1/(z-1)+1-z*∑' n:ℕ,QaB (n+1) z‖≤‖1/(z-1)+1‖+‖z*∑' n:ℕ,QaB (n+1) z‖:=nb _ _
  _≤(‖(1:ℂ)/(z-1)‖+‖(1:ℂ)‖)+‖z‖*‖∑' n:ℕ,QaB (n+1) z‖:=by
       rw [n0]; gcongr; exact nd _ _
  _≤(1+1)+‖z‖*5:=by rw [norm_one]; gcongr
  _=2+5*‖z‖:=by ring
private lemma Qbx (t:ℝ):
 (1/4:ℝ)≤‖ri (2+(t:ℂ)*I0)‖:=by
 have hre:1<(2+(t:ℂ)*I0).re:=by simp
 rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
 have hsum:Su (fun n:ℕ=>(1:ℂ)/((n:ℂ)+1)^(2+(t:ℂ)*I0)):=by
  have:=Complex.summable_one_div_nat_cpow.mpr hre
  rw [←si 1] at this
  simpa [Nat.cast_add_one] using this
 rw [hsum.tsum_eq_zero_add]
 simp only [cz,ze,Complex.one_cpow,div_one]
 have hku:‖∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0)‖≤3/4:=by
  have haM:Su (fun n:ℕ=>(1:ℝ)/(((n:ℝ)+2)^2)):=by
   have:=Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)
   rw [←si 2] at this
   simpa [Nat.cast_add] using this
  have hcH:‖∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0)‖≤
   ∑' n:ℕ,(1:ℝ)/((n:ℝ)+2)^2:=by
   have haB:∀ n:ℕ,
    ‖(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0)‖=
     (1:ℝ)/((n:ℝ)+2)^2:=by
    intro n
    have hJ:(0:ℝ)<(n:ℝ)+2:=by positivity
    rw [nm,norm_one,show (((n+1:ℕ):ℂ)+1)=(((n:ℝ)+2:ℝ):ℂ) by
     push_cast; ring,nc hJ]
    simp
   refine (nt (haM.congr fun n=>(haB n).symm)).trans (le_of_eq ?_)
   congr 1 with n; exact haB n
  refine hcH.trans ?_
  rw [haM.tsum_eq_zero_add]
  simp only [cz,ze]
  have hau:HasSum (fun n:ℕ=>(1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3)) (1/2):=by
   rw [aq]
   ·have haV:∀ N:ℕ,
     ∑ n∈ra N,((1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3))=
      1/2-1/((N:ℝ)+2):=by
     intro N
     induction N with
     | zero=>norm_num
     | succ N ih=>rw [sn,ih]; push_cast; ring
    simp_rw [haV]
    have hay:Te (fun N:ℕ=>(1:ℝ)/((N:ℝ)+2)) aT (𝓝 (0:ℝ)):=
     te.div_atTop
      (tn.atTop_add te)
    simpa using te.sub hay
   ·intro n
    exact sub_nonneg.mpr (od (by positivity) (by linarith))
  have hof:∑' n:ℕ,(1:ℝ)/(((n+1:ℕ):ℝ)+2)^2≤1/2:=by
   rw [←hau.tsum_eq]
   refine ts (fun n=>?_) ((si 1).mpr haM)
    hau.summable
   push_cast
   have h1:(0:ℝ)<(n:ℝ)+2:=by positivity
   have h2:(0:ℝ)<(n:ℝ)+3:=by positivity
   have haj:(1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3)=
    1/(((n:ℝ)+2)*((n:ℝ)+3)):=by field_simp; ring
   rw [haj,one_div_le_one_div (by positivity) (by positivity)]
   nlinarith
  linarith
 have hka:=norm_sub_norm_le (1:ℂ)
  (-∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0))
 simp only [sub_neg_eq_add,norm_one,norm_neg] at hka
 linarith
private lemma Qak {ρ:ℂ} (h0:0<ρ.re) (h1:ρ.re<1):
 Qa ρ=(an ri ρ).toNat:=by
 have hU:{s:ℂ | 0<s.re∧s.re<1}∈𝓝 ρ:=
  ((iO ct cr).inter
   (iO cr ct)).mem_nhds ⟨h0,h1⟩
 have hev:xi=ᶠ[𝓝 ρ] (fun s=>(s*(s-1)*Ga s)*ri s):=by
  filter_upwards [hU] with s hs
  have hs0:s≠0:=by intro h; rw [h] at hs; norm_num at hs
  have hs1:s≠1:=by intro h; rw [h] at hs; norm_num at hs
  exact Qu hs0 hs1 (Gn hs.1)
 have hfv:AnalyticAt ℂ (fun s=>s*(s-1)*Ga s) ρ:=by
  refine ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul ?_)
  have haj:Di ℂ Ga {s:ℂ | 0<s.re}:=by
   intro s hs
   have hG:=Complex.differentiableAt_Gamma (s/2) fun m=>by
    intro h; have hre:=cn r7 h
    simp only [Complex.div_ofNat_re,n1,n3] at hre
    have hhB:0<s.re:=hs
    linarith [ca (α:=ℝ) m]
   have hpi:Df ℂ (fun z:ℂ=>(p0:ℂ)^(-z/2)) s:=
    (dr _).cpow (di.neg.div_const 2)
     (Oi (by simp [ps]))
   exact (hpi.mul (hG.comp s (di.div_const 2))).differentiableWithinAt
  exact (haj.analyticOnNhd (iO ct cr)) ρ h0
 have hlv:ρ*(ρ-1)*Ga ρ≠0:=by
  have hρ0:ρ≠0:=by intro h; rw [h] at h0; norm_num at h0
  have hρ1:ρ≠1:=by intro h; rw [h] at h1; norm_num at h1
  exact mn (mn hρ0 (sb.mpr hρ1))
   (Gn h0)
 have hg2:AnalyticAt ℂ ri ρ:=
  ay ρ (by intro h; rw [h] at h1; norm_num at h1)
 have hmul:an (fun s=>(s*(s-1)*Ga s)*ri s) ρ=
  an (fun s=>s*(s-1)*Ga s) ρ+an ri ρ:=
  analyticOrderAt_mul hfv hg2
 rw [Qa,analyticOrderAt_congr hev,hmul,
  hfv.analyticOrderAt_eq_zero.mpr hlv,ze]
private lemma Qcx (hRH:Ri) {T:ℝ} (hT:5≤ |T|):
 ∑ ρ∈(Qc (2+(T:ℂ)*I0) (8/5)).toFinset,
  (Qa ρ:ℝ)≤20*lg (20*(|T| +5)):=by
 let c:ℂ:=2+(T:ℂ)*I0
 set M:ℝ:=2+5*(|T| +4)
 have hM:1≤M:=by linarith [ao T]
 have hi9:cd c |(17/10:ℝ)| ⊆({1}ᶜ:Set ℂ):=by
  intro z hz
  rw [ab (by norm_num : (0 : ℝ)<17/10),md,d3] at hz
  intro h1
  rw [Set.mem_singleton_iff] at h1
  subst h1
  have him: |(1-c).im| ≤‖1-c‖:=ai _
  have htJ:(1-c).im=-T:=by simp [c]
  rw [htJ,abs_neg] at him
  linarith
 have han:An ℂ ri (cd c |(17/10:ℝ)|):=
  ay.mono hi9
 have hlX:ri c≠0:=
  rZ (by simp [c])
 have hbound:∀ z∈Metric.sphere c |(17/10:ℝ)|,‖ri z‖≤M:=by
  intro z hz
  rw [ab (by norm_num : (0 : ℝ)<17/10),Metric.mem_sphere,d3] at hz
  have hbD:3/10≤z.re:=by
   have h1: |(z-c).re| ≤‖z-c‖:=a1 _
   have h2:(z-c).re=z.re-2:=by simp [c]
   rw [h2,hz] at h1
   linarith [(al.mp h1).1]
  have hz1:1≤‖z-1‖:=by
   have h1: |(z-c).im| ≤‖z-c‖:=ai _
   have h2:(z-c).im=z.im-T:=by simp [c]
   rw [h2,hz] at h1
   have h3: |(z-1).im| ≤‖z-1‖:=ai _
   have h4:(z-1).im=z.im:=by simp
   rw [h4] at h3
   have ha4: |T| - |z.im| ≤ |z.im-T| :=by
    have:=abs_sub_abs_le_abs_sub T z.im
    rwa [abs_sub_comm] at this
   linarith
  have hzn:‖z‖≤ |T| +4:=by
   have ha4:‖z‖≤‖z-c‖+‖c‖:=norm_le_norm_sub_add z c
   have hcn:‖c‖≤2+ |T| :=by
    calc ‖(2:ℂ)+(T:ℂ)*I0‖≤‖(2:ℂ)‖+‖(T:ℂ)*I0‖:=nd _ _
     _=2+ |T| :=by simp
   linarith
  exact (QbN hbD hz1).trans (by dsimp [M]; linarith)
 have hj:=han.sum_divisor_le (c:=c) (r:=8/5) (R:=17/10) (M:=M)
  (by norm_num) (by norm_num) hM hlX hbound
 have hgL:∑ ρ∈(Qc c (8/5)).toFinset,(Qa ρ:ℝ)≤
  ((∑ᶠ u,d4 ri (cd c |(8/5:ℝ)|) u:ℤ):ℝ):=by
  rw [ab (by norm_num : (0 : ℝ)<8/5)]
  have hbM:=(d4 ri (cd c (8/5))).finiteSupport
   (isCompact_closedBall c (8/5))
  rw [finsum_eq_sum_of_support_subset _ (fun u hu=>m3.mpr (hbM.mem_toFinset.mpr hu)),
   Int.cast_sum]
  have hE:(Qc c (8/5)).toFinset⊆hbM.toFinset:=by
   intro ρ hρ
   rw [mF] at hρ ⊢
   have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hρ.2)
   have hb7:Qa ρ=(an ri ρ).toNat:=
    Qak (by linarith) (by linarith)
   have hbB:An ℂ ri (cd c (8/5)):=
    han.mono (Metric.closedBall_subset_closedBall (by
     rw [ab (by norm_num : (0 : ℝ)<17/10)]; norm_num))
   have hcj:an ri ρ≠⊤:=by
    intro hfn
    have heq:Set.EqOn ri 0 ({1}ᶜ:Set ℂ):=
     ay.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by intro h; rw [h] at hre; norm_num at hre)
      (analyticOrderAt_eq_top.mp hfn)
    have h2:ri 2=0:=heq (by norm_num)
    exact rZ (by norm_num : (1 : ℝ)≤(2 : ℂ).re) h2
   simp only [Function.mem_support,MeromorphicOn.divisor_apply hbB.meromorphicOn hρ.1,
    (hbB ρ hρ.1).meromorphicOrderAt_eq,ne_eq]
   rw [←ENat.natCast_toNat hcj]
   change (((an ri ρ).toNat:ℤ)≠0)
   rw [←hb7]
   exact_mod_cast hρ.2.ne'
  have heC:∀ u∈hbM.toFinset,0≤(d4 ri (cd c (8/5)) u:ℝ):=by
   intro u _
   have hbB:An ℂ ri (cd c (8/5)):=
    han.mono (Metric.closedBall_subset_closedBall (by
     rw [ab (by norm_num : (0 : ℝ)<17/10)]; norm_num))
   by_cases haf:u∈cd c (8/5)
   ·rw [MeromorphicOn.divisor_apply hbB.meromorphicOn haf,
     (hbB u haf).meromorphicOrderAt_eq]
    cases hb7:an ri u with
    | top=>simp
    | coe n=>simp
   ·simp [haf]
  refine lr (le_of_eq ?_) (sf hE fun u hu _=>heC u hu)
  refine su rfl fun ρ hρ=>?_
  rw [mF] at hρ
  have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hρ.2)
  have hb7:Qa ρ=(an ri ρ).toNat:=
   Qak (by linarith) (by linarith)
  have hbB:An ℂ ri (cd c (8/5)):=
   han.mono (Metric.closedBall_subset_closedBall (by
    rw [ab (by norm_num : (0 : ℝ)<17/10)]; norm_num))
  have hcj:an ri ρ≠⊤:=by
   intro hfn
   have heq:Set.EqOn ri 0 ({1}ᶜ:Set ℂ):=
    ay.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
     (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
     (by intro h; rw [h] at hre; norm_num at hre)
     (analyticOrderAt_eq_top.mp hfn)
   exact rZ (by norm_num : (1 : ℝ)≤(2 : ℂ).re) (heq (by norm_num))
  rw [MeromorphicOn.divisor_apply hbB.meromorphicOn hρ.1,
   (hbB ρ hρ.1).meromorphicOrderAt_eq,←ENat.natCast_toNat hcj,←hb7]
  rfl
 refine hgL.trans (hj.trans ?_)
 have hjK:(1/20:ℝ)≤lg ((17/10:ℝ)/(8/5)):=by
  rw [show (17/10:ℝ)/(8/5)=17/16 by norm_num]
  have h:=Real.one_sub_inv_le_log_of_pos (x:=(17/16:ℝ)) (by norm_num)
  linarith
 have hek:M/‖ri c‖≤20*(|T| +5):=by
  have hl7:(1/4:ℝ)≤‖ri c‖:=Qbx T
  have hqs:0<‖ri c‖:=by linarith
  rw [df hqs]
  dsimp [M]
  nlinarith [ao T]
 have hjx:lg (M/‖ri c‖)≤lg (20*(|T| +5)):=
  ll (d0 (by linarith) (norm_pos_iff.mpr hlX)) hek
 have hdo:0≤lg (20*(|T| +5)):=ln (by linarith [ao T])
 calc lg (M/‖ri c‖)/lg ((17/10:ℝ)/(8/5))≤lg (20*(|T| +5))/(1/20):=
       div_le_div₀ hdo hjx (by norm_num) hjK
  _=20*lg (20*(|T| +5)):=by ring
private lemma Qbk {ρ:ℂ} (hρ:ρ≠0):
 an (fun z:ℂ=>1-z/ρ) ρ=1:=by
 have han:AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) ρ:=
  ((dt 1).sub (db.div_const ρ)).differentiableOn.analyticOnNhd
   isOpen_univ ρ (mv ρ)
 rw [show (1:ℕ∞)=((1:ℕ):ℕ∞) from rfl,han.analyticOrderAt_eq_natCast]
 refine ⟨fun _=>-ρ⁻¹,analyticAt_const,neg_ne_zero.mpr (inv_ne_zero hρ),
  Fi fun z=>?_⟩
 simp only [pow_one,sm]
 field_simp [hρ]
 ring
private lemma Qbs {ρ w:ℂ} (hρ:ρ≠0) (hw:w≠ρ):
 an (fun z:ℂ=>1-z/ρ) w=0:=by
 have han:AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) w:=
  ((dt 1).sub (db.div_const ρ)).differentiableOn.analyticOnNhd
   isOpen_univ w (mv w)
 refine han.analyticOrderAt_eq_zero.mpr fun h=>hw ?_
 have:w/ρ=1:=(s3.mp h).symm
 rw [←div_mul_cancel₀ w hρ,this,om]
private lemma Qch {f:ℂ→ℂ} (hf:De ℂ f) {ρ:ℂ} (hρ:ρ≠0)
 (m:ℕ) (hm:(m:ℕ∞)≤an f ρ):
 ∃ g:ℂ→ℂ,De ℂ g∧
  (∀ z:ℂ,f z=(1-z/ρ)^m*g z)∧
  an g ρ+(m:ℕ∞)=an f ρ∧
  (∀ w:ℂ,w≠ρ→an g w=an f w):=by
 induction m generalizing f with
 | zero=>
  exact ⟨f,hf,fun z=>by simp,by simp,fun _ _=>rfl⟩
 | succ m ih=>
  have hf0:f ρ=0:=by
   have han:AnalyticAt ℂ f ρ:=(hf.differentiableOn.analyticOnNhd isOpen_univ) ρ (mv ρ)
   by_contra hne
   have h0:an f ρ=0:=han.analyticOrderAt_eq_zero.mpr hne
   rw [h0] at hm
   exact absurd hm (by simp)
  let f₁:ℂ→ℂ:=fun z=>(-ρ)*dslope f ρ z
  have hf₁_diff:De ℂ f₁:=by
   have hd:Di ℂ (dslope f ρ) Set.univ:=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
   exact (dt (-ρ)).mul (differentiableOn_univ.mp hd)
  have hg6:∀ z:ℂ,f z=(1-z/ρ)*f₁ z:=by
   intro z
   have hE:=sub_smul_dslope f ρ z
   rw [sm,hf0,sub_zero] at hE
   have hbj:(1-z/ρ)*(-ρ)=z-ρ:=by field_simp [hρ]; ring
   dsimp only [f₁]
   rw [←m1,hbj,hE]
  have hgO:∀ w:ℂ,AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) w:=fun w=>
   ((dt 1).sub (db.div_const ρ)).differentiableOn.analyticOnNhd
    isOpen_univ w (mv w)
  have han_f₁:∀ w:ℂ,AnalyticAt ℂ f₁ w:=
   fun w=>(hf₁_diff.differentiableOn.analyticOnNhd isOpen_univ) w (mv w)
  have hord_ρ:an f₁ ρ+1=an f ρ:=by
   have hbr:f=fun z:ℂ=>(1-z/ρ)*f₁ z:=funext hg6
   have hmul:an (fun z:ℂ=>(1-z/ρ)*f₁ z) ρ=
    an (fun z:ℂ=>1-z/ρ) ρ+an f₁ ρ:=
    analyticOrderAt_mul (hgO ρ) (han_f₁ ρ)
   rw [hbr,hmul,Qbk hρ,add_comm]
  have hmO:∀ w:ℂ,w≠ρ→an f₁ w=an f w:=by
   intro w hw
   have hbr:f=fun z:ℂ=>(1-z/ρ)*f₁ z:=funext hg6
   have hmul:an (fun z:ℂ=>(1-z/ρ)*f₁ z) w=
    an (fun z:ℂ=>1-z/ρ) w+an f₁ w:=
    analyticOrderAt_mul (hgO w) (han_f₁ w)
   rw [hbr,hmul,Qbs hρ hw,ze]
  have hm1:(m:ℕ∞)≤an f₁ ρ:=by
   rw [←hord_ρ,Nat.cast_succ] at hm
   exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞)≠⊤)).mp hm
  obtain ⟨g,haD,hbE,hg_ord_ρ,hbW⟩:=ih hf₁_diff hm1
  refine ⟨g,haD,fun z=>?_,?_,fun w hw=>?_⟩
  ·rw [hg6 z,hbE z,pow_succ']; ring
  ·rw [Nat.cast_succ,←add_assoc,hg_ord_ρ,hord_ρ]
  ·rw [hbW w hw,hmO w hw]
private lemma QbK (R:ℝ):
 ∃ g:ℂ→ℂ,De ℂ g∧
  (∀ z:ℂ,xi z=
   (∏ ρ∈(Qc 0 R).toFinset,
    (1-z/ρ)^Qa ρ)*g z)∧
  (∀ z∈cd 0 R,g z≠0)∧
  g 0=1:=by
 let S:=(Qc 0 R).toFinset
 have hdU:∀ T:Finset ℂ,T⊆S→
  ∃ g:ℂ→ℂ,De ℂ g∧
   (∀ z:ℂ,xi z=(∏ ρ∈T,(1-z/ρ)^Qa ρ)*g z)∧
   (∀ ρ∈T,an g ρ=0)∧
   (∀ w∉T,an g w=an xi w):=by
  intro T
  classical
  induction T using Finset.induction_on with
  | empty=>
   intro _
   exact ⟨xi,QaM,fun _=>by simp,by simp,fun _ _=>rfl⟩
  | insert a s ha ih=>
   intro hE
   obtain ⟨g₀,hg₀_diff,hg₀_eq,hg₀_in,hg₀_out⟩:=
    ih ((Finset.subset_insert a s).trans hE)
   have haS:a∈S:=hE (m8 a s)
   have hpO:0<Qa a:=(mF _ |>.mp haS).2
   have hoD:a≠0:=by
    intro h0
    have hz:xi 0=0:=h0▸(Qk a).mp hpO
    rw [QaN] at hz
    exact one_ne_zero hz
   have hiD:an g₀ a=(Qa a:ℕ∞):=by
    rw [hg₀_out a ha,Qa,ENat.natCast_toNat (Qag a)]
   obtain ⟨g,haD,hbE,he8,hbW⟩:=
    Qch hg₀_diff hoD (Qa a) (le_of_eq hiD.symm)
   refine ⟨g,haD,fun z=>?_,fun ρ hρ=>?_,fun w hw=>?_⟩
   ·rw [Finset.prod_insert ha,hg₀_eq z,hbE z]; ring
   ·rcases mi.mp hρ with rfl | hρs
    ·rw [hiD] at he8
     exact WithTop.add_right_cancel (by simp : (Qa ρ : ℕ∞)≠⊤) (he8.trans (ze _).symm)
    ·rw [hbW ρ (fun h=>ha (h▸hρs)),hg₀_in ρ hρs]
   ·have hwa:w≠a:=fun h=>hw (h▸m8 a s)
    have hws:w∉s:=fun h=>hw (m4 h)
    rw [hbW w hwa,hg₀_out w hws]
 obtain ⟨g,haD,hbE,hq9,hnP⟩:=hdU S Subset.rfl
 refine ⟨g,haD,hbE,fun z hz=>?_,?_⟩
 ·have han:AnalyticAt ℂ g z:=(haD.differentiableOn.analyticOnNhd isOpen_univ) z (mv z)
  by_cases hzS:z∈S
  ·exact han.analyticOrderAt_eq_zero.mp (hq9 z hzS)
  ·have hmz:Qa z=0:=by
    by_contra hm
    exact hzS ((mF _).mpr ⟨hz,po hm⟩)
   have hb7:an g z=0:=by
    rw [hnP z hzS,←ENat.natCast_toNat (Qag z)]
    change ((Qa z:ℕ∞)=0)
    simp [hmz]
   exact han.analyticOrderAt_eq_zero.mp hb7
 ·have h0:=hbE 0
  simp only [QaN,zero_div,sub_zero,one_pow,Finset.prod_const_one,om] at h0
  exact h0.symm
private lemma QbL {S:Finset ℂ} {z:ℂ}
 (hρ0:∀ ρ∈S,ρ≠0) (hz:∀ ρ∈S,z≠ρ):
 logDeriv (fun w:ℂ=>∏ ρ∈S,(1-w/ρ)^Qa ρ) z=
  ∑ ρ∈S,(Qa ρ:ℂ)/(z-ρ):=by
 classical
 induction S using Finset.induction_on with
 | empty=>
  simp [lD]
 | insert a s ha ih=>
  have ha0:a≠0:=hρ0 a (m8 a s)
  have hza:z≠a:=hz a (m8 a s)
  have hkj:Df ℂ (fun w:ℂ=>(1-w/a)^Qa a) z:=by fun_prop
  have hki:Df ℂ (fun w:ℂ=>∏ ρ∈s,(1-w/ρ)^Qa ρ) z:=by
   fun_prop
  have hqm:(1-z/a)^Qa a≠0:=by
   refine pw _ fun h=>hza ?_
   have:z/a=1:=(s3.mp h).symm
   rw [←div_mul_cancel₀ z ha0,this,om]
  have hpJ:∏ ρ∈s,(1-z/ρ)^Qa ρ≠0:=by
   refine Finset.prod_ne_zero_iff.mpr fun ρ hρ=>pw _ fun h=>?_
   have hρne:=hρ0 ρ (m4 hρ)
   have hzρ:=hz ρ (m4 hρ)
   have:z/ρ=1:=(s3.mp h).symm
   exact hzρ (by rw [←div_mul_cancel₀ z hρne,this,om])
  have hdw:(fun w:ℂ=>∏ ρ∈insert a s,(1-w/ρ)^Qa ρ)=
   fun w:ℂ=>(1-w/a)^Qa a*∏ ρ∈s,(1-w/ρ)^Qa ρ:=by
   ext w; exact Finset.prod_insert ha
  have ho2:logDeriv (fun w:ℂ=>(1-w/a)^Qa a) z=(Qa a:ℂ)/(z-a):=by
   have hd:Ha (fun w:ℂ=>(1-w/a)^Qa a)
    ((Qa a:ℂ)*(1-z/a)^(Qa a-1)*(-a⁻¹)) z:=by
    have haL:Ha (fun w:ℂ=>1-w/a) (-a⁻¹) z:=by
     simpa [dq] using (hasDerivAt_const z (1:ℂ)).fun_sub
      ((aa z).div_const a)
    exact haL.pow (Qa a)
   rw [lD,hd.deriv]
   cases hm:Qa a with
   | zero=>simp
   | succ m=>
    have hsj:1-z/a≠0:=fun h=>hza (by
     have:z/a=1:=(s3.mp h).symm
     rw [←div_mul_cancel₀ z ha0,this,om])
    rw [Nat.succ_sub_one,pow_succ]
    field_simp [ha0,hsj,sb.mpr hza]
    ring
  have hld:=logDeriv_mul z hqm hpJ hkj hki
  rw [hdw,hld,ho2,
   ih (fun ρ hρ=>hρ0 ρ (m4 hρ))
    (fun ρ hρ=>hz ρ (m4 hρ)),s7 ha]
private lemma Qbq {R:ℝ} (hR:4≤R) {z:ℂ}
 (hzR:‖z‖≤R/4) (hkV:xi z≠0):
 ‖de xi z/xi z-de xi 0-
  ∑ ρ∈(Qc 0 R).toFinset,
   (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖≤
  192*(2*R+4)*lg (2*R+4)/R^2*‖z‖:=by
 let S:=(Qc 0 R).toFinset
 obtain ⟨g,haD,hbE,hhb,hg0⟩:=QbK R
 set M₀:ℝ:=3*(2*R+4)*lg (2*R+4)
 have hM₀_pos:0<M₀:=by
  have hag:0<lg (2*R+4):=l0 (by linarith)
  positivity
 have hdK:∀ w∈Metric.sphere (0:ℂ) (2*R),‖g w‖≤ep M₀:=by
  intro w hw
  rw [Metric.mem_sphere,ds] at hw
  have hkk:(1:ℝ)≤‖∏ ρ∈S,(1-w/ρ)^Qa ρ‖:=by
   rw [norm_prod]
   refine Finset.one_le_prod fun ρ hρ=>?_
   rw [norm_pow]
   refine one_le_pow₀ ?_
   have hρ_mem:=(mF _).mp hρ
   have hρ_le:‖ρ‖≤R:=by simpa [md,ds] using hρ_mem.1
   have hρ_pos:0<‖ρ‖:=by
    refine norm_pos_iff.mpr fun h0=>?_
    have:=h0▸(Qk ρ).mp hρ_mem.2
    rw [QaN] at this; exact one_ne_zero this
   have hgL:(2:ℝ)≤‖w/ρ‖:=by
    rw [nm,hw,lv hρ_pos]
    linarith
   have ha4:=norm_sub_norm_le (w/ρ) 1
   rw [norm_sub_rev,norm_one] at ha4
   linarith
  have heq:=cn norm (hbE w)
  rw [n0] at heq
  have hpT:‖xi w‖≤ep M₀:=by
   have:=Qc8 w
   rwa [hw] at this
  calc ‖g w‖≤‖∏ ρ∈S,(1-w/ρ)^Qa ρ‖*‖g w‖:=
        le_mul_of_one_le_left (nn _) hkk
   _=‖xi w‖:=heq.symm
   _≤ep M₀:=hpT
 have hgf:∀ w∈cd (0:ℂ) (2*R),‖g w‖≤ep M₀:=by
  have hqA:frontier (ba (0:ℂ) (2*R))⊆Metric.sphere (0:ℂ) (2*R):=
   Metric.frontier_ball_subset_sphere
  have hcl:closure (ba (0:ℂ) (2*R))=cd (0:ℂ) (2*R):=
   closure_ball 0 (by linarith)
  intro w hw
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
   haD.diffContOnCl (fun u hu=>hdK u (hqA hu)) (hcl▸hw)
 have hcI:Di ℂ (fun w=>de g w/g w) (ba 0 R):=by
  refine (haD.deriv.differentiableOn).div haD.differentiableOn fun w hw=>?_
  exact hhb w (bl hw)
 obtain ⟨h,hh0,hdl⟩:=hcI.isExactOn_ball.with_val_at 0 0
 have het:Di ℂ h (ba 0 R):=
  fun w hw=>(hdl w hw).differentiableAt.differentiableWithinAt
 have hd8:∀ w∈ba (0:ℂ) R,e3 (h w)=g w:=by
  have hcO:∀ w∈ba (0:ℂ) R,
   Ha (fun u=>g u*e3 (-h u)) 0 w:=by
   intro w hw
   have hd1:Ha g (de g w) w:=(haD w).hasDerivAt
   have hd2:Ha (fun u=>e3 (-h u))
    (e3 (-h w)*-(de g w/g w)) w:=
    ((hdl w hw).neg).cexp
   have hmul:=hd1.fun_mul hd2
   have hgw:g w≠0:=hhb w (bl hw)
   have hzero:de g w*e3 (-h w)+g w*(e3 (-h w)*-(de g w/g w))=0:=by
    field_simp [hgw]; ring
   rwa [hzero] at hmul
  have hconst:∀ w∈ba (0:ℂ) R,
   g w*e3 (-h w)=g 0*e3 (-h 0):=fun w hw=>
   (convex_ball (0:ℂ) R).is_const_of_fderivWithin_eq_zero
    (fun u hu=>(hcO u hu).differentiableAt.differentiableWithinAt)
    (fun u hu=>by
     rw [fderivWithin_of_isOpen Metric.isOpen_ball hu,(hcO u hu).hasFDerivAt.fderiv]
     simp)
    hw (Metric.mem_ball_self (by linarith))
  intro w hw
  have h1:=hconst w hw
  rw [hg0,hh0,neg_zero,Complex.exp_zero,m0] at h1
  calc e3 (h w)=(g w*e3 (-h w))*e3 (h w):=by rw [h1,om]
   _=g w*(e3 (-h w)*e3 (h w)):=by ring
   _=g w*e3 (-h w+h w):=by rw [←Complex.exp_add]
   _=g w:=by simp
 have hj6:Set.MapsTo h (ba 0 R) {w:ℂ | w.re≤M₀}:=by
  intro w hw
  change (h w).re≤M₀
  have hb6:‖e3 (h w)‖=ep (h w).re:=Complex.norm_exp (h w)
  rw [hd8 w hw] at hb6
  have hsw:‖g w‖≤ep M₀:=hgf w (by
   rw [md,ds]
   have:‖w‖<R:=by simpa [m6,ds] using hw
   linarith)
  exact Real.exp_le_exp.mp (hb6▸hsw)
 have heS:∀ w∈cd (0:ℂ) (R/2),‖h w‖≤2*M₀:=by
  intro w hw
  have hwn:‖w‖≤R/2:=by simpa [md,ds] using hw
  have hec:w∈ba (0:ℂ) R:=by
   rw [m6,ds]; linarith
  have hbc:=Complex.borelCaratheodory_zero hM₀_pos het hj6 (by linarith) hec hh0
  refine hbc.trans ?_
  rw [df (by linarith : 0<R-‖w‖)]
  nlinarith
 have heP:∀ c∈cd (0:ℂ) (R/4),
  ‖de (de h) c‖≤64*M₀/R^2:=by
  intro c hc
  have hcn:‖c‖≤R/4:=by simpa [md,ds] using hc
  have heN:cd c (R/4)⊆cd 0 (R/2):=by
   intro w hw
   rw [md,d3] at hw
   rw [md,ds]
   have ha4:‖w‖≤‖w-c‖+‖c‖:=norm_le_norm_sub_add w c
   linarith
  have hjs:cd c (R/4)⊆ba 0 R:=fun w hw=>by
   have h1:‖w‖≤R/2:=by simpa [md,ds] using heN hw
   rw [m6,ds]; linarith
  have hgP:=(het.mono hjs).circleIntegral_one_div_sub_center_pow_smul
   (by linarith : 0<R/4) 2
  have hrh:iteratedDeriv 2 h c=de (de h) c:=by
   simp [iteratedDeriv_succ]
  rw [hrh] at hgP
  have hcJ:‖∮ w in C(c,R/4),(1/(w-c)^3)•h w‖≤
   (2*p0*(R/4))*(2*M₀/(R/4)^3):=by
   refine circleIntegral.norm_integral_le_of_norm_le_const (by linarith) fun w hw=>?_
   have hwc:‖w-c‖=R/4:=by
    simpa [Metric.mem_sphere,d3,ab (by linarith : 0<R/4)] using hw
   have hmv:w∈cd 0 (R/2):=
    heN (Metric.sphere_subset_closedBall (by
     simpa [ab (by linarith : 0<R/4)] using hw))
   rw [sm,n0,nm,norm_one,norm_pow,hwc,one_div_mul_eq_div]
   exact dd (heS w hmv) (by positivity)
  have hiE:‖(2*p0*I0/((2:ℕ).factorial:ℂ))•de (de h) c‖=
   p0*‖de (de h) c‖:=by
   rw [sm,n0,nm]
   simp [Nat.factorial,ab ps]
  rw [hgP] at hcJ
  rw [hiE] at hcJ
  have hR4:(0:ℝ)<R/4:=by linarith
  have hpi:0<p0:=ps
  have h1:p0*‖de (de h) c‖≤p0*(64*M₀/R^2):=by
   refine hcJ.trans (le_of_eq ?_)
   field_simp [hR4.ne',(by linarith : R≠0)]
   ring
  exact le_of_mul_le_mul_left h1 hpi
 have hhC:‖de h z-de h 0‖≤(64*M₀/R^2)*‖z‖:=by
  have hkF:∀ w∈cd (0:ℂ) (R/4),Df ℂ (de h) w:=by
   intro w hw
   have hec:w∈ba (0:ℂ) R:=by
    rw [md,ds] at hw
    rw [m6,ds]; linarith
   exact (het.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hec)
  have h:=(convex_closedBall (0:ℂ) (R/4)).norm_image_sub_le_of_norm_deriv_le hkF
   heP (mB (by linarith))
   (by simpa [md,ds] using hzR)
  simpa only [sub_zero] using h
 have hρ0:∀ ρ∈S,ρ≠0:=by
  intro ρ hρ h0
  have:=h0▸(Qk ρ).mp ((mF _).mp hρ).2
  rw [QaN] at this; exact one_ne_zero this
 have hzρ:∀ ρ∈S,z≠ρ:=by
  intro ρ hρ hEq
  exact hkV (hEq▸(Qk ρ).mp ((mF _).mp hρ).2)
 have h0ρ:∀ ρ∈S,(0:ℂ)≠ρ:=fun ρ hρ h0=>hρ0 ρ hρ h0.symm
 have hdJ:∀ w∈ba (0:ℂ) R,(∀ ρ∈S,w≠ρ)→
  de xi w/xi w=(∑ ρ∈S,(Qa ρ:ℂ)/(w-ρ))+de h w:=by
  intro w hw hwρ
  have hng:Df ℂ (fun u=>∏ ρ∈S,(1-u/ρ)^Qa ρ) w:=by
   fun_prop
  have hrx:∏ ρ∈S,(1-w/ρ)^Qa ρ≠0:=by
   refine Finset.prod_ne_zero_iff.mpr fun ρ hρ=>pw _ fun h=>?_
   have:w/ρ=1:=(s3.mp h).symm
   exact hwρ ρ hρ (by rw [←div_mul_cancel₀ w (hρ0 ρ hρ),this,om])
  have hnA:g w≠0:=hhb w (bl hw)
  have hbr:xi=fun u=>(∏ ρ∈S,(1-u/ρ)^Qa ρ)*g u:=funext hbE
  have hld:=logDeriv_mul w hrx hnA hng (haD w)
  rw [←hbr] at hld
  rw [←lD,hld,QbL hρ0 hwρ,lD,
   (hdl w hw).deriv]
 have hmt:z∈ba (0:ℂ) R:=by
  rw [m6,ds]; linarith
 have hms:(0:ℂ)∈ba (0:ℂ) R:=Metric.mem_ball_self (by linarith)
 have hh7:=hdJ z hmt hzρ
 have hl6:=hdJ 0 hms h0ρ
 rw [QaN,div_one] at hl6
 have hpI:de xi z/xi z-de xi 0-
  ∑ ρ∈S,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)=de h z-de h 0:=by
  rw [hh7,hl6]
  have haW:(∑ ρ∈S,(Qa ρ:ℂ)/(z-ρ))-(∑ ρ∈S,(Qa ρ:ℂ)/(0-ρ))=
   ∑ ρ∈S,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
   rw [←s8]
   refine su rfl fun ρ _=>?_
   ring
  linear_combination haW
 rw [hpI]
 refine hhC.trans (le_of_eq ?_)
 dsimp only [M₀]
 ring
lemma Qao (z:ℂ):
 Su (fun ρ:ℂ=>(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)):=by
 have hbX:Su (fun ρ:ℂ=>‖(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖):=by
  have has:Su (fun ρ:ℂ=>(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2)):=
   Qy.mul_left (2*‖z‖)
  refine Summable.of_norm_bounded_eventually (g:=fun ρ:ℂ=>(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2))
   has ?_
  rw [Filter.eventually_cofinite]
  refine (Qc 0 (2*‖z‖+1)).subset fun ρ hρ=>?_
  simp only [Set.mem_ofPred_eq,not_le] at hρ
  by_contra hnot
  by_cases hm:Qa ρ=0
  ·simp [hm] at hρ
  ·have hJ:0<Qa ρ:=po hm
   have hgt:2*‖z‖+1<‖ρ‖:=by
    by_contra hle; push Not at hle
    exact hnot ⟨by simpa [md,ds] using hle,hJ⟩
   have hρ0:ρ≠0:=norm_pos_iff.mp (by linarith [nn z])
   have hzρ:z-ρ≠0:=by
    intro h; have:z=ρ:=s3.mp h; subst this; linarith [nn z]
   have h1:1/(z-ρ)+1/ρ=z/(ρ*(z-ρ)):=by field_simp [hρ0,hzρ]; ring
   have hgJ:‖ρ‖/2≤‖z-ρ‖:=by
    have ha4:=norm_sub_norm_le ρ z
    rw [norm_sub_rev] at ha4
    linarith
   have hil:‖(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖≤
    (2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2):=by
    rw [h1,n0,nm,n0,nC]
    have hρpos:0<‖ρ‖:=by linarith [nn z]
    have haN:‖ρ‖*(‖ρ‖/2)≤‖ρ‖*‖z-ρ‖:=
     mf hgJ hρpos.le
    calc (Qa ρ:ℝ)*(‖z‖/(‖ρ‖*‖z-ρ‖))≤(Qa ρ:ℝ)*(‖z‖/(‖ρ‖*(‖ρ‖/2))):=by
          gcongr
     _=(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2):=by
          field_simp [hρpos.ne']
   rw [nf (nn _)] at hρ
   exact not_le_of_gt hρ hil
 exact hbX.of_norm
lemma QaW {z:ℂ} (hz:xi z≠0):
 de xi z/xi z=de xi 0+
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
 have hsum:Su (fun ρ:ℂ=>(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)):=
  Qao z
 have hiO:Te (fun n:ℕ=>
  ∑ ρ∈(Qc 0 (n:ℝ)).toFinset,
   (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))
  aT (𝓝 (∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))):=by
  rw [ta]
  intro ε hε
  obtain ⟨F,hF⟩:=(ta.mp hsum.hasSum) ε hε
  let F':=F.filter (fun ρ=>0<Qa ρ)
  obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F',‖ρ‖≤(N:ℝ):=by
   by_cases hne:F'.Nonempty
   ·obtain ⟨N,hN⟩:=exists_nat_ge (F'.sup' hne fun ρ=>‖ρ‖)
    exact ⟨N,fun ρ hρ=>(Finset.le_sup' (f:=fun ρ=>‖ρ‖) hρ).trans hN⟩
   ·rw [np] at hne
    exact ⟨0,by simp [hne]⟩
  refine ⟨N,fun n hn=>?_⟩
  let S_n:=(Qc 0 (n:ℝ)).toFinset
  have hE:F⊆S_n∪F:=Finset.subset_union_right
  have hel:∑ ρ∈S_n,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)=
   ∑ ρ∈S_n∪F,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
   refine s5 Finset.subset_union_left fun ρ hρU hρnot=>?_
   rcases Finset.mem_union.mp hρU with hS | hrj
   ·exact absurd hS hρnot
   ·by_cases hm:Qa ρ=0
    ·simp [hm]
    ·exfalso
     apply hρnot
     rw [mF]
     have hρF':ρ∈F':=mm.mpr ⟨hrj,po hm⟩
     have hle:‖ρ‖≤(n:ℝ):=(hN ρ hρF').trans (Nat.cast_le.mpr hn)
     exact ⟨by simpa [md,ds] using hle,po hm⟩
  rw [hel]
  exact hF (S_n∪F) hE
 have hi7:Te (fun n:ℕ=>
  de xi z/xi z-de xi 0-
   ∑ ρ∈(Qc 0 (n:ℝ)).toFinset,
    (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)) aT (𝓝 0):=by
  rw [tz]
  refine s6 (a:=fun n:ℕ=>
   192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖) ?_ ?_
  ·filter_upwards [ee (max 4 (Nat.ceil (4*‖z‖)))] with n hn
   have hn4:(4:ℝ)≤(n:ℝ):=by exact_mod_cast lr (le_max_left _ _) hn
   have hnz:‖z‖≤(n:ℝ)/4:=by
    have h1:4*‖z‖≤(n:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast lr (le_max_right _ _) hn)
    linarith
   rw [nf (nn _)]
   exact Qbq hn4 hnz hz
  ·
   refine s6 (a:=fun n:ℕ=>(384*6*‖z‖)*((n:ℝ)^(-(1/2:ℝ)))) ?_ ?_
   ·filter_upwards [ee 4] with n hn
    have hn4:(4:ℝ)≤(n:ℝ):=by exact_mod_cast hn
    have h2n:2*(n:ℝ)+4≤3*(n:ℝ):=by linarith
    have hav:lg (2*(n:ℝ)+4)≤2*s0 (3*(n:ℝ)):=by
     have h1:lg (2*(n:ℝ)+4)≤lg (3*(n:ℝ)):=
      ll (by linarith) h2n
     have h2:lg (3*(n:ℝ))=2*lg (s0 (3*(n:ℝ))):=by
      rw [Real.log_sqrt (by linarith)]; ring
     have h3:lg (s0 (3*(n:ℝ)))≤ s0 (3*(n:ℝ))-1:=
      lu (Real.sqrt_pos.mpr (by linarith))
     linarith
    have hva:s0 (3*(n:ℝ))≤2*s0 (n:ℝ):=by
     rw [Real.sqrt_mul (by norm_num)]
     have:s0 3≤2:=by
      rw [Real.sqrt_le_iff]; norm_num
     nlinarith [Real.sqrt_nonneg (n:ℝ)]
    have hnn:0≤192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖:=by
     have:=ln (by linarith : (1 : ℝ)≤2*(n : ℝ)+4)
     positivity
    rw [nf hnn]
    have haI:192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)≤
     192*(3*(n:ℝ))*(4*s0 (n:ℝ)):=by
     have hcg:=ln (by linarith : (1 : ℝ)≤2*(n : ℝ)+4)
     have h4s:lg (2*(n:ℝ)+4)≤4*s0 (n:ℝ):=by linarith
     nlinarith [Real.sqrt_nonneg (n:ℝ)]
    calc 192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖≤192*(3*(n:ℝ))*(4*s0 (n:ℝ))/(n:ℝ)^2*‖z‖:=by
          gcongr
     _=(384*6*‖z‖)*((n:ℝ)^(-(1/2:ℝ))):=by
          rw [sw,rn (by linarith)]
          have hn0:(n:ℝ)≠0:=by linarith
          have hlx:(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=(n:ℝ):=by
           rw [←ro (by linarith)]; norm_num
          have hnR:(n:ℝ)^(1/2:ℝ)≠0:=(rf (by linarith) _).ne'
          field_simp [hn0,hnR]
          rw [sq,hlx]
          ring
   ·have hay:Te (fun n:ℕ=>((n:ℝ))^(-(1/2:ℝ))) aT (𝓝 0):=
     (tp (by norm_num : (0 : ℝ)<1/2)).comp tn
    simpa using (te (x:=384*6*‖z‖)).mul hay
 have hhe:Te (fun n:ℕ=>
  de xi z/xi z-de xi 0-
   ∑ ρ∈(Qc 0 (n:ℝ)).toFinset,
    (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))
  aT (𝓝 (de xi z/xi z-de xi 0-
   ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))):=
  te.sub hiO
 have hzero:=td hhe hi7
 exact s3.mp hzero |>sub_eq_iff_eq_add.mp |>fun h=>by
  linear_combination h
lemma QbV (hRH:Ri):
 ∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2=
  2+eu-lg (4*p0):=by
 have h1:=QaW (z:=1) (by rw [Qc4]; exact one_ne_zero)
 rw [Qc4,div_one] at h1
 have haB:∀ ρ:ℂ,(Qa ρ:ℂ)*(1/(1-ρ)+1/ρ)=
  (((Qa ρ:ℝ)/‖ρ‖^2:ℝ):ℂ):=by
  intro ρ
  by_cases hm:Qa ρ=0
  ·simp [hm]
  ·have hzero:xi ρ=0:=(Qk ρ).mp (po hm)
   have hre:ρ.re=1/2:=Qo hRH hzero
   have hρ0:ρ≠0:=by intro h; rw [h] at hre; norm_num at hre
   have h1ρ:1-ρ≠0:=by intro h; have:=s3.mp h; rw [←this] at hre; norm_num at hre
   have he3:1-ρ=sa ℂ ρ:=by
    apply Complex.ext
    ·simp [hre]; norm_num
    ·simp
   have hah:ρ*(1-ρ)=((‖ρ‖^2:ℝ):ℂ):=by
    rw [he3,Complex.mul_conj,nS,Complex.ofReal_pow]
   have hsum:1/(1-ρ)+1/ρ=1/((‖ρ‖^2:ℝ):ℂ):=by
    rw [←hah]
    field_simp [hρ0,h1ρ]
    ring
   rw [hsum,Complex.ofReal_div,ot,Complex.ofReal_pow]
   ring
 simp_rw [haB,←Complex.ofReal_tsum] at h1
 have hre:=cn r7 h1
 rw [Complex.add_re,oa,Qdq,Qct] at hre
 have hag:(l3 (4*p0)).re=lg (4*p0):=by
  rw [←oN,←ou,←oo (by positivity),
   oa]
 simp only [Complex.add_re,Complex.div_ofNat_re,s4,oa,
  o1,n1,hag] at hre
 linarith
lemma Qav (hRH:Ri):
 ∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2<49/1000:=by
 rw [QbV hRH]
 exact Qbm
private lemma Qbc {w:ℂ} (hw:0<w.re):
 Su (fun k:ℕ=>(1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
 have has:Su (fun k:ℕ=>‖w‖/((k:ℝ)+1)^2):=by
  have:=(Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).mul_left ‖w‖
  rw [←si 1] at this
  exact this.congr fun k=>by push_cast; ring
 refine ob has fun k=>?_
 have hk1:((k:ℂ)+1)≠0:=fun h=>by
  have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) k]
 have hkl:w+(k:ℂ)+1≠0:=fun h=>by
  have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) k]
 have haj:(1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)=
  w/(((k:ℂ)+1)*(w+(k:ℂ)+1)):=by field_simp [hk1,hkl]; ring
 rw [haj,nm,n0]
 have h1:‖(k:ℂ)+1‖=(k:ℝ)+1:=by
  rw [←ot,←Complex.ofReal_one,←Complex.ofReal_add,
   na,nr,ab (by positivity)]
 have h2:(k:ℝ)+1≤‖w+(k:ℂ)+1‖:=
  (by simp; linarith : (k:ℝ)+1≤(w+(k:ℂ)+1).re).trans (Complex.re_le_norm _)
 rw [h1,sq]
 exact d1 (nn w) (by positivity)
  (mf h2 (by positivity))
private lemma QcQ {w:ℂ} (hw:0<w.re) {n:ℕ} (hn:n≠0):
 logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w=
  l3 (n:ℂ)-∑ j∈ra (n+1),(w+(j:ℂ))⁻¹:=by
 have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
 have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
 have hgx:((n.factorial:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 have hfo:∀ j:ℕ,w+(j:ℂ)≠0:=fun j h=>by
  have hre:=cn r7 h
  simp only [Complex.add_re,n3,Complex.zero_re] at hre
  linarith [ca (α:=ℝ) j]
 have hiX:Df ℂ (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)) w:=
  ((dr _).cpow di (Oi (by simp [hX]))).mul_const _
 have hmW:(n:ℂ)^w*(n.factorial:ℂ)≠0:=
  mn (cw.mpr (Oi hnc)) hgx
 have hig:Df ℂ (fun z:ℂ=>∏ j∈ra (n+1),(z+(j:ℂ))) w:=by
  fun_prop
 have heb:∏ j∈ra (n+1),(w+(j:ℂ))≠0:=
  Finset.prod_ne_zero_iff.mpr fun j _=>hfo j
 have hmh:logDeriv (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)) w=l3 (n:ℂ):=by
  have hd:Ha (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ))
   ((n:ℂ)^w*l3 (n:ℂ)*(n.factorial:ℂ)) w:=by
   simpa using ((aa w).const_cpow (Oi hnc)).mul_const (n.factorial:ℂ)
  rw [lD,hd.deriv]
  field_simp [cw.mpr (Oi hnc),hgx]
 have hmw:∀ m:ℕ,
  logDeriv (fun z:ℂ=>∏ j∈ra m,(z+(j:ℂ))) w=
   ∑ j∈ra m,(w+(j:ℂ))⁻¹:=by
  intro m
  induction m with
  | zero=>simp [lD]
  | succ m ih=>
   have hdw:(fun z:ℂ=>∏ j∈ra (m+1),(z+(j:ℂ)))=
    fun z:ℂ=>(∏ j∈ra m,(z+(j:ℂ)))*(z+(m:ℂ)):=by
    ext z; exact Finset.prod_range_succ _ m
   have htW:logDeriv (fun z:ℂ=>z+(m:ℂ)) w=(w+(m:ℂ))⁻¹:=by
    have hd:Ha (fun z:ℂ=>z+(m:ℂ)) 1 w:=(aa w).add_const _
    rw [lD,hd.deriv,oe]
   rw [hdw,logDeriv_mul w (Finset.prod_ne_zero_iff.mpr fun j _=>hfo j) (hfo m)
    (by fun_prop) (by fun_prop),ih,htW,sn]
 change logDeriv (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)/
  ∏ j∈ra (n+1),(z+(j:ℂ))) w=_
 rw [logDeriv_div w hmW heb hiX hig,hmh,hmw (n+1)]
lemma Qda {w:ℂ} (hw:0<w.re):
 dg w=-eu-w⁻¹+
  ∑' k:ℕ,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
 let r:ℝ:=w.re/2
 have hr:0<r:=half_pos hw
 have hfH:∀ z∈ba w r,r<z.re∧z.re<3*r:=by
  intro z hz
  rw [m6,d3] at hz
  have hfu:=abs_lt.mp (by simpa [s4] using (a1 (z-w)).trans_lt hz)
  have hvt:w.re=2*r:=by dsimp [r]; ring
  exact ⟨by linarith,by linarith⟩
 let g:ℕ→ℝ→ℝ:=fun n x=>
  |(ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x-ep (-x)| *
   (x^(r-1)+x^(3*r-1))
 let dom:ℝ→ℝ:=fun x=>2*ep (-x)*(x^(r-1)+x^(3*r-1))
 have hfj:In dom (Io 0):=by
  have h1:=(Gm hr).const_mul 2
  have h2:=(Gm (by linarith : 0<3*r)).const_mul 2
  exact (h1.add h2).congr (Fi fun x=>by dsimp [dom]; ring)
 have hbJ:∀ n:ℕ,AE (g n) (Me.restrict (Io 0)):=fun n=>
  ((((ct.sub (c1.div_const _)).pow n).aestronglyMeasurable.indicator
   ma).sub (cx.comp continuous_neg).aestronglyMeasurable).norm.mul
  (((c0.rpow_const fun x hx=>Oi (by have : (0 : ℝ)<x:=hx; change x≠0; linarith)).add
   (c0.rpow_const fun x hx=>Oi (by have : (0 : ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable me)
 have hlO:∀ n:ℕ,∀ᵐ x ∂Me.restrict (Io (0:ℝ)),‖g n x‖≤dom x:=fun n=>by
  filter_upwards [ar me] with x hx
  have hx0:0<x:=hx
  have hgH:0≤x^(r-1)+x^(3*r-1):=
   add_nonneg (rp hx0.le _) (rp hx0.le _)
  have hmK: |(ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x-ep (-x)| ≤
   2*ep (-x):=by
   by_cases hxn:x≤(n:ℝ)
   ·rw [Set.indicator_of_mem (show x∈ic (0:ℝ) (n:ℝ) from ⟨hx0,hxn⟩),al]
    have h1:0≤(1-x/(n:ℝ))^n:=
     pe (sub_nonneg.mpr (div_le_one_of_le₀ hxn (ca n))) n
    have h2:=Real.one_sub_div_pow_le_exp_neg hxn
    exact ⟨by linarith [eo (-x)],by linarith [eo (-x)]⟩
   ·rw [Set.indicator_of_notMem (fun h=>hxn h.2),zero_sub,abs_neg,
     ab (eo (-x))]
    linarith [eo (-x)]
  dsimp only [g,dom]
  rw [nf (mg (ao _) hgH)]
  exact ml hmK hgH
 have hnv:Te (fun n:ℕ=>∫ x in Io (0:ℝ),g n x) aT (𝓝 0):=by
  have h:=tendsto_integral_of_dominated_convergence dom hbJ hfj hlO (by
   filter_upwards [ar me] with x hx
   have hx0:0<x:=hx
   have hrH:Te (fun n:ℕ=>
    (ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x)
    aT (𝓝 (ep (-x))):=by
    have h0:Te (fun n:ℕ=>(1-x/(n:ℝ))^n) aT (𝓝 (ep (-x))):=by
     convert Real.tendsto_one_add_div_pow_exp (-x) using 1
     ext n; rw [neg_div,sub_eq_add_neg]
    refine h0.congr' ?_
    filter_upwards [ee ⌈x⌉₊] with n hn
    rw [Set.indicator_of_mem (show x∈ic (0:ℝ) (n:ℝ) from ⟨hx0,Nat.ceil_le.mp hn⟩)]
   simpa [g] using ((hrH.sub te).abs).mul_const (x^(r-1)+x^(3*r-1)))
  simpa using h
 have hqO:TendstoUniformlyOn (fun n z=>Complex.GammaSeq z n) ga aT
  (ba w r):=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hnv.eventually (gt_mem_nhds hε),eventually_ne_atTop 0] with n hoj hn0 z hz
  have ⟨hz1,hz2⟩:=hfH z hz
  have hdF:0<z.re:=hr.trans hz1
  have hs8:Complex.GammaSeq z n=
   ∫ x in Io (0:ℝ),
    (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
     (x:ℂ)^(z-1):=by
   rw [Complex.GammaSeq_eq_approx_Gamma_integral hdF hn0,
    i2 (ca n),
    ←Measure.restrict_restrict_of_subset Iu,
    ←i3 ma]
   refine se me fun x _=>?_
   by_cases haf:x∈ic (0:ℝ) (n:ℝ)<;>simp [haf]
  have hew:ga z=
   ∫ x in Io (0:ℝ),((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1):=by
   rw [Complex.Gamma_eq_integral hdF]; rfl
  have heL:AE (fun x:ℝ=>(x:ℂ)^(z-1)) (Me.restrict (Io 0)):=
   (continuousOn_of_forall_continuousAt fun x hx=>
    cf.continuousAt.cpow continuousAt_const
     (Oi (by simp; exact hx))).aestronglyMeasurable me
  have hbm:In (fun x:ℝ=>
   (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
    (x:ℂ)^(z-1)) (Io 0):=by
   refine (Gm hdF).mono'
    ((cf.comp_aestronglyMeasurable
     (((ct.sub (c1.div_const _)).pow n).aestronglyMeasurable.indicator
      ma)).mul heL) ?_
   filter_upwards [ar me] with x hx
   have hx0:0<x:=hx
   rw [n0,na,nr,
    nc hx0,s4,o1]
   by_cases hxn:x≤(n:ℝ)
   ·rw [Set.indicator_of_mem (show x∈ic (0:ℝ) (n:ℝ) from ⟨hx0,hxn⟩),
     af (pe (sub_nonneg.mpr (div_le_one_of_le₀ hxn (ca n))) n)]
    exact ml (Real.one_sub_div_pow_le_exp_neg hxn)
     (rp hx0.le _)
   ·rw [Set.indicator_of_notMem (fun h=>hxn h.2),abs_zero,zero_mul]
    exact mg (eo _).le (rp hx0.le _)
  have ha9:In (fun x:ℝ=>((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1)) (Io 0):=
   (Gm hdF).mono'
    ((cf.comp (cx.comp continuous_neg)).aestronglyMeasurable.mul heL)
    (by filter_upwards [ar me] with x hx
        have hx0:0<x:=hx
        rw [n0,na,nr,ab (eo _),
         nc hx0,s4,o1])
  have hg_int:In (g n) (Io 0):=hfj.mono' (hbJ n) (hlO n)
  rw [d3,hew,hs8,←ib ha9 hbm]
  calc ‖∫ x in Io (0:ℝ),(((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1)-
        (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
         (x:ℂ)^(z-1))‖
   ≤∫ x in Io (0:ℝ),‖((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1)-
        (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
         (x:ℂ)^(z-1)‖:=ni _
   _≤∫ x in Io (0:ℝ),g n x:=by
        refine sI (ha9.sub hbm).norm hg_int me fun x hx=>?_
        have hx0:0<x:=hx
        rw [←sub_mul,←os,n0,na,nr,
         abs_sub_comm,nc hx0,s4,o1]
        dsimp only [g]
        gcongr
        by_cases hx1:x≤1
        ·exact (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)).trans
          (le_add_of_nonneg_right (rp hx0.le _))
        ·exact (rl (le_of_not_ge hx1) (by linarith)).trans
          (le_add_of_nonneg_left (rp hx0.le _))
   _<ε:=hoj
 have hi2:∀ᶠ n:ℕ in aT,
  Di ℂ (fun z:ℂ=>Complex.GammaSeq z n) (ba w r):=by
  filter_upwards [eventually_ne_atTop 0] with n hn z hz
  have hbD:0<z.re:=hr.trans (hfH z hz).1
  have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
  have haI:Df ℂ (fun u:ℂ=>(n:ℂ)^u*(n.factorial:ℂ)) z:=
   ((dr _).cpow di (Oi (by simp [hX]))).mul_const _
  have heb:∏ j∈ra (n+1),(z+(j:ℂ))≠0:=
   Finset.prod_ne_zero_iff.mpr fun j _ h=>by
    have hre:=cn r7 h
    simp only [Complex.add_re,n3,Complex.zero_re] at hre
    linarith [ca (α:=ℝ) j]
  exact (haI.div (by fun_prop) heb).differentiableWithinAt
 have hjG:Te (fun n:ℕ=>logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w)
  aT (𝓝 (dg w)):=
  Complex.logDeriv_tendsto Metric.isOpen_ball (Metric.mem_ball_self hr)
   hqO.tendstoLocallyUniformlyOn hi2 (Complex.Gamma_ne_zero_of_re_pos hw)
 have hkv:∀ᶠ n:ℕ in aT,
  logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w=
   (((lg (n:ℝ)-(ag n:ℝ)):ℝ):ℂ)-w⁻¹+
    ∑ k∈ra n,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [QcQ hw hn,Finset.sum_range_succ']
  simp only [cz,add_zero,oe]
  rw [s8,os,oo (ca n),
   ot,ag,Rat.cast_sum,Complex.ofReal_sum]
  have hhw:∑ x∈ra n,(((((x+1:ℕ):ℚ)⁻¹:ℚ):ℝ):ℂ)=
   ∑ k∈ra n,((k:ℂ)+1)⁻¹:=
   su rfl fun k _=>by push_cast; rfl
  have haH:∑ k∈ra n,(w+((k+1:ℕ):ℂ))⁻¹=
   ∑ k∈ra n,(w+(k:ℂ)+1)⁻¹:=
   su rfl fun k _=>by push_cast; ring_nf
  rw [hhw,haH]; ring
 have hkA:Te (fun n:ℕ=>(((lg (n:ℝ)-(ag n:ℝ)):ℝ):ℂ))
  aT (𝓝 (-eu:ℂ)):=by
  have h':Te (fun n:ℕ=>lg (n:ℝ)-(ag n:ℝ))
   aT (𝓝 (-eu)):=
   Real.tendsto_harmonic_sub_log.neg.congr fun n=>by ring
  have h'':=(cf.tendsto (-eu)).comp h'
  simpa [Function.comp_def] using h''
 have hbV:=(hkA.sub (te (x:=w⁻¹))).add (Qbc hw).hasSum.tendsto_sum_nat
 exact td hjG (hbV.congr' (hkv.mono fun _ h=>h.symm))
lemma Qah {w:ℂ} (h1:3/4≤w.re) (h2:w.re≤2):
 ‖dg w‖≤lg (|w.im| +2)+9:=by
 have he6:0<w.re:=by linarith
 rw [Qda he6]
 let N:ℕ:=⌊|w.im|⌋₊+1
 have hfE:1≤N:=Nat.succ_le_succ (Nat.zero_le _)
 have hvr: |w.im| <(N:ℝ):=by dsimp [N]; push_cast; exact la |w.im|
 have hqV:(N:ℝ)≤ |w.im| +1:=by dsimp [N]; push_cast; linarith [fl (ao w.im)]
 have had:=((Qbc he6).sum_add_tsum_nat_add N).symm
 have hrR:‖∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1))‖≤
  lg (|w.im| +2)+3:=by
  have hoM:∑ k∈ra N,‖(1:ℂ)/((k:ℂ)+1)‖=(ag N:ℝ):=by
   rw [ag,Rat.cast_sum]
   refine su rfl fun k _=>?_
   rw [nm,norm_one,←ot,←Complex.ofReal_one,←Complex.ofReal_add,
    na,nr,ab (by positivity)]
   push_cast; rw [oe]
  have hsC:(ag N:ℝ)≤1+lg (N:ℝ):=by
   have hao:=Real.strictAnti_eulerMascheroniSeq'.antitone hfE
   rw [Real.eulerMascheroniSeq'_one] at hao
   unfold Real.eulerMascheroniSeq' at hao
   simp only [Nat.one_le_iff_ne_zero.mp hfE,↓reduceIte] at hao
   linarith
  have hu8:∑ k∈ra N,‖(1:ℂ)/(w+(k:ℂ)+1)‖≤2:=by
   by_cases him:1≤ |w.im|
   ·calc ∑ k∈ra N,‖(1:ℂ)/(w+(k:ℂ)+1)‖≤∑ _k∈ra N,(1/ |w.im|):=ss fun k _=>by
          rw [nm,norm_one]
          refine od (by linarith) ?_
          have:(w+(k:ℂ)+1).im=w.im:=by simp
          exact this▸ai _
     _=(N:ℝ)/ |w.im| :=by simp [dq]
     _≤(|w.im| +1)/ |w.im| :=dd hqV (by linarith)
     _≤2:=by rw [df (by linarith)]; linarith
   ·push Not at him
    have hN1:N=1:=by dsimp [N]; rw [Nat.floor_eq_zero.mpr him]
    rw [hN1,Finset.sum_range_one,nm,norm_one]
    have hke:(1:ℝ)≤‖w+(0:ℂ)+1‖:=
     (by simp; linarith : (1 : ℝ)≤(w+(0:ℂ)+1).re).trans (Complex.re_le_norm _)
    linarith [div_le_one_of_le₀ hke (by linarith)]
  calc ‖∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1))‖≤∑ k∈ra N,(‖(1:ℂ)/((k:ℂ)+1)‖+‖(1:ℂ)/(w+(k:ℂ)+1)‖):=
        (norm_sum_le _ _).trans (ss fun _ _=>nb _ _)
   _=(ag N:ℝ)+∑ k∈ra N,‖(1:ℂ)/(w+(k:ℂ)+1)‖:=by
        rw [sj,hoM]
   _≤lg (|w.im| +2)+3:=by
        linarith [ll (by positivity) (by linarith : (N : ℝ)≤ |w.im| +2)]
 have hcA:‖∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1))‖≤3:=by
  have hpM:HasSum (fun k:ℕ=>
   (1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1)) (1/(N:ℝ)):=by
   rw [aq]
   ·have haV:∀ M:ℕ,∑ k∈ra M,
     ((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))=
      1/(N:ℝ)-1/((M:ℝ)+(N:ℝ)):=fun M=>by
     induction M with
     | zero=>simp
     | succ M ih=>rw [sn,ih]; push_cast; ring
    simp_rw [haV]
    have hay:Te (fun M:ℕ=>(1:ℝ)/((M:ℝ)+(N:ℝ))) aT (𝓝 (0:ℝ)):=
     te.div_atTop (tn.atTop_add te)
    simpa using (te (x:=(1:ℝ)/(N:ℝ))).sub hay
   ·intro k; exact sub_nonneg.mpr (od (by positivity) (by linarith))
  have hau:HasSum (fun k:ℕ=>
   ‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))) (‖w‖/(N:ℝ)):=by
   simpa only [mul_one_div] using hpM.mul_left ‖w‖
  have haz:∀ k:ℕ,
   ‖(1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)‖≤
    ‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1)):=fun k=>by
   have hk1:(((k+N:ℕ):ℂ)+1)≠0:=fun h=>by
    have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) (k+N)]
   have hkl:w+((k+N:ℕ):ℂ)+1≠0:=fun h=>by
    have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) (k+N)]
   have haj:(1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)=
    w/((((k+N:ℕ):ℂ)+1)*(w+((k+N:ℕ):ℂ)+1)):=by field_simp [hk1,hkl]; ring
   rw [haj,nm,n0]
   have hn1:‖((k+N:ℕ):ℂ)+1‖=(k:ℝ)+(N:ℝ)+1:=by
    rw [←ot,←Complex.ofReal_one,←Complex.ofReal_add,
     na,nr,ab (by positivity)]; push_cast; ring
   have hn2:(k:ℝ)+(N:ℝ)≤‖w+((k+N:ℕ):ℂ)+1‖:=
    (by simp; linarith : (k:ℝ)+(N:ℝ)≤(w+((k+N:ℕ):ℂ)+1).re).trans (Complex.re_le_norm _)
   have hoN:‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))=
    ‖w‖/(((k:ℝ)+(N:ℝ)+1)*((k:ℝ)+(N:ℝ))):=by
    have ha:(0:ℝ)<(k:ℝ)+(N:ℝ):=by positivity
    have hb:(0:ℝ)<(k:ℝ)+(N:ℝ)+1:=by positivity
    field_simp [ha.ne',hb.ne']; ring
   rw [hn1,hoN]
   exact d1 (nn w) (by positivity)
    (mf hn2 (by positivity))
  have hns:=hau.summable.of_nonneg_of_le (fun _=>nn _) haz
  calc ‖∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1))‖≤‖w‖/(N:ℝ):=(nt hns).trans
        (hau.tsum_eq▸ts haz hns hau.summable)
   _≤3:=by
        have hvh:‖w‖≤w.re+ |w.im| :=by
         have:=n4 w; rwa [ab he6] at this
        rw [df (by positivity)]
        have hN1:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hfE
        linarith
 have hew:‖-(eu:ℂ)‖≤1:=by
  rw [norm_neg,na,nr,
   ab (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]
 have hinv:‖w⁻¹‖≤4/3:=by
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num) (h1.trans (Complex.re_le_norm w))).trans (by norm_num)
 rw [had]
 have hvj:=nd (-(eu:ℂ)-w⁻¹)
  ((∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)))+
   ∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)))
 have hlK:=nb (-(eu:ℂ)) w⁻¹
 have hqJ:=nd
  (∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)))
  (∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)))
 linarith
lemma QT {s:ℂ} (hs0:s≠0) (hs1:s≠1)
 (hG:∀ m:ℕ,s/2≠-(m:ℂ)) (hz:ri s≠0):
 de xi s/xi s=1/s+1/(s-1)-l3 (p0:ℂ)/2+
  dg (s/2)/2+de ri s/ri s:=by
 have hlI:ga (s/2)≠0:=Complex.Gamma_ne_zero hG
 have hfV:(p0:ℂ)^(-s/2)≠0:=
  cw.mpr (Oi (oR.mpr ps.ne'))
 have hfJ:Ga s≠0:=by rw [Gd]; exact mn hfV hlI
 have hlZ:Df ℂ (fun u:ℂ=>(p0:ℂ)^(-u/2)) s:=
  (dr _).cpow (di.neg.div_const 2) (Oi (by simp [ps]))
 have ho1:Df ℂ (fun u:ℂ=>ga (u/2)) s:=
  (Complex.differentiableAt_Gamma (s/2) hG).comp s (di.div_const 2)
 have hhk:Df ℂ Ga s:=by
  have hbr:Ga=fun u=>(p0:ℂ)^(-u/2)*ga (u/2):=
   funext Gd
  rw [hbr]; exact hlZ.mul ho1
 have hU:{u:ℂ | u≠0∧u≠1∧Ga u≠0}∈𝓝 s:=
  Filter.inter_mem (isOpen_ne.mem_nhds hs0)
   (Filter.inter_mem (ip.mem_nhds hs1) (hhk.continuousAt.eventually_ne hfJ))
 have hev:xi=ᶠ[𝓝 s] fun u=>u*(u-1)*Ga u*ri u:=by
  filter_upwards [hU] with u ⟨hu0,hu1,huG⟩; exact Qu hu0 hu1 huG
 have hou:logDeriv xi s=
  logDeriv (fun u=>u*(u-1)*Ga u*ri u) s:=by
  rw [lD,lD,hev.deriv_eq,hev.self_of_nhds]
 have hod:logDeriv (fun u:ℂ=>(p0:ℂ)^(-u/2)) s=-l3 (p0:ℂ)/2:=by
  have hd:Ha (fun u:ℂ=>(p0:ℂ)^(-u/2))
   ((p0:ℂ)^(-s/2)*l3 (p0:ℂ)*(-1/2)) s:=by
   have haL:Ha (fun u:ℂ=>-u/2) (-1/2) s:=by
    simpa using (aa s).neg.div_const 2
   exact haL.const_cpow (Oi (oR.mpr ps.ne'))
  rw [lD,hd.deriv]; field_simp [hfV]
 have hrt:logDeriv (fun u:ℂ=>ga (u/2)) s=dg (s/2)/2:=by
  have hd:Ha (fun u:ℂ=>ga (u/2)) (de ga (s/2)*(1/2)) s:=
   (Complex.differentiableAt_Gamma (s/2) hG).hasDerivAt.comp s ((aa s).div_const 2)
  rw [lD,hd.deriv,Complex.digamma_def,lD]; ring
 have hpA:logDeriv Ga s=-l3 (p0:ℂ)/2+dg (s/2)/2:=by
  have hbr:Ga=fun u=>(p0:ℂ)^(-u/2)*ga (u/2):=
   funext Gd
  rw [hbr,logDeriv_mul s hfV hlI hlZ ho1,hod,hrt]
 have heh:s-1≠0:=sb.mpr hs1
 have h1:=logDeriv_mul (f:=fun u:ℂ=>u*(u-1)*Ga u) (g:=ri) s
  (mn (mn hs0 heh) hfJ) hz
  ((di.mul (di.sub_const 1)).mul hhk) (dA hs1)
 have h2:=logDeriv_mul (f:=fun u:ℂ=>u*(u-1)) (g:=Ga) s
  (mn hs0 heh) hfJ (di.mul (di.sub_const 1)) hhk
 have h3:=logDeriv_mul (f:=fun u:ℂ=>u) (g:=fun u:ℂ=>u-1) s
  hs0 heh di (di.sub_const 1)
 have ha:logDeriv (fun u:ℂ=>u) s=1/s:=by
  have hd:Ha (fun u:ℂ=>u) 1 s:=aa s
  rw [lD,hd.deriv]
 have hb:logDeriv (fun u:ℂ=>u-1) s=1/(s-1):=by
  have hd:Ha (fun u:ℂ=>u-1) 1 s:=(aa s).sub_const 1
  rw [lD,hd.deriv]
 change logDeriv xi s=_
 rw [hou,h1,h2,h3,ha,hb,hpA,lD]; ring
lemma Qai {s:ℂ} (hs:3/2≤ s.re):
 ‖-de ri s/ri s‖≤6:=by
 have hs1:1<s.re:=by linarith
 rw [←Lr hs1,LSeries]
 have hgK:Su (fun n:ℕ=>((n+2:ℝ))^(-(5/4:ℝ))):=by
  have:=sv.mpr (by norm_num : (1 : ℝ)<5/4)
  rw [←si 2] at this
  exact this.congr fun n=>by
   rw [rn (by positivity),Nat.cast_add]; norm_num
 have haM:=hgK.mul_left (4/ep 1)
 have haH:∑' n:ℕ,LS (fun k=>(Λ k:ℂ)) s n=
  ∑' n:ℕ,LS (fun k=>(Λ k:ℂ)) s (n+2):=by
  have heV:Su (LS (fun k=>(Λ k:ℂ)) s):=
   ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  rw [heV.tsum_eq_zero_add,((si 1).mpr heV).tsum_eq_zero_add]
  simp only [LS,↓reduceIte,ze,one_ne_zero,
   ArithmeticFunction.vonMangoldt_apply_one,Complex.ofReal_zero,zero_div]
 rw [haH]
 have haz:∀ n:ℕ,
  ‖LS (fun k=>(Λ k:ℂ)) s (n+2)‖≤
   (4/ep 1)*((n+2:ℝ))^(-(5/4:ℝ)):=fun n=>by
  have hX:(0:ℝ)<(n:ℝ)+2:=by positivity
  have hne:n+2≠0:=by omega
  rw [LS,ie hne,nm,na,
   nr,af vo,
   show ((n+2:ℕ):ℂ)=(((n:ℝ)+2:ℝ):ℂ) by push_cast; ring,
   nc hX]
  have hΛ:Λ (n+2)≤lg ((n:ℝ)+2):=by
   simpa using ArithmeticFunction.vonMangoldt_le_log (n:=n+2)
  have hag:lg ((n:ℝ)+2)≤(4/ep 1)*((n:ℝ)+2)^(1/4:ℝ):=by
   have h:=lu (x:=((n:ℝ)+2)^(1/4:ℝ)/ep 1) (by positivity)
   rw [ld (rf hX _).ne' (eo 1).ne',
    l6 hX,lx] at h
   have hmul:(4:ℝ)*(((n:ℝ)+2)^(1/4:ℝ)/ep 1)=
    (4/ep 1)*((n:ℝ)+2)^(1/4:ℝ):=by ring
   linarith
  calc Λ (n+2)/((n:ℝ)+2)^s.re≤((4/ep 1)*((n:ℝ)+2)^(1/4:ℝ))/((n:ℝ)+2)^(3/2:ℝ):=by
        refine (dd (hΛ.trans hag) (by positivity)).trans ?_
        exact d1 (by positivity) (by positivity)
         (rl (by linarith) hs)
   _=(4/ep 1)*((n:ℝ)+2)^(-(5/4:ℝ)):=by
        rw [mul_div_assoc,←rb hX]; norm_num
 have hku:∑' n:ℕ,((n+2:ℝ))^(-(5/4:ℝ))≤4:=by
  have hau:HasSum (fun n:ℕ=>
   4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ)))) 4:=by
   rw [aq]
   ·have haV:∀ N:ℕ,∑ n∈ra N,
     4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ)))=
      4*(1-((N:ℝ)+1)^(-(1/4:ℝ))):=fun N=>by
     induction N with
     | zero=>simp
     | succ N ih=>rw [sn,ih]; push_cast; ring
    simp_rw [haV]
    have hay:Te (fun N:ℕ=>((N:ℝ)+1)^(-(1/4:ℝ))) aT (𝓝 0):=
     (tp (by norm_num : (0 : ℝ)<1/4)).comp
      (tn.atTop_add te)
    simpa using (te (x:=(4:ℝ))).mul ((te (x:=(1:ℝ))).sub hay)
   ·intro n
    exact mg (by norm_num) (sub_nonneg.mpr
     (rd (by positivity) (by linarith) (by norm_num)))
  refine (ts (fun n=>?_) hgK hau.summable).trans (le_of_eq hau.tsum_eq)
  have hint:∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(5/4:ℝ))=
   4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ))):=by
   rw [integral_rpow (Or.inr ⟨by norm_num,Set.notMem_uIcc_of_lt (by positivity) (by positivity)⟩)]
   ring
  rw [←hint,i2 (by linarith : (n : ℝ)+1≤(n:ℝ)+2)]
  have hc:((n+2:ℝ))^(-(5/4:ℝ))=
   ∫ _ in ic ((n:ℝ)+1) ((n:ℝ)+2),((n+2:ℝ))^(-(5/4:ℝ)):=by
   rw [setIntegral_const,sm,Real.volume_real_Ioc_of_le (by linarith)]; ring
  rw [hc]
  refine sI (integrableOn_const (by simp)) ?_ ma fun x hx=>?_
  ·exact (intervalIntegral.intervalIntegrable_rpow
    (Or.inr (Set.notMem_uIcc_of_lt (by positivity) (by positivity)))).1
  ·exact rd (by linarith [hx.1]) hx.2 (by norm_num)
 have hns:=haM.of_nonneg_of_le (fun _=>nn _) haz
 calc ‖∑' n:ℕ,LS (fun k=>(Λ k:ℂ)) s (n+2)‖≤(4/ep 1)*∑' n:ℕ,((n+2:ℝ))^(-(5/4:ℝ)):=by
       rw [←tsum_mul_left]
       exact (nt hns).trans (ts haz hns haM)
  _≤(4/ep 1)*4:=by gcongr
  _≤6:=by
       have he:(2718/1000:ℝ)<ep 1:=by linarith [en]
       rw [dm,df (eo 1)]; linarith
lemma Qaw (t:ℝ):
 ‖-de ri (-1/2+(t:ℂ)*I0)/
  ri (-1/2+(t:ℂ)*I0)‖≤
  lg (|t| /2+2)+19:=by
 let s:ℂ:=-1/2+(t:ℂ)*I0
 have hs0:s≠0:=fun h=>by have hre:=cn r7 h; simp [s] at hre
 have hs1:s≠1:=fun h=>by have hre:=cn r7 h; simp [s] at hre; norm_num at hre
 have hox:1-s≠0:=sb.mpr hs1.symm
 have htE:1-s≠1:=fun h=>hs0 (by linear_combination -h)
 have hGs:∀ m:ℕ,s/2≠-(m:ℂ):=fun m h=>by
  have hre:=cn r7 h
  have hhB:(s/2).re=-1/4:=by simp [s]; ring
  rw [hhB,n1,n3] at hre
  have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
  rw [hm0,cz] at hre; norm_num at hre
 have hsR:∀ m:ℕ,(1-s)/2≠-(m:ℂ):=fun m h=>by
  have hre:=cn r7 h
  have hhB:((1-s)/2).re=3/4:=by simp [s]; ring
  rw [hhB,n1,n3] at hre
  linarith [ca (α:=ℝ) m]
 have ho9:xi s≠0:=QR (by simp [s]; norm_num)
 have hkK:ri s≠0:=fun h=>by
  have hGR:Ga s≠0:=by
   rw [Gd]
   exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
    (Complex.Gamma_ne_zero hGs)
  have:=Qu hs0 hs1 hGR
  rw [h,mul_zero] at this; exact ho9 this
 have h1:=QT hs0 hs1 hGs hkK
 have h2:=QT hox htE hsR
  (rZ (by simp [s]; norm_num))
 have hio:de xi s=-de xi (1-s):=by
  have hqf:Ha (fun u:ℂ=>(1:ℂ)-u) (-1) s:=by
   simpa using (hasDerivAt_const s (1:ℂ)).fun_sub (aa s)
  have hcomp:Ha (fun u:ℂ=>xi (1-u)) (-de xi (1-s)) s:=by
   simpa [Function.comp_def] using (QaM (1-s)).hasDerivAt.comp s hqf
  rw [show (fun u:ℂ=>xi (1-u))=xi from funext Qa7] at hcomp
  exact hcomp.deriv
 have hi8:de xi s/xi s=-(de xi (1-s)/xi (1-s)):=by
  rw [hio,Qa7,neg_div]
 rw [h1,h2] at hi8
 have hnB:(1:ℂ)/s+1/(s-1)+(1/(1-s)+1/(1-s-1))=0:=by
  rw [show (1:ℂ)-s-1=-s by ring]
  field_simp [hs0,sb.mpr hs1,hox]; ring
 have heq:-de ri s/ri s=
  -l3 (p0:ℂ)+
   (dg (s/2)+dg ((1-s)/2))/2+
   de ri (1-s)/ri (1-s):=by
  linear_combination -hi8+hnB
 change ‖-de ri s/ri s‖≤_
 rw [heq]
 have hip:dg (s/2)=dg (s/2+1)-(s/2)⁻¹:=by
  linear_combination -(Complex.digamma_apply_add_one (s/2) hGs)
 have hul:‖(s/2)⁻¹‖≤4:=by
  rw [norm_inv]
  have hge:(1/4:ℝ)≤‖s/2‖:=by
   have hre:(s/2).re=-1/4:=by simp [s]; ring
   have:=a1 (s/2); rw [hre] at this; norm_num at this
   simpa [nm] using this
  exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
 have hd1:‖dg (s/2+1)‖≤lg (|t| /2+2)+9:=by
  have hre:(s/2+1).re=3/4:=by simp [s]; ring
  have him: |(s/2+1).im| = |t| /2:=by
   have:(s/2+1).im=t/2:=by simp [s]
   rw [this,abs_div,ab (by norm_num : (0 : ℝ)<2)]
  have h:=Qah (w:=s/2+1) (by linarith) (by linarith)
  rwa [him] at h
 have hd2:‖dg ((1-s)/2)‖≤lg (|t| /2+2)+9:=by
  have hre:((1-s)/2).re=3/4:=by simp [s]; ring
  have him: |((1-s)/2).im| = |t| /2:=by
   have:((1-s)/2).im=-t/2:=by simp [s]
   rw [this,neg_div,abs_neg,abs_div,ab (by norm_num : (0 : ℝ)<2)]
  have h:=Qah (w:=(1-s)/2) (by linarith) (by linarith)
  rwa [him] at h
 have hux:‖-l3 (p0:ℂ)‖≤2:=by
  rw [norm_neg,←oo ps.le,na,nr,
   af (ln (by linarith [Real.two_le_pi])),l8 ps]
  have h2:(2:ℝ)<ep 1:=by linarith [en]
  have h4:(4:ℝ)<ep 2:=by
   rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]; nlinarith
  linarith [Real.pi_lt_four]
 have hzr:‖de ri (1-s)/ri (1-s)‖≤6:=by
  have:=Qai (s:=1-s) (by simp [s]; norm_num)
  simpa [neg_div] using this
 have hsz:‖(dg (s/2)+dg ((1-s)/2))/2‖≤
  lg (|t| /2+2)+11:=by
  rw [nm,Complex.norm_ofNat,hip]
  have ha4:=(nd (dg (s/2+1)-(s/2)⁻¹)
   (dg ((1-s)/2))).trans (add_le_add_left (nb _ _) _)
  linarith
 have ha4:=(nd (-l3 (p0:ℂ)+
  (dg (s/2)+dg ((1-s)/2))/2)
  (de ri (1-s)/ri (1-s))).trans
  (add_le_add_left (nd _ _) _)
 linarith
lemma Qas:
 Ie (fun t:ℝ=>(lg (|t| /2+2)+19)/(t^2+1/4))∧
  ∫ t:ℝ,(lg (|t| /2+2)+19)/(t^2+1/4)≤2*p0*22:=by
 have hde:Ie (fun t:ℝ=>(1:ℝ)/(t^2+1/4)):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ)≠0)
  exact (h.const_mul 4).congr (Fi fun t=>by field_simp; ring)
 have hgc:∫ t:ℝ,(1:ℝ)/(t^2+1/4)=2*p0:=by
  have hcomp:=Measure.integral_comp_mul_left (fun u:ℝ=>(1+u^2)⁻¹) (2:ℝ)
  rw [ab (by norm_num : (0 : ℝ)<(2 : ℝ)⁻¹),integral_univ_inv_one_add_sq] at hcomp
  have hak:(fun t:ℝ=>(1:ℝ)/(t^2+1/4))=fun t:ℝ=>4*(1+(2*t)^2)⁻¹:=by
   ext t; field_simp; ring
  rw [hak,ig,hcomp,sm]; ring
 let tail:ℝ→ℝ:=fun t=>
  (Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t+
  (Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) (-t)
 have hck:Ie (fun t:ℝ=>(Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t):=
  (integrable_indicator_iff me).mpr (ir (by norm_num) (by norm_num))
 have hbx:Ie tail:=hck.add hck.comp_neg
 have hia:∫ t:ℝ,tail t=2:=by
  have hJ:∫ t:ℝ,(Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t=1:=by
   rw [i3 me,
    integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
   have h4:(4:ℝ)^(-(1/2:ℝ))=1/2:=by
    rw [rn (by norm_num),←sw,
     show s0 4=2 from by rw [show (4 : ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    norm_num
   norm_num [h4]
  have hbi:∫ t:ℝ,(Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) (-t)=1:=by
   have hcomp:=Measure.integral_comp_mul_left
    (fun u=>(Io (4:ℝ)).indicator (fun y=>y^(-(3/2:ℝ))) u) (-1:ℝ)
   simpa [hJ] using hcomp
  rw [integral_add hck hck.comp_neg,hJ,hbi]
  norm_num
 have hgF:∀ t:ℝ,
  (lg (|t| /2+2)+19)/(t^2+1/4)≤
   21*((1:ℝ)/(t^2+1/4))+2*tail t:=fun t=>by
  have hri:lg 4≤2:=by
   rw [l8 (by norm_num)]
   have h2:(2:ℝ)<ep 1:=by linarith [en]
   have h4:(4:ℝ)<ep 2:=by
    rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]; nlinarith
   linarith
  by_cases ht:4< |t|
  ·have hav:lg (|t| /2+2)≤2* |t| ^(1/2:ℝ):=by
    have h1:lg (|t| /2+2)≤lg |t| :=ll (by positivity) (by linarith)
    have h2:lg |t| =2*lg (|t| ^(1/2:ℝ)):=by
     rw [l6 (by linarith)]; ring
    have h3:=lu (rf (by linarith : 0< |t|) (1/2))
    linarith
   have hkJ:tail t= |t| ^(-(3/2:ℝ)):=by
    dsimp only [tail]
    rcases lt_or_gt_of_ne (by intro h; rw [h,abs_zero] at ht; linarith:t≠0) with hbi | hJ
    ·rw [abs_of_neg hbi] at ht ⊢
     rw [Set.indicator_of_notMem (by simp; linarith),
      Set.indicator_of_mem (mo.mpr ht),ze]
    ·rw [ab hJ] at ht ⊢
     rw [Set.indicator_of_mem (mo.mpr ht),
      Set.indicator_of_notMem (by simp; linarith),add_zero]
   have hca: |t| ^(1/2:ℝ)/(t^2+1/4)≤ |t| ^(-(3/2:ℝ)):=by
    calc |t| ^(1/2:ℝ)/(t^2+1/4)≤ |t| ^(1/2:ℝ)/ |t| ^2:=by gcongr; rw [sq_abs]; linarith
     _= |t| ^(-(3/2:ℝ)):=by
          rw [show |t| ^2= |t| ^(2:ℝ) by norm_cast,←rb (by linarith)]
          norm_num
   rw [hkJ]
   calc (lg (|t| /2+2)+19)/(t^2+1/4)≤(2* |t| ^(1/2:ℝ)+21)/(t^2+1/4):=by gcongr; linarith
    _=21*((1:ℝ)/(t^2+1/4))+2*(|t| ^(1/2:ℝ)/(t^2+1/4)):=by ring
    _≤21*((1:ℝ)/(t^2+1/4))+2* |t| ^(-(3/2:ℝ)):=by gcongr
  ·push Not at ht
   have hkg:0≤tail t:=
    add_nonneg (Set.indicator_nonneg (fun u hu=>rp (by linarith [hu.out]) _) _)
     (Set.indicator_nonneg (fun u hu=>rp (by linarith [hu.out]) _) _)
   have hav:lg (|t| /2+2)≤2:=
    (ll (by positivity) (by linarith)).trans hri
   calc (lg (|t| /2+2)+19)/(t^2+1/4)≤21/(t^2+1/4):=by gcongr; linarith
    _=21*((1:ℝ)/(t^2+1/4)):=by ring
    _≤21*((1:ℝ)/(t^2+1/4))+2*tail t:=by linarith
 have haP:=(hde.const_mul 21).add (hbx.const_mul 2)
 have hbu:Ie (fun t:ℝ=>(lg (|t| /2+2)+19)/(t^2+1/4)):=
  haP.mono'
   (((Continuous.log (by fun_prop) fun t=>by positivity).add ct).div
    (by fun_prop) (fun t=>by positivity)).aestronglyMeasurable
   (Fi fun t=>by
    rw [nf (dn
     (by linarith [ln (by linarith [ao t]:(1:ℝ)≤ |t| /2+2)])
     (by positivity))]
    exact hgF t)
 refine ⟨hbu,?_⟩
 calc ∫ t:ℝ,(lg (|t| /2+2)+19)/(t^2+1/4)≤∫ t:ℝ,(21*((1:ℝ)/(t^2+1/4))+2*tail t):=
       integral_mono hbu haP hgF
  _=21*(2*p0)+2*2:=by
       rw [integral_add (hde.const_mul 21) (hbx.const_mul 2),
        ig,ig,hgc,hia]
  _≤2*p0*22:=by linarith [Real.two_le_pi]
private lemma Qap {ρ:ℂ} (hre:ρ.re=1/2) {a:ℝ}
 (him: |ρ.im-a| ≤1/2):
 ρ∈cd (2+(a:ℂ)*I0) (8/5):=by
 rw [md,d3]
 have hsq:‖ρ-(2+(a:ℂ)*I0)‖^2≤(8/5:ℝ)^2:=by
  rw [←nS,nq]
  have hr:(ρ-(2+(a:ℂ)*I0)).re=-3/2:=by simp [hre]; ring
  have hi:(ρ-(2+(a:ℂ)*I0)).im=ρ.im-a:=by simp
  rw [hr,hi]
  have h1:(ρ.im-a)^2≤(1/2:ℝ)^2:=by
   rw [←sq_abs]; exact sq_le_sq' (by linarith [ao (ρ.im-a)]) him
  nlinarith
 exact (sq_le_sq₀ (nn _) (by norm_num)).mp hsq
lemma Qbr (hRH:Ri):
 ∃ C:ℝ,1≤C∧∀ (a:ℝ) (F:Finset ℂ),(∀ ρ∈F, |ρ.im-a| ≤1)→
  ∑ ρ∈F,(Qa ρ:ℝ)≤C*lg (|a| +10):=by
 let C₀:ℝ:=∑ ρ∈(Qc 0 9).toFinset,(Qa ρ:ℝ)
 refine ⟨max 200 (C₀+1),lr (by norm_num) (le_max_left _ _),fun a F hF=>?_⟩
 have hbL:(1:ℝ)≤lg (|a| +10):=by
  rw [Real.le_log_iff_exp_le (by linarith [ao a])]; linarith [el,ao a]
 by_cases ha:6≤ |a|
 ·let B₁:=(Qc (2+((a-1/2:ℝ):ℂ)*I0) (8/5)).toFinset
  let B₂:=(Qc (2+(a:ℂ)*I0) (8/5)).toFinset
  let B₃:=(Qc (2+((a+1/2:ℝ):ℂ)*I0) (8/5)).toFinset
  have hE:F.filter (fun ρ=>0<Qa ρ)⊆B₁∪B₂∪B₃:=fun ρ hρ=>by
   rcases mm.mp hρ with ⟨hρF,hJ⟩
   have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hJ)
   have him:=al.mp (hF ρ hρF)
   by_cases h1:ρ.im≤a-1/2
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mF _).mpr
     ⟨Qap hre (al.mpr ⟨by linarith,by linarith⟩),hJ⟩))
   ·by_cases h2:ρ.im≤a+1/2
    ·exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mF _).mpr
      ⟨Qap hre (al.mpr ⟨by linarith,by linarith⟩),hJ⟩))
    ·exact Finset.mem_union_right _ ((mF _).mpr
      ⟨Qap hre (al.mpr ⟨by linarith,by linarith⟩),hJ⟩)
  have haG:∀ A B:Finset ℂ,
   ∑ ρ∈A∪B,(Qa ρ:ℝ)≤(∑ ρ∈A,(Qa ρ:ℝ))+∑ ρ∈B,(Qa ρ:ℝ):=fun A B=>by
   rw [←Finset.sum_union_inter]
   linarith [Finset.sum_nonneg (s:=A∩B) fun ρ _=>ca (α:=ℝ) (Qa ρ)]
  have huQ:lg (20*(|a| +6))≤3*lg (|a| +10):=by
   have h1:lg (20*(|a| +6))=lg 20+lg (|a| +6):=
    l5 (by norm_num) (by linarith)
   have h20:lg 20≤2*lg (|a| +10):=by
    rw [show (2:ℝ)*lg (|a| +10)=lg ((|a| +10)^(2:ℕ)) by
     rw [l4]; norm_num]
    exact ll (by norm_num) (by nlinarith [ao a])
   have h6:lg (|a| +6)≤lg (|a| +10):=ll (by linarith) (by linarith)
   linarith
  have hB:∀ b:ℝ, |b-a| ≤1/2→
   ∑ ρ∈(Qc (2+(b:ℂ)*I0) (8/5)).toFinset,
    (Qa ρ:ℝ)≤60*lg (|a| +10):=fun b hb=>by
   have hb5:5≤ |b| :=by
    have:=abs_sub_abs_le_abs_sub a b; rw [abs_sub_comm] at this; linarith
   have hba: |b| ≤ |a| +1:=by
    have:=abs_sub_abs_le_abs_sub b a; linarith
   refine (Qcx hRH hb5).trans ?_
   have:=ll (by positivity) (by linarith : 20*(|b| +5)≤20*(|a| +6))
   linarith
  have hgU:∑ ρ∈F,(Qa ρ:ℝ)=∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ):=by
   symm; refine s5 (fi _ _) fun ρ _ hnot=>?_
   have:Qa ρ=0:=by by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
   simp [this]
  have hB1:=hB (a-1/2) (by norm_num)
  have hB2:=hB a (by norm_num)
  have hB3:=hB (a+1/2) (by norm_num)
  have hce:∑ ρ∈F,(Qa ρ:ℝ)≤180*lg (|a| +10):=by
   rw [hgU]
   have hoI:∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)≤
    ∑ ρ∈B₁∪B₂∪B₃,(Qa ρ:ℝ):=
    sf hE fun _ _ _=>ca (α:=ℝ) _
   have hh8:=haG (B₁∪B₂) B₃
   have hu3:=haG B₁ B₂
   linarith
  exact hce.trans (ml ((by norm_num : (180 : ℝ)≤200).trans (le_max_left _ _))
   (by linarith))
 ·push Not at ha
  have hE:F.filter (fun ρ=>0<Qa ρ)⊆(Qc 0 9).toFinset:=fun ρ hρ=>by
   rcases mm.mp hρ with ⟨hρF,hJ⟩
   have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hJ)
   have him: |ρ.im| ≤7:=by
    have h1:=abs_sub_abs_le_abs_sub ρ.im a
    have h2:=hF ρ hρF
    linarith
   rw [mF]
   refine ⟨?_,hJ⟩
   rw [md,ds]
   have hb6:=n4 ρ
   rw [hre,ab (by norm_num : (0 : ℝ)<1/2)] at hb6
   linarith
  have hgU:∑ ρ∈F,(Qa ρ:ℝ)=∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ):=by
   symm; refine s5 (fi _ _) fun ρ _ hnot=>?_
   have:Qa ρ=0:=by by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
   simp [this]
  rw [hgU]
  have hle:∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)≤C₀:=
   sf hE fun _ _ _=>ca (α:=ℝ) _
  have hu9:0≤C₀:=Finset.sum_nonneg fun _ _=>ca _
  have hqa:C₀≤ max 200 (C₀+1):=lr (by linarith) (le_max_right _ _)
  nlinarith
private lemma Qb4 (hRH:Ri) {C₀:ℝ} (hC₀:1≤C₀)
 (hen:∀ (a:ℝ) (F:Finset ℂ),(∀ ρ∈F, |ρ.im-a| ≤1)→
  ∑ ρ∈F,(Qa ρ:ℝ)≤C₀*lg (|a| +10))
 {k:ℕ} (hk:10≤k):
 ∃ T:ℝ,(k:ℝ)≤T∧T≤(k:ℝ)+1∧
  ∀ ρ:ℂ,xi ρ=0→1/(4*C₀*lg ((k:ℝ)+12))≤ |T-ρ.im| :=by
 have hmr:(10:ℝ)≤(k:ℝ):=by exact_mod_cast hk
 let S:Finset ℂ:=(Qc 0 ((k:ℝ)+5)).toFinset.filter
  (fun ρ=>(k:ℝ)≤ρ.im∧ρ.im≤(k:ℝ)+1)
 have hur:(S.card:ℝ)≤C₀*lg ((k:ℝ)+11):=by
  have hjP:(S.card:ℝ)≤∑ ρ∈S,(Qa ρ:ℝ):=by
   rw [show (S.card:ℝ)=∑ _ρ∈S,(1:ℝ) by simp]
   exact ss fun ρ hρ=>by
    exact_mod_cast ((mF _).mp (mm.mp hρ).1).2
  refine hjP.trans ((hen ((k:ℝ)+1/2) S fun ρ hρ=>?_).trans ?_)
  ·have hm:=(mm.mp hρ).2; exact al.mpr ⟨by linarith,by linarith⟩
  ·rw [ab (by linarith)]; exact mf
    (ll (by linarith) (by linarith)) (by linarith)
 let M:ℕ:=S.card
 have hq6:∃ j∈ra (M+1),∀ ρ∈S,
  ¬((k:ℝ)+(j:ℝ)/((M:ℝ)+1)≤ρ.im∧ρ.im<(k:ℝ)+((j:ℝ)+1)/((M:ℝ)+1)):=by
  by_contra hoB; push Not at hoB
  choose f hfS hfI using hoB
  let g:ℕ→ℂ:=fun j=>if h:j∈ra (M+1) then f j h else 0
  have hinj:Set.InjOn g (ra (M+1):Set ℕ):=fun i hi j hj heq=>by
   have hi':i∈ra (M+1):=m3.mp hi
   have hj':j∈ra (M+1):=m3.mp hj
   have hi1:=hfI i hi'
   have hj1:=hfI j hj'
   simp only [g,dif_pos hi',dif_pos hj'] at heq
   rw [heq] at hi1
   have hY:(0:ℝ)<(M:ℝ)+1:=by positivity
   have h1:(i:ℝ)<(j:ℝ)+1:=(div_lt_div_iff_of_pos_right hY).mp (by linarith [hi1.1,hj1.2])
   have h2:(j:ℝ)<(i:ℝ)+1:=(div_lt_div_iff_of_pos_right hY).mp (by linarith [hj1.1,hi1.2])
   have h1':i<j+1:=by exact_mod_cast h1
   have h2':j< i+1:=by exact_mod_cast h2
   omega
  have hlt:=Finset.card_le_card_of_injOn g
   (fun i hi=>by simp only [g,dif_pos (m3.mp hi)]; exact hfS i (m3.mp hi)) hinj
  rw [Finset.card_range] at hlt; omega
 obtain ⟨j,hqh,hj7⟩:=hq6
 have hlV:j<M+1:=mr.mp hqh
 let T:ℝ:=(k:ℝ)+((j:ℝ)+1/2)/((M:ℝ)+1)
 have haU:(0:ℝ)<(M:ℝ)+1:=by positivity
 have hdV:(k:ℝ)≤T:=by
  dsimp [T]; linarith [dn (by positivity : (0 : ℝ)≤(j : ℝ)+1/2) haU.le]
 have hdW:T≤(k:ℝ)+1:=by
  dsimp [T]
  have hsI:(j:ℝ)+1≤(M:ℝ)+1:=by exact_mod_cast hlV
  have:((j:ℝ)+1/2)/((M:ℝ)+1)≤1:=(div_le_one haU).mpr (by linarith)
  linarith
 have hbL:(1:ℝ)≤lg ((k:ℝ)+12):=by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [el]
 have hoG:2*((M:ℝ)+1)≤4*C₀*lg ((k:ℝ)+12):=by
  have hsh:lg ((k:ℝ)+11)≤lg ((k:ℝ)+12):=
   ll (by linarith) (by linarith)
  dsimp [M]; nlinarith
 refine ⟨T,hdV,hdW,fun ρ hρ=>(od (by positivity) hoG).trans ?_⟩
 have hre:ρ.re=1/2:=Qo hRH hρ
 by_cases hiY:(k:ℝ)≤ρ.im∧ρ.im≤(k:ℝ)+1
 ·have hρS:ρ∈S:=mm.mpr ⟨(mF _).mpr ⟨by
   rw [md,ds]
   have:=n4 ρ
   rw [hre,ab (by norm_num : (0 : ℝ)<1/2),af (by linarith)] at this
   linarith,(Qk ρ).mpr hρ⟩,hiY⟩
  have hnot:=hj7 ρ hρS
  by_cases hlt:ρ.im<(k:ℝ)+(j:ℝ)/((M:ℝ)+1)
  ·have hd:((j:ℝ)+1/2)/((M:ℝ)+1)-(j:ℝ)/((M:ℝ)+1)=
    1/(2*((M:ℝ)+1)):=by field_simp [haU.ne']; ring
   exact (show 1/(2*((M:ℝ)+1))≤T-ρ.im by dsimp [T]; linarith).trans (le_abs_self _)
  ·push Not at hlt
   have hge:(k:ℝ)+((j:ℝ)+1)/((M:ℝ)+1)≤ρ.im:=by
    by_contra h; push Not at h; exact hnot ⟨hlt,h⟩
   have hd:((j:ℝ)+1)/((M:ℝ)+1)-((j:ℝ)+1/2)/((M:ℝ)+1)=
    1/(2*((M:ℝ)+1)):=by field_simp [haU.ne']; ring
   rw [abs_sub_comm]
   exact (show 1/(2*((M:ℝ)+1))≤ρ.im-T by dsimp [T]; linarith).trans (le_abs_self _)
 ·have hTk:1/(2*((M:ℝ)+1))≤T-(k:ℝ):=by
   dsimp [T]; rw [add_sub_cancel_left,show 1/(2*((M:ℝ)+1))=(1/2)/((M:ℝ)+1) by
    field_simp [haU.ne']]
   exact dd (by linarith [ca (α:=ℝ) j]) haU.le
  have hsr:1/(2*((M:ℝ)+1))≤((k:ℝ)+1)-T:=by
   dsimp [T]
   have hsI:(j:ℝ)+1≤(M:ℝ)+1:=by exact_mod_cast hlV
   rw [show ((k:ℝ)+1)-((k:ℝ)+((j:ℝ)+1/2)/((M:ℝ)+1))=
    (((M:ℝ)+1)-((j:ℝ)+1/2))/((M:ℝ)+1) by field_simp [haU.ne']; ring,
    show 1/(2*((M:ℝ)+1))=(1/2)/((M:ℝ)+1) by field_simp [haU.ne']]
   exact dd (by linarith) haU.le
  by_cases hlt:ρ.im<(k:ℝ)
  ·exact (hTk.trans (by linarith)).trans (le_abs_self _)
  ·push Not at hlt
   have hgt:(k:ℝ)+1<ρ.im:=by by_contra h; push Not at h; exact hiY ⟨hlt,h⟩
   rw [abs_sub_comm]; exact (hsr.trans (by linarith)).trans (le_abs_self _)
private lemma QbZ (hRH:Ri):
 ∃ C:ℝ,0<C∧∀ k:ℕ,10≤k→
  ∃ T:ℝ,(k:ℝ)≤T∧T≤(k:ℝ)+1∧
   (∀ ρ:ℂ,xi ρ=0→T≠ρ.im)∧
   ∀ σ∈I1 (-1/2:ℝ) 2,
    ‖-de ri ((σ:ℂ)+(T:ℂ)*I0)/
     ri ((σ:ℂ)+(T:ℂ)*I0)‖≤
     C*(lg ((k:ℝ)+12))^2:=by
 obtain ⟨C₀,hC₀,hen⟩:=Qbr hRH
 have hqx:Su (fun m:ℕ=>((m:ℝ)^(-(3/2:ℝ)))):=by
  refine (sv.mpr (by norm_num : (1 : ℝ)<3/2)).congr fun m=>?_
  rw [rn (ca m)]
 let Cp:ℝ:=∑' m:ℕ,((m:ℝ)^(-(3/2:ℝ)))
 have huW:0≤Cp:=tsum_nonneg fun m=>rp (ca m) _
 refine ⟨10*C₀^2+20*C₀*Cp+30,by positivity,fun k hk=>?_⟩
 have hmr:(10:ℝ)≤(k:ℝ):=by exact_mod_cast hk
 obtain ⟨T,hdV,hdW,hjN⟩:=Qb4 hRH hC₀ hen hk
 have hbL:(1:ℝ)≤lg ((k:ℝ)+12):=by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [el]
 refine ⟨T,hdV,hdW,fun ρ hρ hEq=>?_,fun σ hσ=>?_⟩
 ·have hg:=hjN ρ hρ
  rw [hEq,sub_self,abs_zero] at hg
  linarith [show (0:ℝ)<1/(4*C₀*lg ((k:ℝ)+12)) by positivity]
 let s:ℂ:=(σ:ℂ)+(T:ℂ)*I0
 let s₂:ℂ:=(2:ℂ)+(T:ℂ)*I0
 have hlU:xi s≠0:=fun h=>by
  have hg:=hjN s h; have:s.im=T:=by simp [s]
  rw [this,sub_self,abs_zero] at hg
  linarith [show (0:ℝ)<1/(4*C₀*lg ((k:ℝ)+12)) by positivity]
 have hpc:xi s₂≠0:=Qbd (by simp [s₂])
 have hkb:de xi s/xi s-de xi s₂/xi s₂=
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ)):=by
  rw [QaW hlU,QaW hpc,add_sub_add_left_eq_sub,
   ←(Qao s).tsum_sub (Qao s₂)]
  exact tsum_congr fun ρ=>by ring
 have hdL:∀ F:Finset ℂ,
  ∑ ρ∈F,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   (10*C₀^2+20*C₀*Cp)*(lg ((k:ℝ)+12))^2:=fun F=>by
  let F0:=F.filter (fun ρ=> |ρ.im-T| ≤1)
  let F1:=F.filter (fun ρ=>1< |ρ.im-T|)
  have hsp:∑ ρ∈F,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖=
   (∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖)+
   ∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖:=by
   rw [←sg F (fun ρ=> |ρ.im-T| ≤1)]
   congr 2; ext ρ; simp [F1]
  rw [hsp]
  have hF0:∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   10*C₀^2*(lg ((k:ℝ)+12))^2:=by
   calc ∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤∑ ρ∈F0,(Qa ρ:ℝ)*(5*C₀*lg ((k:ℝ)+12)):=ss fun ρ _=>by
         by_cases hm:Qa ρ=0
         ·simp [hm]
         ·have hzero:=(Qk ρ).mp (po hm)
          have hre:=Qo hRH hzero
          have hns:1/(4*C₀*lg ((k:ℝ)+12))≤‖s-ρ‖:=
           (hjN ρ hzero).trans ((by simp [s] : (s-ρ).im=T-ρ.im)▸ai _)
          have hvU:(3/2:ℝ)≤‖s₂-ρ‖:=by
           have hha:(s₂-ρ).re=3/2:=by simp [s₂,hre]; ring
           exact hha▸Complex.re_le_norm (s₂-ρ)
          rw [n0,nC]
          refine mf ((nb _ _).trans ?_) (ca _)
          have h1:‖(1:ℂ)/(s-ρ)‖≤4*C₀*lg ((k:ℝ)+12):=by
           rw [nm,norm_one]; simpa using od (by positivity) hns
          have h2:‖(1:ℂ)/(s₂-ρ)‖≤1:=by
           rw [nm,norm_one]; exact div_le_one_of_le₀ (by linarith) (by linarith)
          nlinarith
    _=(∑ ρ∈F0,(Qa ρ:ℝ))*(5*C₀*lg ((k:ℝ)+12)):=by rw [Finset.sum_mul]
    _≤(C₀*lg (|T| +10))*(5*C₀*lg ((k:ℝ)+12)):=by
         gcongr; exact hen T F0 fun ρ hρ=>(mm.mp hρ).2
    _≤(C₀*lg ((k:ℝ)+12))*(5*C₀*lg ((k:ℝ)+12)):=by
         rw [ab (by linarith)]
         refine ml (mf
          (ll (by linarith) (by linarith)) (by linarith)) (by positivity)
    _≤10*C₀^2*(lg ((k:ℝ)+12))^2:=by nlinarith [sq_nonneg (lg ((k:ℝ)+12))]
  have hF1:∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   20*C₀*Cp*(lg ((k:ℝ)+12))^2:=by
   obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F1,⌊|ρ.im-T|⌋₊<N:=by
    by_cases hne:F1.Nonempty
    ·exact ⟨F1.sup' hne (fun ρ=>⌊|ρ.im-T|⌋₊)+1,
      fun ρ hρ=>Nat.lt_succ_of_le (Finset.le_sup' (f:=fun ρ=>⌊|ρ.im-T|⌋₊) hρ)⟩
    ·rw [np] at hne; exact ⟨1,by simp [hne]⟩
   have haV:F1=(Finset.Ico 1 N).biUnion (fun m=>F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)):=by
    ext ρ; simp only [Finset.mem_biUnion,Finset.mem_Ico,mm]
    exact ⟨fun h=>⟨⌊|ρ.im-T|⌋₊,⟨Nat.le_floor (by exact_mod_cast (mm.mp h).2.le),hN ρ h⟩,h,rfl⟩,
     fun ⟨_,_,h,_⟩=>h⟩
   have hbf:Set.PairwiseDisjoint (Finset.Ico 1 N:Set ℕ)
    (fun m=>F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)):=fun m₁ _ m₂ _ hne=>by
    rw [Function.onFun,Finset.disjoint_left]
    intro ρ h1 h2; exact hne ((mm.mp h1).2.symm.trans (mm.mp h2).2)
   have hju:∀ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
    (5/2:ℝ)*(Qa ρ:ℝ)/(ρ.im-T)^2:=fun ρ hρ=>by
    have hgt:1< |ρ.im-T| :=(mm.mp hρ).2
    have hr8:s-ρ≠0:=fun h=>by
     have him:=cn Complex.im h; simp [s] at him
     have:ρ.im=T:=by linarith
     rw [this,sub_self,abs_zero] at hgt; linarith
    have hpb:s₂-ρ≠0:=fun h=>by
     have him:=cn Complex.im h; simp [s₂] at him
     have:ρ.im=T:=by linarith
     rw [this,sub_self,abs_zero] at hgt; linarith
    have haj:1/(s-ρ)-1/(s₂-ρ)=(2-(σ:ℂ))/((s-ρ)*(s₂-ρ)):=by
     field_simp [hr8,hpb]; dsimp [s,s₂]; ring
    rw [haj,n0,nm,n0,nC]
    have haI:‖(2:ℂ)-(σ:ℂ)‖≤5/2:=by
     rw [show (2:ℂ)-(σ:ℂ)=((2-σ:ℝ):ℂ) by push_cast; ring,
      na,nr,af (by linarith [hσ.2])]; linarith [hσ.1]
    have hd1: |ρ.im-T| ≤‖s-ρ‖:=by
     have:=ai (s-ρ); rw [show (s-ρ).im=-(ρ.im-T) by simp [s],abs_neg] at this; exact this
    have hd2: |ρ.im-T| ≤‖s₂-ρ‖:=by
     have:=ai (s₂-ρ); rw [show (s₂-ρ).im=-(ρ.im-T) by simp [s₂],abs_neg] at this; exact this
    have hah:(ρ.im-T)^2≤‖s-ρ‖*‖s₂-ρ‖:=by
     rw [←sq_abs,sq]; exact m2 hd1 hd2 (by linarith) (nn _)
    have hc5:0<(ρ.im-T)^2:=by rw [←sq_abs]; exact sq_pos_of_pos (by linarith)
    calc (Qa ρ:ℝ)*(‖(2:ℂ)-(σ:ℂ)‖/(‖s-ρ‖*‖s₂-ρ‖))≤(Qa ρ:ℝ)*((5/2:ℝ)/(ρ.im-T)^2):=by
          refine mf (div_le_div₀ (by norm_num) haI hc5 hah)
           (ca _)
     _=(5/2:ℝ)*(Qa ρ:ℝ)/(ρ.im-T)^2:=by ring
   have hkI:∀ m∈Finset.Ico 1 N,
    ∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
     ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
     20*C₀*lg ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=fun m hm=>by
    have hm1:1≤ m:=(Finset.mem_Ico.mp hm).1
    have haQ:(0:ℝ)<(m:ℝ):=cp.mpr hm1
    have ho4:(1:ℝ)≤(m:ℝ):=by exact_mod_cast hm1
    let A:=F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m∧0≤ρ.im-T)
    let B:=F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m∧ρ.im-T<0)
    have hAB:F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)=A∪B:=by
     ext ρ; simp only [A,B,Finset.mem_union,mm]
     exact ⟨fun ⟨h1,h2⟩=>by rcases le_or_gt 0 (ρ.im-T) with h | h<;>tauto,
      fun h=>by rcases h with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩<;>exact ⟨h1,h2⟩⟩
    have hmf:Disjoint A B:=Finset.disjoint_left.mpr fun ρ hA hB=>by
     linarith [(mm.mp hA).2.2,(mm.mp hB).2.2]
    have hA:=hen (T+(m:ℝ)+1/2) A fun ρ hρ=>by
     have ⟨hfl,hnn⟩:=(mm.mp hρ).2
     have h1:(m:ℝ)≤ρ.im-T:=by
      have:=fl (ao (ρ.im-T)); rwa [hfl,af hnn] at this
     have h2:ρ.im-T<(m:ℝ)+1:=by
      have:=la |ρ.im-T|; rwa [hfl,af hnn] at this
     exact al.mpr ⟨by linarith,by linarith⟩
    have hB:=hen (T-(m:ℝ)-1/2) B fun ρ hρ=>by
     have ⟨hfl,hbi⟩:=(mm.mp hρ).2
     have h1:(m:ℝ)≤-(ρ.im-T):=by
      have:=fl (ao (ρ.im-T)); rwa [hfl,abs_of_neg hbi] at this
     have h2:-(ρ.im-T)<(m:ℝ)+1:=by
      have:=la |ρ.im-T|; rwa [hfl,abs_of_neg hbi] at this
     exact al.mpr ⟨by linarith,by linarith⟩
    have hiH:lg ((k:ℝ)+(m:ℝ)+12)≤4*lg ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ):=by
     have h1:lg ((k:ℝ)+(m:ℝ)+12)≤lg ((k:ℝ)+12)+lg ((m:ℝ)+1):=by
      rw [←l5 (by linarith) (by linarith)]
      exact ll (by linarith) (by nlinarith)
     have h2:lg ((m:ℝ)+1)≤2*(m:ℝ)^(1/2:ℝ):=by
      have ha:=ll (by linarith) (by linarith : (m : ℝ)+1≤2*(m:ℝ))
      have hb:lg (2*(m:ℝ))=lg 2+2*lg ((m:ℝ)^(1/2:ℝ)):=by
       rw [l5 (by norm_num) haQ.ne',l6 haQ]; ring
      have hc:=lu (rf haQ (1/2))
      have hd:lg 2≤1:=by
       rw [l8 (by norm_num)]; linarith [en]
      linarith
     have hs1:(1:ℝ)≤(m:ℝ)^(1/2:ℝ):=Real.one_le_rpow ho4 (by norm_num)
     nlinarith
    have hue:∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(Qa ρ:ℝ)≤
     8*C₀*lg ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ):=by
     rw [hAB,Finset.sum_union hmf]
     have h1: |T+(m:ℝ)+1/2| +10≤(k:ℝ)+(m:ℝ)+12:=by
      rw [ab (by linarith)]; linarith
     have h2: |T-(m:ℝ)-1/2| +10≤(k:ℝ)+(m:ℝ)+12:=by
      have: |T-(m:ℝ)-1/2| ≤T+(m:ℝ)+1/2:=by
       rw [al]; constructor<;>linarith
      linarith
     have hl1:=ll (by linarith [ao (T+(m:ℝ)+1/2)]) h1
     have hl2:=ll (by linarith [ao (T-(m:ℝ)-1/2)]) h2
     nlinarith
    calc ∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
          ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖
     ≤∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(5/2:ℝ)*(Qa ρ:ℝ)/(m:ℝ)^2:=
          ss fun ρ hρ=>(hju ρ (mm.mp hρ).1).trans (by
           have hfl:⌊|ρ.im-T|⌋₊=m:=(mm.mp hρ).2
           have hsM:(m:ℝ)≤ |ρ.im-T| :=hfl▸fl (ao _)
           have hsq:(m:ℝ)^2≤(ρ.im-T)^2:=by
            rw [←sq_abs (ρ.im-T)]
            exact sq_le_sq' (by linarith) hsM
           exact d1 (by positivity) (by positivity) hsq)
     _=(5/2:ℝ)*(∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(Qa ρ:ℝ))/(m:ℝ)^2:=by
          rw [Finset.mul_sum,Finset.sum_div]
     _≤(5/2:ℝ)*(8*C₀*lg ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ))/(m:ℝ)^2:=by
          gcongr
     _=20*C₀*lg ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=by
          rw [show (m:ℝ)^2=(m:ℝ)^(2:ℝ) by norm_cast]
          have hpow:(m:ℝ)^(1/2:ℝ)/(m:ℝ)^(2:ℝ)=(m:ℝ)^(-(3/2:ℝ)):=by
           rw [←rb haQ]; norm_num
          rw [←hpow]; ring
   calc ∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖=∑ m∈Finset.Ico 1 N,∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
         ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖:=by
         conv_lhs=>rw [haV]
         exact Finset.sum_biUnion hbf
    _≤∑ m∈Finset.Ico 1 N,20*C₀*lg ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=
         ss hkI
    _=20*C₀*lg ((k:ℝ)+12)*∑ m∈Finset.Ico 1 N,((m:ℝ)^(-(3/2:ℝ))):=by
         rw [Finset.mul_sum]
    _≤20*C₀*lg ((k:ℝ)+12)*Cp:=by
         refine mf (hqx.sum_le_tsum _ fun m _=>
          rp (ca m) _) (by positivity)
    _≤20*C₀*Cp*(lg ((k:ℝ)+12))^2:=by
         have hpf:lg ((k:ℝ)+12)≤(lg ((k:ℝ)+12))^2:=by nlinarith
         have hqr:0≤20*C₀*Cp:=by positivity
         calc 20*C₀*lg ((k:ℝ)+12)*Cp=20*C₀*Cp*lg ((k:ℝ)+12):=by ring
          _≤20*C₀*Cp*(lg ((k:ℝ)+12))^2:=
               mf hpf hqr
  linarith
 have hbX:Su (fun ρ:ℂ=>‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖):=
  summable_of_sum_le (fun _=>nn _) hdL
 have hqE:‖de xi s/xi s-de xi s₂/xi s₂‖≤
  (10*C₀^2+20*C₀*Cp)*(lg ((k:ℝ)+12))^2:=by
  rw [hkb]
  exact (nt hbX).trans (hbX.tsum_le_of_sum_le hdL)
 have hs0:s≠0:=fun h=>by have:=cn Complex.im h; simp [s] at this; linarith
 have hs1:s≠1:=fun h=>by have:=cn Complex.im h; simp [s] at this; linarith
 have htw:s₂≠0:=fun h=>by have:=cn Complex.im h; simp [s₂] at this; linarith
 have hto:s₂≠1:=fun h=>by have:=cn Complex.im h; simp [s₂] at this; linarith
 have hGs:∀ m:ℕ,s/2≠-(m:ℂ):=fun m h=>by
  have:=cn Complex.im h; simp [s] at this; linarith
 have htr:∀ m:ℕ,s₂/2≠-(m:ℂ):=fun m h=>by
  have:=cn Complex.im h; simp [s₂] at this; linarith
 have hkK:ri s≠0:=fun h=>by
  have hGR:Ga s≠0:=by
   rw [Gd]
   exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
    (Complex.Gamma_ne_zero hGs)
  have:=Qu hs0 hs1 hGR
  rw [h,mul_zero] at this; exact hlU this
 have hcm:-de ri s/ri s=
  -(de xi s/xi s-de xi s₂/xi s₂)+(-de ri s₂/ri s₂)+
   (1/s+1/(s-1)-1/s₂-1/(s₂-1))+
   (dg (s/2)-dg (s₂/2))/2:=by
  have h1:=QT hs0 hs1 hGs hkK
  have h2:=QT htw hto htr (rZ (by simp [s₂]))
  rw [neg_div,neg_div]
  linear_combination h1-h2
 have hdb:∀ w:ℂ,w.im=T→‖(1:ℂ)/w‖≤1:=fun w hw=>by
  rw [nm,norm_one]
  exact div_le_one_of_le₀ (by have:=ai w; rw [hw,ab (by linarith)] at this; linarith) (nn _)
 have hv7:‖1/s+1/(s-1)-1/s₂-1/(s₂-1)‖≤4:=by
  have h1:=hdb s (by simp [s])
  have h2:=hdb (s-1) (by simp [s])
  have h3:=hdb s₂ (by simp [s₂])
  have h4:=hdb (s₂-1) (by simp [s₂])
  have ht1:=nb (1/s+1/(s-1)-1/s₂) (1/(s₂-1))
  have ht2:=nb (1/s+1/(s-1)) (1/s₂)
  have ht3:=nd (1/s) (1/(s-1))
  linarith
 have hsz:‖(dg (s/2)-dg (s₂/2))/2‖≤
  lg ((k:ℝ)+12)+10:=by
  have haH:dg (s/2)=dg (s/2+1)-(s/2)⁻¹:=by
   linear_combination -(Complex.digamma_apply_add_one (s/2) hGs)
  have huK:‖(s/2)⁻¹‖≤1:=by
   rw [norm_inv]
   exact inv_le_one_of_one_le₀ (by
    have:=ai (s/2)
    rw [show (s/2).im=T/2 by simp [s],ab (by linarith)] at this; linarith)
  have hv0:‖dg (s/2+1)‖≤lg (T/2+2)+9:=by
   have him: |(s/2+1).im| =T/2:=by
    rw [show (s/2+1).im=T/2 by simp [s],ab (by linarith)]
   have h:=Qah (w:=s/2+1) (by simp [s]; linarith [hσ.1])
    (by simp [s]; linarith [hσ.2])
   rwa [him] at h
  have hvn:‖dg (s₂/2)‖≤lg (T/2+2)+9:=by
   have him: |(s₂/2).im| =T/2:=by
    rw [show (s₂/2).im=T/2 by simp [s₂],ab (by linarith)]
   have h:=Qah (w:=s₂/2) (by simp [s₂]; norm_num) (by simp [s₂])
   rwa [him] at h
  have hvB:=ll (by linarith) (by linarith : T/2+2≤(k:ℝ)+12)
  rw [nm,Complex.norm_ofNat,haH]
  have ht:=(nb (dg (s/2+1)-(s/2)⁻¹) (dg (s₂/2))).trans
   (add_le_add_left (nb _ _) _)
  linarith
 have huL:=Qai (s:=s₂) (by simp [s₂]; norm_num)
 change ‖-de ri s/ri s‖≤_
 rw [hcm]
 have ht1:=nd (-(de xi s/xi s-de xi s₂/xi s₂)+
  (-de ri s₂/ri s₂)+(1/s+1/(s-1)-1/s₂-1/(s₂-1)))
  ((dg (s/2)-dg (s₂/2))/2)
 have ht2:=nd (-(de xi s/xi s-de xi s₂/xi s₂)+
  (-de ri s₂/ri s₂)) (1/s+1/(s-1)-1/s₂-1/(s₂-1))
 have ht3:=nd (-(de xi s/xi s-de xi s₂/xi s₂)) (-de ri s₂/ri s₂)
 rw [norm_neg] at ht3
 nlinarith [sq_nonneg (lg ((k:ℝ)+12))]
private noncomputable def Qr (f:ℂ→ℂ) (a b c d:ℝ):ℂ:=
 (∫ x:ℝ in a..b,f ((x:ℂ)+(c:ℂ)*I0))-
 (∫ x:ℝ in a..b,f ((x:ℂ)+(d:ℂ)*I0))+
 I0*(∫ y:ℝ in c..d,f ((b:ℂ)+(y:ℂ)*I0))-
 I0*(∫ y:ℝ in c..d,f ((a:ℂ)+(y:ℂ)*I0))
private lemma QaR {f:ℂ→ℂ} {a b c d:ℝ}
 (hf:Di ℂ f (uc a b×ℂ uc c d)):
 Qr f a b c d=0:=by
 have h:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
  ((a:ℂ)+(c:ℂ)*I0) ((b:ℂ)+(d:ℂ)*I0) (by simpa using hf)
 simpa [Qr,sm] using h
private lemma Qcm {a b c d:ℝ} {p:ℂ}
 (hre:p.re∈I2 a b) (him:p.im∈I2 c d):
 Qr (fun s:ℂ=>1/(s-p)) a b c d=2*p0*I0:=by
 let u₁:ℝ:=a-p.re
 let u₂:ℝ:=b-p.re
 let v₁:ℝ:=c-p.im
 let v₂:ℝ:=d-p.im
 have hu₁:u₁<0:=sub_neg.mpr hre.1
 have hu₂:0<u₂:=sub_pos.mpr hre.2
 have hv₁:v₁<0:=sub_neg.mpr him.1
 have hv₂:0<v₂:=sub_pos.mpr him.2
 have haH:Qr (fun s:ℂ=>1/(s-p)) a b c d=
  Qr (fun s:ℂ=>1/s) u₁ u₂ v₁ v₂:=by
  have hp:p=(p.re:ℂ)+(p.im:ℂ)*I0:=(Complex.re_add_im p).symm
  have h1:∀ (y:ℝ),∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(y:ℂ)*I0-p)=
   ∫ x:ℝ in u₁..u₂,(1:ℂ)/((x:ℂ)+((y-p.im:ℝ):ℂ)*I0):=fun y=>by
   rw [←intervalIntegral.integral_comp_sub_right
    (fun x:ℝ=>(1:ℂ)/((x:ℂ)+((y-p.im:ℝ):ℂ)*I0)) p.re]
   refine i0 fun x _=>?_
   congr 1; conv_lhs=>rw [hp]
   push_cast; ring
  have h2:∀ (x:ℝ),∫ y:ℝ in c..d,(1:ℂ)/((x:ℂ)+(y:ℂ)*I0-p)=
   ∫ y:ℝ in v₁..v₂,(1:ℂ)/(((x-p.re:ℝ):ℂ)+(y:ℂ)*I0):=fun x=>by
   rw [←intervalIntegral.integral_comp_sub_right
    (fun y:ℝ=>(1:ℂ)/(((x-p.re:ℝ):ℂ)+(y:ℂ)*I0)) p.im]
   refine i0 fun y _=>?_
   congr 1; conv_lhs=>rw [hp]
   push_cast; ring
  simp only [Qr,h1,h2]
  rfl
 rw [haH,Qr]
 have hji:∀ (v:ℝ),v≠0→
  ∫ x:ℝ in u₁..u₂,(1:ℂ)/((x:ℂ)+(v:ℂ)*I0)=
   l3 ((u₂:ℂ)+(v:ℂ)*I0)-l3 ((u₁:ℂ)+(v:ℂ)*I0):=by
  intro v hv
  refine il
   (f:=fun x:ℝ=>l3 ((x:ℂ)+(v:ℂ)*I0)) (fun x _=>?_) ?_
  ·have haL:Ha (fun t:ℝ=>(t:ℂ)+(v:ℂ)*I0) 1 x:=by
    simpa using Complex.ofRealCLM.hasDerivAt.add_const ((v:ℂ)*I0)
   have hbH:((x:ℂ)+(v:ℂ)*I0)∈Complex.slitPlane:=Or.inr (by simp [hv])
   have hag:=((Complex.hasDerivAt_log hbH).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x haL
   simpa [Function.comp_def,oe] using hag
  ·exact (Continuous.continuousOn (by
    refine ct.div (by fun_prop) fun x h=>hv ?_
    have:=cn Complex.im h; simp at this; exact this)).intervalIntegrable
 have hnW:I0*∫ y:ℝ in v₁..v₂,(1:ℂ)/((u₂:ℂ)+(y:ℂ)*I0)=
  l3 ((u₂:ℂ)+(v₂:ℂ)*I0)-l3 ((u₂:ℂ)+(v₁:ℂ)*I0):=by
  rw [←i1]
  refine il
   (f:=fun y:ℝ=>l3 ((u₂:ℂ)+(y:ℂ)*I0)) (fun y _=>?_) ?_
  ·have haL:Ha (fun t:ℝ=>(u₂:ℂ)+(t:ℂ)*I0) I0 y:=by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I0).const_add (u₂:ℂ)
   have hbH:((u₂:ℂ)+(y:ℂ)*I0)∈Complex.slitPlane:=Oi (by simp [hu₂])
   have hag:=((Complex.hasDerivAt_log hbH).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y haL
   simpa [Function.comp_def,mul_one_div,mc] using hag
  ·exact (Continuous.continuousOn (ct.mul (ct.div (by fun_prop) fun y h=>by
    have:=cn r7 h; simp at this; linarith))).intervalIntegrable
 have hqF:I0*∫ y:ℝ in v₁..v₂,(1:ℂ)/((u₁:ℂ)+(y:ℂ)*I0)=
  l3 (-((u₁:ℂ)+(v₂:ℂ)*I0))-l3 (-((u₁:ℂ)+(v₁:ℂ)*I0)):=by
  rw [←i1]
  refine il
   (f:=fun y:ℝ=>l3 (-((u₁:ℂ)+(y:ℂ)*I0))) (fun y _=>?_) ?_
  ·have haL:Ha (fun t:ℝ=>-((u₁:ℂ)+(t:ℂ)*I0)) (-I0) y:=by
    simpa using ((Complex.ofRealCLM.hasDerivAt.mul_const I0).const_add (u₁:ℂ)).fun_neg
   have hbH:-((u₁:ℂ)+(y:ℂ)*I0)∈Complex.slitPlane:=Oi (by simp; linarith)
   have hag:=((Complex.hasDerivAt_log hbH).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y haL
   exact hag.congr_deriv (by
    change (-I0)•(-(↑u₁+↑y*I0))⁻¹=_
    rw [sm,inv_neg,neg_mul_neg,oe])
  ·exact (Continuous.continuousOn (ct.mul (ct.div (by fun_prop) fun y h=>by
    have:=cn r7 h; simp at this; linarith))).intervalIntegrable
 rw [hji v₁ hv₁.ne,hji v₂ hv₂.ne',hnW,hqF]
 have hf9:∀ w:ℂ,0<w.im→ l3 w-l3 (-w)=p0*I0:=by
  intro w hw
  rw [l3,l3,norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
  push_cast; ring
 have hf6:∀ w:ℂ,w.im<0→ l3 w-l3 (-w)=-(p0*I0):=by
  intro w hw
  rw [l3,l3,norm_neg,Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]
  push_cast; ring
 have h1:=hf9 ((u₁:ℂ)+(v₂:ℂ)*I0) (by simp [hv₂])
 have h2:=hf6 ((u₁:ℂ)+(v₁:ℂ)*I0) (by simp [hv₁])
 linear_combination h1-h2
private lemma QaC {f:ℂ→ℂ} {a b c d:ℝ}
 (hab:a<b) (hcd:c<d) (P:Finset ℂ) (res:ℂ→ℂ)
 (hP:∀ p∈P,p.re∈I2 a b∧p.im∈I2 c d)
 (haj:Di ℂ f ((I1 a b×ℂ I1 c d) \ (P:Set ℂ)))
 (hfB:∀ p∈P,∃ L:ℂ,Te (fun s:ℂ=>f s-res p/(s-p)) (𝓝[≠] p) (𝓝 L)):
 Qr f a b c d=2*p0*I0*∑ p∈P,res p:=by
 let g:ℂ→ℂ:=fun s=>f s-∑ p∈P,res p/(s-p)
 have hqp:∀ p∈P,∃ L:ℂ,Te g (𝓝[≠] p) (𝓝 L):=by
  intro p hp
  obtain ⟨L₀,hL₀⟩:=hfB p hp
  let other:ℂ→ℂ:=fun s=>∑ q∈P.erase p,res q/(s-q)
  have haq:ContinuousAt other p:=
   (DifferentiableAt.fun_sum fun q hq=>
    (dr _).div (di.sub_const q)
     (sb.mpr (Finset.ne_of_mem_erase hq).symm)).continuousAt
  refine ⟨L₀-other p,?_⟩
  refine (hL₀.sub (haq.tendsto.mono_left nh)).congr' ?_
  filter_upwards [sh] with s _
  dsimp only [g,other]
  rw [←Finset.add_sum_erase _ _ hp]
  ring
 let g_ext:ℂ→ℂ:=fun s=>if s∈P then limUnder (𝓝[≠] s) g else g s
 have hdh:Di ℂ g ((I1 a b×ℂ I1 c d) \ (P:Set ℂ)):=by
  refine haj.sub ?_
  refine DifferentiableOn.fun_sum fun p hp=>?_
  refine (differentiableOn_const _).div (dO.sub_const p) fun s hs h0=>?_
  exact hs.2 (m3.mpr (s3.mp h0▸hp))
 have hqD:Di ℂ g_ext (I1 a b×ℂ I1 c d):=by
  intro s hs
  by_cases hsP:s∈P
  ·obtain ⟨L,hL⟩:=hqp s hsP
   have hqI:IsOpen ((I2 a b×ℂ I2 c d) \ ((P.erase s:Finset ℂ):Set ℂ)):=
    (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff (Finset.finite_toSet _).isClosed
   have hoY:s∈(I2 a b×ℂ I2 c d) \ ((P.erase s:Finset ℂ):Set ℂ):=
    ⟨hP s hsP,by simp⟩
   have hlJ:(I2 a b×ℂ I2 c d) \ ((P.erase s:Finset ℂ):Set ℂ)∈𝓝 s:=
    hqI.mem_nhds hoY
   have hf5:∀ᶠ u in 𝓝[≠] s,Df ℂ g_ext u:=by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hlJ] with u hu hne
    have hes:u∉P:=fun h=>hu.2 (m3.mpr (Finset.mem_erase.mpr ⟨hne,h⟩))
    have hiv:u∈(I2 a b×ℂ I2 c d) \ (P:Set ℂ):=⟨hu.1,hes⟩
    have hiZ:IsOpen ((I2 a b×ℂ I2 c d) \ (P:Set ℂ)):=
     (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff (Finset.finite_toSet P).isClosed
    have hE:(I2 a b×ℂ I2 c d) \ (P:Set ℂ)⊆(I1 a b×ℂ I1 c d) \ (P:Set ℂ):=
     fun z hz=>⟨⟨Set.Ioo_subset_Icc_self hz.1.1,Set.Ioo_subset_Icc_self hz.1.2⟩,hz.2⟩
    have hgd:Df ℂ g u:=
     (hdh.mono hE).differentiableAt (hiZ.mem_nhds hiv)
    refine hgd.congr_of_eventuallyEq ?_
    filter_upwards [hiZ.mem_nhds hiv] with v hv
    simp [g_ext,show v∉P from hv.2]
   have hej:ContinuousAt g_ext s:=by
    rw [continuousAt_iff_punctured_nhds]
    have hco:g_ext s=L:=by simp [g_ext,hsP,hL.limUnder_eq]
    rw [hco]
    refine hL.congr' ?_
    filter_upwards [nh hlJ,sh] with u hu hne
    have hes:u∉P:=fun h=>hu.2 (m3.mpr (Finset.mem_erase.mpr ⟨hne,h⟩))
    simp [g_ext,hes]
   exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    hf5 hej).differentiableAt.differentiableWithinAt
  ·have hf1:IsOpen ((P:Set ℂ)ᶜ):=(Finset.finite_toSet P).isClosed.isOpen_compl
   have hdD:(P:Set ℂ)ᶜ∈𝓝 s:=hf1.mem_nhds hsP
   have hev:g_ext=ᶠ[𝓝 s] g:=by
    filter_upwards [hdD] with u hu
    simp [g_ext,show u∉P from hu]
   have hlG:DifferentiableWithinAt ℂ g (I1 a b×ℂ I1 c d) s:=
    (hdh s ⟨hs,hsP⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hdD)
   exact hlG.congr_of_eventuallyEq (nh hev) (by simp [g_ext,hsP])
 have hzero:Qr g_ext a b c d=0:=by
  refine QaR ?_
  rwa [uI hab.le,uI hcd.le]
 have hbs:∀ s:ℂ,(s.re=a∨s.re=b∨s.im=c∨s.im=d)→s∉P:=fun s hs hry=>by
  have ⟨hr,hi⟩:=hP s hry
  rcases hs with h | h | h | h<;>linarith [hr.1,hr.2,hi.1,hi.2]
 have hgm:Qr g a b c d=0:=by
  rw [←hzero]
  simp only [Qr]
  have h1:∀ y:ℝ,(y=c∨y=d)→
   ∫ x:ℝ in a..b,g ((x:ℂ)+(y:ℂ)*I0)=
    ∫ x:ℝ in a..b,g_ext ((x:ℂ)+(y:ℂ)*I0):=fun y hy=>
   i0 fun x _=>by
    have hnot:(x:ℂ)+(y:ℂ)*I0∉P:=hbs _ (by rcases hy with rfl | rfl<;>simp)
    simp [g_ext,hnot]
  have h2:∀ x:ℝ,(x=a∨x=b)→
   ∫ y:ℝ in c..d,g ((x:ℂ)+(y:ℂ)*I0)=
    ∫ y:ℝ in c..d,g_ext ((x:ℂ)+(y:ℂ)*I0):=fun x hx=>
   i0 fun y _=>by
    have hnot:(x:ℂ)+(y:ℂ)*I0∉P:=hbs _ (by rcases hx with rfl | rfl<;>simp)
    simp [g_ext,hnot]
  rw [h1 c (Oi rfl),h1 d (Or.inr rfl),h2 b (Or.inr rfl),h2 a (Oi rfl)]
 have hgr:Co f ((I1 a b×ℂ I1 c d) \ (P:Set ℂ)):=haj.continuousOn
 have hgu:∀ y:ℝ,(y=c∨y=d)→
  Co (fun x:ℝ=>f ((x:ℂ)+(y:ℂ)*I0)) (uc a b):=fun y hy=>by
  rw [uI hab.le]
  refine hgr.comp (by fun_prop) fun x hx=>⟨⟨by simpa using hx,?_⟩,
   hbs _ (by rcases hy with rfl | rfl<;>simp)⟩
  rcases hy with rfl | rfl<;>simp [hcd.le]
 have hgy:∀ x:ℝ,(x=a∨x=b)→
  Co (fun y:ℝ=>f ((x:ℂ)+(y:ℂ)*I0)) (uc c d):=fun x hx=>by
  rw [uI hcd.le]
  refine hgr.comp (by fun_prop) fun y hy=>⟨⟨?_,by simpa using hy⟩,
   hbs _ (by rcases hx with rfl | rfl<;>simp)⟩
  rcases hx with rfl | rfl<;>simp [hab.le]
 have heO:∀ p∈P,∀ y:ℝ,(y=c∨y=d)→
  Co (fun x:ℝ=>res p/(((x:ℂ)+(y:ℂ)*I0)-p)) (uc a b):=fun p hp y hy=>
  (ct.div (by fun_prop) fun x h=>by
   exact hbs _ (by rcases hy with rfl | rfl<;>simp) (s3.mp h▸hp)).continuousOn
 have heH:∀ p∈P,∀ x:ℝ,(x=a∨x=b)→
  Co (fun y:ℝ=>res p/(((x:ℂ)+(y:ℂ)*I0)-p)) (uc c d):=fun p hp x hx=>
  (ct.div (by fun_prop) fun y h=>by
   exact hbs _ (by rcases hx with rfl | rfl<;>simp) (s3.mp h▸hp)).continuousOn
 have haL:Qr g a b c d=
  Qr f a b c d-∑ p∈P,res p*Qr (fun s=>1/(s-p)) a b c d:=by
  have had:∀ (u v:ℝ) (γ:ℝ→ℂ),
   It (fun t=>f (γ t)) Me u v→
   (∀ p∈P,It (fun t=>res p/(γ t-p)) Me u v)→
   ∫ t:ℝ in u..v,g (γ t)=
    (∫ t:ℝ in u..v,f (γ t))-∑ p∈P,res p*∫ t:ℝ in u..v,(1:ℂ)/(γ t-p):=by
   intro u v γ hf_int hfh
   dsimp only [g]
   have hdk:It (fun t=>∑ p∈P,res p/(γ t-p)) Me u v:=
    ⟨(IntervalIntegrable.sum P hfh).1.congr_fun (fun _ _=>by simp) ma,
     (IntervalIntegrable.sum P hfh).2.congr_fun (fun _ _=>by simp) ma⟩
   rw [i6 hf_int hdk,intervalIntegral.integral_finsetSum hfh]
   congr 1; refine su rfl fun p _=>?_
   rw [←i1]; exact i0 fun _ _=>by ring
  have hb1:=had a b (fun x=>(x:ℂ)+(c:ℂ)*I0)
   (hgu c (Oi rfl)).intervalIntegrable (fun p hp=>(heO p hp c (Oi rfl)).intervalIntegrable)
  have hb2:=had a b (fun x=>(x:ℂ)+(d:ℂ)*I0)
   (hgu d (Or.inr rfl)).intervalIntegrable (fun p hp=>(heO p hp d (Or.inr rfl)).intervalIntegrable)
  have hv1:=had c d (fun y=>(b:ℂ)+(y:ℂ)*I0)
   (hgy b (Or.inr rfl)).intervalIntegrable (fun p hp=>(heH p hp b (Or.inr rfl)).intervalIntegrable)
  have hv2:=had c d (fun y=>(a:ℂ)+(y:ℂ)*I0)
   (hgy a (Oi rfl)).intervalIntegrable (fun p hp=>(heH p hp a (Oi rfl)).intervalIntegrable)
  have hjq:∑ p∈P,res p*Qr (fun s=>1/(s-p)) a b c d=
   (∑ p∈P,res p*∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(c:ℂ)*I0-p))-
   (∑ p∈P,res p*∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(d:ℂ)*I0-p))+
   I0*(∑ p∈P,res p*∫ y:ℝ in c..d,(1:ℂ)/((b:ℂ)+(y:ℂ)*I0-p))-
   I0*(∑ p∈P,res p*∫ y:ℝ in c..d,(1:ℂ)/((a:ℂ)+(y:ℂ)*I0-p)):=by
   simp only [Qr,mul_sub,mul_add,s8,sj,Finset.mul_sum]
   congr 1; congr 1
   ·congr 1; funext p; ring
   ·exact su rfl fun _ _=>by ring
  rw [hjq]
  simp only [Qr,hb1,hb2,hv1,hv2]
  ring
 rw [haL,s3] at hgm
 rw [hgm,Finset.mul_sum]
 refine su rfl fun p hp=>?_
 rw [Qcm (hP p hp).1 (hP p hp).2,mc]
private lemma QZ {α:ℝ} (hα:0<α):
 Ie (fun t:ℝ=>(1:ℝ)/(α^2+t^2))∧
  ∫ t:ℝ,(1:ℝ)/(α^2+t^2)=p0/α:=by
 have hint:Ie (fun t:ℝ=>(1:ℝ)/(α^2+t^2)):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hα.ne')
  exact (h.const_mul (α^2)⁻¹).congr (Fi fun t=>by field_simp [hα.ne'])
 refine ⟨hint,?_⟩
 have hcomp:=Measure.integral_comp_mul_left (fun u:ℝ=>(1+u^2)⁻¹) α⁻¹
 rw [inv_inv,ab hα,integral_univ_inv_one_add_sq,sm] at hcomp
 have heq:(fun t:ℝ=>(1:ℝ)/(α^2+t^2))=fun t:ℝ=>(α^2)⁻¹*(1+(α⁻¹*t)^2)⁻¹:=by
  ext t; field_simp [hα.ne']
 rw [heq,ig,hcomp]
 field_simp [hα.ne']
private lemma Qcf {y:ℝ} (hy:0<y):
 (1/(2*p0:ℂ))*
  ∫ t:ℝ,(y:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
   (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))=
  ((max (y-1) 0:ℝ):ℂ):=by
 let φ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/(s*(s+1))
 have hφ_int:∀ σ:ℝ,σ≠0→σ≠-1→
  Ie (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*I0))∧
  ‖∫ t:ℝ,φ ((σ:ℂ)+(t:ℂ)*I0)‖≤
   y^(σ+1)*p0/min |σ| |σ+1| :=fun σ hσ0 hσ1=>by
  let α:ℝ:=min |σ| |σ+1|
  have hα:0<α:=lt_min (abs_pos.mpr hσ0) (abs_pos.mpr (by intro h; apply hσ1; linarith))
  have hb6:∀ t:ℝ,‖φ ((σ:ℂ)+(t:ℂ)*I0)‖≤y^(σ+1)*(1/(α^2+t^2)):=fun t=>by
   dsimp only [φ]
   rw [nm,n0,nc hy]
   have hre:((σ:ℂ)+(t:ℂ)*I0+1).re=σ+1:=by simp
   rw [hre,mul_one_div]
   refine d1 (rp hy.le _) (by positivity) ?_
   have h1:α^2+t^2≤‖(σ:ℂ)+(t:ℂ)*I0‖^2:=by
    rw [←nS,nq]
    have hr:((σ:ℂ)+(t:ℂ)*I0).re=σ:=by simp
    have hi:((σ:ℂ)+(t:ℂ)*I0).im=t:=by simp
    rw [hr,hi]
    have:α^2≤σ^2:=by
     rw [←sq_abs σ]; exact sq_le_sq' (by linarith [ao σ]) (min_le_left _ _)
    nlinarith
   have h2:α^2+t^2≤‖(σ:ℂ)+(t:ℂ)*I0+1‖^2:=by
    rw [←nS,nq]
    have hr:((σ:ℂ)+(t:ℂ)*I0+1).re=σ+1:=by simp
    have hi:((σ:ℂ)+(t:ℂ)*I0+1).im=t:=by simp
    rw [hr,hi]
    have:α^2≤(σ+1)^2:=by
     rw [←sq_abs (σ+1)]; exact sq_le_sq' (by linarith [ao (σ+1)]) (min_le_right _ _)
    nlinarith
   have hsq:(α^2+t^2)^2≤
    (‖(σ:ℂ)+(t:ℂ)*I0‖*‖(σ:ℂ)+(t:ℂ)*I0+1‖)^2:=by
    rw [sq,mul_pow]; exact m2 h1 h2 (by positivity) (sq_nonneg _)
   exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have haq:Cn (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*I0)):=by
   refine Continuous.div (ct.cpow (by fun_prop) fun _=>Oi (by simp [hy]))
    (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=cn r7 h1; simp at this; exact hσ0 this
   ·have:=cn r7 h2; simp at this; exact hσ1 (by linarith)
  have haP:=(QZ hα).1.const_mul (y^(σ+1))
  have hint_φ:Ie (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*I0)):=
   haP.mono' haq.aestronglyMeasurable (Fi hb6)
  refine ⟨hint_φ,?_⟩
  calc ‖∫ t:ℝ,φ ((σ:ℂ)+(t:ℂ)*I0)‖≤∫ t:ℝ,‖φ ((σ:ℂ)+(t:ℂ)*I0)‖:=ni _
   _≤∫ t:ℝ,y^(σ+1)*(1/(α^2+t^2)):=
        integral_mono hint_φ.norm haP hb6
   _=y^(σ+1)*p0/α:=by
        rw [ig,(QZ hα).2,mul_div_assoc]
 have hfY:∀ (a b:ℝ),a<b→
  Te (fun T:ℝ=>
   (∫ x:ℝ in a..b,φ ((x:ℂ)+((-T:ℝ):ℂ)*I0))-
   (∫ x:ℝ in a..b,φ ((x:ℂ)+(T:ℂ)*I0))) aT (𝓝 0):=fun a b hab=>by
  let M:ℝ:=max (y^(a+1)) (y^(b+1))
  have hd7:∀ (s:ℝ), |s| =1→Te (fun T:ℝ=>
   ∫ x:ℝ in a..b,φ ((x:ℂ)+((s*T:ℝ):ℂ)*I0)) aT (𝓝 0):=fun s hs=>by
   rw [tz]
   refine s6 (a:=fun T:ℝ=>M*(b-a)/T^2) ?_ ?_
   ·filter_upwards [ee (1:ℝ)] with T hT
    rw [nf (nn _)]
    have hbound:∀ x∈Set.uIoc a b,‖φ ((x:ℂ)+((s*T:ℝ):ℂ)*I0)‖≤M/T^2:=by
     intro x hx
     rw [uo hab.le] at hx
     dsimp only [φ]
     rw [nm,n0,nc hy]
     have hre:((x:ℂ)+((s*T:ℝ):ℂ)*I0+1).re=x+1:=by simp
     rw [hre]
     have heT:y^(x+1)≤M:=by
      by_cases hy1:1≤y
      ·exact (rl hy1 (by linarith [hx.2])).trans (le_max_right _ _)
      ·exact (Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge hy1) (by linarith [hx.1])).trans (le_max_left _ _)
     have hd1:T≤‖(x:ℂ)+((s*T:ℝ):ℂ)*I0‖:=by
      have:=ai ((x:ℂ)+((s*T:ℝ):ℂ)*I0)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,au,hs,om,
       ab (by linarith : 0<T)] at this
      exact this
     have hd2:T≤‖(x:ℂ)+((s*T:ℝ):ℂ)*I0+1‖:=by
      have:=ai ((x:ℂ)+((s*T:ℝ):ℂ)*I0+1)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,Complex.one_im,
       au,hs,om,ab (by linarith : 0<T)] at this
      exact this
     have hah:T^2≤‖(x:ℂ)+((s*T:ℝ):ℂ)*I0‖*
      ‖(x:ℂ)+((s*T:ℝ):ℂ)*I0+1‖:=by
      rw [sq]; exact m2 hd1 hd2 (by linarith) (nn _)
     exact div_le_div₀ (by positivity) heT (by positivity) hah
    have hni:=n5 hbound
    rw [ab (sub_pos.mpr hab)] at hni
    refine hni.trans (le_of_eq (by ring))
   ·have hay:Te (fun T:ℝ=>(T:ℝ)^2) aT aT:=
     tendsto_pow_atTop (by norm_num)
    simpa using te.div_atTop hay
  have hm1:=hd7 (-1) (by norm_num)
  have hp1:=hd7 1 (by norm_num)
  simpa [neg_one_mul,om] using hm1.sub hp1
 have heJ:∀ (a b:ℝ) (hab:a<b) (ha0:a≠0) (ha1:a≠-1) (hb0:b≠0) (hb1:b≠-1)
  (P:Finset ℂ) (res:ℂ→ℂ),
  (∀ p∈P,p.re∈I2 a b∧p.im=0)→
  (∀ s∈(I1 a b×ℂ Set.univ) \ (P:Set ℂ),Df ℂ φ s)→
  (∀ p∈P,∃ L:ℂ,Te (fun s=>φ s-res p/(s-p)) (𝓝[≠] p) (𝓝 L))→
  (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*I0))-
  (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*I0))=
   ∑ p∈P,res p:=by
  intro a b hab ha0 ha1 hb0 hb1 P res hP haj hfB
  have hrJ:∀ T:ℝ,1≤T→
   Qr φ a b (-T) T=2*p0*I0*∑ p∈P,res p:=fun T hT=>
   QaC hab (by linarith) P res
    (fun p hp=>⟨(hP p hp).1,by rw [(hP p hp).2]; exact ⟨by linarith,by linarith⟩⟩)
    (fun s hs=>(haj s ⟨⟨hs.1.1,trivial⟩,hs.2⟩).differentiableWithinAt) hfB
  have hqt:Te (fun T:ℝ=>∫ t:ℝ in (-T)..T,φ ((b:ℂ)+(t:ℂ)*I0))
   aT (𝓝 (∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*I0))):=
   intervalIntegral_tendsto_integral (hφ_int b hb0 hb1).1 tendsto_neg_atTop_atBot tendsto_id
  have hpC:Te (fun T:ℝ=>∫ t:ℝ in (-T)..T,φ ((a:ℂ)+(t:ℂ)*I0))
   aT (𝓝 (∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*I0))):=
   intervalIntegral_tendsto_integral (hφ_int a ha0 ha1).1 tendsto_neg_atTop_atBot tendsto_id
  have hh9:Te (fun T:ℝ=>Qr φ a b (-T) T) aT
   (𝓝 (I0*(∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*I0))-
    I0*(∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*I0)))):=by
   have h1:=((hfY a b hab).add ((te (x:=I0)).mul hqt)).sub
    ((te (x:=I0)).mul hpC)
   simpa [Qr] using h1
  have hg4:Te (fun T:ℝ=>Qr φ a b (-T) T) aT
   (𝓝 (2*p0*I0*∑ p∈P,res p)):=
   te.congr' (by filter_upwards [ee (1 : ℝ)] with T hT; exact (hrJ T hT).symm)
  have heq:=td hh9 hg4
  have hkq:(2*p0*I0:ℂ)≠0:=by
   exact mn (mn two_ne_zero (oR.mpr ps.ne')) Complex.I_ne_zero
  have hpi:(2*p0:ℂ)≠0:=mn two_ne_zero (oR.mpr ps.ne')
  have hdi:∀ A B:ℂ,(1/(2*p0:ℂ))*A-(1/(2*p0:ℂ))*B=
   (I0*A-I0*B)/(2*p0*I0):=fun A B=>by
   field_simp [hpi,Complex.I_ne_zero]
  rw [hdi,heq,m7 _ hkq]
 have hφ_diff:∀ s:ℂ,s≠0→s≠-1→Df ℂ φ s:=fun s hs0 hs1=>
  ((dr _).cpow (di.add_const 1) (Oi (by simp [hy]))).div
   (di.mul (di.add_const 1))
   (mn hs0 (by intro h; apply hs1; linear_combination h))
 have hmi:(1/(2*p0:ℂ))*
  ∫ t:ℝ,(y:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
   (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))=
  (1/(2*p0:ℂ))*∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0):=by
  congr 1; refine integral_congr_ae (Fi fun t=>?_)
  dsimp only [φ]; congr 1
  ·congr 1; ring
  ·ring
 rw [hmi]
 by_cases hy1:y≤1
 ·rw [max_eq_right (by linarith),Complex.ofReal_zero]
  have hR:∀ R:ℝ,3≤R→
   (1/(2*p0:ℂ))*∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0)=
    (1/(2*p0:ℂ))*∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0):=fun R hR=>by
   have h:=heJ 2 R (by linarith) (by norm_num) (by norm_num) (by linarith) (by linarith) ∅ 0
    (by simp)
    (fun s hs=>hφ_diff s (fun h=>by have:=hs.1.1.1; rw [h] at this; norm_num at this)
     (fun h=>by have:=hs.1.1.1; rw [h] at this; norm_num at this))
    (by simp)
   have h0:(1/(2*p0:ℂ))*(∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0))-
    (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))=0:=by simpa using h
   exact (s3.mp h0).symm
  have hbF:Te (fun R:ℝ=>(1/(2*p0:ℂ))*∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0))
   aT (𝓝 0):=by
   rw [tz]
   refine s6 (a:=fun R:ℝ=>1/(2*R)) ?_ ?_
   ·filter_upwards [ee (3:ℝ)] with R hR
    rw [nf (nn _),n0,nm,norm_one,
     show ‖(2*p0:ℂ)‖=2*p0 by
      rw [←oN,←ou,na,nr,
       ab (by positivity)]]
    have hb:=(hφ_int R (by linarith) (by linarith)).2
    have hcy:min |R| |R+1| =R:=by
     rw [ab (by linarith),ab (by linarith),min_eq_left (by linarith)]
    rw [hcy] at hb
    have heT:y^(R+1)≤1:=Real.rpow_le_one hy.le hy1 (by linarith)
    calc 1/(2*p0)*‖∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0)‖≤1/(2*p0)*(y^(R+1)*p0/R):=by gcongr
     _≤1/(2*p0)*(1*p0/R):=by gcongr
     _=1/(2*R):=by field_simp [ps.ne']
   ·simpa using (te (x:=(1:ℝ))).div_atTop
     (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2) tendsto_id)
  exact td (te.congr' (by filter_upwards [ee (3 : ℝ)] with R hR3; exact hR R hR3)) hbF
 ·push Not at hy1
  rw [max_eq_left (by linarith)]
  let P:Finset ℂ:={0,-1}
  let res:ℂ→ℂ:=fun p=>if p=0 then (y:ℂ) else -1
  have hli:∑ p∈P,res p=((y-1:ℝ):ℂ):=by
   have hne:(0:ℂ)≠-1:=by norm_num
   simp [P,res,Finset.sum_pair hne,sub_eq_add_neg]
  have hR:∀ R:ℝ,3≤R→
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0))=
    ((y-1:ℝ):ℂ):=fun R hR=>by
   rw [←hli]
   refine heJ (-R) 2 (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) P res
    (fun p hp=>by
     rcases mi.mp hp with rfl | hp'
     ·exact ⟨⟨by simp; linarith,by simp⟩,by simp⟩
     ·rcases Finset.mem_singleton.mp hp' with rfl
      exact ⟨⟨by simp; linarith,by norm_num⟩,by simp⟩)
    (fun s hs=>hφ_diff s (fun h=>hs.2 (by simp [P,h])) (fun h=>hs.2 (by simp [P,h])))
    (fun p hp=>?_)
   rcases mi.mp hp with rfl | hp'
   ·
    let ψ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/(s+1)
    have hd:Df ℂ ψ 0:=
     ((dr _).cpow (di.add_const 1) (Oi (by simp [hy]))).div
      (di.add_const 1) (by norm_num)
    refine ⟨de ψ 0,?_⟩
    have hfb:=hd.hasDerivAt.tendsto_slope_zero
    refine hfb.congr' ?_
    filter_upwards [sh] with s hs
    have hs0:s≠0:=hs
    have hψ0:ψ 0=(y:ℂ):=by simp [ψ]
    simp only [res,↓reduceIte,φ,ψ,sm,hψ0,ze]
    field_simp [hs0]; ring
   ·rw [Finset.mem_singleton.mp hp']
    let ψ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/s
    have hd:Df ℂ ψ (-1):=
     ((dr _).cpow (di.add_const 1) (Oi (by simp [hy]))).div
      di (by norm_num)
    refine ⟨de ψ (-1),?_⟩
    have hfb:=ak.mp hd.hasDerivAt
    refine hfb.congr' ?_
    filter_upwards [sh] with s hs
    have hs1:s-(-1)≠0:=sb.mpr hs
    have hψ1:ψ (-1)=-1:=by simp [ψ]
    simp only [res,(by norm_num : (-1 : ℂ)≠0),↓reduceIte,φ,ψ,slope_def_field,hψ1]
    have heh:s+1≠0:=by simpa [sub_neg_eq_add] using hs1
    field_simp [hs1,heh]
    ring
  have hbF:Te (fun R:ℝ=>
   (1/(2*p0:ℂ))*∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)) aT (𝓝 0):=by
   rw [tz]
   refine s6 (a:=fun R:ℝ=>1/(2*(R-1))) ?_ ?_
   ·filter_upwards [ee (3:ℝ)] with R hR
    rw [nf (nn _),n0,nm,norm_one,
     show ‖(2*p0:ℂ)‖=2*p0 by
      rw [←oN,←ou,na,nr,
       ab (by positivity)]]
    have hb:=(hφ_int (-R) (by linarith) (by linarith)).2
    have hcy:min |-R| |-R+1| =R-1:=by
     rw [abs_neg,ab (by linarith),abs_of_neg (by linarith),min_eq_right (by linarith)]
     ring
    rw [hcy] at hb
    have heT:y^(-R+1)≤1:=r9 hy1.le (by linarith)
    calc 1/(2*p0)*‖∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)‖≤1/(2*p0)*(y^(-R+1)*p0/(R-1)):=by gcongr
     _≤1/(2*p0)*(1*p0/(R-1)):=
          mf (dd (ml heT ps.le) (by linarith)) (by positivity)
     _=1/(2*(R-1)):=by field_simp [ps.ne']
   ·have hay:Te (fun R:ℝ=>2*(R-1)) aT aT:=
     Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2) (tendsto_id.atTop_add te)
    simpa using (te (x:=(1:ℝ))).div_atTop hay
  have hjE:Te (fun R:ℝ=>
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)))
   aT (𝓝 ((1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-0)):=
   (te (x:=(1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0)))).sub hbF
  have hop:Te (fun R:ℝ=>
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)))
   aT (𝓝 ((y-1:ℝ):ℂ)):=
   te.congr' (by filter_upwards [ee (3 : ℝ)] with R hR3; exact (hR R hR3).symm)
  simpa using td hjE hop
private lemma Qdb {x:ℝ} (hx:0≤x):
 Qp x=∑ n∈Ic 1 ⌊x⌋₊,Λ n*(x-(n:ℝ)):=by
 have hmI:∀ u∈I1 (0:ℝ) x,
  Qb u=∑ n∈Ic 1 ⌊x⌋₊,(if (n:ℝ)≤u then Λ n else 0):=fun u hu=>by
  unfold Qb
  have hE:Ic 1 ⌊u⌋₊⊆Ic 1 ⌊x⌋₊:=
   Ib (fo hu.2)
  rw [←s5 hE]
  ·refine su rfl fun n hn=>?_
   rw [if_pos ((Nat.le_floor_iff hu.1).mp (mI.mp hn).2)]
  ·intro n hn hnot
   rw [mI] at hn hnot
   have hgt:¬(n:ℝ)≤u:=fun h=>hnot ⟨hn.1,(Nat.le_floor_iff hu.1).mpr h⟩
   rw [ie hgt]
 have hdv:∀ n∈Ic 1 ⌊x⌋₊,
  It (fun u:ℝ=>if (n:ℝ)≤u then Λ n else 0) Me 0 x:=fun n _=>by
  rw [i8 hx]
  have har:MeasurableSet {u:ℝ | (n:ℝ)≤u}:=measurableSet_Ici
  have hbr:(fun u:ℝ=>if (n:ℝ)≤u then Λ n else 0)=
   {u:ℝ | (n:ℝ)≤u}.indicator (fun _=>Λ n):=by ext u; simp [ia]
  rw [hbr]
  exact (integrableOn_const (by simp)).indicator har
 have hkT:∀ n∈Ic 1 ⌊x⌋₊,
  ∫ u:ℝ in (0:ℝ)..x,(if (n:ℝ)≤u then Λ n else 0)=Λ n*(x-(n:ℝ)):=fun n hn=>by
  have hh5:(n:ℝ)≤x:=(Nat.le_floor_iff hx).mp (mI.mp hn).2
  have hhM:(0:ℝ)≤(n:ℝ):=ca n
  rw [←ij
   ((hdv n hn).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hhM hh5)))
   ((hdv n hn).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hhM hh5)))]
  have h1:∫ u:ℝ in (0:ℝ)..(n:ℝ),(if (n:ℝ)≤u then Λ n else 0)=0:=by
   rw [i2 hhM,integral_Ioc_eq_integral_Ioo]
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>ie (not_le_of_gt hu.2)
  have h2:∫ u:ℝ in (n:ℝ)..x,(if (n:ℝ)≤u then Λ n else 0)=Λ n*(x-(n:ℝ)):=by
   rw [i0 fun u hu=>
    if_pos (by rw [uI hh5] at hu; exact hu.1),
    i4,sm,mc]
  rw [h1,ze,h2]
 unfold Qp
 rw [i0 fun u hu=>hmI u (by rwa [uI hx] at hu),
  intervalIntegral.integral_finsetSum hdv]
 exact su rfl hkT
private lemma QcN {x:ℝ} (hx:1≤x):
 (Qp x:ℂ)=
  (1/(2*p0:ℂ))*
   ∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
    ri ((2:ℂ)+(t:ℂ)*I0))*
    (x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
    (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0)):=by
 have hx0:0<x:=by linarith
 let K:ℝ→ℂ:=fun t=>(x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
  (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))
 let F:ℕ→ℝ→ℂ:=fun n t=>LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n*K t
 have hgG:∀ t:ℝ,‖K t‖≤x^3*(1/(4+t^2)):=fun t=>by
  dsimp only [K]
  rw [nm,n0,nc hx0]
  have hre:((3:ℂ)+(t:ℂ)*I0).re=3:=by simp
  rw [hre,Real.rpow_ofNat,mul_one_div]
  refine d1 (by positivity) (by positivity) ?_
  have h1:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have h2:4+t^2≤‖(3:ℂ)+(t:ℂ)*I0‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have hsq:(4+t^2)^2≤
   (‖(2:ℂ)+(t:ℂ)*I0‖*‖(3:ℂ)+(t:ℂ)*I0‖)^2:=by
   rw [sq,mul_pow]; exact m2 h1 h2 (by positivity) (sq_nonneg _)
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
 have hfd:∀ n:ℕ,Ie (F n):=fun n=>by
  have haq:Cn (F n):=by
   by_cases hn:n=0
   ·subst hn; simp [F,LS]; exact ct
   ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
    have h1:Cn (fun t:ℝ=>LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n):=by
     simp only [LS,hn,↓reduceIte]
     exact ct.div (ct.cpow (by fun_prop) fun _=>Oi (by simp [hX]))
      fun t=>cw.mpr (Oi (Nat.cast_ne_zero.mpr hn))
    have h2:Cn K:=by
     refine Continuous.div (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))
      (by fun_prop) fun t h=>?_
     rcases mul_eq_zero.mp h with ha | hb
     ·have:=cn r7 ha; simp at this
     ·have:=cn r7 hb; simp at this
    exact h1.mul h2
  have hbound:∀ t:ℝ,‖F n t‖≤(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=fun t=>by
   dsimp only [F]
   rw [n0]
   by_cases hn:n=0
   ·subst hn; simp [LS]
   ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
    have htn:‖LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n‖=Λ n/(n:ℝ)^2:=by
     simp only [LS,hn,↓reduceIte,nm,na,nr,
      af vo,
      ←ot,nc hX]
     simp
    rw [htn]
    calc (Λ n/(n:ℝ)^2)*‖K t‖≤(Λ n/(n:ℝ)^2)*(x^3*(1/(4+t^2))):=
          mf (hgG t) (by positivity)
     _=(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=by ring
  exact ((QZ (by norm_num : (0 : ℝ)<2)).1.congr
   (Fi fun t=>by norm_num)).const_mul _ |>.mono'
   haq.aestronglyMeasurable (Fi hbound)
 have hdk:Su (fun n:ℕ=>∫ t:ℝ,‖F n t‖):=by
  have hΛ_sum:Su (fun n:ℕ=>Λ n/(n:ℝ)^2):=by
   have h:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=2) (by norm_num)).norm
   refine h.congr fun n=>?_
   by_cases hn:n=0
   ·subst hn; simp [LS]
   ·simp only [LS,hn,↓reduceIte,nm,na,nr,
     af vo]
    rw [←ot,nc (cp.mpr (po hn))]
    simp
  refine (hΛ_sum.mul_right (x^3*(p0/2))).of_nonneg_of_le
   (fun n=>integral_nonneg fun _=>nn _) fun n=>?_
  have hhI:Ie (fun t:ℝ=>(1:ℝ)/(4+t^2)):=
   (QZ (by norm_num : (0 : ℝ)<2)).1.congr (Fi fun t=>by norm_num)
  have hrn:∫ t:ℝ,(1:ℝ)/(4+t^2)=p0/2:=by
   simpa [show (2:ℝ)^2=4 by norm_num] using (QZ (by norm_num : (0 : ℝ)<2)).2
  have hbound:∀ t:ℝ,‖F n t‖≤(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=fun t=>by
   dsimp only [F]; rw [n0]
   by_cases hn:n=0
   ·subst hn; simp [LS]
   ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
    have htn:‖LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n‖=Λ n/(n:ℝ)^2:=by
     simp only [LS,hn,↓reduceIte,nm,na,nr,
      af vo,
      ←ot,nc hX]; simp
    rw [htn]
    calc (Λ n/(n:ℝ)^2)*‖K t‖≤(Λ n/(n:ℝ)^2)*(x^3*(1/(4+t^2))):=
          mf (hgG t) (by positivity)
     _=(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=by ring
  calc ∫ t:ℝ,‖F n t‖≤∫ t:ℝ,(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=
        integral_mono (hfd n).norm (hhI.const_mul _) hbound
   _=Λ n/(n:ℝ)^2*(x^3*(p0/2)):=by rw [ig,hrn]; ring
 have htk:=MeasureTheory.integral_tsum (fun n=>(hfd n).aestronglyMeasurable)
  (by
   have hbM:∑' n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ<⊤:=by
    have hct:∀ n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ=o0 (∫ t:ℝ,‖F n t‖):=fun n=>
     (ofReal_integral_norm_eq_lintegral_enorm (hfd n)).symm
    simp_rw [hct,←ENNReal.ofReal_tsum_of_nonneg (fun _=>integral_nonneg fun _=>nn _) hdk]
    exact ENNReal.ofReal_lt_top
   exact hbM.ne)
 have hj9:∀ t:ℝ,∑' n:ℕ,F n t=
  (-de ri ((2:ℂ)+(t:ℂ)*I0)/
   ri ((2:ℂ)+(t:ℂ)*I0))*K t:=fun t=>by
  dsimp only [F]
  rw [tsum_mul_right,←LSeries,Lr (by simp)]
 have hir:∀ n:ℕ,
  (1/(2*p0:ℂ))*∫ t:ℝ,F n t=
   if 1≤n∧n≤⌊x⌋₊ then ((Λ n*(x-(n:ℝ)):ℝ):ℂ) else 0:=fun n=>by
  by_cases hn:n=0
  ·subst hn; simp [F,LS]
  ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
   have hFn:∀ t:ℝ,F n t=((Λ n*(n:ℝ):ℝ):ℂ)*
    (((x/(n:ℝ):ℝ):ℂ)^((3:ℂ)+(t:ℂ)*I0)/
     (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))):=fun t=>by
    dsimp only [F,K]
    simp only [LS,hn,↓reduceIte,ou,ot]
    have hbG:((x/(n:ℝ):ℝ):ℂ)^((3:ℂ)+(t:ℂ)*I0)=
     (x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/(n:ℂ)^((3:ℂ)+(t:ℂ)*I0):=by
     have hxc:(x:ℂ)≠0:=oR.mpr hx0.ne'
     have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
     have hqT:((x/(n:ℝ):ℝ):ℂ)≠0:=oR.mpr (d0 hx0 hX).ne'
     rw [c2 hqT,c2 hxc,
      c2 hnc,←ot,
      ←oo (d0 hx0 hX).le,←oo hx0.le,
      ←oo hX.le,ld hx0.ne' hX.ne',
      os,sub_mul,Complex.exp_sub]
    have hpD:(n:ℂ)^((3:ℂ)+(t:ℂ)*I0)=
     (n:ℂ)*(n:ℂ)^((2:ℂ)+(t:ℂ)*I0):=by
     have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
     rw [show (3:ℂ)+(t:ℂ)*I0=1+((2:ℂ)+(t:ℂ)*I0) by ring,
      Complex.cpow_add _ _ hnc,Complex.cpow_one]
    rw [hbG,hpD]
    have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
    have hnp:(n:ℂ)^((2:ℂ)+(t:ℂ)*I0)≠0:=
     cw.mpr (Oi hnc)
    field_simp [hnc,hnp]
   simp_rw [hFn]
   rw [ig,←m1,mc (1/(2*p0:ℂ)),m1,
    Qcf (d0 hx0 hX)]
   by_cases hle:n≤⌊x⌋₊
   ·have h1n:1≤n:=po hn
    have hnx:(n:ℝ)≤x:=(Nat.le_floor_iff hx0.le).mp hle
    rw [if_pos ⟨h1n,hle⟩,max_eq_left (by rw [sub_nonneg,one_le_div hX]; exact hnx)]
    push_cast; field_simp [hX.ne']
   ·rw [ie (fun h=>hle h.2)]
    have hxn:x<(n:ℝ):=by
     by_contra h; push Not at h; exact hle ((Nat.le_floor_iff hx0.le).mpr h)
    rw [max_eq_right (by rw [sub_nonpos,div_le_one hX]; exact hxn.le)]
    simp
 have hm9:(1/(2*p0:ℂ))*
  ∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
   ri ((2:ℂ)+(t:ℂ)*I0))*K t=
  ∑' n:ℕ,(if 1≤n∧n≤⌊x⌋₊ then ((Λ n*(x-(n:ℝ)):ℝ):ℂ) else 0):=by
  simp_rw [←hj9]
  rw [htk,←tsum_mul_left]
  exact tsum_congr hir
 rw [Qdb hx0.le,Complex.ofReal_sum]
 have hei:∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
  ri ((2:ℂ)+(t:ℂ)*I0))*
  (x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
  (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))=
  ∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
   ri ((2:ℂ)+(t:ℂ)*I0))*K t:=
  integral_congr_ae (Fi fun t=>by dsimp only [K]; rw [mul_div_assoc])
 rw [hei,hm9,tsum_eq_sum (s:=Ic 1 ⌊x⌋₊) fun n hn=>by
  rw [ie (by simpa [mI] using hn)]]
 exact su rfl fun n hn=>by rw [if_pos (mI.mp hn)]
noncomputable def Qs (x:ℝ):ℂ:=
 (1/(2*p0:ℂ))*
  ∫ t:ℝ,(-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))
lemma Qa4 {x:ℝ} (hx:1≤x):
 ‖Qs x‖≤22*s0 x:=by
 have hx0:0<x:=by linarith
 have hfA:∀ t:ℝ,
  ‖(-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))‖≤
  s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=fun t=>by
  rw [nm,n0,nc hx0]
  have hre:((1/2:ℂ)+(t:ℂ)*I0).re=1/2:=by simp
  have haN:‖(-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0)‖=t^2+1/4:=by
   have hah:(-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0)=
    -(((t^2+1/4:ℝ):ℂ)):=by
    push_cast; linear_combination t^2*Complex.I_sq
   rw [hah,norm_neg,na,nr,ab (by positivity)]
  rw [hre,←sw,haN]
  calc ‖-de ri (-1/2+(t:ℂ)*I0)/ri (-1/2+(t:ℂ)*I0)‖*
        s0 x/(t^2+1/4)
   ≤(lg (|t| /2+2)+19)*s0 x/(t^2+1/4):=by
        gcongr; exact Qaw t
   _=s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=by ring
 have haq:Cn (fun t:ℝ=>
  (-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))):=by
  have haO:∀ t:ℝ,ri (-1/2+(t:ℂ)*I0)≠0:=fun t h=>by
   have hs0:-1/2+(t:ℂ)*I0≠0:=fun h0=>by
    have:=cn r7 h0; simp at this
   have hs1:-1/2+(t:ℂ)*I0≠1:=fun h1=>by
    have:=cn r7 h1; simp at this; norm_num at this
   have hGs:∀ m:ℕ,(-1/2+(t:ℂ)*I0)/2≠-(m:ℂ):=fun m hm=>by
    have hre:=cn r7 hm
    have:((-1/2+(t:ℂ)*I0)/2).re=-1/4:=by simp; ring
    rw [this,n1,n3] at hre
    have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
    rw [hm0,cz] at hre; norm_num at hre
   have hGR:Ga (-1/2+(t:ℂ)*I0)≠0:=by
    rw [Gd]
    exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
     (Complex.Gamma_ne_zero hGs)
   have hxi:=Qu hs0 hs1 hGR
   rw [h,mul_zero] at hxi
   exact QR (by simp; norm_num) hxi
  have ha6:Di ℂ ri {s:ℂ | s.re<0}:=
   fun s hs=>(dA (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
  have hkS:Cn (fun t:ℝ=>de ri (-1/2+(t:ℂ)*I0)):=
   (ha6.deriv (iO cr ct)).continuousOn.comp_continuous
    (by fun_prop) (fun t=>by simp; norm_num)
  have hcc:Cn (fun t:ℝ=>ri (-1/2+(t:ℂ)*I0)):=
   ha6.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp; norm_num)
  refine ((hkS.neg.div hcc haO).mul
   (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))).div (by fun_prop) fun t h=>?_
  rcases mul_eq_zero.mp h with h1 | h2
  ·have:=cn r7 h1; simp at this
  ·have:=cn r7 h2; simp at this
 have haP:=Qas.1.const_mul (s0 x)
 have hnU:=haP.mono' haq.aestronglyMeasurable (Fi hfA)
 unfold Qs
 rw [n0,nm,norm_one,
  show ‖(2*p0:ℂ)‖=2*p0 by
   rw [←oN,←ou,na,nr,
    ab (by positivity)]]
 have hum:∫ t:ℝ,
  ‖(-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))‖≤
  ∫ t:ℝ,s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=
  integral_mono hnU.norm haP hfA
 calc 1/(2*p0)*‖∫ t:ℝ,_‖≤1/(2*p0)*∫ t:ℝ,‖_‖:=by gcongr; exact ni _
  _≤1/(2*p0)*∫ t:ℝ,s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=by
       gcongr
  _=1/(2*p0)*(s0 x*∫ t:ℝ,(lg (|t| /2+2)+19)/(t^2+1/4)):=by
       rw [ig]
  _≤1/(2*p0)*(s0 x*(2*p0*22)):=by
       gcongr; exact Qas.2
  _=22*s0 x:=by field_simp [ps.ne']
lemma Qa2 (hRH:Ri) {x:ℝ} (hx:1≤x):
 (Qp x:ℂ)=
  (x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
   (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+
   Qs x:=by
 have hx0:0<x:=by linarith
 let F:ℂ→ℂ:=fun s=>
  (-de ri s/ri s)*(x:ℂ)^(s+1)/(s*(s+1))
 have hnb:∀ s:ℂ,s≠1→F (sa ℂ s)=sa ℂ (F s):=fun s hs1=>by
  have hdz:de ri (sa ℂ s)=sa ℂ (de ri s):=by
   have hcomp:∀ z:ℂ,ri z=sa ℂ (ri (sa ℂ z)):=fun z=>by
    rw [riemannZeta_conj,RingHomCompTriple.comp_apply,RingHom.id_apply]
   have hd:=(dA hs1).hasDerivAt
   have hd':Ha (fun z:ℂ=>sa ℂ (ri (sa ℂ z)))
    (sa ℂ (de ri s)) (sa ℂ s):=by
    have:=hd.conj_conj
    simpa [Function.comp_def] using this
   have hbr:(fun z:ℂ=>sa ℂ (ri (sa ℂ z)))=ri:=
    funext fun z=>(hcomp z).symm
   rw [hbr] at hd'
   exact hd'.deriv
  have hbG:(x:ℂ)^(sa ℂ s+1)=sa ℂ ((x:ℂ)^(s+1)):=by
   have hkR:(x:ℂ).arg≠p0:=by
    rw [Complex.arg_ofReal_of_nonneg hx0.le]; exact ps.ne
   have h:=Complex.conj_cpow (x:ℂ) (sa ℂ s+1) hkR
   rw [Complex.conj_ofReal,map_add,map_one,RingHomCompTriple.comp_apply,RingHom.id_apply] at h
   exact h
  dsimp only [F]
  rw [hdz,riemannZeta_conj,hbG]
  simp
 have hgW:Su (fun ρ:ℂ=>(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))):=by
  refine ob (Qy.mul_left (x^(3/2:ℝ))) fun ρ=>?_
  by_cases hm:Qa ρ=0
  ·simp [hm]
  ·have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp (po hm))
   have hge:‖ρ‖≤‖ρ+1‖:=by
    have hsq:‖ρ‖^2≤‖ρ+1‖^2:=by
     rw [←nS,←nS,nq,
      nq]
     simp [hre]; nlinarith
    exact (sq_le_sq₀ (nn _) (nn _)).mp hsq
   rw [nm,n0,n0,nC,nc hx0]
   have hef:(ρ+1).re=3/2:=by simp [hre]; norm_num
   rw [hef]
   have hρ_pos:0<‖ρ‖:=norm_pos_iff.mpr fun h=>by rw [h] at hre; norm_num at hre
   calc (Qa ρ:ℝ)*x^(3/2:ℝ)/(‖ρ‖*‖ρ+1‖)≤(Qa ρ:ℝ)*x^(3/2:ℝ)/(‖ρ‖*‖ρ‖):=by gcongr
    _=x^(3/2:ℝ)*((Qa ρ:ℝ)/‖ρ‖^2):=by rw [sq]; ring
 obtain ⟨Ch,hCh,hjQ⟩:=QbZ hRH
 choose Tseq hdV hdW hiw hkz using hjQ
 let T:ℕ→ℝ:=fun k=>if h:10≤k then Tseq k h else 10
 have hcB:∀ k:ℕ,10≤k→
  (k:ℝ)≤T k∧T k≤(k:ℝ)+1∧(∀ ρ:ℂ,xi ρ=0→T k≠ρ.im)∧
  ∀ σ∈I1 (-1/2:ℝ) 2,
   ‖-de ri ((σ:ℂ)+(T k:ℂ)*I0)/
    ri ((σ:ℂ)+(T k:ℂ)*I0)‖≤
    Ch*(lg ((k:ℝ)+12))^2:=fun k hk=>by
  simp only [T,dif_pos hk]
  exact ⟨hdV k hk,hdW k hk,hiw k hk,hkz k hk⟩
 have hnk:∀ k:ℕ,10≤k→
  Qr F (-1/2) 2 (-(T k)) (T k)=
   2*p0*I0*
    ((x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
     ∑ ρ∈(Qc 0 (T k+2)).toFinset.filter
      (fun ρ=> |ρ.im| <T k),
      (Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))):=fun k hk=>by
  obtain ⟨hqe,hpg,hii,_⟩:=hcB k hk
  have huC:0<T k:=by linarith [show (10 : ℝ)≤(k:ℝ) by exact_mod_cast hk]
  let Zk:Finset ℂ:=(Qc 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k)
  let P:Finset ℂ:=insert 0 (insert 1 Zk)
  let res:ℂ→ℂ:=fun p=>
   if p=0 then -l3 (2*p0)*(x:ℂ)
   else if p=1 then (x:ℂ)^2/2
   else -(Qa p:ℂ)*(x:ℂ)^(p+1)/(p*(p+1))
  have hfK:(0:ℂ)∉Zk:=fun h=>by
   have:=((mF _).mp (mm.mp h).1).2
   rw [Qk,QaN] at this; exact one_ne_zero this
  have hfz:(1:ℂ)∉Zk:=fun h=>by
   have:=((mF _).mp (mm.mp h).1).2
   rw [Qk,Qc4] at this; exact one_ne_zero this
  have hqg:∑ p∈P,res p=
   (x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
    ∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
   have hpw:(0:ℂ)∉insert 1 Zk:=by simp [hfK]
   rw [s7 hpw,s7 hfz]
   have hnJ:∑ p∈Zk,res p=
    -∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
    rw [←Finset.sum_neg_distrib]
    refine su rfl fun ρ hρ=>?_
    have hρ0:ρ≠0:=fun h=>hfK (h▸hρ)
    have hρ1:ρ≠1:=fun h=>hfz (h▸hρ)
    simp only [res,ie hρ0,ie hρ1]; ring
   simp only [res,↓reduceIte,(by norm_num : (1 : ℂ)≠0),hnJ]
   ring
  rw [←hqg]
  refine QaC (by norm_num) (by linarith) P res ?_ ?_ ?_
  ·
   intro p hp
   rcases mi.mp hp with rfl | hp'
   ·exact ⟨⟨by norm_num,by norm_num⟩,⟨by simp; linarith,by simp; linarith⟩⟩
   ·rcases mi.mp hp' with rfl | hhN
    ·exact ⟨⟨by norm_num,by norm_num⟩,⟨by simp; linarith,by simp; linarith⟩⟩
    ·have hJ:=((mF _).mp (mm.mp hhN).1).2
     have hre:=Qo hRH ((Qk p).mp hJ)
     have him:=abs_lt.mp (mm.mp hhN).2
     exact ⟨⟨by linarith,by linarith⟩,him⟩
  ·
   intro s hs
   have hvF:-1/2≤ s.re∧s.re≤2:=hs.1.1
   have hrT:-(T k)≤ s.im∧s.im≤T k:=hs.1.2
   have hs0:s≠0:=fun h=>hs.2 (m3.mpr (h▸m8 0 _))
   have hs1:s≠1:=fun h=>hs.2 (m3.mpr (h▸m4 (m8 1 _)))
   have hmA:s+1≠0:=fun h=>by
    have:=cn r7 h; simp at this; linarith
   have haO:ri s≠0:=fun hz=>by
    have hjF:s.re=1/2:=hRH s hz (fun ⟨n,hn⟩=>by
     have:=cn r7 hn; simp at this; linarith [ca (α:=ℝ) n]) hs1
    have hkH:xi s=0:=(Qaq (by linarith) (by linarith)).mpr hz
    have hpB: |s.im| <T k:=by
     have hle: |s.im| ≤T k:=al.mpr hrT
     refine lt_of_le_of_ne hle fun heq=>?_
     rcases le_or_gt 0 s.im with hnn | hbi
     ·rw [af hnn] at heq; exact hii s hkH heq.symm
     ·rw [abs_of_neg hbi] at heq
      have hpy:xi (sa ℂ s)=0:=by rw [QdP,hkH,_root_.map_zero]
      exact hii (sa ℂ s) hpy (by simp; linarith)
    have hnq:s∈cd (0:ℂ) (T k+2):=by
     rw [md,ds]
     have:=n4 s
     rw [hjF,ab (by norm_num : (0 : ℝ)<1/2)] at this; linarith
    exact hs.2 (m3.mpr (m4 (m4
     (mm.mpr ⟨(mF _).mpr ⟨hnq,(Qk s).mpr hkH⟩,hpB⟩))))
   have htN:Df ℂ ri s:=dA hs1
   have hsa:Df ℂ (de ri) s:=
    (differentiableOn_riemannZeta.deriv ip).differentiableAt
     (ip.mem_nhds hs1)
   have htc:Df ℂ (fun u:ℂ=>(x:ℂ)^(u+1)) s:=
    (dr _).cpow (di.add_const 1) (Oi (by simp [hx0]))
   exact (((hsa.neg.div htN haO).mul htc).div
    (di.mul (di.add_const 1))
    (mn hs0 hmA)).differentiableWithinAt
  ·
   intro p hp
   rcases mi.mp hp with rfl | hp'
   ·
    let ψ:ℂ→ℂ:=fun s=>(-de ri s/ri s)*(x:ℂ)^(s+1)/(s+1)
    have hd_ψ:Df ℂ ψ 0:=by
     have hz0:ri 0≠0:=by rw [riemannZeta_zero]; norm_num
     have hdz:Df ℂ (de ri) 0:=
      (differentiableOn_riemannZeta.deriv ip).differentiableAt
       (ip.mem_nhds (by norm_num))
     exact (((hdz.neg.div (dA (by norm_num)) hz0).mul
      ((dr _).cpow (di.add_const 1) (Oi (by simp [hx0])))).div
      (di.add_const 1) (by norm_num))
    have hψ0:ψ 0=-l3 (2*p0)*(x:ℂ):=by
     dsimp only [ψ]
     rw [deriv_riemannZeta_zero,riemannZeta_zero,ze,Complex.cpow_one,div_one]
     ring
    refine ⟨de ψ 0,?_⟩
    refine hd_ψ.hasDerivAt.tendsto_slope_zero.congr' ?_
    filter_upwards [sh] with s hs
    have hs0:s≠0:=hs
    simp only [res,↓reduceIte,F,ψ,sm,hψ0,ze]
    field_simp [hs0]; ring
   ·rcases mi.mp hp' with rfl | hhN
    ·
     let w:ℂ→ℂ:=fun s=>(x:ℂ)^(s+1)/(s*(s+1))
     have hfO:Df ℂ w 1:=
      ((dr _).cpow (di.add_const 1) (Oi (by simp [hx0]))).div
       (di.mul (di.add_const 1)) (by norm_num)
     have hw1:w 1=(x:ℂ)^2/2:=by
      dsimp only [w]; rw [show (1:ℂ)+1=(2:ℕ) by norm_num,Complex.cpow_natCast]; ring
     have hr5:Df ℂ (fun s=>de rm s/rm s) 1:=
      (da.deriv 1).div (da 1)
       (by simp [riemannZeta₁_one])
     refine ⟨de w 1-(de rm 1/rm 1)*w 1,?_⟩
     have h1:Te (fun s=>(w s-w 1)/(s-1)) (𝓝[≠] 1) (𝓝 (de w 1)):=
      (ak.mp hfO.hasDerivAt).congr fun s=>by simp [slope_def_field]
     have h2:Te (fun s=>(de rm s/rm s)*w s) (𝓝[≠] 1)
      (𝓝 ((de rm 1/rm 1)*w 1)):=
      (hr5.continuousAt.mul hfO.continuousAt).tendsto.mono_left nh
     refine (h1.sub h2).congr' ?_
     filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add,sh] with s hld hs
     have hs1:s-1≠0:=sb.mpr hs
     simp only [res,(by norm_num : (1 : ℂ)≠0),↓reduceIte,F] at*
     rw [show (-de ri s/ri s)*(x:ℂ)^(s+1)/(s*(s+1))=
      (-de ri s/ri s)*w s by dsimp only [w]; ring,
      neg_div,hld,←hw1]
     field_simp [hs1]
     ring
    ·
     have hJ:=((mF _).mp (mm.mp hhN).1).2
     have hre:=Qo hRH ((Qk p).mp hJ)
     have hp0:p≠0:=fun h=>by rw [h] at hre; norm_num at hre
     have hp1:p≠1:=fun h=>by rw [h] at hre; norm_num at hre
     have hny:p+1≠0:=fun h=>by have:=cn r7 h; simp [hre] at this; norm_num at this
     have hb7:an ri p=(Qa p:ℕ∞):=by
      have hcj:an ri p≠⊤:=fun hfn=>by
       have heq:Set.EqOn ri 0 ({1}ᶜ:Set ℂ):=
        ay.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
         (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected hp1
         (analyticOrderAt_eq_top.mp hfn)
       exact rZ (by norm_num : (1 : ℝ)≤(2 : ℂ).re) (heq (by norm_num))
      rw [Qak (by linarith) (by linarith),ENat.natCast_toNat hcj]
     obtain ⟨g,hdc,hgp,hbj⟩:=(ay p hp1).analyticOrderAt_eq_natCast.mp hb7
     let w:ℂ→ℂ:=fun s=>(x:ℂ)^(s+1)/(s*(s+1))
     have hfO:Df ℂ w p:=
      ((dr _).cpow (di.add_const 1) (Oi (by simp [hx0]))).div
       (di.mul (di.add_const 1)) (mn hp0 hny)
     have hlG:Df ℂ (fun s=>de g s/g s) p:=
      (hdc.deriv.differentiableAt).div hdc.differentiableAt hgp
     refine ⟨-(Qa p:ℂ)*de w p-(de g p/g p)*w p,?_⟩
     have h1:Te (fun s=>-(Qa p:ℂ)*((w s-w p)/(s-p))) (𝓝[≠] p)
      (𝓝 (-(Qa p:ℂ)*de w p)):=
      te.mul ((ak.mp hfO.hasDerivAt).congr fun s=>by simp [slope_def_field])
     have h2:Te (fun s=>(de g s/g s)*w s) (𝓝[≠] p)
      (𝓝 ((de g p/g p)*w p)):=
      (hlG.continuousAt.mul hfO.continuousAt).tendsto.mono_left nh
     refine (h1.sub h2).congr' ?_
     have hkE:∀ᶠ s in 𝓝 p,g s≠0:=hdc.continuousAt.eventually_ne hgp
     have hg8:∀ᶠ s in 𝓝 p,Df ℂ g s:=
      hdc.eventually_analyticAt.mono fun _ h=>h.differentiableAt
     have heE:∀ᶠ s in 𝓝 p,ri=ᶠ[𝓝 s] fun u=>(u-p)^Qa p*g u:=by
      have:=hbj.eventually_nhds
      filter_upwards [this] with s hs
      filter_upwards [hs] with u hu; simpa [sm] using hu
     filter_upwards [nh heE,nh hkE,
      nh hg8,sh] with s hsf hpU hlq hs
     have hsp:s-p≠0:=sb.mpr hs
     have hh7:de ri s/ri s=
      (Qa p:ℂ)/(s-p)+de g s/g s:=by
      rw [hsf.deriv_eq,hsf.self_of_nhds]
      dsimp only
      have hp4:Ha (fun u:ℂ=>(u-p)^Qa p)
       ((Qa p:ℂ)*(s-p)^(Qa p-1)) s:=by
       simpa using ((aa s).sub_const p).fun_pow (Qa p)
      have hpX:=hp4.fun_mul hlq.hasDerivAt
      rw [hpX.deriv]
      have haQ:1≤Qa p:=hJ
      have hgB:(s-p)^Qa p≠0:=pw _ hsp
      have hhr:(s-p)^Qa p=(s-p)^(Qa p-1)*(s-p):=by
       conv_lhs=>rw [←Nat.sub_add_cancel haQ,pow_succ]
      rw [hhr]
      have hbC:(s-p)^(Qa p-1)≠0:=pw _ hsp
      have h1:(Qa p:ℂ)*(s-p)^(Qa p-1)*g s/
       ((s-p)^(Qa p-1)*(s-p)*g s)=(Qa p:ℂ)/(s-p):=by
       rw [mul_div_mul_right _ _ hpU,mc (Qa p:ℂ),mul_div_mul_left _ _ hbC]
      have h2:(s-p)^(Qa p-1)*(s-p)*de g s/
       ((s-p)^(Qa p-1)*(s-p)*g s)=de g s/g s:=
       mul_div_mul_left _ _ (mn hbC hsp)
      rw [add_div,h1,h2]
     simp only [res,ie hp0,ie hp1,F]
     rw [show (-de ri s/ri s)*(x:ℂ)^(s+1)/(s*(s+1))=
      (-de ri s/ri s)*w s by dsimp only [w]; ring,
      show -(Qa p:ℂ)*(x:ℂ)^(p+1)/(p*(p+1))=-(Qa p:ℂ)*w p by dsimp only [w]; ring,
      neg_div,hh7]
     field_simp [hsp]
     ring
 have hhf:Te (fun k:ℕ=>
  (∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*I0))-
  (∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*I0))) aT (𝓝 0):=by
  rw [tz]
  refine s6 (a:=fun k:ℕ=>
   5*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2) ?_ ?_
  ·filter_upwards [ee 10] with k hk
   obtain ⟨hqe,hpg,_,hTb⟩:=hcB k hk
   have hbz:(0:ℝ)<(k:ℝ):=cp.mpr (by omega)
   have hd7:∀ ε:ℝ,(ε=1∨ε=-1)→
    ‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*I0)‖≤
     (5/2:ℝ)*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=fun ε hε=>by
    have hpt:∀ σ∈Set.uIoc (-1/2:ℝ) 2,
     ‖F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*I0)‖≤
      Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=fun σ hσ=>by
     rw [uo (by norm_num)] at hσ
     have hσIcc:σ∈I1 (-1/2:ℝ) 2:=⟨hσ.1.le,hσ.2⟩
     have hbN:‖F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*I0)‖=
      ‖F ((σ:ℂ)+((T k:ℝ):ℂ)*I0)‖:=by
      rcases hε with rfl | rfl
      ·simp
      ·have hc:(σ:ℂ)+(((-1)*T k:ℝ):ℂ)*I0=
        sa ℂ ((σ:ℂ)+((T k:ℝ):ℂ)*I0):=by simp
       have hbC:(σ:ℂ)+((T k:ℝ):ℂ)*I0≠1:=fun h=>by
        have:=cn Complex.im h; simp at this; linarith
       rw [hc,hnb _ hbC,Complex.norm_conj]
     rw [hbN]
     dsimp only [F]
     rw [nm,n0,n0,nc hx0]
     have hre:((σ:ℂ)+((T k:ℝ):ℂ)*I0+1).re=σ+1:=by simp
     rw [hre]
     have hqK:x^(σ+1)≤x^3:=by
      rw [←Real.rpow_ofNat]; exact rl hx (by linarith [hσIcc.2])
     have hd1:(k:ℝ)≤‖(σ:ℂ)+((T k:ℝ):ℂ)*I0‖:=by
      have:=ai ((σ:ℂ)+((T k:ℝ):ℂ)*I0)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,
       ab (by linarith : 0<T k)] at this
      linarith
     have hd2:(k:ℝ)≤‖(σ:ℂ)+((T k:ℝ):ℂ)*I0+1‖:=by
      have:=ai ((σ:ℂ)+((T k:ℝ):ℂ)*I0+1)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,Complex.one_im,
       ab (by linarith : 0<T k)] at this
      linarith
     have hah:(k:ℝ)^2≤‖(σ:ℂ)+((T k:ℝ):ℂ)*I0‖*
      ‖(σ:ℂ)+((T k:ℝ):ℂ)*I0+1‖:=by
      rw [sq]; exact m2 hd1 hd2 hbz.le (nn _)
     exact div_le_div₀ (by positivity) (m2 (hTb σ hσIcc) hqK (by positivity) (by positivity))
      (by positivity) hah
    have hni:=n5 hpt
    rw [show |(2:ℝ)-(-1/2)| =5/2 by norm_num] at hni
    exact hni.trans (le_of_eq (by ring))
   rw [nf (nn _)]
   have h1:=hd7 (-1) (Or.inr rfl)
   have h2:=hd7 1 (Oi rfl)
   simp only [neg_one_mul,om,og] at h1 h2
   calc ‖(∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*I0))-
         ∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*I0)‖
    ≤‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*I0)‖+
         ‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*I0)‖:=nb _ _
    _≤_:=add_le_add h1 h2
    _=5*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=by ring
  ·
   refine s6 (a:=fun k:ℕ=>(80*Ch*x^3)*((k:ℝ)^(-(1:ℝ)))) ?_ ?_
   ·filter_upwards [ee 12] with k hk
    have hv4:(12:ℝ)≤(k:ℝ):=by exact_mod_cast hk
    have hav:lg ((k:ℝ)+12)≤4*(k:ℝ)^(1/2:ℝ):=by
     have h1:lg ((k:ℝ)+12)≤lg (2*(k:ℝ)):=
      ll (by linarith) (by linarith)
     have h2:lg (2*(k:ℝ))=lg 2+2*lg ((k:ℝ)^(1/2:ℝ)):=by
      rw [l5 (by norm_num) (by linarith),l6 (by linarith)]; ring
     have h3:=lu (rf (by linarith : (0 : ℝ)<(k : ℝ)) (1/2))
     have haA:lg 2≤1:=by
      rw [l8 (by norm_num)]; linarith [en]
     linarith [rp (by linarith : (0 : ℝ)≤(k : ℝ)) (1/2)]
    have hud:(lg ((k:ℝ)+12))^2≤16*(k:ℝ):=by
     have h1:(lg ((k:ℝ)+12))^2≤(4*(k:ℝ)^(1/2:ℝ))^2:=
      sq_le_sq' (by linarith [ln (by linarith : (1 : ℝ)≤(k : ℝ)+12)]) hav
     refine h1.trans (le_of_eq ?_)
     rw [mul_pow,show ((k:ℝ)^(1/2:ℝ))^2=(k:ℝ) by
      rw [←rt,←ru (by linarith)]; norm_num]
     norm_num
    rw [nf (by positivity)]
    calc 5*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2≤5*Ch*(16*(k:ℝ))*x^3/(k:ℝ)^2:=by gcongr
     _=(80*Ch*x^3)*((k:ℝ)^(-(1:ℝ))):=by
          rw [Real.rpow_neg_one]; field_simp [(by linarith : (k : ℝ)≠0)]; ring
   ·have hay:Te (fun k:ℕ=>((k:ℝ))^(-(1:ℝ))) aT (𝓝 0):=
     (tp zero_lt_one).comp tn
    simpa using (te (x:=80*Ch*x^3)).mul hay
 have hcx:Te T aT aT:=
  tendsto_atTop_mono' aT (by filter_upwards [ee 10] with k hk; exact (hcB k hk).1)
   tn
 have hoP:Ie (fun t:ℝ=>F ((2:ℂ)+(t:ℂ)*I0)):=by
  have haq:Cn (fun t:ℝ=>F ((2:ℂ)+(t:ℂ)*I0)):=by
   have ha6:Di ℂ ri {s:ℂ | 1<s.re}:=
    fun s hs=>(dA (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
   have hcd:Cn (fun t:ℝ=>de ri ((2:ℂ)+(t:ℂ)*I0)):=
    (ha6.deriv (iO ct cr)).continuousOn.comp_continuous
     (by fun_prop) (fun t=>by simp)
   have hcz:Cn (fun t:ℝ=>ri ((2:ℂ)+(t:ℂ)*I0)):=
    ha6.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp)
   refine ((hcd.neg.div hcz fun t=>rZ (by simp)).mul
    (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))).div (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=cn r7 h1; simp at this
   ·have:=cn r7 h2; simp at this; norm_num at this
  have hhI:Ie (fun t:ℝ=>(1:ℝ)/(4+t^2)):=
   (QZ (by norm_num : (0 : ℝ)<2)).1.congr (Fi fun t=>by norm_num)
  refine (hhI.const_mul (6*x^3)).mono'
   haq.aestronglyMeasurable (Fi fun t=>?_)
  dsimp only [F]
  rw [nm,n0,n0,nc hx0]
  have hre:((2:ℂ)+(t:ℂ)*I0+1).re=3:=by simp; norm_num
  rw [hre,Real.rpow_ofNat,mul_one_div]
  have h1:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have h2:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0+1‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have hah:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0‖*‖(2:ℂ)+(t:ℂ)*I0+1‖:=
   (sq_le_sq₀ (by positivity) (by positivity)).mp (by rw [sq,mul_pow]; exact m2 h1 h2 (by positivity) (sq_nonneg _))
  exact div_le_div₀ (by positivity) (ml
   (Qai (by simp; norm_num)) (by positivity)) (by positivity) hah
 have hg3:Ie (fun t:ℝ=>F (-1/2+(t:ℂ)*I0)):=by
  have has:=Qas.1.const_mul (s0 x)
  have haq:Cn (fun t:ℝ=>F (-1/2+(t:ℂ)*I0)):=by
   have ha6:Di ℂ ri {s:ℂ | s.re<0}:=
    fun s hs=>(dA (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
   have haO:∀ t:ℝ,ri (-1/2+(t:ℂ)*I0)≠0:=fun t h=>by
    have hs0:-1/2+(t:ℂ)*I0≠0:=fun h0=>by have:=cn r7 h0; simp at this
    have hs1:-1/2+(t:ℂ)*I0≠1:=fun h1=>by have:=cn r7 h1; simp at this; norm_num at this
    have hGs:∀ m:ℕ,(-1/2+(t:ℂ)*I0)/2≠-(m:ℂ):=fun m hm=>by
     have hre:=cn r7 hm
     have:((-1/2+(t:ℂ)*I0)/2).re=-1/4:=by simp; ring
     rw [this,n1,n3] at hre
     have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
     rw [hm0,cz] at hre; norm_num at hre
    have hGR:Ga (-1/2+(t:ℂ)*I0)≠0:=by
     rw [Gd]
     exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
      (Complex.Gamma_ne_zero hGs)
    have hxi:=Qu hs0 hs1 hGR
    rw [h,mul_zero] at hxi; exact QR (by simp; norm_num) hxi
   have hcd:Cn (fun t:ℝ=>de ri (-1/2+(t:ℂ)*I0)):=
    (ha6.deriv (iO cr ct)).continuousOn.comp_continuous
     (by fun_prop) (fun t=>by simp; norm_num)
   have hcz:Cn (fun t:ℝ=>ri (-1/2+(t:ℂ)*I0)):=
    ha6.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp; norm_num)
   refine ((hcd.neg.div hcz haO).mul
    (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))).div (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=cn r7 h1; simp at this
   ·have:=cn r7 h2; simp at this; norm_num at this
  refine has.mono' haq.aestronglyMeasurable (Fi fun t=>?_)
  dsimp only [F]
  rw [nm,n0,nc hx0]
  have hre:(-1/2+(t:ℂ)*I0+1).re=1/2:=by simp; norm_num
  have haN:‖(-1/2+(t:ℂ)*I0)*(-1/2+(t:ℂ)*I0+1)‖=t^2+1/4:=by
   have hp:(-1/2+(t:ℂ)*I0)*(-1/2+(t:ℂ)*I0+1)=-(((t^2+1/4:ℝ):ℂ)):=by
    push_cast; linear_combination t^2*Complex.I_sq
   rw [hp,norm_neg,na,nr,ab (by positivity)]
  rw [hre,←sw,haN]
  calc ‖-de ri (-1/2+(t:ℂ)*I0)/ri (-1/2+(t:ℂ)*I0)‖*
        s0 x/(t^2+1/4)
   ≤(lg (|t| /2+2)+19)*s0 x/(t^2+1/4):=by
        gcongr; exact Qaw t
   _=s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=by ring
 have hnh:Te (fun k:ℕ=>∫ t:ℝ in (-(T k))..(T k),F ((2:ℂ)+(t:ℂ)*I0))
  aT (𝓝 (∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*I0))):=
  intervalIntegral_tendsto_integral hoP (tendsto_neg_atTop_atBot.comp hcx) hcx
 have hmx:Te (fun k:ℕ=>∫ t:ℝ in (-(T k))..(T k),F (-1/2+(t:ℂ)*I0))
  aT (𝓝 (∫ t:ℝ,F (-1/2+(t:ℂ)*I0))):=
  intervalIntegral_tendsto_integral hg3 (tendsto_neg_atTop_atBot.comp hcx) hcx
 have hdm:Te (fun k:ℕ=>Qr F (-1/2) 2 (-(T k)) (T k)) aT
  (𝓝 (I0*(∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*I0))-
   I0*(∫ t:ℝ,F (-1/2+(t:ℂ)*I0)))):=by
  have h1:=(hhf.add ((te (x:=I0)).mul hnh)).sub
   ((te (x:=I0)).mul hmx)
  simpa [Qr] using h1
 have hhc:Te (fun k:ℕ=>
  ∑ ρ∈(Qc 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k),
   (Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))
  aT (𝓝 (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))):=by
  rw [ta]
  intro ε hε
  obtain ⟨S,hS⟩:=(ta.mp hgW.hasSum) ε hε
  let S':=S.filter (fun ρ=>0<Qa ρ)
  obtain ⟨K,hK⟩:∃ K:ℕ,10≤K∧∀ ρ∈S', |ρ.im| <(K:ℝ):=by
   by_cases hne:S'.Nonempty
   ·obtain ⟨M,hM⟩:=exists_nat_gt (S'.sup' hne fun ρ=> |ρ.im|)
    exact ⟨max 10 M,le_max_left _ _,fun ρ hρ=>
     (Finset.le_sup' (f:=fun ρ=> |ρ.im|) hρ).trans_lt
      (hM.trans_le (by exact_mod_cast le_max_right 10 M))⟩
   ·rw [np] at hne; exact ⟨10,le_rfl,by simp [hne]⟩
  refine ⟨K,fun k hk=>?_⟩
  have hsD:10≤k:=hK.1.trans hk
  let Zk:=(Qc 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k)
  have hel:∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))=
   ∑ ρ∈Zk∪S,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
   refine s5 Finset.subset_union_left fun ρ hρU hρnot=>?_
   rcases Finset.mem_union.mp hρU with hZ | hrG
   ·exact absurd hZ hρnot
   ·by_cases hm:Qa ρ=0
    ·simp [hm]
    ·exfalso; apply hρnot
     have hJ:0<Qa ρ:=po hm
     have hre:=Qo hRH ((Qk ρ).mp hJ)
     have him: |ρ.im| <T k:=
      (hK.2 ρ (mm.mpr ⟨hrG,hJ⟩)).trans_le
       ((Nat.cast_le.mpr hk).trans (hcB k hsD).1)
     have hhn:ρ∈cd (0:ℂ) (T k+2):=by
      rw [md,ds]
      have:=n4 ρ
      rw [hre,ab (by norm_num : (0 : ℝ)<1/2)] at this; linarith
     exact mm.mpr ⟨(mF _).mpr ⟨hhn,hJ⟩,him⟩
  rw [hel]
  exact hS (Zk∪S) Finset.subset_union_right
 have hbV:Te (fun k:ℕ=>Qr F (-1/2) 2 (-(T k)) (T k)) aT
  (𝓝 (2*p0*I0*
   ((x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
    ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))))):=
  (te.mul (te.sub hhc)).congr'
   (by filter_upwards [ee 10] with k hk; exact (hnk k hk).symm)
 have hmo:=td hdm hbV
 have hkq:(2*p0*I0:ℂ)≠0:=
  mn (mn two_ne_zero (oR.mpr ps.ne')) Complex.I_ne_zero
 have hpi:(2*p0:ℂ)≠0:=mn two_ne_zero (oR.mpr ps.ne')
 have hmL:=QcN hx
 have hF2:(1/(2*p0:ℂ))*∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*I0)=(Qp x:ℂ):=by
  rw [hmL]; congr 1; refine integral_congr_ae (Fi fun t=>?_)
  dsimp only [F]; congr 1
  ·congr 1; congr 1; ring
  ·ring
 have hFm:(1/(2*p0:ℂ))*∫ t:ℝ,F (-1/2+(t:ℂ)*I0)=Qs x:=by
  unfold Qs; congr 1; refine integral_congr_ae (Fi fun t=>?_)
  dsimp only [F]; congr 1
  ·congr 1; congr 1; ring
  ·ring
 have hdi:∀ A B:ℂ,(1/(2*p0:ℂ))*A-(1/(2*p0:ℂ))*B=
  (I0*A-I0*B)/(2*p0*I0):=fun A B=>by
  field_simp [hpi,Complex.I_ne_zero]
 have hdiv:(Qp x:ℂ)-Qs x=
  (x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
   ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
  rw [←hF2,←hFm,hdi,hmo,m7 _ hkq]
 linear_combination hdiv
theorem Qbo (hRH:Ri):
 ∀ x:ℝ,3000≤x→
  |Qp x-x^2/2+lg (2*p0)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2):=by
 intro x hx
 have hx1:1≤x:=by linarith
 have hx0:0<x:=by linarith
 have haC:=Qa2 hRH hx1
 have haj:((Qp x-x^2/2+lg (2*p0)*x:ℝ):ℂ)=
  -(∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+Qs x:=by
  have hag:l3 (2*p0)=((lg (2*p0):ℝ):ℂ):=by
   rw [←oN,←ou,←oo (by positivity)]
  rw [hag] at haC
  push_cast
  linear_combination haC
 have hbN: |Qp x-x^2/2+lg (2*p0)*x| =
  ‖-(∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+Qs x‖:=by
  rw [←haj,na,nr]
 rw [hbN]
 have hiz:‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤
  (49/1000:ℝ)*x^((3:ℝ)/2):=by
  have haz:∀ ρ:ℂ,
   ‖(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤
    x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=fun ρ=>by
   by_cases hm:Qa ρ=0
   ·simp [hm]
   ·have hre:=Qo hRH ((Qk ρ).mp (po hm))
    have hge:‖ρ‖≤‖ρ+1‖:=(sq_le_sq₀ (nn _) (nn _)).mp (by
     rw [←nS,←nS,nq,
      nq]; simp [hre]; nlinarith)
    have hρ_pos:0<‖ρ‖:=norm_pos_iff.mpr fun h=>by rw [h] at hre; norm_num at hre
    rw [nm,n0,n0,nC,nc hx0,
     show (ρ+1).re=(3:ℝ)/2 by simp [hre]; norm_num]
    calc (Qa ρ:ℝ)*x^((3:ℝ)/2)/(‖ρ‖*‖ρ+1‖)≤(Qa ρ:ℝ)*x^((3:ℝ)/2)/(‖ρ‖*‖ρ‖):=by gcongr
     _=x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=by rw [sq]; ring
  have has:=Qy.mul_left (x^((3:ℝ)/2))
  have hns:=has.of_nonneg_of_le (fun _=>nn _) haz
  calc ‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤∑' ρ:ℂ,x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=
        (nt hns).trans (ts haz hns has)
   _=x^((3:ℝ)/2)*∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2:=tsum_mul_left
   _≤x^((3:ℝ)/2)*(49/1000:ℝ):=by
        gcongr; exact (Qav hRH).le
   _=(49/1000:ℝ)*x^((3:ℝ)/2):=by ring
 have hnt:‖Qs x‖≤(22/3000:ℝ)*x^((3:ℝ)/2):=by
  refine (Qa4 hx1).trans ?_
  have hpow:x^((3:ℝ)/2)=x*s0 x:=by
   rw [show ((3:ℝ)/2)=1+1/2 by norm_num,ro hx0,r8,
    ←sw]
  rw [hpow]
  nlinarith [Real.sqrt_nonneg x]
 exact (nd _ _).trans (by rw [norm_neg]; linarith [rp hx0.le ((3:ℝ)/2)])
lemma Qz:Monotone Qb:=by
 intro a b hab
 unfold Qb
 exact sf (Ib (fo hab))
  fun _ _ _=>vo
lemma Qam (x:ℝ):0≤Qb x:=
 Finset.sum_nonneg fun _ _=>vo
lemma QaG (a b:ℝ):
 Qp b-Qp a=∫ u:ℝ in a..b,Qb u:=by
 unfold Qp
 have h:=ij
  (a:=(0:ℝ)) (b:=a) (c:=b)
  (Qz.intervalIntegrable (μ:=Me)) (Qz.intervalIntegrable (μ:=Me))
 linarith
end OMA.RobinHadamard


namespace OMA.HalfDisk273412

open Complex Filter Topology

/-- Auxiliary Mobius map `z(w) = -I * (w + I) / (w - I)` sending the open right half-disk
`{Re w > 0, ‖w‖ < 1}` to the open first quadrant `{Re z > 0, Im z > 0}`, the diameter `I * y`
(`|y| < 1`) to the positive imaginary axis (`arg = π / 2`), and the open semicircle
(`‖w‖ = 1, Re w > 0`) to the positive real axis (`arg = 0`). -/
noncomputable def mobiusZ (w : ℂ) : ℂ :=
  -Complex.I * (w + Complex.I) / (w - Complex.I)

private lemma mobiusZ_re_im (w : ℂ) (hw : w ≠ Complex.I) :
    (mobiusZ w).re = (2 * w.re) / Complex.normSq (w - Complex.I) ∧
    (mobiusZ w).im = (1 - Complex.normSq w) / Complex.normSq (w - Complex.I) := by
  have hd : Complex.normSq (w - Complex.I) ≠ 0 := by
    rwa [ne_eq, Complex.normSq_eq_zero, sub_eq_zero]
  have h1 : mobiusZ w = (-Complex.I * (w + Complex.I) * starRingEnd ℂ (w - Complex.I)) /
      (Complex.normSq (w - Complex.I) : ℂ) := by
    unfold mobiusZ
    rw [div_eq_div_iff (sub_ne_zero.mpr hw) (Complex.ofReal_ne_zero.mpr hd)]
    have hconj : starRingEnd ℂ (w - Complex.I) * (w - Complex.I) = (Complex.normSq (w - Complex.I) : ℂ) := by
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    linear_combination -(-Complex.I * (w + Complex.I)) * hconj
  rw [h1]
  constructor
  · rw [Complex.div_ofReal_re]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · rw [Complex.div_ofReal_im]
    congr 1
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring

private lemma mobiusZ_mem_slitPlane {w : ℂ} (hre : 0 ≤ w.re) (hnorm : ‖w‖ ≤ 1)
    (h1 : w ≠ Complex.I) (h2 : w ≠ -Complex.I) :
    mobiusZ w ∈ Complex.slitPlane := by
  have hns : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hd : 0 < Complex.normSq (w - Complex.I) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr h1)
  obtain ⟨hre_z, him_z⟩ := mobiusZ_re_im w h1
  by_cases hre0 : 0 < w.re
  · left; rw [hre_z]; positivity
  · have hwre : w.re = 0 := le_antisymm (not_lt.mp hre0) hre
    have hlt : Complex.normSq w < 1 := by
      refine lt_of_le_of_ne hns ?_
      intro heq
      rw [Complex.normSq_apply, hwre] at heq
      have him2 : w.im ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp him2 with him1 | himm1
      · exact h1 (Complex.ext (by simp [hwre]) (by simp [him1]))
      · exact h2 (Complex.ext (by simp [hwre]) (by simp [himm1]))
    right; rw [him_z]; exact ne_of_gt (div_pos (by linarith) hd)

private lemma arg_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) : z.arg < Real.pi / 2 := by
  by_contra h
  push Not at h
  have hcos_pos : 0 < Real.cos z.arg := by
    rw [Complex.cos_arg (by intro h0; rw [h0] at hz; simp at hz)]
    exact div_pos hz (norm_pos_iff.mpr (by intro h0; rw [h0] at hz; simp at hz))
  have hcos_nonpos : Real.cos z.arg ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le h ((Complex.arg_le_pi z).trans (by linarith [Real.pi_pos]))
  linarith

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  have hnn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz.le
  refine lt_of_le_of_ne hnn ?_
  intro h0
  have hsin := Complex.sin_arg z
  rw [← h0, Real.sin_zero] at hsin
  have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro h; rw [h] at hz; simp at hz)
  have : z.im = 0 := by
    have := (div_eq_zero_iff.mp hsin.symm).resolve_right hne
    exact this
  linarith

private lemma mobiusZ_arg_bounds {w : ℂ} (hre : 0 ≤ w.re) (hnorm : ‖w‖ ≤ 1)
    (h1 : w ≠ Complex.I) (h2 : w ≠ -Complex.I) :
    0 ≤ (mobiusZ w).arg ∧ (mobiusZ w).arg ≤ Real.pi / 2 := by
  have hns : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hd : 0 < Complex.normSq (w - Complex.I) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr h1)
  obtain ⟨hre_z, him_z⟩ := mobiusZ_re_im w h1
  have hzre : 0 ≤ (mobiusZ w).re := by rw [hre_z]; positivity
  have hzim : 0 ≤ (mobiusZ w).im := by rw [him_z]; exact div_nonneg (by linarith) hd.le
  constructor
  · exact Complex.arg_nonneg_iff.mpr hzim
  · by_cases hre0 : 0 < (mobiusZ w).re
    · exact (arg_lt_pi_div_two_of_re_pos hre0).le
    · have hzre0 : (mobiusZ w).re = 0 := le_antisymm (not_lt.mp hre0) hzre
      have hzim_pos : 0 < (mobiusZ w).im := by
        have hsp := mobiusZ_mem_slitPlane hre hnorm h1 h2
        rcases hsp with h | h
        · linarith
        · exact lt_of_le_of_ne hzim (Ne.symm h)
      rw [(Complex.arg_eq_pi_div_two_iff).mpr ⟨hzre0, hzim_pos⟩]

private lemma mobiusZ_arg_diameter {w : ℂ} (hwre : w.re = 0) (hnorm : ‖w‖ ≤ 1)
    (h1 : w ≠ Complex.I) (h2 : w ≠ -Complex.I) :
    (mobiusZ w).arg = Real.pi / 2 := by
  have hsp := mobiusZ_mem_slitPlane hwre.ge hnorm h1 h2
  obtain ⟨hre_z, him_z⟩ := mobiusZ_re_im w h1
  have hzre0 : (mobiusZ w).re = 0 := by rw [hre_z, hwre]; simp
  have hd : 0 < Complex.normSq (w - Complex.I) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr h1)
  have hns : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hzim : 0 ≤ (mobiusZ w).im := by rw [him_z]; exact div_nonneg (by linarith) hd.le
  have hzim_pos : 0 < (mobiusZ w).im := by
    rcases hsp with h | h
    · linarith
    · exact lt_of_le_of_ne hzim (Ne.symm h)
  exact Complex.arg_eq_pi_div_two_iff.mpr ⟨hzre0, hzim_pos⟩

private lemma mobiusZ_arg_arc {w : ℂ} (hre : 0 ≤ w.re) (hnorm : ‖w‖ = 1)
    (h1 : w ≠ Complex.I) (h2 : w ≠ -Complex.I) :
    (mobiusZ w).arg = 0 := by
  have hsp := mobiusZ_mem_slitPlane hre hnorm.le h1 h2
  obtain ⟨hre_z, him_z⟩ := mobiusZ_re_im w h1
  have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hzim0 : (mobiusZ w).im = 0 := by rw [him_z, hns]; simp
  have hzre_pos : 0 < (mobiusZ w).re := by
    rcases hsp with h | h
    · exact h
    · exact False.elim (h hzim0)
  have heq : mobiusZ w = ((mobiusZ w).re : ℂ) := Complex.ext rfl (by simp [hzim0])
  rw [heq]
  exact Complex.arg_ofReal_of_nonneg hzre_pos.le

private lemma mobiusZ_half : mobiusZ (1 / 2 : ℂ) = (4 / 5 : ℝ) + (3 / 5 : ℝ) * Complex.I := by
  unfold mobiusZ
  apply Complex.ext
  · norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]

/-- The harmonic-measure exponent `ω₀ = (2 / π) * arg(mobiusZ (1/2)) = (2 / π) * arctan(3/4)`. -/
noncomputable def omega0 : ℝ :=
  (2 / Real.pi) * (mobiusZ (1 / 2 : ℂ)).arg

lemma omega0_pos : 0 < omega0 := by
  unfold omega0
  have hz := mobiusZ_half
  have him : 0 < (mobiusZ (1 / 2 : ℂ)).im := by rw [hz]; norm_num
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) (arg_pos_of_im_pos him)

lemma omega0_lt_one : omega0 < 1 := by
  unfold omega0
  have hz := mobiusZ_half
  have hre : 0 < (mobiusZ (1 / 2 : ℂ)).re := by rw [hz]; norm_num
  have harg : (mobiusZ (1 / 2 : ℂ)).arg < Real.pi / 2 := arg_lt_pi_div_two_of_re_pos hre
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (2 / Real.pi) * (mobiusZ (1 / 2 : ℂ)).arg < (2 / Real.pi) * (Real.pi / 2) :=
    mul_lt_mul_of_pos_left harg (div_pos (by norm_num) hpi)
  have h2 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi.ne']
  linarith

private lemma half_disk_cut_bound {f : ℂ → ℂ} {M₁ M₂ ε : ℝ}
    (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ 1})
    (h_diam : ∀ w : ℂ, w.re = 0 → ‖w‖ ≤ 1 → ‖f w‖ ≤ M₁)
    (h_all : ∀ w : ℂ, 0 ≤ w.re → ‖w‖ ≤ 1 → ‖f w‖ ≤ M₂) :
    ‖f (1 / 2 : ℂ)‖ * (M₂ / M₁) ^ omega0 / M₂ *
      (‖(1 + Complex.I * (1 / 2 : ℂ)) / 2‖ * ‖(1 - Complex.I * (1 / 2 : ℂ)) / 2‖) ^ ε ≤ 1 := by
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hM₁₂
  set A : ℝ := Real.log (M₂ / M₁)
  have hA_nn : 0 ≤ A := Real.log_nonneg ((one_le_div hM₁).mpr hM₁₂)
  -- Pick η ∈ (0, 1/4) so that (η / 2)^ε * (M₂ / M₁) ≤ 1
  set η : ℝ := min (1 / 4) (2 * (M₁ / M₂) ^ (1 / ε))
  have hη_pos : 0 < η := lt_min (by norm_num) (mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hM₁ hM₂) _))
  have hη_le4 : η ≤ 1 / 4 := min_le_left _ _
  have hη_rpow : (η / 2) ^ ε * (M₂ / M₁) ≤ 1 := by
    have h1 : η / 2 ≤ (M₁ / M₂) ^ (1 / ε) := by
      have := min_le_right (1 / 4) (2 * (M₁ / M₂) ^ (1 / ε))
      linarith
    have h2 : (η / 2) ^ ε ≤ ((M₁ / M₂) ^ (1 / ε)) ^ ε :=
      Real.rpow_le_rpow (by positivity) h1 hε.le
    rw [← Real.rpow_mul (div_pos hM₁ hM₂).le, one_div_mul_cancel hε.ne', Real.rpow_one] at h2
    calc (η / 2) ^ ε * (M₂ / M₁) ≤ (M₁ / M₂) * (M₂ / M₁) :=
          mul_le_mul_of_nonneg_right h2 (div_pos hM₂ hM₁).le
      _ = 1 := by field_simp [hM₁.ne', hM₂.ne']
  -- Open domain U = {w | 0 < w.re ∧ ‖w‖ < 1 ∧ η < ‖w - I‖ ∧ η < ‖w + I‖}
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ ‖w‖ < 1 ∧ η < ‖w - Complex.I‖ ∧ η < ‖w + Complex.I‖}
  have hU_bdd : Bornology.IsBounded U :=
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun w hw => by
      simpa [Metric.mem_ball, dist_zero_right] using hw.2.1
  let K : Set ℂ := {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ 1 ∧ η ≤ ‖w - Complex.I‖ ∧ η ≤ ‖w + Complex.I‖}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {w : ℂ | 0 ≤ w.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {w : ℂ | ‖w‖ ≤ 1} := isClosed_le continuous_norm continuous_const
    have h3 : IsClosed {w : ℂ | η ≤ ‖w - Complex.I‖} :=
      isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    have h4 : IsClosed {w : ℂ | η ≤ ‖w + Complex.I‖} :=
      isClosed_le continuous_const (continuous_norm.comp (continuous_id.add continuous_const))
    exact h1.inter (h2.inter (h3.inter h4))
  have hcl_sub : closure U ⊆ K :=
    closure_minimal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩) hK_closed
  -- Auxiliary holomorphic function G
  let G : ℂ → ℂ := fun w =>
    f w * Complex.exp (-(2 * Complex.I / (Real.pi : ℂ)) * (A : ℂ) * Complex.log (mobiusZ w)) / (M₂ : ℂ) *
      Complex.exp ((ε : ℂ) * (Complex.log ((1 + Complex.I * w) / 2) + Complex.log ((1 - Complex.I * w) / 2)))
  have hK_slit1 : ∀ w ∈ K, (1 + Complex.I * w) / 2 ∈ Complex.slitPlane := by
    intro w hw
    by_cases him : w.im < 1
    · left
      have : ((1 + Complex.I * w) / 2).re = (1 - w.im) / 2 := by
        simp [Complex.mul_re]; ring
      rw [this]; linarith
    · exfalso
      have hw1 : w.im ≤ 1 := (Complex.im_le_norm w).trans hw.2.1
      have him1 : w.im = 1 := le_antisymm hw1 (not_lt.mp him)
      have hre0 : w.re = 0 := by
        have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
          have := Complex.normSq_eq_norm_sq w
          rw [Complex.normSq_apply] at this
          nlinarith [hw.2.1, norm_nonneg w]
        nlinarith [sq_nonneg w.re]
      have hweq : w = Complex.I := Complex.ext (by simp [hre0]) (by simp [him1])
      have := hw.2.2.1
      rw [hweq, sub_self, norm_zero] at this
      linarith
  have hK_slit2 : ∀ w ∈ K, (1 - Complex.I * w) / 2 ∈ Complex.slitPlane := by
    intro w hw
    by_cases him : -1 < w.im
    · left
      have : ((1 - Complex.I * w) / 2).re = (1 + w.im) / 2 := by
        simp [Complex.mul_re]
      rw [this]; linarith
    · exfalso
      have hw1 : -1 ≤ w.im := by linarith [neg_abs_le w.im, Complex.abs_im_le_norm w, hw.2.1]
      have him1 : w.im = -1 := le_antisymm (not_lt.mp him) hw1
      have hre0 : w.re = 0 := by
        have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
          have := Complex.normSq_eq_norm_sq w
          rw [Complex.normSq_apply] at this
          nlinarith [hw.2.1, norm_nonneg w]
        nlinarith [sq_nonneg w.re]
      have hweq : w = -Complex.I := Complex.ext (by simp [hre0]) (by simp [him1])
      have := hw.2.2.2
      rw [hweq, neg_add_cancel, norm_zero] at this
      linarith
  have hK_neI : ∀ w ∈ K, w ≠ Complex.I := fun w hw h => by
    have := hw.2.2.1; rw [h, sub_self, norm_zero] at this; linarith
  have hK_nenegI : ∀ w ∈ K, w ≠ -Complex.I := fun w hw h => by
    have := hw.2.2.2; rw [h, neg_add_cancel, norm_zero] at this; linarith
  have hG_diff_K : DifferentiableOn ℂ G K := by
    intro w hw
    have hf_w : DifferentiableWithinAt ℂ f K w :=
      (hf w ⟨hw.1, hw.2.1⟩).mono fun u hu => ⟨hu.1, hu.2.1⟩
    have hm_diff : DifferentiableAt ℂ mobiusZ w := by
      unfold mobiusZ
      exact (differentiableAt_const (-Complex.I) |>.mul (differentiableAt_id.add (differentiableAt_const _))).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr (hK_neI w hw))
    have hlogm : DifferentiableAt ℂ (fun u => Complex.log (mobiusZ u)) w :=
      (Complex.hasDerivAt_log (mobiusZ_mem_slitPlane hw.1 hw.2.1 (hK_neI w hw) (hK_nenegI w hw))).differentiableAt.comp w hm_diff
    have h1_diff : DifferentiableAt ℂ (fun u => (1 + Complex.I * u) / 2) w :=
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).div_const _
    have h2_diff : DifferentiableAt ℂ (fun u => (1 - Complex.I * u) / 2) w :=
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).div_const _
    have hlog1 : DifferentiableAt ℂ (fun u => Complex.log ((1 + Complex.I * u) / 2)) w := by
      change DifferentiableAt ℂ (Complex.log ∘ fun u => (1 + Complex.I * u) / 2) w
      exact (Complex.hasDerivAt_log (hK_slit1 w hw)).differentiableAt.comp w h1_diff
    have hlog2 : DifferentiableAt ℂ (fun u => Complex.log ((1 - Complex.I * u) / 2)) w := by
      change DifferentiableAt ℂ (Complex.log ∘ fun u => (1 - Complex.I * u) / 2) w
      exact (Complex.hasDerivAt_log (hK_slit2 w hw)).differentiableAt.comp w h2_diff
    have hexp1 : DifferentiableAt ℂ
        (fun u => Complex.exp (-(2 * Complex.I / (Real.pi : ℂ)) * (A : ℂ) * Complex.log (mobiusZ u))) w :=
      (((differentiableAt_const _).mul hlogm)).cexp
    have hexp2 : DifferentiableAt ℂ
        (fun u => Complex.exp ((ε : ℂ) * (Complex.log ((1 + Complex.I * u) / 2) + Complex.log ((1 - Complex.I * u) / 2)))) w :=
      ((differentiableAt_const _).mul (hlog1.add hlog2)).cexp
    exact ((hf_w.mul hexp1.differentiableWithinAt).div_const _).mul hexp2.differentiableWithinAt
  have hG_dc : DiffContOnCl ℂ G U := by
    refine ⟨?_, ?_⟩
    · exact hG_diff_K.mono fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
    · exact hG_diff_K.continuousOn.mono hcl_sub
  -- Exact norm formula for G on K
  have hG_norm : ∀ w ∈ K,
      ‖G w‖ = ‖f w‖ * Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg) / M₂ *
        (‖(1 + Complex.I * w) / 2‖ * ‖(1 - Complex.I * w) / 2‖) ^ ε := by
    intro w hw
    have h1ne : (1 + Complex.I * w) / 2 ≠ 0 := Complex.slitPlane_ne_zero (hK_slit1 w hw)
    have h2ne : (1 - Complex.I * w) / 2 ≠ 0 := Complex.slitPlane_ne_zero (hK_slit2 w hw)
    have hre1 : (-(2 * Complex.I / (Real.pi : ℂ)) * (A : ℂ) * Complex.log (mobiusZ w)).re =
        (2 / Real.pi) * A * (mobiusZ w).arg := by
      have h1 : -(2 * Complex.I / (Real.pi : ℂ)) * (A : ℂ) =
          Complex.I * (((-(2 / Real.pi * A) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [h1, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul, Complex.log_im]
      ring
    have hre2 : ((ε : ℂ) * (Complex.log ((1 + Complex.I * w) / 2) + Complex.log ((1 - Complex.I * w) / 2))).re =
        ε * Real.log (‖(1 + Complex.I * w) / 2‖ * ‖(1 - Complex.I * w) / 2‖) := by
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.log_re, Complex.log_re,
        ← Real.log_mul (norm_pos_iff.mpr h1ne).ne' (norm_pos_iff.mpr h2ne).ne']
    have hrpow : Real.exp (ε * Real.log (‖(1 + Complex.I * w) / 2‖ * ‖(1 - Complex.I * w) / 2‖)) =
        (‖(1 + Complex.I * w) / 2‖ * ‖(1 - Complex.I * w) / 2‖) ^ ε := by
      rw [Real.rpow_def_of_pos (mul_pos (norm_pos_iff.mpr h1ne) (norm_pos_iff.mpr h2ne)), mul_comm]
    dsimp only [G]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_exp, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg hM₂.le, hre1, hre2, hrpow]
  -- Factor norm ≤ 1 on K
  have hfac_le1 : ∀ w ∈ K, ‖(1 + Complex.I * w) / 2‖ ≤ 1 ∧ ‖(1 - Complex.I * w) / 2‖ ≤ 1 := by
    intro w hw
    constructor
    · rw [norm_div, Complex.norm_ofNat]
      have : ‖1 + Complex.I * w‖ ≤ 2 :=
        (norm_add_le _ _).trans (by rw [norm_one, norm_mul, Complex.norm_I, one_mul]; linarith [hw.2.1])
      linarith
    · rw [norm_div, Complex.norm_ofNat]
      have : ‖1 - Complex.I * w‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one, norm_mul, Complex.norm_I, one_mul]; linarith [hw.2.1])
      linarith
  -- Frontier bound ‖G w‖ ≤ 1
  have hfront : ∀ w ∈ frontier U, ‖G w‖ ≤ 1 := by
    intro w hw
    have hwK : w ∈ K := hcl_sub hw.1
    have hnotU : w ∉ U := by
      have h1 : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2 : IsOpen {w : ℂ | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
      have h3 : IsOpen {w : ℂ | η < ‖w - Complex.I‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have h4 : IsOpen {w : ℂ | η < ‖w + Complex.I‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const))
      have hUopen : IsOpen U := h1.inter (h2.inter (h3.inter h4))
      intro hmem
      exact hw.2 (hUopen.interior_eq.symm ▸ hmem)
    rw [hG_norm w hwK]
    obtain ⟨hf1, hf2⟩ := hfac_le1 w hwK
    have hprod_le1 : (‖(1 + Complex.I * w) / 2‖ * ‖(1 - Complex.I * w) / 2‖) ^ ε ≤ 1 :=
      Real.rpow_le_one (by positivity) (mul_le_one₀ hf1 (norm_nonneg _) hf2) hε.le
    have hcases : w.re = 0 ∨ ‖w‖ = 1 ∨ ‖w - Complex.I‖ = η ∨ ‖w + Complex.I‖ = η := by
      by_contra h
      push Not at h
      exact hnotU ⟨lt_of_le_of_ne hwK.1 (Ne.symm h.1),
        lt_of_le_of_ne hwK.2.1 h.2.1,
        lt_of_le_of_ne hwK.2.2.1 (Ne.symm h.2.2.1),
        lt_of_le_of_ne hwK.2.2.2 (Ne.symm h.2.2.2)⟩
    rcases hcases with hre0 | hnorm1 | hcut1 | hcut2
    · -- On diameter: arg = π/2, ‖f w‖ ≤ M₁
      have harg := mobiusZ_arg_diameter hre0 hwK.2.1 (hK_neI w hwK) (hK_nenegI w hwK)
      rw [harg]
      have hexp : Real.exp ((2 / Real.pi) * A * (Real.pi / 2)) = M₂ / M₁ := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have : (2 / Real.pi) * A * (Real.pi / 2) = A := by field_simp [hpi]
        rw [this, Real.exp_log (div_pos hM₂ hM₁)]
      rw [hexp]
      have hfm : ‖f w‖ * (M₂ / M₁) / M₂ ≤ 1 := by
        have := h_diam w hre0 hwK.2.1
        rw [div_le_one hM₂]
        calc ‖f w‖ * (M₂ / M₁) ≤ M₁ * (M₂ / M₁) := mul_le_mul_of_nonneg_right this (div_pos hM₂ hM₁).le
          _ = M₂ := by field_simp [hM₁.ne']
      exact mul_le_one₀ hfm (by positivity) hprod_le1
    · -- On semicircle: arg = 0, ‖f w‖ ≤ M₂
      have harg := mobiusZ_arg_arc hwK.1 hnorm1 (hK_neI w hwK) (hK_nenegI w hwK)
      rw [harg, mul_zero, Real.exp_zero, mul_one]
      have hfm : ‖f w‖ / M₂ ≤ 1 := (div_le_one hM₂).mpr (h_all w hwK.1 hwK.2.1)
      exact mul_le_one₀ hfm (by positivity) hprod_le1
    · -- On cut arc ‖w - I‖ = η: ‖(1 + I*w)/2‖ = ‖w - I‖ / 2 = η / 2
      obtain ⟨_, harg_le⟩ := mobiusZ_arg_bounds hwK.1 hwK.2.1 (hK_neI w hwK) (hK_nenegI w hwK)
      have hexp_le : Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg) ≤ M₂ / M₁ := by
        calc Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg)
            ≤ Real.exp ((2 / Real.pi) * A * (Real.pi / 2)) := by
              apply Real.exp_le_exp.mpr
              exact mul_le_mul_of_nonneg_left harg_le (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) hA_nn)
          _ = M₂ / M₁ := by
              have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
              have : (2 / Real.pi) * A * (Real.pi / 2) = A := by field_simp [hpi]
              rw [this, Real.exp_log (div_pos hM₂ hM₁)]
      have h1eq : ‖(1 + Complex.I * w) / 2‖ = η / 2 := by
        have : 1 + Complex.I * w = Complex.I * (w - Complex.I) := by
          rw [mul_sub, Complex.I_mul_I]; ring
        rw [norm_div, Complex.norm_ofNat, this, norm_mul, Complex.norm_I, one_mul, hcut1]
      have hprod_le : (‖(1 + Complex.I * w) / 2‖ * ‖(1 - Complex.I * w) / 2‖) ^ ε ≤ (η / 2) ^ ε := by
        apply Real.rpow_le_rpow (by positivity) _ hε.le
        rw [h1eq]
        exact mul_le_of_le_one_right (by positivity) hf2
      have hfm : ‖f w‖ * Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg) / M₂ ≤ M₂ / M₁ := by
        rw [div_le_iff₀ hM₂]
        calc ‖f w‖ * Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg)
            ≤ M₂ * (M₂ / M₁) := mul_le_mul (h_all w hwK.1 hwK.2.1) hexp_le (Real.exp_pos _).le hM₂.le
          _ = M₂ / M₁ * M₂ := mul_comm _ _
      calc ‖f w‖ * Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg) / M₂ *
            (‖(1 + Complex.I * w) / 2‖ * ‖(1 - Complex.I * w) / 2‖) ^ ε
          ≤ (M₂ / M₁) * (η / 2) ^ ε :=
            mul_le_mul hfm hprod_le (by positivity) (div_pos hM₂ hM₁).le
        _ = (η / 2) ^ ε * (M₂ / M₁) := mul_comm _ _
        _ ≤ 1 := hη_rpow
    · -- On cut arc ‖w + I‖ = η: ‖(1 - I*w)/2‖ = ‖w + I‖ / 2 = η / 2
      obtain ⟨_, harg_le⟩ := mobiusZ_arg_bounds hwK.1 hwK.2.1 (hK_neI w hwK) (hK_nenegI w hwK)
      have hexp_le : Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg) ≤ M₂ / M₁ := by
        calc Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg)
            ≤ Real.exp ((2 / Real.pi) * A * (Real.pi / 2)) := by
              apply Real.exp_le_exp.mpr
              exact mul_le_mul_of_nonneg_left harg_le (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) hA_nn)
          _ = M₂ / M₁ := by
              have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
              have : (2 / Real.pi) * A * (Real.pi / 2) = A := by field_simp [hpi]
              rw [this, Real.exp_log (div_pos hM₂ hM₁)]
      have h2eq : ‖(1 - Complex.I * w) / 2‖ = η / 2 := by
        have : 1 - Complex.I * w = -Complex.I * (w + Complex.I) := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [norm_div, Complex.norm_ofNat, this, norm_mul, norm_neg, Complex.norm_I, one_mul, hcut2]
      have hprod_le : (‖(1 + Complex.I * w) / 2‖ * ‖(1 - Complex.I * w) / 2‖) ^ ε ≤ (η / 2) ^ ε := by
        apply Real.rpow_le_rpow (by positivity) _ hε.le
        rw [h2eq]
        exact mul_le_of_le_one_left (by positivity) hf1
      have hfm : ‖f w‖ * Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg) / M₂ ≤ M₂ / M₁ := by
        rw [div_le_iff₀ hM₂]
        calc ‖f w‖ * Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg)
            ≤ M₂ * (M₂ / M₁) := mul_le_mul (h_all w hwK.1 hwK.2.1) hexp_le (Real.exp_pos _).le hM₂.le
          _ = M₂ / M₁ * M₂ := mul_comm _ _
      calc ‖f w‖ * Real.exp ((2 / Real.pi) * A * (mobiusZ w).arg) / M₂ *
            (‖(1 + Complex.I * w) / 2‖ * ‖(1 - Complex.I * w) / 2‖) ^ ε
          ≤ (M₂ / M₁) * (η / 2) ^ ε :=
            mul_le_mul hfm hprod_le (by positivity) (div_pos hM₂ hM₁).le
        _ = (η / 2) ^ ε * (M₂ / M₁) := mul_comm _ _
        _ ≤ 1 := hη_rpow
  -- Apply Maximum Modulus Principle at w = 1 / 2 ∈ U ⊆ closure U
  have hhalf_U : (1 / 2 : ℂ) ∈ U := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · have h1 : ‖(1 / 2 : ℂ) - Complex.I‖ ^ 2 = 5 / 4 := by
        rw [← Complex.normSq_eq_norm_sq]; norm_num [Complex.normSq_apply]
      nlinarith [norm_nonneg ((1 / 2 : ℂ) - Complex.I), hη_le4]
    · have h2 : ‖(1 / 2 : ℂ) + Complex.I‖ ^ 2 = 5 / 4 := by
        rw [← Complex.normSq_eq_norm_sq]; norm_num [Complex.normSq_apply]
      nlinarith [norm_nonneg ((1 / 2 : ℂ) + Complex.I), hη_le4]
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hG_dc hfront (subset_closure hhalf_U)
  have hhalfK : (1 / 2 : ℂ) ∈ K := hcl_sub (subset_closure hhalf_U)
  rw [hG_norm (1 / 2 : ℂ) hhalfK] at hle
  have hexp_w0 : Real.exp ((2 / Real.pi) * A * (mobiusZ (1 / 2 : ℂ)).arg) = (M₂ / M₁) ^ omega0 := by
    rw [Real.rpow_def_of_pos (div_pos hM₂ hM₁)]
    unfold omega0
    congr 1; ring
  rwa [hexp_w0] at hle

/-- Two-constants theorem on the right half-disk `{Re w ≥ 0, ‖w‖ ≤ 1}`:
if `‖f‖ ≤ M₁` on the diameter and `‖f‖ ≤ M₂` on the half-disk, then
`‖f (1/2)‖ ≤ M₁ ^ omega0 * M₂ ^ (1 - omega0)`. -/
theorem half_disk_two_constants {f : ℂ → ℂ} {M₁ M₂ : ℝ}
    (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂)
    (hf : DifferentiableOn ℂ f {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ 1})
    (h_diam : ∀ w : ℂ, w.re = 0 → ‖w‖ ≤ 1 → ‖f w‖ ≤ M₁)
    (h_all : ∀ w : ℂ, 0 ≤ w.re → ‖w‖ ≤ 1 → ‖f w‖ ≤ M₂) :
    ‖f (1 / 2 : ℂ)‖ ≤ M₁ ^ omega0 * M₂ ^ (1 - omega0) := by
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hM₁₂
  set p : ℝ := ‖(1 + Complex.I * (1 / 2 : ℂ)) / 2‖ * ‖(1 - Complex.I * (1 / 2 : ℂ)) / 2‖
  have hp_pos : 0 < p := by
    have h1 : (1 + Complex.I * (1 / 2 : ℂ)) / 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have h2 : (1 - Complex.I * (1 / 2 : ℂ)) / 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    exact mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)
  set L : ℝ := ‖f (1 / 2 : ℂ)‖ * (M₂ / M₁) ^ omega0 / M₂
  have hL_le1 : L ≤ 1 := by
    have htend : Tendsto (fun ε : ℝ => L * p ^ ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (L * 1)) := by
      have hcont : ContinuousAt (fun ε : ℝ => p ^ ε) 0 :=
        (Real.continuousAt_const_rpow hp_pos.ne').comp continuousAt_id
      simpa [Real.rpow_zero] using (tendsto_const_nhds.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds))
    have hle_ev : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), L * p ^ ε ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact half_disk_cut_bound hM₁ hM₁₂ hε hf h_diam h_all
    have := le_of_tendsto htend hle_ev
    simpa using this
  -- Rearrange L = ‖f(1/2)‖ * (M₂/M₁)^ω₀ / M₂ ≤ 1
  have h1 : ‖f (1 / 2 : ℂ)‖ * (M₂ / M₁) ^ omega0 ≤ M₂ := (div_le_one hM₂).mp hL_le1
  have hrhs : M₁ ^ omega0 * M₂ ^ (1 - omega0) * (M₂ / M₁) ^ omega0 = M₂ := by
    rw [Real.div_rpow hM₂.le hM₁.le, Real.rpow_sub hM₂, Real.rpow_one]
    have hM1p : M₁ ^ omega0 ≠ 0 := (Real.rpow_pos_of_pos hM₁ _).ne'
    have hM2p : M₂ ^ omega0 ≠ 0 := (Real.rpow_pos_of_pos hM₂ _).ne'
    field_simp [hM1p, hM2p]
  have hpos : 0 < (M₂ / M₁) ^ omega0 := Real.rpow_pos_of_pos (div_pos hM₂ hM₁) _
  exact le_of_mul_le_mul_right (h1.trans_eq hrhs.symm) hpos

end OMA.HalfDisk273412


namespace OMA.ZetaStrip273412

open Complex Filter Topology MeasureTheory

/-- Derivative of `x ↦ Real.log ‖g x‖` along a real parameter `x`. -/
lemma hasDerivAt_log_norm {g : ℝ → ℂ} {g' : ℂ} {u : ℝ}
    (hg : HasDerivAt g g' u) (h0 : g u ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.log ‖g x‖) (g' / g u).re u := by
  have hre : HasDerivAt (fun x : ℝ => (g x).re) g'.re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hg
  have him : HasDerivAt (fun x : ℝ => (g x).im) g'.im u :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hg
  have hns : HasDerivAt (fun x : ℝ => Complex.normSq (g x))
      (g'.re * (g u).re + (g u).re * g'.re + (g'.im * (g u).im + (g u).im * g'.im)) u := by
    have hfun : (fun x : ℝ => Complex.normSq (g x)) =
        (fun x : ℝ => (g x).re * (g x).re + (g x).im * (g x).im) := by
      ext x; simp [Complex.normSq_apply]
    rw [hfun]
    exact (hre.mul hre).add (him.mul him)
  have hns_pos : 0 < Complex.normSq (g u) := Complex.normSq_pos.mpr h0
  have hlog : HasDerivAt (fun x : ℝ => Real.log (Complex.normSq (g x)))
      ((g'.re * (g u).re + (g u).re * g'.re + (g'.im * (g u).im + (g u).im * g'.im)) /
        Complex.normSq (g u)) u := by
    have h := (Real.hasDerivAt_log hns_pos.ne').comp u hns
    refine h.congr_deriv ?_
    ring
  have hhalf := hlog.div_const (2 : ℝ)
  have hfun : (fun x : ℝ => Real.log (Complex.normSq (g x)) / 2) = (fun x : ℝ => Real.log ‖g x‖) := by
    ext x
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    ring
  rw [hfun] at hhalf
  refine hhalf.congr_deriv ?_
  rw [Complex.div_re]
  have hne : Complex.normSq (g u) ≠ 0 := hns_pos.ne'
  field_simp [hne]
  ring

/-- Functional equation of digamma: `digamma (w + 1) = digamma w + 1 / w` for `0 < w.re`. -/
lemma digamma_shift_one {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma (w + 1) = Complex.digamma w + 1 / w := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hGne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
  have hG1ne : Complex.Gamma (w + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hdG : HasDerivAt Complex.Gamma (deriv Complex.Gamma w) w :=
    (Complex.differentiableAt_Gamma w (fun m hm => by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])).hasDerivAt
  have hshift : (fun z : ℂ => Complex.Gamma (z + 1)) =ᶠ[𝓝 w] (fun z : ℂ => z * Complex.Gamma z) := by
    filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
    exact Complex.Gamma_add_one z hz
  have hd1 : HasDerivAt (fun z : ℂ => Complex.Gamma (z + 1)) (deriv Complex.Gamma (w + 1)) w := by
    have hdiff : DifferentiableAt ℂ Complex.Gamma (w + 1) :=
      Complex.differentiableAt_Gamma (w + 1) (fun m hm => by
        have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])
    have hcomp := hdiff.hasDerivAt.comp w ((hasDerivAt_id w).add_const (1 : ℂ))
    simpa [Function.comp_def] using hcomp
  have hd2 : HasDerivAt (fun z : ℂ => z * Complex.Gamma z)
      (1 * Complex.Gamma w + w * deriv Complex.Gamma w) w :=
    (hasDerivAt_id w).mul hdG
  have heq := hd1.unique (hd2.congr_of_eventuallyEq hshift)
  simp only [Complex.digamma, logDeriv_apply]
  rw [heq, Complex.Gamma_add_one w hw0]
  field_simp [hw0, hGne]
  ring

/-- Uniform bound on `‖digamma (s / 2)‖` for `1/2 ≤ s.re ≤ 2`. -/
lemma digamma_half_bound {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖Complex.digamma (s / 2)‖ ≤ Real.log (|s.im| / 2 + 2) + 13 := by
  have hw_re : 1 / 4 ≤ (s / 2).re := by simp; linarith
  have hw_re2 : (s / 2).re ≤ 1 := by simp; linarith
  have hw_pos : 0 < (s / 2).re := by linarith
  have hshift := digamma_shift_one hw_pos
  have hsub : Complex.digamma (s / 2) = Complex.digamma (s / 2 + 1) - 1 / (s / 2) := by
    linear_combination -hshift
  rw [hsub]
  have hQah : ‖Complex.digamma (s / 2 + 1)‖ ≤ Real.log (|(s / 2 + 1).im| + 2) + 9 :=
    OMA.RobinHadamard.Qah (by simp; linarith) (by simp; linarith)
  have him : |(s / 2 + 1).im| = |s.im| / 2 := by
    simp [abs_div]
  rw [him] at hQah
  have hinv : ‖1 / (s / 2)‖ ≤ 4 := by
    rw [norm_div, norm_one]
    have hge : (1 / 4 : ℝ) ≤ ‖s / 2‖ := hw_re.trans (Complex.re_le_norm _)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hge)]
    linarith
  calc ‖Complex.digamma (s / 2 + 1) - 1 / (s / 2)‖
      ≤ ‖Complex.digamma (s / 2 + 1)‖ + ‖1 / (s / 2)‖ := norm_sub_le _ _
    _ ≤ (Real.log (|s.im| / 2 + 2) + 9) + 4 := add_le_add hQah hinv
    _ = Real.log (|s.im| / 2 + 2) + 13 := by ring

/-- Functional symmetry `xi (1 - s) = xi s`. -/
lemma xi_one_sub (s : ℂ) : OMA.RobinHadamard.xi (1 - s) = OMA.RobinHadamard.xi s := by
  unfold OMA.RobinHadamard.xi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- `xi 1 = 1`. -/
lemma xi_one : OMA.RobinHadamard.xi 1 = 1 := by
  unfold OMA.RobinHadamard.xi; simp

/-- `deriv xi 1 = -deriv xi 0`. -/
lemma deriv_xi_one : deriv OMA.RobinHadamard.xi 1 = -deriv OMA.RobinHadamard.xi 0 := by
  have hd : HasDerivAt (fun s : ℂ => OMA.RobinHadamard.xi (1 - s))
      (-deriv OMA.RobinHadamard.xi 1) 0 := by
    have h1 : HasDerivAt OMA.RobinHadamard.xi (deriv OMA.RobinHadamard.xi (1 - 0)) (1 - 0) := by
      simpa using (OMA.RobinHadamard.QaM 1).hasDerivAt
    have h2 : HasDerivAt (fun s : ℂ => (1 : ℂ) - s) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
    have hc := h1.comp (0 : ℂ) h2
    simpa [Function.comp_def, sub_zero] using hc
  have hd' : HasDerivAt OMA.RobinHadamard.xi (deriv OMA.RobinHadamard.xi 0) 0 :=
    (OMA.RobinHadamard.QaM 0).hasDerivAt
  have hfun : (fun s : ℂ => OMA.RobinHadamard.xi (1 - s)) = OMA.RobinHadamard.xi :=
    funext xi_one_sub
  rw [hfun] at hd
  have heq := hd.unique hd'
  linear_combination -heq

/-- Under RH, `xi z ≠ 0` whenever `1/2 < z.re`. -/
lemma xi_ne_zero_of_half_lt (hRH : RiemannHypothesis) {z : ℂ} (hz : 1 / 2 < z.re) :
    OMA.RobinHadamard.xi z ≠ 0 := by
  intro h0
  have := OMA.RobinHadamard.Qo hRH h0
  linarith

/-- Under RH, `riemannZeta z ≠ 0` whenever `1/2 < z.re`. -/
lemma zeta_ne_zero_of_half_lt (hRH : RiemannHypothesis) {z : ℂ} (hz : 1 / 2 < z.re) :
    riemannZeta z ≠ 0 := by
  by_cases h1 : z.re < 1
  · intro h0
    have := (OMA.RobinHadamard.Qaq (by linarith) h1).mpr h0
    exact xi_ne_zero_of_half_lt hRH hz this
  · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1)

/-- Under RH, `(deriv xi 0).re = -(1 / 2) * ∑' ρ, (Qa ρ : ℝ) / ‖ρ‖ ^ 2`. -/
lemma re_deriv_xi_zero (hRH : RiemannHypothesis) :
    (deriv OMA.RobinHadamard.xi 0).re = -(1 / 2) * ∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2 := by
  have h1 := OMA.RobinHadamard.QaW (z := 1) (by rw [xi_one]; exact one_ne_zero)
  rw [xi_one, div_one, deriv_xi_one] at h1
  have haB : ∀ ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (1 - ρ) + 1 / ρ) =
      (((OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2 : ℝ) : ℂ) := by
    intro ρ
    by_cases hm : OMA.RobinHadamard.Qa ρ = 0
    · simp [hm]
    · have hzero : OMA.RobinHadamard.xi ρ = 0 :=
        (OMA.RobinHadamard.Qk ρ).mp (Nat.pos_of_ne_zero hm)
      have hre : ρ.re = 1 / 2 := OMA.RobinHadamard.Qo hRH hzero
      have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
      have h1ρ : 1 - ρ ≠ 0 := fun h => by
        have := sub_eq_zero.mp h; rw [← this] at hre; norm_num at hre
      have hconj : 1 - ρ = starRingEnd ℂ ρ := Complex.ext (by simp [hre]; norm_num) (by simp)
      have hmul : ρ * (1 - ρ) = ((‖ρ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hsum : 1 / (1 - ρ) + 1 / ρ = 1 / ((‖ρ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hmul]; field_simp [hρ0, h1ρ]; ring
      rw [hsum]; push_cast; ring
  simp_rw [haB, ← Complex.ofReal_tsum] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re] at hre
  linarith

/-- Under RH, for `1/2 < z.re`, `(deriv xi z / xi z).re` is a convergent sum of positive
Poisson terms over nontrivial zeros. -/
lemma re_xi_logDeriv_eq_tsum (hRH : RiemannHypothesis) {z : ℂ} (hz : 1 / 2 < z.re) :
    Summable (fun ρ : ℂ =>
      (OMA.RobinHadamard.Qa ρ : ℝ) * ((z.re - 1 / 2) / ((z.re - 1 / 2) ^ 2 + (z.im - ρ.im) ^ 2))) ∧
    (deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z).re =
      ∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((z.re - 1 / 2) / ((z.re - 1 / 2) ^ 2 + (z.im - ρ.im) ^ 2)) := by
  have hne := xi_ne_zero_of_half_lt hRH hz
  have hQaW := OMA.RobinHadamard.QaW hne
  have hsumC := OMA.RobinHadamard.Qao z
  have hsum_re : Summable (fun ρ : ℂ => ((OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)).re) :=
    (Complex.reCLM.hasSum hsumC.hasSum).summable
  have hsum_inv : Summable (fun ρ : ℂ => (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2) :=
    OMA.RobinHadamard.Qy
  have hterm : ∀ ρ : ℂ,
      ((OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)).re =
        (OMA.RobinHadamard.Qa ρ : ℝ) * ((z.re - 1 / 2) / ((z.re - 1 / 2) ^ 2 + (z.im - ρ.im) ^ 2)) +
        (1 / 2) * ((OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2) := by
    intro ρ
    by_cases hm : OMA.RobinHadamard.Qa ρ = 0
    · simp [hm]
    · have hzero : OMA.RobinHadamard.xi ρ = 0 :=
        (OMA.RobinHadamard.Qk ρ).mp (Nat.pos_of_ne_zero hm)
      have hre : ρ.re = 1 / 2 := OMA.RobinHadamard.Qo hRH hzero
      have h1 : ((OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)).re =
          (OMA.RobinHadamard.Qa ρ : ℝ) * ((1 / (z - ρ)).re + (1 / ρ).re) := by
        rw [show (OMA.RobinHadamard.Qa ρ : ℂ) = (((OMA.RobinHadamard.Qa ρ : ℝ) : ℂ)) by push_cast; rfl]
        rw [Complex.re_ofReal_mul, Complex.add_re]
      rw [h1]
      have hre1 : (1 / (z - ρ)).re = (z.re - 1 / 2) / ((z.re - 1 / 2) ^ 2 + (z.im - ρ.im) ^ 2) := by
        rw [one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre]
        ring
      have hre2 : (1 / ρ).re = (1 / 2) / ‖ρ‖ ^ 2 := by
        rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, hre]
      rw [hre1, hre2]; ring
  have hsum_pois : Summable (fun ρ : ℂ =>
      (OMA.RobinHadamard.Qa ρ : ℝ) * ((z.re - 1 / 2) / ((z.re - 1 / 2) ^ 2 + (z.im - ρ.im) ^ 2))) := by
    have hsub := hsum_re.sub (hsum_inv.mul_left (1 / 2 : ℝ))
    refine hsub.congr fun ρ => ?_
    rw [hterm ρ]; ring
  refine ⟨hsum_pois, ?_⟩
  have hmap := congrArg Complex.re hQaW
  have hts := (Complex.reCLM.hasSum hsumC.hasSum).tsum_eq
  simp only [Complex.reCLM_apply] at hts
  rw [Complex.add_re, ← hts] at hmap
  have hsplit : ∑' ρ : ℂ, ((OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)).re =
      (∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((z.re - 1 / 2) / ((z.re - 1 / 2) ^ 2 + (z.im - ρ.im) ^ 2))) +
      (1 / 2) * ∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2 := by
    rw [← tsum_mul_left, ← hsum_pois.tsum_add (hsum_inv.mul_left (1 / 2))]
    congr 1; ext ρ; exact hterm ρ
  rw [hmap, hsplit, re_deriv_xi_zero hRH]
  ring

/-- Under RH, `0 ≤ (deriv xi z / xi z).re` for all `1/2 < z.re`. -/
lemma re_xi_logDeriv_nonneg (hRH : RiemannHypothesis) {z : ℂ} (hz : 1 / 2 < z.re) :
    0 ≤ (deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z).re := by
  rw [(re_xi_logDeriv_eq_tsum hRH hz).2]
  exact tsum_nonneg fun ρ => by
    have h1 : 0 ≤ (OMA.RobinHadamard.Qa ρ : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ z.re - 1 / 2 := by linarith
    have h3 : 0 ≤ (z.re - 1 / 2) ^ 2 + (z.im - ρ.im) ^ 2 := by positivity
    exact mul_nonneg h1 (div_nonneg h2 h3)

/-- Elementary bound `∑' n, 1 / (n + 2)^2 ≤ 3 / 4` via telescoping. -/
private lemma tsum_inv_add_two_sq_le :
    (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) ≤ 3 / 4 := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    exact (summable_nat_add_iff 2).mpr h
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 3 / 4 := by
    intro N
    cases N with
    | zero => simp; norm_num
    | succ M =>
      rw [Finset.sum_range_succ']
      have h0 : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
      rw [h0]
      have hle : ∑ k ∈ Finset.range M, (1 : ℝ) / (((k + 1) + 2 : ℕ) : ℝ) ^ 2 ≤
          ∑ k ∈ Finset.range M, ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hk3 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
        have hdiff : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) =
            1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
          field_simp [hk2.ne', hk3.ne']
          push_cast; ring
        rw [hdiff]
        have hsq : (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) ≤ (((k + 1) + 2 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith
        exact one_div_le_one_div_of_le (mul_pos hk2 hk3) hsq
      have hsum_tel : ∑ k ∈ Finset.range M, ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) =
          1 / 2 - 1 / ((M + 2 : ℕ) : ℝ) := by
        clear hle
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      have hpos : (0 : ℝ) ≤ 1 / ((M + 2 : ℕ) : ℝ) := by positivity
      linarith
  exact hs.tsum_le_of_sum_range_le htel

/-- On `Re s = 2`, `1/4 ≤ ‖ζ(s)‖ ≤ 2`. -/
lemma norm_zeta_two_bounds (t : ℝ) :
    1 / 4 ≤ ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ∧
    ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : 1 < s.re := by simp [s]
  have hzeta := zeta_eq_tsum_one_div_nat_cpow hs_re
  have hs_sum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := by
    have h := Complex.summable_one_div_nat_cpow.mpr hs_re
    exact h
  have hsplit : ∑' n : ℕ, 1 / (n : ℂ) ^ s =
      1 + ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ s := by
    rw [← hs_sum.sum_add_tsum_nat_add 2]
    have h01 : ∑ i ∈ Finset.range 2, (1 : ℂ) / (i : ℂ) ^ s = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
      simp [Complex.zero_cpow hs0]
    rw [h01]
  have hdiff_le : ‖riemannZeta s - 1‖ ≤ 3 / 4 := by
    rw [hzeta, hsplit, add_sub_cancel_left]
    have hdom : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    have hpt : ∀ n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ ≤ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      intro n
      have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega), show s.re = 2 by simp [s],
        Real.rpow_two]
    have hnorm_sum : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖) :=
      hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
    calc ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := hnorm_sum.tsum_le_tsum hpt hdom
      _ ≤ 3 / 4 := tsum_inv_add_two_sq_le
  constructor
  · have htri : ‖(1 : ℂ)‖ - ‖riemannZeta s‖ ≤ ‖(1 : ℂ) - riemannZeta s‖ := norm_sub_norm_le _ _
    rw [norm_one, norm_sub_rev] at htri
    linarith
  · have htri : ‖riemannZeta s‖ ≤ ‖riemannZeta s - 1‖ + ‖(1 : ℂ)‖ := by
      simpa using norm_add_le (riemannZeta s - 1) 1
    rw [norm_one] at htri
    linarith

/-- Under RH, `‖ζ(s)‖ ≤ exp 42 * (|s.im| + 2) ^ 2` for `1/2 ≤ s.re ≤ 2` and `4 ≤ |s.im|`. -/
lemma norm_zeta_strip_le (hRH : RiemannHypothesis) {s : ℂ}
    (hre1 : 1 / 2 ≤ s.re) (hre2 : s.re ≤ 2) (him : 4 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ Real.exp 42 * (|s.im| + 2) ^ 2 := by
  -- First prove for all σ ∈ (1/2, 2]
  have hopen : ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 2 →
      ‖riemannZeta ((σ : ℂ) + (s.im : ℂ) * Complex.I)‖ ≤ Real.exp 42 * (|s.im| + 2) ^ 2 := by
    intro σ hσ1 hσ2
    let g : ℝ → ℂ := fun u => riemannZeta ((u : ℂ) + (s.im : ℂ) * Complex.I)
    have hg_ne : ∀ u ∈ Set.uIcc σ 2, g u ≠ 0 := by
      intro u hu
      rw [Set.uIcc_of_le hσ2] at hu
      exact zeta_ne_zero_of_half_lt hRH (by simp; linarith [hu.1])
    have hg_deriv : ∀ u ∈ Set.uIcc σ 2,
        HasDerivAt (fun x : ℝ => Real.log ‖g x‖)
          (deriv riemannZeta ((u : ℂ) + (s.im : ℂ) * Complex.I) / g u).re u := by
      intro u hu
      rw [Set.uIcc_of_le hσ2] at hu
      have hne1 : ((u : ℂ) + (s.im : ℂ) * Complex.I) ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; rw [this] at him; norm_num at him
      have hd_z : HasDerivAt riemannZeta (deriv riemannZeta ((u : ℂ) + (s.im : ℂ) * Complex.I))
          ((u : ℂ) + (s.im : ℂ) * Complex.I) :=
        (differentiableAt_riemannZeta hne1).hasDerivAt
      have hd_l : HasDerivAt (fun x : ℝ => (x : ℂ) + (s.im : ℂ) * Complex.I) 1 u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((s.im : ℂ) * Complex.I)
      have hd_g : HasDerivAt g (deriv riemannZeta ((u : ℂ) + (s.im : ℂ) * Complex.I)) u := by
        have hcomp := (hd_z.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hd_l
        simpa [g, Function.comp_def] using hcomp
      exact hasDerivAt_log_norm hd_g (hg_ne u (by rw [Set.uIcc_of_le hσ2]; exact hu))
    -- Lower bound on derivative along [σ, 2]
    have hlow : ∀ u ∈ Set.Icc σ 2,
        -(Real.log (|s.im| + 2) + 20) ≤
          (deriv riemannZeta ((u : ℂ) + (s.im : ℂ) * Complex.I) / g u).re := by
      intro u hu
      set z : ℂ := (u : ℂ) + (s.im : ℂ) * Complex.I
      have hu_gt : 1 / 2 < u := lt_of_lt_of_le hσ1 hu.1
      have hz_re : 1 / 2 < z.re := by simp [z]; linarith
      have hz_re2 : z.re ≤ 2 := by simp [z]; linarith [hu.2]
      have hz0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
      have hz1 : z ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp [z] at this; rw [this] at him; norm_num at him
      have hG : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := fun m hm => by
        have := congrArg Complex.re hm; simp [z] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hζne : riemannZeta z ≠ 0 := zeta_ne_zero_of_half_lt hRH hz_re
      have hQT := OMA.RobinHadamard.QT hz0 hz1 hG hζne
      have hxi_nn := re_xi_logDeriv_nonneg hRH hz_re
      have hreQT := congrArg Complex.re hQT
      simp only [Complex.add_re, Complex.sub_re] at hreQT
      -- Bound the extra terms in norm
      have h1z : |(1 / z).re| ≤ 2 := by
        calc |(1 / z).re| ≤ ‖1 / z‖ := Complex.abs_re_le_norm _
          _ = 1 / ‖z‖ := by rw [norm_div, norm_one]
          _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) (hz_re.le.trans (Complex.re_le_norm z))
          _ = 2 := by norm_num
      have h1z1 : |(1 / (z - 1)).re| ≤ 1 := by
        have himz : 4 ≤ ‖z - 1‖ := by
          have : |s.im| = |(z - 1).im| := by simp [z]
          rw [this] at him
          exact him.trans (Complex.abs_im_le_norm _)
        calc |(1 / (z - 1)).re| ≤ ‖1 / (z - 1)‖ := Complex.abs_re_le_norm _
          _ = 1 / ‖z - 1‖ := by rw [norm_div, norm_one]
          _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) himz
          _ ≤ 1 := by norm_num
      have hpi : |-(Complex.log (Real.pi : ℂ) / 2).re| ≤ 2 := by
        have hre_pi : (Complex.log (Real.pi : ℂ) / 2).re = Real.log Real.pi / 2 := by
          rw [← Complex.ofReal_log Real.pi_pos.le]; simp
        rw [abs_neg, hre_pi, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three])) (by norm_num))]
        have : Real.log Real.pi ≤ 4 := by
          have := Real.log_le_sub_one_of_pos Real.pi_pos
          linarith [Real.pi_lt_four]
        linarith
      have hdg : |(Complex.digamma (z / 2) / 2).re| ≤ (Real.log (|s.im| + 2) + 13) / 2 := by
        have h1 := digamma_half_bound hz_re.le hz_re2
        have hzim : z.im = s.im := by simp [z]
        rw [hzim] at h1
        have hlog : Real.log (|s.im| / 2 + 2) ≤ Real.log (|s.im| + 2) :=
          Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
        calc |(Complex.digamma (z / 2) / 2).re| ≤ ‖Complex.digamma (z / 2) / 2‖ := Complex.abs_re_le_norm _
          _ = ‖Complex.digamma (z / 2)‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
          _ ≤ (Real.log (|s.im| + 2) + 13) / 2 := by linarith
      have hlog_nn : 0 ≤ Real.log (|s.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg s.im])
      have h1z_le := (abs_le.mp h1z).2
      have h1z1_le := (abs_le.mp h1z1).2
      have hpi_le := (abs_le.mp hpi).2
      have hdg_le := (abs_le.mp hdg).2
      change -(Real.log (|s.im| + 2) + 20) ≤ (deriv riemannZeta z / riemannZeta z).re
      linarith
    -- Apply MVT on [σ, 2] to f(u) = log ‖g u‖ + (log(|s.im| + 2) + 20) * u
    set M : ℝ := Real.log (|s.im| + 2) + 20
    have hmono : MonotoneOn (fun u : ℝ => Real.log ‖g u‖ + M * u) (Set.Icc σ 2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc σ 2)
      · intro u hu
        have hd : HasDerivAt (fun x : ℝ => Real.log ‖g x‖ + M * x)
            ((deriv riemannZeta ((u : ℂ) + (s.im : ℂ) * Complex.I) / g u).re + M * 1) u :=
          (hg_deriv u (by rw [Set.uIcc_of_le hσ2]; exact hu)).add ((hasDerivAt_id u).const_mul M)
        exact hd.continuousAt.continuousWithinAt
      · intro u hu
        have hu' : u ∈ Set.uIcc σ 2 := by rw [Set.uIcc_of_le hσ2]; exact interior_subset hu
        have hd : HasDerivAt (fun x : ℝ => Real.log ‖g x‖ + M * x)
            ((deriv riemannZeta ((u : ℂ) + (s.im : ℂ) * Complex.I) / g u).re + M * 1) u :=
          (hg_deriv u hu').add ((hasDerivAt_id u).const_mul M)
        exact hd.differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc σ 2 := interior_subset hu
        have hd : HasDerivAt (fun x : ℝ => Real.log ‖g x‖ + M * x)
            ((deriv riemannZeta ((u : ℂ) + (s.im : ℂ) * Complex.I) / g u).re + M * 1) u :=
          (hg_deriv u (by rw [Set.uIcc_of_le hσ2]; exact hu')).add ((hasDerivAt_id u).const_mul M)
        rw [hd.deriv]
        have := hlow u hu'
        linarith
    have hcomp := hmono ⟨le_rfl, hσ2⟩ ⟨hσ2, le_rfl⟩ hσ2
    have hg2 : ‖g 2‖ ≤ 2 := (norm_zeta_two_bounds s.im).2
    have hlog2 : Real.log ‖g 2‖ ≤ 1 := by
      have hg2_pos : 0 < ‖g 2‖ := lt_of_lt_of_le (by norm_num) (norm_zeta_two_bounds s.im).1
      calc Real.log ‖g 2‖ ≤ Real.log 2 := Real.log_le_log hg2_pos hg2
        _ ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        _ = 1 := by norm_num
    have hM_nn : 0 ≤ M := by
      have : 0 ≤ Real.log (|s.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg s.im])
      linarith
    have hlog_bound : Real.log ‖g σ‖ ≤ 42 + 2 * Real.log (|s.im| + 2) := by
      have hdiff : 2 - σ ≤ 2 := by linarith
      have : M * (2 - σ) ≤ M * 2 := mul_le_mul_of_nonneg_left hdiff hM_nn
      dsimp [M] at this
      linarith
    have hgσ_pos : 0 < ‖g σ‖ := norm_pos_iff.mpr (hg_ne σ (by rw [Set.uIcc_of_le hσ2]; exact ⟨le_rfl, hσ2⟩))
    have hexp := Real.exp_le_exp.mpr hlog_bound
    rw [Real.exp_log hgσ_pos, Real.exp_add, show 2 * Real.log (|s.im| + 2) = Real.log ((|s.im| + 2) ^ 2) by
      rw [Real.log_pow]; ring, Real.exp_log (by positivity)] at hexp
    exact hexp
  -- Pass to the limit σ → s.re^+ (handles both s.re > 1/2 and s.re = 1/2 uniformly!)
  by_cases hgt : 1 / 2 < s.re
  · have hseq : ((s.re : ℂ) + (s.im : ℂ) * Complex.I) = s := Complex.re_add_im s
    have h := hopen s.re hgt hre2
    rwa [hseq] at h
  · have hsre : s.re = 1 / 2 := le_antisymm (not_lt.mp hgt) hre1
    have hne1 : s ≠ 1 := fun h => by rw [h] at him; norm_num at him
    have hseq : (((1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) = s :=
      Complex.ext (by simp [hsre]) (by simp)
    have hcont : ContinuousAt (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + (s.im : ℂ) * Complex.I)‖) (1 / 2) := by
      have h1 : ContinuousAt riemannZeta (((1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) := by
        rw [hseq]
        exact (differentiableAt_riemannZeta hne1).continuousAt
      have h2 : ContinuousAt (fun σ : ℝ => (σ : ℂ) + (s.im : ℂ) * Complex.I) (1 / 2) :=
        (Complex.continuous_ofReal.add continuous_const).continuousAt
      have h12 : ContinuousAt (fun σ : ℝ => riemannZeta ((σ : ℂ) + (s.im : ℂ) * Complex.I)) (1 / 2) :=
        h1.comp (f := fun σ : ℝ => (σ : ℂ) + (s.im : ℂ) * Complex.I) h2
      exact continuous_norm.continuousAt.comp h12
    have hev : ∀ᶠ σ : ℝ in nhdsWithin (1 / 2 : ℝ) (Set.Ioi (1 / 2)),
        ‖riemannZeta ((σ : ℂ) + (s.im : ℂ) * Complex.I)‖ ≤ Real.exp 42 * (|s.im| + 2) ^ 2 := by
      have hIio : Set.Iio (2 : ℝ) ∈ 𝓝 (1 / 2 : ℝ) := isOpen_Iio.mem_nhds (by norm_num)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIio] with σ (hσ1 : 1 / 2 < σ) (hσ2 : σ < 2)
      exact hopen σ hσ1 hσ2.le
    have hle := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    rwa [hseq] at hle

end OMA.ZetaStrip273412


namespace OMA.FejerZeroCount273412

open Complex Filter Topology MeasureTheory OMA.ZetaStrip273412

/-- Complex Fejér kernel `((e^{Lw/2} - e^{-Lw/2}) / (Lw))^2`, extended continuously by `1` at `0`. -/
noncomputable def fejerK (L : ℝ) (w : ℂ) : ℂ :=
  if w = 0 then 1 else ((Complex.exp ((L : ℂ) * w / 2) - Complex.exp (-(L : ℂ) * w / 2)) / ((L : ℂ) * w)) ^ 2

/-- Integral representation `(e^{Lw/2} - e^{-Lw/2}) / (Lw) = (1/2) ∫_{-1}^1 e^{u * (Lw/2)} du` for `w ≠ 0`. -/
private lemma fejer_ratio_eq_integral {L : ℝ} (hL : 0 < L) {w : ℂ} (hw : w ≠ 0) :
    (Complex.exp ((L : ℂ) * w / 2) - Complex.exp (-(L : ℂ) * w / 2)) / ((L : ℂ) * w) =
      (1 / 2 : ℂ) * ∫ u in (-1 : ℝ)..1, Complex.exp ((u : ℂ) * ((L : ℂ) * w / 2)) := by
  set α : ℂ := (L : ℂ) * w / 2
  have hα : α ≠ 0 := by
    dsimp [α]; exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne') hw) (by norm_num)
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * α) / α) (Complex.exp ((u : ℂ) * α)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * α) α u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const α
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * α)) (Complex.exp ((u : ℂ) * α) * α) u := by
      have hc := (Complex.hasDerivAt_exp ((u : ℂ) * α)).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt u h1
      have hc' : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * α)) (α * Complex.exp ((u : ℂ) * α)) u := by
        simpa [Function.comp_def] using hc
      exact hc'.congr_deriv (mul_comm _ _)
    have h3 := h2.div_const α
    refine h3.congr_deriv ?_
    exact mul_div_cancel_right₀ _ hα
  have hint : IntervalIntegrable (fun u : ℝ => Complex.exp ((u : ℂ) * α)) volume (-1) 1 :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hftc]
  push_cast
  have h2α : (2 : ℂ) * α = (L : ℂ) * w := by dsimp [α]; ring
  rw [← h2α]
  field_simp [hα]
  ring

lemma fejerK_continuous {L : ℝ} (hL : 0 < L) : Continuous (fejerK L) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, fejerK, if_pos rfl]
    -- Show ratio → 1 as z → 0 using HasDerivAt of g(z) = exp(Lz/2) - exp(-Lz/2) at 0
    let g : ℂ → ℂ := fun z => Complex.exp ((L : ℂ) * z / 2) - Complex.exp (-(L : ℂ) * z / 2)
    have hdg : HasDerivAt g (L : ℂ) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => (L : ℂ) * z / 2) ((L : ℂ) / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (L : ℂ)).div_const (2 : ℂ)
      have h2 : HasDerivAt (fun z : ℂ => -(L : ℂ) * z / 2) (-(L : ℂ) / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-(L : ℂ))).div_const (2 : ℂ)
      have he1 : HasDerivAt (fun z : ℂ => Complex.exp ((L : ℂ) * z / 2)) (Complex.exp 0 * ((L : ℂ) / 2)) 0 := by
        have h0 : HasDerivAt Complex.exp (Complex.exp ((L : ℂ) * 0 / 2)) ((L : ℂ) * 0 / 2) :=
          Complex.hasDerivAt_exp _
        simpa [Function.comp_def] using h0.comp (0 : ℂ) h1
      have he2 : HasDerivAt (fun z : ℂ => Complex.exp (-(L : ℂ) * z / 2)) (Complex.exp 0 * (-(L : ℂ) / 2)) 0 := by
        have h0 : HasDerivAt Complex.exp (Complex.exp (-(L : ℂ) * 0 / 2)) (-(L : ℂ) * 0 / 2) :=
          Complex.hasDerivAt_exp _
        simpa [Function.comp_def] using h0.comp (0 : ℂ) h2
      have hsub := he1.sub he2
      refine hsub.congr_deriv ?_
      simp; ring
    have hslope := hasDerivAt_iff_tendsto_slope.mp hdg
    have hlim_ratio : Tendsto (fun z : ℂ => if z = 0 then (1 : ℂ) else g z / ((L : ℂ) * z)) (𝓝 0) (𝓝 1) := by
      have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have hdiv : Tendsto (fun z : ℂ => slope g 0 z / (L : ℂ)) (𝓝[≠] 0) (𝓝 ((L : ℂ) / (L : ℂ))) :=
        hslope.div_const (L : ℂ)
      rw [div_self hLne] at hdiv
      rw [Metric.tendsto_nhdsWithin_nhds] at hdiv
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδpos, hδ⟩ := hdiv ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδpos] with z hz
      by_cases h0 : z = 0
      · simp [h0, hε]
      · simp only [if_neg h0]
        have hz' := hδ h0 (by simpa using hz)
        have hEq : slope g 0 z / (L : ℂ) = g z / ((L : ℂ) * z) := by
          simp only [slope_def_field, g, mul_zero, zero_div, Complex.exp_zero, sub_self, sub_zero]
          field_simp [h0, hLne]
        rwa [← hEq]
    have hsq : Tendsto (fun z : ℂ => (if z = 0 then (1 : ℂ) else g z / ((L : ℂ) * z)) ^ 2) (𝓝 0) (𝓝 (1 ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto.comp hlim_ratio
    rw [one_pow] at hsq
    refine hsq.congr fun z => ?_
    by_cases hz : z = 0
    · simp [fejerK, hz]
    · simp [fejerK, g, hz]
  · have hev : fejerK L =ᶠ[𝓝 w] fun z =>
        ((Complex.exp ((L : ℂ) * z / 2) - Complex.exp (-(L : ℂ) * z / 2)) / ((L : ℂ) * z)) ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hw] with z hz
      simp [fejerK, hz]
    refine ContinuousAt.congr ?_ hev.symm
    have hnum : ContinuousAt (fun z : ℂ => Complex.exp ((L : ℂ) * z / 2) - Complex.exp (-(L : ℂ) * z / 2)) w :=
      ((Complex.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).sub
       (Complex.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2))).continuousAt
    have hden : ContinuousAt (fun z : ℂ => (L : ℂ) * z) w := (continuous_const.mul continuous_id).continuousAt
    exact (hnum.div hden (mul_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne') hw)).pow 2

lemma fejerK_differentiableAt {L : ℝ} (hL : 0 < L) {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ (fejerK L) w := by
  have hev : fejerK L =ᶠ[𝓝 w] fun z =>
      ((Complex.exp ((L : ℂ) * z / 2) - Complex.exp (-(L : ℂ) * z / 2)) / ((L : ℂ) * z)) ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    simp [fejerK, hz]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((L : ℂ) * z / 2)) w :=
    (((differentiableAt_const _).mul differentiableAt_id).div_const _).cexp
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-(L : ℂ) * z / 2)) w :=
    (((differentiableAt_const _).mul differentiableAt_id).div_const _).cexp
  have hd : DifferentiableAt ℂ (fun z : ℂ => (L : ℂ) * z) w :=
    (differentiableAt_const _).mul differentiableAt_id
  exact ((h1.sub h2).div hd (mul_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne') hw)).pow 2

lemma fejerK_on_imag {L : ℝ} (hL : 0 < L) (y : ℝ) :
    fejerK L ((y : ℂ) * Complex.I) =
      (((if y = 0 then (1 : ℝ) else (Real.sin (L * y / 2) / (L * y / 2)) ^ 2) : ℝ) : ℂ) := by
  by_cases hy : y = 0
  · simp [fejerK, hy]
  · have hw : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
    simp only [fejerK, if_neg hw, if_neg hy]
    have h1 : (L : ℂ) * ((y : ℂ) * Complex.I) / 2 = ((L * y / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : -(L : ℂ) * ((y : ℂ) * Complex.I) / 2 = ((-(L * y / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    have hnum : (Complex.cos ((L : ℂ) * (y : ℂ) / 2) + Complex.sin ((L : ℂ) * (y : ℂ) / 2) * Complex.I) -
        (Complex.cos ((L : ℂ) * (y : ℂ) / 2) + -Complex.sin ((L : ℂ) * (y : ℂ) / 2) * Complex.I) =
        2 * Complex.sin ((L : ℂ) * (y : ℂ) / 2) * Complex.I := by ring
    rw [hnum]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    congr 1
    field_simp [hI, hLne, hyne]

lemma fejerK_imag_nonneg {L : ℝ} (hL : 0 < L) (y : ℝ) :
    0 ≤ (fejerK L ((y : ℂ) * Complex.I)).re ∧ (fejerK L ((y : ℂ) * Complex.I)).im = 0 := by
  rw [fejerK_on_imag hL y, Complex.ofReal_re, Complex.ofReal_im]
  split_ifs
  · exact ⟨by norm_num, rfl⟩
  · exact ⟨sq_nonneg _, rfl⟩

lemma fejerK_imag_ge_half {L : ℝ} (hL : 0 < L) {y : ℝ} (hy : |y| ≤ 5 / (4 * L)) :
    1 / 2 ≤ (fejerK L ((y : ℂ) * Complex.I)).re := by
  rw [fejerK_on_imag hL y, Complex.ofReal_re]
  by_cases hy0 : y = 0
  · simp [hy0]; norm_num
  · simp only [if_neg hy0]
    set x : ℝ := L * y / 2
    have hx_abs : |x| ≤ 5 / 8 := by
      dsimp [x]
      rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : L * |y| ≤ 5 / 4 := by
        have := mul_le_mul_of_nonneg_left hy hL.le
        have hEq : L * (5 / (4 * L)) = 5 / 4 := by field_simp [hL.ne']
        linarith
      linarith
    have hx_pos : 0 < |x| := abs_pos.mpr (div_ne_zero (mul_ne_zero hL.ne' hy0) (by norm_num))
    have hsin_abs : |x| - |x| ^ 3 / 4 ≤ Real.sin |x| := by
      have h := Real.sin_gt_sub_cube hx_pos
      have hx3 : 0 ≤ |x| ^ 3 := by positivity
      linarith
    have hdiv : 5 / 6 ≤ Real.sin |x| / |x| := by
      rw [le_div_iff₀ hx_pos]
      have hx2 : |x| ^ 2 ≤ 25 / 64 := by nlinarith [hx_abs, hx_pos]
      nlinarith
    have hsin_eq : (Real.sin x / x) ^ 2 = (Real.sin |x| / |x|) ^ 2 := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, neg_div_neg_eq]
    rw [hsin_eq]
    nlinarith

lemma fejerK_norm_le_exp {L : ℝ} (hL : 0 < L) (w : ℂ) :
    ‖fejerK L w‖ ≤ Real.exp (L * |w.re|) := by
  by_cases hw : w = 0
  · simp [fejerK, hw]
  · simp only [fejerK, if_neg hw, norm_pow]
    rw [fejer_ratio_eq_integral hL hw, norm_mul]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    have hint_le : ‖∫ u in (-1 : ℝ)..1, Complex.exp ((u : ℂ) * ((L : ℂ) * w / 2))‖ ≤
        2 * Real.exp (L * |w.re| / 2) := by
      have hbd : ∀ u ∈ Set.uIoc (-1 : ℝ) 1,
          ‖Complex.exp ((u : ℂ) * ((L : ℂ) * w / 2))‖ ≤ Real.exp (L * |w.re| / 2) := by
        intro u hu
        rw [Set.uIoc_of_le (by norm_num)] at hu
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : ((u : ℂ) * ((L : ℂ) * w / 2)).re = u * (L * w.re / 2) := by simp
        rw [hre]
        have habs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2⟩
        calc u * (L * w.re / 2) ≤ |u * (L * w.re / 2)| := le_abs_self _
          _ = |u| * (L * |w.re| / 2) := by
              rw [abs_mul, abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 1 * (L * |w.re| / 2) := mul_le_mul_of_nonneg_right habs (by positivity)
          _ = L * |w.re| / 2 := one_mul _
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      norm_num at h
      linarith
    have hrad : (1 / 2 : ℝ) * ‖∫ u in (-1 : ℝ)..1, Complex.exp ((u : ℂ) * ((L : ℂ) * w / 2))‖ ≤
        Real.exp (L * |w.re| / 2) := by linarith
    have hsq : ((1 / 2 : ℝ) * ‖∫ u in (-1 : ℝ)..1, Complex.exp ((u : ℂ) * ((L : ℂ) * w / 2))‖) ^ 2 ≤
        Real.exp (L * |w.re| / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrad 2
    rw [← Real.exp_nat_mul] at hsq
    have hexp_eq : ((2 : ℕ) : ℝ) * (L * |w.re| / 2) = L * |w.re| := by push_cast; ring
    rw [hexp_eq] at hsq
    exact hsq

lemma fejerK_norm_le_div {L : ℝ} (hL : 0 < L) {w : ℂ} (hy : w.im ≠ 0) :
    ‖fejerK L w‖ ≤ 4 * Real.exp (L * |w.re|) / (L ^ 2 * w.im ^ 2) := by
  have hw : w ≠ 0 := fun h => hy (by rw [h]; simp)
  simp only [fejerK, if_neg hw, norm_pow, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hL.le]
  have hnum : ‖Complex.exp ((L : ℂ) * w / 2) - Complex.exp (-(L : ℂ) * w / 2)‖ ≤
      2 * Real.exp (L * |w.re| / 2) := by
    have h1 : ‖Complex.exp ((L : ℂ) * w / 2)‖ ≤ Real.exp (L * |w.re| / 2) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have : ((L : ℂ) * w / 2).re = L * w.re / 2 := by simp
      rw [this]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hL.le) (by norm_num)
    have h2 : ‖Complex.exp (-(L : ℂ) * w / 2)‖ ≤ Real.exp (L * |w.re| / 2) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have : (-(L : ℂ) * w / 2).re = L * (-w.re) / 2 := by simp
      rw [this]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_abs _) hL.le) (by norm_num)
    exact (norm_sub_le _ _).trans (by linarith)
  have hden : L * |w.im| ≤ L * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w) hL.le
  have hden_pos : 0 < L * |w.im| := mul_pos hL (abs_pos.mpr hy)
  have hfrac : ‖Complex.exp ((L : ℂ) * w / 2) - Complex.exp (-(L : ℂ) * w / 2)‖ / (L * ‖w‖) ≤
      (2 * Real.exp (L * |w.re| / 2)) / (L * |w.im|) := by
    calc ‖Complex.exp ((L : ℂ) * w / 2) - Complex.exp (-(L : ℂ) * w / 2)‖ / (L * ‖w‖)
        ≤ (2 * Real.exp (L * |w.re| / 2)) / (L * ‖w‖) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (2 * Real.exp (L * |w.re| / 2)) / (L * |w.im|) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden
  have hsq := pow_le_pow_left₀ (by positivity) hfrac 2
  calc (‖Complex.exp ((L : ℂ) * w / 2) - Complex.exp (-(L : ℂ) * w / 2)‖ / (L * ‖w‖)) ^ 2
      ≤ ((2 * Real.exp (L * |w.re| / 2)) / (L * |w.im|)) ^ 2 := hsq
    _ = 4 * Real.exp (L * |w.re|) / (L ^ 2 * w.im ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul]
        have : (2 : ℕ) * (L * |w.re| / 2) = L * |w.re| := by push_cast; ring
        rw [this]; ring

/-- Uniform combined bound `‖fejerK L w‖ ≤ 5 * exp (L * |w.re|) / (1 + L^2 * w.im^2)`. -/
lemma fejerK_norm_le_comb {L : ℝ} (hL : 0 < L) (w : ℂ) :
    ‖fejerK L w‖ ≤ 5 * Real.exp (L * |w.re|) / (1 + L ^ 2 * w.im ^ 2) := by
  have h1 := fejerK_norm_le_exp hL w
  have hexp : 0 < Real.exp (L * |w.re|) := Real.exp_pos _
  by_cases hy : w.im = 0
  · rw [hy]; norm_num; linarith
  · have h2 := fejerK_norm_le_div hL hy
    have hden : 0 < 1 + L ^ 2 * w.im ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    have hmul2 : ‖fejerK L w‖ * (L ^ 2 * w.im ^ 2) ≤ 4 * Real.exp (L * |w.re|) :=
      (le_div_iff₀ (by positivity : 0 < L ^ 2 * w.im ^ 2)).mp h2
    linarith

/-- Helper: `∫ y in (-R)..R, 1 / (x + y * I)^2 = I / (x + R * I) - I / (x - R * I)` for `x ≠ 0`. -/
private lemma integral_inv_sq_line {x : ℝ} (hx : x ≠ 0) (R : ℝ) :
    ∫ y in (-R)..R, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 =
      Complex.I / ((x : ℂ) + (R : ℂ) * Complex.I) - Complex.I / ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) := by
  have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; exact hx this
  have hd : ∀ y ∈ Set.uIcc (-R) R,
      HasDerivAt (fun t : ℝ => Complex.I / ((x : ℂ) + (t : ℂ) * Complex.I))
        ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
    have h2 : HasDerivAt (fun t : ℝ => ((x : ℂ) + (t : ℂ) * Complex.I)⁻¹)
        (-Complex.I / ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) y := h1.inv (hne y)
    have h3 := h2.const_mul Complex.I
    refine (by simpa [div_eq_mul_inv] using h3 : HasDerivAt (fun t : ℝ => Complex.I / ((x : ℂ) + (t : ℂ) * Complex.I))
      (Complex.I * (-Complex.I / ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)) y).congr_deriv ?_
    have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [mul_div_assoc', hI2]
  have hint : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) volume (-R) R := by
    have hcont : Continuous (fun y : ℝ => (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) :=
      continuous_const.div (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2))
        (fun y => pow_ne_zero 2 (hne y))
    exact hcont.intervalIntegrable _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

/-- Helper: `∫ y in (-R)..R, 1 / (x + y * I) = (2 * Real.arctan (R / x) : ℂ)` for `x ≠ 0`. -/
private lemma integral_inv_line {x : ℝ} (hx : x ≠ 0) (R : ℝ) :
    ∫ y in (-R)..R, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((2 * Real.arctan (R / x) : ℝ) : ℂ) := by
  have hne : ∀ y : ℝ, x ^ 2 + y ^ 2 ≠ 0 := fun y => by positivity
  have hsplit : ∀ y : ℝ, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro y
    have hzc : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; exact hx this
    rw [div_eq_iff hzc]
    have hmul : (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I) *
        ((x : ℂ) + (y : ℂ) * Complex.I) =
        (((x * x + y * y) / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + (((x * y - y * x) / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [hI2]; ring
    rw [hmul]
    have h1 : (x * x + y * y) / (x ^ 2 + y ^ 2) = 1 := by field_simp [hne y]
    have h2 : (x * y - y * x) / (x ^ 2 + y ^ 2) = 0 := by ring
    rw [h1, h2]; simp
  simp_rw [hsplit]
  have hc1 : Continuous (fun y : ℝ => x / (x ^ 2 + y ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) hne
  have hc2 : Continuous (fun y : ℝ => -y / (x ^ 2 + y ^ 2)) :=
    continuous_neg.div (continuous_const.add (continuous_pow 2)) hne
  have hi1 : IntervalIntegrable (fun y : ℝ => ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-R) R :=
    (Complex.continuous_ofReal.comp hc1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y : ℝ => ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I) volume (-R) R :=
    ((Complex.continuous_ofReal.comp hc2).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  -- Odd part vanishes on [-R, R]
  have hodd : ∫ y in (-R)..R, (-y / (x ^ 2 + y ^ 2)) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (fun y : ℝ => -y / (x ^ 2 + y ^ 2)) (a := -R) (b := R)
    simp only [neg_neg, neg_sq] at hcomp
    have hneg : ∫ y in (-R)..R, y / (x ^ 2 + y ^ 2) = -(∫ y in (-R)..R, (-y / (x ^ 2 + y ^ 2))) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext y; ring
    linarith
  -- Real part = 2 * arctan (R / x)
  have hre : ∫ y in (-R)..R, (x / (x ^ 2 + y ^ 2)) = 2 * Real.arctan (R / x) := by
    have hd : ∀ y ∈ Set.uIcc (-R) R, HasDerivAt (fun t : ℝ => Real.arctan (t / x)) (x / (x ^ 2 + y ^ 2)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => t / x) (1 / x) y := by
        simpa using (hasDerivAt_id y).div_const x
      have h2 := (Real.hasDerivAt_arctan (y / x)).comp y h1
      refine h2.congr_deriv ?_
      have hx2 : x ^ 2 + y ^ 2 ≠ 0 := hne y
      field_simp [hx, hx2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.intervalIntegrable _ _)]
    rw [neg_div, Real.arctan_neg]
    ring
  rw [hre, hodd]
  simp

/-- Contour integral `∫_{-∞}^∞ e^{a(c + iy)} / (c + iy)^2 dy = 0` for `a ≤ 0, c > 0`. -/
lemma integral_cexp_div_sq_of_nonpos {a c : ℝ} (ha : a ≤ 0) (hc : 0 < c) :
    ∫ y : ℝ, Complex.exp ((a : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) /
      ((c : ℂ) + (y : ℂ) * Complex.I) ^ 2 = 0 := by
  let F : ℂ → ℂ := fun w => Complex.exp ((a : ℂ) * w) / w ^ 2
  have hF_norm : ∀ w : ℂ, 0 < w.re → ‖F w‖ ≤ 1 / (w.re ^ 2 + w.im ^ 2) := by
    intro w hw
    dsimp [F]
    rw [norm_div, Complex.norm_exp, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    have hre : ((a : ℂ) * w).re = a * w.re := by simp
    rw [hre]
    have hexp : Real.exp (a * w.re) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha hw.le)
    have hden : 0 ≤ w.re ^ 2 + w.im ^ 2 := by positivity
    exact div_le_div_of_nonneg_right hexp hden
  have hF_int : ∀ M : ℝ, 0 < M → Integrable (fun y : ℝ => F ((M : ℂ) + (y : ℂ) * Complex.I)) volume := by
    intro M hM
    have hdom : Integrable (fun y : ℝ => 1 / (M ^ 2 + y ^ 2)) volume := by
      have h := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hM.ne')
      exact (h.const_mul (1 / M ^ 2)).congr (Filter.Eventually.of_forall fun y => by
        field_simp [hM.ne'])
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hne : ∀ y : ℝ, (M : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h => by
        have := congrArg Complex.re h; simp at this; linarith
      exact ((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).div
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2) (fun y => pow_ne_zero 2 (hne y))).aestronglyMeasurable
    · simpa using hF_norm ((M : ℂ) + (y : ℂ) * Complex.I) (by simp; linarith)
  -- For every M > c, shift line from c to M via rectangle [c, M] × [-R, R], let R → ∞
  have hshift : ∀ M : ℝ, c < M →
      ∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I) = ∫ y : ℝ, F ((M : ℂ) + (y : ℂ) * Complex.I) := by
    intro M hM
    have hM0 : 0 < M := lt_trans hc hM
    have hrect : ∀ R : ℝ, 0 < R →
        ((∫ x in c..M, F ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
         (∫ x in c..M, F ((x : ℂ) + (R : ℂ) * Complex.I))) +
        Complex.I * (∫ y in (-R)..R, F ((M : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, F ((c : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      intro R hR
      have hdiff : DifferentiableOn ℂ F (Set.uIcc c M ×ℂ Set.uIcc (-R) R) := by
        intro w hw
        have hre : 0 < w.re := by
          have := hw.1; rw [Set.uIcc_of_le hM.le] at this; linarith [this.1]
        have hw0 : w ≠ 0 := fun h => by rw [h] at hre; simp at hre
        have hnum : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((a : ℂ) * z)) w :=
          ((differentiableAt_const (a : ℂ)).mul differentiableAt_id).cexp
        have hden : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) w := differentiableAt_id.pow 2
        exact (hnum.div hden (pow_ne_zero 2 hw0)).differentiableWithinAt
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
        ((c : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) ((M : ℂ) + (R : ℂ) * Complex.I) (by simpa using hdiff)
      simpa [smul_eq_mul] using h0
    -- Horizontal edges vanish as R → ∞
    have hhor : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun R : ℝ => ∫ x in c..M, F ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      intro sgn hsgn
      refine squeeze_zero_norm' (a := fun R : ℝ => (M - c) / R ^ 2) ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        have hbd : ∀ x ∈ Set.uIoc c M, ‖F ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / R ^ 2 := by
          intro x hx
          rw [Set.uIoc_of_le hM.le] at hx
          have h := hF_norm ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) (by simp; linarith [hx.1])
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            zero_add] at h
          have hsq : (sgn * R) ^ 2 = R ^ 2 := by rw [mul_pow, ← sq_abs sgn, hsgn]; ring
          rw [hsq] at h
          exact h.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
        have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [abs_of_pos (sub_pos.mpr hM)] at h
        linarith [show (1 / R ^ 2) * (M - c) = (M - c) / R ^ 2 by ring]
      · simpa using (tendsto_const_nhds (x := M - c)).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hbot : Tendsto (fun R : ℝ => ∫ x in c..M, F ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa using hhor (-1) (by norm_num)
    have htop : Tendsto (fun R : ℝ => ∫ x in c..M, F ((x : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa using hhor 1 (by norm_num)
    have hright := intervalIntegral_tendsto_integral (hF_int M hM0) tendsto_neg_atTop_atBot tendsto_id
    have hleft := intervalIntegral_tendsto_integral (hF_int c hc) tendsto_neg_atTop_atBot tendsto_id
    have hlim := ((hbot.sub htop).add ((tendsto_const_nhds (x := Complex.I)).mul hright)).sub
      ((tendsto_const_nhds (x := Complex.I)).mul hleft)
    have hzero : Tendsto (fun R : ℝ =>
        ((∫ x in c..M, F ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
         (∫ x in c..M, F ((x : ℂ) + (R : ℂ) * Complex.I))) +
        Complex.I * (∫ y in (-R)..R, F ((M : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, F ((c : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR; exact (hrect R hR).symm)
    have heq := tendsto_nhds_unique hlim hzero
    simp only [sub_zero, zero_add] at heq
    exact mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp heq).symm
  -- Now bound ‖∫ F(M + iy) dy‖ ≤ π / M → 0 as M → ∞
  have hnorm_le : ∀ M : ℝ, c < M → ‖∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.pi / M := by
    intro M hM
    have hM0 : 0 < M := lt_trans hc hM
    rw [hshift M hM]
    have hdom : Integrable (fun y : ℝ => 1 / (M ^ 2 + y ^ 2)) volume := by
      have h := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hM0.ne')
      exact (h.const_mul (1 / M ^ 2)).congr (Filter.Eventually.of_forall fun y => by
        field_simp [hM0.ne'])
    have h1 := norm_integral_le_integral_norm (μ := volume) (fun y : ℝ => F ((M : ℂ) + (y : ℂ) * Complex.I))
    have h2 : ∫ y : ℝ, ‖F ((M : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ∫ y : ℝ, 1 / (M ^ 2 + y ^ 2) :=
      integral_mono (hF_int M hM0).norm hdom (fun y => by simpa using hF_norm ((M : ℂ) + (y : ℂ) * Complex.I) (by simp; linarith))
    have h3 : ∫ y : ℝ, 1 / (M ^ 2 + y ^ 2) = Real.pi / M := by
      have hcomp := Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) (M⁻¹)
      rw [inv_inv, abs_of_pos hM0, smul_eq_mul, integral_univ_inv_one_add_sq] at hcomp
      have heq : (fun y : ℝ => 1 / (M ^ 2 + y ^ 2)) = fun y : ℝ => M⁻¹ ^ 2 * (1 + (M⁻¹ * y) ^ 2)⁻¹ := by
        ext y; field_simp [hM0.ne']
      rw [heq, integral_const_mul, hcomp]
      field_simp [hM0.ne']
    linarith
  have h0 : ‖∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 0 := by
    have htend : Tendsto (fun M : ℝ => Real.pi / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact ge_of_tendsto htend (by filter_upwards [Filter.eventually_gt_atTop c] with M hM; exact hnorm_le M hM)
  exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))

/-- Contour integral `∫_{-∞}^∞ e^{a(c + iy)} / (c + iy)^2 dy = 2π a` for `a > 0, c > 0`. -/
lemma integral_cexp_div_sq_of_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ y : ℝ, Complex.exp ((a : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) /
      ((c : ℂ) + (y : ℂ) * Complex.I) ^ 2 = ((2 * Real.pi * a : ℝ) : ℂ) := by
  let F : ℂ → ℂ := fun w => Complex.exp ((a : ℂ) * w) / w ^ 2
  let Q : ℂ → ℂ := fun w => if w = 0 then (a : ℂ) ^ 2 / 2 else (Complex.exp ((a : ℂ) * w) - 1 - (a : ℂ) * w) / w ^ 2
  have hQ_eq : ∀ w : ℂ, w ≠ 0 → Q w = F w - 1 / w ^ 2 - (a : ℂ) / w := by
    intro w hw; simp only [Q, F, if_neg hw]; field_simp [hw]
  have hQ_cont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      rw [ContinuousAt]
      dsimp only [Q]
      rw [if_pos rfl]
      -- Taylor bound: ‖exp(a*z) - 1 - a*z - (a*z)^2/2‖ ≤ (‖a*z‖^3 / 6) * exp(‖a*z‖) or use NormedSpace.expSeries
      -- Use two applications of FTC: exp(u) - 1 - u = u^2 * ∫_0^1 (1 - t) exp(t*u) dt!
      have hrep : ∀ z : ℂ, z ≠ 0 → Q z = (a : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((a : ℂ) * z)) := by
        intro z hz
        simp only [Q, if_neg hz]
        set u : ℂ := (a : ℂ) * z
        have hu : u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hz
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ => (((1 - x : ℝ) : ℂ) / u + 1 / u ^ 2) * Complex.exp ((x : ℂ) * u))
              (((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * u)) t := by
          intro t _
          have h1 : HasDerivAt (fun x : ℝ => (((1 - x : ℝ) : ℂ) / u + 1 / u ^ 2)) (-(1 : ℂ) / u) t := by
            have hlin : HasDerivAt (fun x : ℝ => (1 - x : ℝ)) (-1) t := by
              simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
            have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlin).div_const u |>.add_const (1 / u ^ 2)
            simpa using hc
          have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * u)) (Complex.exp ((t : ℂ) * u) * u) t := by
            have hl : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u t := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
            have hc : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * u)) (u * Complex.exp ((t : ℂ) * u)) t := by
              simpa [Function.comp_def] using (Complex.hasDerivAt_exp ((t : ℂ) * u)).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t hl
            exact hc.congr_deriv (mul_comm _ _)
          refine (h1.mul h2).congr_deriv ?_
          field_simp [hu]; ring
        have hint : IntervalIntegrable (fun t : ℝ => ((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * u)) volume 0 1 :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
            (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        simp only [sub_self, Complex.ofReal_zero, zero_div, zero_add, Complex.ofReal_one, one_mul,
          sub_zero, zero_mul, Complex.exp_zero, mul_one]
        dsimp [u]
        field_simp [hz, Complex.ofReal_ne_zero.mpr ha.ne']
        ring
      have hlim : Tendsto (fun z : ℂ => (a : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((a : ℂ) * z)))
          (𝓝 0) (𝓝 ((a : ℂ) ^ 2 / 2)) := by
        -- Show ∫_0^1 (1 - t) exp(t a z) dt → ∫_0^1 (1 - t) dt = 1/2 by uniform convergence on [0,1]
        have hval : ((a : ℂ) ^ 2 / 2) = (a : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * 1 := by
          simp only [mul_one, intervalIntegral.integral_ofReal]
          have h1 : ∫ t in (0 : ℝ)..1, (1 - t : ℝ) = 1 / 2 := by
            have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := fun t _ => by
              have h := (hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const 2))
              refine h.congr_deriv ?_; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
            norm_num
          rw [h1]; push_cast; ring
        rw [hval]
        refine tendsto_const_nhds.mul ?_
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hcont_exp : ContinuousAt (fun z : ℂ => Complex.exp z) 0 := Complex.continuous_exp.continuousAt
        rw [Metric.continuousAt_iff] at hcont_exp
        obtain ⟨δ, hδpos, hδ⟩ := hcont_exp (ε / 2) (by linarith)
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (div_pos hδpos ha)] with z hz
        have hi_a : IntervalIntegrable (fun t : ℝ => ((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((a : ℂ) * z))) volume 0 1 :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
            (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
        have hi_b : IntervalIntegrable (fun t : ℝ => ((1 - t : ℝ) : ℂ) * (1 : ℂ)) volume 0 1 :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).intervalIntegrable _ _
        rw [dist_eq_norm, ← intervalIntegral.integral_sub hi_a hi_b]
        have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
            ‖((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((a : ℂ) * z)) - ((1 - t : ℝ) : ℂ) * 1‖ ≤ ε / 2 := by
          intro t ht
          rw [Set.uIoc_of_le (by norm_num)] at ht
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
          have htz : dist ((t : ℂ) * ((a : ℂ) * z)) 0 < δ := by
            rw [dist_zero_right, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg ha.le]
            rw [Metric.mem_ball, dist_zero_right] at hz
            calc t * (a * ‖z‖) ≤ 1 * (a * ‖z‖) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
              _ = a * ‖z‖ := one_mul _
              _ < a * (δ / a) := mul_lt_mul_of_pos_left hz ha
              _ = δ := mul_div_cancel₀ _ ha.ne'
          have hexp_lt := hδ htz
          rw [Complex.exp_zero, dist_eq_norm] at hexp_lt
          calc (1 - t) * ‖Complex.exp ((t : ℂ) * ((a : ℂ) * z)) - 1‖
              ≤ 1 * (ε / 2) := mul_le_mul (by linarith [ht.1]) hexp_lt.le (norm_nonneg _) (by norm_num)
            _ = ε / 2 := one_mul _
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
        rw [h10, mul_one] at hni
        linarith
      refine hlim.congr fun z => ?_
      by_cases hz : z = 0
      · subst hz
        rw [if_pos rfl]
        simp only [mul_zero, Complex.exp_zero, mul_one]
        have h1 : ∫ t in (0 : ℝ)..1, (1 - t : ℝ) = 1 / 2 := by
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := fun t _ => by
            have h := (hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const 2))
            refine h.congr_deriv ?_; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
          norm_num
        rw [intervalIntegral.integral_ofReal, h1]
        push_cast; ring
      · exact (hrep z hz).symm
    · have hev : Q =ᶠ[𝓝 w] fun z => (Complex.exp ((a : ℂ) * z) - 1 - (a : ℂ) * z) / z ^ 2 := by
        filter_upwards [isOpen_ne.mem_nhds hw] with z hz; simp [Q, hz]
      refine ContinuousAt.congr ?_ hev.symm
      exact (((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).sub
        (continuous_const.mul continuous_id)).continuousAt.div ((continuous_pow 2).continuousAt) (pow_ne_zero 2 hw)
  have hQ_diff : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ Q w := by
    intro w hw
    have hev : Q =ᶠ[𝓝 w] fun z => (Complex.exp ((a : ℂ) * z) - 1 - (a : ℂ) * z) / z ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hw] with z hz; simp [Q, hz]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (((((differentiableAt_const _).mul differentiableAt_id).cexp).sub (differentiableAt_const _)).sub
      ((differentiableAt_const _).mul differentiableAt_id)).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hw)
  -- Integrability of F along vertical lines x ≠ 0
  have hF_int : ∀ x : ℝ, x ≠ 0 → Integrable (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) volume := by
    intro x hx
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hdom : Integrable (fun y : ℝ => Real.exp (a * x) / (x ^ 2 + y ^ 2)) volume := by
      have h := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hx)
      exact (h.const_mul (Real.exp (a * x) / x ^ 2)).congr (Filter.Eventually.of_forall fun y => by
        field_simp [hx])
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h => by
        have := congrArg Complex.re h; simp at this; exact hx this
      exact ((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).div
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2) (fun y => pow_ne_zero 2 (hne y))).aestronglyMeasurable
    · dsimp [F]
      rw [norm_div, Complex.norm_exp, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
      have hre : ((a : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).re = a * x := by simp
      have hre2 : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
      have him2 : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [hre, hre2, him2]
  -- For every M > 0, apply Cauchy on [-M, c] × [-R, R] to Q (differentiable off {0}), let R → ∞
  have hshift : ∀ M : ℝ, 0 < M →
      (∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I)) - ((2 * Real.pi * a : ℝ) : ℂ) =
        ∫ y : ℝ, F (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    intro M hM
    have hrect : ∀ R : ℝ, 0 < R →
        ((∫ x in (-M)..c, Q ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
         (∫ x in (-M)..c, Q ((x : ℂ) + (R : ℂ) * Complex.I))) +
        Complex.I * (∫ y in (-R)..R, Q ((c : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, Q (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      intro R hR
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Q
        (((-M : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) ((c : ℂ) + (R : ℂ) * Complex.I)
        ({(0 : ℂ)} : Set ℂ) (Set.countable_singleton 0) hQ_cont.continuousOn
        (fun w hw => hQ_diff w hw.2)
      simpa [smul_eq_mul] using h0
    -- Horizontal edges vanish as R → ∞ since ‖Q(x ± iR)‖ ≤ (e^{ac} + 1 + a(M + c + R)) / R^2 = O(1/R)
    have hhor : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun R : ℝ => ∫ x in (-M)..c, Q ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      intro sgn hsgn
      refine squeeze_zero_norm' (a := fun R : ℝ => (c + M) * (Real.exp (a * c) + 1 + a * (M + c + R)) / R ^ 2) ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        have hbd : ∀ x ∈ Set.uIoc (-M) c,
            ‖Q ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤ (Real.exp (a * c) + 1 + a * (M + c + R)) / R ^ 2 := by
          intro x hx
          rw [Set.uIoc_of_le (by linarith)] at hx
          set w : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
          have hw0 : w ≠ 0 := fun h => by
            have := congrArg Complex.im h; simp [w] at this
            rcases this with hs | hR0
            · rw [hs, abs_zero] at hsgn; norm_num at hsgn
            · linarith
          simp only [Q, if_neg hw0, norm_div, norm_pow]
          have hnum : ‖Complex.exp ((a : ℂ) * w) - 1 - (a : ℂ) * w‖ ≤
              Real.exp (a * c) + 1 + a * (M + c + R) := by
            have he : ‖Complex.exp ((a : ℂ) * w)‖ ≤ Real.exp (a * c) := by
              rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
              have : ((a : ℂ) * w).re = a * x := by simp [w]
              rw [this]; exact mul_le_mul_of_nonneg_left hx.2 ha.le
            have hw_le : ‖w‖ ≤ M + c + R := by
              have h1 := Complex.norm_le_abs_re_add_abs_im w
              have hre : |w.re| ≤ M + c := by
                have hwr : w.re = x := by simp [w]
                rw [hwr]; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
              have him : |w.im| = R := by
                have hwi : w.im = sgn * R := by simp [w]
                rw [hwi, abs_mul, hsgn, one_mul, abs_of_pos hR]
              linarith
            have haw : ‖(a : ℂ) * w‖ ≤ a * (M + c + R) := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
              exact mul_le_mul_of_nonneg_left hw_le ha.le
            calc ‖Complex.exp ((a : ℂ) * w) - 1 - (a : ℂ) * w‖
                ≤ ‖Complex.exp ((a : ℂ) * w) - 1‖ + ‖(a : ℂ) * w‖ := norm_sub_le _ _
              _ ≤ (‖Complex.exp ((a : ℂ) * w)‖ + ‖(1 : ℂ)‖) + ‖(a : ℂ) * w‖ := add_le_add (norm_sub_le _ _) le_rfl
              _ ≤ Real.exp (a * c) + 1 + a * (M + c + R) := by rw [norm_one]; linarith
          have hden : R ^ 2 ≤ ‖w‖ ^ 2 := by
            have h1 : R ≤ ‖w‖ := by
              have hwi : w.im = sgn * R := by simp [w]
              have him : |w.im| = R := by rw [hwi, abs_mul, hsgn, one_mul, abs_of_pos hR]
              rw [← him]; exact Complex.abs_im_le_norm w
            exact pow_le_pow_left₀ hR.le h1 2
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [show c - -M = c + M by ring, abs_of_pos (by linarith)] at h
        linarith [show (Real.exp (a * c) + 1 + a * (M + c + R)) / R ^ 2 * (c + M) =
          (c + M) * (Real.exp (a * c) + 1 + a * (M + c + R)) / R ^ 2 by ring]
      · have hrew : (fun R : ℝ => (c + M) * (Real.exp (a * c) + 1 + a * (M + c + R)) / R ^ 2) =ᶠ[atTop]
            (fun R : ℝ => ((c + M) * (Real.exp (a * c) + 1 + a * (M + c))) / R ^ 2 + ((c + M) * a) / R) := by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
          field_simp [hR.ne']; ring
        refine Tendsto.congr' hrew.symm ?_
        rw [show (0 : ℝ) = 0 + 0 by norm_num]
        exact ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add
          (tendsto_const_nhds.div_atTop tendsto_id))
    -- Vertical lines: Q(x + iy) = F(x + iy) - 1/(x+iy)^2 - a/(x+iy)
    have hvert : ∀ x : ℝ, x ≠ 0 → ∀ R : ℝ,
        ∫ y in (-R)..R, Q ((x : ℂ) + (y : ℂ) * Complex.I) =
          (∫ y in (-R)..R, F ((x : ℂ) + (y : ℂ) * Complex.I)) -
          (Complex.I / ((x : ℂ) + (R : ℂ) * Complex.I) - Complex.I / ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (a : ℂ) * ((2 * Real.arctan (R / x) : ℝ) : ℂ) := by
      intro x hx R
      have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h => by
        have := congrArg Complex.re h; simp at this; exact hx this
      have hcongr : ∫ y in (-R)..R, Q ((x : ℂ) + (y : ℂ) * Complex.I) =
          ∫ y in (-R)..R, (F ((x : ℂ) + (y : ℂ) * Complex.I) -
            (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 -
            (a : ℂ) * ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I))) := by
        apply intervalIntegral.integral_congr; intro y _
        dsimp only
        rw [hQ_eq _ (hne y)]; ring
      rw [hcongr]
      have hF_ii : IntervalIntegrable (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) volume (-R) R :=
        (hF_int x hx).intervalIntegrable
      have h1_ii : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) volume (-R) R :=
        (continuous_const.div ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2)
          (fun y => pow_ne_zero 2 (hne y))).intervalIntegrable _ _
      have h2_ii : IntervalIntegrable (fun y : ℝ => (a : ℂ) * ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I))) volume (-R) R :=
        (continuous_const.mul (continuous_const.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) hne)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hF_ii.sub h1_ii) h2_ii, intervalIntegral.integral_sub hF_ii h1_ii,
        intervalIntegral.integral_const_mul, integral_inv_sq_line hx R, integral_inv_line hx R]
    -- Limits of the right (x = c > 0) and left (x = -M < 0) vertical integrals
    have hinv_zero : ∀ x : ℝ, ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun R : ℝ => Complex.I / ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      intro x sgn hsgn
      refine squeeze_zero_norm' (a := fun R : ℝ => 1 / R) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      rw [norm_div, Complex.norm_I]
      have him : R ≤ ‖(x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I‖ := by
        have h := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)
        have hwi : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I).im = sgn * R := by simp
        rw [hwi, abs_mul, hsgn, one_mul, abs_of_pos hR] at h
        exact h
      exact one_div_le_one_div_of_le hR him
    have hright_lim : Tendsto (fun R : ℝ => ∫ y in (-R)..R, Q ((c : ℂ) + (y : ℂ) * Complex.I)) atTop
        (𝓝 ((∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I)) - (a : ℂ) * ((Real.pi : ℝ) : ℂ))) := by
      simp_rw [hvert c hc.ne']
      have hF := intervalIntegral_tendsto_integral (hF_int c hc.ne') tendsto_neg_atTop_atBot tendsto_id
      have hi1 := (hinv_zero c 1 (by norm_num)).sub (hinv_zero c (-1) (by norm_num))
      have harct : Tendsto (fun R : ℝ => ((2 * Real.arctan (R / c) : ℝ) : ℂ)) atTop (𝓝 ((Real.pi : ℝ) : ℂ)) := by
        have h1 : Tendsto (fun R : ℝ => R / c) atTop atTop :=
          Filter.Tendsto.atTop_div_const hc tendsto_id
        have h2 : Tendsto (fun R : ℝ => 2 * Real.arctan (R / c)) atTop (𝓝 (2 * (Real.pi / 2))) :=
          tendsto_const_nhds.mul ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1)
        rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] at h2
        exact (Complex.continuous_ofReal.tendsto _).comp h2
      have htot := (hF.sub (by simpa using hi1)).sub ((tendsto_const_nhds (x := (a : ℂ))).mul harct)
      simpa using htot
    have hleft_lim : Tendsto (fun R : ℝ => ∫ y in (-R)..R, Q (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop
        (𝓝 ((∫ y : ℝ, F (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)) - (a : ℂ) * ((-Real.pi : ℝ) : ℂ))) := by
      simp_rw [hvert (-M) (neg_ne_zero.mpr hM.ne')]
      have hF := intervalIntegral_tendsto_integral (hF_int (-M) (neg_ne_zero.mpr hM.ne')) tendsto_neg_atTop_atBot tendsto_id
      have hi1 := (hinv_zero (-M) 1 (by norm_num)).sub (hinv_zero (-M) (-1) (by norm_num))
      have harct : Tendsto (fun R : ℝ => ((2 * Real.arctan (R / (-M)) : ℝ) : ℂ)) atTop (𝓝 ((-Real.pi : ℝ) : ℂ)) := by
        have h1 : Tendsto (fun R : ℝ => R / (-M)) atTop atBot := by
          have : (fun R : ℝ => R / (-M)) = fun R : ℝ => -(R / M) := by ext R; ring
          rw [this]; exact tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_div_const hM tendsto_id)
        have h2 : Tendsto (fun R : ℝ => 2 * Real.arctan (R / (-M))) atTop (𝓝 (2 * (-(Real.pi / 2)))) :=
          tendsto_const_nhds.mul ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1)
        rw [show (2 : ℝ) * (-(Real.pi / 2)) = -Real.pi by ring] at h2
        exact (Complex.continuous_ofReal.tendsto _).comp h2
      have htot := (hF.sub (by simpa using hi1)).sub ((tendsto_const_nhds (x := (a : ℂ))).mul harct)
      simpa using htot
    have hbot : Tendsto (fun R : ℝ => ∫ x in (-M)..c, Q ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa using hhor (-1) (by norm_num)
    have htop : Tendsto (fun R : ℝ => ∫ x in (-M)..c, Q ((x : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa using hhor 1 (by norm_num)
    have hlim := ((hbot.sub htop).add ((tendsto_const_nhds (x := Complex.I)).mul hright_lim)).sub
      ((tendsto_const_nhds (x := Complex.I)).mul hleft_lim)
    have hzero : Tendsto (fun R : ℝ =>
        ((∫ x in (-M)..c, Q ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
         (∫ x in (-M)..c, Q ((x : ℂ) + (R : ℂ) * Complex.I))) +
        Complex.I * (∫ y in (-R)..R, Q ((c : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, Q (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR; exact (hrect R hR).symm)
    have heq := tendsto_nhds_unique hlim hzero
    simp only [sub_zero, zero_add] at heq
    have hcancel := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp heq)
    push_cast at hcancel ⊢
    linear_combination hcancel
  -- Now bound ‖∫ F(-M + iy) dy‖ ≤ e^{-a M} * (π / M) → 0 as M → ∞
  have hnorm_le : ∀ M : ℝ, 0 < M →
      ‖(∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I)) - ((2 * Real.pi * a : ℝ) : ℂ)‖ ≤
        Real.exp (-a * M) * (Real.pi / M) := by
    intro M hM
    rw [hshift M hM]
    have hdom : Integrable (fun y : ℝ => Real.exp (-a * M) / (M ^ 2 + y ^ 2)) volume := by
      have h := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hM.ne')
      exact (h.const_mul (Real.exp (-a * M) / M ^ 2)).congr (Filter.Eventually.of_forall fun y => by
        field_simp [hM.ne'])
    have h1 := norm_integral_le_integral_norm (μ := volume) (fun y : ℝ => F (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    have h2 : ∫ y : ℝ, ‖F (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        ∫ y : ℝ, Real.exp (-a * M) / (M ^ 2 + y ^ 2) := by
      refine integral_mono (hF_int (-M) (neg_ne_zero.mpr hM.ne')).norm hdom fun y => ?_
      dsimp [F]
      rw [norm_div, Complex.norm_exp, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : ((a : ℂ) * (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -a * M := by simp
      have hre2 : (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -M := by simp
      have him2 : (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [hre, hre2, him2, ← sq, ← sq, neg_sq]
    have h3 : ∫ y : ℝ, Real.exp (-a * M) / (M ^ 2 + y ^ 2) = Real.exp (-a * M) * (Real.pi / M) := by
      have hcomp := Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) (M⁻¹)
      rw [inv_inv, abs_of_pos hM, smul_eq_mul, integral_univ_inv_one_add_sq] at hcomp
      have heq : (fun y : ℝ => Real.exp (-a * M) / (M ^ 2 + y ^ 2)) =
          fun y : ℝ => (Real.exp (-a * M) * M⁻¹ ^ 2) * (1 + (M⁻¹ * y) ^ 2)⁻¹ := by
        ext y; field_simp [hM.ne']
      rw [heq, integral_const_mul, hcomp]
      field_simp [hM.ne']
    linarith
  have h0 : ‖(∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I)) - ((2 * Real.pi * a : ℝ) : ℂ)‖ ≤ 0 := by
    have htend : Tendsto (fun M : ℝ => Real.exp (-a * M) * (Real.pi / M)) atTop (𝓝 (0 * 0)) := by
      have h1 : Tendsto (fun M : ℝ => Real.exp (-a * M)) atTop (𝓝 0) := by
        have : Tendsto (fun M : ℝ => (-a) * M) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
        exact Real.tendsto_exp_atBot.comp this
      exact h1.mul (tendsto_const_nhds.div_atTop tendsto_id)
    rw [mul_zero] at htend
    exact ge_of_tendsto htend (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM; exact hnorm_le M hM)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

/-- Exact Fourier evaluation of the shifted Fejér kernel for `L > 0, c > 0, u > 0`. -/
lemma fejerK_fourier_eval {L c u : ℝ} (hL : 0 < L) (hc : 0 < c) (hu : 0 < u) :
    ∫ y : ℝ, Complex.exp (-(u : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) *
      fejerK L ((c : ℂ) + (y : ℂ) * Complex.I) =
      (((2 * Real.pi / L) * max 0 (1 - u / L) : ℝ) : ℂ) := by
  have hne : ∀ y : ℝ, (c : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hexp_eq : ∀ y : ℝ,
      Complex.exp (-(u : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) * fejerK L ((c : ℂ) + (y : ℂ) * Complex.I) =
      ((1 / (L : ℂ) ^ 2)) * (
        Complex.exp (((L - u : ℝ) : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ 2 -
        2 * (Complex.exp (((-u : ℝ) : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ 2) +
        Complex.exp (((-(L + u) : ℝ) : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ 2) := by
    intro y
    set w : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
    have hne_w : w ≠ 0 := hne y
    dsimp only [fejerK]
    rw [if_neg hne_w, div_pow, mul_pow, sub_sq]
    have hsq1 : Complex.exp ((L : ℂ) * w / 2) ^ 2 = Complex.exp ((L : ℂ) * w) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have hsq2 : Complex.exp ((L : ℂ) * w / 2) * Complex.exp (-(L : ℂ) * w / 2) = 1 := by
      rw [← Complex.exp_add]
      have : (L : ℂ) * w / 2 + -(L : ℂ) * w / 2 = 0 := by ring
      rw [this, Complex.exp_zero]
    have hsq3 : Complex.exp (-(L : ℂ) * w / 2) ^ 2 = Complex.exp (-(L : ℂ) * w) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    rw [hsq1, mul_assoc, hsq2, mul_one, hsq3]
    have hmul : ∀ b : ℝ, Complex.exp (-(u : ℂ) * w) * Complex.exp ((b : ℂ) * w) =
        Complex.exp (((b - u : ℝ) : ℂ) * w) := fun b => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he1 : Complex.exp (-(u : ℂ) * w) * Complex.exp ((L : ℂ) * w) =
        Complex.exp (((L - u : ℝ) : ℂ) * w) := hmul L
    have he3 : Complex.exp (-(u : ℂ) * w) * Complex.exp (-(L : ℂ) * w) =
        Complex.exp (((-(L + u) : ℝ) : ℂ) * w) := by
      have := hmul (-L)
      push_cast at this ⊢
      have h1 : -(u : ℂ) * w + -(L : ℂ) * w = -(L : ℂ) * w - (u : ℂ) * w := by ring
      rw [← Complex.exp_add]
      congr 1; ring
    have hstep : Complex.exp (-(u : ℂ) * w) * (Complex.exp ((L : ℂ) * w) - 2 + Complex.exp (-(L : ℂ) * w)) =
        Complex.exp (((L - u : ℝ) : ℂ) * w) - 2 * Complex.exp (((-u : ℝ) : ℂ) * w) +
          Complex.exp (((-(L + u) : ℝ) : ℂ) * w) := by
      rw [mul_add, mul_sub, he1, he3]
      push_cast; ring
    rw [show Complex.exp (-(u : ℂ) * w) * ((Complex.exp ((L : ℂ) * w) - 2 + Complex.exp (-(L : ℂ) * w)) / ((L : ℂ) ^ 2 * w ^ 2)) =
      (Complex.exp (-(u : ℂ) * w) * (Complex.exp ((L : ℂ) * w) - 2 + Complex.exp (-(L : ℂ) * w))) / ((L : ℂ) ^ 2 * w ^ 2) by ring]
    rw [hstep]
    field_simp [hLne, hne_w]
  have hint_a : ∀ a : ℝ, Integrable (fun y : ℝ =>
      Complex.exp ((a : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ 2) volume := by
    intro a
    have hdom : Integrable (fun y : ℝ => Real.exp (a * c) / (c ^ 2 + y ^ 2)) volume := by
      have h := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
      exact (h.const_mul (Real.exp (a * c) / c ^ 2)).congr (Filter.Eventually.of_forall fun y => by
        field_simp [hc.ne'])
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).div
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2) (fun y => pow_ne_zero 2 (hne y))).aestronglyMeasurable
    · rw [norm_div, Complex.norm_exp, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
      have hre : ((a : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)).re = a * c := by simp
      have hre2 : ((c : ℂ) + (y : ℂ) * Complex.I).re = c := by simp
      have him2 : ((c : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [hre, hre2, him2]
  simp_rw [hexp_eq]
  rw [integral_const_mul]
  let f1 : ℝ → ℂ := fun y => Complex.exp (((L - u : ℝ) : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ 2
  let f2 : ℝ → ℂ := fun y => 2 * (Complex.exp (((-u : ℝ) : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ 2)
  let f3 : ℝ → ℂ := fun y => Complex.exp (((-(L + u) : ℝ) : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ 2
  have hf1 : Integrable f1 volume := hint_a (L - u)
  have hf2 : Integrable f2 volume := (hint_a (-u)).const_mul 2
  have hf3 : Integrable f3 volume := hint_a (-(L + u))
  have hsplit_int : ∫ y : ℝ, (f1 y - f2 y) + f3 y = (∫ y : ℝ, f1 y) - (∫ y : ℝ, f2 y) + (∫ y : ℝ, f3 y) := by
    have h12 : Integrable (fun y : ℝ => f1 y - f2 y) volume := hf1.sub hf2
    rw [integral_add h12 hf3, integral_sub hf1 hf2]
  change ((1 / (L : ℂ) ^ 2)) * (∫ y : ℝ, (f1 y - f2 y) + f3 y) = _
  rw [hsplit_int]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul]
  rw [integral_cexp_div_sq_of_nonpos (by linarith : -u ≤ 0) hc,
    integral_cexp_div_sq_of_nonpos (by linarith : -(L + u) ≤ 0) hc]
  simp only [mul_zero, sub_zero, add_zero]
  by_cases hLu : 0 < L - u
  · rw [integral_cexp_div_sq_of_pos hLu hc]
    have hmax : max (0 : ℝ) (1 - u / L) = 1 - u / L :=
      max_eq_right (by rw [sub_nonneg, div_le_one hL]; linarith)
    rw [hmax]; push_cast; field_simp [hLne]
  · rw [integral_cexp_div_sq_of_nonpos (not_lt.mp hLu) hc, mul_zero]
    have hmax : max (0 : ℝ) (1 - u / L) = 0 :=
      max_eq_left (by rw [sub_nonpos, one_le_div hL]; linarith)
    rw [hmax]; simp

end OMA.FejerZeroCount273412


namespace OMA.ShortZeroCount273412

open Complex Filter Topology MeasureTheory OMA.ZetaStrip273412 OMA.FejerZeroCount273412

/-- Holomorphic continuation of `ζ'/ζ + 1/(z - 1)` to the entire half-plane `{Re z > 1/2}`
under RH, expressed via `xi'/xi` and `digamma`. -/
noncomputable def holoLogDeriv (z : ℂ) : ℂ :=
  deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z - 1 / z +
    Complex.log (Real.pi : ℂ) / 2 - Complex.digamma (z / 2) / 2

lemma holoLogDeriv_eq_zeta (hRH : RiemannHypothesis) {z : ℂ} (hz : 1 / 2 < z.re) (hz1 : z ≠ 1) :
    holoLogDeriv z = deriv riemannZeta z / riemannZeta z + 1 / (z - 1) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; norm_num at hz
  have hG : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := fun m hm => by
    have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hζ := zeta_ne_zero_of_half_lt hRH hz
  have hQT := OMA.RobinHadamard.QT hz0 hz1 hG hζ
  unfold holoLogDeriv
  linear_combination hQT

lemma holoLogDeriv_differentiableAt (hRH : RiemannHypothesis) {z : ℂ} (hz : 1 / 2 < z.re) :
    DifferentiableAt ℂ holoLogDeriv z := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; norm_num at hz
  have hxi_ne : OMA.RobinHadamard.xi z ≠ 0 := xi_ne_zero_of_half_lt hRH hz
  have hxi_an : AnalyticAt ℂ OMA.RobinHadamard.xi z :=
    (OMA.RobinHadamard.QaM.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
  have hd_xi : DifferentiableAt ℂ (deriv OMA.RobinHadamard.xi) z := hxi_an.deriv.differentiableAt
  have h1 : DifferentiableAt ℂ (fun w => deriv OMA.RobinHadamard.xi w / OMA.RobinHadamard.xi w) z :=
    hd_xi.div (OMA.RobinHadamard.QaM z) hxi_ne
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) / w) z :=
    (differentiableAt_const _).div differentiableAt_id hz0
  have hG_re : 0 < (z / 2).re := by simp; linarith
  have hG_ne : Complex.Gamma (z / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hG_re
  have hG_an : AnalyticAt ℂ Complex.Gamma (z / 2) := by
    have hdiff_on : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := fun w hw =>
      (Complex.differentiableAt_Gamma w fun m hm => by
        have hw' : 0 < w.re := hw
        have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
    exact (hdiff_on.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) (z / 2) hG_re
  have hd_dig : DifferentiableAt ℂ Complex.digamma (z / 2) := by
    have hfun : Complex.digamma = fun w => deriv Complex.Gamma w / Complex.Gamma w := by
      ext w; simp [Complex.digamma, logDeriv_apply]
    rw [hfun]
    exact hG_an.deriv.differentiableAt.div hG_an.differentiableAt hG_ne
  have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.digamma (w / 2) / 2) z := by
    have hcomp : DifferentiableAt ℂ (Complex.digamma ∘ fun w : ℂ => w / 2) z :=
      hd_dig.comp z (differentiableAt_id.div_const 2)
    exact hcomp.div_const 2
  unfold holoLogDeriv
  exact ((h1.sub h2).add (differentiableAt_const _)).sub h3

/-- Elementary bound `Real.log (a + m + 11) ≤ Real.log (a + 10) * (1 + 4 * (m : ℝ) ^ (1 / 2 : ℝ))`
for `0 ≤ a` and `1 ≤ m`. -/
private lemma log_shift_le {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    Real.log (a + (m : ℝ) + 11) ≤ Real.log (a + 10) * (1 + 4 * (m : ℝ) ^ (1 / 2 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h10 : (1 : ℝ) ≤ Real.log (a + 10) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hprod : a + (m : ℝ) + 11 ≤ (a + 10) * ((m : ℝ) + 2) := by nlinarith
  have hlog : Real.log (a + (m : ℝ) + 11) ≤ Real.log (a + 10) + Real.log ((m : ℝ) + 2) := by
    calc Real.log (a + (m : ℝ) + 11) ≤ Real.log ((a + 10) * ((m : ℝ) + 2)) :=
          Real.log_le_log (by linarith) hprod
      _ = Real.log (a + 10) + Real.log ((m : ℝ) + 2) :=
          Real.log_mul (by linarith) (by linarith)
  have hlogm : Real.log ((m : ℝ) + 2) ≤ 4 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((m : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have h3 : (m : ℝ) + 2 ≤ 4 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      calc Real.sqrt ((m : ℝ) + 2) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt h3
        _ = 2 * Real.sqrt (m : ℝ) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have h1 : Real.log (((m : ℝ) + 2) ^ (1 / 2 : ℝ)) ≤ ((m : ℝ) + 2) ^ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  have hrp_nn : 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  nlinarith

/-- Bound on the difference `xi'/xi(z) - xi'/xi(2 + i Im z)` for `1/2 < z.re ≤ 2`. -/
private lemma xi_logDeriv_diff_bound (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hQbr : ∀ t : ℝ, ∀ F : Finset ℂ, (∀ ρ ∈ F, |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ C₀ * Real.log (|t| + 10))
    {z : ℂ} (hz1 : 1 / 2 < z.re) (hz2 : z.re ≤ 2) :
    ‖deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z -
      deriv OMA.RobinHadamard.xi ((2 : ℂ) + (z.im : ℂ) * Complex.I) /
        OMA.RobinHadamard.xi ((2 : ℂ) + (z.im : ℂ) * Complex.I)‖ ≤
      (C₀ + 24 * C₀ * (∑' m : ℕ, ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)))) *
        Real.log (|z.im| + 10) / (z.re - 1 / 2) := by
  set Cp : ℝ := ∑' m : ℕ, ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))
  have hCp_sum : Summable (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
    have h := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    exact (summable_nat_add_iff 1).mpr h
  have hCp_nn : 0 ≤ Cp := tsum_nonneg fun _ => by positivity
  set δ : ℝ := z.re - 1 / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ 3 / 2 := by dsimp [δ]; linarith
  have hδ_le : δ ≤ 3 / 2 := by dsimp [δ]; linarith
  have hlog10 : 1 ≤ Real.log (|z.im| + 10) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg z.im])]
    linarith [Real.exp_one_lt_d9, abs_nonneg z.im]
  -- Compare deriv xi z / xi z with deriv xi z₂ / xi z₂ where z₂ = 2 + z.im * I
  set z₂ : ℂ := (2 : ℂ) + (z.im : ℂ) * Complex.I
  have hxi_z : OMA.RobinHadamard.xi z ≠ 0 := xi_ne_zero_of_half_lt hRH hz1
  have hxi_z₂ : OMA.RobinHadamard.xi z₂ ≠ 0 := xi_ne_zero_of_half_lt hRH (by simp [z₂]; norm_num)
  have hdiff_xi : deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z -
      deriv OMA.RobinHadamard.xi z₂ / OMA.RobinHadamard.xi z₂ =
      ∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ))) := by
    rw [OMA.RobinHadamard.QaW hxi_z, OMA.RobinHadamard.QaW hxi_z₂]
    have hsub := (OMA.RobinHadamard.Qao z).tsum_sub (OMA.RobinHadamard.Qao z₂)
    have hEq : (deriv OMA.RobinHadamard.xi 0 + ∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)) -
        (deriv OMA.RobinHadamard.xi 0 + ∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (z₂ - ρ) + 1 / ρ)) =
        ∑' ρ : ℂ, ((OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (z - ρ) + 1 / ρ) -
          (OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (z₂ - ρ) + 1 / ρ)) := by
      rw [add_sub_add_left_eq_sub, ← hsub]
    rw [hEq]
    congr 1; ext ρ
    by_cases hm : OMA.RobinHadamard.Qa ρ = 0
    · simp [hm]
    · have hρre : ρ.re = 1 / 2 := OMA.RobinHadamard.Qo hRH ((OMA.RobinHadamard.Qk ρ).mp (Nat.pos_of_ne_zero hm))
      have hzρ : z - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hρre] at this; linarith
      have hz₂ρ : z₂ - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z₂, hρre] at this; linarith
      have hzz : z₂ - z = ((2 - z.re : ℝ) : ℂ) := Complex.ext (by simp [z₂]) (by simp [z₂])
      rw [← hzz]
      field_simp [hzρ, hz₂ρ]
      ring
  -- Bound the norm of the tsum over ρ by finite shells
  have hsum_norm : Summable (fun ρ : ℂ => ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ)))‖) := by
    have h1 := ((OMA.RobinHadamard.Qao z).sub (OMA.RobinHadamard.Qao z₂)).norm
    refine h1.congr fun ρ => ?_
    by_cases hm : OMA.RobinHadamard.Qa ρ = 0
    · simp [hm]
    · have hρre : ρ.re = 1 / 2 := OMA.RobinHadamard.Qo hRH ((OMA.RobinHadamard.Qk ρ).mp (Nat.pos_of_ne_zero hm))
      have hzρ : z - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hρre] at this; linarith
      have hz₂ρ : z₂ - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z₂, hρre] at this; linarith
      have hzz : z₂ - z = ((2 - z.re : ℝ) : ℂ) := Complex.ext (by simp [z₂]) (by simp [z₂])
      congr 1; rw [← hzz]; field_simp [hzρ, hz₂ρ]; ring
  rw [hdiff_xi]
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  refine hsum_norm.tsum_le_of_sum_le ?_
  intro F
  -- Split F into near (|ρ.im - z.im| ≤ 1) and far (|ρ.im - z.im| > 1)
  let F_near := F.filter fun ρ => |ρ.im - z.im| ≤ 1
  let F_far := F.filter fun ρ => ¬ |ρ.im - z.im| ≤ 1
  rw [← Finset.sum_filter_add_sum_filter_not F (fun ρ => |ρ.im - z.im| ≤ 1)]
  -- Near sum ≤ C₀ * log(|z.im| + 10) / δ
  have hnear : ∑ ρ ∈ F_near, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ)))‖ ≤
      C₀ * Real.log (|z.im| + 10) / δ := by
    have hpt : ∀ ρ ∈ F_near,
        ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ)))‖ ≤
          (OMA.RobinHadamard.Qa ρ : ℝ) / δ := by
      intro ρ _
      by_cases hm : OMA.RobinHadamard.Qa ρ = 0
      · simp [hm]
      · have hρre : ρ.re = 1 / 2 := OMA.RobinHadamard.Qo hRH ((OMA.RobinHadamard.Qk ρ).mp (Nat.pos_of_ne_zero hm))
        rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        have h1 : δ ≤ ‖z - ρ‖ := by
          have : (z - ρ).re = δ := by simp [δ, hρre]
          rw [← this]; exact Complex.re_le_norm _
        have h2 : (3 / 2 : ℝ) ≤ ‖z₂ - ρ‖ := by
          have : (z₂ - ρ).re = 3 / 2 := by simp [z₂, hρre]; norm_num
          rw [← this]; exact Complex.re_le_norm _
        have hfrac : (2 - z.re) / (‖z - ρ‖ * ‖z₂ - ρ‖) ≤ 1 / δ := by
          rw [div_le_div_iff₀ (mul_pos (lt_of_lt_of_le hδ_pos h1) (lt_of_lt_of_le (by norm_num) h2)) hδ_pos]
          have : (2 - z.re) * δ ≤ (3 / 2) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
          have : δ * (3 / 2) ≤ ‖z - ρ‖ * ‖z₂ - ρ‖ := mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
          linarith
        calc (OMA.RobinHadamard.Qa ρ : ℝ) * ((2 - z.re) / (‖z - ρ‖ * ‖z₂ - ρ‖))
            ≤ (OMA.RobinHadamard.Qa ρ : ℝ) * (1 / δ) := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
          _ = (OMA.RobinHadamard.Qa ρ : ℝ) / δ := by ring
    calc ∑ ρ ∈ F_near, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ)))‖
        ≤ ∑ ρ ∈ F_near, (OMA.RobinHadamard.Qa ρ : ℝ) / δ := Finset.sum_le_sum hpt
      _ = (∑ ρ ∈ F_near, (OMA.RobinHadamard.Qa ρ : ℝ)) / δ := (Finset.sum_div _ _ _).symm
      _ ≤ C₀ * Real.log (|z.im| + 10) / δ :=
          div_le_div_of_nonneg_right (hQbr z.im F_near fun ρ hρ => (Finset.mem_filter.mp hρ).2) hδ_pos.le
  -- Far sum ≤ 24 * C₀ * Cp * log(|z.im| + 10) / δ
  have hfar : ∑ ρ ∈ F_far, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ)))‖ ≤
      24 * C₀ * Cp * Real.log (|z.im| + 10) / δ := by
    set N : ℕ := F_far.sup (fun ρ => Nat.floor |ρ.im - z.im|) + 1
    have hcov : F_far ⊆ (Finset.range N).biUnion (fun k => F_far.filter fun ρ => Nat.floor |ρ.im - z.im| = k + 1) := by
      intro ρ hρ
      rw [Finset.mem_biUnion]
      have hgt : 1 < |ρ.im - z.im| := not_le.mp (Finset.mem_filter.mp hρ).2
      have hfl_ge : 1 ≤ Nat.floor |ρ.im - z.im| := Nat.le_floor (by exact_mod_cast hgt.le)
      have hfl_lt : Nat.floor |ρ.im - z.im| - 1 < N := by
        have hle : Nat.floor |ρ.im - z.im| ≤ F_far.sup (fun ρ => Nat.floor |ρ.im - z.im|) :=
          Finset.le_sup (f := fun ρ => Nat.floor |ρ.im - z.im|) hρ
        omega
      refine ⟨Nat.floor |ρ.im - z.im| - 1, Finset.mem_range.mpr hfl_lt, Finset.mem_filter.mpr ⟨hρ, by omega⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) (fun k => F_far.filter fun ρ => Nat.floor |ρ.im - z.im| = k + 1) := by
      intro i _ j _ hij
      exact Finset.disjoint_filter.mpr fun ρ _ hi hj => hij (by omega)
    have hsum_shells : ∑ ρ ∈ F_far, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ)))‖ ≤
        ∑ k ∈ Finset.range N, ∑ ρ ∈ F_far.filter (fun ρ => Nat.floor |ρ.im - z.im| = k + 1),
          ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ)))‖ := by
      calc ∑ ρ ∈ F_far, _ ≤ ∑ ρ ∈ (Finset.range N).biUnion (fun k => F_far.filter fun ρ => Nat.floor |ρ.im - z.im| = k + 1), _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => norm_nonneg _)
        _ = ∑ k ∈ Finset.range N, ∑ ρ ∈ F_far.filter (fun ρ => Nat.floor |ρ.im - z.im| = k + 1), _ :=
            Finset.sum_biUnion hdisj
    have hshell_le : ∀ k : ℕ,
        ∑ ρ ∈ F_far.filter (fun ρ => Nat.floor |ρ.im - z.im| = k + 1),
          ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ)))‖ ≤
          15 * C₀ * Real.log (|z.im| + 10) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
      intro k
      set Sk := F_far.filter (fun ρ => Nat.floor |ρ.im - z.im| = k + 1)
      have hpt : ∀ ρ ∈ Sk,
          ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ)))‖ ≤
            (OMA.RobinHadamard.Qa ρ : ℝ) * ((3 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        intro ρ hρ
        have hfl : Nat.floor |ρ.im - z.im| = k + 1 := (Finset.mem_filter.mp hρ).2
        have hge : ((k + 1 : ℕ) : ℝ) ≤ |ρ.im - z.im| := by
          rw [← hfl]; exact Nat.floor_le (abs_nonneg _)
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ ‖z - ρ‖ := by
          have : |(z - ρ).im| = |ρ.im - z.im| := by simp [abs_sub_comm]
          exact hge.trans (this ▸ Complex.abs_im_le_norm _)
        have h2 : ((k + 1 : ℕ) : ℝ) ≤ ‖z₂ - ρ‖ := by
          have : |(z₂ - ρ).im| = |ρ.im - z.im| := by simp [z₂, abs_sub_comm]
          exact hge.trans (this ▸ Complex.abs_im_le_norm _)
        rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        have hfrac : (2 - z.re) / (‖z - ρ‖ * ‖z₂ - ρ‖) ≤ (3 / 2) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
          calc (2 - z.re) / (‖z - ρ‖ * ‖z₂ - ρ‖) ≤ (3 / 2) / (‖z - ρ‖ * ‖z₂ - ρ‖) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ ≤ (3 / 2) / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_left (by norm_num) (mul_pos hkpos hkpos) (mul_le_mul h1 h2 hkpos.le (norm_nonneg _))
            _ = (3 / 2) / ((k + 1 : ℕ) : ℝ) ^ 2 := by rw [sq]
        exact mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
      have hcard : ∑ ρ ∈ Sk, (OMA.RobinHadamard.Qa ρ : ℝ) ≤
          2 * C₀ * Real.log (|z.im| + ((k + 1 : ℕ) : ℝ) + 11) := by
        rw [← Finset.sum_filter_add_sum_filter_not Sk (fun ρ => z.im ≤ ρ.im)]
        have hpos_half : ∑ ρ ∈ Sk.filter (fun ρ => z.im ≤ ρ.im), (OMA.RobinHadamard.Qa ρ : ℝ) ≤
            C₀ * Real.log (|z.im| + ((k + 1 : ℕ) : ℝ) + 11) := by
          have h1 := hQbr (z.im + ((k + 1 : ℕ) : ℝ) + 1 / 2) (Sk.filter (fun ρ => z.im ≤ ρ.im)) fun ρ hρ => by
            have hmem := Finset.mem_filter.mp hρ
            have hfl : Nat.floor |ρ.im - z.im| = k + 1 := (Finset.mem_filter.mp hmem.1).2
            have hge : ((k + 1 : ℕ) : ℝ) ≤ |ρ.im - z.im| := hfl ▸ Nat.floor_le (abs_nonneg _)
            have hlt : |ρ.im - z.im| < ((k + 1 : ℕ) : ℝ) + 1 := by
              have := Nat.lt_floor_add_one |ρ.im - z.im|; rw [hfl] at this; push_cast at this ⊢; linarith
            rw [abs_of_nonneg (sub_nonneg.mpr hmem.2)] at hge hlt
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          refine h1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [abs_nonneg (z.im + ((k + 1 : ℕ) : ℝ) + 1 / 2)]) ?_) (by linarith))
          have htri : |z.im + ((k + 1 : ℕ) : ℝ) + 1 / 2| ≤ |z.im| + ((k + 1 : ℕ) : ℝ) + 1 / 2 := by
            have := abs_add_le (z.im + ((k + 1 : ℕ) : ℝ)) (1 / 2)
            have := abs_add_le z.im ((k + 1 : ℕ) : ℝ)
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at *
            linarith
          linarith
        have hneg_half : ∑ ρ ∈ Sk.filter (fun ρ => ¬ z.im ≤ ρ.im), (OMA.RobinHadamard.Qa ρ : ℝ) ≤
            C₀ * Real.log (|z.im| + ((k + 1 : ℕ) : ℝ) + 11) := by
          have h1 := hQbr (z.im - ((k + 1 : ℕ) : ℝ) - 1 / 2) (Sk.filter (fun ρ => ¬ z.im ≤ ρ.im)) fun ρ hρ => by
            have hmem := Finset.mem_filter.mp hρ
            have hfl : Nat.floor |ρ.im - z.im| = k + 1 := (Finset.mem_filter.mp hmem.1).2
            have hge : ((k + 1 : ℕ) : ℝ) ≤ |ρ.im - z.im| := hfl ▸ Nat.floor_le (abs_nonneg _)
            have hlt : |ρ.im - z.im| < ((k + 1 : ℕ) : ℝ) + 1 := by
              have := Nat.lt_floor_add_one |ρ.im - z.im|; rw [hfl] at this; push_cast at this ⊢; linarith
            rw [abs_of_neg (sub_neg.mpr (not_le.mp hmem.2))] at hge hlt
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          refine h1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [abs_nonneg (z.im - ((k + 1 : ℕ) : ℝ) - 1 / 2)]) ?_) (by linarith))
          have htri : |z.im - ((k + 1 : ℕ) : ℝ) - 1 / 2| ≤ |z.im| + ((k + 1 : ℕ) : ℝ) + 1 / 2 := by
            have h1 := abs_sub (z.im - ((k + 1 : ℕ) : ℝ)) (1 / 2)
            have h2 := abs_sub z.im ((k + 1 : ℕ) : ℝ)
            rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))] at h2
            linarith
          linarith
        linarith
      have hlogk := log_shift_le (abs_nonneg z.im) (Nat.succ_pos k)
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hpow_fac : (1 + 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
          5 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h1le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
        have hnum : 1 + 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 5 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by linarith
        have hdiv : ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 =
            (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2, div_eq_div_iff (Real.rpow_pos_of_pos hkpos _).ne'
            (Real.rpow_pos_of_pos hkpos _).ne', ← Real.rpow_add hkpos]
          norm_num
        calc (1 + 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2
            ≤ (5 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 5 * (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
          _ = 5 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by rw [hdiv]
      calc ∑ ρ ∈ Sk, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((2 - z.re : ℝ) : ℂ) / ((z - ρ) * (z₂ - ρ)))‖
          ≤ ∑ ρ ∈ Sk, (OMA.RobinHadamard.Qa ρ : ℝ) * ((3 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum hpt
        _ = (∑ ρ ∈ Sk, (OMA.RobinHadamard.Qa ρ : ℝ)) * ((3 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * C₀ * (Real.log (|z.im| + 10) * (1 + 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)))) *
            ((3 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact hcard.trans (mul_le_mul_of_nonneg_left hlogk (by linarith))
        _ = 3 * C₀ * Real.log (|z.im| + 10) * ((1 + 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ 3 * C₀ * Real.log (|z.im| + 10) * (5 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_fac (by nlinarith)
        _ = 15 * C₀ * Real.log (|z.im| + 10) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by ring
    have htot : ∑ k ∈ Finset.range N, (15 * C₀ * Real.log (|z.im| + 10) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) ≤
        15 * C₀ * Real.log (|z.im| + 10) * Cp := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hCp_sum.sum_le_tsum (Finset.range N) fun _ _ => by positivity) (by nlinarith)
    have hscale : 15 * C₀ * Real.log (|z.im| + 10) * Cp ≤ 24 * C₀ * Cp * Real.log (|z.im| + 10) / δ := by
      rw [le_div_iff₀ hδ_pos]
      have hpos_f : 0 ≤ C₀ * Cp * Real.log (|z.im| + 10) := by positivity
      have h15 : 15 * δ ≤ 24 := by linarith
      calc 15 * C₀ * Real.log (|z.im| + 10) * Cp * δ = (15 * δ) * (C₀ * Cp * Real.log (|z.im| + 10)) := by ring
        _ ≤ 24 * (C₀ * Cp * Real.log (|z.im| + 10)) := mul_le_mul_of_nonneg_right h15 hpos_f
        _ = 24 * C₀ * Cp * Real.log (|z.im| + 10) := by ring
    exact hsum_shells.trans ((Finset.sum_le_sum fun k _ => hshell_le k).trans (htot.trans hscale))
  calc ∑ ρ ∈ F_near, _ + ∑ ρ ∈ F_far, _
      ≤ C₀ * Real.log (|z.im| + 10) / δ + 24 * C₀ * Cp * Real.log (|z.im| + 10) / δ := add_le_add hnear hfar
    _ = (C₀ + 24 * C₀ * Cp) * Real.log (|z.im| + 10) / δ := by ring

/-- Bound on the reference-line term at `2 + i Im z` plus digamma/rational parts. -/
private lemma holoLogDeriv_base_bound (hRH : RiemannHypothesis)
    {z : ℂ} (hz1 : 1 / 2 < z.re) (hz2 : z.re ≤ 2) :
    ‖deriv OMA.RobinHadamard.xi ((2 : ℂ) + (z.im : ℂ) * Complex.I) /
        OMA.RobinHadamard.xi ((2 : ℂ) + (z.im : ℂ) * Complex.I) -
      1 / z + Complex.log (Real.pi : ℂ) / 2 - Complex.digamma (z / 2) / 2‖ ≤
      24 * Real.log (|z.im| + 10) := by
  have hlog10 : 1 ≤ Real.log (|z.im| + 10) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg z.im])]
    linarith [Real.exp_one_lt_d9, abs_nonneg z.im]
  set z₂ : ℂ := (2 : ℂ) + (z.im : ℂ) * Complex.I
  have hz₂0 : z₂ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z₂] at this
  have hz₂1 : z₂ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [z₂] at this
  have hG₂ : ∀ m : ℕ, z₂ / 2 ≠ -(m : ℂ) := fun m hm => by
    have := congrArg Complex.re hm; simp [z₂] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hζ₂ := zeta_ne_zero_of_half_lt hRH (z := z₂) (by simp [z₂]; norm_num)
  have hQT₂ := OMA.RobinHadamard.QT hz₂0 hz₂1 hG₂ hζ₂
  rw [hQT₂]
  have hQai : ‖deriv riemannZeta z₂ / riemannZeta z₂‖ ≤ 6 := by
    have h := OMA.RobinHadamard.Qai (s := z₂) (by simp [z₂]; norm_num)
    rwa [neg_div, norm_neg] at h
  have hdg2 : ‖Complex.digamma (z₂ / 2) / 2‖ ≤ (Real.log (|z.im| + 10) + 13) / 2 := by
    have h := digamma_half_bound (s := z₂) (by simp [z₂]; norm_num) (by simp [z₂])
    have him : z₂.im = z.im := by simp [z₂]
    rw [him] at h
    have hlg : Real.log (|z.im| / 2 + 2) ≤ Real.log (|z.im| + 10) :=
      Real.log_le_log (by positivity) (by linarith [abs_nonneg z.im])
    rw [norm_div, Complex.norm_ofNat]; linarith
  have hdg1 : ‖Complex.digamma (z / 2) / 2‖ ≤ (Real.log (|z.im| + 10) + 13) / 2 := by
    have h := digamma_half_bound hz1.le hz2
    have hlg : Real.log (|z.im| / 2 + 2) ≤ Real.log (|z.im| + 10) :=
      Real.log_le_log (by positivity) (by linarith [abs_nonneg z.im])
    rw [norm_div, Complex.norm_ofNat]; linarith
  have h1z₂ : ‖(1 : ℂ) / z₂‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have : (2 : ℝ) ≤ ‖z₂‖ := (by simp [z₂] : (2 : ℝ) ≤ z₂.re).trans (Complex.re_le_norm _)
    exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)
  have h1z₂1 : ‖(1 : ℂ) / (z₂ - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have : (1 : ℝ) ≤ ‖z₂ - 1‖ := (by simp [z₂]; norm_num : (1 : ℝ) ≤ (z₂ - 1).re).trans (Complex.re_le_norm _)
    exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)
  have h1z : ‖(1 : ℂ) / z‖ ≤ 2 := by
    rw [norm_div, norm_one]
    have : (1 / 2 : ℝ) ≤ ‖z‖ := hz1.le.trans (Complex.re_le_norm _)
    exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)
  have hrew : (1 / z₂ + 1 / (z₂ - 1) - Complex.log (Real.pi : ℂ) / 2 + Complex.digamma (z₂ / 2) / 2 +
      deriv riemannZeta z₂ / riemannZeta z₂) - 1 / z + Complex.log (Real.pi : ℂ) / 2 - Complex.digamma (z / 2) / 2 =
      1 / z₂ + 1 / (z₂ - 1) + Complex.digamma (z₂ / 2) / 2 + deriv riemannZeta z₂ / riemannZeta z₂ - 1 / z -
      Complex.digamma (z / 2) / 2 := by ring
  rw [hrew]
  calc ‖1 / z₂ + 1 / (z₂ - 1) + Complex.digamma (z₂ / 2) / 2 + deriv riemannZeta z₂ / riemannZeta z₂ - 1 / z -
        Complex.digamma (z / 2) / 2‖
      ≤ ‖1 / z₂ + 1 / (z₂ - 1) + Complex.digamma (z₂ / 2) / 2 + deriv riemannZeta z₂ / riemannZeta z₂ - 1 / z‖ +
        ‖Complex.digamma (z / 2) / 2‖ := norm_sub_le _ _
    _ ≤ (‖1 / z₂ + 1 / (z₂ - 1) + Complex.digamma (z₂ / 2) / 2 + deriv riemannZeta z₂ / riemannZeta z₂‖ + ‖1 / z‖) +
        ‖Complex.digamma (z / 2) / 2‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (((‖1 / z₂‖ + ‖1 / (z₂ - 1)‖) + ‖Complex.digamma (z₂ / 2) / 2‖) + ‖deriv riemannZeta z₂ / riemannZeta z₂‖ + ‖1 / z‖) +
        ‖Complex.digamma (z / 2) / 2‖ := by
          have h1 := norm_add_le (1 / z₂ + 1 / (z₂ - 1) + Complex.digamma (z₂ / 2) / 2) (deriv riemannZeta z₂ / riemannZeta z₂)
          have h2 := norm_add_le (1 / z₂ + 1 / (z₂ - 1)) (Complex.digamma (z₂ / 2) / 2)
          have h3 := norm_add_le (1 / z₂) (1 / (z₂ - 1))
          linarith
    _ ≤ 24 * Real.log (|z.im| + 10) := by linarith

/-- Strip bound on `‖holoLogDeriv z‖` for `1/2 < z.re ≤ 2`. -/
lemma holoLogDeriv_strip_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, 1 / 2 < z.re → z.re ≤ 2 →
      ‖holoLogDeriv z‖ ≤ C * Real.log (|z.im| + 10) / (z.re - 1 / 2) := by
  obtain ⟨C₀, hC₀, hQbr⟩ := OMA.RobinHadamard.Qbr hRH
  set Cp : ℝ := ∑' m : ℕ, ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))
  have hCp_nn : 0 ≤ Cp := tsum_nonneg fun _ => by positivity
  refine ⟨30 * C₀ * (Cp + 1) + 40, by nlinarith, fun z hz1 hz2 => ?_⟩
  set δ : ℝ := z.re - 1 / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ 3 / 2 := by dsimp [δ]; linarith
  have hlog10 : 1 ≤ Real.log (|z.im| + 10) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg z.im])]
    linarith [Real.exp_one_lt_d9, abs_nonneg z.im]
  have hdiff_bound := xi_logDeriv_diff_bound hRH (by linarith) hQbr hz1 hz2
  have hbase_bound := holoLogDeriv_base_bound hRH hz1 hz2
  set z₂ : ℂ := (2 : ℂ) + (z.im : ℂ) * Complex.I
  have hsplit : holoLogDeriv z =
      (deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z -
       deriv OMA.RobinHadamard.xi z₂ / OMA.RobinHadamard.xi z₂) +
      (deriv OMA.RobinHadamard.xi z₂ / OMA.RobinHadamard.xi z₂ - 1 / z +
       Complex.log (Real.pi : ℂ) / 2 - Complex.digamma (z / 2) / 2) := by
    unfold holoLogDeriv; ring
  rw [hsplit]
  have hbase_div : 24 * Real.log (|z.im| + 10) ≤ 36 * Real.log (|z.im| + 10) / δ := by
    rw [le_div_iff₀ hδ_pos]; nlinarith
  calc ‖(deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z -
         deriv OMA.RobinHadamard.xi z₂ / OMA.RobinHadamard.xi z₂) +
        (deriv OMA.RobinHadamard.xi z₂ / OMA.RobinHadamard.xi z₂ - 1 / z +
         Complex.log (Real.pi : ℂ) / 2 - Complex.digamma (z / 2) / 2)‖
      ≤ ‖deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z -
         deriv OMA.RobinHadamard.xi z₂ / OMA.RobinHadamard.xi z₂‖ +
        ‖deriv OMA.RobinHadamard.xi z₂ / OMA.RobinHadamard.xi z₂ - 1 / z +
         Complex.log (Real.pi : ℂ) / 2 - Complex.digamma (z / 2) / 2‖ := norm_add_le _ _
    _ ≤ (C₀ + 24 * C₀ * Cp) * Real.log (|z.im| + 10) / δ + 36 * Real.log (|z.im| + 10) / δ :=
        add_le_add hdiff_bound (hbase_bound.trans hbase_div)
    _ ≤ (30 * C₀ * (Cp + 1) + 40) * Real.log (|z.im| + 10) / δ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hδ_pos.le
        have hcoef : (C₀ + 24 * C₀ * Cp) + 36 ≤ 30 * C₀ * (Cp + 1) + 40 := by nlinarith
        calc (C₀ + 24 * C₀ * Cp) * Real.log (|z.im| + 10) + 36 * Real.log (|z.im| + 10)
            = ((C₀ + 24 * C₀ * Cp) + 36) * Real.log (|z.im| + 10) := by ring
          _ ≤ (30 * C₀ * (Cp + 1) + 40) * Real.log (|z.im| + 10) :=
              mul_le_mul_of_nonneg_right hcoef (by linarith)

end OMA.ShortZeroCount273412


namespace OMA.ShortZeroCountMain273412

open Complex Filter Topology MeasureTheory OMA.ZetaStrip273412 OMA.FejerZeroCount273412
  OMA.ShortZeroCount273412

/-- Helper: `∫ y in (-R)..R, 1 / (x + y * I) = (2 * Real.arctan (R / x) : ℂ)` for `x ≠ 0`. -/
private lemma integral_inv_line_main {x : ℝ} (hx : x ≠ 0) (R : ℝ) :
    ∫ y in (-R)..R, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((2 * Real.arctan (R / x) : ℝ) : ℂ) := by
  have hne : ∀ y : ℝ, x ^ 2 + y ^ 2 ≠ 0 := fun y => by positivity
  have hsplit : ∀ y : ℝ, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro y
    have hzc : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; exact hx this
    rw [div_eq_iff hzc]
    have hmul : (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I) *
        ((x : ℂ) + (y : ℂ) * Complex.I) =
        (((x * x + y * y) / (x ^ 2 + y ^ 2) : ℝ) : ℂ) +
        (((x * y - y * x) / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [hI2]; ring
    rw [hmul]
    have h1 : (x * x + y * y) / (x ^ 2 + y ^ 2) = 1 := by field_simp [hne y]
    have h2 : (x * y - y * x) / (x ^ 2 + y ^ 2) = 0 := by ring
    rw [h1, h2]; simp
  simp_rw [hsplit]
  have hc1 : Continuous (fun y : ℝ => x / (x ^ 2 + y ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) hne
  have hc2 : Continuous (fun y : ℝ => -y / (x ^ 2 + y ^ 2)) :=
    continuous_neg.div (continuous_const.add (continuous_pow 2)) hne
  have hi1 : IntervalIntegrable (fun y : ℝ => ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-R) R :=
    (Complex.continuous_ofReal.comp hc1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y : ℝ => ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I) volume (-R) R :=
    ((Complex.continuous_ofReal.comp hc2).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hodd : ∫ y in (-R)..R, (-y / (x ^ 2 + y ^ 2)) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (fun y : ℝ => -y / (x ^ 2 + y ^ 2)) (a := -R) (b := R)
    simp only [neg_neg, neg_sq] at hcomp
    have hneg : ∫ y in (-R)..R, y / (x ^ 2 + y ^ 2) = -(∫ y in (-R)..R, (-y / (x ^ 2 + y ^ 2))) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext y; ring
    linarith
  have hre : ∫ y in (-R)..R, (x / (x ^ 2 + y ^ 2)) = 2 * Real.arctan (R / x) := by
    have hd : ∀ y ∈ Set.uIcc (-R) R, HasDerivAt (fun t : ℝ => Real.arctan (t / x)) (x / (x ^ 2 + y ^ 2)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => t / x) (1 / x) y := by
        simpa using (hasDerivAt_id y).div_const x
      have h2 := (Real.hasDerivAt_arctan (y / x)).comp y h1
      refine h2.congr_deriv ?_
      have hx2 : x ^ 2 + y ^ 2 ≠ 0 := hne y
      field_simp [hx, hx2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.intervalIntegrable _ _), neg_div, Real.arctan_neg]
    ring
  rw [hre, hodd]; simp

/-- Integrability and exact integral `∫ u : ℝ, (1 + |u|) ^ (-3/2) = 4`. -/
private lemma integrable_inv_one_add_abs_rpow :
    Integrable (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) volume ∧
    ∫ u : ℝ, (1 + |u|) ^ (-(3 / 2 : ℝ)) = 4 := by
  let g : ℝ → ℝ := fun u => -2 * (1 + u) ^ (-(1 / 2 : ℝ))
  let g' : ℝ → ℝ := fun u => (1 + u) ^ (-(3 / 2 : ℝ))
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    have hc : ContinuousAt g 0 :=
      continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num)))
    exact hc.continuousWithinAt
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have h2 := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
    refine (h2.const_mul (-2)).congr_deriv ?_
    dsimp [g']
    have hexp : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hg'_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g' x := fun x hx =>
    Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => 1 + u) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have h2 : Tendsto (fun u : ℝ => (1 + u) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1
    simpa [g] using h2.const_mul (-2)
  have hg'_int_Ioi : IntegrableOn g' (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv hg'_nn hg_tend
  have hg'_val_Ioi : ∫ x in Set.Ioi (0 : ℝ), g' x = 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg'_nn hg_tend]
    dsimp [g]; norm_num
  let f : ℝ → ℝ := fun u => (1 + |u|) ^ (-(3 / 2 : ℝ))
  have hf_eq_Ioi : Set.EqOn f g' (Set.Ioi 0) := fun x hx => by
    dsimp [f, g']; rw [abs_of_pos (Set.mem_Ioi.mp hx)]
  have hf_int_Ioi : IntegrableOn f (Set.Ioi 0) volume := hg'_int_Ioi.congr_fun hf_eq_Ioi.symm measurableSet_Ioi
  have hf_val_Ioi : ∫ x in Set.Ioi (0 : ℝ), f x = 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hf_eq_Ioi, hg'_val_Ioi]
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume := Measure.measurePreserving_neg volume
  have hf_neg : f ∘ Neg.neg = f := by ext x; simp [f]
  have hf_int_Iio : IntegrableOn f (Set.Iio 0) volume := by
    have h := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hf_int_Ioi
    rwa [hpre, hf_neg] at h
  have hf_val_Iio : ∫ x in Set.Iio (0 : ℝ), f x = 2 := by
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ioi 0)
    rw [hpre] at h
    have hfe : ∀ x : ℝ, f (-x) = f x := fun x => by simp [f]
    simp_rw [hfe] at h
    rw [h, hf_val_Ioi]
  have hunion_int : IntegrableOn f (Set.Iio 0 ∪ Set.Ioi 0) volume := hf_int_Iio.union hf_int_Ioi
  have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ) =ᵐ[volume] Set.univ := by
    have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) = ({(0 : ℝ)} : Set ℝ)ᶜ := by
      ext x; simp
    rw [hcompl]
    exact ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
  have hf_int : Integrable f volume := integrableOn_univ.mp (hunion_int.congr_set_ae hae.symm)
  have hf_val : ∫ u : ℝ, f u = 4 := by
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
      Set.disjoint_left.mpr fun x (hx1 : x < 0) (hx2 : 0 < x) => lt_asymm hx1 hx2
    rw [← setIntegral_univ, ← setIntegral_congr_set hae,
      setIntegral_union hdisj measurableSet_Ioi hf_int_Iio hf_int_Ioi,
      hf_val_Iio, hf_val_Ioi]
    norm_num
  exact ⟨hf_int, hf_val⟩

/-- Elementary bound `Real.log (1 + |u|) / (1 + u ^ 2) ≤ 4 * (1 + |u|) ^ (-3/2)`. -/
private lemma log_one_add_abs_div_sq_le (u : ℝ) :
    Real.log (1 + |u|) / (1 + u ^ 2) ≤ 4 * (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
  set x : ℝ := |u|
  have hx : 0 ≤ x := abs_nonneg u
  have hx1 : 0 < 1 + x := by linarith
  have hsq : u ^ 2 = x ^ 2 := (sq_abs u).symm
  rw [hsq]
  have hlog : Real.log (1 + x) ≤ 2 * (1 + x) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx1 (1 / 2 : ℝ))
    rw [Real.log_rpow hx1] at h1
    linarith
  have hpow : (1 + x) ^ (1 / 2 : ℝ) * (1 + x) ^ (3 / 2 : ℝ) = (1 + x) ^ 2 := by
    rw [← Real.rpow_add hx1]; norm_num
  have hprod : Real.log (1 + x) * (1 + x) ^ (3 / 2 : ℝ) ≤ 4 * (1 + x ^ 2) := by
    calc Real.log (1 + x) * (1 + x) ^ (3 / 2 : ℝ)
        ≤ (2 * (1 + x) ^ (1 / 2 : ℝ)) * (1 + x) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx1.le _)
      _ = 2 * ((1 + x) ^ (1 / 2 : ℝ) * (1 + x) ^ (3 / 2 : ℝ)) := by ring
      _ = 2 * (1 + x) ^ 2 := by rw [hpow]
      _ ≤ 4 * (1 + x ^ 2) := by nlinarith [sq_nonneg (1 - x)]
  rw [Real.rpow_neg hx1.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hx1 _)]
  exact hprod

/-- Integrability of `log (|y| + 10) / (1 + L^2 * (y - t)^2)` for any `t : ℝ, 0 < L`,
plus quantitative upper bound `≤ 12 * log t / L` for `100 ≤ t, 1 ≤ L`. -/
private lemma integrable_log_div_quad (t : ℝ) {L : ℝ} (hL : 0 < L) :
    Integrable (fun y : ℝ => Real.log (|y| + 10) / (1 + L ^ 2 * (y - t) ^ 2)) volume := by
  set A : ℝ := max 1 (1 / L)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAL : 1 / L ≤ A := le_max_right _ _
  have hdom1 : Integrable (fun y : ℝ => Real.log ((|t| + 10) * A) / (1 + (L * (y - t)) ^ 2)) volume := by
    have h0 : Integrable (fun u : ℝ => 1 / (1 + u ^ 2)) volume := by
      simpa [one_div] using integrable_inv_one_add_sq
    have h1 := (h0.comp_mul_left' hL.ne').comp_sub_right t
    have h2 := h1.const_mul (Real.log ((|t| + 10) * A))
    refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
    ring
  have hdom2 : Integrable (fun y : ℝ => 4 * (1 + |L * (y - t)|) ^ (-(3 / 2 : ℝ))) volume := by
    have h0 := integrable_inv_one_add_abs_rpow.1
    exact ((h0.comp_mul_left' hL.ne').comp_sub_right t).const_mul 4
  have hcont : Continuous (fun y : ℝ => Real.log (|y| + 10) / (1 + L ^ 2 * (y - t) ^ 2)) := by
    refine Continuous.div ?_ (continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))
      (fun y => by positivity)
    exact (continuous_abs.add continuous_const).log fun y => by dsimp; linarith [abs_nonneg y]
  refine (hdom1.add hdom2).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hlog_nn : 0 ≤ Real.log (|y| + 10) := Real.log_nonneg (by linarith [abs_nonneg y])
  rw [Real.norm_of_nonneg (div_nonneg hlog_nn (by positivity))]
  have hyt : |y| + 10 ≤ (|t| + 10) * A * (1 + |L * (y - t)|) := by
    have htri : |y| ≤ |t| + |y - t| := by
      have := abs_add_le t (y - t); simpa using this
    have hLy : |y - t| ≤ A * |L * (y - t)| := by
      rw [abs_mul, abs_of_pos hL]
      have hmul : (1 / L) * (L * |y - t|) = |y - t| := by field_simp [hL.ne']
      calc |y - t| = (1 / L) * (L * |y - t|) := hmul.symm
        _ ≤ A * (L * |y - t|) := mul_le_mul_of_nonneg_right hAL (by positivity)
    have ht10 : 1 ≤ |t| + 10 := by linarith [abs_nonneg t]
    have h1 : |t| + 10 ≤ (|t| + 10) * A := le_mul_of_one_le_right (by linarith) hA1
    have h2 : A * |L * (y - t)| ≤ (|t| + 10) * A * |L * (y - t)| := by
      have : 0 ≤ A * |L * (y - t)| := by positivity
      nlinarith
    nlinarith
  have hlog_le : Real.log (|y| + 10) ≤ Real.log ((|t| + 10) * A) + Real.log (1 + |L * (y - t)|) := by
    calc Real.log (|y| + 10) ≤ Real.log (((|t| + 10) * A) * (1 + |L * (y - t)|)) :=
          Real.log_le_log (by linarith [abs_nonneg y]) hyt
      _ = Real.log ((|t| + 10) * A) + Real.log (1 + |L * (y - t)|) :=
          Real.log_mul (by positivity) (by positivity)
  have hsq_eq : 1 + L ^ 2 * (y - t) ^ 2 = 1 + (L * (y - t)) ^ 2 := by ring
  rw [hsq_eq]
  calc Real.log (|y| + 10) / (1 + (L * (y - t)) ^ 2)
      ≤ (Real.log ((|t| + 10) * A) + Real.log (1 + |L * (y - t)|)) / (1 + (L * (y - t)) ^ 2) :=
        div_le_div_of_nonneg_right hlog_le (by positivity)
    _ = Real.log ((|t| + 10) * A) / (1 + (L * (y - t)) ^ 2) +
        Real.log (1 + |L * (y - t)|) / (1 + (L * (y - t)) ^ 2) := add_div _ _ _
    _ ≤ Real.log ((|t| + 10) * A) / (1 + (L * (y - t)) ^ 2) +
        4 * (1 + |L * (y - t)|) ^ (-(3 / 2 : ℝ)) :=
        add_le_add le_rfl (log_one_add_abs_div_sq_le (L * (y - t)))

private lemma integral_log_div_quad_le {t L : ℝ} (ht : 100 ≤ t) (hL : 1 ≤ L) :
    ∫ y : ℝ, Real.log (|y| + 10) / (1 + L ^ 2 * (y - t) ^ 2) ≤ 12 * Real.log t / L := by
  have hLpos : 0 < L := by linarith
  have hlog4 : 4 < Real.log t := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he4]
    have h3 : (Real.exp 1) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
  have hdom1 : Integrable (fun y : ℝ => 2 * Real.log t / (1 + (L * (y - t)) ^ 2)) volume := by
    have h0 : Integrable (fun u : ℝ => 1 / (1 + u ^ 2)) volume := by
      simpa [one_div] using integrable_inv_one_add_sq
    refine (((h0.comp_mul_left' hLpos.ne').comp_sub_right t).const_mul (2 * Real.log t)).congr
      (Filter.Eventually.of_forall fun y => by ring)
  have hdom2 : Integrable (fun y : ℝ => 4 * (1 + |L * (y - t)|) ^ (-(3 / 2 : ℝ))) volume :=
    ((integrable_inv_one_add_abs_rpow.1.comp_mul_left' hLpos.ne').comp_sub_right t).const_mul 4
  have hpt : ∀ y : ℝ, Real.log (|y| + 10) / (1 + L ^ 2 * (y - t) ^ 2) ≤
      2 * Real.log t / (1 + (L * (y - t)) ^ 2) + 4 * (1 + |L * (y - t)|) ^ (-(3 / 2 : ℝ)) := by
    intro y
    have htri : |y| + 10 ≤ (t + 10) * (1 + |L * (y - t)|) := by
      have h1 : |y| ≤ t + |y - t| := by
        simpa [abs_of_pos (by linarith : 0 < t)] using abs_add_le t (y - t)
      have h2 : |y - t| ≤ |L * (y - t)| := by
        rw [abs_mul, abs_of_pos hLpos]; nlinarith [abs_nonneg (y - t)]
      nlinarith [abs_nonneg (L * (y - t))]
    have hlogt2 : Real.log (t + 10) ≤ 2 * Real.log t := by
      calc Real.log (t + 10) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log t := by rw [Real.log_pow]; ring
    have hlog_le : Real.log (|y| + 10) ≤ 2 * Real.log t + Real.log (1 + |L * (y - t)|) := by
      calc Real.log (|y| + 10) ≤ Real.log ((t + 10) * (1 + |L * (y - t)|)) :=
            Real.log_le_log (by linarith [abs_nonneg y]) htri
        _ = Real.log (t + 10) + Real.log (1 + |L * (y - t)|) :=
            Real.log_mul (by linarith) (by positivity)
        _ ≤ 2 * Real.log t + Real.log (1 + |L * (y - t)|) := add_le_add hlogt2 le_rfl
    have hsq_eq : 1 + L ^ 2 * (y - t) ^ 2 = 1 + (L * (y - t)) ^ 2 := by ring
    rw [hsq_eq]
    calc Real.log (|y| + 10) / (1 + (L * (y - t)) ^ 2)
        ≤ (2 * Real.log t + Real.log (1 + |L * (y - t)|)) / (1 + (L * (y - t)) ^ 2) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 2 * Real.log t / (1 + (L * (y - t)) ^ 2) +
          Real.log (1 + |L * (y - t)|) / (1 + (L * (y - t)) ^ 2) := add_div _ _ _
      _ ≤ 2 * Real.log t / (1 + (L * (y - t)) ^ 2) +
          4 * (1 + |L * (y - t)|) ^ (-(3 / 2 : ℝ)) :=
          add_le_add le_rfl (log_one_add_abs_div_sq_le (L * (y - t)))
  have hint1 : ∫ y : ℝ, 2 * Real.log t / (1 + (L * (y - t)) ^ 2) = 2 * Real.log t * (Real.pi / L) := by
    have hrew : (fun y : ℝ => 2 * Real.log t / (1 + (L * (y - t)) ^ 2)) =
        fun y => (2 * Real.log t) * ((1 + (L * (y - t)) ^ 2)⁻¹) := by ext y; ring
    rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => (1 + (L * u) ^ 2)⁻¹) t]
    have hcomp := Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) L
    rw [abs_of_pos (inv_pos.mpr hLpos), smul_eq_mul, integral_univ_inv_one_add_sq] at hcomp
    rw [hcomp]; ring
  have hint2 : ∫ y : ℝ, 4 * (1 + |L * (y - t)|) ^ (-(3 / 2 : ℝ)) = 16 / L := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => (1 + |L * u|) ^ (-(3 / 2 : ℝ))) t]
    have hcomp := Measure.integral_comp_mul_left (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) L
    rw [abs_of_pos (inv_pos.mpr hLpos), smul_eq_mul, integrable_inv_one_add_abs_rpow.2] at hcomp
    rw [hcomp]; ring
  calc ∫ y : ℝ, Real.log (|y| + 10) / (1 + L ^ 2 * (y - t) ^ 2)
      ≤ ∫ y : ℝ, (2 * Real.log t / (1 + (L * (y - t)) ^ 2) + 4 * (1 + |L * (y - t)|) ^ (-(3 / 2 : ℝ))) :=
        integral_mono (integrable_log_div_quad t hLpos) (hdom1.add hdom2) hpt
    _ = (∫ y : ℝ, 2 * Real.log t / (1 + (L * (y - t)) ^ 2)) +
        (∫ y : ℝ, 4 * (1 + |L * (y - t)|) ^ (-(3 / 2 : ℝ))) := integral_add hdom1 hdom2
    _ = 2 * Real.log t * (Real.pi / L) + 16 / L := by rw [hint1, hint2]
    _ = (2 * Real.pi * Real.log t + 16) / L := by ring
    _ ≤ 12 * Real.log t / L := by
        apply div_le_div_of_nonneg_right _ hLpos.le
        have hpi : Real.pi < 4 := Real.pi_lt_four
        nlinarith

/-- Cauchy shift identity for `(ζ'/ζ) * fejerK` from `Re z = 1/2 + ε` to `Re z = 2`,
picking up the simple pole at `z = 1` with residue `-fejerK L (1 - s₀)`. -/
private lemma fejer_cauchy_shift (hRH : RiemannHypothesis) {t L : ℝ} (ht : 100 ≤ t) (hL : 1 ≤ L) :
    let ε : ℝ := 1 / (4 * L)
    let s₀ : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
    Integrable (fun y : ℝ => (deriv riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        fejerK L (((y - t : ℝ) : ℂ) * Complex.I)) volume ∧
    Integrable (fun y : ℝ => (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
        fejerK L (((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) volume ∧
    ∫ y : ℝ, (deriv riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        fejerK L (((y - t : ℝ) : ℂ) * Complex.I) =
      (∫ y : ℝ, (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
        fejerK L (((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) +
      ((2 * Real.pi : ℝ) : ℂ) * fejerK L (1 - s₀) := by
  intro ε s₀
  have hLpos : 0 < L := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp [ε]; rw [div_le_iff₀ (by linarith)]; linarith
  have h1s₀ : (1 : ℂ) - s₀ ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp [s₀] at this; linarith
  obtain ⟨C, hC1, hstrip⟩ := holoLogDeriv_strip_bound hRH
  -- Define G₂(z) = holoLogDeriv z * fejerK L (z - s₀) - H(z), continuous on {Re z > 1/2}
  let H : ℂ → ℂ := fun z =>
    if z = 1 then deriv (fejerK L) (1 - s₀)
    else (fejerK L (z - s₀) - fejerK L (1 - s₀)) / (z - 1)
  let G₂ : ℂ → ℂ := fun z => holoLogDeriv z * fejerK L (z - s₀) - H z
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz1 : z = 1
    · subst hz1
      have hfd : HasDerivAt (fun w : ℂ => fejerK L (w - s₀)) (deriv (fejerK L) (1 - s₀)) 1 := by
        have h1 := (fejerK_differentiableAt hLpos h1s₀).hasDerivAt
        have h2 : HasDerivAt (fun w : ℂ => w - s₀) 1 1 := (hasDerivAt_id (1 : ℂ)).sub_const s₀
        exact (h1.comp (1 : ℂ) h2).congr_deriv (by ring)
      have hsl := hfd.tendsto_slope
      rw [ContinuousAt, show H 1 = deriv (fejerK L) (1 - s₀) by simp [H]]
      rw [Metric.tendsto_nhdsWithin_nhds] at hsl
      rw [Metric.tendsto_nhds_nhds]
      intro δ hδ
      obtain ⟨r, hr, hball⟩ := hsl δ hδ
      refine ⟨r, hr, fun w hw => ?_⟩
      by_cases hw1 : w = 1
      · subst hw1; simp [H, hδ]
      · have hmem : w ∈ ({(1 : ℂ)} : Set ℂ)ᶜ := hw1
        have hval := hball hmem hw
        have heq : slope (fun w : ℂ => fejerK L (w - s₀)) 1 w = H w := by
          simp [H, hw1, slope_def_field]
        rwa [heq] at hval
    · have hev : H =ᶠ[𝓝 z] fun w => (fejerK L (w - s₀) - fejerK L (1 - s₀)) / (w - 1) := by
        filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
        simp [H, hw]
      refine ContinuousAt.congr ?_ hev.symm
      exact (((fejerK_continuous hLpos).comp (continuous_id.sub continuous_const)).sub
        continuous_const).continuousAt.div (continuous_id.sub continuous_const).continuousAt (sub_ne_zero.mpr hz1)
  have hG₂_cont : ContinuousOn G₂ {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    have hd1 : ContinuousAt holoLogDeriv z := (holoLogDeriv_differentiableAt hRH hz).continuousAt
    have hd2 : ContinuousAt (fun w => fejerK L (w - s₀)) z :=
      ((fejerK_continuous hLpos).comp (continuous_id.sub continuous_const)).continuousAt
    exact ((hd1.mul hd2).sub (hH_cont.continuousAt)).continuousWithinAt
  have hG₂_diff : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → z ≠ s₀ → DifferentiableAt ℂ G₂ z := by
    intro z hz hz1 hzs₀
    have hd1 := holoLogDeriv_differentiableAt hRH hz
    have hd2 : DifferentiableAt ℂ (fun w => fejerK L (w - s₀)) z :=
      (fejerK_differentiableAt hLpos (sub_ne_zero.mpr hzs₀)).comp z (differentiableAt_id.sub (differentiableAt_const _))
    have hdH : DifferentiableAt ℂ H z := by
      have hev : H =ᶠ[𝓝 z] fun w => (fejerK L (w - s₀) - fejerK L (1 - s₀)) / (w - 1) := by
        filter_upwards [isOpen_ne.mem_nhds hz1] with w hw; simp [H, hw]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact (hd2.sub (differentiableAt_const _)).div (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hz1)
    exact (hd1.mul hd2).sub hdH
  have hG₂_eq : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 →
      G₂ z = (deriv riemannZeta z / riemannZeta z) * fejerK L (z - s₀) + fejerK L (1 - s₀) / (z - 1) := by
    intro z hz hz1
    dsimp [G₂, H]
    rw [if_neg hz1, holoLogDeriv_eq_zeta hRH hz hz1]
    have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp [hne]; ring
  -- Vertical-line integrability for any σ ∈ [1/2 + ε, 2] with σ ≠ 1
  have hint_vert : ∀ σ : ℝ, 1 / 2 + ε ≤ σ → σ ≤ 2 → σ ≠ 1 →
      Integrable (fun y : ℝ => (deriv riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)) *
        fejerK L (((σ - (1 / 2 + ε) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) volume := by
    intro σ hσ1 hσ2 hσ_ne
    have hcont : Continuous (fun y : ℝ => (deriv riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)) *
        fejerK L (((σ - (1 / 2 + ε) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) := by
      have hline : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have h1 : Continuous (fun y : ℝ => holoLogDeriv ((σ : ℂ) + (y : ℂ) * Complex.I) -
          1 / (((σ : ℂ) + (y : ℂ) * Complex.I) - 1)) := by
        rw [continuous_iff_continuousAt]
        intro y
        have hz : 1 / 2 < ((σ : ℂ) + (y : ℂ) * Complex.I).re := by simp; linarith
        have hz1 : ((σ : ℂ) + (y : ℂ) * Complex.I) - 1 ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; exact hσ_ne (by linarith)
        have ha : ContinuousAt (fun u : ℝ => holoLogDeriv ((σ : ℂ) + (u : ℂ) * Complex.I)) y :=
          ContinuousAt.comp (g := holoLogDeriv) (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I)
            (holoLogDeriv_differentiableAt hRH hz).continuousAt hline.continuousAt
        have hb : ContinuousAt (fun u : ℝ => (1 : ℂ) / (((σ : ℂ) + (u : ℂ) * Complex.I) - 1)) y :=
          continuousAt_const.div (hline.continuousAt.sub continuousAt_const) hz1
        exact ha.sub hb
      have heq : (fun y : ℝ => deriv riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)) =
          fun y : ℝ => holoLogDeriv ((σ : ℂ) + (y : ℂ) * Complex.I) -
            1 / (((σ : ℂ) + (y : ℂ) * Complex.I) - 1) := by
        ext y
        have hz : 1 / 2 < ((σ : ℂ) + (y : ℂ) * Complex.I).re := by simp; linarith
        have hz1 : (σ : ℂ) + (y : ℂ) * Complex.I ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp at this; exact hσ_ne this
        rw [holoLogDeriv_eq_zeta hRH hz hz1]; ring
      have hrew : (fun y : ℝ => (deriv riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)) *
          fejerK L (((σ - (1 / 2 + ε) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) =
          fun y : ℝ => (holoLogDeriv ((σ : ℂ) + (y : ℂ) * Complex.I) -
            1 / (((σ : ℂ) + (y : ℂ) * Complex.I) - 1)) *
            fejerK L (((σ - (1 / 2 + ε) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) := by
        ext y; rw [congrFun heq y]
      rw [hrew]
      refine h1.mul ((fejerK_continuous hLpos).comp ?_)
      exact continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const)
    set M : ℝ := (C / ε + 1 / |σ - 1|) * (5 * Real.exp (L * 2))
    refine ((integrable_log_div_quad t hLpos).const_mul M).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hz1 : 1 / 2 < z.re := by simp [z]; linarith
    have hz2 : z.re ≤ 2 := by simp [z]; linarith
    have hz_ne1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; simp [z] at this; exact hσ_ne this
    have hlog1 : 1 ≤ Real.log (|y| + 10) := by
      rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg y])]
      linarith [Real.exp_one_lt_d9, abs_nonneg y]
    have hζ_bd : ‖deriv riemannZeta z / riemannZeta z‖ ≤ (C / ε + 1 / |σ - 1|) * Real.log (|y| + 10) := by
      have heq : deriv riemannZeta z / riemannZeta z = holoLogDeriv z - 1 / (z - 1) := by
        rw [holoLogDeriv_eq_zeta hRH hz1 hz_ne1]; ring
      rw [heq]
      have h1 : ‖holoLogDeriv z‖ ≤ C * Real.log (|y| + 10) / ε := by
        have hs := hstrip z hz1 hz2
        have him : z.im = y := by simp [z]
        rw [him] at hs
        have hre : ε ≤ z.re - 1 / 2 := by simp [z]; linarith
        exact hs.trans (div_le_div_of_nonneg_left (by positivity) hε_pos hre)
      have h2 : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 / |σ - 1| := by
        rw [norm_div, norm_one]
        have hre : |σ - 1| ≤ ‖z - 1‖ := by
          have : (z - 1).re = σ - 1 := by simp [z]
          rw [← this]; exact Complex.abs_re_le_norm _
        exact one_div_le_one_div_of_le (abs_pos.mpr (sub_ne_zero.mpr hσ_ne)) hre
      calc ‖holoLogDeriv z - 1 / (z - 1)‖ ≤ ‖holoLogDeriv z‖ + ‖(1 : ℂ) / (z - 1)‖ := norm_sub_le _ _
        _ ≤ C * Real.log (|y| + 10) / ε + 1 / |σ - 1| := add_le_add h1 h2
        _ ≤ C * Real.log (|y| + 10) / ε + (1 / |σ - 1|) * Real.log (|y| + 10) := by
            have : (1 / |σ - 1|) * 1 ≤ (1 / |σ - 1|) * Real.log (|y| + 10) :=
              mul_le_mul_of_nonneg_left hlog1 (by positivity)
            linarith
        _ = (C / ε + 1 / |σ - 1|) * Real.log (|y| + 10) := by ring
    have hK_bd : ‖fejerK L (((σ - (1 / 2 + ε) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)‖ ≤
        5 * Real.exp (L * 2) / (1 + L ^ 2 * (y - t) ^ 2) := by
      have hc := fejerK_norm_le_comb hLpos (((σ - (1 / 2 + ε) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)
      have hre : |(((σ - (1 / 2 + ε) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I).re| ≤ 2 := by
        simp; rw [abs_of_nonneg (by linarith)]; linarith
      have him : (((σ - (1 / 2 + ε) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I).im = y - t := by simp
      rw [him] at hc
      refine hc.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre hLpos.le)) (by norm_num)
    rw [norm_mul]
    calc ‖deriv riemannZeta z / riemannZeta z‖ * ‖fejerK L (((σ - (1 / 2 + ε) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)‖
        ≤ ((C / ε + 1 / |σ - 1|) * Real.log (|y| + 10)) * (5 * Real.exp (L * 2) / (1 + L ^ 2 * (y - t) ^ 2)) :=
          mul_le_mul hζ_bd hK_bd (norm_nonneg _) (by positivity)
      _ = M * (Real.log (|y| + 10) / (1 + L ^ 2 * (y - t) ^ 2)) := by dsimp [M]; ring
  have hint_left := hint_vert (1 / 2 + ε) le_rfl (by linarith) (by linarith)
  have hint_right := hint_vert 2 (by linarith) le_rfl (by norm_num)
  have hint_left' : Integrable (fun y : ℝ => (deriv riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
      riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
      fejerK L (((y - t : ℝ) : ℂ) * Complex.I)) volume := by
    refine hint_left.congr (Filter.Eventually.of_forall fun y => ?_); simp
  have hint_right' : Integrable (fun y : ℝ => (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
      riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
      fejerK L (((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) volume := by
    refine hint_right.congr (Filter.Eventually.of_forall fun y => ?_)
    have hre : (2 : ℝ) - (1 / 2 + ε) = 3 / 2 - ε := by ring
    rw [hre]; norm_num
  refine ⟨hint_left', hint_right', ?_⟩
  -- Cauchy rectangle on [1/2 + ε, 2] × [-R, R]
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ x in (1 / 2 + ε)..2, G₂ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (1 / 2 + ε)..2, G₂ ((x : ℂ) + (R : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-R)..R, G₂ ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-R)..R, G₂ (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro R _
    have hsub : Set.uIcc (((1 / 2 + ε : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I).re ((2 : ℂ) + (R : ℂ) * Complex.I).re ×ℂ
        Set.uIcc (((1 / 2 + ε : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I).im ((2 : ℂ) + (R : ℂ) * Complex.I).im ⊆
        {z : ℂ | 1 / 2 < z.re} := by
      intro z hz
      have hz1 := hz.1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.re_ofNat] at hz1
      rw [Set.uIcc_of_le (by linarith : 1 / 2 + ε ≤ 2)] at hz1
      exact lt_of_lt_of_le (by linarith : 1 / 2 < 1 / 2 + ε) hz1.1
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable G₂
      (((1 / 2 + ε : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) ((2 : ℂ) + (R : ℂ) * Complex.I)
      ({(1 : ℂ), s₀} : Set ℂ) ((Set.countable_singleton 1).union (Set.countable_singleton s₀))
      (hG₂_cont.mono hsub)
      (fun z hz => by
        have hre : 1 / 2 < z.re := by
          have hz1 := hz.1.1
          simp only [Set.mem_preimage, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.re_ofNat] at hz1
          rw [min_eq_left (by linarith : 1 / 2 + ε ≤ 2)] at hz1
          linarith [hz1.1]
        have hne1 : z ≠ 1 := fun h => hz.2 (Or.inl h)
        have hnes : z ≠ s₀ := fun h => hz.2 (Or.inr h)
        exact hG₂_diff z hre hne1 hnes)
    simpa [smul_eq_mul] using h0
  -- Horizontal edges vanish as R → ∞
  have hhor : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ x in (1 / 2 + ε)..2, G₂ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro sgn hsgn
    set K_H : ℝ := 2 * (((C / ε + 1) * 2 * (5 * Real.exp (L * 2)) * 4) + ‖fejerK L (1 - s₀)‖)
    refine squeeze_zero_norm' (a := fun R : ℝ => K_H / R) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 * t + 20)] with R hR
      have hRpos : 0 < R := by linarith
      have hbd : ∀ x ∈ Set.uIoc (1 / 2 + ε) 2,
          ‖G₂ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤
            ((C / ε + 1) * 2 * (5 * Real.exp (L * 2)) * 4 + ‖fejerK L (1 - s₀)‖) / R := by
        intro x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
        have hz1 : 1 / 2 < z.re := by simp [z]; linarith [hx.1]
        have hz2 : z.re ≤ 2 := by simp [z]; linarith [hx.2]
        have hzim : |z.im| = R := by simp [z, abs_mul, hsgn, abs_of_pos hRpos]
        have hz_ne1 : z ≠ 1 := fun h => by
          have : |z.im| = 0 := by rw [h]; simp
          linarith
        rw [hG₂_eq z hz1 hz_ne1]
        have h1 : ‖z - 1‖ ≥ R := by
          have : |(z - 1).im| = R := by simp [z, abs_mul, hsgn, abs_of_pos hRpos]
          exact this ▸ Complex.abs_im_le_norm _
        have hζ : ‖deriv riemannZeta z / riemannZeta z‖ ≤ (C / ε + 1) * (2 * R) := by
          have heq : deriv riemannZeta z / riemannZeta z = holoLogDeriv z - 1 / (z - 1) := by
            rw [holoLogDeriv_eq_zeta hRH hz1 hz_ne1]; ring
          rw [heq]
          have ha : ‖holoLogDeriv z‖ ≤ C * Real.log (R + 10) / ε := by
            have hs := hstrip z hz1 hz2
            rw [hzim] at hs
            have hre : ε ≤ z.re - 1 / 2 := by simp [z]; linarith [hx.1]
            exact hs.trans (div_le_div_of_nonneg_left (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) hε_pos hre)
          have hlogR : Real.log (R + 10) ≤ 2 * R := by
            have := Real.log_le_sub_one_of_pos (by linarith : 0 < R + 10); linarith
          have hb : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
            rw [norm_div, norm_one]; exact (one_div_le_one_div_of_le hRpos h1).trans (by rw [div_le_one hRpos]; linarith)
          calc ‖holoLogDeriv z - 1 / (z - 1)‖ ≤ ‖holoLogDeriv z‖ + ‖(1 : ℂ) / (z - 1)‖ := norm_sub_le _ _
            _ ≤ C * (2 * R) / ε + 1 := add_le_add (ha.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogR (by linarith)) hε_pos.le)) hb
            _ ≤ (C / ε + 1) * (2 * R) := by
                have : C * (2 * R) / ε = (C / ε) * (2 * R) := by ring
                rw [this]; nlinarith
        have hK : ‖fejerK L (z - s₀)‖ ≤ 5 * Real.exp (L * 2) * 4 / R ^ 2 := by
          have hc := fejerK_norm_le_comb hLpos (z - s₀)
          have hre : |(z - s₀).re| ≤ 2 := by
            simp [z, s₀]; rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
          have him_ge : R / 2 ≤ |(z - s₀).im| := by
            have hsub : |(z - s₀).im| = |sgn * R - t| := by simp [z, s₀]
            rw [hsub]
            have htri : |sgn * R| - |t| ≤ |sgn * R - t| := abs_sub_abs_le_abs_sub _ _
            rw [abs_mul, hsgn, one_mul, abs_of_pos hRpos, abs_of_pos (by linarith)] at htri
            linarith
          have hden : R ^ 2 / 4 ≤ 1 + L ^ 2 * (z - s₀).im ^ 2 := by
            have hsq : R ^ 2 / 4 ≤ (z - s₀).im ^ 2 := by
              nlinarith [sq_abs (z - s₀).im]
            have hL2 : 1 ≤ L ^ 2 := by nlinarith
            nlinarith
          calc ‖fejerK L (z - s₀)‖ ≤ 5 * Real.exp (L * |(z - s₀).re|) / (1 + L ^ 2 * (z - s₀).im ^ 2) := hc
            _ ≤ 5 * Real.exp (L * 2) / (R ^ 2 / 4) := by
                apply div_le_div₀ (by positivity)
                · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre hLpos.le)) (by norm_num)
                · positivity
                · exact hden
            _ = 5 * Real.exp (L * 2) * 4 / R ^ 2 := by ring
        have hterm1 : ‖(deriv riemannZeta z / riemannZeta z) * fejerK L (z - s₀)‖ ≤
            ((C / ε + 1) * 2 * (5 * Real.exp (L * 2)) * 4) / R := by
          rw [norm_mul]
          calc ‖deriv riemannZeta z / riemannZeta z‖ * ‖fejerK L (z - s₀)‖
              ≤ ((C / ε + 1) * (2 * R)) * (5 * Real.exp (L * 2) * 4 / R ^ 2) :=
                mul_le_mul hζ hK (norm_nonneg _) (by positivity)
            _ = ((C / ε + 1) * 2 * (5 * Real.exp (L * 2)) * 4) / R := by field_simp [hRpos.ne']
        have hterm2 : ‖fejerK L (1 - s₀) / (z - 1)‖ ≤ ‖fejerK L (1 - s₀)‖ / R := by
          rw [norm_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _) hRpos h1
        calc ‖(deriv riemannZeta z / riemannZeta z) * fejerK L (z - s₀) + fejerK L (1 - s₀) / (z - 1)‖
            ≤ ‖(deriv riemannZeta z / riemannZeta z) * fejerK L (z - s₀)‖ + ‖fejerK L (1 - s₀) / (z - 1)‖ := norm_add_le _ _
          _ ≤ ((C / ε + 1) * 2 * (5 * Real.exp (L * 2)) * 4) / R + ‖fejerK L (1 - s₀)‖ / R := add_le_add hterm1 hterm2
          _ = ((C / ε + 1) * 2 * (5 * Real.exp (L * 2)) * 4 + ‖fejerK L (1 - s₀)‖) / R := (add_div _ _ _).symm
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |2 - (1 / 2 + ε)| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
      calc ‖∫ x in (1 / 2 + ε)..2, G₂ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖
          ≤ ((C / ε + 1) * 2 * (5 * Real.exp (L * 2)) * 4 + ‖fejerK L (1 - s₀)‖) / R * |2 - (1 / 2 + ε)| := hint_le
        _ ≤ ((C / ε + 1) * 2 * (5 * Real.exp (L * 2)) * 4 + ‖fejerK L (1 - s₀)‖) / R * 2 :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = K_H / R := by dsimp [K_H]; ring
    · exact tendsto_const_nhds.div_atTop tendsto_id
  -- Vertical edges as R → ∞
  set I_left : ℂ := ∫ y : ℝ, (deriv riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
      riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) * fejerK L (((y - t : ℝ) : ℂ) * Complex.I)
  set I_right : ℂ := ∫ y : ℝ, (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
      riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) * fejerK L (((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)
  have hV_right : Tendsto (fun R : ℝ => ∫ y in (-R)..R, G₂ ((2 : ℂ) + (y : ℂ) * Complex.I)) atTop
      (𝓝 (I_right + fejerK L (1 - s₀) * ((Real.pi : ℝ) : ℂ))) := by
    have heq : ∀ R : ℝ, ∫ y in (-R)..R, G₂ ((2 : ℂ) + (y : ℂ) * Complex.I) =
        (∫ y in (-R)..R, (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
          riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
          fejerK L (((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) +
        fejerK L (1 - s₀) * ((2 * Real.arctan (R / 1) : ℝ) : ℂ) := by
      intro R
      have hfun : ∀ y : ℝ, G₂ ((2 : ℂ) + (y : ℂ) * Complex.I) =
          (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
            riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
            fejerK L (((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) +
          fejerK L (1 - s₀) * ((1 : ℂ) / ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
        intro y
        rw [hG₂_eq ((2 : ℂ) + (y : ℂ) * Complex.I) (by simp; norm_num) (fun h => by have := congrArg Complex.re h; simp at this)]
        have hs1 : ((2 : ℂ) + (y : ℂ) * Complex.I) - s₀ = ((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I :=
          Complex.ext (by simp [s₀]; ring) (by simp [s₀])
        have hs2 : ((2 : ℂ) + (y : ℂ) * Complex.I) - 1 = (1 : ℂ) + (y : ℂ) * Complex.I :=
          Complex.ext (by simp; norm_num) (by simp)
        rw [hs1, hs2]; ring
      simp_rw [hfun]
      have hi1 : IntervalIntegrable (fun y : ℝ => (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
          riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
          fejerK L (((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) volume (-R) R :=
        hint_right'.intervalIntegrable
      have hi2 : IntervalIntegrable (fun y : ℝ => fejerK L (1 - s₀) * ((1 : ℂ) / ((1 : ℂ) + (y : ℂ) * Complex.I))) volume (-R) R := by
        refine (continuous_const.mul (continuous_const.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          (fun y h => by have := congrArg Complex.re h; simp at this))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
      have hinv1 : ∫ y in (-R)..R, (1 : ℂ) / ((1 : ℂ) + (y : ℂ) * Complex.I) = ((2 * Real.arctan (R / 1) : ℝ) : ℂ) := by
        simpa using integral_inv_line_main (x := 1) (by norm_num) R
      rw [hinv1]
    simp_rw [heq]
    have h1 := intervalIntegral_tendsto_integral hint_right' tendsto_neg_atTop_atBot tendsto_id
    have h2 : Tendsto (fun R : ℝ => ((2 * Real.arctan (R / 1) : ℝ) : ℂ)) atTop (𝓝 ((Real.pi : ℝ) : ℂ)) := by
      have ha : Tendsto (fun R : ℝ => 2 * Real.arctan (R / 1)) atTop (𝓝 (2 * (Real.pi / 2))) := by
        simpa [div_one] using (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2
      rw [show 2 * (Real.pi / 2) = Real.pi by ring] at ha
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ha
    exact h1.add (h2.const_mul (fejerK L (1 - s₀)))
  have hV_left : Tendsto (fun R : ℝ => ∫ y in (-R)..R, G₂ (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop
      (𝓝 (I_left + fejerK L (1 - s₀) * ((-Real.pi : ℝ) : ℂ))) := by
    have hεm : ε - 1 / 2 < 0 := by linarith
    have heq : ∀ R : ℝ, ∫ y in (-R)..R, G₂ (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        (∫ y in (-R)..R, (deriv riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
          riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          fejerK L (((y - t : ℝ) : ℂ) * Complex.I)) +
        fejerK L (1 - s₀) * ((2 * Real.arctan (R / (ε - 1 / 2)) : ℝ) : ℂ) := by
      intro R
      have hfun : ∀ y : ℝ, G₂ (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
          (deriv riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
            riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            fejerK L (((y - t : ℝ) : ℂ) * Complex.I) +
          fejerK L (1 - s₀) * ((1 : ℂ) / (((ε - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
        intro y
        rw [hG₂_eq (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) (by simp; linarith)
          (fun h => by have := congrArg Complex.re h; simp at this; linarith)]
        have hs1 : (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - s₀ = ((y - t : ℝ) : ℂ) * Complex.I :=
          Complex.ext (by simp [s₀]) (by simp [s₀])
        have hs2 : (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1 = ((ε - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I :=
          Complex.ext (by simp; ring) (by simp)
        rw [hs1, hs2]; ring
      simp_rw [hfun]
      have hi1 : IntervalIntegrable (fun y : ℝ => (deriv riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
          riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          fejerK L (((y - t : ℝ) : ℂ) * Complex.I)) volume (-R) R :=
        hint_left'.intervalIntegrable
      have hi2 : IntervalIntegrable (fun y : ℝ => fejerK L (1 - s₀) * ((1 : ℂ) / (((ε - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) volume (-R) R := by
        refine (continuous_const.mul (continuous_const.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          (fun y h => by have := congrArg Complex.re h; simp at this; linarith))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        integral_inv_line_main (x := ε - 1 / 2) hεm.ne R]
    simp_rw [heq]
    have h1 := intervalIntegral_tendsto_integral hint_left' tendsto_neg_atTop_atBot tendsto_id
    have h2 : Tendsto (fun R : ℝ => ((2 * Real.arctan (R / (ε - 1 / 2)) : ℝ) : ℂ)) atTop (𝓝 ((-Real.pi : ℝ) : ℂ)) := by
      have hdiv : Tendsto (fun R : ℝ => R / (ε - 1 / 2)) atTop atBot := by
        have hrew : (fun R : ℝ => R / (ε - 1 / 2)) = fun R => (1 / (ε - 1 / 2)) * R := by ext R; ring
        rw [hrew]
        exact tendsto_id.const_mul_atTop_of_neg (div_neg_of_pos_of_neg one_pos hεm)
      have ha : Tendsto (fun R : ℝ => 2 * Real.arctan (R / (ε - 1 / 2))) atTop (𝓝 (2 * (-(Real.pi / 2)))) :=
        ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv).const_mul 2
      rw [show 2 * (-(Real.pi / 2)) = -Real.pi by ring] at ha
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ha
    exact h1.add (h2.const_mul (fejerK L (1 - s₀)))
  -- Combine all 4 edges as R → ∞
  have hcomb : Tendsto (fun R : ℝ =>
      (∫ x in (1 / 2 + ε)..2, G₂ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (1 / 2 + ε)..2, G₂ ((x : ℂ) + (R : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-R)..R, G₂ ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-R)..R, G₂ (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))) atTop
      (𝓝 (0 - 0 + Complex.I * (I_right + fejerK L (1 - s₀) * ((Real.pi : ℝ) : ℂ)) -
        Complex.I * (I_left + fejerK L (1 - s₀) * ((-Real.pi : ℝ) : ℂ)))) := by
    have hb : Tendsto (fun R : ℝ => ∫ x in (1 / 2 + ε)..2, G₂ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa using hhor (-1) (by norm_num)
    have ht' : Tendsto (fun R : ℝ => ∫ x in (1 / 2 + ε)..2, G₂ ((x : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa using hhor 1 (by norm_num)
    exact ((hb.sub ht').add (hV_right.const_mul Complex.I)).sub (hV_left.const_mul Complex.I)
  have hzero : Tendsto (fun R : ℝ =>
      (∫ x in (1 / 2 + ε)..2, G₂ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (1 / 2 + ε)..2, G₂ ((x : ℂ) + (R : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-R)..R, G₂ ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-R)..R, G₂ (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hrect R hR).symm
  have heq0 := tendsto_nhds_unique hcomb hzero
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have hmul0 : Complex.I * ((I_right + fejerK L (1 - s₀) * ((Real.pi : ℝ) : ℂ)) -
      (I_left + fejerK L (1 - s₀) * ((-Real.pi : ℝ) : ℂ))) = 0 := by
    linear_combination heq0
  have hsub0 : (I_right + fejerK L (1 - s₀) * ((Real.pi : ℝ) : ℂ)) -
      (I_left + fejerK L (1 - s₀) * ((-Real.pi : ℝ) : ℂ)) = 0 :=
    (mul_eq_zero.mp hmul0).resolve_left hI_ne
  push_cast at hsub0 ⊢
  linear_combination -hsub0

/-- Elementary bound `∑_{k=0}^{M-1} 1 / √(k + 1) ≤ 2 * √M`. -/
private lemma sum_inv_sqrt_le (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      have hm1 : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hm1]
      have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have ham : 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) ≤ ((m : ℝ) + 1) + (m : ℝ) := by
        nlinarith [sq_nonneg (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)), hsq1, hsq0]
      nlinarith [hsq1]
    linarith

/-- Explicit bound on the `Re z = 2` Fejér integral via `LSeries_vonMangoldt` and `fejerK_fourier_eval`. -/
private lemma fejer_right_line_bound {t L : ℝ} (hL : 1 ≤ L) :
    let ε : ℝ := 1 / (4 * L)
    ‖∫ y : ℝ, (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
        fejerK L (((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)‖ ≤
      4 * Real.pi * Real.exp (L / 2) := by
  intro ε
  have hLpos : 0 < L := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 4 := by dsimp [ε]; rw [div_le_iff₀ (by linarith)]; linarith
  have hc_pos : 0 < 3 / 2 - ε := by linarith
  set s₀ : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set c : ℝ := 3 / 2 - ε
  let term : ℕ → ℝ → ℂ := fun n y =>
    (-LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I) n) *
      fejerK L ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)
  let F : ℕ → ℝ → ℂ := fun N y => ∑ n ∈ Finset.range N, term n y
  -- Pointwise convergence F N y → (ζ'/ζ)(2 + y*I) * fejerK L (c + (y - t)*I)
  have hlim : ∀ y : ℝ, Tendsto (fun N : ℕ => F N y) atTop
      (𝓝 ((deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
        fejerK L ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I))) := by
    intro y
    set s : ℂ := (2 : ℂ) + (y : ℂ) * Complex.I
    have hs1 : 1 < s.re := by simp [s]
    have hsum : HasSum (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s)
        (-deriv riemannZeta s / riemannZeta s) := by
      have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs1).hasSum
      rwa [← LSeries, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1] at h
    have hneg : HasSum (fun n => -LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n)
        (deriv riemannZeta s / riemannZeta s) := by
      simpa [neg_div] using hsum.neg
    have htend := (hneg.tendsto_sum_nat).mul_const (fejerK L ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I))
    refine htend.congr fun N => ?_
    dsimp [F, term]; rw [Finset.sum_mul]
  -- Summable LSeries norm at s = 2 for uniform domination
  have hsum2 : Summable (fun n : ℕ => ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)).norm
  set C_Λ : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖
  have hterm_norm : ∀ n : ℕ, ∀ y : ℝ,
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I) n‖ =
        ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ := by
    intro n y
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, if_neg hn, norm_div]
      congr 1
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp
  let bound : ℝ → ℝ := fun y => C_Λ * (5 * Real.exp (L * c) / (1 + L ^ 2 * (y - t) ^ 2))
  have hbound_int : Integrable bound volume := by
    have h0 : Integrable (fun u : ℝ => 1 / (1 + u ^ 2)) volume := by
      simpa [one_div] using integrable_inv_one_add_sq
    refine (((h0.comp_mul_left' hLpos.ne').comp_sub_right t).const_mul (C_Λ * (5 * Real.exp (L * c)))).congr
      (Filter.Eventually.of_forall fun y => by dsimp [bound]; ring)
  have hterm_cont : ∀ n : ℕ, Continuous (term n) := by
    intro n
    dsimp [term]
    refine Continuous.mul ?_ ((fejerK_continuous hLpos).comp
      (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const)))
    by_cases hn : n = 0
    · simp [LSeries.term, hn]; exact continuous_const
    · have hfun : (fun y : ℝ => -LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
          ((2 : ℂ) + (y : ℂ) * Complex.I) n) =
          fun y : ℝ => -((ArithmeticFunction.vonMangoldt n : ℂ) /
            Complex.exp (((2 : ℂ) + (y : ℂ) * Complex.I) * Complex.log (n : ℂ))) := by
        ext y
        simp only [LSeries.term, if_neg hn]
        congr 2
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm]
      rw [hfun]
      exact (continuous_const.div (Complex.continuous_exp.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const))
        (fun y => Complex.exp_ne_zero _)).neg
  have hterm_int : ∀ n : ℕ, Integrable (term n) volume := by
    intro n
    refine hbound_int.mono' (hterm_cont n).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    dsimp [term, bound]
    rw [norm_mul, norm_neg, hterm_norm n y]
    have h1 : ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ ≤ C_Λ :=
      hsum2.le_tsum n (fun _ _ => norm_nonneg _)
    have h2 : ‖fejerK L ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)‖ ≤ 5 * Real.exp (L * c) / (1 + L ^ 2 * (y - t) ^ 2) := by
      have hc := fejerK_norm_le_comb hLpos ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)
      simpa [abs_of_pos hc_pos] using hc
    exact mul_le_mul h1 h2 (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  have hF_dom : ∀ N : ℕ, ∀ᵐ y ∂volume, ‖F N y‖ ≤ bound y := by
    intro N
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp [F, term, bound]
    calc ‖∑ n ∈ Finset.range N, (-LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
          ((2 : ℂ) + (y : ℂ) * Complex.I) n) * fejerK L ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑ n ∈ Finset.range N, ‖(-LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
          ((2 : ℂ) + (y : ℂ) * Complex.I) n) * fejerK L ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)‖ :=
          norm_sum_le _ _
      _ = (∑ n ∈ Finset.range N, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) *
          ‖fejerK L ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_neg, hterm_norm n y]
      _ ≤ C_Λ * (5 * Real.exp (L * c) / (1 + L ^ 2 * (y - t) ^ 2)) := by
          apply mul_le_mul (hsum2.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _)
          · have hc := fejerK_norm_le_comb hLpos ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)
            simpa [abs_of_pos hc_pos] using hc
          · exact norm_nonneg _
          · exact tsum_nonneg fun _ => norm_nonneg _
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) volume := fun N =>
    (continuous_finsetSum _ fun n _ => hterm_cont n).aestronglyMeasurable
  have htend_int := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_dom
    (Filter.Eventually.of_forall hlim)
  -- Evaluate ∫ y, term n y explicitly using fejerK_fourier_eval
  have heval_term : ∀ n : ℕ, ∫ y : ℝ, term n y =
      if n < 2 then 0
      else (-(ArithmeticFunction.vonMangoldt n : ℂ)) * ((n : ℂ) ^ (-s₀)) *
        (((2 * Real.pi / L) * max 0 (1 - Real.log (n : ℝ) / L) : ℝ) : ℂ) := by
    intro n
    by_cases hn2 : n < 2
    · rw [if_pos hn2]
      have h0 : ∀ y : ℝ, term n y = 0 := by
        intro y
        interval_cases n
        · simp [term, LSeries.term]
        · simp [term, LSeries.term, ArithmeticFunction.vonMangoldt_apply_one]
      simp [h0]
    · rw [if_neg hn2]
      have hn_ge2 : 2 ≤ n := Nat.le_of_not_lt hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ne : n ≠ 0 := by omega
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hshift := integral_add_left_eq_self (μ := volume) (term n) t
      rw [← hshift]
      have hrew : ∀ u : ℝ, term n (t + u) =
          ((-(ArithmeticFunction.vonMangoldt n : ℂ)) * ((n : ℂ) ^ (-s₀))) *
            (Complex.exp (-(Real.log (n : ℝ) : ℂ) * ((c : ℂ) + (u : ℂ) * Complex.I)) *
              fejerK L ((c : ℂ) + (u : ℂ) * Complex.I)) := by
        intro u
        dsimp [term]
        simp only [LSeries.term, if_neg hn_ne, add_sub_cancel_left]
        have hcpow : ((n : ℂ) ^ ((2 : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I))⁻¹ =
            (n : ℂ) ^ (-s₀) * Complex.exp (-(Real.log (n : ℝ) : ℂ) * ((c : ℂ) + (u : ℂ) * Complex.I)) := by
          rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn_ne),
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn_ne), ← Complex.exp_add]
          congr 1
          rw [show Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) from (Complex.ofReal_log hn_pos.le).symm]
          have hsum_s : s₀ + ((c : ℂ) + (u : ℂ) * Complex.I) = (2 : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I :=
            Complex.ext (by simp [s₀, c]; ring) (by simp [s₀, c])
          rw [← hsum_s]; ring
        rw [div_eq_mul_inv, hcpow]; ring
      simp_rw [hrew]
      rw [integral_const_mul, fejerK_fourier_eval hLpos hc_pos hlog_pos]
  -- For N > Nat.floor (Real.exp L), ∫ F N is constant equal to finite sum up to M = Nat.floor (Real.exp L)
  set M : ℕ := Nat.floor (Real.exp L)
  have hconst : ∀ N : ℕ, M + 1 ≤ N →
      ∫ y : ℝ, F N y = ∑ n ∈ Finset.range (M + 1), ∫ y : ℝ, term n y := by
    intro N hN
    have hint_sum : ∫ y : ℝ, F N y = ∑ n ∈ Finset.range N, ∫ y : ℝ, term n y :=
      integral_finsetSum _ fun n _ => hterm_int n
    rw [hint_sum]
    refine (Finset.sum_subset (Finset.range_mono hN) fun n _ hnM => ?_).symm
    rw [Finset.mem_range, not_lt] at hnM
    rw [heval_term n]
    split_ifs with hlt
    · rfl
    · have hexp_lt : Real.exp L < (n : ℝ) := by
        have h1 : Real.exp L < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp L)
        have h2 : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnM
        linarith
      have hlog_gt : L < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < n))).mpr hexp_lt
      have hmax0 : max (0 : ℝ) (1 - Real.log (n : ℝ) / L) = 0 := by
        rw [max_eq_left]
        have : 1 < Real.log (n : ℝ) / L := (one_lt_div hLpos).mpr hlog_gt
        linarith
      simp [hmax0]
  have heq_fin : ∫ y : ℝ, (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
      riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
      fejerK L ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) =
      ∑ n ∈ Finset.range (M + 1), ∫ y : ℝ, term n y := by
    refine tendsto_nhds_unique htend_int ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (M + 1)] with N hN
    exact (hconst N hN).symm
  rw [heq_fin]
  -- Bound the norm of the finite sum by 4 * π * exp (L / 2)
  have hterm_bd : ∀ n ∈ Finset.range (M + 1),
      ‖∫ y : ℝ, term n y‖ ≤ if n = 0 then 0 else (2 * Real.pi) * (1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [heval_term n]
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [if_neg hn0]
      split_ifs with hlt
      · simp; positivity
      · have hn_ge2 : 2 ≤ n := Nat.le_of_not_lt hlt
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        have hlog_le : Real.log (n : ℝ) ≤ L := by
          have hnM : (n : ℝ) ≤ Real.exp L := by
            have h1 : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hn
            exact h1.trans (Nat.floor_le (Real.exp_pos L).le)
          exact (Real.log_le_iff_le_exp hn_pos).mpr hnM
        have hmax_le : max (0 : ℝ) (1 - Real.log (n : ℝ) / L) ≤ 1 := by
          refine max_le (by norm_num) ?_
          have : 0 ≤ Real.log (n : ℝ) / L := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hLpos.le
          linarith
        have hcpow_norm : ‖(n : ℂ) ^ (-s₀)‖ ≤ 1 / Real.sqrt (n : ℝ) := by
          rw [Complex.norm_natCast_cpow_of_pos (by omega), show (-s₀).re = -(1 / 2 + ε) by simp [s₀]]
          have h1 : (n : ℝ) ^ (-(1 / 2 + ε)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
          have h2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
            rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, one_div]
          linarith
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hΛ_nn, Real.norm_of_nonneg (mul_nonneg (by positivity) (le_max_left _ _))]
        calc ArithmeticFunction.vonMangoldt n * ‖(n : ℂ) ^ (-s₀)‖ * ((2 * Real.pi / L) * max 0 (1 - Real.log (n : ℝ) / L))
            ≤ L * (1 / Real.sqrt (n : ℝ)) * ((2 * Real.pi / L) * 1) := by
              apply mul_le_mul
              · exact mul_le_mul (hΛ_le.trans hlog_le) hcpow_norm (norm_nonneg _) hLpos.le
              · exact mul_le_mul_of_nonneg_left hmax_le (by positivity)
              · exact mul_nonneg (by positivity) (le_max_left _ _)
              · positivity
          _ = 2 * Real.pi * (1 / Real.sqrt (n : ℝ)) := by field_simp [hLpos.ne']
  calc ‖∑ n ∈ Finset.range (M + 1), ∫ y : ℝ, term n y‖
      ≤ ∑ n ∈ Finset.range (M + 1), ‖∫ y : ℝ, term n y‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (M + 1), (if n = 0 then (0 : ℝ) else (2 * Real.pi) * (1 / Real.sqrt (n : ℝ))) :=
        Finset.sum_le_sum hterm_bd
    _ = ∑ k ∈ Finset.range M, (2 * Real.pi) * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_range_succ']; simp
    _ = (2 * Real.pi) * ∑ k ∈ Finset.range M, (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Real.pi) * (2 * Real.sqrt (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le M) (by positivity)
    _ ≤ (2 * Real.pi) * (2 * Real.exp (L / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc Real.sqrt (M : ℝ) ≤ Real.sqrt (Real.exp L) := Real.sqrt_le_sqrt (Nat.floor_le (Real.exp_pos L).le)
          _ = Real.exp (L / 2) := by
              rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos L).le (Real.exp_pos (L / 2)).le, sq, ← Real.exp_add]
              ring_nf
    _ = 4 * Real.pi * Real.exp (L / 2) := by ring

/-- Under RH, short-interval zero count: for `t ≥ 100` and `1 ≤ L ≤ log(log t)`,
any finite set `F` of zeros with `|ρ.im - t| ≤ 1 / L` satisfies
`∑ ρ ∈ F, Qa ρ ≤ 1850 * (log t / L)`. -/
theorem short_interval_zero_count (hRH : RiemannHypothesis) :
    ∃ C_z : ℝ, 1 ≤ C_z ∧ ∀ t : ℝ, 100 ≤ t → ∀ L : ℝ, 1 ≤ L → L ≤ Real.log (Real.log t) →
      ∀ F : Finset ℂ, (∀ ρ ∈ F, |ρ.im - t| ≤ 1 / L) →
        ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ C_z * (Real.log t / L) := by
  refine ⟨2500, by norm_num, fun t ht L hL1 hLlog F hF => ?_⟩
  have hLpos : 0 < L := by linarith
  set ε : ℝ := 1 / (4 * L)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 4 := by dsimp [ε]; rw [div_le_iff₀ (by linarith)]; linarith
  set s₀ : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
  obtain ⟨hint_left, _, hshift⟩ := fejer_cauchy_shift hRH ht hL1
  have hright_bd := fejer_right_line_bound (t := t) hL1
  -- Define g_xi(y) = Re(xi'/xi(1/2+ε+iy)) * Re(fejerK L (i(y-t)))
  let g_xi : ℝ → ℝ := fun y =>
    (deriv OMA.RobinHadamard.xi (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
      OMA.RobinHadamard.xi (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re *
    (fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re
  let g_ζ : ℝ → ℝ := fun y =>
    ((deriv riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
      riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
      fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re
  let g_rem : ℝ → ℝ := fun y =>
    (1 / (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
      1 / ((((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1) -
      Complex.log (Real.pi : ℂ) / 2 +
      Complex.digamma ((((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2) / 2).re *
    (fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re
  have hg_split : ∀ y : ℝ, g_xi y = g_ζ y + g_rem y := by
    intro y
    set z : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hz_re : 1 / 2 < z.re := by simp [z]; linarith
    have hz0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
    have hz1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
    have hG : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := fun m hm => by
      have := congrArg Complex.re hm; simp [z] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hζ := zeta_ne_zero_of_half_lt hRH hz_re
    have hQT := OMA.RobinHadamard.QT hz0 hz1 hG hζ
    have hKim : (fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).im = 0 := by
      rw [fejerK_on_imag hLpos (y - t)]; simp
    dsimp only [g_xi, g_ζ, g_rem]
    change (deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z).re * _ =
      ((deriv riemannZeta z / riemannZeta z) * _).re +
      (1 / z + 1 / (z - 1) - Complex.log (Real.pi : ℂ) / 2 + Complex.digamma (z / 2) / 2).re * _
    rw [hQT, Complex.mul_re, hKim, mul_zero, sub_zero, Complex.add_re]
    ring
  have hint_gζ : Integrable g_ζ volume := Complex.reCLM.integrable_comp hint_left
  have hrem_bd : ∀ y : ℝ, |g_rem y| ≤ 75 * (Real.log (|y| + 10) / (1 + L ^ 2 * (y - t) ^ 2)) := by
    intro y
    set z : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hlog1 : 1 ≤ Real.log (|y| + 10) := by
      rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg y])]
      linarith [Real.exp_one_lt_d9, abs_nonneg y]
    have h1z : ‖(1 : ℂ) / z‖ ≤ 2 := by
      rw [norm_div, norm_one]
      have : (1 / 2 : ℝ) ≤ ‖z‖ := (by simp [z]; linarith : (1 / 2 : ℝ) ≤ z.re).trans (Complex.re_le_norm _)
      exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)
    have h1z1 : ‖(1 : ℂ) / (z - 1)‖ ≤ 4 := by
      rw [norm_div, norm_one]
      have : (1 / 4 : ℝ) ≤ ‖z - 1‖ := by
        have hre : (z - 1).re = ε - 1 / 2 := by simp [z]; ring
        have habs : 1 / 4 ≤ |(z - 1).re| := by rw [hre, abs_of_neg (by linarith)]; linarith
        exact habs.trans (Complex.abs_re_le_norm _)
      exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)
    have hpi : ‖Complex.log (Real.pi : ℂ) / 2‖ ≤ 1 := by
      rw [← Complex.ofReal_log Real.pi_pos.le, norm_div, Complex.norm_real, Complex.norm_ofNat]
      have h1 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
      have h2 : Real.log Real.pi ≤ 2 := by
        rw [Real.log_le_iff_le_exp Real.pi_pos]
        have hgt : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he2]; nlinarith [Real.pi_lt_four]
      rw [Real.norm_of_nonneg h1]; linarith
    have hdg : ‖Complex.digamma (z / 2) / 2‖ ≤ (Real.log (|y| + 10) + 13) / 2 := by
      have h := digamma_half_bound (s := z) (by simp [z]; linarith) (by simp [z]; linarith)
      have him : z.im = y := by simp [z]
      rw [him] at h
      have hlg : Real.log (|y| / 2 + 2) ≤ Real.log (|y| + 10) :=
        Real.log_le_log (by positivity) (by linarith [abs_nonneg y])
      rw [norm_div, Complex.norm_ofNat]; linarith
    have hnorm_rem : |(1 / z + 1 / (z - 1) - Complex.log (Real.pi : ℂ) / 2 + Complex.digamma (z / 2) / 2).re| ≤
        15 * Real.log (|y| + 10) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      have htri1 := norm_add_le (1 / z + 1 / (z - 1) - Complex.log (Real.pi : ℂ) / 2) (Complex.digamma (z / 2) / 2)
      have htri2 := norm_sub_le (1 / z + 1 / (z - 1)) (Complex.log (Real.pi : ℂ) / 2)
      have htri3 := norm_add_le (1 / z) (1 / (z - 1))
      linarith
    have hK_bd : |(fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re| ≤ 5 / (1 + L ^ 2 * (y - t) ^ 2) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      have hc := fejerK_norm_le_comb hLpos (((y - t : ℝ) : ℂ) * Complex.I)
      simpa using hc
    dsimp [g_rem]
    rw [abs_mul]
    calc |(1 / z + 1 / (z - 1) - Complex.log (Real.pi : ℂ) / 2 + Complex.digamma (z / 2) / 2).re| *
          |(fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re|
        ≤ (15 * Real.log (|y| + 10)) * (5 / (1 + L ^ 2 * (y - t) ^ 2)) :=
          mul_le_mul hnorm_rem hK_bd (abs_nonneg _) (by positivity)
      _ = 75 * (Real.log (|y| + 10) / (1 + L ^ 2 * (y - t) ^ 2)) := by ring
  have hint_grem : Integrable g_rem volume := by
    have hcont : Continuous g_rem := by
      have hline : Continuous (fun y : ℝ => ((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have h1 : Continuous (fun y : ℝ => (1 / (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
          1 / ((((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1) -
          Complex.log (Real.pi : ℂ) / 2 +
          Complex.digamma ((((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2) / 2).re) := by
        refine Complex.continuous_re.comp ?_
        have ha : Continuous (fun y : ℝ => (1 : ℂ) / (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
          continuous_const.div hline (fun y h => by have := congrArg Complex.re h; simp at this; linarith)
        have hb : Continuous (fun y : ℝ => (1 : ℂ) / ((((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)) :=
          continuous_const.div (hline.sub continuous_const) (fun y h => by have := congrArg Complex.re h; simp at this; linarith)
        have hc : Continuous (fun y : ℝ => Complex.digamma ((((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2) / 2) := by
          rw [continuous_iff_continuousAt]
          intro y
          set w : ℂ := (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2
          have hw_re : 0 < w.re := by simp [w]; linarith
          have hG_an : AnalyticAt ℂ Complex.Gamma w := by
            have hdiff_on : DifferentiableOn ℂ Complex.Gamma {u : ℂ | 0 < u.re} := fun u hu =>
              (Complex.differentiableAt_Gamma u fun m hm => by
                have hu' : 0 < u.re := hu
                have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
            exact (hdiff_on.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) w hw_re
          have hd_dig : ContinuousAt Complex.digamma w := by
            have hfun : Complex.digamma = fun u => deriv Complex.Gamma u / Complex.Gamma u := by
              ext u; simp [Complex.digamma, logDeriv_apply]
            rw [hfun]
            exact (hG_an.deriv.differentiableAt.div hG_an.differentiableAt (Complex.Gamma_ne_zero_of_re_pos hw_re)).continuousAt
          exact (ContinuousAt.comp (g := Complex.digamma)
            (f := fun u : ℝ => (((1 / 2 + ε : ℝ) : ℂ) + (u : ℂ) * Complex.I) / 2)
            hd_dig (hline.continuousAt.div_const 2)).div_const 2
        exact ((ha.add hb).sub continuous_const).add hc
      have h2 : Continuous (fun y : ℝ => (fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re) :=
        Complex.continuous_re.comp ((fejerK_continuous hLpos).comp
          ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const))
      exact h1.mul h2
    refine ((integrable_log_div_quad t hLpos).const_mul 75).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hrem_bd y)
  have hint_gxi : Integrable g_xi volume :=
    (hint_gζ.add hint_grem).congr (Filter.Eventually.of_forall fun y => (hg_split y).symm)
  -- Upper bound on ∫ g_xi
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hexp_L2 : Real.exp (L / 2) ≤ 2 * (Real.log t / L) := by
    have h1 : Real.exp (L / 2) ≤ (Real.log t) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hlogt_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.log (Real.log t) ≤ 2 * (Real.log t) ^ (1 / 2 : ℝ) := by
      have ha := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogt_pos (1 / 2 : ℝ))
      rw [Real.log_rpow hlogt_pos] at ha
      linarith
    have hsq : (Real.log t) ^ (1 / 2 : ℝ) * (Real.log t) ^ (1 / 2 : ℝ) = Real.log t := by
      rw [← Real.rpow_add hlogt_pos]; norm_num
    have h3 : (Real.log t) ^ (1 / 2 : ℝ) * L ≤ 2 * Real.log t := by
      calc (Real.log t) ^ (1 / 2 : ℝ) * L ≤ (Real.log t) ^ (1 / 2 : ℝ) * Real.log (Real.log t) :=
            mul_le_mul_of_nonneg_left hLlog (Real.rpow_nonneg hlogt_pos.le _)
        _ ≤ (Real.log t) ^ (1 / 2 : ℝ) * (2 * (Real.log t) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hlogt_pos.le _)
        _ = 2 * ((Real.log t) ^ (1 / 2 : ℝ) * (Real.log t) ^ (1 / 2 : ℝ)) := by ring
        _ = 2 * Real.log t := by rw [hsq]
    exact h1.trans (by rw [mul_div_assoc', le_div_iff₀ hLpos]; exact h3)
  have hfejer_1s₀ : ‖fejerK L (1 - s₀)‖ ≤ 5 * Real.exp (L / 2) := by
    have hc := fejerK_norm_le_comb hLpos (1 - s₀)
    have hre : |(1 - s₀).re| ≤ 1 / 2 := by
      simp [s₀]; rw [abs_of_nonneg (by linarith)]; linarith
    have hden : (1 : ℝ) ≤ 1 + L ^ 2 * (1 - s₀).im ^ 2 := by nlinarith [sq_nonneg (1 - s₀).im]
    calc ‖fejerK L (1 - s₀)‖ ≤ 5 * Real.exp (L * |(1 - s₀).re|) / (1 + L ^ 2 * (1 - s₀).im ^ 2) := hc
      _ ≤ 5 * Real.exp (L * (1 / 2)) / 1 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre hLpos.le)) (by norm_num))
            one_pos hden
      _ = 5 * Real.exp (L / 2) := by ring_nf
  have hupper_gζ : ∫ y : ℝ, g_ζ y ≤ 240 * (Real.log t / L) := by
    have hre_comm : ∫ y : ℝ, g_ζ y = (∫ y : ℝ, (deriv riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) * fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re := by
      simpa [g_ζ, ε] using Complex.reCLM.integral_comp_comm hint_left
    rw [hre_comm]
    refine (Complex.re_le_norm _).trans ?_
    rw [hshift]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    calc ‖(∫ y : ℝ, (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
            riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
            fejerK L (((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) +
            ((2 * Real.pi : ℝ) : ℂ) * fejerK L (1 - s₀)‖
        ≤ ‖∫ y : ℝ, (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
            riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
            fejerK L (((3 / 2 - ε : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)‖ +
            ‖((2 * Real.pi : ℝ) : ℂ) * fejerK L (1 - s₀)‖ := norm_add_le _ _
      _ ≤ 4 * Real.pi * Real.exp (L / 2) + (2 * Real.pi) * (5 * Real.exp (L / 2)) := by
          apply add_le_add hright_bd
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hfejer_1s₀ (by positivity)
      _ = 14 * Real.pi * Real.exp (L / 2) := by ring
      _ ≤ 120 * Real.exp (L / 2) := by nlinarith [Real.exp_pos (L / 2)]
      _ ≤ 240 * (Real.log t / L) := by linarith
  have hupper_grem : ∫ y : ℝ, g_rem y ≤ 900 * (Real.log t / L) := by
    calc ∫ y : ℝ, g_rem y
        ≤ ∫ y : ℝ, 75 * (Real.log (|y| + 10) / (1 + L ^ 2 * (y - t) ^ 2)) :=
          integral_mono hint_grem ((integrable_log_div_quad t hLpos).const_mul 75) fun y => (le_abs_self _).trans (hrem_bd y)
      _ = 75 * ∫ y : ℝ, Real.log (|y| + 10) / (1 + L ^ 2 * (y - t) ^ 2) := integral_const_mul _ _
      _ ≤ 75 * (12 * Real.log t / L) := mul_le_mul_of_nonneg_left (integral_log_div_quad_le ht hL1) (by norm_num)
      _ = 900 * (Real.log t / L) := by ring
  have hupper_gxi : ∫ y : ℝ, g_xi y ≤ 1140 * (Real.log t / L) := by
    have heq : ∫ y : ℝ, g_xi y = (∫ y : ℝ, g_ζ y) + ∫ y : ℝ, g_rem y := by
      have : g_xi = fun y => g_ζ y + g_rem y := funext hg_split
      rw [this, integral_add hint_gζ hint_grem]
    linarith
  -- Lower bound on ∫ g_xi from each zero ρ ∈ F
  let term_ρ : ℂ → ℝ → ℝ := fun ρ y =>
    (OMA.RobinHadamard.Qa ρ : ℝ) * (ε / (ε ^ 2 + (y - ρ.im) ^ 2)) * (fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re
  have hterm_ρ_int : ∀ ρ : ℂ, Integrable (term_ρ ρ) volume := by
    intro ρ
    have hcont : Continuous (term_ρ ρ) := by
      dsimp [term_ρ]
      refine (continuous_const.mul (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => by dsimp; nlinarith [sq_nonneg (y - ρ.im)]))).mul ?_
      exact Complex.continuous_re.comp ((fejerK_continuous hLpos).comp
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const))
    have h0 : Integrable (fun u : ℝ => 1 / (1 + u ^ 2)) volume := by
      simpa [one_div] using integrable_inv_one_add_sq
    have hdom : Integrable (fun y : ℝ => ((OMA.RobinHadamard.Qa ρ : ℝ) * (1 / ε) * 5) / (1 + (L * (y - t)) ^ 2)) volume := by
      refine (((h0.comp_mul_left' hLpos.ne').comp_sub_right t).const_mul ((OMA.RobinHadamard.Qa ρ : ℝ) * (1 / ε) * 5)).congr
        (Filter.Eventually.of_forall fun y => by ring)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    dsimp [term_ρ]
    have hnn : 0 ≤ (OMA.RobinHadamard.Qa ρ : ℝ) * (ε / (ε ^ 2 + (y - ρ.im) ^ 2)) * (fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (fejerK_imag_nonneg hLpos (y - t)).1
    rw [abs_of_nonneg hnn]
    have h1 : ε / (ε ^ 2 + (y - ρ.im) ^ 2) ≤ 1 / ε := by
      rw [div_le_div_iff₀ (by positivity) hε_pos]; nlinarith [sq_nonneg (y - ρ.im)]
    have h2 : (fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re ≤ 5 / (1 + (L * (y - t)) ^ 2) := by
      refine (Complex.re_le_norm _).trans ?_
      have hc := fejerK_norm_le_comb hLpos (((y - t : ℝ) : ℂ) * Complex.I)
      have hsq : L ^ 2 * (y - t) ^ 2 = (L * (y - t)) ^ 2 := by ring
      simpa [hsq] using hc
    calc (OMA.RobinHadamard.Qa ρ : ℝ) * (ε / (ε ^ 2 + (y - ρ.im) ^ 2)) * (fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re
        ≤ ((OMA.RobinHadamard.Qa ρ : ℝ) * (1 / ε)) * (5 / (1 + (L * (y - t)) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (fejerK_imag_nonneg hLpos (y - t)).1 (by positivity)
      _ = ((OMA.RobinHadamard.Qa ρ : ℝ) * (1 / ε) * 5) / (1 + (L * (y - t)) ^ 2) := by ring
  have hpt_low : ∀ y : ℝ, (∑ ρ ∈ F, term_ρ ρ y) ≤ g_xi y := by
    intro y
    set z : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I
    obtain ⟨hsum_p, heq_p⟩ := re_xi_logDeriv_eq_tsum hRH (z := z) (by simp [z]; linarith)
    have hsum_le : ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) * (ε / (ε ^ 2 + (y - ρ.im) ^ 2)) ≤
        (deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z).re := by
      rw [heq_p]
      have hrew : (fun ρ : ℂ => (OMA.RobinHadamard.Qa ρ : ℝ) * ((z.re - 1 / 2) / ((z.re - 1 / 2) ^ 2 + (z.im - ρ.im) ^ 2))) =
          fun ρ => (OMA.RobinHadamard.Qa ρ : ℝ) * (ε / (ε ^ 2 + (y - ρ.im) ^ 2)) := by
        ext ρ; simp [z]
      rw [hrew] at hsum_p ⊢
      exact hsum_p.sum_le_tsum F fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity)
    dsimp [term_ρ, g_xi]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum_le (fejerK_imag_nonneg hLpos (y - t)).1
  have hρ_low : ∀ ρ ∈ F, (1 / 2 : ℝ) * (OMA.RobinHadamard.Qa ρ : ℝ) ≤ ∫ y : ℝ, term_ρ ρ y := by
    intro ρ hρ
    have hnn : 0 ≤ᵐ[volume] term_ρ ρ := Filter.Eventually.of_forall fun y =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (fejerK_imag_nonneg hLpos (y - t)).1
    have hset_le : ∫ y in Set.Icc (ρ.im - ε) (ρ.im + ε), term_ρ ρ y ≤ ∫ y : ℝ, term_ρ ρ y :=
      setIntegral_le_integral (hterm_ρ_int ρ) hnn
    have hconst_le : ∀ y ∈ Set.Icc (ρ.im - ε) (ρ.im + ε),
        (OMA.RobinHadamard.Qa ρ : ℝ) * (1 / (4 * ε)) ≤ term_ρ ρ y := by
      intro y hy
      dsimp [term_ρ]
      have hy_dist : |y - ρ.im| ≤ ε := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hyt_dist : |y - t| ≤ 5 / (4 * L) := by
        have htri : |y - t| ≤ |y - ρ.im| + |ρ.im - t| := by
          have := abs_add_le (y - ρ.im) (ρ.im - t); simpa using this
        have hρt := hF ρ hρ
        have hsum_L : 1 / (4 * L) + 1 / L = 5 / (4 * L) := by field_simp [hLpos.ne']; ring
        dsimp [ε] at hy_dist
        linarith
      have hK_ge : 1 / 2 ≤ (fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re :=
        fejerK_imag_ge_half hLpos hyt_dist
      have hP_ge : 1 / (2 * ε) ≤ ε / (ε ^ 2 + (y - ρ.im) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : (y - ρ.im) ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (y - ρ.im), abs_nonneg (y - ρ.im)]
        nlinarith
      calc (OMA.RobinHadamard.Qa ρ : ℝ) * (1 / (4 * ε))
          = ((OMA.RobinHadamard.Qa ρ : ℝ) * (1 / (2 * ε))) * (1 / 2) := by ring
        _ ≤ ((OMA.RobinHadamard.Qa ρ : ℝ) * (ε / (ε ^ 2 + (y - ρ.im) ^ 2))) *
            (fejerK L (((y - t : ℝ) : ℂ) * Complex.I)).re :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP_ge (Nat.cast_nonneg _)) hK_ge (by norm_num) (by positivity)
    have hvol : ∫ _y in Set.Icc (ρ.im - ε) (ρ.im + ε), ((OMA.RobinHadamard.Qa ρ : ℝ) * (1 / (4 * ε))) =
        (1 / 2 : ℝ) * (OMA.RobinHadamard.Qa ρ : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      field_simp [hε_pos.ne']
      ring
    have hint_c : IntegrableOn (fun _y : ℝ => (OMA.RobinHadamard.Qa ρ : ℝ) * (1 / (4 * ε)))
        (Set.Icc (ρ.im - ε) (ρ.im + ε)) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    calc (1 / 2 : ℝ) * (OMA.RobinHadamard.Qa ρ : ℝ)
        = ∫ _y in Set.Icc (ρ.im - ε) (ρ.im + ε), ((OMA.RobinHadamard.Qa ρ : ℝ) * (1 / (4 * ε))) := hvol.symm
      _ ≤ ∫ y in Set.Icc (ρ.im - ε) (ρ.im + ε), term_ρ ρ y :=
          setIntegral_mono_on hint_c (hterm_ρ_int ρ).integrableOn measurableSet_Icc hconst_le
      _ ≤ ∫ y : ℝ, term_ρ ρ y := hset_le
  have hsum_low : (1 / 2 : ℝ) * ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ ∫ y : ℝ, g_xi y := by
    calc (1 / 2 : ℝ) * ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ)
        = ∑ ρ ∈ F, (1 / 2 : ℝ) * (OMA.RobinHadamard.Qa ρ : ℝ) := Finset.mul_sum _ _ _
      _ ≤ ∑ ρ ∈ F, ∫ y : ℝ, term_ρ ρ y := Finset.sum_le_sum hρ_low
      _ = ∫ y : ℝ, ∑ ρ ∈ F, term_ρ ρ y := (integral_finsetSum F fun ρ _ => hterm_ρ_int ρ).symm
      _ ≤ ∫ y : ℝ, g_xi y := integral_mono (integrable_finsetSum F fun ρ _ => hterm_ρ_int ρ) hint_gxi hpt_low
  have hlogL_nn : 0 ≤ Real.log t / L := div_nonneg hlogt_pos.le hLpos.le
  linarith

end OMA.ShortZeroCountMain273412


namespace OMA.Karatsuba273412

open Complex Filter Topology MeasureTheory OMA.HalfDisk273412 OMA.ZetaStrip273412
  OMA.ShortZeroCountMain273412

/-- Exact telescopic bound `∑_{k < N} (k + 2) / 2^k ≤ 6`. -/
private lemma sum_k_add_two_div_two_pow (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 6 := by
  have hid : ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k =
      6 - (2 * (N : ℝ) + 6) / (2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp [h2]
      ring
  rw [hid]
  have hnn : 0 ≤ (2 * (N : ℝ) + 6) / (2 : ℝ) ^ N := by positivity
  linarith

/-- Exact Poisson integral along `[1/2 + δ, 2]`. -/
private lemma integral_poisson_exact {δ a : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 3 / 2) :
    ∫ σ in (1 / 2 + δ)..(2 : ℝ), (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + a ^ 2) =
      (1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + a ^ 2) / (δ ^ 2 + a ^ 2)) := by
  let F : ℝ → ℝ := fun σ => (1 / 2) * Real.log ((σ - 1 / 2) ^ 2 + a ^ 2)
  have hden_pos : ∀ σ ∈ Set.uIcc (1 / 2 + δ) (2 : ℝ), 0 < (σ - 1 / 2) ^ 2 + a ^ 2 := by
    intro σ hσ
    rw [Set.uIcc_of_le (by linarith)] at hσ
    have h1 : δ ≤ σ - 1 / 2 := by linarith [hσ.1]
    nlinarith [sq_nonneg a]
  have hd : ∀ σ ∈ Set.uIcc (1 / 2 + δ) (2 : ℝ),
      HasDerivAt F ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + a ^ 2)) σ := by
    intro σ hσ
    have hpos := hden_pos σ hσ
    have h1 : HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 2 + a ^ 2) (2 * (σ - 1 / 2)) σ := by
      have ha : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 σ := (hasDerivAt_id σ).sub_const (1 / 2)
      have hb := ha.pow 2
      simpa using hb.add_const (a ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => Real.log ((x - 1 / 2) ^ 2 + a ^ 2))
        ((2 * (σ - 1 / 2)) / ((σ - 1 / 2) ^ 2 + a ^ 2)) σ :=
      h1.log hpos.ne'
    refine (h2.const_mul (1 / 2)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun σ : ℝ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + a ^ 2)) volume (1 / 2 + δ) 2 := by
    have hcont : ContinuousOn (fun σ : ℝ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + a ^ 2)) (Set.uIcc (1 / 2 + δ) 2) :=
      (continuous_id.sub continuous_const).continuousOn.div
        (((continuous_id.sub continuous_const).pow 2).add continuous_const).continuousOn
        (fun σ hσ => (hden_pos σ hσ).ne')
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [F]
  rw [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, show (1 / 2 + δ) - 1 / 2 = δ by ring,
    ← mul_sub, ← Real.log_div (by positivity) (by positivity)]

/-- Elementary bound `Real.log (a + m + 11) ≤ Real.log (a + 10) * (1 + 4 * m ^ (1/2))`. -/
private lemma log_shift_le_k {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    Real.log (a + (m : ℝ) + 11) ≤ Real.log (a + 10) * (1 + 4 * (m : ℝ) ^ (1 / 2 : ℝ)) := by
  have h10 : (1 : ℝ) ≤ Real.log (a + 10) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hprod : a + (m : ℝ) + 11 ≤ (a + 10) * ((m : ℝ) + 2) := by nlinarith
  have hlog : Real.log (a + (m : ℝ) + 11) ≤ Real.log (a + 10) + Real.log ((m : ℝ) + 2) := by
    calc Real.log (a + (m : ℝ) + 11) ≤ Real.log ((a + 10) * ((m : ℝ) + 2)) :=
          Real.log_le_log (by linarith) hprod
      _ = Real.log (a + 10) + Real.log ((m : ℝ) + 2) :=
          Real.log_mul (by linarith) (by linarith)
  have hlogm : Real.log ((m : ℝ) + 2) ≤ 4 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((m : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have h3 : (m : ℝ) + 2 ≤ 4 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      calc Real.sqrt ((m : ℝ) + 2) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt h3
        _ = 2 * Real.sqrt (m : ℝ) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have h1 : Real.log (((m : ℝ) + 2) ^ (1 / 2 : ℝ)) ≤ ((m : ℝ) + 2) ^ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  have hrp_nn : 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  nlinarith

/-- Shell 1 bound: zeros with `|ρ.im - t| ≤ 1 / log(log t)`. -/
private lemma shell1_bound {C_z t δ : ℝ}
    (hshort : ∀ t : ℝ, 100 ≤ t → ∀ L : ℝ, 1 ≤ L → L ≤ Real.log (Real.log t) →
      ∀ F : Finset ℂ, (∀ ρ ∈ F, |ρ.im - t| ≤ 1 / L) →
        ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ C_z * (Real.log t / L))
    (ht100 : 100 ≤ t) (hlogt : 16 ≤ Real.log t) (hloglogt : 2 ≤ Real.log (Real.log t))
    (hδ1 : 1 / (8 * Real.log t) ≤ δ) (F₁ : Finset ℂ)
    (hF₁ : ∀ ρ ∈ F₁, |ρ.im - t| ≤ 1 / Real.log (Real.log t)) :
    ∑ ρ ∈ F₁, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2))) ≤
      2 * C_z * Real.log t := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ1
  have hw1 : ∀ ρ ∈ F₁,
      (1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2)) ≤
        2 * Real.log (Real.log t) := by
    intro ρ hρ
    have hd : |ρ.im - t| ≤ 1 := (hF₁ ρ hρ).trans (by rw [div_le_one (by linarith)]; linarith)
    have hd2 : (t - ρ.im) ^ 2 ≤ 1 := by
      have hsq : |t - ρ.im| ≤ 1 := by rwa [abs_sub_comm]
      nlinarith [sq_abs (t - ρ.im), abs_nonneg (t - ρ.im)]
    have hrat : ((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2) ≤ (Real.log t) ^ 4 := by
      have h1 : (3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2 ≤ 13 / 4 := by linarith
      have h2 : (1 / (8 * Real.log t)) ^ 2 ≤ δ ^ 2 + (t - ρ.im) ^ 2 := by
        have : (1 / (8 * Real.log t)) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hδ1 2
        nlinarith [sq_nonneg (t - ρ.im)]
      have h208 : 208 ≤ (Real.log t) ^ 2 := by nlinarith
      calc ((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2)
          ≤ (13 / 4) / (1 / (8 * Real.log t)) ^ 2 := div_le_div₀ (by norm_num) h1 (by positivity) h2
        _ = 208 * (Real.log t) ^ 2 := by field_simp; ring
        _ ≤ (Real.log t) ^ 2 * (Real.log t) ^ 2 := mul_le_mul_of_nonneg_right h208 (sq_nonneg _)
        _ = (Real.log t) ^ 4 := by ring
    have hlg : Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2)) ≤
        4 * Real.log (Real.log t) := by
      calc Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2))
          ≤ Real.log ((Real.log t) ^ 4) := Real.log_le_log (by positivity) hrat
        _ = 4 * Real.log (Real.log t) := by rw [Real.log_pow]; ring
    linarith
  have hcnt := hshort t ht100 (Real.log (Real.log t)) (by linarith) le_rfl F₁ hF₁
  calc ∑ ρ ∈ F₁, (OMA.RobinHadamard.Qa ρ : ℝ) *
          ((1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2)))
      ≤ ∑ ρ ∈ F₁, (OMA.RobinHadamard.Qa ρ : ℝ) * (2 * Real.log (Real.log t)) :=
        Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hw1 ρ hρ) (Nat.cast_nonneg _)
    _ = (∑ ρ ∈ F₁, (OMA.RobinHadamard.Qa ρ : ℝ)) * (2 * Real.log (Real.log t)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (C_z * (Real.log t / Real.log (Real.log t))) * (2 * Real.log (Real.log t)) :=
        mul_le_mul_of_nonneg_right hcnt (by linarith)
    _ = 2 * C_z * Real.log t := by field_simp [(by linarith : Real.log (Real.log t) ≠ 0)]

/-- Shell 2 bound: dyadic intermediate zeros `1 / log(log t) < |ρ.im - t| ≤ 1`. -/
private lemma shell2_bound {C_z t δ : ℝ} (hCz : 1 ≤ C_z)
    (hshort : ∀ t : ℝ, 100 ≤ t → ∀ L : ℝ, 1 ≤ L → L ≤ Real.log (Real.log t) →
      ∀ F : Finset ℂ, (∀ ρ ∈ F, |ρ.im - t| ≤ 1 / L) →
        ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ C_z * (Real.log t / L))
    (ht100 : 100 ≤ t) (hlogt : 16 ≤ Real.log t) (hloglogt : 2 ≤ Real.log (Real.log t))
    (hδ_pos : 0 < δ) (hδ2 : δ ≤ 1 / 4) (F₂ : Finset ℂ)
    (hF₂ : ∀ ρ ∈ F₂, 1 / Real.log (Real.log t) < |ρ.im - t| ∧ |ρ.im - t| ≤ 1) :
    ∑ ρ ∈ F₂, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2))) ≤
      6 * C_z * Real.log t := by
  let w : ℂ → ℝ := fun ρ =>
    (1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2))
  have hw_nn : ∀ ρ : ℂ, 0 ≤ w ρ := fun ρ =>
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith [sq_nonneg (t - ρ.im)])))
  let idx : ℂ → ℕ := fun ρ => Nat.log 2 (Nat.floor (1 / |ρ.im - t|))
  set N : ℕ := F₂.sup idx + 1
  have hcov : F₂ ⊆ (Finset.range N).biUnion (fun k => F₂.filter fun ρ => idx ρ = k) := by
    intro ρ hρ
    rw [Finset.mem_biUnion]
    exact ⟨idx ρ, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := idx) hρ)),
      Finset.mem_filter.mpr ⟨hρ, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) (fun k => F₂.filter fun ρ => idx ρ = k) := by
    intro i _ j _ hij
    exact Finset.disjoint_filter.mpr fun ρ _ hi hj => hij (hi.symm.trans hj)
  have hsum_dyad : ∑ ρ ∈ F₂, (OMA.RobinHadamard.Qa ρ : ℝ) * w ρ ≤
      ∑ k ∈ Finset.range N, ∑ ρ ∈ F₂.filter (fun ρ => idx ρ = k), (OMA.RobinHadamard.Qa ρ : ℝ) * w ρ := by
    calc ∑ ρ ∈ F₂, _ ≤ ∑ ρ ∈ (Finset.range N).biUnion (fun k => F₂.filter fun ρ => idx ρ = k), _ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (hw_nn ρ))
      _ = ∑ k ∈ Finset.range N, ∑ ρ ∈ F₂.filter (fun ρ => idx ρ = k), _ := Finset.sum_biUnion hdisj
  have hk_bound : ∀ k : ℕ,
      ∑ ρ ∈ F₂.filter (fun ρ => idx ρ = k), (OMA.RobinHadamard.Qa ρ : ℝ) * w ρ ≤
        C_z * Real.log t * (((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
    intro k
    set Sk := F₂.filter fun ρ => idx ρ = k
    by_cases hemp : Sk.Nonempty
    · obtain ⟨ρ₀, hρ₀⟩ := hemp
      have hmem₀ := Finset.mem_filter.mp hρ₀
      have hbounds₀ := hF₂ ρ₀ hmem₀.1
      have hd₀_pos : 0 < |ρ₀.im - t| := lt_trans (by positivity) hbounds₀.1
      have hfl₀_ge1 : 1 ≤ Nat.floor (1 / |ρ₀.im - t|) :=
        Nat.le_floor (by push_cast; rw [one_le_div hd₀_pos]; exact hbounds₀.2)
      have h2k_le_log : (2 : ℝ) ^ k ≤ Real.log (Real.log t) := by
        have hpow : (2 : ℕ) ^ k ≤ Nat.floor (1 / |ρ₀.im - t|) := by
          rw [← hmem₀.2]; exact Nat.pow_log_le_self 2 (by omega)
        have h1 : (2 : ℝ) ^ k ≤ 1 / |ρ₀.im - t| := by
          have hcast : (2 : ℝ) ^ k ≤ (Nat.floor (1 / |ρ₀.im - t|) : ℝ) := by exact_mod_cast hpow
          exact hcast.trans (Nat.floor_le (by positivity))
        have h2 : 1 / |ρ₀.im - t| < Real.log (Real.log t) := by
          rw [div_lt_iff₀ hd₀_pos]
          have := (div_lt_iff₀ (by linarith : 0 < Real.log (Real.log t))).mp hbounds₀.1
          linarith
        linarith
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hSk_dist : ∀ ρ ∈ Sk, |ρ.im - t| ≤ 1 / (2 : ℝ) ^ k := by
        intro ρ hρ
        have hm := Finset.mem_filter.mp hρ
        have hbm := hF₂ ρ hm.1
        have hd_pos : 0 < |ρ.im - t| := lt_trans (by positivity) hbm.1
        have hfl_ge1 : 1 ≤ Nat.floor (1 / |ρ.im - t|) :=
          Nat.le_floor (by push_cast; rw [one_le_div hd_pos]; exact hbm.2)
        have hpow : (2 : ℕ) ^ k ≤ Nat.floor (1 / |ρ.im - t|) := by
          rw [← hm.2]; exact Nat.pow_log_le_self 2 (by omega)
        have h1 : (2 : ℝ) ^ k ≤ 1 / |ρ.im - t| := by
          have hcast : (2 : ℝ) ^ k ≤ (Nat.floor (1 / |ρ.im - t|) : ℝ) := by exact_mod_cast hpow
          exact hcast.trans (Nat.floor_le (by positivity))
        rw [le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ hd_pos).mp h1
        linarith
      have hSk_w : ∀ ρ ∈ Sk, w ρ ≤ ((k + 2 : ℕ) : ℝ) := by
        intro ρ hρ
        have hm := Finset.mem_filter.mp hρ
        have hbm := hF₂ ρ hm.1
        have hd_pos : 0 < |ρ.im - t| := lt_trans (by positivity) hbm.1
        have hlt_pow : Nat.floor (1 / |ρ.im - t|) < 2 ^ (k + 1) := by
          rw [← hm.2]; exact Nat.lt_pow_succ_log_self (by norm_num) _
        have h1d_lt : 1 / |ρ.im - t| < (2 : ℝ) ^ (k + 1) := by
          have h1 : 1 / |ρ.im - t| < (Nat.floor (1 / |ρ.im - t|) : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (Nat.floor (1 / |ρ.im - t|) : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlt_pow
          linarith
        have hd2_gt : 1 / ((2 : ℝ) ^ (k + 1)) ^ 2 < (t - ρ.im) ^ 2 := by
          have hinv : 1 / (2 : ℝ) ^ (k + 1) < |t - ρ.im| := by
            rw [abs_sub_comm, div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hd_pos).mp h1d_lt
            linarith
          have hpos_i : 0 < 1 / (2 : ℝ) ^ (k + 1) := by positivity
          have hsq : (1 / (2 : ℝ) ^ (k + 1)) ^ 2 < |t - ρ.im| ^ 2 := by nlinarith
          rw [sq_abs, one_div_pow] at hsq
          exact hsq
        have hd2_le1 : (t - ρ.im) ^ 2 ≤ 1 := by
          have h1 : |t - ρ.im| ≤ 1 := by rw [abs_sub_comm]; exact hbm.2
          nlinarith [sq_abs (t - ρ.im), abs_nonneg (t - ρ.im)]
        have hrat : ((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2) ≤ ((2 : ℝ) ^ (k + 2)) ^ 2 := by
          have hnum : (3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2 ≤ 4 := by linarith
          have hden : 1 / ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ δ ^ 2 + (t - ρ.im) ^ 2 := by nlinarith [sq_nonneg δ]
          calc ((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2)
              ≤ 4 / (1 / ((2 : ℝ) ^ (k + 1)) ^ 2) := div_le_div₀ (by norm_num) hnum (by positivity) hden
            _ = ((2 : ℝ) ^ (k + 2)) ^ 2 := by
                have h2ne : ((2 : ℝ) ^ (k + 1)) ^ 2 ≠ 0 := by positivity
                field_simp [h2ne]; rw [pow_succ]; ring
        dsimp [w]
        have hlg2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        calc (1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2))
            ≤ (1 / 2) * Real.log (((2 : ℝ) ^ (k + 2)) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hrat) (by norm_num)
          _ = ((k + 2 : ℕ) : ℝ) * Real.log 2 := by
              rw [Real.log_pow, Real.log_pow]; push_cast; ring
          _ ≤ ((k + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlg2 (by positivity)
          _ = ((k + 2 : ℕ) : ℝ) := mul_one _
      have hcnt := hshort t ht100 ((2 : ℝ) ^ k) h2k_ge1 h2k_le_log Sk hSk_dist
      calc ∑ ρ ∈ Sk, (OMA.RobinHadamard.Qa ρ : ℝ) * w ρ
          ≤ ∑ ρ ∈ Sk, (OMA.RobinHadamard.Qa ρ : ℝ) * ((k + 2 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hSk_w ρ hρ) (Nat.cast_nonneg _)
        _ = (∑ ρ ∈ Sk, (OMA.RobinHadamard.Qa ρ : ℝ)) * ((k + 2 : ℕ) : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (C_z * (Real.log t / (2 : ℝ) ^ k)) * ((k + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hcnt (by positivity)
        _ = C_z * Real.log t * (((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
      positivity
  calc ∑ ρ ∈ F₂, (OMA.RobinHadamard.Qa ρ : ℝ) * w ρ
      ≤ ∑ k ∈ Finset.range N, (C_z * Real.log t * (((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k)) :=
        hsum_dyad.trans (Finset.sum_le_sum fun k _ => hk_bound k)
    _ = C_z * Real.log t * ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ C_z * Real.log t * 6 := mul_le_mul_of_nonneg_left (sum_k_add_two_div_two_pow N) (by positivity)
    _ = 6 * C_z * Real.log t := by ring

/-- Shell 3 bound: far zeros `1 < |ρ.im - t|`. -/
private lemma shell3_bound {C₀ t δ : ℝ} (hC₀ : 1 ≤ C₀)
    (hQbr : ∀ a : ℝ, ∀ F : Finset ℂ, (∀ ρ ∈ F, |ρ.im - a| ≤ 1) →
      ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ C₀ * Real.log (|a| + 10))
    (ht100 : 100 ≤ t) (hδ_pos : 0 < δ) (hδ2 : δ ≤ 1 / 4) (F₃ : Finset ℂ)
    (hF₃ : ∀ ρ ∈ F₃, 1 < |ρ.im - t|) :
    ∑ ρ ∈ F₃, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2))) ≤
      40 * C₀ * (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * Real.log t := by
  let w : ℂ → ℝ := fun ρ =>
    (1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2))
  have hw_nn : ∀ ρ : ℂ, 0 ≤ w ρ := fun ρ =>
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith [sq_nonneg (t - ρ.im)])))
  set Cp : ℝ := ∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  have hCp_sum : Summable (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  set N : ℕ := F₃.sup (fun ρ => Nat.floor |ρ.im - t|) + 1
  have hcov : F₃ ⊆ (Finset.range N).biUnion (fun k => F₃.filter fun ρ => Nat.floor |ρ.im - t| = k + 1) := by
    intro ρ hρ
    rw [Finset.mem_biUnion]
    have hgt : 1 < |ρ.im - t| := hF₃ ρ hρ
    have hfl_ge : 1 ≤ Nat.floor |ρ.im - t| := Nat.le_floor (by push_cast; exact hgt.le)
    have hfl_lt : Nat.floor |ρ.im - t| - 1 < N := by
      have hle := Finset.le_sup (f := fun ρ => Nat.floor |ρ.im - t|) hρ
      omega
    exact ⟨Nat.floor |ρ.im - t| - 1, Finset.mem_range.mpr hfl_lt, Finset.mem_filter.mpr ⟨hρ, by omega⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) (fun k => F₃.filter fun ρ => Nat.floor |ρ.im - t| = k + 1) := by
    intro i _ j _ hij
    exact Finset.disjoint_filter.mpr fun ρ _ hi hj => hij (by omega)
  have hsum_shells : ∑ ρ ∈ F₃, (OMA.RobinHadamard.Qa ρ : ℝ) * w ρ ≤
      ∑ k ∈ Finset.range N, ∑ ρ ∈ F₃.filter (fun ρ => Nat.floor |ρ.im - t| = k + 1),
        (OMA.RobinHadamard.Qa ρ : ℝ) * w ρ := by
    calc ∑ ρ ∈ F₃, _ ≤ ∑ ρ ∈ (Finset.range N).biUnion (fun k => F₃.filter fun ρ => Nat.floor |ρ.im - t| = k + 1), _ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (hw_nn ρ))
      _ = ∑ k ∈ Finset.range N, ∑ ρ ∈ F₃.filter (fun ρ => Nat.floor |ρ.im - t| = k + 1), _ :=
          Finset.sum_biUnion hdisj
  have hshell : ∀ k : ℕ,
      ∑ ρ ∈ F₃.filter (fun ρ => Nat.floor |ρ.im - t| = k + 1), (OMA.RobinHadamard.Qa ρ : ℝ) * w ρ ≤
        20 * C₀ * Real.log (t + 10) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
    intro k
    set Sk := F₃.filter fun ρ => Nat.floor |ρ.im - t| = k + 1
    have hw_le : ∀ ρ ∈ Sk, w ρ ≤ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      intro ρ hρ
      have hfl : Nat.floor |ρ.im - t| = k + 1 := (Finset.mem_filter.mp hρ).2
      have hge : ((k + 1 : ℕ) : ℝ) ≤ |t - ρ.im| := by
        rw [abs_sub_comm, ← hfl]; exact Nat.floor_le (abs_nonneg _)
      have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (t - ρ.im) ^ 2 := by
        have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
        nlinarith [sq_abs (t - ρ.im)]
      dsimp [w]
      have hlog_le : Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2)) ≤
          ((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hdiff : ((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2) - 1 =
          ((3 / 2 : ℝ) ^ 2 - δ ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2) := by
        field_simp [(by positivity : δ ^ 2 + (t - ρ.im) ^ 2 ≠ 0)]; ring
      have hfrac : ((3 / 2 : ℝ) ^ 2 - δ ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2) ≤ 4 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
        apply div_le_div₀ (by norm_num) (by nlinarith) (by positivity) (by nlinarith)
      calc (1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2))
          ≤ (1 / 2) * (4 / ((k + 1 : ℕ) : ℝ) ^ 2) := by linarith
        _ = 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hcard : ∑ ρ ∈ Sk, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ 2 * C₀ * Real.log (t + ((k + 1 : ℕ) : ℝ) + 11) := by
      rw [← Finset.sum_filter_add_sum_filter_not Sk (fun ρ => t ≤ ρ.im)]
      have hpos_half : ∑ ρ ∈ Sk.filter (fun ρ => t ≤ ρ.im), (OMA.RobinHadamard.Qa ρ : ℝ) ≤
          C₀ * Real.log (t + ((k + 1 : ℕ) : ℝ) + 11) := by
        have h1 := hQbr (t + ((k + 1 : ℕ) : ℝ) + 1 / 2) (Sk.filter (fun ρ => t ≤ ρ.im)) fun ρ hρ => by
          have hm := Finset.mem_filter.mp hρ
          have hfl : Nat.floor |ρ.im - t| = k + 1 := (Finset.mem_filter.mp hm.1).2
          have hge : ((k + 1 : ℕ) : ℝ) ≤ |ρ.im - t| := hfl ▸ Nat.floor_le (abs_nonneg _)
          have hlt : |ρ.im - t| < ((k + 1 : ℕ) : ℝ) + 1 := by
            have := Nat.lt_floor_add_one |ρ.im - t|; rw [hfl] at this; push_cast at this ⊢; linarith
          rw [abs_of_nonneg (sub_nonneg.mpr hm.2)] at hge hlt
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        refine h1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith))
        rw [abs_of_pos (by positivity)]; linarith
      have hneg_half : ∑ ρ ∈ Sk.filter (fun ρ => ¬ t ≤ ρ.im), (OMA.RobinHadamard.Qa ρ : ℝ) ≤
          C₀ * Real.log (t + ((k + 1 : ℕ) : ℝ) + 11) := by
        have h1 := hQbr (t - ((k + 1 : ℕ) : ℝ) - 1 / 2) (Sk.filter (fun ρ => ¬ t ≤ ρ.im)) fun ρ hρ => by
          have hm := Finset.mem_filter.mp hρ
          have hfl : Nat.floor |ρ.im - t| = k + 1 := (Finset.mem_filter.mp hm.1).2
          have hge : ((k + 1 : ℕ) : ℝ) ≤ |ρ.im - t| := hfl ▸ Nat.floor_le (abs_nonneg _)
          have hlt : |ρ.im - t| < ((k + 1 : ℕ) : ℝ) + 1 := by
            have := Nat.lt_floor_add_one |ρ.im - t|; rw [hfl] at this; push_cast at this ⊢; linarith
          rw [abs_of_neg (sub_neg.mpr (not_le.mp hm.2))] at hge hlt
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        refine h1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith))
        have htri : |t - ((k + 1 : ℕ) : ℝ) - 1 / 2| ≤ t + ((k + 1 : ℕ) : ℝ) + 1 / 2 := by
          have h1 := abs_sub (t - ((k + 1 : ℕ) : ℝ)) (1 / 2)
          have h2 := abs_sub t ((k + 1 : ℕ) : ℝ)
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))] at h2
          linarith
        linarith
      linarith
    have hlogk := log_shift_le_k (by linarith : 0 ≤ t) (Nat.succ_pos k)
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpow_fac : (1 + 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        5 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
      have h1le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
      have hdiv : ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 =
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2, div_eq_div_iff (Real.rpow_pos_of_pos hkpos _).ne'
          (Real.rpow_pos_of_pos hkpos _).ne', ← Real.rpow_add hkpos]
        norm_num
      calc (1 + 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2
          ≤ (5 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 5 * (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
        _ = 5 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by rw [hdiv]
    calc ∑ ρ ∈ Sk, (OMA.RobinHadamard.Qa ρ : ℝ) * w ρ
        ≤ ∑ ρ ∈ Sk, (OMA.RobinHadamard.Qa ρ : ℝ) * (2 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hw_le ρ hρ) (Nat.cast_nonneg _)
      _ = (∑ ρ ∈ Sk, (OMA.RobinHadamard.Qa ρ : ℝ)) * (2 / ((k + 1 : ℕ) : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * C₀ * (Real.log (t + 10) * (1 + 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)))) * (2 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hcard.trans (mul_le_mul_of_nonneg_left hlogk (by linarith))
      _ = 4 * C₀ * Real.log (t + 10) * ((1 + 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ 4 * C₀ * Real.log (t + 10) * (5 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_fac (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
      _ = 20 * C₀ * Real.log (t + 10) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by ring
  have hlogt10 : Real.log (t + 10) ≤ 2 * Real.log t := by
    calc Real.log (t + 10) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log t := by rw [Real.log_pow]; ring
  have hCp_nn : 0 ≤ Cp := tsum_nonneg fun _ => by positivity
  calc ∑ ρ ∈ F₃, (OMA.RobinHadamard.Qa ρ : ℝ) * w ρ
      ≤ ∑ k ∈ Finset.range N, (20 * C₀ * Real.log (t + 10) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) :=
        hsum_shells.trans (Finset.sum_le_sum fun k _ => hshell k)
    _ = 20 * C₀ * Real.log (t + 10) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 20 * C₀ * Real.log (t + 10) * Cp :=
        mul_le_mul_of_nonneg_left (hCp_sum.sum_le_tsum (Finset.range N) fun _ _ => by positivity)
          (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
    _ ≤ 20 * C₀ * (2 * Real.log t) * Cp :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogt10 (by positivity)) hCp_nn
    _ = 40 * C₀ * Cp * Real.log t := by ring

/-- Uniform 3-shell bound on finite zero sums of the integrated Poisson weight. -/
private lemma finite_zero_integral_bound
    {C_z C₀ : ℝ} (hCz : 1 ≤ C_z) (hC₀ : 1 ≤ C₀)
    (hshort : ∀ t : ℝ, 100 ≤ t → ∀ L : ℝ, 1 ≤ L → L ≤ Real.log (Real.log t) →
      ∀ F : Finset ℂ, (∀ ρ ∈ F, |ρ.im - t| ≤ 1 / L) →
        ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ C_z * (Real.log t / L))
    (hQbr : ∀ a : ℝ, ∀ F : Finset ℂ, (∀ ρ ∈ F, |ρ.im - a| ≤ 1) →
      ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ C₀ * Real.log (|a| + 10))
    {t δ : ℝ} (ht : Real.exp 16 ≤ t) (hδ1 : 1 / (8 * Real.log t) ≤ δ) (hδ2 : δ ≤ 1 / 4)
    (F : Finset ℂ) :
    ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2))) ≤
      (8 * C_z + 40 * C₀ * (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) * Real.log t := by
  have hlogt : 16 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 16) ht)]
    exact ht
  have ht100 : 100 ≤ t := by
    have he1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have he16 : (2 : ℝ) ^ 16 < Real.exp 16 := by
      have : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (2 : ℝ) ^ 16 = 65536 by norm_num]
  have hloglogt : 2 ≤ Real.log (Real.log t) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he2]; nlinarith [Real.exp_pos 1]
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ1
  let F₁ := F.filter fun ρ => |ρ.im - t| ≤ 1 / Real.log (Real.log t)
  let F₂₃ := F.filter fun ρ => ¬ |ρ.im - t| ≤ 1 / Real.log (Real.log t)
  let F₂ := F₂₃.filter fun ρ => |ρ.im - t| ≤ 1
  let F₃ := F₂₃.filter fun ρ => ¬ |ρ.im - t| ≤ 1
  have hsplit : ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2))) =
      (∑ ρ ∈ F₁, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2)))) +
      (∑ ρ ∈ F₂, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2)))) +
      (∑ ρ ∈ F₃, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2)))) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun ρ => |ρ.im - t| ≤ 1 / Real.log (Real.log t)),
      ← Finset.sum_filter_add_sum_filter_not F₂₃ (fun ρ => |ρ.im - t| ≤ 1)]
    ring
  rw [hsplit]
  have hS1 := shell1_bound hshort ht100 hlogt hloglogt hδ1 F₁ fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hS2 := shell2_bound hCz hshort ht100 hlogt hloglogt hδ_pos hδ2 F₂ fun ρ hρ =>
    ⟨not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2, (Finset.mem_filter.mp hρ).2⟩
  have hS3 := shell3_bound hC₀ hQbr ht100 hδ_pos hδ2 F₃ fun ρ hρ => not_le.mp (Finset.mem_filter.mp hρ).2
  linarith

/-- Under RH, lower bound `log ‖ζ(1/2 + δ + it)‖ ≥ -C₄ * log t` for `t ≥ exp 16`
and `1 / (8 * log t) ≤ δ ≤ 1/4`. -/
lemma log_norm_zeta_lower (hRH : RiemannHypothesis) :
    ∃ C_4 : ℝ, 1 ≤ C_4 ∧ ∀ t : ℝ, Real.exp 16 ≤ t →
      ∀ δ : ℝ, 1 / (8 * Real.log t) ≤ δ → δ ≤ 1 / 4 →
        -C_4 * Real.log t ≤ Real.log ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  obtain ⟨C_z, hCz, hshort⟩ := short_interval_zero_count hRH
  obtain ⟨C₀, hC₀, hQbr⟩ := OMA.RobinHadamard.Qbr hRH
  set Cp : ℝ := ∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  have hCp_nn : 0 ≤ Cp := tsum_nonneg fun _ => by positivity
  refine ⟨8 * C_z + 40 * C₀ * Cp + 10, by nlinarith, fun t ht δ hδ1 hδ2 => ?_⟩
  have hlogt : 16 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 16) ht)]
    exact ht
  have ht100 : 100 ≤ t := by
    have he1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have he16 : (2 : ℝ) ^ 16 < Real.exp 16 := by
      have : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (2 : ℝ) ^ 16 = 65536 by norm_num]
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ1
  let g : ℝ → ℂ := fun σ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hg_deriv : ∀ σ ∈ Set.uIcc (1 / 2 + δ) (2 : ℝ),
      HasDerivAt (fun x : ℝ => Real.log ‖g x‖)
        (deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) / g σ).re σ := by
    intro σ hσ
    rw [Set.uIcc_of_le (by linarith)] at hσ
    have hne1 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hd_z : HasDerivAt riemannZeta (deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))
        ((σ : ℂ) + (t : ℂ) * Complex.I) := (differentiableAt_riemannZeta hne1).hasDerivAt
    have hd_l : HasDerivAt (fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) 1 σ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := σ)).add_const ((t : ℂ) * Complex.I)
    have hd_g : HasDerivAt g (deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) σ := by
      have hcomp := (hd_z.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ hd_l
      simpa [g, Function.comp_def] using hcomp
    exact hasDerivAt_log_norm hd_g (zeta_ne_zero_of_half_lt hRH (by simp; linarith [hσ.1]))
  have hcont_d : ContinuousOn (fun σ : ℝ => (deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) / g σ).re)
      (Set.uIcc (1 / 2 + δ) 2) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    have hd_cont : ContinuousOn (fun σ : ℝ => deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))
        (Set.uIcc (1 / 2 + δ) 2) := by
      intro σ _
      have hne1 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have han : AnalyticAt ℂ riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) := by
        have hdiff_on : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)} : Set ℂ)ᶜ := fun w hw =>
          (differentiableAt_riemannZeta hw).differentiableWithinAt
        exact (hdiff_on.analyticOnNhd isOpen_compl_singleton) _ hne1
      exact (ContinuousAt.comp (g := deriv riemannZeta) (f := fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
        han.deriv.continuousAt hline.continuousAt).continuousWithinAt
    have hg_cont : ContinuousOn g (Set.uIcc (1 / 2 + δ) 2) := by
      intro σ _
      have hne1 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      exact (ContinuousAt.comp (g := riemannZeta) (f := fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
        (differentiableAt_riemannZeta hne1).continuousAt hline.continuousAt).continuousWithinAt
    exact hd_cont.div hg_cont fun σ hσ => by
      rw [Set.uIcc_of_le (by linarith)] at hσ
      exact zeta_ne_zero_of_half_lt hRH (by simp; linarith [hσ.1])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hcont_d.intervalIntegrable
  -- Finite truncation of the Poisson sum with tail ≤ 1
  have hsum_δ := (re_xi_logDeriv_eq_tsum hRH (z := ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)).1
  have hM_sum : Summable (fun ρ : ℂ => (OMA.RobinHadamard.Qa ρ : ℝ) * ((3 / 2 : ℝ) / (δ ^ 2 + (t - ρ.im) ^ 2))) := by
    have hmul := hsum_δ.mul_left ((3 / 2 : ℝ) / δ)
    refine hmul.congr fun ρ => ?_
    simp; field_simp [hδ_pos.ne']
  have htail_ex : ∃ F : Finset ℂ,
      (∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℝ) * ((3 / 2 : ℝ) / (δ ^ 2 + (t - ρ.im) ^ 2))) -
      (∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) * ((3 / 2 : ℝ) / (δ ^ 2 + (t - ρ.im) ^ 2))) ≤ 1 := by
    have hev := Metric.tendsto_nhds.mp hM_sum.hasSum 1 zero_lt_one
    obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp hev
    refine ⟨F, ?_⟩
    have hdist := hF F le_rfl
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  obtain ⟨F, hF_tail⟩ := htail_ex
  have hpt_upper : ∀ σ ∈ Set.Icc (1 / 2 + δ) (2 : ℝ),
      (deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) / g σ).re ≤
        (∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) +
        (Real.log t + 16) := by
    intro σ hσ
    set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hz_re : 1 / 2 < z.re := by simp [z]; linarith [hσ.1]
    have hz0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith [hσ.1]
    have hz1 : z ≠ 1 := fun h => by have := congrArg Complex.im h; simp [z] at this; linarith
    have hG : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := fun m hm => by
      have := congrArg Complex.re hm; simp [z] at this; linarith [hσ.1, Nat.cast_nonneg (α := ℝ) m]
    have hζ := zeta_ne_zero_of_half_lt hRH hz_re
    have hQT := OMA.RobinHadamard.QT hz0 hz1 hG hζ
    have hreQT := congrArg Complex.re hQT
    simp only [Complex.add_re, Complex.sub_re] at hreQT
    obtain ⟨hsum_σ, heq_σ⟩ := re_xi_logDeriv_eq_tsum hRH hz_re
    have hxi_le : (deriv OMA.RobinHadamard.xi z / OMA.RobinHadamard.xi z).re ≤
        (∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) + 1 := by
      rw [heq_σ]
      have hrew : (fun ρ : ℂ => (OMA.RobinHadamard.Qa ρ : ℝ) * ((z.re - 1 / 2) / ((z.re - 1 / 2) ^ 2 + (z.im - ρ.im) ^ 2))) =
          fun ρ => (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
        ext ρ; simp [z]
      rw [hrew] at hsum_σ ⊢
      let fσ : ℂ → ℝ := fun ρ => (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))
      let Mρ : ℂ → ℝ := fun ρ => (OMA.RobinHadamard.Qa ρ : ℝ) * ((3 / 2 : ℝ) / (δ ^ 2 + (t - ρ.im) ^ 2))
      have hle_M : ∀ ρ : ℂ, fσ ρ ≤ Mρ ρ := fun ρ => by
        dsimp [fσ, Mρ]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply div_le_div₀ (by norm_num) (by linarith [hσ.2]) (by positivity)
        have hsq : δ ^ 2 ≤ (σ - 1 / 2) ^ 2 := pow_le_pow_left₀ hδ_pos.le (by linarith [hσ.1]) 2
        linarith
      have hsplit_f : (∑' ρ : ℂ, fσ ρ) - ∑ ρ ∈ F, fσ ρ = ∑' ρ : ℂ, if ρ ∈ F then 0 else fσ ρ := by
        have h1 : Summable (fun ρ : ℂ => if ρ ∈ F then fσ ρ else 0) :=
          summable_of_ne_finset_zero (s := F) fun ρ hρ => if_neg hρ
        have h2 : Summable (fun ρ : ℂ => if ρ ∈ F then 0 else fσ ρ) :=
          (hsum_σ.sub h1).congr fun ρ => by split_ifs <;> ring
        have hadd := h1.tsum_add h2
        have hsumF : ∑' ρ : ℂ, (if ρ ∈ F then fσ ρ else 0) = ∑ ρ ∈ F, fσ ρ := by
          rw [tsum_eq_sum (s := F) fun ρ hρ => if_neg hρ]
          exact Finset.sum_congr rfl fun ρ hρ => if_pos hρ
        have htot : (fun ρ : ℂ => (if ρ ∈ F then fσ ρ else 0) + (if ρ ∈ F then 0 else fσ ρ)) = fσ := by
          ext ρ; split_ifs <;> ring
        rw [htot, hsumF] at hadd
        linarith
      have hsplit_M : (∑' ρ : ℂ, Mρ ρ) - ∑ ρ ∈ F, Mρ ρ = ∑' ρ : ℂ, if ρ ∈ F then 0 else Mρ ρ := by
        have h1 : Summable (fun ρ : ℂ => if ρ ∈ F then Mρ ρ else 0) :=
          summable_of_ne_finset_zero (s := F) fun ρ hρ => if_neg hρ
        have h2 : Summable (fun ρ : ℂ => if ρ ∈ F then 0 else Mρ ρ) :=
          (hM_sum.sub h1).congr fun ρ => by split_ifs <;> ring
        have hadd := h1.tsum_add h2
        have hsumF : ∑' ρ : ℂ, (if ρ ∈ F then Mρ ρ else 0) = ∑ ρ ∈ F, Mρ ρ := by
          rw [tsum_eq_sum (s := F) fun ρ hρ => if_neg hρ]
          exact Finset.sum_congr rfl fun ρ hρ => if_pos hρ
        have htot : (fun ρ : ℂ => (if ρ ∈ F then Mρ ρ else 0) + (if ρ ∈ F then 0 else Mρ ρ)) = Mρ := by
          ext ρ; split_ifs <;> ring
        rw [htot, hsumF] at hadd
        linarith
      have h2f : Summable (fun ρ : ℂ => if ρ ∈ F then 0 else fσ ρ) :=
        (hsum_σ.sub (summable_of_ne_finset_zero (f := fun ρ : ℂ => if ρ ∈ F then fσ ρ else 0) (s := F) fun ρ hρ => if_neg hρ)).congr
          fun ρ => by split_ifs <;> ring
      have h2M : Summable (fun ρ : ℂ => if ρ ∈ F then 0 else Mρ ρ) :=
        (hM_sum.sub (summable_of_ne_finset_zero (f := fun ρ : ℂ => if ρ ∈ F then Mρ ρ else 0) (s := F) fun ρ hρ => if_neg hρ)).congr
          fun ρ => by split_ifs <;> ring
      have htail_le : (∑' ρ : ℂ, if ρ ∈ F then 0 else fσ ρ) ≤ ∑' ρ : ℂ, if ρ ∈ F then 0 else Mρ ρ :=
        h2f.tsum_le_tsum (fun ρ => by by_cases h : ρ ∈ F <;> simp [h, hle_M ρ]) h2M
      linarith
    have h1z : |(1 / z).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, norm_one]
      have h1 : (1 : ℝ) ≤ |z.im| := by simp [z]; rw [abs_of_pos (by linarith)]; linarith
      exact (one_div_le_one_div_of_le one_pos (h1.trans (Complex.abs_im_le_norm _))).trans (by norm_num)
    have h1z1 : |(1 / (z - 1)).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, norm_one]
      have h1 : (1 : ℝ) ≤ |(z - 1).im| := by simp [z]; rw [abs_of_pos (by linarith)]; linarith
      exact (one_div_le_one_div_of_le one_pos (h1.trans (Complex.abs_im_le_norm _))).trans (by norm_num)
    have hpi : |(Complex.log (Real.pi : ℂ) / 2).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [← Complex.ofReal_log Real.pi_pos.le, norm_div, Complex.norm_real, Complex.norm_ofNat]
      have h1 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
      have h2 : Real.log Real.pi ≤ 2 := by
        rw [Real.log_le_iff_le_exp Real.pi_pos]
        have hgt : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he2]; nlinarith [Real.pi_lt_four]
      rw [Real.norm_of_nonneg h1]; linarith
    have hdg : |(Complex.digamma (z / 2) / 2).re| ≤ Real.log t + 10 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      have h := digamma_half_bound (s := z) (by simp [z]; linarith [hσ.1]) (by simp [z]; linarith [hσ.2])
      have him : |z.im| = t := by simp [z, abs_of_pos (by linarith : 0 < t)]
      rw [him] at h
      have hlg : Real.log (t / 2 + 2) ≤ Real.log t := Real.log_le_log (by linarith) (by linarith)
      rw [norm_div, Complex.norm_ofNat]; linarith
    have hab1 := (abs_le.mp h1z).1
    have hab2 := (abs_le.mp h1z1).1
    have hab3 := (abs_le.mp hpi).2
    have hab4 := (abs_le.mp hdg).1
    dsimp [g]; linarith
  have hi_sum : ∀ ρ ∈ F, IntervalIntegrable
      (fun σ : ℝ => (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)))
      volume (1 / 2 + δ) 2 := by
    intro ρ _
    have hcont : ContinuousOn (fun σ : ℝ => (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)))
        (Set.uIcc (1 / 2 + δ) 2) :=
      continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.div
        (((continuous_id.sub continuous_const).pow 2).add continuous_const).continuousOn fun σ hσ => by
          rw [Set.uIcc_of_le (by linarith)] at hσ
          have : δ ≤ σ - 1 / 2 := by linarith [hσ.1]
          nlinarith [sq_nonneg (t - ρ.im)])
    exact hcont.intervalIntegrable
  have hint_sum_F : IntervalIntegrable (fun σ : ℝ =>
      ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)))
      volume (1 / 2 + δ) 2 := by
    have hEq : (∑ ρ ∈ F, fun σ : ℝ => (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) =
        fun σ : ℝ => ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
      ext σ; simp
    rw [← hEq]
    exact IntervalIntegrable.sum F hi_sum
  have hint_rhs : IntervalIntegrable (fun σ : ℝ =>
      (∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) +
      (Real.log t + 16)) volume (1 / 2 + δ) 2 :=
    hint_sum_F.add intervalIntegrable_const
  have hint_le : ∫ σ in (1 / 2 + δ)..(2 : ℝ), (deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) / g σ).re ≤
      ∫ σ in (1 / 2 + δ)..(2 : ℝ),
        ((∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) +
        (Real.log t + 16)) :=
    intervalIntegral.integral_mono_on (by linarith) hcont_d.intervalIntegrable hint_rhs hpt_upper
  have hint_eval : ∫ σ in (1 / 2 + δ)..(2 : ℝ),
      ((∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) +
      (Real.log t + 16)) =
      (∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) *
        ((1 / 2) * Real.log (((3 / 2 : ℝ) ^ 2 + (t - ρ.im) ^ 2) / (δ ^ 2 + (t - ρ.im) ^ 2)))) +
      (3 / 2 - δ) * (Real.log t + 16) := by
    rw [intervalIntegral.integral_add hint_sum_F intervalIntegrable_const,
      intervalIntegral.integral_finsetSum hi_sum, intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_poisson_exact hδ_pos (by linarith)]
    · ring
  have hfin := finite_zero_integral_bound hCz hC₀ hshort hQbr ht hδ1 hδ2 F
  have hlog2 : -2 ≤ Real.log ‖g 2‖ := by
    have h14 := (norm_zeta_two_bounds t).1
    have hexp : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      have h2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he2]; norm_num; nlinarith
    dsimp [g]
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (by norm_num) h14)]
    exact hexp.trans h14
  have hcomb : Real.log ‖g 2‖ - Real.log ‖g (1 / 2 + δ)‖ ≤
      (8 * C_z + 40 * C₀ * Cp) * Real.log t + (3 / 2) * (Real.log t + 16) := by
    have h1 : (3 / 2 - δ) * (Real.log t + 16) ≤ (3 / 2) * (Real.log t + 16) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [hftc, hint_le, hint_eval, hfin]
  dsimp [g] at hcomb hlog2 ⊢
  linarith

/-- Karatsuba's strong conjecture (MO 273412) follows from the Riemann Hypothesis. -/
theorem mo_273412_of_rh (hRH : _root_.RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∃ t ∈ Set.Icc T (T + 1 / Real.log T),
        T ^ (-A) ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  obtain ⟨C_4, hC4, hlow⟩ := log_norm_zeta_lower hRH
  have hw0_pos : 0 < omega0 := omega0_pos
  have hw0_lt1 : omega0 < 1 := omega0_lt_one
  refine ⟨(C_4 + 10) / omega0, by positivity, Real.exp (max 100 C_4), fun T hT => ?_⟩
  set A : ℝ := (C_4 + 10) / omega0
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hlogT_max : max 100 C_4 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hT)]
    exact hT
  have hlogT : 100 ≤ Real.log T := (le_max_left _ _).trans hlogT_max
  have hC4_le_logT : C_4 ≤ Real.log T := (le_max_right _ _).trans hlogT_max
  have hT_exp100 : Real.exp 100 ≤ T := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 100) hT_exp100
  have hT_ge : Real.exp 16 ≤ T := (Real.exp_le_exp.mpr (by norm_num)).trans hT_exp100
  have hT_big : 1000 ≤ T := by
    have he1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have he16 : (2 : ℝ) ^ 16 < Real.exp 16 := by
      have : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (2 : ℝ) ^ 16 = 65536 by norm_num]
  by_contra hno
  push Not at hno
  set R : ℝ := 1 / (2 * Real.log T)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_le : R ≤ 1 / 200 := by
    dsimp [R]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  let f : ℂ → ℂ := fun w =>
    riemannZeta ((1 / 2 : ℂ) + (R : ℂ) * w + ((T + R : ℝ) : ℂ) * Complex.I)
  have hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ 1} := by
    intro w hw
    have hne1 : (1 / 2 : ℂ) + (R : ℂ) * w + ((T + R : ℝ) : ℂ) * Complex.I ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      have hwim : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw.2
      have := (abs_le.mp hwim).1
      nlinarith only [him, hR_pos, hR_le, hT_big, this]
    have hlin : DifferentiableAt ℂ (fun u : ℂ => (1 / 2 : ℂ) + (R : ℂ) * u + ((T + R : ℝ) : ℂ) * Complex.I) w :=
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).add (differentiableAt_const _)
    exact ((differentiableAt_riemannZeta hne1).comp w hlin).differentiableWithinAt
  have hM1_pos : 0 < T ^ (-A) := Real.rpow_pos_of_pos hT_pos _
  have hM12 : T ^ (-A) ≤ T ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h_diam : ∀ w : ℂ, w.re = 0 → ‖w‖ ≤ 1 → ‖f w‖ ≤ T ^ (-A) := by
    intro w hwre hwnorm
    set t : ℝ := T + R + R * w.im
    have hwim : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hwnorm
    have ht_mem : t ∈ Set.Icc T (T + 1 / Real.log T) := by
      have hab := abs_le.mp hwim
      have h2R : 2 * R = 1 / Real.log T := by dsimp [R]; field_simp [(by linarith : Real.log T ≠ 0)]
      exact ⟨by dsimp [t]; nlinarith only [hR_pos, hab.1], by dsimp [t]; nlinarith only [hR_pos, hab.2, h2R]⟩
    have harg : (1 / 2 : ℂ) + (R : ℂ) * w + ((T + R : ℝ) : ℂ) * Complex.I = (1 / 2 : ℂ) + (t : ℂ) * Complex.I :=
      Complex.ext (by simp [t, hwre]) (by simp [t]; ring)
    dsimp [f]; rw [harg]
    exact (hno t ht_mem).le
  have h_all : ∀ w : ℂ, 0 ≤ w.re → ‖w‖ ≤ 1 → ‖f w‖ ≤ T ^ (3 : ℝ) := by
    intro w hwre hwnorm
    set z : ℂ := (1 / 2 : ℂ) + (R : ℂ) * w + ((T + R : ℝ) : ℂ) * Complex.I
    have hwre1 : w.re ≤ 1 := (Complex.re_le_norm w).trans hwnorm
    have hwim : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hwnorm
    have hz_re1 : 1 / 2 ≤ z.re := by simp [z]; nlinarith only [hR_pos, hwre]
    have hz_re2 : z.re ≤ 2 := by simp [z]; nlinarith only [hR_pos, hR_le, hwre1]
    have hz_im_ge : 4 ≤ |z.im| := by
      have hge : T ≤ z.im := by simp [z]; nlinarith only [hR_pos, (abs_le.mp hwim).1]
      rw [abs_of_pos (by linarith)]; linarith
    have hz_im_le : |z.im| ≤ T + 1 := by
      have hge : 0 ≤ z.im := by simp [z]; nlinarith only [hR_pos, hT_big, (abs_le.mp hwim).1]
      have hle : z.im ≤ T + 1 := by simp [z]; nlinarith only [hR_pos, hR_le, (abs_le.mp hwim).2]
      rw [abs_of_nonneg hge]; exact hle
    have hstrip := norm_zeta_strip_le hRH hz_re1 hz_re2 hz_im_ge
    have hexp44 : 4 * Real.exp 42 ≤ T := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he2]; nlinarith only [h2]
      calc 4 * Real.exp 42 ≤ Real.exp 2 * Real.exp 42 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos 42).le
        _ = Real.exp 44 := by rw [← Real.exp_add]; norm_num
        _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ T := hT_exp100
    have hsq : (|z.im| + 2) ^ 2 ≤ 4 * T ^ 2 := by
      have hle2T : |z.im| + 2 ≤ 2 * T := by linarith
      nlinarith only [hle2T, abs_nonneg z.im, hT_pos]
    calc ‖f w‖ ≤ Real.exp 42 * (|z.im| + 2) ^ 2 := hstrip
      _ ≤ Real.exp 42 * (4 * T ^ 2) := mul_le_mul_of_nonneg_left hsq (Real.exp_pos 42).le
      _ = (4 * Real.exp 42) * T ^ 2 := by ring
      _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hexp44 (by positivity)
      _ = T ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have h2c := half_disk_two_constants hM1_pos hM12 hf_diff h_diam h_all
  set t_star : ℝ := T + R
  set δ_star : ℝ := R / 2
  have harg_half : (1 / 2 : ℂ) + (R : ℂ) * (1 / 2 : ℂ) + ((T + R : ℝ) : ℂ) * Complex.I =
      ((1 / 2 + δ_star : ℝ) : ℂ) + (t_star : ℂ) * Complex.I :=
    Complex.ext (by simp [δ_star, t_star]; ring) (by simp [δ_star, t_star])
  have hlog_star_ge : Real.log T ≤ Real.log t_star :=
    Real.log_le_log hT_pos (by dsimp [t_star]; linarith)
  have hlog_star : Real.log t_star ≤ Real.log T + 1 := by
    have hle : t_star ≤ T * Real.exp 1 := by
      have h2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      dsimp [t_star]; nlinarith only [h2, hT_big, hR_le]
    calc Real.log t_star ≤ Real.log (T * Real.exp 1) := Real.log_le_log (by positivity) hle
      _ = Real.log T + 1 := by rw [Real.log_mul hT_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hδ1 : 1 / (8 * Real.log t_star) ≤ δ_star := by
    dsimp [δ_star, R]
    rw [div_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hlow_star := hlow t_star (by dsimp [t_star]; linarith) δ_star hδ1 (by dsimp [δ_star]; linarith)
  have hf_half_ne : f (1 / 2 : ℂ) ≠ 0 := by
    dsimp [f]; rw [harg_half]
    exact zeta_ne_zero_of_half_lt hRH (by simp [δ_star]; linarith)
  have hlog_upper : Real.log ‖f (1 / 2 : ℂ)‖ ≤ -(C_4 + 7) * Real.log T := by
    have hrhs_eq : (T ^ (-A)) ^ omega0 * (T ^ (3 : ℝ)) ^ (1 - omega0) =
        T ^ (-A * omega0 + 3 * (1 - omega0)) := by
      rw [← Real.rpow_mul hT_pos.le, ← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]
    rw [hrhs_eq] at h2c
    have hlg := Real.log_le_log (norm_pos_iff.mpr hf_half_ne) h2c
    rw [Real.log_rpow hT_pos] at hlg
    have hAw : A * omega0 = C_4 + 10 := by dsimp [A]; field_simp [hw0_pos.ne']
    have hexp_le : -A * omega0 + 3 * (1 - omega0) ≤ -(C_4 + 7) := by linarith
    have hmul : (-A * omega0 + 3 * (1 - omega0)) * Real.log T ≤ -(C_4 + 7) * Real.log T :=
      mul_le_mul_of_nonneg_right hexp_le (by linarith)
    linarith
  have hlog_lower : -(C_4 + 1) * Real.log T ≤ Real.log ‖f (1 / 2 : ℂ)‖ := by
    dsimp [f]; rw [harg_half]
    have h1 : -C_4 * (Real.log T + 1) ≤ -C_4 * Real.log t_star := by nlinarith only [hC4, hlog_star]
    have h2 : -(C_4 + 1) * Real.log T ≤ -C_4 * (Real.log T + 1) := by linarith
    linarith [hlow_star]
  linarith

end OMA.Karatsuba273412

theorem OMA.solution : OMA.R_mo_273412_R2.H2 :=
  OMA.Karatsuba273412.mo_273412_of_rh
