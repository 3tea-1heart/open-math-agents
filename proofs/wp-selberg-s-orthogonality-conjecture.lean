/- Apache-2.0 改编
Qiyuan Gu, FireflySentinel/selberg-class-counterexamples (cc01650)
Tyler Wildberger, Anugya Sood, TWildberger/jsp-000315-erdos381
将 Hoheisel 估计推广到可变区间，由样条的双边界控制短区间素数个数。
调整 Selberg 插值阶数，得到对角素数和主项系数为 1/2 的反例。
-/
import OMAStatements.S_wp_selberg_s_orthogonality_conjecture
import Mathlib
noncomputable section
open _root_ renaming Nat -> N,Real -> R,Complex -> C,Int -> Z
open Filter MeasureTheory
open _root_.Real renaming log-> oi,exp-> oj,pi-> ol,sin-> om,cos-> oo
open _root_.Complex renaming exp-> oq,log-> os
open _root_.Finset renaming Icc-> ot,Ico-> ou,range-> ov,Ioc-> ow
open _root_.Nat renaming factorial-> ox
open _root_.ArithmeticFunction renaming moebius-> oy
open _root_.LSeries renaming term-> oz
open _root_.Set renaming uIcc-> oA,Icc-> oB,Ioo-> oC
open _root_ renaming riemannZeta-> oD,riemannZeta₁-> oE,riemannZetaZeros-> oF,logDeriv-> oG,deriv-> oH,IntervalIntegrable-> oI,HasDerivAt-> oJ,DifferentiableOn-> oK,Differentiable-> oL,ContinuousOn-> oM,Continuous-> oN,Measurable-> oO,Summable-> oP,Integrable-> oQ,AnalyticOnNhd-> oR,IntegrableOn-> oS,HasSum-> oT,DifferentiableAt-> oU
open _root_ renaming mul_le_mul_of_nonneg_left->oV,mul_le_mul_of_nonneg_right->oW,pow_le_pow_left₀->oX,norm_nonneg->oY,lt_of_lt_of_le->oZ,mul_le_mul->n3,riemannZeta_ne_zero_of_one_le_re->n9,le_trans->nc,div_le_div_of_nonneg_left->ng,norm_mul->nh,abs_of_nonneg->nk,mul_nonneg->nl,one_div_le_one_div_of_le->np,div_le_div_of_nonneg_right->ns,continuous_const->nw,le_div_iff₀->ny,max_eq_right->nK,le_rfl->nM,riemannZeta_eq_inv_sub_mul->nO,div_le_iff₀->nR,add_le_add->nT,abs_of_pos->nV,differentiableAt_riemannZeta->nZ,continuousOn_const->m2,max_eq_left->m7,lt_trans->mb,sq_nonneg->mc,pow_le_pow_right₀->me,zero_lt_one->mf,summable_nat_add_iff->mg,exists_hasDerivAt_eq_slope->mh,abs_nonneg->mi,nsmul_eq_mul->mm,intervalIntegrable_const->mo,le_abs_self->mq,norm_add_le->mr,zero_le_two->ms,mul_div_assoc->mw,measurableSet_Ioi->my,le_max_right->mC,zero_le_one->mD,differentiableOn_const->mL,tendsto_natCast_atTop_atTop->mO,zeta_eq_tsum_one_div_nat_add_one_cpow->mP,pow_ne_zero->mR,logDeriv_apply->mS,div_le_div₀->mV,norm_div->mW,right_ne_zero_of_mul->mY,div_nonneg->mZ,mul_div_cancel₀->lb,norm_le_norm_sub_add->lh,hasDerivAt_id->lk,norm_tsum_le_tsum_norm->ll,one_div->lm,div_nonpos_of_nonpos_of_nonneg->ln,measurable_const->lr,sub_self->ls,left_ne_zero_of_mul->lu,div_le_div_iff₀->lv,mem_ball_iff_norm->lw,le_max_left->lx,norm_zero->lz,differentiableOn_univ->lA,norm_neg->lB,tendsto_const_nhds->lF,norm_sub_le->lJ,tendsto_iff_norm_sub_tendsto_zero->lN,deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add->lO,one_le_pow₀->lQ,div_pos->lS,pow_nonneg->lT,smul_eq_mul->lX,mul_pos->lY,mul_pow->lZ,div_le_one->k4,mul_nonpos_of_nonpos_of_nonneg->k7,tendsto_one_div_add_atTop_nhds_zero_nat->k9,tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within->kc,slope_def_field->kg,add_comm->ki,norm_pow->kl,le_of_eq->ko,mul_sub->kq,inv_mul_cancel_left₀->ku,norm_sum_le->kw,le_of_lt->kA,antitoneOn_of_deriv_nonpos->kB,div_mul_eq_mul_div->kE,abs_neg->kH,min_le_right->kR,div_mul_cancel₀->kS,mul_left_comm->kV,tsum_congr->kX,intervalIntegrable_iff_integrableOn_Icc_of_le->j1,mem_closedBall_iff_norm->j6,eq_or_ne->j7,abs_zero->j8,mul_div_cancel_right₀->j9,min_le_left->jc,mul_ne_zero->je,tendsto_rpow_neg_atTop->jg,one_le_div->jj,abs_sub_abs_le_abs_sub->jk,abs_mul->jl,dslope_of_ne->jo,mul_lt_mul_of_pos_left->js,le_add_of_nonneg_right->jv,isCompact_Icc->jC,le_mul_of_one_le_left->jI,sub_eq_add_neg->jQ,lt_of_le_of_lt->jS,LSeries_one_eq_riemannZeta->jV,eq_or_lt_of_le->jW,differentiable_const->i0,summable_of_ne_finset_zero->i2,measurable_snd->i4,div_one->i7,hasDerivAt_const->i9,tendsto_nhds_unique->ie,add_sub_cancel_left->ij,norm_one->il,LSeriesHasSum->iq,measurable_from_prod_countable_left->ir,hasSum_nat_add_iff->ix,tendsto_rpow_atTop->iy,tsum_nonneg->iz,zero_lt_two->iA,two_ne_zero->iC,norm_sub_le_norm_sub_add_norm_sub->iE,measurableSet_Icc->iF,hasSum_iff_tendsto_nat_of_nonneg->iG,measurableSet_Ioc->iH,differentiableAt_const->iI,mul_le_of_le_one_right->iM,abs_sub_comm->iN,le_mul_of_one_le_right->iT,measurable_fst->iV,le_add_of_nonneg_left->iZ,mul_le_of_le_one_left->h6,isOpen_lt->h7,one_lt_two->hO,div_lt_iff₀->g3,pow_zero->g8,div_le_self->ga,mem_riemannZetaZeros->gb,interior_subset->gn,pow_one->gt,integrableOn_Ioi_rpow_of_lt->gu,pow_succ'->gw,hasDerivAt_pow->gD,lt_or_gt_of_ne->gF,abs_abs_sub_abs_le_abs_sub->gG,mul_left_cancel₀->gK,hasDerivAt_id'->gL,div_lt_div_iff₀->gX,neg_div->gZ,mul_eq_zero->f0,inv_mul_cancel₀->f2,not_false_eq_true->f3,decide_eq_true_eq->f5,inv_anti₀->fb,abs_of_nonpos->fd,le_of_pow_le_pow_left₀->fh,tsum_mul_left->fi,le_of_tendsto->fj,iteratedDeriv->fl,riemannZeta_one_ne_zero->ft,inv_le_one_of_one_le₀->fx,measurable_of_countable->fy,neg_le_abs->fC,add_nonneg->fD,pow_mul->fE,pow_add->fF,norm_sub_rev->fG,map_mul->fI,starRingEnd_self_apply->fJ,one_div_one_div->fP,add_le_add_left->fR,tendsto_add_atTop_nat->fU,le_div_iff₀'->F2,neg_add_cancel->F4,abs_le->F6,zero_pow->Fb,measurable_inr->Ff,mul_right_cancel₀->Fg,measurable_id->Fi,dvd_mul_right->Fj,mul_one_div_cancel->Fn,div_div_eq_mul_div->Fq,one_le_two->Fw,le_total->Fy,div_pow->Fz,logDeriv_mul->FB,zero_div->FG,measurableSet_Ici->FJ,half_le_self->FM,add_assoc->FN,riemannZeta_conj->FS,lt_irrefl->FX,mul_div_mul_left->FZ,one_ne_zero->G0,sq_le_sq₀->G3,tsum_eq_sum->G4,one_pow->Ga,pow_pos->Gb,div_div->Gc,eq_div_iff->Ge,div_self->Gf,abs_add_le->Gg,norm_prod->Gi,abs_div->Gm,lt_min->Gn,sub_div->Go,neg_mul->Gp
open _root_.intervalIntegral renaming integral_const_mul->n0,norm_integral_le_of_norm_le_const->n8,integral_congr->nm,integral_add_adjacent_intervals->nr,integral_eq_sub_of_hasDerivAt->nv,integral_add->nL,integral_mono_on->nU,integral_nonneg->m6,integral_const->m9,norm_integral_le_of_norm_le->mj,integral_comp_sub_right->l6,integral_sub->ly,hasDerivAt_integral_of_dominated_loc_of_deriv_le->lI,integral_finsetSum->kx,integral_ofReal->kO,norm_integral_le_integral_norm->kT,integral_neg->jd,intervalIntegrable_rpow->jD,integral_comp_add_right->jF
open _root_.Finset renaming sum_congr->n1,sum_le_sum->nd,sum_le_sum_of_subset_of_nonneg->nj,sum_Ico_succ_top->nu,sum_range_succ->nz,mul_sum->nF,sum_empty->nH,sum_nonneg->nS,mem_Icc->nY,Ico_eq_empty->mG,sum_add_distrib->mM,mem_image_of_mem->mU,mem_range->l4,sum_Icc_succ_top->lc,mem_Ico->lg,sum_const->lo,mem_union_left->k1,card_range->kd,sum_le_sum->kh,sum_Ico_add'->kj,sum_mul->kC,Ico_self->kK,sum_comm->kL,sum_congr->kN,card_le_card->j2,sum_le_sum_of_subset_of_nonneg->jb,sum_filter_add_sum_filter_not->jf,card_biUnion_le->jm,mem_product->jq,sum_sub_distrib->jA,mem_filter->jM,disjoint_left->jU,mem_coe->jX,sum_const->ia,mem_insert_of_mem->ip,mem_of_mem_erase->iB,sum_sub_distrib->iK,sum_subset->iL,mem_union_right->iO,sum_filter->iP,sum_image->h9,sum_singleton->g9,card_union_le->gc,sum_product'->gs,sum_Ico_consecutive->gE,sum_mul_sum->gI,sum_range_succ->gQ,prod_nonneg->f8,mul_sum->f9,mem_union->fp,sum_union->fq,prod_mul_distrib->fv,mem_insert_self->fH,Icc_self->fO,mem_insert_self->fT,sum_range_zero->fV,card_image_le->F8,induction_on->Fh,lt_inf'_iff->Fp,prod_div_distrib->FY,sum_add_distrib->G8,sum_mul->Gd,sum_subset->Gh
open _root_.Real renaming rpow_le_rpow_of_exponent_le->n2,log_le_log->n4,norm_eq_abs->nb,exp_pos->nf,rpow_natCast->ni,rpow_add->nn,rpow_mul->nA,add_one_le_exp->nB,log_nonneg->nC,rpow_nonneg->nD,rpow_le_rpow_of_nonpos->nJ,norm_of_nonneg->nN,rpow_pos_of_pos->nW,rpow_one->nX,rpow_le_rpow->m3,rpow_def_of_pos->m4,rpow_neg->m5,log_exp->mn,exp_add->mA,log_pow->mB,pi_pos->mE,exp_nat_mul->mI,norm_of_nonneg->mN,sin_pos_of_pos_of_lt_pi->l1,rpow_pos_of_pos->l2,log_le_log->l7,hasDerivAt_rpow_const->lf,log_natCast_nonneg->lj,exp_log->lD,exp_one_lt_d9->lG,Gamma_pos_of_pos->lL,exp_pos->lM,hasDerivAt_log->lV,continuousAt_log->k0,rpow_le_one_of_one_le_of_nonpos->kk,sin_sq_add_cos_sq->kp,rpow_le_rpow_of_exponent_le->kt,rpow_le_self_of_one_le->kv,one_le_rpow->ky,log_pos->kI,le_log_iff_exp_le->kU,rpow_le_rpow->ju,log_lt_log->jz,log_le_sub_one_of_pos->jH,rpow_neg_one->jK,sin_le_sin_of_le_of_le_pi_div_two->jR,log_le_sub_one_of_pos->jZ,rpow_add->i1,pi_gt_three->i8,mul_rpow->ik,one_le_exp->it,rpow_nonneg->iD,log_div->iJ,rpow_neg->iS,rpow_le_rpow_of_nonpos->iU,rpow_le_one_of_one_le_of_nonpos->iX,continuousAt_rpow_const->gj,rpow_lt_rpow_of_exponent_lt->gv,add_one_le_exp->gN,rpow_mul->gO,sqrt_eq_rpow->f6,sqrt_le_sqrt->f7,log_rpow->fe,rpow_sub->fg,cos_two_mul->fo,rpow_mul_natCast->fw,rpow_lt_rpow->fK,pi_lt_four->fN,rpow_def_of_pos->fS,log_le_rpow_div->Fc,log_two_gt_d9->Fs,exp_le_exp->Ft,log_pos->FC,exp_neg->FD,sqrt_sq->FH,mul_rpow->FI,rpow_natCast->FK,sin_two_mul->FP,volume_Ioc->G9
open _root_.Complex renaming norm_real->n5,norm_cpow_eq_rpow_re_of_pos->na,abs_re_le_norm->nq,abs_im_le_norm->nx,ofReal_natCast->nG,differentiableOn_dslope->m8,ofReal_cpow->mF,norm_exp->mJ,normSq_apply->mX,exp_add->l0,norm_le_abs_re_add_abs_im->l3,continuous_re->l5,cpow_def_of_ne_zero->l9,continuousAt_ofReal_cpow_const->ld,norm_I->lR,ofReal_re->lU,ofReal_log->k2,ofReal_mul->k5,integral_boundary_rect_eq_zero_of_differentiableOn->k6,conj_ofReal->km,ofReal_zero->kn,exp_zero->kz,re_ofReal_mul->kG,normSq_eq_norm_sq->kJ,ext->kP,norm_conj->kQ,norm_le_of_forall_mem_frontier_norm_le->kW,Gamma_ne_zero_of_re_pos->j0,cpow_neg->ja,ofReal_one->jh,re_le_norm->ji,ofReal_intCast->jp,sq_norm->jy,normSq_nonneg->jE,hasSum_re->jL,add_re->jO,ofReal_re->i5,ofReal_im->i6,mem_slitPlane_iff->ic,ofReal_tsum->ii,ofReal_div->iu,ofReal_inv->iv,natCast_mul_natCast_cpow->iR,natCast_cpow_natCast_mul->iW,cpow_mul_ofReal_nonneg->g0,norm_exp_ofReal_mul_I->g6,norm_natCast->g7,add_im->gg,re_tsum->gi,ofReal_sum->gx,mul_re->gy,ofReal_exp->gz,re_sum->gB,sub_re->gM,continuous_ofReal->gU,slitPlane_ne_zero->gV,one_cpow->fs,one_re->fz,neg_re->fZ,sub_re->F0,mul_im->F1,inv_re->F5,neg_re->Fd,one_re->Fe,ofReal_neg->Fk,norm_ofNat->Fl,ofReal_sub->Fx,ofReal_im->FA,exp_conj->FO,one_im->FQ,mul_conj->FU,cpow_add->FV,conj_re->G5,dist_eq->G6,I_re->Gj,I_im->Gk,sub_im->Gl
open _root_.Nat renaming cast_nonneg->n6,lt_floor_add_one->nP,floor_le->ma,prod_primeFactors_of_squarefree->mx,cast_add->mz,cast_one->l8,le_floor->la,mem_divisorsAntidiagonal->lE,pos_of_ne_zero->lH,prime_of_mem_primeFactors->kb,exists_eq_add_of_le->kf,cast_pow->ks,lt_pow_succ_log_self->kY,cast_succ->kZ,ceil_lt_add_one->j3,pow_log_le_self->j4,cast_mul->jr,le_of_dvd->jB,succ_le_of_lt->jN,le_succ->jT,cast_ofNat->jY,factorial_succ->iw,pos_of_dvd_of_pos->iY,le_add_right->hI,succ_ne_zero->hV,log_eq_of_pow_le_of_lt_pow->g1,cast_zero->g4,cast_prod->g5,add_le_add_right->gd,coprime_of_squarefree_mul->ge,exists_eq_succ_of_ne_zero->gf,mul_div_cancel'->gr,add_sub_cancel->gA,one_le_two_pow->gC,squarefree_mul->gP,factorial_pos->gY,le_ceil->f1,le_floor_iff'->fa,exists_prime_and_dvd->fk,strong_induction_on->fu,succ_pos->fA,div_le_self->fQ,primeFactors_mono->fX,pow_le_pow_right->F3,sub_le->Fm,floor_le_of_le->Fo,log_mono_right->Fr,cast_sub->FF,mem_divisors->FW,div_pos->G1,zero_le->G2,lt_succ_iff->G7
open _root_.Filter renaming eventually_ge_atTop->n7,eventually_gt_atTop->mH,univ_mem->kM,tendsto_atTop_add_const_left->jx
open _root_.Set renaming uIcc_of_le->nE,uIoc_of_le->mK,ncard_eq_toFinset_card->mT,ncard_le_ncard->kF,ncard_union_le->gJ,ncard_coe_finset->F7
open _root_.ArithmeticFunction renaming LSeriesSummable_vonMangoldt->nI,vonMangoldt_nonneg->mQ,abs_moebius_le_one->lq,LSeries_vonMangoldt_eq_deriv_riemannZeta_div->lP
open _root_.List renaming mem_cons_of_mem->nQ,mem_cons_self->md,map_cons->mv,sum_cons->lC,length_cons->k3,prod_cons->kD,length_filter_le->jG,mem_filter->gl,mem_toFinset->FE
open _root_.Metric renaming mem_closedBall_self->lW,ball_subset_closedBall->kr,ball_subset_ball->j5,closedBall_subset_closedBall->gh,ball_mem_nhds->fY
open _root_.MeasureTheory renaming integral_const_mul->k8,integrable_map_measure->jw,norm_integral_le_integral_norm->g2,ae_restrict_mem->gm,integral_mul_const->gS,StronglyMeasurable->gT,integral_congr_ae->fc,integral_mono->fm,integral_sub->fM,setIntegral_congr_fun->fW,integrableOn_union->Fu,integrableOn_const->Fv
open _root_.Continuous renaming div->ka,mul->iQ,norm->gk,pow->gH,sub->Fa
section
open Finset Real Metric Set Complex
alias ml:=Set.Finite.mem_toFinset
alias jJ:=continuous_rpow_const
alias jP:=differentiableOn_tsum_of_summable_norm
alias i3:=integrableOn_rpow_mul_exp_neg_mul_rpow
alias gR:=summable_pow_div_factorial
alias fn:=mem_compl_singleton_iff
alias fB:=convex_halfSpace_re_gt
alias nt:=Eventually.of_forall
alias lK:=LSeries.term_of_ne_zero
alias gq:=LSeries.term_def₀
alias f4:=LSeries.term_zero
alias ke:=ContinuousAt.comp
alias ib:=HasDerivAt.comp_add_const
alias gp:=Function.comp_apply
alias gW:=Function.comp_def
alias fL:=Function.extend_apply'
alias F9:=Int.lt_floor_add_one
alias FT:=Int.cast_natCast
end
noncomputable section
open Complex Finset Filter MeasureTheory Metric Real Set
open scoped Topology ComplexConjugate Interval ArithmeticFunction.vonMangoldt
namespace Ee
def zU(n:N)(s:C):C:=∫x:R in(n:R)..(n+1:R),((x-(n:R):R):C)*(x:C)^(-(s+1))
def zN(a:N)(s:C):C:=∑' k:N,zU (a+k) s
lemma t4{x:R}(a:0<x)(s:C):oJ (fun w:C=>(x:C)^(-(w+1))) (-(os (x:C))*(x:C)^(-(s+1))) s:=by have b:(x:C)≠0:=Complex.ofReal_ne_zero.mpr a.ne';have c:oJ (fun w:C=>-(w+1)) (-1) s:=((lk s).add_const (1:C)).fun_neg;simpa[mul_comm,kV,mul_assoc] using c.const_cpow (Or.inl b)
lemma t5{n:N}(m:1<=n):oL C (zU n):=by
 intro c;have f:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 let F:C->R->C:=fun s x=>((x-(n:R):R):C)*(x:C)^(-(s+1))
 let F':C->R->C:=fun s x=>
  ((x-(n:R):R):C)*(-(os (x:C))*(x:C)^(-(s+1)))
 let B:R:=(oi ((n:R)+1)+1)*((n:R)+1)^(|c.re|+2)
 have h:∀x∈Ι (n:R) ((n:R)+1),(n:R)<x/\x<=(n:R)+1:=by intro x d;rwa[mK (by linarith:(n:R)<=(n:R)+1)] at d
 have i:Ι (n:R) ((n:R)+1)⊆Icc (n:R) ((n:R)+1):=by
  rw[mK (by linarith:(n:R)<=(n:R)+1)]
  exact Ioc_subset_Icc_self
 have j:∀s:C,oM (F s) (Icc (n:R) ((n:R)+1)):=by
  intro s;refine ContinuousOn.mul (by fun_prop) ?_
  intro x d;have e:0<x:=oZ f d.1;exact(ld x (-(s+1)) (Or.inr e.ne')).continuousWithinAt
 have o:oM (F' c) (Icc (n:R) ((n:R)+1)):=by
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ ?_)
  ·have p:oM (fun x:R=>-((oi x:R):C)) (Icc (n:R) ((n:R)+1)):=by
    intro x d;have e:0<x:=oZ f d.1;exact((Complex.continuous_ofReal.continuousAt.comp (k0 e.ne')).neg).continuousWithinAt
   refine p.congr fun x d=>?_;have e:0<x:=oZ f d.1;simp[k2 e.le]
  ·intro x d;have e:0<x:=oZ f d.1;exact(ld x (-(c+1)) (Or.inr e.ne')).continuousWithinAt
 have q:=lI (F:=F) (F':=F') (x₀:=c) (s:=Metric.ball c 1) (bound:=fun _=>B) (a:=(n:R)) (b:=(n:R)+1) (μ:=volume) (fY c mf) (nt fun s=>
  ((j s).aestronglyMeasurable iF).mono_measure (Measure.restrict_mono i nM))
  ((j1 (by linarith)).mpr (j c).integrableOn_Icc)
  ((o.aestronglyMeasurable iF).mono_measure (Measure.restrict_mono i nM))
  (nt fun x d s r=>by
   obtain⟨g,k⟩:=h x d;have e:0<x:=mb f g
   have l:1<=x:=by
    have:(1:R)<=(n:R):=by exact_mod_cast m
    linarith
   have t:‖((x-(n:R):R):C)‖<=1:=by
    rw[n5,nb,nk (by linarith)]
    linarith
   have u:0<=oi ((n:R)+1)+1:=by
    have:0<=oi ((n:R)+1):=nC (by linarith)
    linarith
   have v:‖-(os (x:C))‖<=oi ((n:R)+1)+1:=by rw[lB,<-k2 e.le,n5,nb,nk (nC l)];linarith[n4 e k]
   have w:‖(x:C)^(-(s+1))‖<=((n:R)+1)^(|c.re|+2):=by
    rw[na e]
    have y:(-(s+1)).re<=|c.re|+2:=by have z:|s.re-c.re|<1:=(nq (s-c)).trans_lt (mem_ball_iff_norm.mp r);simp only[fZ,jO,fz];linarith[abs_lt.mp z,neg_abs_le c.re]
    calc
     x^(-(s+1)).re<=x^(|c.re|+2):=n2 l y
     _<=((n:R)+1)^(|c.re|+2):=m3 e.le k (by positivity)
   calc
    ‖F' s x‖=‖((x-(n:R):R):C)‖*(‖-(os (x:C))‖*‖(x:C)^(-(s+1))‖):=by simp only[F',nh]
    _<=1*((oi ((n:R)+1)+1)*((n:R)+1)^(|c.re|+2)):=n3 t (n3 v w (oY _) u) (by positivity) mD
    _=B:=one_mul _)
  mo
  (nt fun x d s _=>by obtain⟨g,_⟩:=h x d;exact(t4 (mb f g) s).const_mul _)
 exact q.2.differentiableAt
lemma vd{n:N}(e:1<=n){σ:R}(f:0<σ){s:C}(o:σ<=s.re):‖zU n s‖<=((n:R)^(-σ)-((n:R)+1)^(-σ))/σ:=by
 have b:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 have g:(n:R)<=(n:R)+1:=by linarith
 have c:(0:R)∉oA (n:R) ((n:R)+1):=notMem_uIcc_of_lt b (by linarith)
 have h:oI (fun x:R=>x^(-(σ+1))) volume (n:R) ((n:R)+1):=jD (Or.inr c)
 have i:∀ᵐ x:R ∂volume,x∈Ioc (n:R) ((n:R)+1)->‖((x-(n:R):R):C)*(x:C)^(-(s+1))‖<=x^(-(σ+1)):=by
  refine nt fun x a=>?_;have d:0<x:=mb b a.1
  have j:1<=x:=by
   have:(1:R)<=(n:R):=by exact_mod_cast e
   linarith[a.1]
  rw[nh,n5,nb,nk (by linarith[a.1]),na d]
  have k:x-(n:R)<=1:=by linarith[a.2]
  have l:(-(s+1)).re<=-(σ+1):=by simp only[fZ,jO,fz];linarith
  calc
   (x-(n:R))*x^(-(s+1)).re<=1*x^(-(σ+1)):=n3 k (n2 j l) (nD d.le _) mD
   _=x^(-(σ+1)):=one_mul _
 calc
  ‖zU n s‖<=∫x:R in(n:R)..(n+1:R),x^(-(σ+1)):=mj g i h
  _=(((n:R)+1)^(-(σ+1)+1)-(n:R)^(-(σ+1)+1))/(-(σ+1)+1):=integral_rpow (Or.inr ⟨by linarith,c⟩)
  _=((n:R)^(-σ)-((n:R)+1)^(-σ))/σ:=by
   have m:-(σ+1)+1=-σ:=by ring
   rw[m];field_simp[f.ne'];ring
lemma t6{n:N}(a:1<=n){s:C}(b:0<s.re):‖zU n s‖<=((n:R)^(-s.re)-((n:R)+1)^(-s.re))/s.re:=vd a b nM
lemma ve{a:N}(j:1<=a){σ:R}(b:0<σ):oT (fun k:N=>(((a+k:N):R)^(-σ)-(((a+k:N):R)+1)^(-σ))/σ) ((a:R)^(-σ)/σ):=by
 have c:∀k:N,0<=(((a+k:N):R)^(-σ)-(((a+k:N):R)+1)^(-σ))/σ:=by
  intro k;refine mZ (sub_nonneg.mpr ?_) b.le;have d:(0:R)<((a+k:N):R):=by exact_mod_cast (show 0<a+k by omega)
  exact nJ d (by linarith) (by linarith)
 rw[iG c]
 have e:∀K:N,(∑k∈ov K,((((a+k:N):R)^(-σ)-(((a+k:N):R)+1)^(-σ))/σ))=((a:R)^(-σ)-((a+K:N):R)^(-σ))/σ:=by
  intro K;induction K with
  |zero=>simp
  |succ K ih=>
   rw[nz,ih];have f:(((a+K:N):R)+1)=((a+(K+1):N):R):=by push_cast;ring
   rw[f];ring
 simp_rw[e]
 have g:Tendsto (fun K:N=>((a+K:N):R)^(-σ)) atTop (𝓝 0):=by
  have h:Tendsto (fun x:R=>x^(-σ)) atTop (𝓝 0):=jg b;have i:Tendsto (fun K:N=>((a+K:N):R)) atTop atTop:=by simpa[mz] using jx atTop (a:R) mO
  exact h.comp i
 simpa using(tendsto_const_nhds.sub g).div_const σ
lemma t7{b:N}(e:1<=b):oK C (zN b) {s:C|0<s.re}:=by
 intro a f;have j:0<a.re:=f;have c:0<a.re/2:=by linarith
 let U:Set C:={s:C|a.re/2<s.re};have d:IsOpen U:=h7 nw l5
 have g:a∈U:=by change a.re/2<a.re;linarith
 have h:oK C (zN b) U:=by
  refine jP (ve e c).summable (fun k=>(t5 (by omega:1<=b+k)).differentiableOn) d (fun k w i=>?_)
  exact vd (by omega) c (kA i)
 exact(h.differentiableAt (d.mem_nhds g)).differentiableWithinAt
lemma t8{a:N}(f:1<=a){s:C}(c:0<s.re):‖zN a s‖<=(a:R)^(-s.re)/s.re:=by
 have b:=ve f c;have d:∀k:N,‖zU (a+k) s‖<=((((a+k:N):R)^(-s.re)-(((a+k:N):R)+1)^(-s.re))/s.re):=fun k=>t6 (by omega) c
 have e:oP (fun k:N=>‖zU (a+k) s‖):=Summable.of_nonneg_of_le (fun _=>oY _) d b.summable
 calc
  ‖zN a s‖<=∑' k:N,‖zU (a+k) s‖:=ll e
  _<=∑' k:N,((((a+k:N):R)^(-s.re)-(((a+k:N):R)+1)^(-s.re))/s.re):=e.tsum_le_tsum d b.summable
  _=(a:R)^(-s.re)/s.re:=b.tsum_eq
lemma t9{n:N}(e:1<=n)(r:R):zU n (r:C)=(ZetaAsymptotics.term n r:C):=by
 have c:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 rw[zU,ZetaAsymptotics.term,<-kO];refine nm fun x a=>?_;rw[nE (by linarith:(n:R)<=(n:R)+1)] at a
 have b:0<x:=oZ c a.1
 have d:(x:C)^(-((r:C)+1))=(((x^(r+1))⁻¹:R):C):=by rw[show-((r:C)+1)=((-(r+1):R):C) by push_cast;ring,<-mF b.le,m5 b.le]
 rw[d,iu,div_eq_mul_inv,iv]
lemma ta{a:N}(Q:1<=a){r:R}(f:1<r):(∑' m:N,1/((m:R)+1)^r)=(∑n∈ot 1 a,(n:R)^(-r))+(a:R)^(1-r)/(r-1)-r*(∑' k:N,ZetaAsymptotics.term (a+k) r):=by
 have i:r≠0:=by linarith
 have d:r-1≠0:=by linarith
 have j:∀K:N,r*(∑k∈ov K,ZetaAsymptotics.term (a+k) r)=1/((r-1)*(a:R)^(r-1))-1/((r-1)*((a+K:N):R)^(r-1))-∑k∈ov K,1/(((a+k:N):R)+1)^r:=by
  intro K;induction K with
  |zero=>simp
  |succ K ih=>
   rw[nz,mul_add,ih,nz,ZetaAsymptotics.term_of_lt (by omega:0<a+K) f]
   set m:R:=((a+K:N):R)
   have b:0< m:=by dsimp[m];exact_mod_cast (show 0<a+K by omega)
   have e:0< m+1:=by linarith
   have l:((a+(K+1):N):R)=m+1:=by dsimp[m];push_cast;ring
   rw[l]
   have o:m*(1/m^r)=1/m^(r-1):=by
    have c:m*(1/m^r)=m^(1:R)*m^(-r):=by rw[nX,m5 b.le,lm]
    rw[c,<-nn b,show(1:R)+-r=-(r-1) by ring,m5 b.le,lm]
   have p:m*(1/(m+1)^r)=1/(m+1)^(r-1)-1/(m+1)^r:=by
    have q:m*(1/(m+1)^r)=(m+1)*(1/(m+1)^r)-1/(m+1)^r:=by ring
    rw[q];congr 1;have c:(m+1)*(1/(m+1)^r)=(m+1)^(1:R)*(m+1)^(-r):=by rw[nX,m5 e.le,lm]
    rw[c,<-nn e,show(1:R)+-r=-(r-1) by ring,m5 e.le,lm]
   calc
    1/((r-1)*(a:R)^(r-1))-1/((r-1)*m^(r-1))-(∑k∈ov K,1/(((a+k:N):R)+1)^r)+r*(1/(r-1)*(1/m^(r-1)-1/(m+1)^(r-1))-m/r*(1/m^r-1/(m+1)^r))=1/((r-1)*(a:R)^(r-1))-1/((r-1)*m^(r-1))-(∑k∈ov K,1/(((a+k:N):R)+1)^r)+((r/(r-1))*(1/m^(r-1)-1/(m+1)^(r-1))-(m*(1/m^r)-m*(1/(m+1)^r))):=by congr 1;field_simp[i]
    _=1/((r-1)*(a:R)^(r-1))-1/((r-1)*(m+1)^(r-1))-((∑k∈ov K,1/(((a+k:N):R)+1)^r)+1/(m+1)^r):=by rw[o,p];field_simp[d];ring
 have s:oT (fun k:N=>ZetaAsymptotics.term (a+k) r) (∑' k:N,ZetaAsymptotics.term (a+k) r):=by
  have t:oP (fun m:N=>ZetaAsymptotics.term (m+1) r):=by
   refine Summable.of_nonneg_of_le (fun m=>ZetaAsymptotics.term_nonneg (m+1) r) (fun m=>?_) ZetaAsymptotics.term_tsum_one.summable;rw[ZetaAsymptotics.term,ZetaAsymptotics.term];simp_rw[intervalIntegral.integral_of_le (by linarith:((m+1:N):R)<=((m+1:N):R)+1)]
   refine setIntegral_mono_on ((ZetaAsymptotics.term_welldef m.succ_pos (by linarith:(0:R)<r)).1) ((ZetaAsymptotics.term_welldef m.succ_pos mf).1) iH fun x g=>?_
   have u:1<=x:=nc (by exact_mod_cast fA m) g.1.le
   exact ng (by linarith[g.1]) (by positivity) (n2 u (by linarith))
  have v:(fun k:N=>ZetaAsymptotics.term (a+k) r)=(fun k:N=>ZetaAsymptotics.term ((k+(a-1))+1) r):=by ext k;congr 1;omega
  rw[v];exact((mg (a-1)).mpr t).hasSum
 have w:oP (fun m:N=>1/((m:R)+1)^r):=by exact_mod_cast (mg 1).mpr (Real.summable_one_div_nat_rpow.mpr f)
 have y:Tendsto (fun K:N=>r*(∑k∈ov K,ZetaAsymptotics.term (a+k) r)) atTop (𝓝 (r*∑' k:N,ZetaAsymptotics.term (a+k) r)):=(s.tendsto_sum_nat).const_mul r
 have z:Tendsto (fun K:N=>1/((r-1)*((a+K:N):R)^(r-1))) atTop (𝓝 0):=by
  have c:Tendsto (fun x:R=>x^(-(r-1))) atTop (𝓝 0):=jg (by linarith)
  have A:Tendsto (fun K:N=>((a+K:N):R)) atTop atTop:=by simpa[mz] using jx atTop (a:R) mO
  have h:=(c.comp A).const_mul (1/(r-1));simp only[mul_zero] at h;refine h.congr fun K=>?_;have B:(0:R)<=((a+K:N):R):=n6 _;dsimp only[Function.comp_apply];rw[m5 B];field_simp[d]
 have D:∀K:N,(∑m∈ov a,1/((m:R)+1)^r)+(∑k∈ov K,1/(((a+k:N):R)+1)^r)=∑m∈ov (a+K),1/((m:R)+1)^r:=by intro K;simpa[mz,FN] using(Finset.sum_range_add (fun m:N=>1/((m:R)+1)^r) a K).symm
 have E:Tendsto (fun K:N=>∑k∈ov K,1/(((a+k:N):R)+1)^r) atTop (𝓝 ((∑' m:N,1/((m:R)+1)^r)-∑m∈ov a,1/((m:R)+1)^r)):=by
  have F:Tendsto (fun K:N=>∑m∈ov (a+K),1/((m:R)+1)^r) atTop (𝓝 (∑' m:N,1/((m:R)+1)^r)):=by refine(w.hasSum.tendsto_sum_nat.comp (fU a)).congr fun K=>?_;simp[gp,ki]
  have G:=F.sub (lF (x:=∑m∈ov a,1/((m:R)+1)^r));refine G.congr fun K=>?_;rw[<-D K];ring
 have H:Tendsto (fun K:N=>1/((r-1)*(a:R)^(r-1))-1/((r-1)*((a+K:N):R)^(r-1))-∑k∈ov K,1/(((a+k:N):R)+1)^r) atTop (𝓝 (1/((r-1)*(a:R)^(r-1))-0-((∑' m:N,1/((m:R)+1)^r)-∑m∈ov a,1/((m:R)+1)^r))):=((tendsto_const_nhds.sub z).sub E);have J:=ie y (H.congr fun K=>(j K).symm)
 have L:(∑m∈ov a,1/((m:R)+1)^r)=∑n∈ot 1 a,(n:R)^(-r):=by
  rw[<-Finset.Ico_add_one_right_eq_Icc,show 1=0+1 from rfl,<-Finset.sum_Ico_add (fun n:N=>(n:R)^(-r)) 0 a 1,Finset.range_eq_Ico];refine n1 rfl fun m _=>?_;have b:(0:R)<=(m:R)+1:=by positivity
  rw[mz,l8,ki (1:R) (m:R),m5 b,lm]
 have M:1/((r-1)*(a:R)^(r-1))=(a:R)^(1-r)/(r-1):=by
  have P:(0:R)<=(a:R):=n6 a;rw[show 1-r=-(r-1) by ring,m5 P]
  field_simp[d]
 rw[L,M] at J;linarith
lemma vf{a:N}(d:1<=a){s:C}(l:0<s.re)(e:s≠1):oD s=(∑n∈ot 1 a,(n:C)^(-s))+(a:C)^(1-s)/(s-1)-s*zN a s:=by
 let U:Set C:={w:C|0<w.re};have f:IsOpen U:=h7 nw l5;have o:IsPreconnected U:=(fB 0).isPreconnected
 let G:C->C:=fun w=>
  (w-1)*(∑n∈ot 1 a,(n:C)^(-w))+(a:C)^(1-w)-(w-1)*(w*zN a w)
 have p:oK C G U:=by
  have q:(a:C)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have t:oK C (fun w:C=>∑n∈ot 1 a,(n:C)^(-w)) U:=by
   refine DifferentiableOn.fun_sum fun n u=>?_;have v:(n:C)≠0:=Nat.cast_ne_zero.mpr (by have:=(Finset.mem_Icc.mp u).1;omega)
   intro w _;exact(differentiableAt_id.fun_neg.const_cpow (Or.inl v)).differentiableWithinAt
  have y:oK C (fun w:C=>(a:C)^(1-w)) U:=by intro w _;exact((iI (1:C)).sub differentiableAt_id|>.const_cpow (Or.inl q)).differentiableWithinAt
  refine(((differentiableOn_id.sub (mL 1)).mul t).add y).sub ((differentiableOn_id.sub (mL 1)).mul (differentiableOn_id.mul (t7 d)))
 have A:oR C oE U:=differentiable_riemannZeta₁.differentiableOn.analyticOnNhd f;have B:oR C G U:=p.analyticOnNhd f
 have D:∀r:R,1<r->oE (r:C)=G (r:C):=by
  intro r g
  have i:(r:C)≠1:=by
   intro h;have:r=1:=Complex.ofReal_inj.mp (by simpa using h)
   linarith
  have E:oD (r:C)=((∑' m:N,1/((m:R)+1)^r:R):C):=by
   rw[mP (by simpa using g),ii]
   congr 1 with m;have F:(0:R)<=(m:R)+1:=by positivity
   rw[iu,jh,mF F];push_cast;rfl
  have H:zN a (r:C)=((∑' k:N,ZetaAsymptotics.term (a+k) r:R):C):=by rw[zN,ii];congr 1 with k;exact t9 (by omega) r
  have J:(∑n∈ot 1 a,(n:C)^(-(r:C)))=((∑n∈ot 1 a,(n:R)^(-r):R):C):=by rw[gx];refine n1 rfl fun n _=>?_;rw[<-nG,<-Fk,<-mF (n6 n)]
  have K:(a:C)^(1-(r:C))=(((a:R)^(1-r):R):C):=by rw[<-nG,show(1:C)-(r:C)=((1-r:R):C) by push_cast;ring,<-mF (n6 a)]
  have L:oD (r:C)=(∑n∈ot 1 a,(n:C)^(-(r:C)))+(a:C)^(1-(r:C))/((r:C)-1)-(r:C)*zN a (r:C):=by rw[E,ta d g,J,K,H];push_cast;rfl
  have c:(r:C)-1≠0:=sub_ne_zero.mpr i;have M:oE (r:C)=((r:C)-1)*oD (r:C):=by rw[nO i,<-mul_assoc,mul_inv_cancel₀ c,one_mul]
  rw[M,L];dsimp[G];field_simp[c]
 have P:∃ᶠ z in 𝓝[≠] (2:C),oE z=G z:=by
  let b:N->C:=fun m=>(((2:R)+1/((m:R)+1):R):C)
  have Q:Tendsto b atTop (𝓝[≠] (2:C)):=by
   refine kc _ ?_ ?_
   ·have j:Tendsto (fun m:N=>(2:R)+1/((m:R)+1)) atTop (𝓝 ((2:R)+0)):=(lF (x:=(2:R))).add k9;rw[add_zero] at j;have S:=(Complex.continuous_ofReal.tendsto (2:R)).comp j;simpa[b,gW] using S
   ·refine nt fun m=>?_;rw[fn];intro h;have a2:(2:R)+1/((m:R)+1)=2:=Complex.ofReal_inj.mp (by simpa[b] using h)
    have T:(0:R)<1/((m:R)+1):=by positivity
    linarith
  rw[Filter.Frequently];intro V;have W:∀ᶠ m:N in atTop,¬(oE (b m)=G (b m)):=Q.eventually V;obtain⟨m,X⟩:=W.exists;have T:(0:R)<1/((m:R)+1):=by positivity
  exact X (D ((2:R)+1/((m:R)+1)) (by linarith))
 have Y:(2:C)∈U:=by simp[U]
 have a0:=A.eqOn_of_preconnected_of_frequently_eq B o Y P;have a1:oE s=G s:=a0 l;have c:s-1≠0:=sub_ne_zero.mpr e;rw[nO e,a1];dsimp[G];field_simp[c]
lemma xz{a:N}(b:1<=a){s:C}(c:0<s.re)(d:s≠1):‖oD s-∑n∈ot 1 a,(n:C)^(-s)‖<=(a:R)^(1-s.re)/‖s-1‖+‖s‖*(a:R)^(-s.re)/s.re:=by
 have e:(0:R)<(a:R):=by exact_mod_cast (show 0<a by omega)
 rw[vf b c d];have f:(∑n∈ot 1 a,(n:C)^(-s))+(a:C)^(1-s)/(s-1)-s*zN a s-(∑n∈ot 1 a,(n:C)^(-s))=(a:C)^(1-s)/(s-1)-s*zN a s:=by ring
 rw[f]
 calc
  ‖(a:C)^(1-s)/(s-1)-s*zN a s‖<=‖(a:C)^(1-s)/(s-1)‖+‖s*zN a s‖:=lJ _ _
  _=(a:R)^(1-s.re)/‖s-1‖+‖s‖*‖zN a s‖:=by rw[mW,<-nG,na e,F0,fz,nh]
  _<=(a:R)^(1-s.re)/‖s-1‖+‖s‖*((a:R)^(-s.re)/s.re):=by gcongr;exact t8 b c
  _=(a:R)^(1-s.re)/‖s-1‖+‖s‖*(a:R)^(-s.re)/s.re:=by ring
def z1(x:R):C:=oq (2*↑ol*Complex.I*↑x)
@[simp]
lemma wk(x:R):‖z1 x‖=1:=by
 have h:(2*↑ol*Complex.I*↑x:C)=↑(2*ol*x)*Complex.I:=by push_cast;ring
 rw[z1,h,g6]
lemma vg(x y:R):z1 (x+y)=z1 x*z1 y:=by rw[z1,z1,z1,<-l0];congr 1;push_cast;ring
lemma vh(x y:R):z1 (x-y)=z1 x*conj (z1 y):=by
 have a:conj (z1 y)=z1 (-y):=by
  have b:(2*↑ol*Complex.I*↑y:C)=↑(2*ol*y)*Complex.I:=by push_cast;ring
  have c:(2*↑ol*Complex.I*↑(-y):C)=↑(-(2*ol*y))*Complex.I:=by push_cast;ring
  rw[z1,z1,b,c,<-FO];congr 1;simp[Complex.ext_iff]
 rw[jQ,vg,a]
lemma vi(x:R):conj (z1 x)=z1 (-x):=by have:=vh 0 x;simpa[z1] using this.symm
def zk(x:R):R:=oo (ol*x)/om (ol*x)
def zA(x:R):C:=(-1/2:C)-(Complex.I/2)*↑(zk x)
lemma tb{x:R}(c:0<x)(d:x<1):zA x*(z1 x-1)=1:=by
 have a:0<om (ol*x):=l1 (lY mE c) (by nlinarith[mE])
 have e:(om (ol*x):C)≠0:=Complex.ofReal_ne_zero.mpr a.ne'
 have b:z1 x=↑(oo (2*(ol*x)))+↑(om (2*(ol*x)))*Complex.I:=by
  have h:(2*↑ol*Complex.I*↑x:C)=↑(2*(ol*x))*Complex.I:=by push_cast;ring
  rw[z1,h,Complex.exp_mul_I,<-Complex.ofReal_cos,<-Complex.ofReal_sin]
 apply kP
 ·simp only[zA,zk,b,fo,FP,F0,gy,div_re,fZ,fz,i5,i6,Gj,Gk,jO,gg,Gl,F1,div_im,neg_im,FQ,re_ofNat,im_ofNat,mX];field_simp[a.ne'];nlinarith[kp (ol*x)]
 ·simp only[zA,zk,b,fo,FP,F0,gy,div_re,fZ,fz,i5,i6,Gj,Gk,jO,gg,Gl,F1,div_im,neg_im,FQ,re_ofNat,im_ofNat,mX];field_simp[a.ne'];have f:oo (ol*x)*(om (ol*x)^2+oo (ol*x)^2-1)=0:=by rw[kp,ls,mul_zero]
  linarith
lemma tc{x:R}(a:0<x)(f:x<1):‖zA x‖=1/(2*om (ol*x)):=by
 have b:0<om (ol*x):=l1 (lY mE a) (by nlinarith[mE])
 have c:‖zA x‖^2=(1/(2*om (ol*x)))^2:=by
  rw[jy,mX];have d:(zA x).re=-1/2:=by simp[zA]
  have e:(zA x).im=-zk x/2:=by simp[zA];ring
  rw[d,e,zk];field_simp[b.ne'];nlinarith[kp (ol*x)]
 exact(sq_eq_sq₀ (oY _) (by positivity)).mp c
lemma td{x:R}(a:0<x)(f:x<1):‖zA x+1‖=1/(2*om (ol*x)):=by
 have b:0<om (ol*x):=l1 (lY mE a) (by nlinarith[mE])
 have c:‖zA x+1‖^2=(1/(2*om (ol*x)))^2:=by
  rw[jy,mX];have d:(zA x+1).re=1/2:=by simp[zA];norm_num
  have e:(zA x+1).im=-zk x/2:=by simp[zA];ring
  rw[d,e,zk];field_simp[b.ne'];nlinarith[kp (ol*x)]
 exact(sq_eq_sq₀ (oY _) (by positivity)).mp c
lemma te(x y:R):‖zA x-zA y‖=|zk x-zk y|/2:=by
 have h:zA x-zA y=-(Complex.I/2)*↑(zk x-zk y):=by simp only[zA];push_cast;ring
 rw[h,nh,lB,mW,lR,Fl,n5,nb];ring
lemma tf:AntitoneOn zk (Ioo (0:R) 1):=by
 have b:∀x∈Ioo (0:R) 1,oJ zk (-ol/om (ol*x)^2) x:=by
  intro x a;have c:0<om (ol*x):=l1 (lY mE a.1) (by nlinarith[mE,a.2])
  have d:oJ (fun t:R=>ol*t) ol x:=by simpa using(lk x).const_mul ol
  have e:oJ (fun t:R=>oo (ol*t)) (-om (ol*x)*ol) x:=d.cos;have f:oJ (fun t:R=>om (ol*t)) (oo (ol*x)*ol) x:=d.sin;rw[show zk=fun t:R=>oo (ol*t)/om (ol*t) from rfl];convert e.div f c.ne' using 1<;>try rfl
  field_simp[c.ne'];nlinarith[kp (ol*x)]
 refine kB (convex_Ioo 0 1) ?_ ?_ ?_
 ·exact fun x a=>(b x a).continuousAt.continuousWithinAt
 ·rw[interior_Ioo];exact fun x a=>(b x a).differentiableAt.differentiableWithinAt
 ·rw[interior_Ioo];intro x a;rw[(b x a).deriv];exact ln (by linarith[mE]) (mc _)
lemma wl{x a:R}(b:0<a)(c:a<=1/2)(d:a<=x)(e:x<=1-a):om (ol*a)<=om (ol*x):=by
 by_cases f:x<=1/2
 ·exact jR (by nlinarith[mE]) (by nlinarith[mE]) (by nlinarith[mE])
 ·rw[show ol*x=ol-ol*(1-x) by ring,Real.sin_pi_sub]
  exact jR (by nlinarith[mE]) (by nlinarith[mE]) (by nlinarith[mE])
lemma vj{x a:R}(b:0<a)(c:a<=1/2)(d:a<=x)(e:x<=1-a):|zk x|<=1/om (ol*a):=by
 have f:0<om (ol*a):=l1 (lY mE b) (by nlinarith[mE])
 have g:=wl b c d e;have h:0<om (ol*x):=oZ f g;rw[zk,Gm,nV h]
 calc
  |oo (ol*x)|/om (ol*x)<=1/om (ol*x):=by gcongr;exact Real.abs_cos_le_one _
  _<=1/om (ol*a):=by gcongr
lemma tg(w E:N->C)(a k:N):(∑n∈ou a (a+1+k),w n*(E (n+1)-E n))=w (a+k)*E (a+1+k)-w a*E a-∑n∈ou a (a+k),(w (n+1)-w n)*E (n+1):=by
 induction k with
 |zero=>simp[kq]
 |succ k ih=>
  have b:a<=a+1+k:=by omega
  have c:a<=a+k:=by omega
  rw[show a+1+(k+1)=(a+1+k)+1 by omega,nu b,ih,show a+(k+1)=(a+k)+1 by omega,nu c]
  ring_nf
lemma ti{u:N->R}{a k:N}(h:∀n,a<=n->n<a+k->u n<=u (n+1)):(∑n∈ou a (a+k),|u (n+1)-u n|)=u (a+k)-u a:=by
 induction k with
 |zero=>simp
 |succ k ih=>
  have b:a<=a+k:=by omega
  rw[show a+(k+1)=(a+k)+1 by omega,nu b,ih (fun n c d=>h n c (by omega)),nk (sub_nonneg.mpr (h (a+k) b (by omega)))]
  ring
lemma tj{u:N->R}{a k:N}(h:∀n,a<=n->n<a+k->u (n+1)<=u n):(∑n∈ou a (a+k),|u (n+1)-u n|)=u a-u (a+k):=by
 induction k with
 |zero=>simp
 |succ k ih=>
  have b:a<=a+k:=by omega
  rw[show a+(k+1)=(a+k)+1 by omega,nu b,ih (fun n c d=>h n c (by omega)),fd (sub_nonpos.mpr (h (a+k) b (by omega)))]
  ring
lemma tk(g:N->R)(a b:N){d:R}(i:0<d)(p:d<=1/2)(s:∀n,a<=n->n+1<b->d<=g (n+1)-g n/\g (n+1)-g n<=1-d)(t:(∀n,a<=n->n+3<=b->zk (g (n+1)-g n)<=zk (g (n+2)-g (n+1)))\/(∀n,a<=n->n+3<=b->zk (g (n+2)-g (n+1))<=zk (g (n+1)-g n))):‖∑n∈ou a b,z1 (g n)‖<=2/om (ol*d):=by
 have v:0<om (ol*d):=l1 (lY mE i) (by nlinarith[mE])
 have M:om (ol*d)<=1:=Real.sin_le_one _;by_cases P:b<=a
 ·rw[mG (by omega),nH,lz]
  positivity
 by_cases y:b=a+1
 ·subst y;rw[nu nM,kK,nH,zero_add,wk];rw[ny v];linarith
 have z:∃k:N,b=a+2+k:=⟨b-(a+2),by omega⟩
 rcases z with⟨k,rfl⟩;let c:N->R:=fun n=>g (n+1)-g n;let E:N->C:=fun n=>z1 (g n);let w:N->C:=fun n=>zA (c n)
 have j:∀n,a<=n->n<=a+k->d<=c n/\c n<=1-d:=by intro n e l;exact s n e (by omega)
 have q:∀n,a<=n->n<=a+k->0<c n/\c n<1:=by intro n e l;obtain⟨A,B⟩:=j n e l;exact⟨oZ i A,jS B (by linarith)⟩
 have D:∀n∈ou a (a+1+k),E n=w n*(E (n+1)-E n):=by
  intro n F;obtain⟨e,l⟩:=Finset.mem_Ico.mp F;obtain⟨m,o⟩:=q n e (by omega)
  have G:E (n+1)-E n=E n*(z1 (c n)-1):=by dsimp[E,c];rw[kq,mul_one,<-vg,add_sub_cancel]
  rw[G,<-mul_assoc,mul_comm (w n) (E n),mul_assoc,tb m o,mul_one]
 have H:(∑n∈ou a (a+2+k),E n)=(w (a+k)+1)*E (a+1+k)-w a*E a-∑n∈ou a (a+k),(w (n+1)-w n)*E (n+1):=by
  rw[show a+2+k=(a+1+k)+1 by omega,nu (by omega:a<=a+1+k),n1 rfl D,tg]
  ring
 rw[H]
 have Q:‖(w (a+k)+1)*E (a+1+k)-w a*E a-∑n∈ou a (a+k),(w (n+1)-w n)*E (n+1)‖<=‖w (a+k)+1‖+‖w a‖+∑n∈ou a (a+k),‖w (n+1)-w n‖:=by
  calc
   ‖(w (a+k)+1)*E (a+1+k)-w a*E a-∑n∈ou a (a+k),(w (n+1)-w n)*E (n+1)‖<=‖(w (a+k)+1)*E (a+1+k)-w a*E a‖+‖∑n∈ou a (a+k),(w (n+1)-w n)*E (n+1)‖:=lJ _ _
   _<=(‖(w (a+k)+1)*E (a+1+k)‖+‖w a*E a‖)+∑n∈ou a (a+k),‖(w (n+1)-w n)*E (n+1)‖:=by
    gcongr
    ·exact lJ _ _
    ·exact kw _ _
   _=‖w (a+k)+1‖+‖w a‖+∑n∈ou a (a+k),‖w (n+1)-w n‖:=by simp[E]
 have S:‖w (a+k)+1‖<=1/(2*om (ol*d)):=by
  obtain⟨m,o⟩:=q (a+k) (by omega) nM
  obtain⟨f,h⟩:=j (a+k) (by omega) nM
  rw[td m o];gcongr;exact wl i p f h
 have T:‖w a‖<=1/(2*om (ol*d)):=by
  obtain⟨m,o⟩:=q a nM (by omega)
  obtain⟨f,h⟩:=j a nM (by omega)
  rw[tc m o];gcongr;exact wl i p f h
 have U:(∑n∈ou a (a+k),‖w (n+1)-w n‖)<=1/om (ol*d):=by
  have J:(∑n∈ou a (a+k),‖w (n+1)-w n‖)=(∑n∈ou a (a+k),|zk (c (n+1))-zk (c n)|)/2:=by rw[Finset.sum_div];refine n1 rfl fun n _=>te _ _
  have V:(∑n∈ou a (a+k),|zk (c (n+1))-zk (c n)|)<=|zk (c (a+k))|+|zk (c a)|:=by
   rcases t with K|L
   ·have r:=ti (u:=fun n=>zk (c n)) (a:=a) (k:=k) (fun n e l=>K n e (by omega))
    rw[r];linarith[mq (zk (c (a+k))),fC (zk (c a))]
   ·have r:=tj (u:=fun n=>zk (c n)) (a:=a) (k:=k) (fun n e l=>L n e (by omega))
    rw[r];linarith[mq (zk (c a)),fC (zk (c (a+k)))]
  have W:|zk (c (a+k))|<=1/om (ol*d):=by
   obtain⟨f,h⟩:=j (a+k) (by omega) nM
   exact vj i p f h
  have X:|zk (c a)|<=1/om (ol*d):=by
   obtain⟨f,h⟩:=j a nM (by omega)
   exact vj i p f h
  rw[J];linarith
 have Y:1/(2*om (ol*d))+1/(2*om (ol*d))+1/om (ol*d)=2/om (ol*d):=by ring
 linarith
lemma wm(g:N->R)(a b:N){c:R}(d:0<c)(h:c<=1/2)(i:∀n,a<=n->n+3<=b->g (n+2)-g (n+1)<=g (n+1)-g n)(e:∀n,a<=n->n+1<b->c<=g (n+1)-g n/\g (n+1)-g n<=1-c):‖∑n∈ou a b,oq (2*↑ol*Complex.I*↑(g n))‖<=2/om (ol*c):=by
 refine tk g a b d h e (Or.inl fun n f j=>?_);obtain⟨k,l⟩:=e n f (by omega)
 obtain⟨m,o⟩:=e (n+1) (by omega) (by omega)
 exact tf ⟨oZ d m,jS o (by linarith)⟩ ⟨oZ d k,jS l (by linarith)⟩ (i n f j)
lemma wn{a:R}(b:0<a)(d:a<=1/2):2/om (ol*a)<=1/a:=by
 have e:2*a<=om (ol*a):=by
  have h:=Real.mul_le_sin (x:=ol*a) (by positivity) (by nlinarith[mE])
  have c:2/ol*(ol*a)=2*a:=by field_simp[Real.pi_pos.ne']
  rwa[c] at h
 have f:0<2*a:=by positivity
 calc
  2/om (ol*a)<=2/(2*a):=by gcongr
  _=1/a:=by field_simp[b.ne']
lemma tl(w:N->R)(z:N->C)(a b:N){B:R}(i:0<=B)(d:∀n,a<=n->0<=w n)(e:∀n,a<=n->n+1<b->w (n+1)<=w n)(f:∀m,a< m->m<=b->‖∑n∈ou a m,z n‖<=B):‖∑n∈ou a b,(w n:C)*z n‖<=w a*B:=by
 by_cases q:b<=a
 ·rw[mG (by omega),nH,lz]
  exact nl (d a nM) i
 obtain⟨k,rfl⟩:∃k:N,b=a+1+k:=⟨b-(a+1),by omega⟩
 let S:N->C:=fun j=>∑n∈ou a (a+j),z n
 have l:∀m:N,(∑n∈ou a (a+1+m),(w n:C)*z n)=(w (a+m):C)*S (m+1)+∑j∈ov m,((w (a+j)-w (a+j+1):R):C)*S (j+1):=by
  intro m;induction m with
  |zero=> simp[S]
  |succ m ih=>
   have g:a<=a+1+m:=by omega
   have o:z (a+1+m)=S (m+2)-S (m+1):=by
    dsimp[S];rw[show a+(m+2)=(a+1+m)+1 by omega,nu g]
    ring_nf
   rw[show a+1+(m+1)=(a+1+m)+1 by omega,nu g,ih,nz,o]
   push_cast;ring_nf
 have p:∀m:N,w (a+m)+(∑j∈ov m,(w (a+j)-w (a+j+1)))=w a:=by
  intro m;induction m with
  |zero=>simp
  |succ m ih=>
   rw[nz,<-ih];ring_nf
 rw[l k]
 calc
  ‖(w (a+k):C)*S (k+1)+∑j∈ov k,((w (a+j)-w (a+j+1):R):C)*S (j+1)‖<=‖(w (a+k):C)*S (k+1)‖+‖∑j∈ov k,((w (a+j)-w (a+j+1):R):C)*S (j+1)‖:=mr _ _
  _<=w (a+k)*‖S (k+1)‖+∑j∈ov k,(w (a+j)-w (a+j+1))*‖S (j+1)‖:=by
   gcongr
   ·rw[nh,n5,nb,nk (d (a+k) (by omega))]
   ·refine(kw _ _).trans (nd fun j c=>?_);have h:j<k:=Finset.mem_range.mp c;rw[nh,n5,nb,nk (sub_nonneg.mpr (e (a+j) (by omega) (by omega)))]
  _<=w (a+k)*B+∑j∈ov k,(w (a+j)-w (a+j+1))*B:=by
   gcongr with j c
   ·exact d (a+k) (by omega)
   ·exact f (a+(k+1)) (by omega) (by omega)
   ·have h:j<k:=Finset.mem_range.mp c;exact sub_nonneg.mpr (e (a+j) (by omega) (by omega))
   ·have h:j<k:=Finset.mem_range.mp c;exact f (a+(j+1)) (by omega) (by omega)
  _=(w (a+k)+∑j∈ov k,(w (a+j)-w (a+j+1)))*B:=by rw[<-kC,add_mul]
  _=w a*B:=by rw[p k]
lemma xA{n:N}(c:1<=n)(s:C):(n:C)^(-s)=(((n:R)^(-s.re):R):C)*z1 (-(s.im/(2*ol))*oi n):=by
 have a:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 rw[<-nG,l9 (Complex.ofReal_ne_zero.mpr a.ne'),<-k2 a.le,m4 a,gz,z1,<-l0];congr 1;have b:(ol:C)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_pos.ne';conv_lhs=>rw[<-Complex.re_add_im s]
 push_cast;field_simp[b];ring
lemma wo(S:Finset N)(a:R)(f:N->R):‖∑n∈S,z1 (-(a/(2*ol))*f n)‖=‖∑n∈S,z1 ((|a|/(2*ol))*f n)‖:=by
 rcases Fy 0 a with b|b
 ·rw[nk b]
  have c:(∑n∈S,z1 (-(a/(2*ol))*f n))=conj (∑n∈S,z1 ((a/(2*ol))*f n)):=by rw[map_sum];refine n1 rfl fun n _=>?_;rw[vi];congr 1;ring
  rw[c,kQ]
 ·rw[fd b];congr 1;refine n1 rfl fun n _=>?_;congr 1;ring
lemma tm{a b:N}(d:1<=a){s:C}(k:0<=s.re){B:R}(e:0<=B)(f:∀m,a< m->m<=b->‖∑n∈ou a m,z1 ((|s.im|/(2*ol))*oi n)‖<=B):‖∑n∈ou a b,(n:C)^(-s)‖<=(a:R)^(-s.re)*B:=by
 have g:(∑n∈ou a b,(n:C)^(-s))=∑n∈ou a b,(((n:R)^(-s.re):R):C)*z1 (-(s.im/(2*ol))*oi n):=by refine n1 rfl fun n c=>?_;exact xA (nc d (Finset.mem_Ico.mp c).1) s
 rw[g];refine tl (fun n=>(n:R)^(-s.re)) (fun n=>z1 (-(s.im/(2*ol))*oi n)) a b e (fun n _=>nD (n6 n) _) (fun n c _=>?_) (fun m h i=>?_)
 ·have j:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
  exact nJ j (by exact_mod_cast jT n) (by linarith)
 ·rw[wo];exact f m h i
lemma vk{x:R}(a:0<x):1/(x+1)<=oi (x+1)-oi x/\oi (x+1)-oi x<=1/x:=by
 have j:0<x+1:=by linarith
 have f:oM oi (Icc x (x+1)):=by intro y b;exact(k0 (oZ a b.1).ne').continuousWithinAt
 have g:∀y∈Ioo x (x+1),oJ oi y⁻¹ y:=by intro y b;exact lV (mb a b.1).ne'
 obtain⟨d,c,e⟩:=mh oi (fun y=>y⁻¹) (by linarith) f g
 have h:oi (x+1)-oi x=1/d:=by
  have:(x+1)-x=1:=by ring
  rw[this,i7] at e;rw[<-e,lm]
 rw[h];have i:0<d:=mb a c.1;exact⟨np i c.2.le,np a c.1.le⟩
lemma tn{n:N}(d:1<=n):oi ((n+2:N):R)-oi ((n+1:N):R)<=oi ((n+1:N):R)-oi (n:R):=by
 have b:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 have a:(0:R)<((n+1:N):R):=by exact_mod_cast (show 0<n+1 by omega)
 have c:(0:R)<((n+2:N):R):=by exact_mod_cast (show 0<n+2 by omega)
 rw[<-iJ c.ne' a.ne',<-iJ a.ne' b.ne'];refine n4 (lS c a) ?_;rw[lv a b];push_cast;nlinarith
lemma tp{T:R}(k:1<=T){a m:N}(d:(T/3)<(a:R))(l:a< m):‖∑n∈ou a m,z1 ((T/(2*ol))*oi n)‖<=(2*ol/T)*(m:R):=by
 have o:1<=a:=by
  by_contra h;have p:a=0:=by omega
  subst p;simp at d;linarith
 have q:(0:R)<(m:R):=by exact_mod_cast (show 0< m by omega)
 let b:R:=T/(2*ol*(m:R))
 have e:0<b:=by dsimp[b];positivity
 have D:(3:R)<ol:=i8
 have f:T/(2*ol*(a:R))<1/2:=by
  have i:(0:R)<(a:R):=mb (by positivity) d
  rw[gX (by positivity) (by positivity)]
  nlinarith
 have r:b<=T/(2*ol*(a:R)):=by
  have i:(0:R)<(a:R):=by exact_mod_cast (show 0<a by omega)
  have E:(a:R)<=(m:R):=by exact_mod_cast l.le
  dsimp[b];gcongr
 have j:b<=1/2:=kA (jS r f);let g:N->R:=fun n=>(T/(2*ol))*oi n
 have s:∀n,a<=n->n+3<=m->g (n+2)-g (n+1)<=g (n+1)-g n:=by
  intro n c _;dsimp[g];rw[<-kq,<-kq];refine oV ?_ (by positivity)
  exact tn (nc o c)
 have t:∀n,a<=n->n+1< m->b<=g (n+1)-g n/\g (n+1)-g n<=1-b:=by
  intro n c u;have v:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
  have w:((n+1:N):R)=(n:R)+1:=by push_cast;ring
  obtain⟨F,G⟩:=vk v
  have y:g (n+1)-g n=(T/(2*ol))*(oi ((n:R)+1)-oi (n:R)):=by dsimp[g];rw[w];ring
  rw[y];constructor
  ·have H:(n:R)+1<=(m:R):=by exact_mod_cast u.le
   calc
    b=(T/(2*ol))*(1/(m:R)):=by dsimp[b];ring
    _<=(T/(2*ol))*(1/((n:R)+1)):=by gcongr
    _<=(T/(2*ol))*(oi ((n:R)+1)-oi (n:R)):=by gcongr
  ·have J:(a:R)<=(n:R):=by exact_mod_cast c
   have i:(0:R)<(a:R):=by exact_mod_cast (show 0<a by omega)
   calc
    (T/(2*ol))*(oi ((n:R)+1)-oi (n:R))<=(T/(2*ol))*(1/(n:R)):=by gcongr
    _<=(T/(2*ol))*(1/(a:R)):=by gcongr
    _=T/(2*ol*(a:R)):=by ring
    _<=1/2:=kA f
    _<=1-b:=by linarith
 have z:=wm g a m e j s t;have A:=wn e j
 have B:1/b=(2*ol/T)*(m:R):=by dsimp[b];field_simp[k.trans_lt' mf|>.ne',Real.pi_pos.ne',q.ne']
 simpa[z1,g,B] using z.trans A
lemma tq(w:N->R)(z:N->C)(a b:N){c:R}(l:0<=c)(f:∀n,a<=n->0<=w n)(g:∀n,a<=n->n+1<b->w (n+1)<=w n)(h:∀m,a< m->m<=b->‖∑n∈ou a m,z n‖<=c*(m:R)):‖∑n∈ou a b,(w n:C)*z n‖<=c*((a:R)*w a+∑n∈ou a b,w n):=by
 by_cases v:b<=a
 ·rw[mG (by omega),nH,nH,lz,add_zero]
  exact nl l (nl (n6 a) (f a nM))
 obtain⟨k,rfl⟩:∃k:N,b=a+1+k:=⟨b-(a+1),by omega⟩
 let S:N->C:=fun j=>∑n∈ou a (a+j),z n
 have o:∀m:N,(∑n∈ou a (a+1+m),(w n:C)*z n)=(w (a+m):C)*S (m+1)+∑j∈ov m,((w (a+j)-w (a+j+1):R):C)*S (j+1):=by
  intro m;induction m with
  |zero=>simp[S]
  |succ m ih=>
   have d:a<=a+1+m:=by omega
   have p:z (a+1+m)=S (m+2)-S (m+1):=by
    dsimp[S];rw[show a+(m+2)=(a+1+m)+1 by omega,nu d]
    ring_nf
   rw[show a+1+(m+1)=(a+1+m)+1 by omega,nu d,ih,nz,p]
   push_cast;ring_nf
 have q:∀m:N,w (a+m)*((a+(m+1):N):R)+(∑j∈ov m,(w (a+j)-w (a+j+1))*((a+(j+1):N):R))=(a:R)*w a+∑n∈ou a (a+1+m),w n:=by
  intro m;induction m with
  |zero=>
   rw[fV,add_zero,show a+1+0=a+1 by omega,nu nM,kK,nH,zero_add]
   push_cast;ring_nf
  |succ m ih=>
   have d:a<=a+1+m:=by omega
   rw[nz,show a+1+(m+1)=(a+1+m)+1 by omega,nu d]
   have r:(∑k∈ou a (a+1+m),w k)=w (a+m)*((a+(m+1):N):R)+(∑j∈ov m,(w (a+j)-w (a+j+1))*((a+(j+1):N):R))-(a:R)*w a:=by linarith[ih]
   rw[r];have s:a+m+1=a+(m+1):=by omega
   have t:a+1+m=a+(m+1):=by omega
   rw[s,t];push_cast;ring
 rw[o k]
 calc
  ‖(w (a+k):C)*S (k+1)+∑j∈ov k,((w (a+j)-w (a+j+1):R):C)*S (j+1)‖<=‖(w (a+k):C)*S (k+1)‖+‖∑j∈ov k,((w (a+j)-w (a+j+1):R):C)*S (j+1)‖:=mr _ _
  _<=w (a+k)*‖S (k+1)‖+∑j∈ov k,(w (a+j)-w (a+j+1))*‖S (j+1)‖:=by
   gcongr
   ·rw[nh,n5,nb,nk (f (a+k) (by omega))]
   ·refine(kw _ _).trans (nd fun j e=>?_);have i:j<k:=Finset.mem_range.mp e;rw[nh,n5,nb,nk (sub_nonneg.mpr (g (a+j) (by omega) (by omega)))]
  _<=w (a+k)*(c*((a+(k+1):N):R))+∑j∈ov k,(w (a+j)-w (a+j+1))*(c*((a+(j+1):N):R)):=by
   gcongr with j e
   ·exact f (a+k) (by omega)
   ·exact h (a+(k+1)) (by omega) (by omega)
   ·have i:j<k:=Finset.mem_range.mp e;exact sub_nonneg.mpr (g (a+j) (by omega) (by omega))
   ·have i:j<k:=Finset.mem_range.mp e;exact h (a+(j+1)) (by omega) (by omega)
  _=c*(w (a+k)*((a+(k+1):N):R)+∑j∈ov k,(w (a+j)-w (a+j+1))*((a+(j+1):N):R)):=by
   have u:(∑j∈ov k,(w (a+j)-w (a+j+1))*(c*((a+(j+1):N):R)))=c*∑j∈ov k,(w (a+j)-w (a+j+1))*((a+(j+1):N):R):=by rw[nF];refine n1 rfl fun j _=>by ring
   rw[u];ring
  _=c*((a:R)*w a+∑n∈ou a (a+1+k),w n):=by rw[q k]
lemma tr(n:N)(q:1<=n):(n:R)^(-(3/4:R))<=4*((n:R)^(1/4:R)-((n-1:N):R)^(1/4:R)):=by
 by_cases e:n=1
 ·subst e;norm_num
 have r:2<=n:=by omega
 have a:(0:R)<((n-1:N):R):=by exact_mod_cast (show 0<n-1 by omega)
 have s:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 have t:((n-1:N):R)+1=(n:R):=by
  have:(n-1)+1=n:=by omega
  exact_mod_cast this
 have g:((n-1:N):R)<(n:R):=by linarith
 let f:R->R:=fun x=>4*x^(1/4:R)
 have h:oM f (Icc ((n-1:N):R) (n:R)):=by refine ContinuousOn.const_mul ?_ 4;exact(continuous_id.rpow_const fun _=>Or.inr (by norm_num)).continuousOn
 have i:∀x∈Ioo ((n-1:N):R) (n:R),oJ f (x^(-(3/4:R))) x:=by
  intro x j;have k:0<x:=mb a j.1;have l:=(lf (x:=x) (p:=(1/4:R)) (Or.inl k.ne')).const_mul 4;convert l using 1<;>try rfl
  ring_nf
 obtain⟨b,c,d⟩:=mh f (fun x=>x^(-(3/4:R))) g h i;have m:(n:R)-((n-1:N):R)=1:=by linarith
 rw[m,i7] at d;have o:0<b:=mb a c.1;have u:(n:R)^(-(3/4:R))<=b^(-(3/4:R)):=nJ o c.2.le (by norm_num)
 dsimp[f] at d;linarith
lemma ts(M:N):(∑n∈ot 1 M,(n:R)^(-(3/4:R)))<=4*(M:R)^(1/4:R):=by
 induction M with
 |zero=>simp
 |succ M ih=>
  rw[lc (by omega:1<=M+1)]
  have a:=tr (M+1) (by omega)
  simp only[gA] at a;linarith
lemma tt{s:C}(Q:3/4<=s.re)(l:s.re<=2)(o:16<=|s.im|):‖oD s-∑n∈ot 1 ⌊|s.im|/3⌋₊,(n:C)^(-s)‖<=30:=by
 set T:R:=|s.im|;have d:0<T:=by linarith
 have p:0<s.re:=by linarith
 have q:s≠1:=by
  intro h;have S:T=0:=by simp[T,h]
  linarith
 let c:N:=⌊T/3⌋₊;let M:N:=⌊T^2⌋₊+1
 have U:5<=c:=by dsimp[c];exact la (by norm_num;linarith)
 have r:T^2<(M:R):=by dsimp[M];push_cast;exact nP (T^2)
 have V:(M:R)<=2*T^2:=by
  dsimp[M];push_cast;have W:(⌊T^2⌋₊:R)<=T^2:=ma (by positivity)
  nlinarith
 have X:c<=M:=by
  have:(c:R)<(M:R):=by
   have Y:(c:R)<=T/3:=ma (by positivity)
   nlinarith
  exact_mod_cast this.le
 have i:1<=M:=by omega
 have a0:‖oD s-∑n∈ot 1 M,(n:C)^(-s)‖<=5:=by
  have a1:=xz i p q
  have t:T<=‖s-1‖:=by
   have u:|(s-1).im|=T:=by simp[T]
   rw[<-u];exact nx (s-1)
  have a2:‖s‖<=2*T:=by
   calc
    ‖s‖<=|s.re|+|s.im|:=l3 s
    _<=2+T:=by
     have:|s.re|<=2:=abs_le.mpr ⟨by linarith,l⟩
     linarith
    _<=2*T:=by linarith
  have a3:(0:R)<(M:R):=by exact_mod_cast (show 0<M by omega)
  have j:(1:R)<=(M:R):=by exact_mod_cast i
  have a4:(M:R)^(1-s.re)/‖s-1‖<=2:=by
   have v:(M:R)^(1-s.re)<=(M:R)^(1/4:R):=n2 j (by linarith)
   calc
    (M:R)^(1-s.re)/‖s-1‖<=(M:R)^(1/4:R)/T:=mV (by positivity) v d t
    _<=(2*T^2)^(1/4:R)/T:=by gcongr
    _<=(16*T^2)^(1/4:R)/T:=by gcongr;norm_num
    _=2*T^(1/2:R)/T:=by
     rw[ik (by norm_num) (by positivity),show(16:R)=2^(4:R) by norm_num,<-nA (by norm_num),show(4:R)*(1/4:R)=1 by norm_num,nX,<-ni T 2,<-nA d.le]
     norm_num
    _<=2*T/T:=by
     gcongr
     calc
      T^(1/2:R)<=T^(1:R):=n2 (by linarith) (by norm_num)
      _=T:=nX T
    _=2:=by field_simp[d.ne']
  have a5:‖s‖*(M:R)^(-s.re)/s.re<=3:=by
   have w:(M:R)^(-s.re)<=(T^2)^(-(3/4:R)):=by
    calc
     (M:R)^(-s.re)<=(M:R)^(-(3/4:R)):=n2 j (by linarith)
     _<=(T^2)^(-(3/4:R)):=nJ (by positivity) r.le (by norm_num)
   have y:(T^2)^(-(3/4:R))<=1/T:=by
    rw[<-ni T 2,<-nA d.le,show((2:N):R)*-(3/4:R)=-(3/2:R) by norm_num]
    calc
     T^(-(3/2:R))<=T^(-1:R):=n2 (by linarith) (by norm_num)
     _=1/T:=by rw[jK,lm]
   calc
    ‖s‖*(M:R)^(-s.re)/s.re<=(2*T)*(1/T)/(3/4:R):=by
     gcongr
     ·exact nc w y
    _=8/3:=by field_simp[d.ne'];ring
    _<=3:=by norm_num
  linarith
 have z:(∑n∈ot 1 M,(n:C)^(-s))-(∑n∈ot 1 c,(n:C)^(-s))=∑n∈ou (c+1) (M+1),(n:C)^(-s):=by
  have A:Disjoint (ot 1 c) (ou (c+1) (M+1)):=by rw[jU];intro n f B;have:=(Finset.mem_Icc.mp f).2;have:=(Finset.mem_Ico.mp B).1;omega
  have D:ot 1 c∪ou (c+1) (M+1)=ot 1 M:=by ext n;simp only[fp,nY,lg];omega
  rw[<-D,fq A];ring
 have a6:‖∑n∈ou (c+1) (M+1),(n:C)^(-s)‖<=25:=by
  let a:N:=c+1;let b:N:=M+1
  have E:T/3<(a:R):=by dsimp[a,c];push_cast;exact nP (T/3)
  have F:(a:R)<=T:=by
   dsimp[a,c];push_cast;have:(⌊T/3⌋₊:R)<=T/3:=ma (by positivity)
   linarith
  have G:(∑n∈ou a b,(n:C)^(-s))=∑n∈ou a b,(((n:R)^(-s.re):R):C)*z1 (-(s.im/(2*ol))*oi n):=by
   refine n1 rfl fun n e=>?_
   have f:1<=n:=by have:=(Finset.mem_Ico.mp e).1;omega
   exact xA f s
  rw[G]
  have H:=tq (fun n=>(n:R)^(-s.re)) (fun n=>z1 (-(s.im/(2*ol))*oi n)) a b (c:=2*ol/T) (by positivity) (fun n _=>nD (n6 n) _) (fun n e _=>by
   have J:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
   exact nJ J (by exact_mod_cast jT n) (by linarith))
   (fun m K _=>by rw[wo];exact tp (by linarith) E K)
  have k:∀n:N,1<=n->(n:R)^(-s.re)<=(n:R)^(-(3/4:R)):=by intro n e;exact n2 (by exact_mod_cast e) (by linarith)
  have a7:(a:R)*(a:R)^(-s.re)<=T^(1/2:R):=by
   have g:(0:R)<(a:R):=by exact_mod_cast (show 0<a by omega)
   calc
    (a:R)*(a:R)^(-s.re)<=(a:R)*(a:R)^(-(3/4:R)):=oV (k a (by omega)) g.le
    _=(a:R)^(1:R)*(a:R)^(-(3/4:R)):=by rw[nX]
    _=(a:R)^(1/4:R):=by rw[<-nn g];norm_num
    _<=T^(1/4:R):=m3 g.le F (by norm_num)
    _<=T^(1/2:R):=n2 (by linarith) (by norm_num)
  have a8:(∑n∈ou a b,(n:R)^(-s.re))<=8*T^(1/2:R):=by
   have L:ou a b⊆ot 1 M:=by intro n e;simp only[lg,nY,a,b] at e ⊢;omega
   calc
    (∑n∈ou a b,(n:R)^(-s.re))<=∑n∈ou a b,(n:R)^(-(3/4:R)):=nd fun n e=>k n (by have:=(Finset.mem_Ico.mp e).1;omega)
    _<=∑n∈ot 1 M,(n:R)^(-(3/4:R)):=nj L fun _ _ _=>by positivity
    _<=4*(M:R)^(1/4:R):=ts M
    _<=4*(16*T^2)^(1/4:R):=by gcongr;linarith
    _=8*T^(1/2:R):=by
     rw[ik (by norm_num) (by positivity),show(16:R)=2^(4:R) by norm_num,<-nA (by norm_num),show(4:R)*(1/4:R)=1 by norm_num,nX,<-ni T 2,<-nA d.le]
     ring_nf
  have a9:2*ol<=8:=by linarith[fN]
  have aa:T^(1/2:R)/T<=1/4:=by
   have ab:(4:R)<=T^(1/2:R):=by
    calc
     (4:R)=(16:R)^(1/2:R):=by
      rw[show(16:R)=4^(2:R) by norm_num,<-nA (by norm_num)]
      norm_num
     _<=T^(1/2:R):=m3 (by norm_num) o (by norm_num)
   have ac:T^(1/2:R)*T^(1/2:R)=T:=by rw[<-nn d];norm_num
   rw[lv d (by norm_num)]
   nlinarith
  calc
   ‖∑n∈ou a b,(((n:R)^(-s.re):R):C)*z1 (-(s.im/(2*ol))*oi n)‖<=(2*ol/T)*((a:R)*(a:R)^(-s.re)+∑n∈ou a b,(n:R)^(-s.re)):=H
   _<=(8/T)*(T^(1/2:R)+8*T^(1/2:R)):=by gcongr
   _=72*(T^(1/2:R)/T):=by ring
   _<=72*(1/4:R):=by gcongr
   _<=25:=by norm_num
 have P:oD s-(∑n∈ot 1 c,(n:C)^(-s))=(oD s-∑n∈ot 1 M,(n:C)^(-s))+((∑n∈ot 1 M,(n:C)^(-s))-∑n∈ot 1 c,(n:C)^(-s)):=by ring
 rw[P,z];exact(mr _ _).trans (by linarith)
lemma vl{a:Type*}(S:Finset a)(x:a->R):(∑i∈S,x i)^2<=(S.card:R)*∑i∈S,(x i)^2:=by
 have d:0<=∑i∈S,∑j∈S,(x i-x j)^2:=nS fun _ _=>nS fun _ _=>mc _
 have e:(∑i∈S,∑j∈S,(x i-x j)^2)=2*((S.card:R)*∑i∈S,(x i)^2-(∑i∈S,x i)^2):=by
  have b:∀i∈S,(∑j∈S,(x i-x j)^2)=(S.card:R)*(x i)^2-2*x i*(∑j∈S,x j)+∑j∈S,(x j)^2:=by
   intro i _;have:(∑j∈S,(x i-x j)^2)=∑j∈S,((x i)^2-2*x i*x j+(x j)^2):=n1 rfl fun j _=>by ring
   rw[this,mM,iK,lo,mm,<-nF]
  rw[n1 rfl b,mM,iK,<-nF,lo,mm]
  have c:(∑x_1∈S,2*x x_1*∑j∈S,x j)=2*(∑i∈S,x i)^2:=by simp_rw[mul_assoc];rw[<-nF,<-kC];ring
  rw[c];ring
 linarith
lemma tu(v:N->C)(H:N):‖∑h∈ov H,v h‖^2=(∑h∈ov H,‖v h‖^2)+2*∑a∈ov H,∑b∈ov a,(v a*conj (v b)).re:=by
 induction H with
 |zero=>simp
 |succ H ih=>
  rw[nz,nz,nz]
  have c:∀z w:C,‖z+w‖^2=‖z‖^2+‖w‖^2+2*(w*conj z).re:=by intro z w;simp only[jy,mX,jO,gg,gy,conj_re,conj_im];ring
  rw[c (∑h∈ov H,v h) (v H),ih];have d:(v H*conj (∑h∈ov H,v h)).re=∑h∈ov H,(v H*conj (v h)).re:=by rw[map_sum,nF,gB]
  rw[d];ring
lemma tv{α:Type*}[AddCommMonoid α](c:N->N->α)(H:N):(∑b∈ov H,∑a∈ov b,c b a)=∑a∈ov H,∑b∈ou (a+1) H,c b a:=by
 induction H with
 |zero=>simp
 |succ H ih=>
  rw[nz,ih,nz];simp only[mG (by omega:¬(H+1<H+1)),nH,add_zero]
  rw[<-mM];refine n1 rfl fun a d=>?_;have e:a<H:=Finset.mem_range.mp d;rw[nu (by omega:a+1<=H)]
lemma vm(f:N->R)(a b:N){i H:N}(P:b-a<=i)(ad:1<=H)(Q:H<=i):‖∑n∈ou a b,z1 (f n)‖^2<=2*(i:R)^2/(H:R)+(4*(i:R)/(H:R))*∑h∈ou 1 H,‖∑n∈ou a (b-h),z1 (f (n+h)-f n)‖:=by
 have A:(0:R)<(H:R):=by exact_mod_cast (show 0<H by omega)
 by_cases ae:b<=a
 ·rw[mG (by omega),nH,lz,sq,zero_mul]
  refine fD (by positivity) (nl (by positivity) ?_)
  exact nS fun _ _=>oY _
 have af:a<b:=by omega
 set c:N:=b-a;have B:c<=i:=P;have ag:b=a+c:=by omega
 let u:N->C:=fun r=>if H<=r/\r<H+c then z1 (f (a+(r-H))) else 0
 have T:∀h∈ov H,(∑k∈ov (c+H),u (k+h))=∑n∈ou a b,z1 (f n):=by
  intro h q;have U:h<H:=Finset.mem_range.mp q
  have m:(∑k∈ov (c+H),u (k+h))=∑k∈ou (0+(H-h)) (c+(H-h)),u (k+h):=by
   symm;refine iL ?_ ?_
   ·intro k l;simp only[lg,l4] at l ⊢;omega
   ·intro k l o;simp only[l4,lg] at l o;dsimp[u];split_ifs with v
    ·omega
    ·rfl
  rw[m,<-kj (fun k=>u (k+h)) 0 c (H-h)]
  have w:(∑j∈ou 0 c,u (j+(H-h)+h))=∑j∈ou 0 c,z1 (f (a+j)):=by
   refine n1 rfl fun j p=>?_;have D:j<c:=(Finset.mem_Ico.mp p).2;dsimp[u];split_ifs with v
   ·congr 2;omega
   ·omega
  have y:ou a b=ou (0+a) (c+a):=by congr 1<;>omega
  rw[w,y,<-kj (fun n=>z1 (f n)) 0 c a];refine n1 rfl fun j _=>by simp[ki]
 have V:(H:R)*‖∑n∈ou a b,z1 (f n)‖<=∑k∈ov (c+H),‖∑h∈ov H,u (k+h)‖:=by
  have W:((H:C)*∑n∈ou a b,z1 (f n))=∑k∈ov (c+H),∑h∈ov H,u (k+h):=by rw[kL,n1 rfl T,lo,kd,mm]
  have E:=congrArg norm W;rw[nh,g7] at E;rw[E];exact kw _ _
 have X:(H:R)^2*‖∑n∈ou a b,z1 (f n)‖^2<=((c+H:N):R)*∑k∈ov (c+H),‖∑h∈ov H,u (k+h)‖^2:=by
  have Y:((H:R)*‖∑n∈ou a b,z1 (f n)‖)^2<=(∑k∈ov (c+H),‖∑h∈ov H,u (k+h)‖)^2:=oX (by positivity) V 2
  have F:=vl (ov (c+H)) (fun k=>‖∑h∈ov H,u (k+h)‖);rw[kd] at F;nlinarith
 have a0:∀h∈ov H,(∑k∈ov (c+H),‖u (k+h)‖^2)=(c:R):=by
  intro h q;have U:h<H:=Finset.mem_range.mp q
  have m:(∑k∈ov (c+H),‖u (k+h)‖^2)=∑k∈ou (0+(H-h)) (c+(H-h)),‖u (k+h)‖^2:=by
   symm
   refine iL (fun k l=>by
    simp only[lg,l4] at l ⊢;omega)
    (fun k l o=>by
     simp only[l4,lg] at l o;dsimp[u];split_ifs with v
     ·omega
     ·simp)
  rw[m,<-kj (fun k=>‖u (k+h)‖^2) 0 c (H-h)]
  have a1:(∑j∈ou 0 c,‖u (j+(H-h)+h)‖^2)=∑_j∈ou 0 c,(1:R):=by
   refine n1 rfl fun j p=>?_;have D:j<c:=(Finset.mem_Ico.mp p).2;dsimp[u];split_ifs with v
   ·rw[wk,Ga]
   ·omega
  rw[a1];simp
 have a2:∀g e:N,e<g->g<H->(∑k∈ov (c+H),u (k+g)*conj (u (k+e)))=∑n∈ou a (b-(g-e)),z1 (f (n+(g-e))-f n):=by
  intro g e ah G;set d:N:=g-e;by_cases ai:c<=d
  ·have a3:ou a (b-d)=∅:=mG (by omega)
   rw[a3,nH];refine Finset.sum_eq_zero fun k _=>?_;dsimp[u];split_ifs with J K
   ·omega
   ·simp
   ·simp
   ·simp
  ·have m:(∑k∈ov (c+H),u (k+g)*conj (u (k+e)))=∑k∈ou (0+(H-e)) ((c-d)+(H-e)),u (k+g)*conj (u (k+e)):=by
    symm
    refine iL (fun k l=>by
     simp only[lg,l4] at l ⊢;omega)
     (fun k l o=>by
      simp only[l4,lg] at l o;dsimp[u];split_ifs with J K
      ·omega
      ·simp
      ·simp
      ·simp)
   rw[m,<-kj (fun k=>u (k+g)*conj (u (k+e))) 0 (c-d) (H-e)]
   have w:(∑j∈ou 0 (c-d),u (j+(H-e)+g)*conj (u (j+(H-e)+e)))=∑j∈ou 0 (c-d),z1 (f (a+j+d)-f (a+j)):=by
    refine n1 rfl fun j p=>?_;have D:j<c-d:=(Finset.mem_Ico.mp p).2;dsimp[u];split_ifs with J K
    ·rw[<-vh];congr 2
     ·congr 1;omega
     ·congr 1;omega
    ·omega
    ·omega
    ·omega
   have y:ou a (b-d)=ou (0+a) ((c-d)+a):=by congr 1<;>omega
   rw[w,y,<-kj (fun n=>z1 (f (n+d)-f n)) 0 (c-d) a];refine n1 rfl fun j _=>by simp[ki,FN]
 have a4:(∑k∈ov (c+H),‖∑h∈ov H,u (k+h)‖^2)<=(H:R)*(i:R)+2*(H:R)*∑d∈ou 1 H,‖∑n∈ou a (b-d),z1 (f (n+d)-f n)‖:=by
  simp_rw[tu (fun h=>u (_+h)) H];rw[mM,kL (s:=ov (c+H)) (t:=ov H)]
  have aj:(∑h∈ov H,∑k∈ov (c+H),‖u (k+h)‖^2)<=(H:R)*(i:R):=by rw[n1 rfl a0,lo,kd,mm];exact oV (by exact_mod_cast B) (n6 H)
  have ak:(∑k∈ov (c+H),2*∑g∈ov H,∑e∈ov g,(u (k+g)*conj (u (k+e))).re)<=2*(H:R)*∑d∈ou 1 H,‖∑n∈ou a (b-d),z1 (f (n+d)-f n)‖:=by
   rw[<-nF,kL]
   have a5:(∑g∈ov H,∑k∈ov (c+H),∑e∈ov g,(u (k+g)*conj (u (k+e))).re)=∑g∈ov H,∑e∈ov g,(∑k∈ov (c+H),u (k+g)*conj (u (k+e))).re:=by refine n1 rfl fun g _=>?_;rw[kL];refine n1 rfl fun e _=>(gB _ _).symm
   rw[a5];let S:N->R:=fun d=>‖∑n∈ou a (b-d),z1 (f (n+d)-f n)‖
   have L:(∑g∈ov H,∑e∈ov g,(∑k∈ov (c+H),u (k+g)*conj (u (k+e))).re)<=∑g∈ov H,∑e∈ov g,S (g-e):=by refine nd fun g G=>nd fun e z=>?_;rw[a2 g e (Finset.mem_range.mp z) (Finset.mem_range.mp G)];exact ji _
   have a6:=tv (fun g e=>S (g-e)) H
   have a7:(∑e∈ov H,∑g∈ou (e+1) H,S (g-e))<=(H:R)*∑d∈ou 1 H,S d:=by
    calc
     (∑e∈ov H,∑g∈ou (e+1) H,S (g-e))<=∑_h₂∈ov H,∑d∈ou 1 H,S d:=by
      refine nd fun e z=>?_;have al:e<H:=Finset.mem_range.mp z
      have a8:(∑g∈ou (e+1) H,S (g-e))=∑d∈ou 1 (H-e),S d:=by
       have a9:ou (e+1) H=ou (1+e) ((H-e)+e):=by congr 1<;>omega
       rw[a9,<-kj (fun g=>S (g-e)) 1 (H-e) e];refine n1 rfl fun d _=>by congr 1;omega
      rw[a8];refine nj ?_ (fun _ _ _=>oY _);intro d aa;simp only[lg] at aa ⊢;omega
     _=(H:R)*∑d∈ou 1 H,S d:=by rw[lo,kd,mm]
   rw[a6] at L;rw[mul_assoc];exact oV (L.trans a7) ms
  linarith
 have ab:((c+H:N):R)<=2*(i:R):=by
  push_cast;have Y:(c:R)<=(i:R):=by exact_mod_cast B
  have F:(H:R)<=(i:R):=by exact_mod_cast Q
  linarith
 have M:(H:R)^2*‖∑n∈ou a b,z1 (f n)‖^2<=(2*(i:R))*((H:R)*(i:R)+2*(H:R)*∑h∈ou 1 H,‖∑n∈ou a (b-h),z1 (f (n+h)-f n)‖):=by
  have ac:0<=∑k∈ov (c+H),‖∑h∈ov H,u (k+h)‖^2:=nS fun _ _=>mc _
  calc
   (H:R)^2*‖∑n∈ou a b,z1 (f n)‖^2<=((c+H:N):R)*∑k∈ov (c+H),‖∑h∈ov H,u (k+h)‖^2:=X
   _<=(2*(i:R))*((H:R)*(i:R)+2*(H:R)*∑h∈ou 1 H,‖∑n∈ou a (b-h),z1 (f (n+h)-f n)‖):=n3 ab a4 ac (by positivity)
 rw[<-F2 (sq_pos_of_pos A)] at M;refine M.trans_eq ?_;field_simp[A.ne'];ring
def zz(f:N->R):List N->N->R
|[],n=>f n
|h::a,n=>zz f a (n+h)-zz f a n
def z3(H:N):N->(List N->R)->R
|0,Φ=>Φ []
|m+1,Φ=>z3 H m (fun a=>∑h∈ou 1 H,Φ (h::a))
lemma vn(H m:N){a:List N->R}(b:∀c,0<=a c):0<=z3 H m a:=by
 induction m generalizing a with
 |zero=>exact b []
 |succ m ih=> exact ih fun c=>nS fun _ _=>b _
lemma wp(H m:N){b c:List N->R}(h:∀a,a.length=m->(∀x∈a,1<=x/\x<H)->b a<=c a):z3 H m b<=z3 H m c:=by
 induction m generalizing b c with
 |zero=>exact h [] rfl (by simp)
 |succ m ih=>
  refine ih fun a d e=>nd fun x f=>?_;refine h (x::a) (by simp[d]) ?_
  intro y g;rcases List.mem_cons.mp g with rfl|i
  ·exact Finset.mem_Ico.mp f
  ·exact e y i
lemma tw(H m:N)(a b:List N->R):z3 H m (fun c=>a c+b c)=z3 H m a+z3 H m b:=by
 induction m generalizing a b with
 |zero=>rfl
 |succ m ih=>
  simp only[z3,mM];exact ih _ _
lemma x5(H m:N)(c:R)(a:List N->R):z3 H m (fun b=>c*a b)=c*z3 H m a:=by
 induction m generalizing a with
 |zero=>rfl
 |succ m ih=>
  simp only[z3,<-nF];exact ih _
lemma tx(H m:N){c:R}(a:0<=c):z3 H m (fun _=>c)<=(H:R)^m*c:=by
 induction m with
 |zero=>simp[z3]
 |succ m ih=>
  have b:((ou 1 H).card:R)<=(H:R):=by rw[Nat.card_Ico];exact_mod_cast Fm H 1
  calc
   z3 H (m+1) (fun _=>c)=z3 H m (fun _=>((ou 1 H).card:R)*c):=by simp[z3,lo,mm]
   _=((ou 1 H).card:R)*z3 H m (fun _=>c):=x5 H m _ _
   _<=(H:R)*((H:R)^m*c):=n3 b ih (vn H m fun _=>a) (n6 H)
   _=(H:R)^(m+1)*c:=by ring
lemma ty(H m:N)(b:List N->R):(z3 H m b)^2<=(H:R)^m*z3 H m (fun a=>(b a)^2):=by
 induction m generalizing b with
 |zero=>simp[z3]
 |succ m ih=>
  have c:((ou 1 H).card:R)<=(H:R):=by rw[Nat.card_Ico];exact_mod_cast Fm H 1
  calc
   (z3 H (m+1) b)^2<=(H:R)^m*z3 H m (fun a=>(∑h∈ou 1 H,b (h::a))^2):=ih _
   _<=(H:R)^m*z3 H m (fun a=>(H:R)*∑h∈ou 1 H,(b (h::a))^2):=by
    refine oV (wp H m fun a _ _=>?_) (by positivity)
    exact(vl _ _).trans (oW c (nS fun _ _=>mc _))
   _=(H:R)^(m+1)*z3 H (m+1) (fun a=>(b a)^2):=by rw[x5];simp only[z3];ring
lemma tz(H m:N):z3 H m (fun a=>(a.map (fun h:N=>1/(h:R))).prod)=(∑h∈ou 1 H,(1/(h:R)))^m:=by
 induction m with
 |zero=>simp[z3]
 |succ m ih=>
  have b:(fun a:List N=>∑h∈ou 1 H,((h::a).map (fun x:N=>1/(x:R))).prod)=(fun a:List N=>(∑h∈ou 1 H,(1/(h:R)))*(a.map (fun x:N=>1/(x:R))).prod):=by ext a;simp only[mv,kD,<-kC]
  change z3 H m (fun a=>∑h∈ou 1 H,((h::a).map (fun x:N=>1/(x:R))).prod)=_;rw[b,x5,ih,gw]
def zD:N->R
|0=>1
|m+1=>8*(zD m)^2
lemma tA(m:N):0<zD m:=by
 induction m with
 |zero=>norm_num[zD]
 |succ m ih=>simp[zD];positivity
lemma tB(m:N):zD m=(8:R)^(2^m-1):=by
 induction m with
 |zero=>norm_num[zD]
 |succ m ih=>
  have b:1<=2^m:=gC
  have a:(2^m-1)*2+1=2^(m+1)-1:=by
   have:2^(m+1)=2^m*2:=by ring
   omega
  rw[zD,ih,<-fE,<-gw,a]
lemma tC(m:N):zD m<=(8:R)^(2^m):=by rw[tB];exact me (by norm_num) (Fm (2^m) 1)
lemma tD(f:N->R)(a b:N){c H:N}(r:b-a<=c)(g:1<=H)(o:H<=c){m:N}(s:1<=m):‖∑n∈ou a b,z1 (f n)‖^(2^m)<=zD m*((c:R)^(2^m)/(H:R)+((c:R)^(2^m-1)/(H:R)^m)*z3 H m (fun d=>
 ‖∑n∈ou a (b-d.sum),z1 (zz f d n)‖)):=by
 have p:(0:R)<(H:R):=by exact_mod_cast (show 0<H by omega)
 have G:(1:R)<=(H:R):=by exact_mod_cast g
 obtain⟨k,rfl⟩:∃k:N,m=k+1:=⟨m-1,by omega⟩
 clear s
 induction k with
 |zero=>
  have i:=vm f a b r g o
  have t:(∑h∈ou 1 H,‖∑n∈ou a (b-(h::[]).sum),z1 (zz f [h] n)‖)=∑h∈ou 1 H,‖∑n∈ou a (b-h),z1 (f (n+h)-f n)‖:=by refine n1 rfl fun h _=>?_;simp[zz]
  simp only[zero_add,gt,zD,Ga,mul_one,z3];rw[t];norm_num;have J:0<=∑h∈ou 1 H,‖∑n∈ou a (b-h),z1 (f (n+h)-f n)‖:=nS fun _ _=>oY _;have l:0<=(c:R)^2/(H:R):=by positivity
  have q:0<=((c:R)/(H:R))*∑h∈ou 1 H,‖∑n∈ou a (b-h),z1 (f (n+h)-f n)‖:=by positivity
  simp only[mw] at i ⊢;linarith
 |succ k ih=>
  set j:N:=k+1
  have K:2<=2^j:=by
   have:2^1<=2^j:=F3 (by omega) (by omega:1<=j)
   simpa using this
  let e:List N->R:=fun d=>
   ‖∑n∈ou a (b-d.sum),z1 (zz f d n)‖
  let X:R:=(c:R)^(2^j)/(H:R);let Y:R:=((c:R)^(2^j-1)/(H:R)^j)*z3 H j e;have L:0<=X:=by dsimp[X];positivity
  have M:0<=Y:=by dsimp[Y];exact nl (by positivity) (vn H j fun _=>oY _)
  have u:‖∑n∈ou a b,z1 (f n)‖^(2^(j+1))<=(zD j)^2*(2*X^2+2*Y^2):=by
   have v:2^(j+1)=(2^j)*2:=by ring
   rw[v,fE];have l:(‖∑n∈ou a b,z1 (f n)‖^(2^j))^2<=(zD j*(X+Y))^2:=oX (by positivity) ih 2
   have q:(X+Y)^2<=2*X^2+2*Y^2:=by nlinarith[mc (X-Y)]
   have w:(zD j*(X+Y))^2=(zD j)^2*(X+Y)^2:=by ring
   rw[w] at l;exact l.trans (oV q (mc _))
  have P:2*X^2<=2*((c:R)^(2^(j+1))/(H:R)):=by
   dsimp[X];have y:((c:R)^(2^j))^2=(c:R)^(2^(j+1)):=by rw[<-fE,show(2^j)*2=2^(j+1) by ring]
   have Q:(H:R)<=(H:R)^2:=by nlinarith
   calc
    2*((c:R)^(2^j)/(H:R))^2=2*((c:R)^(2^(j+1))/(H:R)^2):=by rw[Fz,y]
    _<=2*((c:R)^(2^(j+1))/(H:R)):=by gcongr
  have S:2*Y^2<=4*((c:R)^(2^(j+1))/(H:R))+8*(((c:R)^(2^(j+1)-1)/(H:R)^(j+1))*z3 H (j+1) e):=by
   have T:=ty H j e
   have z:∀d:List N,(e d)^2<=2*(c:R)^2/(H:R)+(4*(c:R)/(H:R))*∑h∈ou 1 H,e (h::d):=by
    intro d;have i:=vm (zz f d) a (b-d.sum) (by omega:(b-d.sum)-a<=c) g o
    have A:(∑h∈ou 1 H,‖∑n∈ou a ((b-d.sum)-h),z1 (zz f d (n+h)-zz f d n)‖)=∑h∈ou 1 H,e (h::d):=by refine n1 rfl fun h _=>?_;dsimp[e,zz];rw[Nat.sub_sub,ki d.sum h]
    rwa[A] at i
   have U:z3 H j (fun d=>(e d)^2)<=(H:R)^j*(2*(c:R)^2/(H:R))+(4*(c:R)/(H:R))*z3 H (j+1) e:=by
    calc
     z3 H j (fun d=>(e d)^2)<=z3 H j (fun d=>
      2*(c:R)^2/(H:R)+(4*(c:R)/(H:R))*∑h∈ou 1 H,e (h::d)):=
      wp H j fun d _ _=>z d
     _=z3 H j (fun _=>2*(c:R)^2/(H:R))+(4*(c:R)/(H:R))*z3 H (j+1) e:=by rw[tw,x5];rfl
     _<=(H:R)^j*(2*(c:R)^2/(H:R))+(4*(c:R)/(H:R))*z3 H (j+1) e:=by gcongr;exact tx H j (by positivity)
   have B:(2^j-1)*2+2=2^(j+1):=by
    have:2^(j+1)=2^j*2:=by ring
    omega
   have D:(2^j-1)*2+1=2^(j+1)-1:=by
    have:2^(j+1)=2^j*2:=by ring
    omega
   calc
    2*Y^2=2*((c:R)^(2^j-1))^2/((H:R)^j)^2*(z3 H j e)^2:=by dsimp[Y];ring
    _<=2*((c:R)^(2^j-1))^2/((H:R)^j)^2*((H:R)^j*z3 H j (fun d=>(e d)^2)):=by gcongr
    _=(2*(c:R)^((2^j-1)*2)/(H:R)^j)*z3 H j (fun d=>(e d)^2):=by rw[<-fE];field_simp[p.ne']
    _<=(2*(c:R)^((2^j-1)*2)/(H:R)^j)*((H:R)^j*(2*(c:R)^2/(H:R))+(4*(c:R)/(H:R))*z3 H (j+1) e):=by gcongr
    _=4*(((c:R)^((2^j-1)*2)*(c:R)^2)/(H:R))+8*((((c:R)^((2^j-1)*2)*(c:R))/((H:R)^j*(H:R)))*z3 H (j+1) e):=by field_simp[p.ne'];ring
    _=4*((c:R)^(2^(j+1))/(H:R))+8*(((c:R)^(2^(j+1)-1)/(H:R)^(j+1))*z3 H (j+1) e):=by rw[<-fF,B,<-pow_succ,D,<-pow_succ]
  have E:2*X^2+2*Y^2<=8*((c:R)^(2^(j+1))/(H:R)+((c:R)^(2^(j+1)-1)/(H:R)^(j+1))*z3 H (j+1) e):=by
   have V:0<=(c:R)^(2^(j+1))/(H:R):=by positivity
   linarith
  have F:zD (j+1)=8*(zD j)^2:=rfl
  calc
   ‖∑n∈ou a b,z1 (f n)‖^(2^(j+1))<=(zD j)^2*(2*X^2+2*Y^2):=u
   _<=(zD j)^2*(8*((c:R)^(2^(j+1))/(H:R)+((c:R)^(2^(j+1)-1)/(H:R)^(j+1))*z3 H (j+1) e)):=oV E (mc _)
   _=zD (j+1)*((c:R)^(2^(j+1))/(H:R)+((c:R)^(2^(j+1)-1)/(H:R)^(j+1))*z3 H (j+1) e):=by rw[F];ring
def z6(k:N):List N->R->R
|[],x=>((ox (k-1):N):R)/x^k
|h::a,x=>z6 k a x-z6 k a (x+(h:R))
lemma vo(k:N)(c:1<=k)(a:List N){x:R}(b:0<x):oJ (z6 k a) (-z6 (k+1) a x) x:=by
 induction a generalizing k x with
 |nil=>
  dsimp[z6];have e:oJ (fun t:R=>t^k) ((k:R)*x^(k-1)) x:=gD k x;have d:x^k≠0:=mR k b.ne';have f:=(i9 x ((ox (k-1):N):R)).div e d;convert f using 1<;>try rfl
  simp only[zero_mul,zero_sub]
  have g:(ox k:R)=((ox (k-1):N):R)*(k:R):=by
   cases k with
   |zero=>omega
   |succ r=>
    simp[iw];ring
  have i:(x^k)^2=x^(k+1)*x^(k-1):=by rw[<-fE,<-fF];congr 1;omega
  have j:x^(k-1)≠0:=mR (k-1) b.ne';rw[g,i];field_simp[d,j]
 |cons h a ih=>
  have l:0<x+(h:R):=by linarith[n6 (α:=R) h]
  have m:=ih k c b;have o:oJ (fun t:R=>z6 k a (t+(h:R))) (-z6 (k+1) a (x+(h:R))) x:=ib x (h:R) (ih k c l);have s:oJ (fun t:R=>z6 k a t-z6 k a (t+(h:R))) (-z6 (k+1) a x-(-z6 (k+1) a (x+(h:R)))) x:=m.fun_sub o;have p:z6 k (h::a)=fun t:R=>z6 k a t-z6 k a (t+(h:R)):=rfl;have q:-z6 (k+1) (h::a) x=-z6 (k+1) a x-(-z6 (k+1) a (x+(h:R))):=by dsimp[z6];ring
  rwa[p,q]
lemma yN(a:List N):0<=(a.map (fun y:N=>(y:R))).prod:=List.prod_nonneg (by intro r b;rcases List.mem_map.mp b with⟨y,_,rfl⟩;exact n6 y)
lemma vp(k:N)(f:1<=k)(a:List N)(g:∀h∈a,1<=h){x:R}(d:0<x):(a.map (fun h:N=>(h:R))).prod*((ox (k+a.length-1):N):R)/(x+(a.sum:R))^(k+a.length)<=z6 k a x/\z6 k a x<=(a.map (fun h:N=>(h:R))).prod*((ox (k+a.length-1):N):R)/x^(k+a.length):=by
 induction a generalizing k x with
 |nil=> simp[z6]
 |cons h a ih=>
  have w:1<=h:=g h (md);have m:(0:R)<(h:R):=by exact_mod_cast (show 0<h by omega)
  have o:∀y∈a,1<=y:=fun y c=>g y (nQ h c);have p:x<x+(h:R):=by linarith
  have q:oM (z6 k a) (Icc x (x+(h:R))):=by intro y c;exact(vo k f a (oZ d c.1)).continuousAt.continuousWithinAt
  have r:∀y∈Ioo x (x+(h:R)),oJ (z6 k a) (-z6 (k+1) a y) y:=by intro y c;exact vo k f a (mb d c.1)
  obtain⟨b,e,s⟩:=mh (z6 k a) (fun y=>-z6 (k+1) a y) p q r
  have t:z6 k (h::a) x=(h:R)*z6 (k+1) a b:=by
   dsimp[z6];have u:(x+(h:R))-x=(h:R):=by ring
   rw[u,Ge m.ne'] at s;linarith
  have v:0<b:=mb d e.1;obtain⟨z,A⟩:=ih (k+1) (by omega) o v
  rw[t]
  have i:k+(h::a).length=k+1+a.length:=by simp[k3];omega
  have j:k+(h::a).length-1=k+1+a.length-1:=by omega
  have l:((h::a).map (fun y:N=>(y:R))).prod=(h:R)*(a.map (fun y:N=>(y:R))).prod:=by simp
  have B:b+(a.sum:R)<=x+((h::a).sum:R):=by simp only[lC,mz];linarith[e.2]
  have D:0<b+(a.sum:R):=by linarith[n6 (α:=R) a.sum]
  have E:0<=(a.map (fun y:N=>(y:R))).prod*((ox (k+1+a.length-1):N):R):=nl (yN a) (n6 _);constructor
  ·calc
    ((h::a).map (fun y:N=>(y:R))).prod*((ox (k+(h::a).length-1):N):R)/(x+((h::a).sum:R))^(k+(h::a).length)=(h:R)*((a.map (fun y:N=>(y:R))).prod*((ox (k+1+a.length-1):N):R)/(x+((h::a).sum:R))^(k+1+a.length)):=by rw[l,j,i];ring
    _<=(h:R)*((a.map (fun y:N=>(y:R))).prod*((ox (k+1+a.length-1):N):R)/(b+(a.sum:R))^(k+1+a.length)):=by gcongr
    _<=(h:R)*z6 (k+1) a b:=by gcongr
  ·calc
    (h:R)*z6 (k+1) a b<=(h:R)*((a.map (fun y:N=>(y:R))).prod*((ox (k+1+a.length-1):N):R)/b^(k+1+a.length)):=by gcongr
    _<=(h:R)*((a.map (fun y:N=>(y:R))).prod*((ox (k+1+a.length-1):N):R)/x^(k+1+a.length)):=by gcongr;exact e.1.le
    _=((h::a).map (fun y:N=>(y:R))).prod*((ox (k+(h::a).length-1):N):R)/x^(k+(h::a).length):=by rw[l,j,i];ring
def zf:List N->R->R
|[],x=>oi x
|h::a,x=>zf a (x+(h:R))-zf a x
lemma tE(a:List N)(n:N):zf a (n:R)=zz (fun m:N=>oi (m:R)) a n:=by
 induction a generalizing n with
 |nil=>rfl
 |cons h a ih=> simp only[zf,zz,<-ih,mz]
lemma xB(a:List N){x:R}(b:0<x):oJ (fun t:R=>(-1:R)^a.length*zf a t) (z6 1 a x) x:=by
 induction a generalizing x with
 |nil=>
  simp only[List.length_nil,g8,one_mul,zf,z6,Nat.sub_self,Nat.factorial_zero,l8,gt,lm];exact lV b.ne'
 |cons h a ih=>
  have c:0<x+(h:R):=by linarith[n6 (α:=R) h]
  have d:oJ (fun t:R=>(-1:R)^a.length*zf a (t+(h:R))) (z6 1 a (x+(h:R))) x:=ib x (h:R) (ih c);have e:=ih b
  have f:(fun t:R=>(-1:R)^(h::a).length*zf (h::a) t)=(fun t:R=>(-1:R)^a.length*zf a t-(-1:R)^a.length*zf a (t+(h:R))):=by ext t;simp only[k3,pow_succ,zf];ring
  rw[f];have g:z6 1 (h::a) x=z6 1 a x-z6 1 a (x+(h:R)):=rfl;rw[g];exact e.fun_sub d
lemma tF(a:List N)(l:∀h∈a,1<=h){x:R}(b:0<x):let m:=a.length;(a.map (fun h:N=>(h:R))).prod*((ox m:N):R)/(x+1+(a.sum:R))^(m+1)<=(-1:R)^m*(zf a (x+1)-zf a x)/\(-1:R)^m*(zf a (x+1)-zf a x)<=(a.map (fun h:N=>(h:R))).prod*((ox m:N):R)/x^(m+1):=by
 intro m;let F:R->R:=fun t=>(-1:R)^a.length*zf a t;have o:x<x+1:=by linarith
 have p:oM F (Icc x (x+1)):=by intro y d;exact(xB a (oZ b d.1)).continuousAt.continuousWithinAt
 have q:∀y∈Ioo x (x+1),oJ F (z6 1 a y) y:=by intro y d;exact xB a (mb b d.1)
 obtain⟨c,e,f⟩:=mh F (z6 1 a) o p q
 have r:(-1:R)^m*(zf a (x+1)-zf a x)=z6 1 a c:=by
  have s:(x+1)-x=1:=by ring
  rw[s,i7] at f;dsimp[F,m] at f ⊢;linarith
 rw[r];have u:0<c:=mb b e.1;obtain⟨g,i⟩:=vp 1 nM a l u;have v:1+a.length-1=m:=by dsimp[m];omega
 have w:1+a.length=m+1:=by dsimp[m];omega
 rw[v,w] at g i;have j:0<c+(a.sum:R):=by linarith[n6 (α:=R) a.sum]
 have z:c+(a.sum:R)<=x+1+(a.sum:R):=by linarith[e.2]
 have k:0<=(a.map (fun h:N=>(h:R))).prod*((ox m:N):R):=nl (yN a) (n6 _);constructor
 ·exact nc (ng k (Gb j _) (oX j.le z _)) g
 ·exact nc i (ng k (Gb b _) (oX b.le e.1.le _))
lemma tG(a:List N)(d:∀h∈a,1<=h):AntitoneOn (fun x:R=>(-1:R)^a.length*(zf a (x+1)-zf a x)) (Ioi (0:R)):=by
 let G:R->R:=fun x=>(-1:R)^a.length*(zf a (x+1)-zf a x)
 have c:∀x∈Ioi (0:R),oJ G (-z6 1 (1::a) x) x:=by
  intro x (b:0<x);have e:0<x+1:=by linarith
  have f:oJ (fun t:R=>(-1:R)^a.length*zf a (t+1)) (z6 1 a (x+1)) x:=ib x (1:R) (xB a e);have g:=xB a b;have i:G=fun t=>(-1:R)^a.length*zf a (t+1)-(-1:R)^a.length*zf a t:=by ext t;dsimp[G];ring
  rw[i];have j:-z6 1 (1::a) x=z6 1 a (x+1)-z6 1 a x:=by dsimp[z6];push_cast;ring
  rw[j];exact f.fun_sub g
 refine kB (convex_Ioi 0) ?_ ?_ ?_
 ·exact fun x b=>(c x b).continuousAt.continuousWithinAt
 ·rw[interior_Ioi];exact fun x b=>(c x b).differentiableAt.differentiableWithinAt
 ·rw[interior_Ioi];intro x b;rw[(c x b).deriv]
  have k:∀h∈(1::a),1<=h:=by
   intro h l;rcases List.mem_cons.mp l with rfl|m
   ·exact nM
   ·exact d h m
  obtain⟨o,_⟩:=vp 1 nM (1::a) k b;have p:0<=((1::a).map (fun y:N=>(y:R))).prod:=yN (1::a)
  have q:0<=((1::a).map (fun y:N=>(y:R))).prod*((ox (1+(1::a).length-1):N):R)/(x+((1::a).sum:R))^(1+(1::a).length):=by
   have r:0<x+((1::a).sum:R):=by have:(0:R)<=((1::a).sum:R):=n6 _;linarith[show(0:R)<x from b]
   positivity
  linarith
lemma vq(H:N)(a:1<=H):(∑h∈ou 1 H,(1/(h:R)))<=1+oi (H:R):=by
 obtain⟨K,rfl⟩:∃K:N,H=K+1:=⟨H-1,by omega⟩
 clear a;induction K with
 |zero=> simp
 |succ K ih=>
  by_cases b:K=0
  ·subst b;rw[show 0+1+1=2 from rfl,nu (by omega:1<=1),kK,nH,zero_add]
   norm_num;exact nC (by norm_num)
  ·have j:1<=K:=by omega
   have k:(0:R)<(K:R):=by exact_mod_cast (show 0<K by omega)
   have c:(0:R)<((K+1:N):R):=by exact_mod_cast (show 0<K+1 by omega)
   have d:∀m:N,1<=m->(∑h∈ou 1 (m+1),(1/(h:R)))<=1+oi (m:R):=by
    intro m l;induction m with
    |zero=>omega
    |succ m ihm=>
     by_cases e:m=0
     ·subst e;rw[nu (by omega:1<=1),kK,nH]
      simp
     ·have f:1<=m:=by omega
      have g:(0:R)<(m:R):=by exact_mod_cast (show 0< m by omega)
      rw[nu (by omega:1<=m+1)]
      have o:=(vk g).1;have i:((m+1:N):R)=(m:R)+1:=by push_cast;ring
      rw[i];linarith[ihm f]
   have p:=d (K+1) (by omega)
   have q:oi ((K+1:N):R)<=oi ((K+1+1:N):R):=n4 c (by exact_mod_cast jT (K+1))
   linarith
lemma tH(m:N):(2:R)^m<=2*((ox m:N):R):=by
 induction m with
 |zero=>norm_num
 |succ m ih=>
  by_cases a:m=0
  ·subst a;norm_num
  ·have b:(2:R)<=((m+1:N):R):=by exact_mod_cast (show 2<=m+1 by omega)
   calc
    (2:R)^(m+1)=2*(2:R)^m:=gw 2 m
    _<=((m+1:N):R)*(2*((ox m:N):R)):=n3 b ih (by positivity) (by positivity)
    _=2*((ox (m+1):N):R):=by rw[iw];push_cast;ring
lemma tI(S:Finset N)(m:N)(c:R)(f:N->R):‖∑n∈S,z1 (c*f n)‖=‖∑n∈S,z1 (c*((-1:R)^m*f n))‖:=by
 rcases Nat.even_or_odd' m with⟨q,rfl|rfl⟩
 ·have a:(-1:R)^(2*q)=1:=by
   rw[fE];norm_num
  simp[a]
 ·have a:(-1:R)^(2*q+1)=-1:=by
   rw[fF,fE];norm_num
  have b:(∑n∈S,z1 (c*f n))=conj (∑n∈S,z1 (c*((-1:R)^(2*q+1)*f n))):=by rw[map_sum];refine n1 rfl fun n _=>?_;rw[a,vi];congr 1;ring
  rw[b,kQ]
lemma tJ(a:List N)(b:∀h∈a,1<=h):(a.map (fun h:N=>(h:R))).prod*(a.map (fun h:N=>1/(h:R))).prod=1:=by
 induction a with
 |nil=>simp
 |cons h a ih=>
  have f:1<=h:=b h md;have c:(h:R)≠0:=by exact_mod_cast (show h≠0 by omega)
  have d:=ih (fun y e=>b y (nQ h e));simp only[mv,kD]
  calc
   ((h:R)*(a.map (fun y:N=>(y:R))).prod)*((1/(h:R))*(a.map (fun y:N=>1/(y:R))).prod)=((h:R)*(1/(h:R)))*((a.map (fun y:N=>(y:R))).prod*(a.map (fun y:N=>1/(y:R))).prod):=by ring
   _=1*1:=by rw[Fn c,d]
   _=1:=one_mul 1
lemma tK(a:List N)(H:N)(b:∀h∈a,1<=h/\h<H):(a.map (fun h:N=>(h:R))).prod<=(H:R)^a.length:=by
 induction a with
 |nil=>simp
 |cons h a ih=>
  have c:h<H:=(b h md).2;have d:(h:R)<=(H:R):=by exact_mod_cast c.le
  have e:=ih (fun y f=>b y (nQ h f));simp only[mv,kD,k3,gw];exact n3 d e (yN a) (n6 H)
lemma tL{a b d H m:N}{T:R}(ag:2<=d)(J:d<=a)(ah:b<=2*d)(ai:1<=H)(aj:1<=m)(u:0<T)(ak:(H:R)^m<=(2/((ox m:N):R))*(d:R)^(m+1)/T) (c:List N) (j:c.length=m) (v:∀h∈c,1<=h/\h<H):‖∑n∈ou a (b-c.sum),z1 ((T/(2*ol))*zz (fun k:N=>oi (k:R)) c n)‖<=32*((d:R)^(m+1)/T)*(c.map (fun h:N=>1/(h:R))).prod:=by
 have l:(0:R)<(d:R):=by exact_mod_cast (show 0<d by omega)
 have p:∀h∈c,1<=h:=fun h K=>(v h K).1;have q:(0:R)<((ox m:N):R):=by exact_mod_cast gY m
 let P:R:=(c.map (fun h:N=>(h:R))).prod;let i:R:=(c.map (fun h:N=>1/(h:R))).prod;have o:P*i=1:=tJ c p
 have al:P<=(H:R)^m:=by rw[<-j];exact tK c H v
 have w:0<P:=by by_contra L;have M:P=0:=le_antisymm (not_lt.mp L) (yN c);rw[M,zero_mul] at o;norm_num at o
 let e:R:=(T/(2*ol))*(P*((ox m:N):R)/(2*(d:R))^(m+1));have r:0<e:=by dsimp[e];positivity
 have y:(T/(2*ol))*(P*((ox m:N):R)/(d:R)^(m+1))<=1/2:=by
  have am:(2:R)<ol:=by linarith[i8]
  calc
   (T/(2*ol))*(P*((ox m:N):R)/(d:R)^(m+1))<=(T/(2*ol))*((H:R)^m*((ox m:N):R)/(d:R)^(m+1)):=by gcongr
   _<=(T/(2*ol))*(((2/((ox m:N):R))*(d:R)^(m+1)/T)*((ox m:N):R)/(d:R)^(m+1)):=by gcongr
   _=1/ol:=by field_simp[Real.pi_pos.ne',u.ne',q.ne',l.ne']
   _<=1/2:=by
    rw[lv mE (by norm_num)]
    linarith
 have Q:e<=(T/(2*ol))*(P*((ox m:N):R)/(d:R)^(m+1)):=by
  dsimp[e];have an:(d:R)<=2*(d:R):=by linarith
  gcongr
 have z:e<=1/2:=Q.trans y
 have A:1/e<=32*((d:R)^(m+1)/T)*i:=by
  have S:1/e=(2*ol*(2:R)^(m+1)/((ox m:N):R))*((d:R)^(m+1)/T)*i:=by
   dsimp[e]
   have U:i=1/P:=by rw[Ge w.ne',mul_comm];exact o
   rw[U,lZ];field_simp[Real.pi_pos.ne',u.ne',w.ne',q.ne',l.ne']
  rw[S]
  have V:2*ol*(2:R)^(m+1)/((ox m:N):R)<=32:=by
   rw[nR q];have ao:=tH m
   have W:(2:R)^(m+1)<=4*((ox m:N):R):=by rw[gw];linarith
   have X:2*ol<=8:=by linarith[fN]
   calc
    2*ol*(2:R)^(m+1)<=8*(4*((ox m:N):R)):=n3 X W (by positivity) (by norm_num)
    _=32*((ox m:N):R):=by ring
  have Y:0<=i:=by have:P*i=1:=o;nlinarith
  exact oW (oW V (by positivity)) Y
 set f:N:=b-c.sum;by_cases ap:f<=a+1
 ·have a0:‖∑n∈ou a f,z1 ((T/(2*ol))*zz (fun k:N=>oi (k:R)) c n)‖<=1:=by
   by_cases aq:f<=a
   ·rw[mG (by omega),nH,lz]
    norm_num
   ·have a1:f=a+1:=by omega
    rw[a1,nu nM,kK,nH,zero_add,wk]
  have a2:1<=1/e:=by rw[ny r];linarith
  exact(a0.trans a2).trans A
 ·have a3:(∑n∈ou a f,z1 ((T/(2*ol))*zz (fun k:N=>oi (k:R)) c n))=∑n∈ou a f,z1 ((T/(2*ol))*zf c (n:R)):=by
   refine n1 rfl fun n _=>?_;rw[tE]
  rw[a3,tI (ou a f) m (T/(2*ol)) (fun n=>zf c (n:R))];let g:N->R:=fun n=>(T/(2*ol))*((-1:R)^m*zf c (n:R))
  have a4:∀n,a<=n->n+3<=f->g (n+2)-g (n+1)<=g (n+1)-g n:=by
   intro n B _;have s:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
   have a5:(0:R)<((n+1:N):R):=by exact_mod_cast (show 0<n+1 by omega)
   have a6:=tG c p s a5 (by exact_mod_cast jT n)
   have t:g (n+1)-g n=(T/(2*ol))*((-1:R)^c.length*(zf c ((n:R)+1)-zf c (n:R))):=by dsimp[g];rw[j,mz,l8];ring
   have a7:g (n+2)-g (n+1)=(T/(2*ol))*((-1:R)^c.length*(zf c (((n+1:N):R)+1)-zf c ((n+1:N):R))):=by
    dsimp[g];have a8:((n+2:N):R)=((n+1:N):R)+1:=by push_cast;ring
    rw[j,a8];ring
   rw[t,a7];exact oV a6 (by positivity)
  have a9:∀n,a<=n->n+1<f->e<=g (n+1)-g n/\g (n+1)-g n<=1-e:=by
   intro n B ar;have s:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
   have t:g (n+1)-g n=(T/(2*ol))*((-1:R)^c.length*(zf c ((n:R)+1)-zf c (n:R))):=by dsimp[g];rw[j,mz,l8];ring
   rw[t];obtain⟨D,E⟩:=tF c p s;rw[j] at D E ⊢;have aa:(d:R)<=(n:R):=by exact_mod_cast (nc J B)
   have ab:(n:R)+1+(c.sum:R)<=2*(d:R):=by
    have ac:n+1+c.sum<=2*d:=by omega
    exact_mod_cast ac
   have F:0<=P*((ox m:N):R):=nl (yN c) (n6 _);have G:0<(n:R)+1+(c.sum:R):=by linarith[n6 (α:=R) c.sum]
   constructor
   ·calc
     e=(T/(2*ol))*(P*((ox m:N):R)/(2*(d:R))^(m+1)):=rfl
     _<=(T/(2*ol))*(P*((ox m:N):R)/((n:R)+1+(c.sum:R))^(m+1)):=by
      refine oV ?_ (by positivity)
      exact ng F (Gb G _) (oX G.le ab _)
     _<=(T/(2*ol))*((-1:R)^m*(zf c ((n:R)+1)-zf c (n:R))):=oV D (by positivity)
   ·calc
     (T/(2*ol))*((-1:R)^m*(zf c ((n:R)+1)-zf c (n:R)))<=(T/(2*ol))*(P*((ox m:N):R)/(n:R)^(m+1)):=oV E (by positivity)
     _<=(T/(2*ol))*(P*((ox m:N):R)/(d:R)^(m+1)):=by
      refine oV ?_ (by positivity)
      exact ng F (Gb l _) (oX l.le aa _)
     _<=1/2:=y
     _<=1-e:=by linarith
  have ad:=wm g a f r z a4 a9;have ae:=wn r z;have af:‖∑n∈ou a f,z1 (g n)‖<=1/e:=by simpa[z1] using ad.trans ae
  exact af.trans A
lemma tM{a b c H m:N}{T:R}(l:2<=c)(o:c<=a)(p:b<=2*c)(e:1<=H)(q:H<=c)(j:1<=m)(g:0<T)(r:(H:R)^m<=(2/((ox m:N):R))*(c:R)^(m+1)/T):‖∑n∈ou a b,z1 ((T/(2*ol))*oi n)‖^(2^m)<=(8:R)^(2^m)*(c:R)^(2^m)*(1/(H:R)+32*((c:R)^m/(T*(H:R)^m))*(1+oi (H:R))^m):=by
 have B:(0:R)<(c:R):=by exact_mod_cast (show 0<c by omega)
 have i:(0:R)<(H:R):=by exact_mod_cast (show 0<H by omega)
 let f:N->R:=fun n=>(T/(2*ol))*oi n
 have s:∀(d:List N) (n:N),zz f d n=(T/(2*ol))*zz (fun k:N=>oi (k:R)) d n:=by
  intro d;induction d with
  |nil=>intro n;rfl
  |cons h d ih=>
   intro n;simp only[zz,ih];ring
 have t:=tD f a b (by omega:b-a<=c) e q j
 have D:z3 H m (fun d=>
  ‖∑n∈ou a (b-d.sum),z1 (zz f d n)‖)<=
  32*((c:R)^(m+1)/T)*(1+oi (H:R))^m:=by
  calc
   z3 H m (fun d=>
    ‖∑n∈ou a (b-d.sum),z1 (zz f d n)‖)
    <=z3 H m (fun d=>
     32*((c:R)^(m+1)/T)*(d.map (fun h:N=>1/(h:R))).prod):=by
     refine wp H m fun d u v=>?_
     have w:(∑n∈ou a (b-d.sum),z1 (zz f d n))=∑n∈ou a (b-d.sum),z1 ((T/(2*ol))*zz (fun k:N=>oi (k:R)) d n):=by refine n1 rfl fun n _=>by rw[s]
     rw[w]
     exact tL l o p e j g r d u v
   _=32*((c:R)^(m+1)/T)*z3 H m (fun d=>(d.map (fun h:N=>1/(h:R))).prod):=x5 H m _ _
   _=32*((c:R)^(m+1)/T)*(∑h∈ou 1 H,(1/(h:R)))^m:=by rw[tz]
   _<=32*((c:R)^(m+1)/T)*(1+oi (H:R))^m:=by
    have E:0<=∑h∈ou 1 H,(1/(h:R)):=nS fun _ _=>by positivity
    gcongr;exact vq H e
 have y:=tC m;have F:1<=2^m:=gC
 have z:(c:R)^(2^m-1)*(c:R)^(m+1)=(c:R)^(2^m)*(c:R)^m:=by rw[<-fF,<-fF];congr 1;omega
 calc
  ‖∑n∈ou a b,z1 (f n)‖^(2^m)<=zD m*((c:R)^(2^m)/(H:R)+((c:R)^(2^m-1)/(H:R)^m)*(32*((c:R)^(m+1)/T)*(1+oi (H:R))^m)):=by refine t.trans (oV ?_ (tA m).le);gcongr
  _<=(8:R)^(2^m)*((c:R)^(2^m)/(H:R)+((c:R)^(2^m-1)/(H:R)^m)*(32*((c:R)^(m+1)/T)*(1+oi (H:R))^m)):=by
   have G:0<=1+oi (H:R):=by
    have:0<=oi (H:R):=nC (by exact_mod_cast e)
    linarith
   exact oW y (by positivity)
  _=(8:R)^(2^m)*(c:R)^(2^m)*(1/(H:R)+32*((c:R)^m/(T*(H:R)^m))*(1+oi (H:R))^m):=by
   have A:((c:R)^(2^m-1)/(H:R)^m)*(32*((c:R)^(m+1)/T)*(1+oi (H:R))^m)=(c:R)^(2^m)*(32*((c:R)^m/(T*(H:R)^m))*(1+oi (H:R))^m):=by
    calc
     ((c:R)^(2^m-1)/(H:R)^m)*(32*((c:R)^(m+1)/T)*(1+oi (H:R))^m)=32*(((c:R)^(2^m-1)*(c:R)^(m+1))/(T*(H:R)^m))*(1+oi (H:R))^m:=by field_simp[i.ne',g.ne']
     _=(c:R)^(2^m)*(32*((c:R)^m/(T*(H:R)^m))*(1+oi (H:R))^m):=by rw[z];field_simp[i.ne',g.ne']
   rw[A];field_simp[i.ne']
def z4(k:N):R:=1/(24*((k:R)+1)*(2:R)^(k+1))
lemma wq(k:N):0<z4 k:=by unfold z4;positivity
lemma vr(k:N):z4 k<=1/4:=by
 unfold z4;have b:(1:R)<=(k:R)+1:=by linarith[n6 (α:=R) k]
 have c:(2:R)<=(2:R)^(k+1):=by
  calc
   (2:R)=(2:R)^1:=(gt 2).symm
   _<=(2:R)^(k+1):=me (by norm_num) (by omega)
 have a:(4:R)<=24*((k:R)+1)*(2:R)^(k+1):=by nlinarith
 exact np (by norm_num) a
lemma tN{x:R}(a:1<=x):x/2<=(⌊x⌋₊:R):=by
 by_cases c:x<2
 ·have b:1<=⌊x⌋₊:=la (by simpa using a)
  have d:(1:R)<=(⌊x⌋₊:R):=by exact_mod_cast b
  linarith
 ·have e:x-1<(⌊x⌋₊:R):=Nat.sub_one_lt_floor x;linarith
lemma tO(m:N):((ox m:N):R)<=oj ((m:R)^2):=by
 have a:(ox m:N)<=m^m:=Nat.factorial_le_pow m;have b:((ox m:N):R)<=(m:R)^m:=by exact_mod_cast a
 by_cases c:m=0
 ·subst c;norm_num
 ·have d:(m:R)<=oj (m:R):=by linarith[nB (m:R)]
  calc
   ((ox m:N):R)<=(m:R)^m:=b
   _<=(oj (m:R))^m:=oX (n6 m) d m
   _=oj ((m:R)*(m:R)):=by rw[<-mI,mul_comm]
   _=oj ((m:R)^2):=by ring_nf
lemma tP{k H a:N}(e:1<=H)(f:H<=a)(g:(0:R)<(a:R))(b:((k:R)+10)^3<=oi (a:R)):(1+oi (H:R))^(k+1)<=(a:R)^(1/4:R):=by
 have h:(0:R)<(H:R):=by exact_mod_cast (show 0<H by omega)
 have c:0<oi (a:R):=oZ (by positivity) b
 let v:R:=(oi (a:R))^(1/3:R);have i:0<v:=nW c _
 have d:v^3=oi (a:R):=by dsimp[v];rw[<-ni,<-nA c.le];norm_num
 have j:(k:R)+10<=v:=by
  calc
   (k:R)+10=(((k:R)+10)^3)^(1/3:R):=by
    rw[<-ni ((k:R)+10) 3,<-nA (by positivity)]
    norm_num
   _<=(oi (a:R))^(1/3:R):=m3 (by positivity) b (by norm_num)
 have y:oi (H:R)<=oi (a:R):=n4 h (by exact_mod_cast f)
 have l:1+v^3<=(1+v)^3:=by
  have m:(1+v)^3-(1+v^3)=3*v+3*v^2:=by ring
  have o:0<=3*v+3*v^2:=by positivity
  linarith
 have p:1+oi (H:R)<=oj (3*v):=by
  calc
   1+oi (H:R)<=1+oi (a:R):=by linarith
   _=1+v^3:=by rw[d]
   _<=(1+v)^3:=l
   _<=(oj v)^3:=oX (by positivity) (by linarith[nB v]) 3
   _=oj (3*v):=by rw[<-mI];norm_num
 have q:3*(((k+1:N):R))*v<=(1/4:R)*oi (a:R):=by
  have z:(0:R)<=(k:R):=n6 k
  have r:12*((k:R)+1)<=((k:R)+10)^2:=by
   have m:((k:R)+10)^2-12*((k:R)+1)=(k:R)^2+8*(k:R)+88:=by ring
   have o:0<=(k:R)^2+8*(k:R)+88:=by positivity
   linarith
  have s:12*((k:R)+1)<=v^2:=r.trans (oX (by positivity) j 2)
  have t:(12*((k:R)+1))*v<=v^2*v:=oW s i.le
  have u:v^2*v=oi (a:R):=by
   calc
    v^2*v=v^3:=by ring
    _=oi (a:R):=d
  rw[u] at t;push_cast;linarith
 have w:0<=1+oi (H:R):=by
  have:0<=oi (H:R):=nC (by exact_mod_cast e)
  linarith
 calc
  (1+oi (H:R))^(k+1)<=(oj (3*v))^(k+1):=oX w p (k+1)
  _=oj (3*(((k+1:N):R))*v):=by rw[<-mI];congr 1;ring
  _<=oj ((1/4:R)*oi (a:R)):=Real.exp_le_exp.mpr q
  _=(a:R)^(1/4:R):=by rw[m4 g,mul_comm]
lemma tQ{k a b:N}{T:R}(J:1<=k)(u:oj (((k:R)+10)^4)<=T)(o:T^(2/(2*(k:R)+3))<(a:R))(az:(a:R)<=T/3)(K:b<=2*a):‖∑n∈ou a b,z1 ((T/(2*ol))*oi n)‖<=24*(a:R)^(1-6*z4 k):=by
 have _:=J;by_cases aA:b<=a
 ·rw[mG (by omega),nH,lz]
  positivity
 have f:0<T:=oZ (nf _) u
 have L:((k:R)+10)^4<=oi T:=by rw[<-mn (((k:R)+10)^4)];exact n4 (nf _) u
 have c:(0:R)<(a:R):=mb (nW f _) o;have aB:(0:R)<=(k:R):=n6 k
 have M:((k:R)+10)^3<=oi (a:R):=by
  have g:oi (T^(2/(2*(k:R)+3)))<=oi (a:R):=n4 (nW f _) o.le;rw[fe f] at g;have P:0<2*(k:R)+3:=by positivity
  have h:((k:R)+10)^3<=(2/(2*(k:R)+3))*((k:R)+10)^4:=by
   have aC:2*((k:R)+10)^4-((k:R)+10)^3*(2*(k:R)+3)=17*((k:R)+10)^3:=by ring
   have Q:0<=17*((k:R)+10)^3:=by positivity
   rw[kE,ny P];linarith
  have aD:(2/(2*(k:R)+3))*((k:R)+10)^4<=(2/(2*(k:R)+3))*oi T:=oV L (by positivity)
  linarith
 have S:2<=a:=by
  by_contra aE;have U:a<=1:=by omega
  have aF:oi (a:R)<=0:=Real.log_nonpos c.le (by exact_mod_cast U)
  have aG:(1000:R)<=((k:R)+10)^3:=by
   calc
    (1000:R)=(10:R)^3:=by norm_num
    _<=((k:R)+10)^3:=oX (by norm_num) (by linarith) 3
  linarith
 have v:(1:R)<=(a:R):=by exact_mod_cast (show 1<=a by omega)
 obtain⟨m,p⟩:∃m:N,m=k+1:=⟨k+1,rfl⟩;have w:1<=m:=by omega
 have V:2<=m:=by omega
 have q:(0:R)<(m:R):=by exact_mod_cast (show 0< m by omega)
 have r:(m:R)=(k:R)+1:=by rw[p];push_cast;rfl
 have i:(0:R)<((ox m:N):R):=by exact_mod_cast gY m
 have y:((ox m:N):R)<=(a:R)^(1/4:R):=by
  have g:=tO m
  have W:(m:R)^2<=(1/4:R)*oi (a:R):=by
   rw[r]
   have X:4*((k:R)+1)^2<=((k:R)+10)^3:=by
    have Y:(4:R)<=(k:R)+10:=by linarith
    have a0:((k:R)+1)^2<=((k:R)+10)^2:=oX (by positivity) (by linarith) 2
    calc
     4*((k:R)+1)^2<=((k:R)+10)*((k:R)+10)^2:=n3 Y a0 (by positivity) (by positivity)
     _=((k:R)+10)^3:=by ring
   linarith
  calc
   ((ox m:N):R)<=oj ((m:R)^2):=g
   _<=oj ((1/4:R)*oi (a:R)):=Real.exp_le_exp.mpr W
   _=(a:R)^(1/4:R):=by rw[m4 c,mul_comm]
 have a1:(a:R)^(1/2:R)<=(a:R)^(m+1)/T:=by
  have a2:(2*(k:R)+3)/2=(m:R)+1/2:=by rw[r];ring
  have a3:T<=(a:R)^((m:R)+1/2):=by
   have a4:0<(2*(k:R)+3)/2:=by positivity
   have z:=m3 (nD f.le _) o.le a4.le
   rw[<-nA f.le,
    show(2/(2*(k:R)+3))*((2*(k:R)+3)/2)=1 by field_simp[(show(0:R)<2*(k:R)+3 by positivity).ne'],
    nX,a2] at z
   exact z
  rw[ny f]
  calc
   (a:R)^(1/2:R)*T<=(a:R)^(1/2:R)*(a:R)^((m:R)+1/2):=oV a3 (by positivity)
   _=(a:R)^((m+1:N):R):=by rw[<-nn c];congr 1;push_cast;ring
   _=(a:R)^(m+1):=ni (a:R) (m+1)
 obtain⟨d,j⟩:∃d:R,d=(2/((ox m:N):R))*((a:R)^(m+1)/T):=⟨_,rfl⟩
 have a5:2*(a:R)^(1/4:R)<=d:=by
  rw[j];have a6:(a:R)^(1/2:R)=(a:R)^(1/4:R)*(a:R)^(1/4:R):=by rw[<-nn c];norm_num
  calc
   2*(a:R)^(1/4:R)=(2/(a:R)^(1/4:R))*(a:R)^(1/2:R):=by rw[a6];field_simp[(nW c (1/4:R)).ne']
   _<=(2/((ox m:N):R))*((a:R)^(m+1)/T):=n3 (ng ms i y) a1 (by positivity) (by positivity)
 have A:0<d:=oZ (by positivity) a5
 obtain⟨e,s⟩:∃e:R,e=d^(1/(m:R)):=⟨_,rfl⟩
 have B:e^m=d:=by rw[s,<-ni,<-nA A.le,one_div_mul_cancel q.ne',nX]
 have a7:(a:R)^(1/(4*(m:R)))<=e:=by
  rw[s];have g:(a:R)^(1/4:R)<=d:=by linarith[nW c (1/4:R)]
  calc
   (a:R)^(1/(4*(m:R)))=((a:R)^(1/4:R))^(1/(m:R)):=by rw[<-nA c.le];congr 1;ring
   _<=d^(1/(m:R)):=m3 (by positivity) g (by positivity)
 have D:1<=e:=nc (ky v (by positivity)) a7
 have a8:e<=(a:R):=by
  have a9:(2:R)<=((ox m:N):R):=by have:2<=ox m:=Nat.factorial_le V;exact_mod_cast this
  have aa:d<=(a:R)^m:=by
   rw[j];have g:2/((ox m:N):R)<=1:=(k4 i).mpr a9
   have h:(a:R)^(m+1)/T<=(a:R)^m:=by
    rw[pow_succ,mw];have ab:(a:R)/T<=1:=by rw[k4 f];linarith
    exact iM (by positivity) ab
   calc
    (2/((ox m:N):R))*((a:R)^(m+1)/T)<=1*(a:R)^m:=n3 g h (by positivity) mD
    _=(a:R)^m:=one_mul _
  rw[s]
  calc
   d^(1/(m:R))<=((a:R)^m)^(1/(m:R)):=m3 A.le aa (by positivity)
   _=(a:R):=by rw[<-ni,<-nA c.le,Fn q.ne',nX]
 obtain⟨H,l⟩:∃H:N,H=⌊e⌋₊:=⟨⌊e⌋₊,rfl⟩
 have t:1<=H:=by rw[l];exact la (by simpa using D)
 have E:H<=a:=by rw[l];exact Fo a8
 have aH:(0:R)<(H:R):=by exact_mod_cast (show 0<H by omega)
 have ac:(H:R)<=e:=by rw[l];exact ma (by positivity)
 have ad:(H:R)^m<=(2/((ox m:N):R))*(a:R)^(m+1)/T:=by
  calc
   (H:R)^m<=e^m:=oX (n6 H) ac m
   _=d:=B
   _=(2/((ox m:N):R))*(a:R)^(m+1)/T:=by rw[j];ring
 have F:e/2<=(H:R):=by rw[l];exact tN D
 have aI:1/(H:R)<=2*(a:R)^(-1/(4*(m:R))):=by
  have ae:(a:R)^(1/(4*(m:R)))/2<=(H:R):=nc (by linarith) F
  calc
   1/(H:R)<=1/((a:R)^(1/(4*(m:R)))/2):=np (by positivity) ae
   _=2*((a:R)^(1/(4*(m:R))))⁻¹:=by field_simp[(nW c _).ne']
   _=2*(a:R)^(-1/(4*(m:R))):=by rw[<-m5 c.le,gZ]
 have aJ:32*((a:R)^m/(T*(H:R)^m))*(1+oi (H:R))^m<=(a:R)^(-1/(4*(m:R))):=by
  have af:d/(2:R)^m<=(H:R)^m:=by
   calc
    d/(2:R)^m=(e/2)^m:=by rw[Fz,B]
    _<=(H:R)^m:=oX (by positivity) F m
  have ag:(a:R)^m/(T*(H:R)^m)<=((2:R)^m*((ox m:N):R)/2)/(a:R):=by
   have ah:(2*(a:R)^(m+1))/((2:R)^m*((ox m:N):R))<=T*(H:R)^m:=by
    calc
     (2*(a:R)^(m+1))/((2:R)^m*((ox m:N):R))=T*(d/(2:R)^m):=by rw[j];field_simp[f.ne',i.ne']
     _<=T*(H:R)^m:=oV af f.le
   calc
    (a:R)^m/(T*(H:R)^m)<=(a:R)^m/((2*(a:R)^(m+1))/((2:R)^m*((ox m:N):R))):=ng (by positivity) (by positivity) ah
    _=((2:R)^m*((ox m:N):R)/2)/(a:R):=by have ai:(a:R)^(m+1)=(a:R)^m*(a:R):=pow_succ (a:R) m;rw[ai];field_simp[c.ne',i.ne']
  have aj:32*((2:R)^m/2)<=(a:R)^(1/4:R):=by
   have ak:(2:R)<=oj 1:=by linarith[nB (1:R)]
   have al:32*((2:R)^m/2)<=oj ((m:R)+4):=by
    have am:(32:R)*((2:R)^m/2)=(2:R)^(m+4):=by
     have:(32:R)=(2:R)^5:=by norm_num
     rw[this];ring
    rw[am]
    calc
     (2:R)^(m+4)<=(oj 1)^(m+4):=oX ms ak (m+4)
     _=oj ((m:R)+4):=by rw[<-mI,mul_one];push_cast;rfl
   have an:(m:R)+4<=(1/4:R)*oi (a:R):=by
    rw[r]
    have X:4*((k:R)+5)<=((k:R)+10)^3:=by
     have g:4*((k:R)+5)<=((k:R)+10)^2:=by
      have aK:((k:R)+10)^2-4*((k:R)+5)=(k:R)^2+16*(k:R)+80:=by ring
      have Q:0<=(k:R)^2+16*(k:R)+80:=by positivity
      linarith
     have h:(1:R)<=(k:R)+10:=by linarith
     calc
      4*((k:R)+5)<=1*((k:R)+10)^2:=by linarith
      _<=((k:R)+10)*((k:R)+10)^2:=oW h (by positivity)
      _=((k:R)+10)^3:=by ring
    linarith
   calc
    32*((2:R)^m/2)<=oj ((m:R)+4):=al
    _<=oj ((1/4:R)*oi (a:R)):=Real.exp_le_exp.mpr an
    _=(a:R)^(1/4:R):=by rw[m4 c,mul_comm]
  have ao:(1+oi (H:R))^m<=(a:R)^(1/4:R):=by rw[p];exact tP t E c M
  have G:0<=(1+oi (H:R))^m:=lT (by linarith[nC (by exact_mod_cast t:(1:R)<=(H:R))]) m
  calc
   32*((a:R)^m/(T*(H:R)^m))*(1+oi (H:R))^m<=32*(((2:R)^m*((ox m:N):R)/2)/(a:R))*(1+oi (H:R))^m:=oW (oV ag (by norm_num)) G
   _=((32*((2:R)^m/2))*((ox m:N):R)*(1+oi (H:R))^m)/(a:R):=by ring
   _<=((a:R)^(1/4:R)*(a:R)^(1/4:R)*(a:R)^(1/4:R))/(a:R):=by refine ns ?_ c.le;exact n3 (n3 aj y (by positivity) (by positivity)) ao G (by positivity)
   _=(a:R)^(-(1/4:R)):=by
    have ap:(a:R)^(1/4:R)*(a:R)^(1/4:R)*(a:R)^(1/4:R)=(a:R)^(3/4:R):=by rw[<-nn c,<-nn c];norm_num
    have aq:(a:R)^(3/4:R)/(a:R)=(a:R)^(3/4:R)/(a:R)^(1:R):=by rw[nX]
    rw[ap,aq,<-fg c];norm_num
   _<=(a:R)^(-1/(4*(m:R))):=by
    refine n2 v ?_;have aL:(1:R)<=(m:R):=by exact_mod_cast w
    rw[gZ,neg_le_neg_iff];exact np (by norm_num) (by linarith)
 have ar:=tM S nM K t E w f ad
 have as:1/(4*(m:R)*(2:R)^m)=6*z4 k:=by
  rw[p];dsimp[z4];push_cast;have au:(0:R)<(k:R)+1:=by positivity
  have av:((2:R)^(k+1))≠0:=by positivity
  field_simp[au.ne',av];ring
 have aw:‖∑n∈ou a b,z1 ((T/(2*ol))*oi n)‖^(2^m)<=(24*(a:R)^(1-6*z4 k))^(2^m):=by
  calc
   ‖∑n∈ou a b,z1 ((T/(2*ol))*oi n)‖^(2^m)<=(8:R)^(2^m)*(a:R)^(2^m)*(3*(a:R)^(-1/(4*(m:R)))):=by
    refine ar.trans (oV ?_ (by positivity))
    linarith
   _<=(8:R)^(2^m)*(a:R)^(2^m)*((3:R)^(2^m)*(a:R)^(-1/(4*(m:R)))):=by
    refine oV ?_ (by positivity)
    refine oW ?_ (by positivity)
    calc
     (3:R)=(3:R)^1:=(gt 3).symm
     _<=(3:R)^(2^m):=me (by norm_num) gC
   _=(24:R)^(2^m)*((a:R)^(2^m)*(a:R)^(-1/(4*(m:R)))):=by
    have ax:(8:R)^(2^m)*(3:R)^(2^m)=(24:R)^(2^m):=by rw[<-lZ];norm_num
    rw[<-ax];ring
   _=(24*(a:R)^(1-6*z4 k))^(2^m):=by
    rw[lZ,<-ni ((a:R)^(1-6*z4 k)) (2^m),<-nA c.le,<-ni (a:R) (2^m),<-nn c];congr 2;rw[<-as];push_cast;have ay:((2:R)^m)≠0:=by positivity
    field_simp[q.ne',ay];ring
 exact fh (by positivity:2^m≠0) (by positivity) aw
lemma tR(g:N->C)(a:R)(h:0<=a):∀(K A B:N),1<=A->B<=2^K*A->(∀c b,A<=c->c<B->b<=B->b<=2*c->‖∑n∈ou c b,g n‖<=a)->‖∑n∈ou A B,g n‖<=(K:R)*a:=by
 intro K;induction K with
 |zero=>
  intro A B _ d _;rw[g8,one_mul] at d;rw[mG (by omega),nH,lz]
  simp
 |succ K ih=>
  intro A B r d e;by_cases s:B<=A
  ·rw[mG (by omega),nH,lz]
   positivity
  have f:A<B:=by omega
  by_cases i:B<=2*A
  ·calc
    ‖∑n∈ou A B,g n‖<=a:=e A B nM f nM i
    _=1*a:=(one_mul a).symm
    _<=((K+1:N):R)*a:=oW (by exact_mod_cast (show 1<=K+1 by omega)) h
  ·have j:=gE g (by omega:A<=2*A) (by omega:2*A<=B)
   rw[<-j];have k:‖∑n∈ou A (2*A),g n‖<=a:=e A (2*A) nM f (by omega) nM
   have l:B<=2^K*(2*A):=by
    calc
     B<=2^(K+1)*A:=d
     _=2^K*(2*A):=by rw[pow_succ];ring
   have m:‖∑n∈ou (2*A) B,g n‖<=(K:R)*a:=ih (2*A) B (by omega) l (fun c b t o p q=>
    e c b (by omega) o p q)
   calc
    ‖(∑n∈ou A (2*A),g n)+∑n∈ou (2*A) B,g n‖<=‖∑n∈ou A (2*A),g n‖+‖∑n∈ou (2*A) B,g n‖:=mr _ _
    _<=a+(K:R)*a:=nT k m
    _=((K+1:N):R)*a:=by push_cast;ring
lemma tS{T:R}(a:1<=T):T<=(2:R)^(2*(⌊oi T⌋₊+1)):=by
 have b:0<T:=oZ mf a
 have c:oj (1/2:R)<=2:=by
  have d:(1/2:R)<=oj (-(1/2:R)):=by linarith[nB (-(1/2:R))]
  have e:=oW d (nf (1/2:R)).le;rw[<-mA,F4,Real.exp_zero] at e;linarith
 have f:oi T<=((⌊oi T⌋₊+1:N):R):=by rw[mz,l8];exact kA (nP (oi T))
 calc
  T=oj (oi T):=(lD b).symm
  _<=oj (((⌊oi T⌋₊+1:N):R)):=Real.exp_le_exp.mpr f
  _=(oj (1/2:R))^(2*(⌊oi T⌋₊+1)):=by rw[<-mI];congr 1;push_cast;ring
  _<=(2:R)^(2*(⌊oi T⌋₊+1)):=oX (nf _).le c _
lemma tT{k:N}(r:1<=k){s:C}(ao:1-z4 k<=s.re)(y:s.re<=2)(f:oj (((k:R)+10)^4)<=|s.im|):‖oD s‖<=|s.im|^(z4 k/((k:R)+1))*(oi |s.im|)^2:=by
 obtain⟨T,h⟩:∃T:R,T=|s.im|:=⟨|s.im|,rfl⟩;rw[<-h] at f ⊢;have ap:(1:R)<=(k:R):=by exact_mod_cast r
 have t:0<z4 k:=wq k;have aq:z4 k<=1/4:=vr k;have z:3/4<=s.re:=by linarith
 have ar:(1000:R)<=((k:R)+10)^4:=by
  calc
   (1000:R)<=(11:R)^4:=by norm_num
   _<=((k:R)+10)^4:=oX (by norm_num) (by linarith) 4
 have A:0<T:=oZ (nf _) f
 have as:(1000:R)<=oi T:=by
  have j:((k:R)+10)^4<=oi T:=by rw[<-mn (((k:R)+10)^4)];exact n4 (nf _) f
  linarith
 have D:16<=T:=by
  have E:(2:R)<=oj 1:=by linarith[nB (1:R)]
  calc
   (16:R)=(2:R)^4:=by norm_num
   _<=(oj 1)^4:=oX ms E 4
   _=oj 4:=by rw[<-mI];norm_num
   _<=oj (((k:R)+10)^4):=Real.exp_le_exp.mpr (by linarith)
   _<=T:=f
 have i:1<=T:=by linarith
 obtain⟨a,g⟩:∃a:N,a=⌊T/3⌋₊:=⟨⌊T/3⌋₊,rfl⟩
 have F:‖oD s-∑n∈ot 1 a,(n:C)^(-s)‖<=30:=by rw[g,h];exact tt z y (by rw[<-h];exact D)
 have G:(∑n∈ot 1 a,(n:C)^(-s))=∑n∈ou 1 (a+1),(n:C)^(-s):=by refine n1 ?_ fun _ _=>rfl;ext n;simp only[nY,lg];omega
 obtain⟨α,l⟩:∃α:R,α=2/(2*(k:R)+3):=⟨_,rfl⟩;have H:0<α:=by rw[l];positivity
 have J:α<=1/((k:R)+1):=by
  rw[l,lv (by positivity) (by positivity)]
  linarith
 obtain⟨d,o⟩:∃d:N,d=⌊T^α⌋₊:=⟨_,rfl⟩
 have L:1<=a:=by rw[g];exact la (by norm_num;linarith)
 have M:1<=d:=by rw[o];exact la (by simpa using ky i H.le)
 let e:N:=min a d;have au:1<=e:=le_min L M;have P:e<=a:=jc a d;have Q:e<=d:=kR a d;have S:=gE (fun n:N=>(n:C)^(-s)) (by omega:1<=e+1) (by omega:e+1<=a+1)
 have U:‖∑n∈ou 1 (e+1),(n:C)^(-s)‖<=T^(z4 k/((k:R)+1))*(1+oi T):=by
  have V:(d:R)<=T^α:=by rw[o];exact ma (by positivity)
  have W:∀n∈ou 1 (e+1),‖(n:C)^(-s)‖<=T^(z4 k/((k:R)+1))*(1/(n:R)):=by
   intro n u;have X:1<=n:=(Finset.mem_Ico.mp u).1;have av:n<e+1:=(Finset.mem_Ico.mp u).2;have Y:n<=e:=by omega
   have p:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
   have a0:(1:R)<=(n:R):=by exact_mod_cast X
   have a1:(n:R)<=T^α:=nc (by exact_mod_cast (nc Y Q)) V
   rw[<-nG,na p,fZ]
   calc
    (n:R)^(-s.re)<=(n:R)^(z4 k-1):=n2 a0 (by linarith)
    _=(n:R)^(z4 k)*(1/(n:R)):=by rw[fg p,nX,div_eq_mul_one_div]
    _<=(T^α)^(z4 k)*(1/(n:R)):=oW (m3 p.le a1 t.le) (by positivity)
    _=T^(α*z4 k)*(1/(n:R)):=by rw[<-nA A.le]
    _<=T^(z4 k/((k:R)+1))*(1/(n:R)):=by
     refine oW (n2 i ?_) (by positivity)
     calc
      α*z4 k<=(1/((k:R)+1))*z4 k:=oW J t.le
      _=z4 k/((k:R)+1):=by ring
  have a2:((e+1:N):R)<=T:=by
   have a3:(a:R)<=T/3:=by rw[g];exact ma (by positivity)
   have j:(e:R)<=(a:R):=by exact_mod_cast P
   push_cast;linarith
  calc
   ‖∑n∈ou 1 (e+1),(n:C)^(-s)‖<=∑n∈ou 1 (e+1),‖(n:C)^(-s)‖:=kw _ _
   _<=∑n∈ou 1 (e+1),(T^(z4 k/((k:R)+1))*(1/(n:R))):=nd W
   _=T^(z4 k/((k:R)+1))*∑n∈ou 1 (e+1),(1/(n:R)):=by rw[<-nF]
   _<=T^(z4 k/((k:R)+1))*(1+oi ((e+1:N):R)):=oV (vq (e+1) (by omega)) (by positivity)
   _<=T^(z4 k/((k:R)+1))*(1+oi T):=by
    refine oV ?_ (by positivity)
    have a4:(0:R)<((e+1:N):R):=by positivity
    linarith[n4 a4 a2]
 have a5:‖∑n∈ou (e+1) (a+1),(n:C)^(-s)‖<=48*oi T+48:=by
  by_cases v:a<=d
  ·have q:e=a:=min_eq_left v;rw[q,kK,nH,lz];positivity
  ·have q:e=d:=min_eq_right (le_of_not_ge v);rw[q];let K:N:=2*(⌊oi T⌋₊+1)
   have a6:a+1<=2^K*(d+1):=by
    have a3:(a:R)<=T/3:=by rw[g];exact ma (by positivity)
    have a7:T<=(2:R)^K:=tS i;have a8:(1:R)<=((d+1:N):R):=by exact_mod_cast (show 1<=d+1 by omega)
    have a9:((a+1:N):R)<=((2^K*(d+1):N):R):=by
     calc
      ((a+1:N):R)=(a:R)+1:=by push_cast;rfl
      _<=T/3+1:=by linarith
      _<=T:=by linarith
      _<=(2:R)^K:=a7
      _=(2:R)^K*1:=(mul_one _).symm
      _<=(2:R)^K*((d+1:N):R):=oV a8 (by positivity)
      _=((2^K*(d+1):N):R):=by push_cast;rfl
    exact_mod_cast a9
   have aa:∀c b,d+1<=c->c<a+1->b<=a+1->b<=2*c->‖∑n∈ou c b,(n:C)^(-s)‖<=24:=by
    intro c b ab aw ax ac;have w:1<=c:=by omega
    have ad:(0:R)<(c:R):=by exact_mod_cast (show 0<c by omega)
    have ae:(1:R)<=(c:R):=by exact_mod_cast w
    have af:T^(2/(2*(k:R)+3))<(c:R):=by
     rw[<-l]
     have j:T^α<(d:R)+1:=by rw[o];exact nP (T^α)
     have ag:(d:R)+1<=(c:R):=by
      have:((d+1:N):R)<=(c:R):=by exact_mod_cast ab
      push_cast at this;exact this
     linarith
    have ah:(c:R)<=T/3:=by
     have ai:c<=a:=by omega
     have j:(c:R)<=(a:R):=by exact_mod_cast ai
     have ag:(a:R)<=T/3:=by rw[g];exact ma (by positivity)
     linarith
    have aj:=tm w (s:=s) (by linarith:0<=s.re) (b:=b) (B:=24*(c:R)^(1-6*z4 k)) (by positivity) (fun m ay ak=>by rw[<-h];exact tQ r f af ah (nc ak ac))
    calc
     ‖∑n∈ou c b,(n:C)^(-s)‖<=(c:R)^(-s.re)*(24*(c:R)^(1-6*z4 k)):=aj
     _=24*((c:R)^(-s.re)*(c:R)^(1-6*z4 k)):=by ring
     _=24*(c:R)^(-s.re+(1-6*z4 k)):=by rw[<-nn ad]
     _<=24*1:=by
      refine oV ?_ (by norm_num)
      exact kk ae (by linarith)
     _=24:=mul_one 24
   have az:=tR (fun n:N=>(n:C)^(-s)) 24 (by norm_num) K (d+1) (a+1) (by omega) a6 aa
   have aA:(⌊oi T⌋₊:R)<=oi T:=ma (by positivity)
   have aB:(K:R)<=2*(oi T+1):=by dsimp[K];push_cast;linarith
   linarith
 have al:‖∑n∈ot 1 a,(n:C)^(-s)‖<=T^(z4 k/((k:R)+1))*(1+oi T)+(48*oi T+48):=by rw[G,<-S];exact(mr _ _).trans (nT U a5)
 have am:1<=T^(z4 k/((k:R)+1)):=ky i (by positivity)
 have an:79+49*oi T<=(oi T)^2:=by nlinarith
 have aC:1*(78+48*oi T)<=T^(z4 k/((k:R)+1))*(78+48*oi T):=oW am (by linarith)
 calc
  ‖oD s‖<=‖oD s-∑n∈ot 1 a,(n:C)^(-s)‖+‖∑n∈ot 1 a,(n:C)^(-s)‖:=lh _ _
  _<=30+(T^(z4 k/((k:R)+1))*(1+oi T)+(48*oi T+48)):=nT F al
  _=T^(z4 k/((k:R)+1))*(1+oi T)+1*(78+48*oi T):=by ring
  _<=T^(z4 k/((k:R)+1))*(1+oi T)+T^(z4 k/((k:R)+1))*(78+48*oi T):=by linarith
  _=T^(z4 k/((k:R)+1))*(79+49*oi T):=by ring
  _<=T^(z4 k/((k:R)+1))*(oi T)^2:=oV an (by positivity)
def zg(a:C)(b:R)(c z:C):C:=(b:C)^2-conj (c-a)*(z-a)
def zG(c:C)(a:R)(b z:C):C:=((a:C)*(z-b))/zg c a b z
def zu(a:C)(b:R)(c:List C)(z:C):C:=(c.map (fun d=>zG a b d z)).prod
def xC(c:C)(a:R)(f:C->C)(b z:C):C:=dslope f b z*(zg c a b z/(a:C))
lemma tU{b c z:C}{a:R}(d:0<a)(e:c∈closedBall b (a/2))(f:z∈ball b (3*a/2)):a^2/4<=‖zg b a c z‖:=by
 have g:‖c-b‖<=a/2:=mem_closedBall_iff_norm.mp e;have h:‖z-b‖<3*a/2:=mem_ball_iff_norm.mp f
 have i:‖conj (c-b)*(z-b)‖<=(3/4:R)*a^2:=by
  rw[nh,kQ]
  calc
   ‖c-b‖*‖z-b‖<=(a/2)*(3*a/2):=n3 g h.le (oY _) (by positivity)
   _=(3/4:R)*a^2:=by ring
 have j:‖((a:C)^2)‖=a^2:=by rw[kl,n5,nN d.le]
 have k:‖((a:C)^2)‖<=‖zg b a c z‖+‖conj (c-b)*(z-b)‖:=by dsimp[zg];exact lh _ _
 linarith
lemma x6{b c z:C}{a:R}(d:0<a)(e:c∈closedBall b (a/2))(f:z∈ball b (3*a/2)):zg b a c z≠0:=by have g:=tU d e f;exact norm_pos_iff.mp (oZ (by positivity) g)
lemma tV{b c z:C}{a:R}(d:0<a)(f:c∈closedBall b (a/2))(g:z∈closedBall b (a/2)):‖conj (c-b)/zg b a c z‖<=2/(3*a):=by
 have e:‖c-b‖<=a/2:=mem_closedBall_iff_norm.mp f;have h:‖z-b‖<=a/2:=mem_closedBall_iff_norm.mp g
 have j:‖conj (c-b)*(z-b)‖<=a^2/4:=by
  rw[nh,kQ]
  calc
   ‖c-b‖*‖z-b‖<=(a/2)*(a/2):=n3 e h (oY _) (by positivity)
   _=a^2/4:=by ring
 have k:‖((a:C)^2)‖=a^2:=by rw[kl,n5,nN d.le]
 have l:‖((a:C)^2)‖<=‖zg b a c z‖+‖conj (c-b)*(z-b)‖:=by dsimp[zg];exact lh _ _
 have i:(3/4:R)*a^2<=‖zg b a c z‖:=by linarith
 rw[mW,kQ]
 calc
  ‖c-b‖/‖zg b a c z‖<=(a/2)/((3/4:R)*a^2):=mV (by positivity) e (by positivity) i
  _=2/(3*a):=by field_simp[d.ne'];ring
lemma tW{b c z:C}{a:R}(e:0<a)(f:c∈closedBall b (a/2))(g:z∈sphere b a):‖zG b a c z‖=1:=by
 have d:‖z-b‖=a:=mem_sphere_iff_norm.mp g
 have h:z∈ball b (3*a/2):=by rw[lw,d];linarith
 have i:zg b a c z≠0:=x6 e f h
 have j:(z-b)*conj (z-b)=(a:C)^2:=by
  have k:∀w:C,w*conj w=((‖w‖^2:R):C):=by
   intro w;apply kP
   ·simp[jy,mX]
   ·rw[FA];simp[F1];ring
  rw[k (z-b),d];push_cast;rfl
 have l:zg b a c z=(z-b)*conj (z-c):=by dsimp[zg];rw[<-j];simp only[map_sub];ring
 have m:‖zg b a c z‖=a*‖z-c‖:=by rw[l,nh,d,kQ]
 have o:‖(a:C)*(z-c)‖=a*‖z-c‖:=by rw[nh,n5,nN e.le]
 rw[zG,mW,o,<-m];exact Gf (norm_ne_zero_iff.mpr i)
lemma tX{b c:C}{a:R}(d:0<a)(e:c∈closedBall b (a/2)):‖zG b a c b‖<=1/2:=by
 have f:‖c-b‖<=a/2:=mem_closedBall_iff_norm.mp e;have g:zG b a c b=((a:C)*(b-c))/((a:C)^2):=by simp[zG,zg]
 rw[g,mW,nh,kl,n5,nN d.le,fG]
 calc
  a*‖c-b‖/a^2=‖c-b‖/a:=by field_simp[d.ne']
  _<=(a/2)/a:=ns f d.le
  _=1/2:=by field_simp[d.ne']
lemma tY{c a z:C}{b:R}{f:C->C}(d:0<b)(e:a∈closedBall c (b/2))(g:z∈ball c (3*b/2))(i:f a=0):xC c b f a z*zG c b a z=f z:=by
 have j:(b:C)≠0:=Complex.ofReal_ne_zero.mpr d.ne';have k:zg c b a z≠0:=x6 d e g
 have l:(z-a)*dslope f a z=f z:=by have h:=sub_smul_dslope f a z;rw[lX,i,sub_zero] at h;exact h
 calc
  xC c b f a z*zG c b a z=(dslope f a z*(zg c b a z/(b:C)))*(((b:C)*(z-a))/zg c b a z):=rfl
  _=(z-a)*dslope f a z:=by field_simp[j,k]
  _=f z:=l
lemma tZ{a c:C}{b d:R}{f:C->C}(k:0<b)(l:b<d)(e:c∈closedBall a (b/2))(g:oK C f (ball a d)):oK C (xC a b f c) (ball a d):=by
 have h:c∈ball a d:=by rw[lw];linarith[mem_closedBall_iff_norm.mp e]
 have i:oK C (dslope f c) (ball a d):=(m8 (isOpen_ball.mem_nhds h)).mpr g
 have j:oL C (fun z:C=>zg a b c z/(b:C)):=by dsimp[zg];exact(((differentiable_id.sub_const a).const_mul (conj (c-a))).const_sub ((b:C)^2)).div_const (b:C)
 exact i.mul j.differentiableOn
lemma vs{a:C}{b c M:R}{f:C->C}(d:0<b)(g:b<c)(h:oK C f (ball a c))(i:∀z∈sphere a b,‖f z‖<=M):∀z∈closedBall a b,‖f z‖<=M:=by have j:DiffContOnCl C f (ball a b):=h.diffContOnCl_ball (closedBall_subset_ball g);intro z e;rw[<-closure_ball a d.ne'] at e;refine kW isBounded_ball j ?_ e;rw[frontier_ball a d.ne'];exact i
lemma s0{a:C}{b d M:R}(h:0<b)(k:b<d)(y:d<=3*b/2):∀(i:N) {f:C->C},oK C f (ball a d)->f a≠0->(∀z∈sphere a b,‖f z‖<=M)->M<(2:R)^i*‖f a‖->∃(r:List C) (g:C->C),(∀j∈r,j∈closedBall a (b/2))/\oK C g (ball a d)/\(∀z∈closedBall a b,‖g z‖<=M)/\(∀z∈closedBall a (b/2),g z≠0)/\(2:R)^r.length*‖f a‖<=‖g a‖/\∀z∈ball a d,f z=g z*zu a b r z:=by
 intro i;induction i with
 |zero=>
  intro f l _ o s;have Y:‖f a‖<=M:=vs h k l o a (lW h.le);rw[g8,one_mul] at s;linarith
 |succ i ih=>
  intro f l A o s;by_cases u:∃j∈closedBall a (b/2),f j=0
  ·obtain⟨j,m,B⟩:=u;let e:C->C:=xC a b f j;have D:oK C e (ball a d):=tZ h k m l
   have t:∀z∈ball a d,e z*zG a b j z=f z:=fun z c=>
    tY h m (j5 y c) B
   have E:∀z∈sphere a b,‖e z‖<=M:=by
    intro z c
    have F:z∈ball a d:=by rw[lw,mem_sphere_iff_norm.mp c];exact k
    have p:=congrArg norm (t z F);rw[nh,tW h m c,mul_one] at p;rw[p];exact o z c
   have v:2*‖f a‖<=‖e a‖:=by have G:a∈ball a d:=mem_ball_self (mb h k);have p:=congrArg norm (t a G);rw[nh] at p;have a0:=oV (tX h m) (oY (e a));linarith
   have a1:0<‖f a‖:=norm_pos_iff.mpr A;have H:e a≠0:=norm_pos_iff.mp (by linarith)
   have J:M<(2:R)^i*‖e a‖:=by
    calc
     M<(2:R)^(i+1)*‖f a‖:=s
     _=(2:R)^i*(2*‖f a‖):=by rw[pow_succ];ring
     _<=(2:R)^i*‖e a‖:=oV v (by positivity)
   obtain⟨q,g,K,L,P,Q,S,T⟩:=ih D H E J;refine⟨j::q,g,?_,L,P,Q,?_,?_⟩
   ·intro w U;rcases List.mem_cons.mp U with rfl|V
    ·exact m
    ·exact K w V
   ·simp only[k3,pow_succ]
    calc
     (2:R)^q.length*2*‖f a‖=(2:R)^q.length*(2*‖f a‖):=by ring
     _<=(2:R)^q.length*‖e a‖:=oV v (by positivity)
     _<=‖g a‖:=S
   ·intro z c;rw[<-t z c,T z c];simp only[zu,mv,kD];ring
  ·have W:∀z∈closedBall a (b/2),f z≠0:=fun z c X=>u ⟨z,c,X⟩;refine⟨[],f,by simp,l,vs h k l o,W,by simp,fun z _=>by simp[zu]⟩
lemma s1{a:C}{b e M:R}{f:C->C}(j:0<b)(k:b<e)(l:oK C f (ball a e))(i:f a≠0)(m:∀z∈sphere a b,‖f z‖<=M):let d:=min e (3*b/2);∃(h:List C) (g:C->C),(∀ρ∈h,ρ∈closedBall a (b/2))/\oK C g (ball a d)/\(∀z∈closedBall a b,‖g z‖<=M)/\(∀z∈closedBall a (b/2),g z≠0)/\(2:R)^h.length*‖f a‖<=‖g a‖/\∀z∈ball a d,f z=g z*zu a b h z:=by
 dsimp only;set d:R:=min e (3*b/2);have o:b<d:=Gn k (by linarith)
 have p:d<=3*b/2:=kR _ _;have q:d<=e:=jc _ _;have r:0<‖f a‖:=norm_pos_iff.mpr i;let c:N:=⌊M/‖f a‖⌋₊+1
 have s:M<(2:R)^c*‖f a‖:=by
  have t:M/‖f a‖<(c:R):=by dsimp[c];push_cast;exact nP (M/‖f a‖)
  have u:(c:R)<=(2:R)^c:=by exact_mod_cast (Nat.lt_two_pow_self (n:=c)).le
  exact(g3 r).mp (oZ t u)
 exact s0 j o p c (l.mono (j5 q)) i m s
lemma s2{a:C}{b h M:R}{g:C->C}(i:0<b)(ae:b<h)(j:oK C g (ball a h))(p:∀z∈closedBall a b,‖g z‖<=M)(k:∀z∈closedBall a (b/2),g z≠0):∀z∈closedBall a (b/4),‖oG g z‖<=(48/b)*(oi (M/‖g a‖)+1):=by
 have q:a∈ball a (b/2):=mem_ball_self (by positivity)
 have G:g a≠0:=k a (kr q);have l:0<‖g a‖:=norm_pos_iff.mpr G;have r:‖g a‖<=M:=p a (lW i.le);have af:0<M:=oZ l r;have ag:0<=oi (M/‖g a‖):=nC ((jj l).mpr r);let B:R:=oi (M/‖g a‖)+1;have J:0<B:=by dsimp[B];linarith
 have m:ball a (b/2)⊆ball a h:=j5 (by linarith)
 have K:oK C (fun z=>oH g z/g z) (ball a (b/2)):=((j.deriv isOpen_ball).mono m).div (j.mono m) (fun z c=>k z (kr c));obtain⟨H,s,o⟩:=(DifferentiableOn.isExactOn_ball K).with_val_at a 0
 have t:oK C H (ball a (b/2)):=fun z c=>
  (o z c).differentiableAt.differentiableWithinAt
 let e:C->C:=fun z=>g z*oq (-H z)
 have v:∀z∈ball a (b/2),oJ e 0 z:=by
  intro z c;have L:oU C g z:=j.differentiableAt (isOpen_ball.mem_nhds (m c));have P:oJ g (oH g z) z:=L.hasDerivAt;have Q:oJ (fun w=>oq (-H w)) (oq (-H z)*-(oH g z/g z)) z:=(o z c).neg.cexp;have S:=P.mul Q;convert S using 1<;>try rfl
  have T:g z≠0:=k z (kr c);field_simp[T];ring
 have U:oK C e (ball a (b/2)):=fun z c=>
  (v z c).differentiableAt.differentiableWithinAt
 have V:∀z∈ball a (b/2),(H z).re<=B:=by
  intro z c;have W:=isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a (b/2)).isPreconnected U (fun w f=>(v w f).deriv) c q
  have X:e a=g a:=by dsimp[e];rw[s,neg_zero,kz,mul_one]
  have Y:g z=g a*oq (H z):=by
   calc
    g z=g z*(oq (-H z)*oq (H z)):=by rw[<-l0,F4,kz,mul_one]
    _=e z*oq (H z):=by dsimp[e];ring
    _=g a*oq (H z):=by rw[W,X]
  have ah:‖g z‖=‖g a‖*oj (H z).re:=by rw[Y,nh,mJ]
  have ai:‖g z‖<=M:=p z (kr (j5 (by linarith) c))
  have a0:oj (H z).re<=M/‖g a‖:=by rw[ny l,mul_comm];linarith
  have aj:(H z).re<=oi (M/‖g a‖):=by rw[<-mn (H z).re];exact n4 (nf _) a0
  dsimp[B];linarith
 have a1:∀u∈closedBall a (3*b/8),‖H u‖<=6*B:=by
  intro u d;let F:C->C:=fun w=>H (a+w)
  have y:∀w∈ball (0:C) (b/2),a+w∈ball a (b/2):=by intro w f;rw[lw,ij];exact mem_ball_zero_iff.mp f
  have a2:oK C F (ball 0 (b/2)):=t.comp (differentiable_id.const_add a).differentiableOn y
  have a3:Set.MapsTo F (ball 0 (b/2)) {z:C|z.re<=B}:=fun w f=>
   V (a+w) (y w f)
  have a4:F 0=0:=by dsimp[F];rw[add_zero,s]
  let w:C:=u-a;have a5:‖w‖<=3*b/8:=mem_closedBall_iff_norm.mp d
  have a6:w∈ball (0:C) (b/2):=by rw[mem_ball_zero_iff];linarith
  have A:=Complex.borelCaratheodory_zero J a2 a3 (by positivity) a6 a4
  have a7:F w=H u:=by dsimp[F,w];congr 1;ring
  rw[a7] at A;have a8:b/8<=b/2-‖w‖:=by linarith
  calc
   ‖H u‖<=2*B*‖w‖/(b/2-‖w‖):=A
   _<=(2*B*(3*b/8))/(b/8):=mV (by positivity) (oV a5 (by positivity)) (by positivity) a8
   _=6*B:=by field_simp[i.ne'];ring
 intro z c;have a9:‖z-a‖<=b/4:=mem_closedBall_iff_norm.mp c
 have D:closedBall z (b/8)⊆closedBall a (3*b/8):=by
  intro u d;rw[j6] at d ⊢
  calc
   ‖u-a‖=‖(u-z)+(z-a)‖:=by congr 1;ring
   _<=‖u-z‖+‖z-a‖:=mr _ _
   _<=b/8+b/4:=nT d a9
   _=3*b/8:=by ring
 have E:closedBall z (b/8)⊆ball a (b/2):=fun u d=>by rw[lw];linarith[mem_closedBall_iff_norm.mp (D d)]
 have aa:DiffContOnCl C H (ball z (b/8)):=t.diffContOnCl_ball E;have ab:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity:0<b/8) aa (fun u d=>a1 u (D (sphere_subset_closedBall d)))
 have ac:z∈ball a (b/2):=E (lW (by positivity))
 have ad:oH H z=oG g z:=by rw[(o z ac).deriv,mS]
 rw[<-ad]
 calc
  ‖oH H z‖<=(6*B)/(b/8):=ab
  _=(48/b)*B:=by field_simp[i.ne'];ring
lemma wr{c b z:C}{a:R}(e:0<a)(f:b∈closedBall c (a/2))(g:z∈ball c (3*a/2)):oJ (zG c a b) (((a:C)*zg c a b z+((a:C)*(z-b))*conj (b-c))/(zg c a b z)^2) z:=by
 have h:zg c a b z≠0:=x6 e f g
 have i:oJ (fun w:C=>(a:C)*(w-b)) (a:C) z:=by have d:=((lk z).sub_const b).const_mul (a:C);rw[mul_one] at d;exact d
 have j:oJ (zg c a b) (-conj (b-c)) z:=by
  have d:=((lk z).sub_const c).const_mul (conj (b-c));have k:=(i9 z ((a:C)^2)).sub d;convert k using 1<;>try rfl
  all_goals ring
 have l:=i.div j h;convert l using 1<;>try rfl
 all_goals ring
lemma s3{c a z:C}{b:R}(d:0<b)(e:a∈closedBall c (b/2))(f:z∈ball c (3*b/2))(g:z≠a):oG (zG c b a) z=1/(z-a)+conj (a-c)/zg c b a z:=by have h:(b:C)≠0:=Complex.ofReal_ne_zero.mpr d.ne';have i:zg c b a z≠0:=x6 d e f;have j:z-a≠0:=sub_ne_zero.mpr g;rw[mS,(wr d e f).deriv,zG];field_simp[h,i,j]
lemma vt{b z:C}{a:R}(g:0<a)(h:z∈ball b (3*a/2))(d:List C)(f:∀c∈d,c∈closedBall b (a/2)):oU C (zu b a d) z:=by
 induction d with
 |nil=>
  have e:zu b a []=fun _=>(1:C):=rfl;rw[e];exact iI 1
 |cons c d ih=>
  have i:c∈closedBall b (a/2):=f c md;have j:=ih (fun w k=>f w (nQ c k));have e:zu b a (c::d)=fun w=>zG b a c w*zu b a d w:=rfl;rw[e];exact(wr g i h).differentiableAt.mul j
lemma s4{a z:C}{b:R}(e:0<b)(f:z∈ball a (3*b/2))(d:List C)(h:∀c∈d,c∈closedBall a (b/2))(o:zu a b d z≠0):oG (zu a b d) z=(d.map (fun c=>1/(z-c))).sum+(d.map (fun c=>conj (c-a)/zg a b c z)).sum:=by
 induction d with
 |nil=>
  have g:zu a b []=fun _=>(1:C):=rfl;rw[g,logDeriv_const];simp
 |cons c d ih=>
  have i:c∈closedBall a (b/2):=h c md;have j:∀w∈d,w∈closedBall a (b/2):=fun w p=>h w (nQ c p);have k:zG a b c z*zu a b d z≠0:=o;have l:zG a b c z≠0:=lu k;have m:zu a b d z≠0:=mY k
  have q:z≠c:=by intro r;apply l;simp[zG,r]
  have g:zu a b (c::d)=fun w=>zG a b c w*zu a b d w:=rfl;rw[g];have s:=FB z l m (wr e i f).differentiableAt (vt e f d j);rw[s,s3 e i f q,ih j m];simp only[mv,lC];ring
lemma s5{b z:C}{a:R}(e:0<a)(g:z∈ball b (3*a/2))(c:List C)(f:∀d∈c,d∈closedBall b (a/2)):zu b a c z=0<->z∈c:=by
 induction c with
 |nil=> simp[zu]
 |cons d c ih=>
  have h:d∈closedBall b (a/2):=f d md;have i:∀w∈c,w∈closedBall b (a/2):=fun w j=>f w (nQ d j);have k:zg b a d z≠0:=x6 e h g;have l:(a:C)≠0:=Complex.ofReal_ne_zero.mpr e.ne';have m:zu b a (d::c) z=zG b a d z*zu b a c z:=rfl;rw[m,f0,ih i,List.mem_cons];refine or_congr ?_ Iff.rfl;rw[zG,div_eq_zero_iff,f0];constructor
  ·rintro((o|p)|q)
   ·exact False.elim (l o)
   ·exact sub_eq_zero.mp p
   ·exact False.elim (k q)
  ·intro r;exact Or.inl (Or.inr (sub_eq_zero.mpr r))
lemma vu:(1/2:R)<=oi 2:=by
 have a:oj (1/2:R)<=2:=by
  have b:(1/2:R)<=oj (-(1/2:R)):=by linarith[nB (-(1/2:R))]
  have c:=oW b (nf (1/2:R)).le;rw[<-mA,F4,Real.exp_zero] at c;linarith
 rw[<-mn (1/2:R)];exact n4 (nf _) a
lemma vv{α:Type*}(l:List α)(a:α->C){b:R}(c:0<=b)(h:∀x∈l,‖a x‖<=b):‖(l.map a).sum‖<=(l.length:R)*b:=by
 induction l with
 |nil=> simp
 |cons x xs ih=>
  have d:‖a x‖<=b:=h x md;have e:‖(xs.map a).sum‖<=(xs.length:R)*b:=ih (fun y f=>h y (nQ x f));have _:=c;simp only[mv,lC,k3,mz,l8]
  calc
   ‖a x+(xs.map a).sum‖<=‖a x‖+‖(xs.map a).sum‖:=mr _ _
   _<=b+(xs.length:R)*b:=nT d e
   _=((xs.length:R)+1)*b:=by ring
lemma vw(l:List C)(a:C->C)(h:∀x∈l,0<=(a x).re):0<=((l.map a).sum).re:=by
 induction l with
 |nil=>simp
 |cons x xs ih=>
  simp only[mv,lC,jO];exact fD (h x md) (ih (fun y b=>h y (nQ x b)))
lemma s6(l:List C)(a:C->C){x₀:C}(c:x₀∈l)(h:∀x∈l,0<=(a x).re):(a x₀).re<=((l.map a).sum).re:=by
 induction l with
 |nil=>simp at c
 |cons x xs ih=>
  simp only[mv,lC,jO];rcases List.mem_cons.mp c with rfl|d
  ·have e:=vw xs a (fun y b=>h y (nQ x₀ b));linarith
  ·have f:0<=(a x).re:=h x md;have g:=ih d (fun y b=>h y (nQ x b));linarith
lemma ws{a:C}{c m M:R}{f:C->C}(e:0<c)(s:c< m)(Q:oK C f (ball a m))(t:f a≠0)(S:∀z∈sphere a c,‖f z‖<=M):∃d:List C,(∀b∈d,b∈closedBall a (c/2))/\(∀b∈closedBall a (c/2),f b=0<->b∈d)/\(2:R)^d.length*‖f a‖<=M/\(d.length:R)<=2*oi (M/‖f a‖)/\∀z∈closedBall a (c/4),f z≠0->‖oG f z-(d.map (fun b=>1/(z-b))).sum‖<=(50/c)*(oi (M/‖f a‖)+1):=by
 set i:R:=min m (3*c/2);have T:c< i:=Gn s (by linarith)
 have u:i<=3*c/2:=kR _ _;obtain⟨d,g,h,v,y,A,B,o⟩:=s1 e s Q t S;have j:0<‖f a‖:=norm_pos_iff.mpr t;have U:‖g a‖<=M:=y a (lW e.le);have k:(2:R)^d.length*‖f a‖<=M:=B.trans U;have D:0<M:=oZ (by positivity) k
 have E:(d.length:R)<=2*oi (M/‖f a‖):=by
  have V:(2:R)^d.length<=M/‖f a‖:=(ny j).mpr k;have W:=n4 (by positivity) V
  rw[mB] at W;have X:(1/2:R)<=oi 2:=vu;have ag:(d.length:R)*(1/2:R)<=(d.length:R)*oi 2:=oV X (n6 _);linarith
 have Y:∀b∈closedBall a (c/2),f b=0<->b∈d:=by
  intro b F
  have G:b∈ball a i:=by rw[lw];linarith[mem_closedBall_iff_norm.mp F]
  have a0:b∈ball a (3*c/2):=j5 u G;rw[o b G,f0];have a1:g b≠0:=A b F;simp only[a1,false_or];exact s5 e a0 d h
 refine⟨d,h,Y,k,E,?_⟩;intro z p a2
 have l:z∈ball a i:=by rw[lw];linarith[mem_closedBall_iff_norm.mp p]
 have H:z∈ball a (3*c/2):=j5 u l;have a3:z∈closedBall a (c/2):=gh (by linarith) p
 have J:f z=g z*zu a c d z:=o z l;have K:g z*zu a c d z≠0:=J ▸ a2;have a4:g z≠0:=lu K;have L:zu a c d z≠0:=mY K;have a5:f=ᶠ[𝓝 z] (g*zu a c d):=Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds l) (fun w a6=>o w a6)
 have a7:oG f z=oG g z+oG (zu a c d) z:=by rw[mS,a5.deriv_eq,J,<-Pi.mul_apply,<-mS];exact FB z a4 L (v.differentiableAt (isOpen_ball.mem_nhds l)) (vt e H d h)
 rw[a7,s4 e H d h L];have a8:(oG g z+((d.map (fun b=>1/(z-b))).sum+(d.map (fun b=>conj (b-a)/zg a c b z)).sum))-(d.map (fun b=>1/(z-b))).sum=oG g z+(d.map (fun b=>conj (b-a)/zg a c b z)).sum:=by ring
 rw[a8]
 have a9:‖oG g z‖<=(48/c)*(oi (M/‖f a‖)+1):=by
  have q:=s2 e T v y A z p
  have P:‖f a‖<=‖g a‖:=by
   have r:(1:R)<=(2:R)^d.length:=lQ (by norm_num:(1:R)<=2)
   calc
    ‖f a‖=1*‖f a‖:=(one_mul _).symm
    _<=(2:R)^d.length*‖f a‖:=oW r (oY _)
    _<=‖g a‖:=B
  have aa:0<‖g a‖:=oZ j P;have ah:oi (M/‖g a‖)<=oi (M/‖f a‖):=n4 (lS D aa) (ng D.le j P);exact q.trans (oV (by linarith) (by positivity))
 have ab:‖(d.map (fun b=>conj (b-a)/zg a c b z)).sum‖<=(2/c)*(oi (M/‖f a‖)+1):=by
  have ac:=vv d (fun b=>conj (b-a)/zg a c b z) (b:=2/(3*c)) (by positivity) (fun b ad=>tV e (h b ad) a3)
  have ae:0<=oi (M/‖f a‖):=by
   have r:(1:R)<=(2:R)^d.length:=lQ (by norm_num:(1:R)<=2)
   have af:‖f a‖<=M:=by
    calc
     ‖f a‖=1*‖f a‖:=(one_mul _).symm
     _<=(2:R)^d.length*‖f a‖:=oW r (oY _)
     _<=M:=k
   exact nC ((jj j).mpr af)
  calc
   ‖(d.map (fun b=>conj (b-a)/zg a c b z)).sum‖<=(d.length:R)*(2/(3*c)):=ac
   _<=(2*oi (M/‖f a‖))*(2/(3*c)):=oW E (by positivity)
   _=(4/(3*c))*oi (M/‖f a‖):=by ring
   _<=(2/c)*(oi (M/‖f a‖)+1):=by
    have q:4/(3*c)<=2/c:=by
     rw[lv (by positivity) e]
     linarith
    calc
     (4/(3*c))*oi (M/‖f a‖)<=(2/c)*oi (M/‖f a‖):=oW q ae
     _<=(2/c)*(oi (M/‖f a‖)+1):=oV (by linarith) (by positivity)
 calc
  ‖oG g z+(d.map (fun b=>conj (b-a)/zg a c b z)).sum‖<=‖oG g z‖+‖(d.map (fun b=>conj (b-a)/zg a c b z)).sum‖:=mr _ _
  _<=(48/c)*(oi (M/‖f a‖)+1)+(2/c)*(oi (M/‖f a‖)+1):=nT a9 ab
  _=(50/c)*(oi (M/‖f a‖)+1):=by ring
lemma s7{a z:C}{c g M d:R}{f:C->C}(m:0<c)(o:c<g)(p:oK C f (ball a g))(h:f a≠0)(q:∀w∈sphere a c,‖f w‖<=M)(i:z∈closedBall a (c/4))(r:0<d)(j:∀b∈closedBall a (c/2),f b=0->d<=‖z-b‖):‖oG f z‖<=(2/d+50/c)*(oi (M/‖f a‖)+1):=by
 obtain⟨e,s,t,u,v,y⟩:=ws m o p h q
 have A:f z≠0:=by
  intro B;have D:z∈closedBall a (c/2):=gh (by linarith) i
  have E:=j z D B;rw[ls,lz] at E;linarith
 have F:=y z i A
 have G:‖(e.map (fun b=>1/(z-b))).sum‖<=(2/d)*(oi (M/‖f a‖)+1):=by
  have H:=vv e (fun b=>1/(z-b)) (b:=1/d) (by positivity) (fun b k=>by have l:=s b k;have J:=(t b l).mpr k;rw[mW,il];exact np r (j b l J))
  have K:0<‖f a‖:=norm_pos_iff.mpr h
  have Q:0<=oi (M/‖f a‖):=by
   have L:(1:R)<=(2:R)^e.length:=lQ (by norm_num:(1:R)<=2)
   have P:‖f a‖<=M:=by
    calc
     ‖f a‖=1*‖f a‖:=(one_mul _).symm
     _<=(2:R)^e.length*‖f a‖:=oW L (oY _)
     _<=M:=u
   exact nC ((jj K).mpr P)
  calc
   ‖(e.map (fun b=>1/(z-b))).sum‖<=(e.length:R)*(1/d):=H
   _<=(2*oi (M/‖f a‖))*(1/d):=oW v (by positivity)
   _=(2/d)*oi (M/‖f a‖):=by ring
   _<=(2/d)*(oi (M/‖f a‖)+1):=oV (by linarith) (by positivity)
 calc
  ‖oG f z‖<=‖oG f z-(e.map (fun b=>1/(z-b))).sum‖+‖(e.map (fun b=>1/(z-b))).sum‖:=lh _ _
  _<=(50/c)*(oi (M/‖f a‖)+1)+(2/d)*(oi (M/‖f a‖)+1):=nT F G
  _=(2/d+50/c)*(oi (M/‖f a‖)+1):=by ring
lemma s8{a:C}{c g M:R}{f:C->C}(m:0<c)(o:c<g)(p:oK C f (ball a g))(h:f a≠0)(q:∀w∈sphere a c,‖f w‖<=M)(r:∀b∈closedBall a (c/2),f b=0->b.re<=a.re):((-oG f a).re<=(50/c)*(oi (M/‖f a‖)+1))/\(∀e∈closedBall a (c/2),f e=0->(-oG f a).re<=-((1/(a-e)).re)+(50/c)*(oi (M/‖f a‖)+1)):=by
 obtain⟨d,s,i,_,_,t⟩:=ws m o p h q;have u:a∈closedBall a (c/4):=lW (by positivity)
 have B:=t a u h
 have D:(-oG f a).re+((d.map (fun b=>1/(a-b))).sum).re<=(50/c)*(oi (M/‖f a‖)+1):=by
  have v:(-(oG f a-(d.map (fun b=>1/(a-b))).sum)).re<=‖-(oG f a-(d.map (fun b=>1/(a-b))).sum)‖:=(mq _).trans (nq _);rw[lB] at v
  have E:(-(oG f a-(d.map (fun b=>1/(a-b))).sum)).re=(-oG f a).re+((d.map (fun b=>1/(a-b))).sum).re:=by simp only[neg_sub,F0,fZ];ring
  linarith
 have j:∀b∈d,0<=(1/(a-b)).re:=by intro b k;have l:=s b k;have F:b.re<=a.re:=r b l ((i b l).mpr k);rw[lm,F5,F0];exact mZ (by linarith) (jE _)
 constructor
 ·have G:=vw d (fun b=>1/(a-b)) j;linarith
 ·intro e y z;have A:e∈d:=(i e y).mp z;have H:=s6 d (fun b=>1/(a-b)) A j;linarith
lemma wt{s:C}(d:1<s.re):‖oD s‖<=2+1/(s.re-1):=by
 set x:R:=s.re;have a:1<x:=d;have b:0<x:=mb mf a
 have e:∀n:N,‖(1:C)/((n:C)+1)^s‖=1/((n:R)+1)^x:=by
  intro n;have g:(0:R)<(n:R)+1:=by positivity
  have c:((n:C)+1)=(((n:R)+1:R):C):=by push_cast;rfl
  rw[mW,il,c,na g]
 have i:oP (fun n:N=>1/((n:R)+1)^x):=by have j:oP (fun n:N=>1/(n:R)^x):=Real.summable_one_div_nat_rpow.mpr a;have k:oP (fun n:N=>1/((n+1:N):R)^x):=(mg 1).mpr j;exact k.congr fun n=>by push_cast;rfl
 have l:oP (fun n:N=>‖(1:C)/((n:C)+1)^s‖):=by simp_rw[e];exact i
 have m:‖oD s‖<=∑' n:N,1/((n:R)+1)^x:=by
  rw[mP d]
  calc
   ‖∑' n:N,(1:C)/((n:C)+1)^s‖<=∑' n:N,‖(1:C)/((n:C)+1)^s‖:=ll l
   _=∑' n:N,1/((n:R)+1)^x:=kX e
 have o:(∑' n:N,1/((n:R)+1)^x)=‖oD (x:C)‖:=by
  have p:=mP (s:=(x:C)) (by simpa using a)
  have q:∀n:N,(1:C)/((n:C)+1)^(x:C)=((1/((n:R)+1)^x:R):C):=by
   intro n;have r:(0:R)<=(n:R)+1:=by positivity
   have c:((n:C)+1)=(((n:R)+1:R):C):=by push_cast;rfl
   rw[c,<-mF r];push_cast;rfl
  have t:0<=∑' n:N,1/((n:R)+1)^x:=iz fun _=>by positivity
  rw[p,kX q,<-ii,n5,nN t]
 have u:‖oD (x:C)‖<=2+1/(x-1):=by
  have v:(x:C)≠1:=by intro h;have:x=1:=Complex.ofReal_inj.mp h;linarith
  have f:=xz (a:=1) nM (s:=(x:C)) (by simpa using b) v
  simp only[fO,g9,l8,fs,Real.one_rpow,lU] at f
  have w:‖(x:C)-1‖=x-1:=by
   have:(x:C)-1=((x-1:R):C):=by push_cast;rfl
   rw[this,n5,nN (by linarith)]
  have y:‖(x:C)‖=x:=by rw[n5,nN b.le]
  rw[w,y,mul_one,Gf b.ne'] at f
  calc
   ‖oD (x:C)‖<=‖oD (x:C)-1‖+‖(1:C)‖:=lh _ _
   _<=(1/(x-1)+1)+1:=by rw[il];linarith
   _=2+1/(x-1):=by ring
 exact m.trans (o.le.trans u)
lemma wu{s:C}(u:1<s.re)(v:s.re<=2):(s.re-1)/3<=‖oD s‖:=by
 set d:R:=s.re-1;have a:0<d:=by dsimp[d];linarith
 have w:d<=1:=by dsimp[d];linarith
 let y:R:=s.im
 have h:(1:C)+(d:C)+I*(y:C)=s:=by
  apply kP
  ·simp[d]
  ·simp[y]
 have c:=DirichletCharacter.norm_LSeries_product_ge_one (N:=1) (1:DirichletCharacter C 1) a y;have i:((1:DirichletCharacter C 1)^2)=1:=Ga 2;rw[i] at c;have j:LSeries (fun n:N=>((1:DirichletCharacter C 1) n:C))=LSeries 1:=DirichletCharacter.LSeries_modOne_eq;rw[j] at c;have f:1<((1:C)+(d:C)).re:=by simp[a]
 have k:1<((1:C)+(d:C)+I*(y:C)).re:=by simp[a]
 have g:1<((1:C)+(d:C)+2*I*(y:C)).re:=by simp[a]
 rw[jV f,jV k,jV g,h,nh,nh,kl,kl] at c
 have l:‖oD ((1:C)+(d:C))‖<=3/d:=by
  have b:=wt f;have e:((1:C)+(d:C)).re-1=d:=by simp
  rw[e] at b
  have m:(2:R)<=2/d:=by rw[ny a];linarith
  calc
   ‖oD ((1:C)+(d:C))‖<=2+1/d:=b
   _<=2/d+1/d:=by linarith
   _=3/d:=by ring
 have o:‖oD ((1:C)+(d:C)+2*I*(y:C))‖<=3/d:=by
  have b:=wt g;have e:((1:C)+(d:C)+2*I*(y:C)).re-1=d:=by simp
  rw[e] at b
  have m:(2:R)<=2/d:=by rw[ny a];linarith
  calc
   ‖oD ((1:C)+(d:C)+2*I*(y:C))‖<=2+1/d:=b
   _<=2/d+1/d:=by linarith
   _=3/d:=by ring
 have p:(1:R)^4<=((3/d)*‖oD s‖)^4:=by
  calc
   (1:R)^4=1:=Ga 4
   _<=‖oD ((1:C)+(d:C))‖^3*‖oD s‖^4*‖oD ((1:C)+(d:C)+2*I*(y:C))‖:=c
   _<=((3/d)^3*‖oD s‖^4)*(3/d):=by
    refine n3 ?_ o (oY _) (by positivity)
    exact oW (oX (oY _) l 3) (by positivity)
   _=((3/d)*‖oD s‖)^4:=by ring
 have q:1<=(3/d)*‖oD s‖:=fh (by norm_num:4≠0) (by positivity) p
 have r:=oV q a.le;have t:d*((3/d)*‖oD s‖)=3*‖oD s‖:=by field_simp[a.ne']
 rw[mul_one,t] at r;linarith
lemma s9{a:C}{b:R}(f:b< |a.im|):oK C oD (ball a b):=by
 intro z c;refine(nZ ?_).differentiableWithinAt;intro d;rw[d,lw] at c
 have g:|a.im|<=‖(1:C)-a‖:=by have e:=nx ((1:C)-a);simpa using e
 linarith
lemma vx:∃C_pole:R,0<C_pole/\∀d:R,0<d->d<=1/2->(-oG oD ((1+d:R):C)).re<=1/d+C_pole:=by
 have e:∀x∈Icc (1:R) (3/2),oE (x:C)≠0:=by
  intro x f;rcases jW f.1 with j|A
  ·rw[<-j,jh,riemannZeta₁_one];exact G0
  ·have k:(x:C)≠1:=by
    intro h;have:x=1:=Complex.ofReal_inj.mp h;linarith
   have g:oD (x:C)≠0:=n9 (by simpa using f.1)
   rw[nO k] at g;exact mY g
 have l:oN (oH oE):=by have m:oK C (oH oE) univ:=(differentiable_riemannZeta₁.differentiableOn (s:=univ)).deriv isOpen_univ;exact continuousOn_univ.mp m.continuousOn
 let b:R->R:=fun x=>‖oH oE (x:C)/oE (x:C)‖
 have o:oM b (Icc (1:R) (3/2)):=by have p:oM (fun x:R=>oH oE (x:C)) (Icc 1 (3/2)):=(l.comp gU).continuousOn;have q:oM (fun x:R=>oE (x:C)) (Icc 1 (3/2)):=(differentiable_riemannZeta₁.continuous.comp gU).continuousOn;exact(p.div q e).norm
 obtain⟨a,r⟩:=isCompact_Icc.exists_bound_of_continuousOn o;refine⟨max 1 a,oZ mf (lx 1 a),?_⟩;intro d B D;let x:R:=1+d;have i:x∈Icc (1:R) (3/2):=⟨by dsimp[x];linarith,by dsimp[x];linarith⟩
 have c:(x:C)≠1:=by intro h;have:x=1:=Complex.ofReal_inj.mp h;dsimp[x] at this;linarith
 have t:(x:C)-1≠0:=sub_ne_zero.mpr c;have u:oE (x:C)≠0:=e x i
 have v:oG oD (x:C)=-((x:C)-1)⁻¹+oH oE (x:C)/oE (x:C):=by rw[mS,lO c,nO c];field_simp[t,u]
 have w:(x:C)-1=(d:C):=by dsimp[x];push_cast;ring
 change(-oG oD (x:C)).re<=1/d+max 1 a;rw[v,w];have y:(((d:C))⁻¹).re=1/d:=by rw[<-iv,lU,lm]
 have E:(-(oH oE (x:C)/oE (x:C))).re<=max 1 a:=by
  calc
   (-(oH oE (x:C)/oE (x:C))).re<=‖-(oH oE (x:C)/oE (x:C))‖:=(mq _).trans (nq _)
   _=b x:=lB _
   _<=a:=(mq (b x)).trans (by simpa[nb] using r x i)
   _<=max 1 a:=mC 1 a
 have z:(-(-((d:C)⁻¹)+oH oE (x:C)/oE (x:C))).re=(((d:C))⁻¹).re+(-(oH oE (x:C)/oE (x:C))).re:=by simp only[neg_add_rev,neg_neg,jO];ring
 rw[z,y];linarith
lemma sa{σ:R}(d:1<σ)(γ:R):0<=3*(-oG oD (σ:C)).re+4*(-oG oD ((σ:C)+I*(γ:C))).re+(-oG oD ((σ:C)+2*I*(γ:C))).re:=by
 let a:C:=(σ:C);let b:C:=(σ:C)+I*(γ:C);let s₂:C:=(σ:C)+2*I*(γ:C);have g:1<a.re:=by simpa[a] using d
 have h:1<b.re:=by simp[b,d]
 have i:1<s₂.re:=by simp[s₂,d]
 have e:∀{s:C},1<s.re->(-oG oD s)=LSeries (fun n:N=>(Λ n:C)) s:=by intro s p;rw[mS,<-gZ,<-lP p]
 change 0<=3*(-oG oD a).re+4*(-oG oD b).re+(-oG oD s₂).re;rw[e g,e h,e i];have j:oP (oz (fun n:N=>(Λ n:C)) a):=nI g;have k:oP (oz (fun n:N=>(Λ n:C)) b):=nI h;have l:oP (oz (fun n:N=>(Λ n:C)) s₂):=nI i;have m:oP (fun n:N=>(oz (fun n:N=>(Λ n:C)) a n).re):=(jL j.hasSum).summable;have o:oP (fun n:N=>(oz (fun n:N=>(Λ n:C)) b n).re):=(jL k.hasSum).summable;have q:oP (fun n:N=>(oz (fun n:N=>(Λ n:C)) s₂ n).re):=(jL l.hasSum).summable;change 0<=3*(∑' n:N,oz (fun n:N=>(Λ n:C)) a n).re+4*(∑' n:N,oz (fun n:N=>(Λ n:C)) b n).re+(∑' n:N,oz (fun n:N=>(Λ n:C)) s₂ n).re;rw[gi j,gi k,gi l,<-fi,<-fi,<-(m.mul_left 3).tsum_add (o.mul_left 4),<-((m.mul_left 3).add (o.mul_left 4)).tsum_add q];refine iz fun n=>?_;rcases j7 n 0 with rfl|r
 ·simp
 ·have t:1<=n:=Nat.one_le_iff_ne_zero.mpr r
  have f:∀s:C,(oz (fun n:N=>(Λ n:C)) s n).re=(Λ n)*(n:R)^(-s.re)*oo (-(s.im)*oi (n:R)):=by
   intro s;have u:((fun n:N=>(Λ n:C)):N->C) 0=0:=by simp
   rw[gq u,xA t s]
   have v:z1 (-(s.im/(2*ol))*oi (n:R))=oq (((-(s.im)*oi (n:R):R):C)*I):=by dsimp[z1];congr 1;have w:(ol:C)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_pos.ne';push_cast;field_simp[w]
   have y:((fun n:N=>(Λ n:C)):N->C) n*((((n:R)^(-s.re):R):C)*z1 (-(s.im/(2*ol))*oi (n:R)))=(((Λ n*(n:R)^(-s.re):R):C))*oq (((-(s.im)*oi (n:R):R):C)*I):=by rw[v];push_cast;ring
   rw[y,kG,Complex.exp_ofReal_mul_I_re]
  rw[f a,f b,f s₂];have z:a.re=σ:=by simp[a]
  have A:a.im=0:=by simp[a]
  have B:b.re=σ:=by simp[b]
  have D:b.im=γ:=by simp[b]
  have E:s₂.re=σ:=by simp[s₂]
  have F:s₂.im=2*γ:=by simp[s₂]
  rw[z,A,B,D,E,F];let c:R:=-γ*oi (n:R);have G:-(0:R)*oi (n:R)=0:=by ring
  have H:-(2*γ)*oi (n:R)=2*c:=by dsimp[c];ring
  rw[G,Real.cos_zero,H]
  have J:3*((Λ n)*(n:R)^(-σ)*1)+4*((Λ n)*(n:R)^(-σ)*oo c)+(Λ n)*(n:R)^(-σ)*oo (2*c)=(Λ n)*(n:R)^(-σ)*(2*(1+oo c)^2):=by rw[fo];ring
  rw[J];have K:0<=Λ n:=mQ;positivity
lemma vy{k:N}{γ f d:R}(T:1<=k)(ao:16<=γ)(U:γ<=f)(ap:f<=2*γ)(o:d=(1/4000:R)*oi (oi γ)/oi γ)(aq:0<d)(ar:d<=1/2)(p:1<=oi (oi γ))(B:48000<=oi γ)(q:oi (oi γ)/4<(k:R)+1)(as:oj (((k:R)+10)^4)<=γ-1)(r:1/z4 k<=48*(oi γ)^(1/2:R))(t:(oi γ)^(1/2:R)*oi (oi γ)<=(1/800:R)*(oi γ/oi (oi γ))):let c:C:=((1+d:R):C)+I*(f:C);((-oG oD c).re<=415*(oi γ/oi (oi γ)))/\(∀j∈closedBall c (z4 k/2),oD j=0->(-oG oD c).re<=-((1/(c-j)).re)+415*(oi γ/oi (oi γ))):=by
 dsimp only;have l:0<γ:=by linarith
 obtain⟨a,u⟩:∃a:R,a=oi γ:=⟨oi γ,rfl⟩;rw[<-u] at o p B q r t ⊢;have m:0<a:=by linarith
 obtain⟨e,D⟩:∃e:R,e=oi a:=⟨oi a,rfl⟩;rw[<-D] at o p q t ⊢;have E:0<e:=by linarith
 obtain⟨b,i⟩:∃b:R,b=z4 k:=⟨z4 k,rfl⟩;rw[<-i] at r ⊢;have F:0<b:=by rw[i];exact wq k
 have au:b<=1/4:=by rw[i];exact vr k
 have V:b<1:=by linarith
 obtain⟨c,v⟩:∃c:C,c=((1+d:R):C)+I*(f:C):=⟨_,rfl⟩;rw[<-v]
 have h:c.re=1+d:=by rw[v];simp only[jO,gy,Gj,Gk,i5,i6];ring
 have G:c.im=f:=by rw[v];simp only[gg,F1,Gj,Gk,i5,i6];ring
 have W:oK C oD (ball c 1):=by refine s9 ?_;rw[G,nV (oZ l U)];linarith
 have H:oD c≠0:=n9 (by rw[h];linarith)
 have X:d/3<=‖oD c‖:=by
  have g:=wu (s:=c) (by rw[h];linarith) (by rw[h];linarith)
  rw[h] at g;linarith
 obtain⟨M,y⟩:∃M:R,M=(3*γ)^(b/((k:R)+1))*(oi (3*γ))^2:=⟨_,rfl⟩
 have Y:∀w∈sphere c b,‖oD w‖<=M:=by
  intro w a0;have J:‖w-c‖=b:=mem_sphere_iff_norm.mp a0
  have a1:|w.re-(1+d)|<=b:=by
   calc
    |w.re-(1+d)|=|(w-c).re|:=by rw[F0,h]
    _<=‖w-c‖:=nq (w-c)
    _=b:=J
  have a2:|w.im-f|<=b:=by
   calc
    |w.im-f|=|(w-c).im|:=by rw[Gl,G]
    _<=‖w-c‖:=nx (w-c)
    _=b:=J
  rw[F6] at a1 a2;have a3:0<w.im:=by linarith
  have A:|w.im|=w.im:=nV a3;have a4:oj (((k:R)+10)^4)<=|w.im|:=by rw[A];linarith
  have K:|w.im|<=3*γ:=by rw[A];linarith
  have L:=tT T (s:=w) (by rw[<-i];linarith) (by linarith) a4
  rw[<-i] at L;have a5:0<=oi |w.im|:=nC (by rw[A];linarith)
  have a6:oi |w.im|<=oi (3*γ):=n4 (by positivity) K
  rw[y]
  calc
   ‖oD w‖<=|w.im|^(b/((k:R)+1))*(oi |w.im|)^2:=L
   _<=(3*γ)^(b/((k:R)+1))*(oi (3*γ))^2:=n3 (m3 (by positivity) K (by positivity)) (oX a5 a6 2) (mc _) (by positivity)
 have a7:∀z∈closedBall c (b/2),oD z=0->z.re<=c.re:=by
  intro z _ a8
  have av:z.re<1:=by by_contra a9;exact n9 (not_lt.mp a9) a8
  rw[h];linarith
 obtain⟨aa,ab⟩:=s8 F V W H Y a7
 have ac:(50/b)*(oi (M/‖oD c‖)+1)<=415*(a/e):=by
  have P:3*γ<=γ^2:=by nlinarith
  have ad:(3*γ)^(b/((k:R)+1))<=γ^(2*b/((k:R)+1)):=by
   calc
    (3*γ)^(b/((k:R)+1))<=(γ^2)^(b/((k:R)+1)):=m3 (by positivity) P (by positivity)
    _=γ^(2*b/((k:R)+1)):=by rw[<-ni γ 2,<-nA l.le];congr 1;push_cast;ring
  have ae:oi (3*γ)<=2*a:=by
   have g:=n4 (by positivity) P
   rw[mB,<-u] at g;push_cast at g;exact g
  have af:0<=oi (3*γ):=nC (by linarith)
  have ag:(oi (3*γ))^2<=4*a^2:=by
   calc
    (oi (3*γ))^2<=(2*a)^2:=oX af ae 2
    _=4*a^2:=by ring
  have ah:3/d<=12000*a:=by
   have ai:3/d=12000*(a/e):=by rw[o];field_simp[m.ne',E.ne'];ring
   rw[ai];have aw:a/e<=a:=ga m.le p;linarith
  have Q:0<M:=by
   rw[y];have ax:0<oi (3*γ):=FC (by linarith)
   positivity
  have aj:M/‖oD c‖<=γ^(2*b/((k:R)+1))*a^4:=by
   calc
    M/‖oD c‖<=M/(d/3):=ng Q.le (by positivity) X
    _=(3*γ)^(b/((k:R)+1))*((oi (3*γ))^2*(3/d)):=by rw[y];ring
    _<=γ^(2*b/((k:R)+1))*((4*a^2)*(12000*a)):=by refine n3 ad (n3 ag ah (by positivity) (by positivity)) (by positivity) (by positivity)
    _=γ^(2*b/((k:R)+1))*((48000:R)*a^3):=by ring
    _<=γ^(2*b/((k:R)+1))*(a*a^3):=oV (oW B (by positivity)) (by positivity)
    _=γ^(2*b/((k:R)+1))*a^4:=by ring
  have ak:oi (M/‖oD c‖)+1<=(2*b/((k:R)+1))*a+5*e:=by have al:0<M/‖oD c‖:=lS Q (norm_pos_iff.mpr H);have S:=n4 al aj;rw[Real.log_mul (nW l _).ne' (mR 4 m.ne'),fe l,<-u,mB,<-D] at S;push_cast at S;linarith
  have ay:(100/((k:R)+1))*a<=400*(a/e):=by
   have g:100/((k:R)+1)<=100/(e/4):=ng (by norm_num) (by positivity) q.le
   calc
    (100/((k:R)+1))*a<=(100/(e/4))*a:=oW g m.le
    _=400*(a/e):=by ring
  calc
   (50/b)*(oi (M/‖oD c‖)+1)<=(50/b)*((2*b/((k:R)+1))*a+5*e):=oV ak (by positivity)
   _=(100/((k:R)+1))*a+250*(1/b)*e:=by field_simp[F.ne'];ring
   _<=400*(a/e)+250*(48*a^(1/2:R))*e:=by
    have az:250*(1/b)*e<=250*(48*a^(1/2:R))*e:=oW (oV r (by norm_num)) E.le
    linarith
   _=400*(a/e)+12000*(a^(1/2:R)*e):=by ring
   _<=400*(a/e)+12000*((1/800:R)*(a/e)):=by
    have aA:=oV t (by norm_num:(0:R)<=12000)
    linarith
   _=415*(a/e):=by ring
 exact⟨aa.trans ac,fun j am an=>(ab j am an).trans (by linarith)⟩
lemma sb{g:R}(aB:0<g)(a5:∀d:R,0<d->d<=1/2->(-oG oD ((1+d:R):C)).re<=1/d+g):let p:R:=oj (oj (200000+12*g));∀c:C,oD c=0->p<=c.im->c.re<=1-(1/40000)*oi (oi c.im)/oi c.im:=by
 dsimp only;obtain⟨p,t⟩:∃p:R,p=oj (oj (200000+12*g)):=⟨_,rfl⟩;rw[<-t];intro c F u;obtain⟨γ,G⟩:∃γ:R,γ=c.im:=⟨c.im,rfl⟩;rw[<-G] at u ⊢;have H:0<p:=by rw[t];exact nf _
 have J:0<γ:=oZ H u;obtain⟨b,e⟩:∃b:R,b=oi γ:=⟨oi γ,rfl⟩;rw[<-e]
 have K:oj (200000+12*g)<=b:=by rw[e,<-mn (oj (200000+12*g)),<-t];exact n4 H u
 have i:0<b:=oZ (nf _) K;obtain⟨a,f⟩:∃a:R,a=oi b:=⟨oi b,rfl⟩;rw[<-f]
 have aC:200000+12*g<=a:=by rw[f,<-mn (200000+12*g)];exact n4 (nf _) K
 have aD:200000<=a:=by linarith
 have q:0<a:=by linarith
 have L:oj a=b:=by rw[f];exact lD i
 have M:oj b=γ:=by rw[e];exact lD J
 have aE:1+(a/5)^5<=b:=by
  have a6:1+(a/5)^5<=(1+a/5)^5:=by
   have aF:(1+a/5)^5-(1+(a/5)^5)=5*(a/5)+10*(a/5)^2+10*(a/5)^3+5*(a/5)^4:=by ring
   have P:0<=5*(a/5)+10*(a/5)^2+10*(a/5)^3+5*(a/5)^4:=by positivity
   linarith
  calc
   1+(a/5)^5<=(1+a/5)^5:=a6
   _<=(oj (a/5))^5:=oX (by positivity) (by linarith[nB (a/5)]) 5
   _=oj a:=by rw[<-mI];congr 1;ring
   _=b:=L
 have aG:1+a/4<=b^(1/4:R):=by
  calc
   1+a/4<=oj (a/4):=by linarith[nB (a/4)]
   _=b^(1/4:R):=by rw[m4 i,<-f];congr 1;ring
 have aH:800*b^(1/2:R)*a^2<=b:=by
  have a7:(a/6)^3<=b^(1/2:R):=by
   have m:a/6<=oj (a/6):=by linarith[nB (a/6)]
   calc
    (a/6)^3<=(oj (a/6))^3:=oX (by positivity) m 3
    _=oj (a/2):=by rw[<-mI];congr 1;ring
    _=b^(1/2:R):=by rw[m4 i,<-f];congr 1;ring
  have a8:800*a^2<=(a/6)^3:=by
   have aI:(a/6)^3-800*a^2=((a-172800)/216)*a^2:=by ring
   have P:0<=((a-172800)/216)*a^2:=nl (by linarith) (mc a)
   linarith
  have a9:800*a^2<=b^(1/2:R):=a8.trans a7
  calc
   800*b^(1/2:R)*a^2=b^(1/2:R)*(800*a^2):=by ring
   _<=b^(1/2:R)*b^(1/2:R):=oV a9 (by positivity)
   _=b:=by rw[<-nn i];norm_num
 have v:b^(1/2:R)*a<=(1/800:R)*(b/a):=by
  have w:(1/800:R)*(b/a)=b/(800*a):=by ring
  rw[w,ny (by positivity:0<800*a)]
  have y:(b^(1/2:R)*a)*(800*a)=800*b^(1/2:R)*a^2:=by ring
  linarith
 have aa:a<=b:=by rw[<-L];linarith[nB a]
 have Q:48000<=b:=by linarith
 have ab:3*g<=b/a:=by
  have m:3*g*a<=a^2:=by
   calc
    3*g*a<=a*a:=oW (by linarith) q.le
    _=a^2:=(sq a).symm
  have S:a^2<=b:=by
   have ac:(1:R)<=b^(1/2:R):=ky (by linarith) (by norm_num)
   have y:1*(800*a^2)<=b^(1/2:R)*(800*a^2):=oW ac (by positivity)
   linarith
  exact(ny q).mpr (m.trans S)
 have T:16<=γ:=by rw[<-M];linarith[nB b]
 have U:(2:R)<=oj 1:=by linarith[nB (1:R)]
 by_contra aJ
 have aK:c.re<1:=by by_contra ad;exact n9 (not_lt.mp ad) F
 obtain⟨β,z⟩:∃β:R,β=1-c.re:=⟨1-c.re,rfl⟩;have aL:0<β:=by rw[z];linarith
 have ae:β<(1/40000:R)*a/b:=by rw[z];linarith
 obtain⟨d,o⟩:∃d:R,d=(1/4000:R)*a/b:=⟨_,rfl⟩;have s:0<d:=by rw[o];positivity
 have aM:β<d/10:=by
  have A:d/10=(1/40000:R)*a/b:=by rw[o];ring
  rw[A];exact ae
 have B:d<=1/2:=by
  have aN:a/b<=1:=(k4 i).mpr aa;have A:d=(1/4000:R)*(a/b):=by rw[o];ring
  rw[A];linarith
 obtain⟨k,D⟩:∃k:N,k=⌊a/4⌋₊:=⟨⌊a/4⌋₊,rfl⟩
 have aO:50<=k:=by rw[D];exact la (by norm_num;linarith)
 have V:1<=k:=by omega
 have af:(k:R)<=a/4:=by rw[D];exact ma (by positivity)
 have W:a/4<(k:R)+1:=by rw[D];exact nP (a/4)
 obtain⟨j,r⟩:∃j:R,j=z4 k:=⟨z4 k,rfl⟩;have X:0<j:=by rw[r];exact wq k
 have Y:oj (((k:R)+10)^4)<=γ-1:=by
  have ag:(k:R)+10<=(3/10:R)*a:=by linarith
  have aP:((k:R)+10)^4+1<=b:=by
   have m:((k:R)+10)^4<=((3/10:R)*a)^4:=oX (by positivity) ag 4
   have S:((3/10:R)*a)^4<=(a/5)^5:=by
    have aQ:(a/5)^5-((3/10:R)*a)^4=((16*a-405)/50000)*a^4:=by ring
    have P:0<=((16*a-405)/50000)*a^4:=nl (by linarith) (by positivity)
    linarith
   linarith
  have aR:oj (((k:R)+10)^4)<=γ/2:=by
   have a0:oj (((k:R)+10)^4)<=oj (b-1):=Real.exp_le_exp.mpr (by linarith)
   rw[jQ,mA,M,FD] at a0
   have ah:(oj 1)⁻¹<=(1/2:R):=by rw[<-lm];exact np iA U
   calc
    oj (((k:R)+10)^4)<=γ*(oj 1)⁻¹:=a0
    _<=γ*(1/2:R):=oV ah J.le
    _=γ/2:=by ring
  linarith
 have E:1/j<=48*b^(1/2:R):=by
  have ai:1/j=48*((k:R)+1)*(2:R)^k:=by rw[r];dsimp[z4];rw[fP,pow_succ];ring
  have aj:(k:R)+1<=b^(1/4:R):=by linarith
  have ak:(2:R)^k<=b^(1/4:R):=by
   calc
    (2:R)^k<=(oj 1)^k:=oX ms U k
    _=oj (k:R):=by rw[<-mI,mul_one]
    _<=oj (a/4):=Real.exp_le_exp.mpr af
    _=b^(1/4:R):=by rw[m4 i,<-f];congr 1;ring
  rw[ai]
  calc
   48*((k:R)+1)*(2:R)^k=48*(((k:R)+1)*(2:R)^k):=by ring
   _<=48*(b^(1/4:R)*b^(1/4:R)):=oV (n3 aj ak (by positivity) (by positivity)) (by norm_num)
   _=48*b^(1/2:R):=by rw[<-nn i];norm_num
 have al:d+β<=j/2:=by
  have am:d+β<=(1/2000:R)*(a/b):=by
   have:d+β<=2*d:=by linarith
   have aS:2*d=(1/2000:R)*(a/b):=by rw[o];ring
   linarith
  have y:(d+β)*(1/j)<=1/2:=by
   have an:(b^(1/2:R)*a)/b<=1:=by
    rw[k4 i]
    have m:(1/800:R)*(b/a)<=b:=by
     have w:(1/800:R)*(b/a)=b/(800*a):=by ring
     rw[w,nR (by positivity)]
     have:b*1<=b*(800*a):=oV (by linarith) i.le
     linarith
    exact v.trans m
   calc
    (d+β)*(1/j)<=((1/2000:R)*(a/b))*(48*b^(1/2:R)):=n3 am E (by positivity) (by positivity)
    _=(48/2000:R)*((b^(1/2:R)*a)/b):=by ring
    _<=(48/2000:R)*1:=oV an (by norm_num)
    _<=1/2:=by norm_num
  have ao:=oW y X.le;have ap:(d+β)*(1/j)*j=d+β:=by field_simp[X.ne']
  rw[ap] at ao;linarith
 have a1:d=(1/4000:R)*oi (oi γ)/oi γ:=by rw[<-e,<-f];exact o
 let l:C:=((1+d:R):C)+I*(γ:C);let s₂:C:=((1+d:R):C)+2*I*(γ:C);have aq:s₂=((1+d:R):C)+I*((2*γ:R):C):=by dsimp[s₂];push_cast;ring
 have ar:(-oG oD s₂).re<=415*(b/a):=by rw[aq,f,e];exact(vy V T (by linarith:γ<=2*γ) nM a1 s B (by rw[<-e,<-f];linarith) (by rw[<-e];exact Q) (by rw[<-e,<-f];exact W) Y (by rw[<-r,<-e];exact E) (by rw[<-e,<-f];exact v)).1
 have a2:l-c=((d+β:R):C):=by
  apply kP
  ·simp only[l,F0,jO,gy,Gj,Gk,i5,i6];rw[z];ring
  ·simp only[l,Gl,gg,F1,Gj,Gk,i5,i6,<-G];ring
 have as:c∈closedBall l (z4 k/2):=by
  rw[<-r,j6,fG,a2,n5,nN (by positivity)]
  exact al
 have au:(-oG oD l).re<=-(1/(d+β))+415*(b/a):=by
  have h:=(vy V T nM (by linarith:γ<=2*γ) a1 s B (by rw[<-e,<-f];linarith) (by rw[<-e];exact Q) (by rw[<-e,<-f];exact W) Y (by rw[<-r,<-e];exact E) (by rw[<-e,<-f];exact v)).2 c as F
  rw[<-e,<-f] at h;have av:(1/(l-c)).re=1/(d+β):=by rw[a2,lm,<-iv,lU,lm]
  change(-oG oD l).re<=-((1/(l-c)).re)+415*(b/a) at h;rw[av] at h;exact h
 have aw:(-oG oD ((1+d:R):C)).re<=1/d+g:=a5 d s B;have a3:=sa (σ:=1+d) (by linarith) γ
 change 0<=3*(-oG oD ((1+d:R):C)).re+4*(-oG oD l).re+(-oG oD s₂).re at a3;have ax:0<=3*(1/d)-4*(1/(d+β))+3*g+2075*(b/a):=by linarith[a3,aw,au,ar]
 have aT:(40/11:R)*(1/d)<4*(1/(d+β)):=by
  have ay:d+β<(11/10:R)*d:=by linarith
  calc
   (40/11:R)*(1/d)=4/((11/10:R)*d):=by field_simp[s.ne'];ring
   _<4/(d+β):=div_lt_div_of_pos_left (by norm_num) (by positivity) ay
   _=4*(1/(d+β)):=by ring
 have az:1/d=4000*(b/a):=by rw[o];field_simp[i.ne',q.ne']
 have aA:3*(1/d)-4*(1/(d+β))< -2545*(b/a):=by
  calc
   3*(1/d)-4*(1/(d+β))<3*(1/d)-(40/11:R)*(1/d):=by linarith
   _=-(7/11:R)*(1/d):=by ring
   _=-(28000/11:R)*(b/a):=by rw[az];ring
   _<=-2545*(b/a):=by have a4:0<b/a:=lS i q;linarith
 have a4:0<b/a:=lS i q;linarith[ax,aA,ab,a4]
lemma sd:∃b:R,0<b/\∀s:C,oD s=0->15<=|s.im|->s.re<=1-b*oi (oi |s.im|)/oi |s.im|:=by
 obtain⟨F,G,H⟩:=vx;let d:R:=oj (oj (200000+12*F));have p:=sb G H;dsimp only at p;let S:Set C:=closedBall (0:C) (d+2)∩{z:C|(1/2:R)<=z.re/\15<=z.im};have J:IsClosed {z:C|(1/2:R)<=z.re/\15<=z.im}:=(isClosed_le nw l5).inter (isClosed_le nw Complex.continuous_im);have K:IsCompact S:=(isCompact_closedBall (0:C) (d+2)).inter_right J;have g:(S∩oF).Finite:=K.inter_riemannZetaZeros_finite;let e:Finset C:=g.toFinset;let q:C->R:=fun z=>(1-z.re)*oi z.im/oi (oi z.im)
 have r:(3/2:R)<=oi 15:=by
  have L:(2:R)^3<=15:=by norm_num
  have t:=n4 (by positivity) L
  rw[mB] at t;push_cast at t;linarith[vu]
 have M:∀z∈e,0<q z:=by
  intro z i;have u:z∈S∩oF:=g.mem_toFinset.mp i;have P:15<=z.im:=u.1.2.2;have Q:oD z=0:=u.2
  have a8:z.re<1:=by by_contra j;exact n9 (not_lt.mp j) Q
  have a9:(3/2:R)<=oi z.im:=r.trans (n4 (by norm_num) P)
  have k:0<oi (oi z.im):=FC (by linarith)
  dsimp[q];exact lS (lY (by linarith) (by linarith)) k
 let b:R:=if c:e.Nonempty then min (1/40000) (e.inf' c q) else(1/40000)
 have T:0<b:=by
  dsimp[b];split_ifs with c
  ·refine Gn (by norm_num) ?_
   exact(Fp c).mpr fun z i=>M z i
  ·norm_num
 have v:b<=1/40000:=by
  dsimp[b];split_ifs with c
  ·exact jc _ _
  ·exact nM
 have w:∀a:C,oD a=0->15<=a.im->a.re<=1-b*oi (oi a.im)/oi a.im:=by
  intro a l y;have aa:(3/2:R)<=oi a.im:=r.trans (n4 (by norm_num) y)
  have m:0<oi a.im:=by linarith
  have k:0<oi (oi a.im):=FC (by linarith)
  by_cases U:d<=a.im
  ·have o:=p a l U;have V:0<=oi (oi a.im)/oi a.im:=by positivity
   have ab:b*(oi (oi a.im)/oi a.im)<=(1/40000:R)*(oi (oi a.im)/oi a.im):=oW v V
   calc
    a.re<=1-(1/40000:R)*oi (oi a.im)/oi a.im:=o
    _=1-(1/40000:R)*(oi (oi a.im)/oi a.im):=by ring
    _<=1-b*(oi (oi a.im)/oi a.im):=by linarith
    _=1-b*oi (oi a.im)/oi a.im:=by ring
  ·by_cases W:a.re<1/2
   ·have X:oi (oi a.im)<=oi a.im:=by
     have h:=nB (oi (oi a.im));rw[lD m] at h;linarith
    have Y:oi (oi a.im)/oi a.im<=1:=(k4 m).mpr X
    have ac:b*oi (oi a.im)/oi a.im<=1/40000:=by
     calc
      b*oi (oi a.im)/oi a.im=b*(oi (oi a.im)/oi a.im):=by ring
      _<=(1/40000:R)*1:=n3 v Y (by positivity) (by norm_num)
      _=1/40000:=mul_one _
    linarith
   ·have a0:(1/2:R)<=a.re:=not_lt.mp W
    have ad:a.re<1:=by by_contra j;exact n9 (not_lt.mp j) l
    have a1:‖a‖<=d+2:=by
     have o:=l3 a;rw[nV (by linarith:0<a.re),nV (by linarith:0<a.im)] at o
     linarith
    have a2:a∈S:=by refine⟨?_,a0,y⟩;rw[mem_closedBall_zero_iff];exact a1
    have A:a∈e:=g.mem_toFinset.mpr ⟨a2,l⟩
    have B:b<=q a:=by
     dsimp[b];split_ifs with c
     ·exact(kR _ _).trans (Finset.inf'_le q A)
     ·exact False.elim (c ⟨a,A⟩)
    dsimp[q] at B;have a3:=(ny k).mp B;have ae:b*oi (oi a.im)/oi a.im<=1-a.re:=(nR m).mpr a3;linarith
 refine⟨b,T,?_⟩;intro s D f;rcases le_or_gt 0 s.im with a4|a5
 ·rw[nk a4] at f ⊢;exact w s D f
 ·rw[abs_of_neg a5] at f ⊢;have a6:oD (conj s)=0:=by rw[FS,D,map_zero]
  have E:(conj s).im=-s.im:=Complex.conj_im s;have a7:(conj s).re=s.re:=G5 s;have h:=w (conj s) a6 (by rw[E];exact f)
  rw[a7,E] at h;exact h
lemma se:∃a:R,0<a/\∀s:C,oD s=0->16<=|s.im|->s.re<=1-a*oi (oi |s.im|)/oi |s.im|:=by obtain⟨a,b,c⟩:=sd;exact⟨a,b,fun s d e=>c s d (nc (by norm_num) e)⟩
end Ee
end
namespace Ee
open Complex Finset Filter MeasureTheory Metric Real Set
open scoped Topology ComplexConjugate Interval
def zo(u:R):R:=u^2*(u-1)^2/24
lemma vz{u:R}(b:0<=u)(c:u<=1):|zo u|<=1:=by
 have a:0<=zo u:=by unfold zo;positivity
 rw[nk a];unfold zo;have d:u^2<=1:=by nlinarith
 have e:(u-1)^2<=1:=by nlinarith
 nlinarith
def y1(n:N)(s:C):C:=∫x:R in(n:R)..(n+1:R),((zo (x-(n:R)):R):C)*(x:C)^(-(s+4))
def zH(s:C):C:=∑' k:N,y1 (1+k) s
lemma sf{x:R}(a:0<x)(s:C):oJ (fun w:C=>(x:C)^(-(w+4))) (-(os (x:C))*(x:C)^(-(s+4))) s:=by have b:(x:C)≠0:=Complex.ofReal_ne_zero.mpr a.ne';have c:oJ (fun w:C=>-(w+4)) (-1) s:=((lk s).add_const (4:C)).fun_neg;simpa[mul_comm,kV,mul_assoc] using c.const_cpow (Or.inl b)
lemma sg{n:N}(o:1<=n):oL C (y1 n):=by
 intro c;have f:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 let F:C->R->C:=fun s x=>
  ((zo (x-(n:R)):R):C)*(x:C)^(-(s+4))
 let F':C->R->C:=fun s x=>
  ((zo (x-(n:R)):R):C)*(-(os (x:C))*(x:C)^(-(s+4)))
 let B:R:=(oi ((n:R)+1)+1)*((n:R)+1)^(|c.re|+5)
 have h:∀x∈Ι (n:R) ((n:R)+1),(n:R)<x/\x<=(n:R)+1:=by intro x d;rwa[mK (by linarith:(n:R)<=(n:R)+1)] at d
 have i:Ι (n:R) ((n:R)+1)⊆Icc (n:R) ((n:R)+1):=by
  rw[mK (by linarith:(n:R)<=(n:R)+1)]
  exact Ioc_subset_Icc_self
 have j:oN (fun x:R=>((zo (x-(n:R)):R):C)):=by unfold zo;fun_prop
 have k:∀s:C,oM (F s) (Icc (n:R) ((n:R)+1)):=by intro s;refine ContinuousOn.mul j.continuousOn ?_;intro x d;have e:0<x:=oZ f d.1;exact(ld x (-(s+4)) (Or.inr e.ne')).continuousWithinAt
 have p:oM (F' c) (Icc (n:R) ((n:R)+1)):=by
  refine ContinuousOn.mul j.continuousOn (ContinuousOn.mul ?_ ?_)
  ·have q:oM (fun x:R=>-((oi x:R):C)) (Icc (n:R) ((n:R)+1)):=by
    intro x d;have e:0<x:=oZ f d.1;exact((Complex.continuous_ofReal.continuousAt.comp (k0 e.ne')).neg).continuousWithinAt
   refine q.congr fun x d=>?_;have e:0<x:=oZ f d.1;simp[k2 e.le]
  ·intro x d;have e:0<x:=oZ f d.1;exact(ld x (-(c+4)) (Or.inr e.ne')).continuousWithinAt
 have r:=lI (F:=F) (F':=F') (x₀:=c) (s:=Metric.ball c 1) (bound:=fun _=>B) (a:=(n:R)) (b:=(n:R)+1) (μ:=volume) (fY c mf) (nt fun s=>
  ((k s).aestronglyMeasurable iF).mono_measure (Measure.restrict_mono i nM))
  ((j1 (by linarith)).mpr (k c).integrableOn_Icc)
  ((p.aestronglyMeasurable iF).mono_measure (Measure.restrict_mono i nM))
  (nt fun x d s t=>by
   obtain⟨g,l⟩:=h x d;have e:0<x:=mb f g
   have m:1<=x:=by
    have:(1:R)<=(n:R):=by exact_mod_cast o
    linarith
   have u:‖((zo (x-(n:R)):R):C)‖<=1:=by rw[n5,nb];exact vz (by linarith) (by linarith)
   have v:0<=oi ((n:R)+1)+1:=by
    have:0<=oi ((n:R)+1):=nC (by linarith)
    linarith
   have w:‖-(os (x:C))‖<=oi ((n:R)+1)+1:=by rw[lB,<-k2 e.le,n5,nb,nk (nC m)];linarith[n4 e l]
   have y:‖(x:C)^(-(s+4))‖<=((n:R)+1)^(|c.re|+5):=by
    rw[na e]
    have z:(-(s+4)).re<=|c.re|+5:=by
     have A:|s.re-c.re|<1:=(nq (s-c)).trans_lt (mem_ball_iff_norm.mp t)
     have D:(-(s+4)).re=-s.re-4:=by simp only[fZ,jO];norm_num;ring
     rw[D];linarith[abs_lt.mp A,neg_abs_le c.re]
    calc
     x^(-(s+4)).re<=x^(|c.re|+5):=n2 m z
     _<=((n:R)+1)^(|c.re|+5):=m3 e.le l (by positivity)
   calc
    ‖F' s x‖=‖((zo (x-(n:R)):R):C)‖*(‖-(os (x:C))‖*‖(x:C)^(-(s+4))‖):=by simp only[F',nh]
    _<=1*((oi ((n:R)+1)+1)*((n:R)+1)^(|c.re|+5)):=n3 u (n3 w y (oY _) v) (by positivity) mD
    _=B:=one_mul _)
  mo
  (nt fun x d s _=>by obtain⟨g,_⟩:=h x d;exact(sf (mb f g) s).const_mul _)
 exact r.2.differentiableAt
lemma wv{n:N}(e:1<=n){σ:R}(p:-3<σ){s:C}(q:σ<=s.re):‖y1 n s‖<=((n:R)^(-(σ+3))-((n:R)+1)^(-(σ+3)))/(σ+3):=by
 have f:0<σ+3:=by linarith
 have b:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 have g:(n:R)<=(n:R)+1:=by linarith
 have c:(0:R)∉oA (n:R) ((n:R)+1):=notMem_uIcc_of_lt b (by linarith)
 have h:oI (fun x:R=>x^(-(σ+4))) volume (n:R) ((n:R)+1):=jD (Or.inr c)
 have i:∀ᵐ x:R ∂volume,x∈Ioc (n:R) ((n:R)+1)->‖((zo (x-(n:R)):R):C)*(x:C)^(-(s+4))‖<=x^(-(σ+4)):=by
  refine nt fun x a=>?_;have d:0<x:=mb b a.1
  have j:1<=x:=by
   have:(1:R)<=(n:R):=by exact_mod_cast e
   linarith[a.1]
  rw[nh,n5,nb,na d];have k:|zo (x-(n:R))|<=1:=vz (by linarith[a.1]) (by linarith[a.2])
  have l:(-(s+4)).re<=-(σ+4):=by
   have m:(-(s+4)).re=-s.re-4:=by simp only[fZ,jO];norm_num;ring
   rw[m];linarith
  calc
   |zo (x-(n:R))| *x^(-(s+4)).re<=1*x^(-(σ+4)):=n3 k (n2 j l) (nD d.le _) mD
   _=x^(-(σ+4)):=one_mul _
 calc
  ‖y1 n s‖<=∫x:R in(n:R)..(n+1:R),x^(-(σ+4)):=mj g i h
  _=(((n:R)+1)^(-(σ+4)+1)-(n:R)^(-(σ+4)+1))/(-(σ+4)+1):=integral_rpow (Or.inr ⟨by linarith,c⟩)
  _=((n:R)^(-(σ+3))-((n:R)+1)^(-(σ+3)))/(σ+3):=by
   have o:-(σ+4)+1=-(σ+3):=by ring
   rw[o];field_simp[f.ne'];ring
lemma x7{a:R}(b:0<a):oT (fun k:N=>(((1+k:N):R)^(-a)-(((1+k:N):R)+1)^(-a))/a) (1/a):=by
 have c:∀k:N,0<=(((1+k:N):R)^(-a)-(((1+k:N):R)+1)^(-a))/a:=by
  intro k;refine mZ (sub_nonneg.mpr ?_) b.le;have d:(0:R)<((1+k:N):R):=by exact_mod_cast (show 0<1+k by omega)
  exact nJ d (by linarith) (by linarith)
 rw[iG c]
 have e:∀K:N,(∑k∈ov K,((((1+k:N):R)^(-a)-(((1+k:N):R)+1)^(-a))/a))=(1-((1+K:N):R)^(-a))/a:=by
  intro K;induction K with
  |zero=>simp
  |succ K ih=>
   rw[nz,ih];have f:(((1+K:N):R)+1)=((1+(K+1):N):R):=by push_cast;ring
   rw[f];ring
 simp_rw[e]
 have g:Tendsto (fun K:N=>((1+K:N):R)^(-a)) atTop (𝓝 0):=by
  have h:Tendsto (fun x:R=>x^(-a)) atTop (𝓝 0):=jg b
  have i:Tendsto (fun K:N=>((1+K:N):R)) atTop atTop:=by simpa[mz] using jx atTop (1:R) mO
  exact h.comp i
 have j:=((lF (x:=(1:R))).sub g).div_const a;simpa[sub_zero] using j
lemma sh:oK C zH {s:C|-3<s.re}:=by
 intro b d;have j:-3<b.re:=d;let a:R:=(b.re-3)/2;have e:-3<a:=by dsimp[a];linarith
 have f:0<a+3:=by linarith
 let U:Set C:={s:C|a<s.re};have c:IsOpen U:=h7 nw l5
 have g:b∈U:=by change a<b.re;dsimp[a];linarith
 have h:oK C zH U:=by refine jP (x7 f).summable (fun k=>(sg (by omega:1<=1+k)).differentiableOn) c (fun k w i=>wv (by omega) e (kA i))
 exact(h.differentiableAt (c.mem_nhds g)).differentiableWithinAt
lemma si{s:C}(d:-3<s.re):‖zH s‖<=1/(s.re+3):=by
 have e:0<s.re+3:=by linarith
 have a:=x7 e;have b:∀k:N,‖y1 (1+k) s‖<=((((1+k:N):R)^(-(s.re+3))-(((1+k:N):R)+1)^(-(s.re+3)))/(s.re+3)):=fun k=>wv (by omega) d nM
 have c:oP (fun k:N=>‖y1 (1+k) s‖):=Summable.of_nonneg_of_le (fun _=>oY _) b a.summable
 calc
  ‖zH s‖<=∑' k:N,‖y1 (1+k) s‖:=ll c
  _<=∑' k:N,((((1+k:N):R)^(-(s.re+3))-(((1+k:N):R)+1)^(-(s.re+3)))/(s.re+3)):=c.tsum_le_tsum b a.summable
  _=1/(s.re+3):=a.tsum_eq
def yn(u:R):R:=u*(u-1)/2
def yo(u:R):R:=u*(u-1)*(2*u-1)/12
def xD(n:N)(r x:R):R:=yn (x-(n:R))*x^(-(r+1))+(r+1)*yo (x-(n:R))*x^(-(r+2))+((r+1)*(r+2))*zo (x-(n:R))*x^(-(r+3))-(1/(2*r))*x^(-r)+(1/12)*x^(-(r+1))
lemma sj(c x:R):oJ (fun y:R=>yn (y-c)) ((x-c)-1/2) x:=by
 unfold yn;have a:oJ (fun y:R=>y-c) 1 x:=(lk x).sub_const c;have b:oJ (fun y:R=>(y-c)*((y-c)-1)/2) ((1*((x-c)-1)+(x-c)*1)/2) x:=(a.mul (a.sub_const 1)).div_const 2;convert b using 1<;>try rfl
 ring
lemma sk(c x:R):oJ (fun y:R=>yo (y-c)) (yn (x-c)+1/12) x:=by
 unfold yo;have a:oJ (fun y:R=>y-c) 1 x:=(lk x).sub_const c;have b:oJ (fun y:R=>2*(y-c)-1) (2*1) x:=(a.const_mul 2).sub_const 1;have d:oJ (fun y:R=>(y-c)*((y-c)-1)*(2*(y-c)-1)/12) (((1*((x-c)-1)+(x-c)*1)*(2*(x-c)-1)+(x-c)*((x-c)-1)*(2*1))/12) x:=((a.mul (a.sub_const 1)).mul b).div_const 12;convert d using 1<;>try rfl
 unfold yn;ring
lemma sl(c x:R):oJ (fun y:R=>zo (y-c)) (yo (x-c)) x:=by
 unfold zo;have a:oJ (fun y:R=>y-c) 1 x:=(lk x).sub_const c;have b:oJ (fun y:R=>(y-c)^2) (2*(x-c)^1*1) x:=a.pow 2;have d:oJ (fun y:R=>((y-c)-1)^2) (2*((x-c)-1)^1*1) x:=(a.sub_const 1).pow 2;have e:oJ (fun y:R=>(y-c)^2*((y-c)-1)^2/24) (((2*(x-c)^1*1)*((x-c)-1)^2+(x-c)^2*(2*((x-c)-1)^1*1))/24) x:=(b.mul d).div_const 24;convert e using 1<;>try rfl
 unfold yo;ring
lemma sm(n:N){r x:R}(f:0<r)(a:0<x):oJ (xD n r) ((x-(n:R))*x^(-(r+1))-((r+1)*(r+2)*(r+3))*(zo (x-(n:R))*x^(-(r+4)))) x:=by
 have g:r≠0:=f.ne';have c:=lf (x:=x) (p:=-r) (Or.inl a.ne');rw[show-r-1=-(r+1) by ring] at c
 have b:=lf (x:=x) (p:=-(r+1)) (Or.inl a.ne');rw[show-(r+1)-1=-(r+2) by ring] at b
 have d:=lf (x:=x) (p:=-(r+2)) (Or.inl a.ne');rw[show-(r+2)-1=-(r+3) by ring] at d
 have e:=lf (x:=x) (p:=-(r+3)) (Or.inl a.ne');rw[show-(r+3)-1=-(r+4) by ring] at e
 have h:=(sj (n:R) x).mul b;have i:=((sk (n:R) x).const_mul (r+1)).mul d;have j:=((sl (n:R) x).const_mul ((r+1)*(r+2))).mul e;have k:=c.const_mul (1/(2*r));have l:=b.const_mul (1/12:R);have m:=(((h.add i).add j).sub k).add l;have o:oJ (xD n r) _ x:=m.congr_of_eventuallyEq (nt fun _=>rfl);refine o.congr_deriv ?_;have q:(1/(2*r))*(-r*x^(-(r+1)))=-(1/2:R)*x^(-(r+1)):=by field_simp[g]
 rw[q];ring
lemma sn{n:N}(w:1<=n){r:R}(j:0<r):(∫x:R in(n:R)..(n+1:R),(x-(n:R))*x^(-(r+1)))-((r+1)*(r+2)*(r+3))*(∫x:R in(n:R)..(n+1:R),zo (x-(n:R))*x^(-(r+4)))=(1/(2*r))*((n:R)^(-r)-((n:R)+1)^(-r))-(1/12)*((n:R)^(-(r+1))-((n:R)+1)^(-(r+1))):=by
 have k:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 have e:∀x∈oA (n:R) ((n:R)+1),0<x:=by
  intro x c;rw[nE (by linarith)] at c
  exact oZ k c.1
 have l:oM (fun x:R=>(x-(n:R))*x^(-(r+1))) (oA (n:R) ((n:R)+1)):=by refine(continuousOn_id.sub m2).mul ?_;intro x c;exact(gj x (-(r+1)) (Or.inl (e x c).ne')).continuousWithinAt
 have m:oM (fun x:R=>zo (x-(n:R))*x^(-(r+4))) (oA (n:R) ((n:R)+1)):=by
  have o:oN (fun x:R=>zo (x-(n:R))):=by unfold zo;fun_prop
  refine o.continuousOn.mul ?_;intro x c;exact(gj x (-(r+4)) (Or.inl (e x c).ne')).continuousWithinAt
 have h:oI (fun x:R=>(x-(n:R))*x^(-(r+1))) volume (n:R) ((n:R)+1):=l.intervalIntegrable;have i:oI (fun x:R=>zo (x-(n:R))*x^(-(r+4))) volume (n:R) ((n:R)+1):=m.intervalIntegrable;let d:R:=(r+1)*(r+2)*(r+3);have g:=nv (f:=xD n r) (f':=fun x:R=>(x-(n:R))*x^(-(r+1))-d*(zo (x-(n:R))*x^(-(r+4)))) (a:=(n:R)) (b:=(n:R)+1) (fun x c=>sm n j (e x c)) (h.sub (i.const_mul d));rw[ly h (i.const_mul d),n0] at g;dsimp[d] at g;rw[g];have p:yn 0=0:=by simp[yn]
 have q:yn 1=0:=by simp[yn]
 have s:yo 0=0:=by simp[yo]
 have t:yo 1=0:=by simp[yo]
 have u:zo 0=0:=by simp[zo]
 have v:zo 1=0:=by simp[zo]
 dsimp[xD];rw[show(n:R)+1-(n:R)=1 by ring,ls,p,q,s,t,u,v]
 ring
lemma sp{n:N}(d:1<=n){r:R}(e:0<r):zU n (r:C)=(((1/(2*r))*((n:R)^(-r)-((n:R)+1)^(-r))-(1/12)*((n:R)^(-(r+1))-((n:R)+1)^(-(r+1))):R):C)+(((r+1)*(r+2)*(r+3):R):C)*y1 n (r:C):=by
 have c:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 have f:zU n (r:C)=((∫x:R in(n:R)..(n+1:R),(x-(n:R))*x^(-(r+1)):R):C):=by
  rw[zU,<-kO];refine nm fun x a=>?_;rw[nE (by linarith)] at a
  have b:0<x:=oZ c a.1;rw[show-((r:C)+1)=((-(r+1):R):C) by push_cast;ring,<-mF b.le,k5]
 have g:y1 n (r:C)=((∫x:R in(n:R)..(n+1:R),zo (x-(n:R))*x^(-(r+4)):R):C):=by
  rw[y1,<-kO];refine nm fun x a=>?_;rw[nE (by linarith)] at a
  have b:0<x:=oZ c a.1;rw[show-((r:C)+4)=((-(r+4):R):C) by push_cast;ring,<-mF b.le,k5]
 rw[f,g];have i:=sn d e;have h:(∫x:R in(n:R)..(n+1:R),(x-(n:R))*x^(-(r+1)))=((1/(2*r))*((n:R)^(-r)-((n:R)+1)^(-r))-(1/12)*((n:R)^(-(r+1))-((n:R)+1)^(-(r+1))))+((r+1)*(r+2)*(r+3))*(∫x:R in(n:R)..(n+1:R),zo (x-(n:R))*x^(-(r+4))):=by linarith
 rw[h];push_cast;ring
lemma sr{r:R}(c:1<r):zN 1 (r:C)=(1:C)/(2*(r:C))-1/12+((r:C)+1)*((r:C)+2)*((r:C)+3)*zH (r:C):=by
 have a:0<r:=mb mf c;have b:0<r+1:=by linarith
 have d:oT (fun k:N=>(1/(2*r))*(((1+k:N):R)^(-r)-(((1+k:N):R)+1)^(-r))) (1/(2*r)):=by
  have h:=(x7 a).mul_left (1/2:R);convert h using 1
  ·ext k;field_simp[a.ne']
  all_goals field_simp[a.ne']
 have e:oT (fun k:N=>(1/12:R)*(((1+k:N):R)^(-(r+1))-(((1+k:N):R)+1)^(-(r+1)))) (1/12:R):=by
  have h:=(x7 b).mul_left ((r+1)/12);convert h using 1
  ·ext k;field_simp[b.ne']
  all_goals field_simp[b.ne']
 have f:oT (fun k:N=>(((1/(2*r))*(((1+k:N):R)^(-r)-(((1+k:N):R)+1)^(-r))-(1/12:R)*(((1+k:N):R)^(-(r+1))-(((1+k:N):R)+1)^(-(r+1))):R):C)) ((((1/(2*r))-(1/12:R):R):C)):=Complex.hasSum_ofReal.mpr (d.sub e)
 have g:oP (fun k:N=>y1 (1+k) (r:C)):=by
  have i:0<(r:C).re+3:=by simp;linarith
  refine Summable.of_norm ?_;refine Summable.of_nonneg_of_le (fun _=>oY _) (fun k=>wv (by omega) (by simp;linarith) nM) (x7 i).summable
 have j:oT (fun k:N=>(((r+1)*(r+2)*(r+3):R):C)*y1 (1+k) (r:C)) ((((r+1)*(r+2)*(r+3):R):C)*zH (r:C)):=g.hasSum.mul_left _;have l:=f.add j
 have m:(fun k:N=>zU (1+k) (r:C))=fun k:N=>
  (((1/(2*r))*(((1+k:N):R)^(-r)-(((1+k:N):R)+1)^(-r))- (1/12:R)*(((1+k:N):R)^(-(r+1))-(((1+k:N):R)+1)^(-(r+1))):R):C)+
  (((r+1)*(r+2)*(r+3):R):C)*y1 (1+k) (r:C):=by
  ext k
  exact sp (by omega) a
 rw[zN,m,l.tsum_eq];push_cast;ring
lemma ss{s:C}(g:-3<s.re):oE s=1+(s-1)*(1/2+s/12-s*(s+1)*(s+2)*(s+3)*zH s):=by
 let U:Set C:={w:C|-3<w.re};have c:IsOpen U:=h7 nw l5;have i:IsPreconnected U:=(fB (-3)).isPreconnected
 let G:C->C:=fun w=>
  1+(w-1)*(1/2+w/12-w*(w+1)*(w+2)*(w+3)*zH w)
 have j:oK C G U:=by have k:oK C (fun w:C=>1/2+w/12) U:=(mL (1/2:C)).add (differentiableOn_id.div_const 12);have l:oK C (fun w:C=>w*(w+1)*(w+2)*(w+3)) U:=(((differentiableOn_id.mul (differentiableOn_id.add (mL 1))).mul (differentiableOn_id.add (mL 2))).mul (differentiableOn_id.add (mL 3)));exact(mL (1:C)).add ((differentiableOn_id.sub (mL 1)).mul (k.sub (l.mul sh)))
 have o:oR C oE U:=differentiable_riemannZeta₁.differentiableOn.analyticOnNhd c;have p:oR C G U:=j.analyticOnNhd c
 have q:∀r:R,1<r->oE (r:C)=G (r:C):=by
  intro r t;have u:0<(r:C).re:=by simp;linarith
  have a:(r:C)≠1:=by
   intro h;have:r=1:=Complex.ofReal_inj.mp (by simpa using h)
   linarith
  have v:(r:C)≠0:=by
   intro h;have:r=0:=Complex.ofReal_inj.mp (by simpa using h)
   linarith
  have d:(r:C)-1≠0:=sub_ne_zero.mpr a;have y:oE (r:C)=((r:C)-1)*oD (r:C):=by rw[nO a,<-mul_assoc,mul_inv_cancel₀ d,one_mul]
  have e:=vf (a:=1) nM u a;simp only[fO,g9,l8,fs] at e;rw[y,e,sr t];dsimp[G];field_simp[d,v];ring
 have A:∃ᶠ z in 𝓝[≠] (2:C),oE z=G z:=by
  let b:N->C:=fun m=>(((2:R)+1/((m:R)+1):R):C)
  have B:Tendsto b atTop (𝓝[≠] (2:C)):=by
   refine kc _ ?_ ?_
   ·have f:Tendsto (fun m:N=>(2:R)+1/((m:R)+1)) atTop (𝓝 ((2:R)+0)):=(lF (x:=(2:R))).add k9;rw[add_zero] at f;simpa[b,gW] using(Complex.continuous_ofReal.tendsto (2:R)).comp f
   ·refine nt fun m=>?_;rw[fn];intro h;have J:(2:R)+1/((m:R)+1)=2:=Complex.ofReal_inj.mp (by simpa[b] using h)
    have D:(0:R)<1/((m:R)+1):=by positivity
    linarith
  rw[Filter.Frequently];intro E;obtain⟨m,F⟩:=(B.eventually E).exists;have D:(0:R)<1/((m:R)+1):=by positivity
  exact F (q ((2:R)+1/((m:R)+1)) (by linarith))
 have H:(2:C)∈U:=by change(-3:R)<(2:C).re;norm_num
 exact o.eqOn_of_preconnected_of_frequently_eq p i H A g
lemma xE{w:C}(t:-(11/4:R)<=w.re)(u:w.re<=8):‖oE w‖<=5*(|w.im|+12)^5:=by
 have b:-3<w.re:=by linarith
 rw[ss b];set B:R:=|w.im|+12;have v:(12:R)<=B:=by dsimp[B];linarith[mi w.im]
 have d:0<B:=by linarith
 have e:‖zH w‖<=4:=by
  have f:=si b
  have g:1/(w.re+3)<=4:=by
   rw[nR (by linarith)]
   linarith
  exact f.trans g
 have a:∀c:R,|c|<=3->‖w+(c:C)‖<=B:=by
  intro c h
  calc
   ‖w+(c:C)‖<=|(w+(c:C)).re|+|(w+(c:C)).im|:=l3 _
   _=|w.re+c|+|w.im|:=by simp
   _<=12+|w.im|:=by
    have y:|w.re+c|<=12:=by rw[F6];have z:=abs_le.mp h;constructor<;>linarith
    linarith
   _=B:=by dsimp[B];ring
 have i:‖w‖<=B:=by simpa using a 0 (by norm_num)
 have j:‖w-1‖<=B:=by simpa[jQ] using a (-1) (by norm_num)
 have k:‖w+1‖<=B:=by simpa using a 1 (by norm_num)
 have l:‖w+2‖<=B:=by simpa using a 2 (by norm_num)
 have m:‖w+3‖<=B:=by simpa using a 3 (by norm_num)
 have o:‖w*(w+1)*(w+2)*(w+3)*zH w‖<=4*B^4:=by
  simp only[nh];have p:‖w‖*‖w+1‖<=B*B:=n3 i k (oY _) d.le;have q:‖w‖*‖w+1‖*‖w+2‖<=B*B*B:=n3 p l (oY _) (by positivity)
  have r:‖w‖*‖w+1‖*‖w+2‖*‖w+3‖<=B*B*B*B:=n3 q m (oY _) (by positivity)
  have A:‖w‖*‖w+1‖*‖w+2‖*‖w+3‖*‖zH w‖<=(B*B*B*B)*4:=n3 r e (oY _) (by positivity)
  linarith[show(B*B*B*B)*4=4*B^4 by ring]
 have s:‖(1/2:C)+w/12-w*(w+1)*(w+2)*(w+3)*zH w‖<=1/2+B/12+4*B^4:=by
  calc
   ‖(1/2:C)+w/12-w*(w+1)*(w+2)*(w+3)*zH w‖<=‖(1/2:C)+w/12‖+‖w*(w+1)*(w+2)*(w+3)*zH w‖:=lJ _ _
   _<=(‖(1/2:C)‖+‖w/12‖)+4*B^4:=nT (mr _ _) o
   _<=(1/2+B/12)+4*B^4:=by
    have D:‖(1/2:C)‖=1/2:=by norm_num
    have E:‖w/12‖<=B/12:=by
     rw[mW,show‖(12:C)‖=(12:R) by norm_num]
     gcongr
    linarith
   _=1/2+B/12+4*B^4:=by ring
 have F:‖w-1‖*‖(1/2:C)+w/12-w*(w+1)*(w+2)*(w+3)*zH w‖<=B*(1/2+B/12+4*B^4):=n3 j s (oY _) d.le
 calc
  ‖(1:C)+(w-1)*(1/2+w/12-w*(w+1)*(w+2)*(w+3)*zH w)‖<=‖(1:C)‖+‖(w-1)*(1/2+w/12-w*(w+1)*(w+2)*(w+3)*zH w)‖:=mr _ _
  _=1+‖w-1‖*‖(1/2:C)+w/12-w*(w+1)*(w+2)*(w+3)*zH w‖:=by rw[il,nh]
  _<=1+B*(1/2+B/12+4*B^4):=by linarith
  _<=5*B^5:=by
   have G:12^2<=B^2:=by nlinarith
   have H:12^4<=B^4:=by nlinarith
   nlinarith
lemma x8:(1/2:R)<=oi 2:=by
 have b:oj 1<4:=by linarith[lG]
 have c:(4:R)=(2:R)^2:=by norm_num
 have a:=jz (nf 1) b;rw[mn,c,mB] at a;push_cast at a;linarith
lemma vA(s:C):oE s=0<->s∈oF:=by
 rw[gb];rcases j7 s 1 with rfl|a
 ·simp[ft]
 ·rw[nO a,f0,inv_eq_zero,sub_eq_zero];simp[a]
lemma st{s:C}(a:s≠1)(b:oD s≠0):oG oD s=-(s-1)⁻¹+oG oE s:=by
 have c:s-1≠0:=sub_ne_zero.mpr a;have d:(s-1)⁻¹≠0:=inv_ne_zero c
 have e:oE s≠0:=by intro f;apply b;rw[nO a,f,mul_zero]
 rw[mS,mS,lO a,nO a];field_simp[d,e]
lemma vB(t:R):(1/48:R)<=‖oE (((5/4:R):C)+I*(t:C))‖:=by
 let a:C:=((5/4:R):C)+I*(t:C);have b:a.re=5/4:=by simp[a]
 have c:a≠1:=by intro h;have:a.re=(1:C).re:=congrArg Complex.re h;rw[b,fz] at this;norm_num at this
 have d:(1/4:R)<=‖a-1‖:=by
  have e:|(a-1).re|=1/4:=by rw[F0,b,fz];norm_num
  rw[<-e];exact nq (a-1)
 have f:(1/12:R)<=‖oD a‖:=by
  have h:=wu (s:=a) (by rw[b];norm_num) (by rw[b];norm_num)
  rw[b] at h;linarith
 have g:a-1≠0:=sub_ne_zero.mpr c;have i:oE a=(a-1)*oD a:=by rw[nO c,<-mul_assoc,mul_inv_cancel₀ g,one_mul]
 rw[i,nh]
 calc
  (1/48:R)=(1/4:R)*(1/12:R):=by norm_num
  _<=‖a-1‖*‖oD a‖:=n3 d f (by positivity) (oY _)
lemma yh(t:R):(oF∩{a:C|-(1/4:R)<=a.re/\a.re<=11/4/\|a.im-t|<=1}).Finite/\(((oF∩{a:C|-(1/4:R)<=a.re/\a.re<=11/4/\|a.im-t|<=1}).ncard:N):R)<=16*oi (|t|+20):=by
 let b:C:=((5/4:R):C)+I*(t:C);have d:b.re=5/4:=by simp[b]
 have e:b.im=t:=by simp[b]
 have l:(0:R)<4:=by norm_num
 have m:(4:R)<5:=by norm_num
 have o:(1/48:R)<=‖oE b‖:=vB t;have f:oE b≠0:=norm_pos_iff.mp (by linarith)
 let M:R:=5*(|t|+16)^5
 have p:∀z∈sphere b 4,‖oE z‖<=M:=by
  intro z q;have g:‖z-b‖=4:=mem_sphere_iff_norm.mp q
  have r:|z.re-5/4|<=4:=by
   calc
    |z.re-5/4|=|(z-b).re|:=by simp[d]
    _<=‖z-b‖:=nq _
    _=4:=g
  have K:|z.im-t|<=4:=by
   calc
    |z.im-t|=|(z-b).im|:=by simp[e]
    _<=‖z-b‖:=nx _
    _=4:=g
  rw[F6] at r
  have L:|z.im|+12<=|t|+16:=by have h:|z.im|-|t|<=|z.im-t|:=jk z.im t;linarith
  calc
   ‖oE z‖<=5*(|z.im|+12)^5:=xE (by linarith) (by linarith)
   _<=5*(|t|+16)^5:=by gcongr
 obtain⟨c,_,s,_,u,_⟩:= ws l m differentiable_riemannZeta₁.differentiableOn f p;let S:Set C:=oF∩{a:C|-(1/4:R)<=a.re/\a.re<=11/4/\|a.im-t|<=1}
 have i:S⊆(c.toFinset:Set C):=by
  intro a ⟨v,P,Q,w⟩;rw[jX,FE]
  have y:a∈closedBall b (4/2):=by
   rw[j6]
   have T:‖a-b‖^2<=(4/2:R)^2:=by
    rw[jy,mX];have h:(a-b).re=a.re-5/4:=by simp[d]
    have A:(a-b).im=a.im-t:=by simp[e]
    rw[h,A];have U:(a.re-5/4)*(a.re-5/4)<=(3/2:R)^2:=by nlinarith
    have V:(a.im-t)*(a.im-t)<=1^2:=by nlinarith[abs_le.mp w]
    linarith
   nlinarith[oY (a-b)]
  exact(s a y).mp ((vA a).mpr v)
 have B:S.Finite:=c.toFinset.finite_toSet.subset i;refine⟨B,?_⟩
 have D:S.ncard<=c.length:=by
  calc
   S.ncard<=(c.toFinset:Set C).ncard:=kF i
   _=c.toFinset.card:=F7 _
   _<=c.length:=List.toFinset_card_le c
 have j:0<M:=by dsimp[M];positivity
 have E:0<M/‖oE b‖:=lS j (norm_pos_iff.mpr f)
 have F:M/‖oE b‖<=(|t|+20)^8:=by
  have G:(20:R)<=|t|+20:=by linarith[mi t]
  have H:(240:R)<=(|t|+20)^3:=by
   calc
    (240:R)<=20^3:=by norm_num
    _<=(|t|+20)^3:=oX (by norm_num) G 3
  have J:(|t|+16)^5<=(|t|+20)^5:=oX (by positivity) (by linarith) 5
  calc
   M/‖oE b‖<=M/(1/48:R):=ng j.le (by norm_num) o
   _=240*(|t|+16)^5:=by dsimp[M];ring
   _<=(|t|+20)^3*(|t|+20)^5:=n3 H J (by positivity) (by positivity)
   _=(|t|+20)^8:=by ring
 have W:oi (M/‖oE b‖)<=8*oi (|t|+20):=by have k:=n4 E F;rw[mB] at k;push_cast at k;linarith
 calc
  ((S.ncard:N):R)<=(c.length:R):=by exact_mod_cast D
  _<=2*oi (M/‖oE b‖):=u
  _<=16*oi (|t|+20):=by linarith
lemma ww{z:C}{d:R}(Y:1/2<=z.re)(a0:z.re<=2)(m:z≠1)(o:0<d)(i:∀b∈oF,-(1/4:R)<=b.re->b.re<=11/4->|b.im-z.im|<=3/2->d<=‖z-b‖):‖oG oD z‖<=1/‖z-1‖+(2/d+20)*(9*oi (|z.im|+20)):=by
 let a:C:=((5/4:R):C)+I*(z.im:C);have c:a.re=5/4:=by simp[a]
 have e:a.im=z.im:=by simp[a]
 have p:(0:R)<3:=by norm_num
 have q:(3:R)<4:=by norm_num
 have r:(1/48:R)<=‖oE a‖:=vB z.im;have g:oE a≠0:=norm_pos_iff.mp (by linarith)
 have s:z∈closedBall a ((3:R)/4):=by
  rw[j6]
  have t:z-a=((z.re-5/4:R):C):=by
   apply kP
   ·simp[c]
   ·simp[e]
  rw[t,n5,nb,F6];constructor<;>linarith
 let M:R:=5*(|z.im|+16)^5
 have u:∀w∈sphere a 3,‖oE w‖<=M:=by
  intro w v;have j:‖w-a‖=3:=mem_sphere_iff_norm.mp v
  have y:|w.re-5/4|<=3:=by
   calc
    |w.re-5/4|=|(w-a).re|:=by simp[c]
    _<=‖w-a‖:=nq _
    _=3:=j
  have a1:|w.im-z.im|<=3:=by
   calc
    |w.im-z.im|=|(w-a).im|:=by simp[e]
    _<=‖w-a‖:=nx _
    _=3:=j
  rw[F6] at y
  have a2:|w.im|+12<=|z.im|+16:=by have a3:|w.im|-|z.im|<=|w.im-z.im|:=jk w.im z.im;linarith
  calc
   ‖oE w‖<=5*(|w.im|+12)^5:=xE (by linarith) (by linarith)
   _<=5*(|z.im|+16)^5:=by gcongr
 have A:∀b∈closedBall a ((3:R)/2),oE b=0->d<=‖z-b‖:=by
  intro b B D;have k:‖b-a‖<=3/2:=mem_closedBall_iff_norm.mp B
  have E:|b.re-5/4|<=3/2:=by
   calc
    |b.re-5/4|=|(b-a).re|:=by simp[c]
    _<=‖b-a‖:=nq _
    _<=3/2:=k
  have F:|b.im-z.im|<=3/2:=by
   calc
    |b.im-z.im|=|(b-a).im|:=by simp[e]
    _<=‖b-a‖:=nx _
    _<=3/2:=k
  rw[F6] at E;exact i b ((vA b).mp D) (by linarith) (by linarith) F
 have G:oD z≠0:=by
  intro H;have J:=i z H (by linarith) (by linarith) (by simp;norm_num)
  rw[ls,lz] at J;linarith
 have a4:=s7 p q differentiable_riemannZeta₁.differentiableOn g u s o A;have l:0<M:=by dsimp[M];positivity
 have K:0<M/‖oE a‖:=lS l (norm_pos_iff.mpr g)
 have L:M/‖oE a‖<=(|z.im|+20)^8:=by
  have P:(20:R)<=|z.im|+20:=by linarith[mi z.im]
  have Q:(240:R)<=(|z.im|+20)^3:=by
   calc
    (240:R)<=20^3:=by norm_num
    _<=(|z.im|+20)^3:=oX (by norm_num) P 3
  have S:(|z.im|+16)^5<=(|z.im|+20)^5:=oX (by positivity) (by linarith) 5
  calc
   M/‖oE a‖<=M/(1/48:R):=ng l.le (by norm_num) r
   _=240*(|z.im|+16)^5:=by dsimp[M];ring
   _<=(|z.im|+20)^3*(|z.im|+20)^5:=n3 Q S (by positivity) (by positivity)
   _=(|z.im|+20)^8:=by ring
 have a5:(1:R)<=oi (|z.im|+20):=by
  have T:oj 1<=|z.im|+20:=by
   have a6:oj 1<=3:=by have h:=lG;linarith
   linarith[mi z.im]
  have f:=n4 (nf 1) T;rwa[mn] at f
 have U:oi (M/‖oE a‖)+1<=9*oi (|z.im|+20):=by have f:=n4 K L;rw[mB] at f;push_cast at f;linarith
 have V:0<=oi (M/‖oE a‖)+1:=by
  have W:‖oE a‖<=M:=by
   calc
    ‖oE a‖<=5*(|a.im|+12)^5:=xE (by rw[c];norm_num) (by rw[c];norm_num)
    _<=5*(|z.im|+16)^5:=by rw[e];gcongr;norm_num
  have:0<=oi (M/‖oE a‖):=nC ((jj (norm_pos_iff.mpr g)).mpr W);linarith
 have X:2/d+50/(3:R)<=2/d+20:=by norm_num
 have a7:(2/d+50/(3:R))*(oi (M/‖oE a‖)+1)<=(2/d+20)*(9*oi (|z.im|+20)):=n3 X U V (by positivity)
 rw[st m G]
 calc
  ‖-(z-1)⁻¹+oG oE z‖<=‖-(z-1)⁻¹‖+‖oG oE z‖:=mr _ _
  _=1/‖z-1‖+‖oG oE z‖:=by rw[lB,norm_inv,lm]
  _<=1/‖z-1‖+(2/d+50/(3:R))*(oi (M/‖oE a‖)+1):=by linarith
  _<=1/‖z-1‖+(2/d+20)*(9*oi (|z.im|+20)):=by linarith
lemma x9{a W:R}(m:0<W)(B:Finset R):∃x∈oB a (a+W),∀b∈B,W/(2*((B.card:R)+1))<=|x-b|:=by
 let c:N:=B.card+1;have j:(0:R)<(c:R):=by dsimp[c];positivity
 let d:N->R:=fun k=>a+W*(2*(k:R)+1)/(2*(c:R));let e:R:=W/(2*(c:R));have S:0<e:=by dsimp[e];positivity
 let i:R->Finset N:=fun b=>(ov c).filter (fun k=>|d k-b|<e)
 have t:∀b:R,(i b).card<=1:=by
  intro b;rw[Finset.card_le_one];intro f u g v;have w:|d f-b|<e:=(Finset.mem_filter.mp u).2;have y:|d g-b|<e:=(Finset.mem_filter.mp v).2
  have o:|d f-d g|<2*e:=by
   calc
    |d f-d g|=|(d f-b)-(d g-b)|:=by ring_nf
    _<=|d f-b|+|d g-b|:=abs_sub _ _
    _<e+e:=add_lt_add w y
    _=2*e:=by ring
  have z:d f-d g=(W/(c:R))*((f:R)-(g:R)):=by dsimp[d];field_simp[j.ne'];ring
  have A:2*e=(W/(c:R))*1:=by dsimp[e];field_simp[j.ne']
  rw[z,jl,nV (lS m j),A] at o;have p:|(f:R)-(g:R)|<1:=lt_of_mul_lt_mul_left o (lS m j).le;by_contra D;rcases gF D with l|E
  ·have F:(1:R)<=(g:R)-(f:R):=by
    have:f+1<=g:=l;have q:((f:R)+1)<=(g:R):=by exact_mod_cast this
    linarith
   rw[iN,nk (by linarith)] at p
   linarith
  ·have F:(1:R)<=(f:R)-(g:R):=by
    have:g+1<=f:=E;have q:((g:R)+1)<=(f:R):=by exact_mod_cast this
    linarith
   rw[nk (by linarith)] at p
   linarith
 have G:(B.biUnion i).card<(ov c).card:=by
  calc
   (B.biUnion i).card<=∑b∈B,(i b).card:=jm
   _<=∑_b∈B,1:=nd fun b _=>t b
   _=B.card:=by simp
   _<c:=by dsimp[c];omega
   _=(ov c).card:=(kd c).symm
 have H:∃k∈ov c,k∉B.biUnion i:=by by_contra r;push Not at r;exact(not_le_of_gt G) (j2 r)
 obtain⟨k,s,J⟩:=H;have K:k<c:=Finset.mem_range.mp s;refine⟨d k,?_,?_⟩
 ·constructor
  ·dsimp[d];have:0<=W*(2*(k:R)+1)/(2*(c:R)):=by positivity
   linarith
  ·dsimp[d]
   have T:2*(k:R)+1<=2*(c:R):=by
    have:k+1<=c:=K;have q:(k:R)+1<=(c:R):=by exact_mod_cast this
    linarith
   have U:W*(2*(k:R)+1)/(2*(c:R))<=W:=by
    rw[nR (by positivity)]
    nlinarith
   linarith
 ·intro b L;have M:k∉i b:=fun h=>J (Finset.mem_biUnion.mpr ⟨b,L,h⟩)
  have P:¬|d k-b|<e:=fun l=>
   M (Finset.mem_filter.mpr ⟨s,l⟩)
  have Q:e<=|d k-b|:=not_lt.mp P;simpa[e,c] using Q
lemma su:∃C_cut:R,0<C_cut/\∀T:R,20<=T->∃c∈oB T (T+1),(∀b∈oF,b.re∈oB (1/2:R) 2->b.im≠c/\b.im≠-c)/\∀σ∈oB (1/2:R) 2,‖oG oD ((σ:C)+Complex.I*(c:C))‖<=C_cut*(oi T)^2/\‖oG oD ((σ:C)-Complex.I*(c:C))‖<=C_cut*(oi T)^2:=by
 refine⟨30000,by norm_num,fun T a2=>?_⟩
 have a3:(2:R)<=oi T:=by
  have a4:(2:R)^4<=T:=by norm_num;linarith
  have v:=n4 (by positivity) a4
  rw[mB] at v;push_cast at v;linarith[x8]
 have w:∀u:R,|u|<=T+2->oi (|u|+20)<=2*oi T:=by
  intro u am;have a5:|u|+20<=T^2:=by nlinarith[mi u]
  have v:=n4 (by positivity) a5
  rw[mB] at v;push_cast at v;linarith
 have i:=yh (T-1/2);have j:=yh (T+3/2);have k:=yh (-(T-1/2));have l:=yh (-(T+3/2));let F:Finset C:=i.1.toFinset∪j.1.toFinset∪k.1.toFinset∪l.1.toFinset
 have a6:(F.card:R)<=128*oi T:=by
  have a7:F.card<=i.1.toFinset.card+j.1.toFinset.card+k.1.toFinset.card+l.1.toFinset.card:=by dsimp[F];exact(gc _ _).trans (gd ((gc _ _).trans (gd (gc _ _) _)) _)
  have an:(F.card:R)<=(i.1.toFinset.card:R)+(j.1.toFinset.card:R)+(k.1.toFinset.card:R)+(l.1.toFinset.card:R):=by exact_mod_cast a7
  have ao:(i.1.toFinset.card:R)<=32*oi T:=by
   have a8:i.1.toFinset.card=_:=(mT _ i.1).symm;have ap:(i.1.toFinset.card:R)<=16*oi (|T-1/2|+20):=by rw[a8];exact i.2
   have aq:=w (T-1/2) (by rw[nk (by linarith)];linarith)
   linarith
  have ar:(j.1.toFinset.card:R)<=32*oi T:=by
   have a9:j.1.toFinset.card=_:=(mT _ j.1).symm;have as:(j.1.toFinset.card:R)<=16*oi (|T+3/2|+20):=by rw[a9];exact j.2
   have au:=w (T+3/2) (by rw[nk (by linarith)];linarith)
   linarith
  have av:(k.1.toFinset.card:R)<=32*oi T:=by
   have aa:k.1.toFinset.card=_:=(mT _ k.1).symm;have aw:(k.1.toFinset.card:R)<=16*oi (|(-(T-1/2))|+20):=by rw[aa];exact k.2
   have ax:=w (-(T-1/2)) (by rw[kH,nk (by linarith)];linarith)
   linarith
  have ay:(l.1.toFinset.card:R)<=32*oi T:=by
   have ab:l.1.toFinset.card=_:=(mT _ l.1).symm;have az:(l.1.toFinset.card:R)<=16*oi (|(-(T+3/2))|+20):=by rw[ab];exact l.2
   have aA:=w (-(T+3/2)) (by rw[kH,nk (by linarith)];linarith)
   linarith
  linarith
 let B:Finset R:=F.image (fun b=>|b.im|)
 have aB:(B.card:R)<=128*oi T:=by
  calc
   (B.card:R)<=(F.card:R):=by exact_mod_cast F8
   _<=128*oi T:=a6
 obtain⟨c,q,D⟩:=x9 (a:=T) (W:=1) mf B;have S:20<=c:=nc a2 q.1;have aC:c<=T+1:=q.2;let d:R:=1/(2*((B.card:R)+1));have E:0<d:=by dsimp[d];positivity
 have ac:1/d<=258*oi T:=by dsimp[d];rw[fP];linarith
 have U:∀b∈oF,-(1/4:R)<=b.re->b.re<=11/4->|b.im-c|<=3/2->b∈F:=by
  intro b g m o p;have ad:=abs_le.mp p;by_cases ae:b.im<=T+1/2
  ·have af:b∈i.1.toFinset:=by
    rw[ml];exact⟨g,m,o,abs_le.mpr ⟨by linarith[q.1],by linarith⟩⟩
   dsimp[F];exact k1 _ (k1 _ (k1 _ af))
  ·have r:b∈j.1.toFinset:=by
    rw[ml];exact⟨g,m,o,abs_le.mpr ⟨by linarith,by linarith[q.2]⟩⟩
   dsimp[F];exact k1 _ (k1 _ (iO _ r))
 have V:∀b∈oF,-(1/4:R)<=b.re->b.re<=11/4->|b.im-(-c)|<=3/2->b∈F:=by
  intro b g m o p;have ad:=abs_le.mp p;by_cases ae:-(T+1/2)<=b.im
  ·have ag:b∈k.1.toFinset:=by
    rw[ml];exact⟨g,m,o,abs_le.mpr ⟨by linarith,by linarith[q.1]⟩⟩
   dsimp[F];exact k1 _ (iO _ ag)
  ·have ah:b∈l.1.toFinset:=by
    rw[ml];exact⟨g,m,o,abs_le.mpr ⟨by linarith[q.2],by linarith⟩⟩
   dsimp[F];exact iO _ ah
 have s:0<=c:=by linarith
 refine⟨c,q,?_,?_⟩
 ·intro b g G;constructor
  ·intro y;have J:b∈F:=U b g (by linarith[G.1]) (by linarith[G.2]) (by rw[y,ls,j8];norm_num)
   have t:|b.im|∈B:=mU _ J;have K:=D |b.im| t;rw[y,nk s,ls,j8] at K;linarith
  ·intro y;have J:b∈F:=V b g (by linarith[G.1]) (by linarith[G.2]) (by rw[y,ls,j8];norm_num)
   have t:|b.im|∈B:=mU _ J;have K:=D |b.im| t;rw[y,kH,nk s,ls,j8] at K;linarith
 ·intro σ H;let e:C:=(σ:C)+I*(c:C);let f:C:=(σ:C)-I*(c:C);have X:e.re=σ:=by simp[e]
  have z:e.im=c:=by simp[e]
  have Y:f.re=σ:=by simp[f]
  have A:f.im=-c:=by simp[f]
  have ai:e≠1:=by intro h;have:=congrArg Complex.im h;rw[z,FQ] at this;linarith
  have aj:f≠1:=by intro h;have:=congrArg Complex.im h;rw[A,FQ] at this;linarith
  have a0:oi (|c|+20)<=2*oi T:=w c (by rw[nk s];linarith)
  have a1:1/(20:R)+(2/d+20)*(9*(2*oi T))<=30000*(oi T)^2:=by
   have ak:2/d<=516*oi T:=by
    have al:2/d=2*(1/d):=by ring
    linarith only[al,ac]
   nlinarith only[ak,a3]
  constructor
  ·have r:‖oG oD e‖<=1/‖e-1‖+(2/d+20)*(9*oi (|e.im|+20)):=by
    refine ww (by rw[X];exact H.1) (by rw[X];exact H.2) ai E ?_
    intro b g m o p;rw[z] at p;have L:=U b g m o p;have t:|b.im|∈B:=mU _ L
    calc
     d<=|c-(|b.im|)|:=D (|b.im|) t
     _=|(|c|)-(|b.im|)|:=by rw[nk s]
     _<=|c-b.im|:=gG c b.im
     _=|(e-b).im|:=by simp[z]
     _<=‖e-b‖:=nx _
   have M:1/‖e-1‖<=1/20:=by
    have P:(20:R)<=‖e-1‖:=by
     calc
      (20:R)<=|c|:=by rw[nk s];exact S
      _=|(e-1).im|:=by simp[z]
      _<=‖e-1‖:=nx _
    exact np (by norm_num) P
   have Q:0<=2/d+20:=fD (mZ ms E.le) (by norm_num)
   rw[z] at r
   calc
    ‖oG oD e‖<=1/‖e-1‖+(2/d+20)*(9*oi (|c|+20)):=r
    _<=1/20+(2/d+20)*(9*(2*oi T)):=nT M (oV (by linarith only[a0]) Q)
    _<=30000*(oi T)^2:=a1
  ·have r:‖oG oD f‖<=1/‖f-1‖+(2/d+20)*(9*oi (|f.im|+20)):=by
    refine ww (by rw[Y];exact H.1) (by rw[Y];exact H.2) aj E ?_
    intro b g m o p;rw[A] at p;have L:=V b g m o p;have t:|b.im|∈B:=mU _ L
    calc
     d<=|c-(|b.im|)|:=D (|b.im|) t
     _=|(|(-c)|)-(|b.im|)|:=by rw[kH,nk s]
     _<=|-c-b.im|:=gG (-c) b.im
     _=|(f-b).im|:=by simp[A]
     _<=‖f-b‖:=nx _
   have M:1/‖f-1‖<=1/20:=by
    have P:(20:R)<=‖f-1‖:=by
     calc
      (20:R)<=|-c|:=by rw[kH,nk s];exact S
      _=|(f-1).im|:=by simp[A]
      _<=‖f-1‖:=nx _
    exact np (by norm_num) P
   have Q:0<=2/d+20:=fD (mZ ms E.le) (by norm_num)
   rw[A,kH] at r
   calc
    ‖oG oD f‖<=1/‖f-1‖+(2/d+20)*(9*oi (|c|+20)):=r
    _<=1/20+(2/d+20)*(9*(2*oi T)):=nT M (oV (by linarith only[a0]) Q)
    _<=30000*(oi T)^2:=a1
lemma sv:∃C_vert:R,0<C_vert/\∀T:R,20<=T->∃c∈oB (1/2:R) (1/2+1/oi T),(∀b∈oF,|b.im|<=T+1->b.re≠c)/\∀t∈oB (-(T+1)) (T+1),‖oG oD ((c:C)+Complex.I*(t:C))‖<=C_vert*T*(oi T)^3:=by
 refine⟨100000,by norm_num,fun T p=>?_⟩
 have S:(5/2:R)<oi 20:=by
  have U:oj 1<2.72:=by linarith[lG]
  have aq:oj 5<20^2:=by
   have V:(oj 1)^5=oj 5:=by rw[<-mI];norm_num
   rw[<-V];have g:(oj 1)^5<(2.72:R)^5:=pow_lt_pow_left₀ U (nf 1).le (by norm_num)
   linarith[show(2.72:R)^5<20^2 by norm_num]
  have ar:(oj (5/2:R))^2<(20:R)^2:=by
   have:(oj (5/2:R))^2=oj 5:=by rw[sq,<-mA];norm_num
   rwa[this]
  have X:oj (5/2:R)<20:=by nlinarith[nf (5/2:R)]
  have q:=jz (nf _) X;rwa[mn] at q
 have w:(5/2:R)<oi T:=oZ S (n4 (by norm_num) p)
 have y:0<oi T:=by linarith
 have E:∀u:R,|u|<=T+5->oi (|u|+20)<=2*oi T:=by
  intro u as;have Y:|u|+20<=T^2:=by nlinarith[mi u]
  have q:=n4 (by positivity) Y
  rw[mB] at q;push_cast at q;linarith
 let K:N:=⌈T⌉₊+3;let J:Finset Z:=ot (-(K:Z)) (K:Z);let e:Z->Finset C:=fun m=>(yh (m:R)).1.toFinset;let i:Finset C:=J.biUnion e
 have a0:(J.card:R)<=3*T:=by
  have a1:J.card=2*K+1:=by dsimp[J];rw[Int.card_Icc];omega
  have a2:(K:R)<=T+4:=by
   dsimp[K];push_cast;have F:(⌈T⌉₊:R)<T+1:=j3 (by linarith)
   linarith
  have G:(J.card:R)=2*(K:R)+1:=by exact_mod_cast a1
  linarith
 have a3:(i.card:R)<=96*T*oi T:=by
  have a4:i.card<=∑m∈J,(e m).card:=jm;have G:(i.card:R)<=∑m∈J,((e m).card:R):=by exact_mod_cast a4
  have a5:∀m∈J,((e m).card:R)<=32*oi T:=by
   intro m A;rw[nY] at A
   have a6:|(m:R)|<=T+5:=by
    have a2:(K:R)<=T+4:=by
     dsimp[K];push_cast;have F:(⌈T⌉₊:R)<T+1:=j3 (by linarith)
     linarith
    have g:-((K:Z):R)<=(m:R):=by exact_mod_cast A.1
    have j:(m:R)<=((K:Z):R):=by exact_mod_cast A.2
    rw[FT] at g j;exact abs_le.mpr ⟨by linarith,by linarith⟩
   have r:=(yh (m:R)).2
   have a7:(e m).card=(oF∩{b:C|-(1/4:R)<=b.re/\b.re<=11/4/\|b.im-(m:R)|<=1}).ncard:=by dsimp[e];exact(mT _ (yh (m:R)).1).symm
   have k:((e m).card:R)=(((oF∩{b:C|-(1/4:R)<=b.re/\b.re<=11/4/\|b.im-(m:R)|<=1}).ncard:N):R):=by exact_mod_cast a7
   rw[k];linarith[E (m:R) a6]
  calc
   (i.card:R)<=∑m∈J,((e m).card:R):=G
   _<=∑_m∈J,(32*oi T):=nd a5
   _=(J.card:R)*(32*oi T):=by simp
   _<=(3*T)*(32*oi T):=oW a0 (by positivity)
   _=96*T*oi T:=by ring
 let f:Finset R:=i.image Complex.re
 have au:(f.card:R)<=96*T*oi T:=by
  calc
   (f.card:R)<=(i.card:R):=by exact_mod_cast F8
   _<=96*T*oi T:=a3
 let W:R:=1/oi T;have a8:0<W:=by dsimp[W];positivity
 obtain⟨c,s,H⟩:=x9 (a:=1/2) a8 f
 have a9:c<=9/10:=by
  have av:W<=2/5:=by
   dsimp[W];rw[lv y (by norm_num)]
   linarith
  linarith[s.2]
 let d:R:=W/(2*((f.card:R)+1));have aa:0<d:=by dsimp[d];positivity
 have aw:1/d<=200*T*(oi T)^2:=by
  have g:1/d=oi T*(2*((f.card:R)+1)):=by dsimp[d,W];field_simp[y.ne']
  rw[g]
  have j:2*((f.card:R)+1)<=200*T*oi T:=by
   have ax:(1:R)<=T*oi T:=by nlinarith
   linarith
  calc
   oi T*(2*((f.card:R)+1))<=oi T*(200*T*oi T):=oV j y.le
   _=200*T*(oi T)^2:=by ring
 have L:∀b∈oF,-(1/4:R)<=b.re->b.re<=11/4->|b.im|<=T+5/2->b∈i:=by
  intro b l B D v;let m:Z:=⌊b.im⌋;have ay:(m:R)<=b.im:=Int.floor_le b.im;have az:b.im<(m:R)+1:=F9 b.im
  have ab:m∈J:=by
   rw[nY];have F:T<=(⌈T⌉₊:R):=f1 T
   have aA:T+3<=((K:Z):R):=by dsimp[K];push_cast;linarith
   have aB:=abs_le.mp v;have g:(-((K:Z)):R)<(m:R)+1:=by linarith
   have j:(m:R)<((K:Z):R):=by linarith
   have aC:-(K:Z)< m+1:=by exact_mod_cast g
   have aD:m<(K:Z):=by exact_mod_cast j
   omega
  refine Finset.mem_biUnion.mpr ⟨m,ab,?_⟩;dsimp[e];rw[ml];exact⟨l,B,D,abs_le.mpr ⟨by linarith,by linarith⟩⟩
 refine⟨c,s,?_,?_⟩
 ·intro b l v k;have ac:b∈i:=L b l (by linarith[k,s.1]) (by linarith[k,a9]) (by linarith)
  have r:b.re∈f:=mU Complex.re ac;have ad:=H b.re r;rw[k,ls,j8] at ad;linarith
 ·intro t M;let z:C:=(c:C)+I*(t:C);have o:z.re=c:=by simp[z]
  have P:z.im=t:=by simp[z]
  have ae:z≠1:=by intro h;have:=congrArg Complex.re h;rw[o,fz] at this;linarith
  have g:‖oG oD z‖<=1/‖z-1‖+(2/d+20)*(9*oi (|z.im|+20)):=by
   refine ww (by rw[o];exact s.1) (by rw[o];linarith) ae aa ?_
   intro b l B D v;rw[P] at v
   have af:|b.im|<=T+5/2:=by have aE:|t|<=T+1:=abs_le.mpr M;have aF:|b.im|-|t|<=|b.im-t|:=jk b.im t;linarith
   have ag:=L b l B D af;have r:b.re∈f:=mU Complex.re ag
   calc
    d<=|c-b.re|:=H b.re r
    _=|(z-b).re|:=by simp[o]
    _<=‖z-b‖:=nq _
  have ah:1/‖z-1‖<=10:=by
   have ai:(1/10:R)<=‖z-1‖:=by
    calc
     (1/10:R)<=1-c:=by linarith
     _=|c-1|:=by rw[fd (by linarith)];ring
     _=|(z-1).re|:=by simp[o]
     _<=‖z-1‖:=nq _
   have aj:=np (by norm_num:(0:R)<1/10) ai
   have ak:(1:R)/(1/10:R)=10:=by norm_num
   rwa[ak] at aj
  have aG:oi (|z.im|+20)<=2*oi T:=by rw[P];exact E t (by have:=abs_le.mpr M;linarith)
  have aH:2/d<=400*T*(oi T)^2:=by
   have:2/d=2*(1/d):=by ring
   linarith
  have al:(2/d+20)*(9*oi (|z.im|+20))<=(400*T*(oi T)^2+20)*(9*(2*oi T)):=by
   have am:0<=9*oi (|z.im|+20):=by
    have an:(1:R)<=|z.im|+20:=by linarith[mi z.im]
    exact nl (by norm_num) (nC an)
   have ao:0<=400*T*(oi T)^2+20:=by nlinarith
   exact n3 (by linarith) (by linarith) am ao
  calc
   ‖oG oD z‖<=1/‖z-1‖+(2/d+20)*(9*oi (|z.im|+20)):=g
   _<=10+(400*T*(oi T)^2+20)*(9*(2*oi T)):=nT ah al
   _<=100000*T*(oi T)^3:=by
    have Q:(1:R)<=T*(oi T)^2:=by nlinarith only[p,w]
    have ap:(1:R)<=T*(oi T)^3:=by nlinarith only[p,w,Q]
    nlinarith only[Q,ap,p,w]
def zJ(f:C->C)(a b L:R):C:=(∫x:R in a..b,f ((x:C)+((-L:R):C)*I))-(∫x:R in a..b,f ((x:C)+(L:C)*I))+I*(∫y:R in(-L)..L,f ((b:C)+(y:C)*I))-I*(∫y:R in(-L)..L,f ((a:C)+(y:C)*I))
lemma sw{a b L:R}(w:a<0)(i:0<b)(o:b<=L):1<=(zJ (fun s:C=>(1:C)/s) a b L).im:=by
 have p:0<L:=oZ i o;have q:a<=b:=kA (mb w i);have z:-L<=L:=by linarith
 have A:oN (fun x:R=>(1:C)/((x:C)+((-L:R):C)*I)):=by
  refine ka nw (by fun_prop) fun x h=>?_
  have j:=congrArg Complex.im h;simp at j;linarith
 have B:oN (fun x:R=>(1:C)/((x:C)+(L:C)*I)):=by
  refine ka nw (by fun_prop) fun x h=>?_
  have j:=congrArg Complex.im h;simp at j;linarith
 have r:oN (fun y:R=>(1:C)/((b:C)+(y:C)*I)):=by
  refine ka nw (by fun_prop) fun y h=>?_
  have k:=congrArg Complex.re h;simp at k;linarith
 have D:oN (fun y:R=>(1:C)/((a:C)+(y:C)*I)):=by
  refine ka nw (by fun_prop) fun y h=>?_
  have k:=congrArg Complex.re h;simp at k;linarith
 have M:0<=(∫x:R in a..b,(1:C)/((x:C)+((-L:R):C)*I)).im:=by
  have e:(∫x:R in a..b,(1:C)/((x:C)+((-L:R):C)*I)).im=∫x:R in a..b,((1:C)/((x:C)+((-L:R):C)*I)).im:=(Complex.imCLM.intervalIntegral_comp_comm (A.intervalIntegrable (μ:=volume) a b)).symm;rw[e];refine m6 q fun x _=>?_;rw[lm,Complex.inv_im];have l:(((x:C)+((-L:R):C)*I)).im=-L:=by simp
  rw[l,neg_neg];exact mZ p.le (jE _)
 have P:0<=-(∫x:R in a..b,(1:C)/((x:C)+(L:C)*I)).im:=by
  have e:(∫x:R in a..b,(1:C)/((x:C)+(L:C)*I)).im=∫x:R in a..b,((1:C)/((x:C)+(L:C)*I)).im:=(Complex.imCLM.intervalIntegral_comp_comm (B.intervalIntegrable (μ:=volume) a b)).symm;rw[e,<-jd];refine m6 q fun x _=>?_;rw[lm,Complex.inv_im];have l:(((x:C)+(L:C)*I)).im=L:=by simp
  rw[l,gZ,neg_neg];exact mZ p.le (jE _)
 have Q:0<=-(I*∫y:R in(-L)..L,(1:C)/((a:C)+(y:C)*I)).im:=by
  have m:(I*∫y:R in(-L)..L,(1:C)/((a:C)+(y:C)*I)).im=(∫y:R in(-L)..L,(1:C)/((a:C)+(y:C)*I)).re:=by simp[Complex.mul_im]
  have e:(∫y:R in(-L)..L,(1:C)/((a:C)+(y:C)*I)).re=∫y:R in(-L)..L,((1:C)/((a:C)+(y:C)*I)).re:=(Complex.reCLM.intervalIntegral_comp_comm (D.intervalIntegrable (μ:=volume) (-L) L)).symm;rw[m,e,<-jd];refine m6 z fun y _=>?_;rw[lm,F5];have E:(((a:C)+(y:C)*I)).re=a:=by simp
  rw[E,<-gZ];exact mZ (by linarith) (jE _)
 have S:1<=(I*∫y:R in(-L)..L,(1:C)/((b:C)+(y:C)*I)).im:=by
  have m:(I*∫y:R in(-L)..L,(1:C)/((b:C)+(y:C)*I)).im=(∫y:R in(-L)..L,(1:C)/((b:C)+(y:C)*I)).re:=by simp[Complex.mul_im]
  have e:(∫y:R in(-L)..L,(1:C)/((b:C)+(y:C)*I)).re=∫y:R in(-L)..L,((1:C)/((b:C)+(y:C)*I)).re:=(Complex.reCLM.intervalIntegral_comp_comm (r.intervalIntegrable (μ:=volume) (-L) L)).symm;rw[m,e];let d:R->R:=fun y=>((1:C)/((b:C)+(y:C)*I)).re;have g:oN d:=Complex.continuous_re.comp r
  have t:∀y:R,d y=b/(b^2+y^2):=by
   intro y;change((1:C)/((b:C)+(y:C)*I)).re=b/(b^2+y^2);rw[lm,F5,mX];have F:(((b:C)+(y:C)*I)).re=b:=by simp
   have G:(((b:C)+(y:C)*I)).im=y:=by simp
   rw[F,G];ring
  have u:∀y:R,0<=d y:=fun y=>by rw[t];positivity
  have T:=nr (a:=-L) (b:=-b) (c:=L) (f:=d) (g.intervalIntegrable (μ:=volume) (-L) (-b)) (g.intervalIntegrable (μ:=volume) (-b) L);have U:=nr (a:=-b) (b:=b) (c:=L) (f:=d) (g.intervalIntegrable (μ:=volume) (-b) b) (g.intervalIntegrable (μ:=volume) b L);have V:0<=∫y:R in(-L)..(-b),d y:=m6 (by linarith) fun y _=>u y
  have W:0<=∫y:R in b..L,d y:=m6 o fun y _=>u y
  have X:1<=∫y:R in(-b)..b,d y:=by
   have H:∀y∈oB (-b) b,1/(2*b)<=d y:=by
    intro y v;rw[t,lv (by positivity) (by positivity)]
    have Y:y^2<=b^2:=by nlinarith[v.1,v.2]
    nlinarith
   have J:oI (fun _:R=>1/(2*b)) volume (-b) b:=mo;have K:=nU (by linarith:-b<=b) J (g.intervalIntegrable (μ:=volume) (-b) b) H
   rw[m9,lX] at K
   have a0:(b- -b)*(1/(2*b))=1:=by field_simp[i.ne'];ring
   linarith
  change 1<=∫y:R in(-L)..L,d y;linarith
 unfold zJ;simp only[Gl,gg];linarith
lemma sx{g:C->C}{U:Set C}{a b L:R}(o:a<0)(l:0<b)(w:b<=L)(H:IsOpen U)(A:Icc a b ×ℂ Icc (-L) L⊆U)(J:oK C g U):‖g 0‖<=‖zJ (fun z=>g z/z) a b L‖:=by
 have K:0<L:=oZ l w;have i:a<=b:=kA (mb o l);have j:-L<=L:=by linarith
 have M:(0:C)∈Icc a b ×ℂ Icc (-L) L:=by
  constructor
  ·simp[o.le,l.le]
  ·simp[K.le]
 have P:U∈𝓝 (0:C):=H.mem_nhds (A M);have Q:oK C (dslope g 0) U:=(differentiableOn_dslope P).mpr J;let e:C:=(a:C)+((-L:R):C)*I;let f:C:=(b:C)+(L:C)*I
 have B:[[e.re,f.re]] ×ℂ [[e.im,f.im]]=Icc a b ×ℂ Icc (-L) L:=by
  have p:e.re=a:=by simp[e]
  have q:f.re=b:=by simp[f]
  have k:e.im=-L:=by simp[e]
  have r:f.im=L:=by simp[f]
  rw[p,q,k,r,nE i,nE j]
 have D:oK C (dslope g 0) ([[e.re,f.re]] ×ℂ [[e.im,f.im]]):=by rw[B];exact Q.mono A
 have S:zJ (dslope g 0) a b L=0:=by
  have T:=k6 (dslope g 0) e f D;have p:e.re=a:=by simp[e]
  have q:f.re=b:=by simp[f]
  have k:e.im=-L:=by simp[e]
  have r:f.im=L:=by simp[f]
  simpa[zJ,p,q,k,r,lX] using T
 have V:oM (dslope g 0) (Icc a b ×ℂ Icc (-L) L):=by rw[<-B];exact D.continuousOn
 have W:∀z:C,z≠0->g z/z=dslope g 0 z+g 0*((1:C)/z):=by intro z E;rw[jo g E,kg,sub_zero];field_simp[E];ring
 have m:∀(γ:R->C) (c d:R),c<=d->oN γ->(∀t∈oB c d,γ t∈Icc a b ×ℂ Icc (-L) L)->(∀t:R,γ t≠0)->(∫t:R in c..d,g (γ t)/γ t)=(∫t:R in c..d,dslope g 0 (γ t))+g 0*(∫t:R in c..d,(1:C)/γ t):=by
  intro γ c d X F Y G
  have a0:oM (fun t:R=>dslope g 0 (γ t)) (oA c d):=by rw[nE X];exact V.comp F.continuousOn Y
  have a1:oN (fun t:R=>(1:C)/γ t):=ka nw F fun t=>G t;have a2:oI (fun t:R=>dslope g 0 (γ t)) volume c d:=a0.intervalIntegrable;have a3:oI (fun t:R=>g 0*((1:C)/γ t)) volume c d:=(a1.const_mul (g 0)).intervalIntegrable c d;have a4:(∫t:R in c..d,g (γ t)/γ t)=∫t:R in c..d,(dslope g 0 (γ t)+g 0*((1:C)/γ t)):=nm fun t _=>W (γ t) (G t);rw[a4,nL a2 a3,n0]
 have a5:=m (fun x:R=>(x:C)+((-L:R):C)*I) a b i (by fun_prop) (fun x u=>⟨by simpa using u,by simp[j]⟩) (fun x h=>by have:=congrArg Complex.im h;simp at this;linarith)
 have a6:=m (fun x:R=>(x:C)+(L:C)*I) a b i (by fun_prop) (fun x u=>⟨by simpa using u,by simp[j]⟩) (fun x h=>by have:=congrArg Complex.im h;simp at this;linarith)
 have a7:=m (fun y:R=>(b:C)+(y:C)*I) (-L) L j (by fun_prop) (fun y v=>⟨by simp[i],by simpa using v⟩) (fun y h=>by have:=congrArg Complex.re h;simp at this;linarith)
 have a8:=m (fun y:R=>(a:C)+(y:C)*I) (-L) L j (by fun_prop) (fun y v=>⟨by simp[i],by simpa using v⟩) (fun y h=>by have:=congrArg Complex.re h;simp at this;linarith)
 have a9:zJ (fun z=>g z/z) a b L=zJ (dslope g 0) a b L+g 0*zJ (fun s=>(1:C)/s) a b L:=by unfold zJ;rw[a5,a6,a7,a8];ring
 rw[a9,S,zero_add,nh];have k:=sw o l w
 have aa:1<=‖zJ (fun s=>(1:C)/s) a b L‖:=by
  calc
   (1:R)<=(zJ (fun s=>(1:C)/s) a b L).im:=k
   _<=|(zJ (fun s=>(1:C)/s) a b L).im|:=mq _
   _<=‖zJ (fun s=>(1:C)/s) a b L‖:=nx _
 calc
  ‖g 0‖=‖g 0‖*1:=(mul_one _).symm
  _<=‖g 0‖*‖zJ (fun s=>(1:C)/s) a b L‖:=oV aa (oY _)
lemma vC{c d:R}(b:c<=d){h:R->R}(q:oM h (oB c d)):(∫y:R in c..d,h y)^2<=(d-c)*∫y:R in c..d,(h y)^2:=by
 rcases jW b with rfl|k
 ·simp
 have e:0<d-c:=sub_pos.mpr k;have l:oA c d=oB c d:=nE b;have f:oM h (oA c d):=by rwa[l]
 have m:oI h volume c d:=f.intervalIntegrable;have g:oI (fun y=>(h y)^2) volume c d:=(f.pow 2).intervalIntegrable;let a:R:=(∫y:R in c..d,h y)/(d-c)
 have i:0<=∫y:R in c..d,((h y)^2-2*a*h y+a^2):=by
  refine m6 b fun y _=>?_;have:(h y)^2-2*a*h y+a^2=(h y-a)^2:=by ring
  rw[this];exact mc _
 have j:oI (fun y=>2*a*h y) volume c d:=m.const_mul (2*a);have o:oI (fun y=>(h y)^2-2*a*h y) volume c d:=g.sub j;rw[nL o mo,ly g j,n0,m9,lX] at i;have r:=nl e.le i;have p:a*(d-c)=∫y:R in c..d,h y:=kS _ e.ne'
 have s:(d-c)*((∫y:R in c..d,(h y)^2)-2*a*(∫y:R in c..d,h y)+(d-c)*a^2)=(d-c)*(∫y:R in c..d,(h y)^2)-(∫y:R in c..d,h y)^2:=by
  calc
   (d-c)*((∫y:R in c..d,(h y)^2)-2*a*(∫y:R in c..d,h y)+(d-c)*a^2)=(d-c)*(∫y:R in c..d,(h y)^2)-2*(a*(d-c))*(∫y:R in c..d,h y)+(a*(d-c))^2:=by ring
   _=(d-c)*(∫y:R in c..d,(h y)^2)-(∫y:R in c..d,h y)^2:=by rw[p];ring
 linarith
lemma sy{D:R}(m:0<D)(A:Finset C):∃S⊆A,(∀x∈S,∀y∈S,x≠y->D<=|x.im-y.im|)/\∀z∈A,∃x∈S,|z.im-x.im|<D:=by
 induction o:A.card using fu generalizing A with
 |h n ih=>
  by_cases b:A.Nonempty
  ·obtain⟨x₀,e⟩:=b;let a:Finset C:=A.filter (fun z=>D<=|z.im-x₀.im|);have p:x₀∉a:=by simp[a,not_le_of_gt m]
   have f:a⊆A:=Finset.filter_subset _ A
   have q:a.card<n:=by rw[<-o];exact Finset.card_lt_card ⟨f,fun h=>p (h e)⟩
   obtain⟨g,c,r,s⟩:=ih a.card q a rfl;refine⟨insert x₀ g,Finset.insert_subset_iff.mpr ⟨e,c.trans f⟩,?_,?_⟩
   ·intro x t y i j;rcases Finset.mem_insert.mp t with rfl|k
    ·rcases Finset.mem_insert.mp i with rfl|d
     ·exact False.elim (j rfl)
     ·have u:=c d;have v:=(Finset.mem_filter.mp u).2;rwa[iN] at v
    ·rcases Finset.mem_insert.mp i with rfl|d
     ·exact(Finset.mem_filter.mp (c k)).2
     ·exact r x k y d j
   ·intro z w;by_cases l:|z.im-x₀.im|<D
    ·exact⟨x₀,fH x₀ g,l⟩
    ·obtain⟨x,B,E⟩:=s z (Finset.mem_filter.mpr ⟨w,not_lt.mp l⟩);exact⟨x,ip B,E⟩
  ·rw[Finset.not_nonempty_iff_eq_empty] at b;subst b;exact⟨∅,Finset.Subset.refl _,by simp,by simp⟩
lemma vD{L A B:R}(Y:0<L)(D:A<=B){F:R->R}(s:oM F (oB A B))(q:∀u∈oB A B,0<=F u)(S:Finset C)(t:∀x∈S,A<=x.im-L/\x.im+L<=B)(v:∀x∈S,∀y∈S,x≠y->2*L<=|x.im-y.im|):(∑x∈S,∫u:R in(x.im-L)..(x.im+L),F u)<=∫u:R in A..B,F u:=by
 induction w:S.card generalizing S B with
 |zero=>
  rw[Finset.card_eq_zero.mp w,nH];exact m6 D fun u f=>q u ⟨f.1,f.2⟩
 |succ k ih=>
  have E:S.Nonempty:=Finset.card_pos.mp (by omega)
  obtain⟨e,m,G⟩:=S.exists_max_image Complex.im E;let h:Finset C:=S.erase e
  have H:h.card=k:=by dsimp[h];rw[Finset.card_erase_of_mem m,w];omega
  obtain⟨J,i⟩:=t e m;let g:R:=e.im-L;have j:A<=g:=J;have l:g<=e.im+L:=by dsimp[g];linarith
  have K:∀y∈h,A<=y.im-L/\y.im+L<=g:=by
   intro y o;have r:y∈S:=iB o;have M:y≠e:=Finset.ne_of_mem_erase o;have a0:y.im<=e.im:=G y r;have P:=v e m y r M.symm;rw[nk (by linarith)] at P
   exact⟨(t y r).1,by dsimp[g];linarith⟩
  have Q:∀x∈h,∀y∈h,x≠y->2*L<=|x.im-y.im|:=fun x T y o U=>v x (iB T) y (iB o) U;have z:oB A g⊆oB A B:=fun u f=>⟨f.1,f.2.trans (l.trans i)⟩;have a1:=ih j (s.mono z) (fun u f=>q u (z f)) h K Q H
  have p:∀c d:R,A<=c->c<=d->d<=B->oI F volume c d:=by intro c d V W X;refine(ContinuousOn.mono s ?_).intervalIntegrable;rw[nE W];exact fun u f=>⟨nc V f.1,nc f.2 X⟩
  have a2:=nr (a:=A) (b:=g) (c:=e.im+L) (p A g nM j (l.trans i)) (p g (e.im+L) j l i);have a3:=nr (a:=A) (b:=e.im+L) (c:=B) (p A (e.im+L) nM (j.trans l) i) (p (e.im+L) B (j.trans l) i nM)
  have a4:0<=∫u:R in(e.im+L)..B,F u:=m6 i fun u f=>
   q u ⟨nc (j.trans l) f.1,f.2⟩
  rw[<-Finset.add_sum_erase S _ m];change(∫u:R in g..(e.im+L),F u)+(∑x∈h,∫u:R in(x.im-L)..(x.im+L),F u)<=∫u:R in A..B,F u;linarith
lemma wx{b M:Type*}[TopologicalSpace M][AddCommMonoid M][ContinuousAdd M](s:Finset b){f:b->R->M}(c:∀i∈s,oN (f i)):oN (fun u:R=>∑i∈s,f i u):=by
 induction s using Finset.cons_induction with
 |empty=>simpa using nw
 |cons a t e ih=>
  simp_rw[Finset.sum_cons];exact(c a (Finset.mem_cons_self a t)).add (ih fun i d=>c i (Finset.mem_cons_of_mem d))
lemma vE{a A B:R}(c:a≠0):‖∫u:R in A..B,oq (I*(u:C)*(a:C))‖<=2/|a|:=by
 have d:I*(a:C)≠0:=je I_ne_zero (Complex.ofReal_ne_zero.mpr c);let F:R->C:=fun u=>oq (I*(u:C)*(a:C))/(I*(a:C))
 have e:∀u∈oA A B,oJ F (oq (I*(u:C)*(a:C))) u:=by
  intro u _
  have f:oJ (fun t:R=>I*(t:C)*(a:C)) (I*(a:C)) u:=by have g:oJ (fun t:R=>(t:C)) 1 u:=Complex.ofRealCLM.hasDerivAt;have h:=(g.const_mul I).mul_const (a:C);simpa[mul_assoc] using h
  have i:=f.cexp.div_const (I*(a:C));refine i.congr_deriv ?_;exact j9 _ d
 have j:oN (fun u:R=>oq (I*(u:C)*(a:C))):=by fun_prop
 have k:oI (fun u:R=>oq (I*(u:C)*(a:C))) volume A B:=j.intervalIntegrable A B;rw[nv e k];dsimp[F];rw[<-Go,mW,nh,lR,one_mul,n5,nb]
 have b:∀t:R,‖oq (I*(t:C)*(a:C))‖=1:=by
  intro t;have l:I*(t:C)*(a:C)=(((t*a:R):C)*I):=by push_cast;ring
  rw[l,g6]
 calc
  ‖oq (I*(B:C)*(a:C))-oq (I*(A:C)*(a:C))‖/|a|<=(‖oq (I*(B:C)*(a:C))‖+‖oq (I*(A:C)*(a:C))‖)/|a|:=by gcongr;exact lJ _ _
  _=2/|a|:=by rw[b B,b A];norm_num
lemma vF{m n:N}(r:1<=m)(g:m<n)(h:n<=2*m):((n:R)-(m:R))/(2*(m:R))<=oi (n:R)-oi (m:R):=by
 have a:(0:R)<(m:R):=by exact_mod_cast (show 0< m by omega)
 have s:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 have d:(m:R)<(n:R):=by exact_mod_cast g
 have i:(n:R)<=2*(m:R):=by exact_mod_cast h
 have j:oM oi (Icc (m:R) (n:R)):=by intro y b;exact(k0 (oZ a b.1).ne').continuousWithinAt
 have k:∀y∈Ioo (m:R) (n:R),oJ oi y⁻¹ y:=fun y b=>lV (mb a b.1).ne';obtain⟨c,e,l⟩:=mh oi (fun y=>y⁻¹) d j k;have o:0<c:=mb a e.1;have p:c<=2*(m:R):=nc e.2.le i;have f:0<(n:R)-(m:R):=sub_pos.mpr d
 have q:oi (n:R)-oi (m:R)=((n:R)-(m:R))/c:=by have:=(div_eq_iff f.ne').mp l.symm;rw[inv_mul_eq_div] at this;exact this
 rw[q];exact ng f.le o p
lemma vG{N₁ N₂:N}(K:1<=N₁)(c:N->C){A B:R}(an:A<=B):(∫u:R in A..B,‖∑n∈ot N₁ N₂,c n*(n:C)^(-((u:C)*I))‖^2)<=(B-A)*(∑n∈ot N₁ N₂,‖c n‖^2)+4*(∑n∈ot N₁ N₂,‖c n‖)^2+8*∑m∈ot N₁ N₂,∑n∈ot (m+1) (min N₂ (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))):=by
 let S:Finset N:=ot N₁ N₂
 have i:∀n∈S,0<n:=by intro n j;have:=(Finset.mem_Icc.mp j).1;omega
 have L:∀n∈S,∀u:R,(n:C)^(-((u:C)*I))=oq (-I*(u:C)*(oi (n:R):C)):=by
  intro n j u;have M:(0:R)<(n:R):=by exact_mod_cast i n j
  have w:(n:C)≠0:=Complex.ofReal_ne_zero.mpr M.ne';rw[l9 w,<-nG,<-k2 M.le];congr 1;ring
 let f:N->N->R->R:=fun m n u=>
  ((c m*conj (c n))*oq (I*(u:C)*((oi (n:R)-oi (m:R):R):C))).re
 have a0:∀u:R,‖∑n∈S,c n*(n:C)^(-((u:C)*I))‖^2=∑m∈S,∑n∈S,f m n u:=by
  intro u;let z:C:=∑n∈S,c n*(n:C)^(-((u:C)*I));have a1:‖z‖^2=(z*conj z).re:=by rw[<-kJ,FU,lU]
  change‖z‖^2=_;rw[a1];dsimp[z];rw[map_sum,kC];simp_rw[nF];rw[gB];refine n1 rfl fun m k=>?_;rw[gB];refine n1 rfl fun n j=>?_;dsimp[f];congr 1;rw[L m k u,L n j u,fI,<-FO]
  have a2:conj (-I*(u:C)*(oi (n:R):C))=I*(u:C)*(oi (n:R):C):=by rw[fI,fI,map_neg,conj_I,km,km];ring
  rw[a2];have a3:(c m*oq (-I*(u:C)*(oi (m:R):C)))*(conj (c n)*oq (I*(u:C)*(oi (n:R):C)))=(c m*conj (c n))*(oq (-I*(u:C)*(oi (m:R):C))*oq (I*(u:C)*(oi (n:R):C))):=by ring
  rw[a3,<-l0];congr 2;push_cast;ring
 have P:∀m n:N,oN (f m n):=by intro m n;dsimp[f];fun_prop
 have a4:(∫u:R in A..B,‖∑n∈S,c n*(n:C)^(-((u:C)*I))‖^2)=∑m∈S,∑n∈S,∫u:R in A..B,f m n u:=by
  simp_rw[a0];rw[kx]
  ·refine n1 rfl fun m _=>?_;rw[kx];intro n _;exact(P m n).intervalIntegrable A B
  ·intro m _;have a5:oN (fun u:R=>∑n∈S,f m n u):=wx S fun n _=>P m n;exact a5.intervalIntegrable A B
 rw[a4]
 let e:N->N->R:=fun m n=>
  if m<n/\n<=2*m then 4*‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))) else 0
 have a6:∀m∈S,∀n∈S,(∫u:R in A..B,f m n u)<=(if m=n then(B-A)*‖c n‖^2 else 0)+4*‖c m‖*‖c n‖+e m n+e n m:=by
  intro m k n j
  have o:∀a b:N,0<=e a b:=by
   intro a b;dsimp[e];split_ifs with h
   ·have p:(a:R)<(b:R):=by exact_mod_cast h.1
    have ao:0<(b:R)-(a:R):=sub_pos.mpr p;positivity
   ·rfl
  rcases lt_trichotomy m n with p|rfl|r
  ·have s:m≠n:=p.ne;let d:R:=oi (n:R)-oi (m:R);have t:(0:R)<(m:R):=by exact_mod_cast i m k
   have i:(0:R)<(n:R):=by exact_mod_cast i n j
   have y:0<d:=sub_pos.mpr (jz t (by exact_mod_cast p))
   have D:oN (fun u:R=>(c m*conj (c n))*oq (I*(u:C)*(d:C))):=by fun_prop
   have E:oI (fun u:R=>(c m*conj (c n))*oq (I*(u:C)*(d:C))) volume A B:=D.intervalIntegrable A B
   have F:(∫u:R in A..B,f m n u)=((c m*conj (c n))*∫u:R in A..B,oq (I*(u:C)*(d:C))).re:=by have l:=Complex.reCLM.intervalIntegral_comp_comm E;rw[n0] at l;exact l
   have a7:(∫u:R in A..B,f m n u)<=‖c m‖*‖c n‖*(2/d):=by
    rw[F]
    calc
     ((c m*conj (c n))*∫u:R in A..B,oq (I*(u:C)*(d:C))).re<=‖(c m*conj (c n))*∫u:R in A..B,oq (I*(u:C)*(d:C))‖:=(mq _).trans (nq _)
     _=‖c m‖*‖c n‖*‖∫u:R in A..B,oq (I*(u:C)*(d:C))‖:=by rw[nh,nh,RCLike.norm_conj]
     _<=‖c m‖*‖c n‖*(2/|d|):=oV (vE y.ne') (by positivity)
     _=‖c m‖*‖c n‖*(2/d):=by rw[nV y]
   by_cases Q:n<=2*m
   ·have T:=vF (nc K (Finset.mem_Icc.mp k).1) p Q;have G:(m:R)<(n:R):=by exact_mod_cast p
    have H:0<(n:R)-(m:R):=sub_pos.mpr G
    have q:2/d<=4*((m:R)/((n:R)-(m:R))):=by
     have l:=np (lS H (by positivity)) T
     rw[one_div_div] at l;have a8:=oV l (ms (α:=R));linarith[show(2:R)*(1/d)=2/d by ring, show(2:R)*(2*(m:R)/((n:R)-(m:R)))=4*((m:R)/((n:R)-(m:R))) by ring]
    have a9:‖c m‖*‖c n‖*(2/d)<=e m n:=by simp only[e,p,Q,and_self,↓reduceIte];have v:=oV q (nl (oY (c m)) (oY (c n)));linarith
    have U:0<=4*‖c m‖*‖c n‖:=by positivity
    have ap:=o n m;simp only[s,↓reduceIte,zero_add];linarith
   ·have aq:2*(m:R)<(n:R):=by
     have:2*m<n:=by omega
     exact_mod_cast this
    have T:(1/2:R)<=d:=by
     dsimp[d];rw[<-iJ i.ne' t.ne']
     have J:(2:R)<=(n:R)/(m:R):=by rw[ny t];linarith
     exact x8.trans (n4 iA J)
    have q:2/d<=4:=by rw[nR y];linarith
    have aa:‖c m‖*‖c n‖*(2/d)<=4*‖c m‖*‖c n‖:=by have v:=oV q (nl (oY (c m)) (oY (c n)));linarith
    have ab:=o m n;have ac:=o n m;simp only[s,↓reduceIte,zero_add];linarith
  ·have ad:∀u:R,f m m u=‖c m‖^2:=by
    intro u;dsimp[f];rw[ls,kn,mul_zero,kz,mul_one,FU,lU,kJ]
   simp_rw[ad];rw[m9,lX];have U:0<=4*‖c m‖*‖c m‖:=by positivity
   have ar:=o m m;simp only[↓reduceIte];linarith
  ·have s:m≠n:=r.ne';let d:R:=oi (n:R)-oi (m:R);let g:R:=oi (m:R)-oi (n:R);have t:(0:R)<(m:R):=by exact_mod_cast i m k
   have i:(0:R)<(n:R):=by exact_mod_cast i n j
   have V:0<g:=sub_pos.mpr (jz i (by exact_mod_cast r))
   have W:|d|=g:=by
    have ae:d=-g:=by dsimp[d,g];ring
    rw[ae,kH,nV V]
   have af:d≠0:=by intro w;rw[w,j8] at W;linarith
   have D:oN (fun u:R=>(c m*conj (c n))*oq (I*(u:C)*(d:C))):=by fun_prop
   have E:oI (fun u:R=>(c m*conj (c n))*oq (I*(u:C)*(d:C))) volume A B:=D.intervalIntegrable A B
   have F:(∫u:R in A..B,f m n u)=((c m*conj (c n))*∫u:R in A..B,oq (I*(u:C)*(d:C))).re:=by have l:=Complex.reCLM.intervalIntegral_comp_comm E;rw[n0] at l;exact l
   have a7:(∫u:R in A..B,f m n u)<=‖c m‖*‖c n‖*(2/g):=by
    rw[F]
    calc
     ((c m*conj (c n))*∫u:R in A..B,oq (I*(u:C)*(d:C))).re<=‖(c m*conj (c n))*∫u:R in A..B,oq (I*(u:C)*(d:C))‖:=(mq _).trans (nq _)
     _=‖c m‖*‖c n‖*‖∫u:R in A..B,oq (I*(u:C)*(d:C))‖:=by rw[nh,nh,RCLike.norm_conj]
     _<=‖c m‖*‖c n‖*(2/|d|):=oV (vE af) (by positivity)
     _=‖c m‖*‖c n‖*(2/g):=by rw[W]
   by_cases X:m<=2*n
   ·have Y:=vF (nc K (Finset.mem_Icc.mp j).1) r X;have G:(n:R)<(m:R):=by exact_mod_cast r
    have H:0<(m:R)-(n:R):=sub_pos.mpr G
    have q:2/g<=4*((n:R)/((m:R)-(n:R))):=by
     have l:=np (lS H (by positivity)) Y
     rw[one_div_div] at l;have a8:=oV l (ms (α:=R));linarith[show(2:R)*(1/g)=2/g by ring, show(2:R)*(2*(n:R)/((m:R)-(n:R)))=4*((n:R)/((m:R)-(n:R))) by ring]
    have a9:‖c m‖*‖c n‖*(2/g)<=e n m:=by simp only[e,r,X,and_self,↓reduceIte];have v:=oV q (nl (oY (c m)) (oY (c n)));linarith
    have U:0<=4*‖c m‖*‖c n‖:=by positivity
    have as:=o m n;simp only[s,↓reduceIte,zero_add];linarith
   ·have au:2*(n:R)<(m:R):=by
     have:2*n< m:=by omega
     exact_mod_cast this
    have Y:(1/2:R)<=g:=by
     dsimp[g];rw[<-iJ t.ne' i.ne']
     have J:(2:R)<=(m:R)/(n:R):=by rw[ny i];linarith
     exact x8.trans (n4 iA J)
    have q:2/g<=4:=by rw[nR V];linarith
    have aa:‖c m‖*‖c n‖*(2/g)<=4*‖c m‖*‖c n‖:=by have v:=oV q (nl (oY (c m)) (oY (c n)));linarith
    have ab:=o m n;have ac:=o n m;simp only[s,↓reduceIte,zero_add];linarith
 have ag:(∑m∈S,∑n∈S,∫u:R in A..B,f m n u)<=∑m∈S,∑n∈S,((if m=n then(B-A)*‖c n‖^2 else 0)+4*‖c m‖*‖c n‖+e m n+e n m):=nd fun m k=>nd fun n j=>a6 m k n j
 have ah:(∑m∈S,∑n∈S,(if m=n then(B-A)*‖c n‖^2 else 0))=(B-A)*∑m∈S,‖c m‖^2:=by rw[nF];refine n1 rfl fun m k=>?_;simp[k]
 have ai:(∑m∈S,∑n∈S,4*‖c m‖*‖c n‖)=4*(∑n∈S,‖c n‖)^2:=by rw[sq,kC,nF];refine n1 rfl fun m _=>?_;rw[nF,nF];refine n1 rfl fun n _=>by ring
 have aj:(∑m∈S,∑n∈S,e n m)=∑m∈S,∑n∈S,e m n:=kL
 have ak:(∑m∈S,∑n∈S,e m n)=∑m∈S,∑n∈ot (m+1) (min N₂ (2*m)),4*‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))):=by
  refine n1 rfl fun m k=>?_;dsimp[e];rw[<-iP]
  have al:S.filter (fun n=>m<n/\n<=2*m)=ot (m+1) (min N₂ (2*m)):=by ext n;have v:N₁<=m:=(Finset.mem_Icc.mp k).1;simp only[S,jM,nY,Nat.le_min];omega
  rw[al]
 have am:(∑m∈S,∑n∈S,((if m=n then(B-A)*‖c n‖^2 else 0)+4*‖c m‖*‖c n‖+e m n+e n m))=(∑m∈S,∑n∈S,(if m=n then(B-A)*‖c n‖^2 else 0))+(∑m∈S,∑n∈S,4*‖c m‖*‖c n‖)+(∑m∈S,∑n∈S,e m n)+(∑m∈S,∑n∈S,e n m):=by simp only[mM]
 rw[am,ah,ai,aj,ak] at ag
 have av:2*(∑m∈S,∑n∈ot (m+1) (min N₂ (2*m)),4*‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))))=8*∑m∈S,∑n∈ot (m+1) (min N₂ (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))):=by rw[nF,nF];refine n1 rfl fun m _=>?_;rw[nF,nF];refine n1 rfl fun n _=>by ring
 linarith
lemma xF(a:N):(∑n∈ot 1 a,(1:R)/(n:R))<=1+oi (max 1 (a:R)):=by
 induction a with
 |zero=>simp
 |succ a ih=>
  rcases j7 a 0 with rfl|g
  ·simp
  ·have d:1<=a:=lH g;have b:(0:R)<(a:R):=by exact_mod_cast d
   have h:max (1:R) (a:R)=(a:R):=nK (by exact_mod_cast d)
   have i:max (1:R) ((a+1:N):R)=(a:R)+1:=by push_cast;exact nK (by linarith)
   rw[h] at ih;rw[i,lc (by omega:1<=a+1)]
   have o:1/((a+1:N):R)<=oi ((a:R)+1)-oi (a:R):=by
    have j:(a:R)<(a:R)+1:=by linarith
    have k:oM oi (Icc (a:R) ((a:R)+1)):=by intro y c;exact(k0 (oZ b c.1).ne').continuousWithinAt
    have l:∀y∈Ioo (a:R) ((a:R)+1),oJ oi y⁻¹ y:=fun y c=>lV (mb b c.1).ne';obtain⟨p,e,f⟩:=mh oi (fun y=>y⁻¹) j k l;have m:((a:R)+1)-(a:R)=1:=by ring
    rw[m,i7] at f;rw[<-f,<-lm,mz,l8];exact np (mb b e.1) e.2.le
   linarith
lemma wy(a:N):(∑n∈ot 1 a,(n:R)^(-(1/2:R)))<=2*(a:R)^(1/2:R):=by
 induction a with
 |zero=>simp
 |succ a ih=>
  rw[lc (by omega:1<=a+1)]
  rcases j7 a 0 with rfl|e
  ·norm_num
  ·have g:1<=a:=lH e;have b:(0:R)<(a:R):=by exact_mod_cast g
   let f:R->R:=fun x=>2*x^(1/2:R);have h:(a:R)<((a+1:N):R):=by push_cast;linarith
   have i:oM f (Icc (a:R) ((a+1:N):R)):=ContinuousOn.const_mul ((continuous_id.rpow_const fun _=>Or.inr (by norm_num)).continuousOn) 2
   have j:∀x∈Ioo (a:R) ((a+1:N):R),oJ f (x^(-(1/2:R))) x:=by
    intro x k;have l:0<x:=mb b k.1;have m:=(lf (x:=x) (p:=(1/2:R)) (Or.inl l.ne')).const_mul 2;convert m using 1<;>try rfl
    ring_nf
   obtain⟨o,c,d⟩:=mh f (fun x=>x^(-(1/2:R))) h i j;have q:((a+1:N):R)-(a:R)=1:=by push_cast;ring
   rw[q,i7] at d;have r:((a+1:N):R)^(-(1/2:R))<=o^(-(1/2:R)):=nJ (mb b c.1) c.2.le (by norm_num)
   dsimp[f] at d;linarith
def zc(X:N)(w:C):C:=∑k∈ot 1 X,((oy k:Z):C)*(k:C)^(-w)
lemma xG(X:N):oL C (zc X):=by
 intro w;unfold zc;refine DifferentiableAt.fun_sum fun k a=>?_;have b:(k:C)≠0:=Nat.cast_ne_zero.mpr (by have:=(Finset.mem_Icc.mp a).1;omega)
 exact(differentiableAt_id.fun_neg.const_cpow (Or.inl b)).const_mul _
lemma sz(X:N)(u:R):‖zc X ((1/2:C)+(u:C)*I)‖<=2*(X:R)^(1/2:R):=by
 unfold zc
 calc
  ‖∑k∈ot 1 X,((oy k:Z):C)*(k:C)^(-((1/2:C)+(u:C)*I))‖<=∑k∈ot 1 X,‖((oy k:Z):C)*(k:C)^(-((1/2:C)+(u:C)*I))‖:=kw _ _
  _<=∑k∈ot 1 X,(k:R)^(-(1/2:R)):=by
   refine nd fun k b=>?_;have c:1<=k:=(Finset.mem_Icc.mp b).1;have a:(0:R)<(k:R):=by exact_mod_cast c
   rw[nh,<-nG,na a]
   have d:‖((oy k:Z):C)‖<=1:=by rw[<-jp,n5,nb];exact_mod_cast lq
   have e:(-((1/2:C)+(u:C)*I)).re=-(1/2:R):=by simp
   rw[e]
   calc
    ‖((oy k:Z):C)‖*(k:R)^(-(1/2:R))<=1*(k:R)^(-(1/2:R)):=oW d (nD a.le _)
    _=(k:R)^(-(1/2:R)):=one_mul _
  _<=2*(X:R)^(1/2:R):=wy X
lemma sA(w:N->R)(z:N->C)(a b:N){c:R}(o:0<=c)(f:∀n,a<=n->0<=w n)(g:∀n,a<=n->n+1<b->w (n+1)<=w n)(h:∀m,a< m->m<=b->‖∑n∈ou a m,z n‖<=c*(m:R)):‖∑n∈ou a b,(w n:C)*z n‖<=c*((a:R)*w a+∑n∈ou a b,w n):=by
 by_cases u:b<=a
 ·rw[mG (by omega),nH,nH,lz,add_zero]
  exact nl o (nl (n6 a) (f a nM))
 obtain⟨k,rfl⟩:∃k:N,b=a+1+k:=⟨b-(a+1),by omega⟩
 let S:N->C:=fun j=>∑n∈ou a (a+j),z n
 have p:∀m:N,(∑n∈ou a (a+1+m),(w n:C)*z n)=(w (a+m):C)*S (m+1)+∑j∈ov m,((w (a+j)-w (a+j+1):R):C)*S (j+1):=by
  intro m;induction m with
  |zero=>simp[S]
  |succ m ih=>
   have d:a<=a+1+m:=by omega
   have q:z (a+1+m)=S (m+2)-S (m+1):=by
    dsimp[S];rw[show a+(m+2)=(a+1+m)+1 by omega,nu d]
    ring_nf
   rw[show a+1+(m+1)=(a+1+m)+1 by omega,nu d,ih,nz,q]
   push_cast;ring_nf
 have r:∀m:N,w (a+m)*((a+(m+1):N):R)+(∑j∈ov m,(w (a+j)-w (a+j+1))*((a+(j+1):N):R))=(a:R)*w a+∑n∈ou a (a+1+m),w n:=by
  intro m;induction m with
  |zero=>
   rw[fV,add_zero,show a+1+0=a+1 by omega,nu nM,kK,nH,zero_add]
   push_cast;ring_nf
  |succ m ih=>
   have d:a<=a+1+m:=by omega
   rw[nz,show a+1+(m+1)=(a+1+m)+1 by omega,nu d]
   have s:(∑l∈ou a (a+1+m),w l)=w (a+m)*((a+(m+1):N):R)+(∑j∈ov m,(w (a+j)-w (a+j+1))*((a+(j+1):N):R))-(a:R)*w a:=by linarith
   rw[s,show a+m+1=a+(m+1) by omega,show a+1+m=a+(m+1) by omega]
   push_cast;ring
 rw[p k]
 calc
  ‖(w (a+k):C)*S (k+1)+∑j∈ov k,((w (a+j)-w (a+j+1):R):C)*S (j+1)‖<=‖(w (a+k):C)*S (k+1)‖+‖∑j∈ov k,((w (a+j)-w (a+j+1):R):C)*S (j+1)‖:=mr _ _
  _<=w (a+k)*‖S (k+1)‖+∑j∈ov k,(w (a+j)-w (a+j+1))*‖S (j+1)‖:=by
   gcongr
   ·rw[nh,n5,nb,nk (f (a+k) (by omega))]
   ·refine(kw _ _).trans (nd fun j e=>?_);have i:j<k:=Finset.mem_range.mp e;rw[nh,n5,nb,nk (sub_nonneg.mpr (g (a+j) (by omega) (by omega)))]
  _<=w (a+k)*(c*((a+(k+1):N):R))+∑j∈ov k,(w (a+j)-w (a+j+1))*(c*((a+(j+1):N):R)):=by
   gcongr with j e
   ·exact f (a+k) (by omega)
   ·exact h (a+(k+1)) (by omega) (by omega)
   ·have i:j<k:=Finset.mem_range.mp e;exact sub_nonneg.mpr (g (a+j) (by omega) (by omega))
   ·have i:j<k:=Finset.mem_range.mp e;exact h (a+(j+1)) (by omega) (by omega)
  _=c*(w (a+k)*((a+(k+1):N):R)+∑j∈ov k,(w (a+j)-w (a+j+1))*((a+(j+1):N):R)):=by
   have t:(∑j∈ov k,(w (a+j)-w (a+j+1))*(c*((a+(j+1):N):R)))=c*∑j∈ov k,(w (a+j)-w (a+j+1))*((a+(j+1):N):R):=by rw[nF];refine n1 rfl fun j _=>by ring
   rw[t];ring
  _=c*((a:R)*w a+∑n∈ou a (a+1+k),w n):=by rw[r k]
lemma sB{U u:R}(w:16<=U)(z:U/2<=u)(H:u<=5*U/2):‖oD ((1/2:C)+(u:C)*I)-∑n∈ot 1 ⌊U⌋₊,(n:C)^(-((1/2:C)+(u:C)*I))‖<=120:=by
 let s:C:=(1/2:C)+(u:C)*I;have k:s.re=1/2:=by simp[s]
 have l:s.im=u:=by simp[s]
 have J:0<s.re:=by rw[k];norm_num
 have r:0<u:=by linarith
 have K:s≠1:=by intro h;have:=congrArg Complex.im h;rw[l,FQ] at this;linarith
 let N₁:N:=⌊U⌋₊;let M:N:=⌊U^2⌋₊+1;have au:16<=N₁:=la w
 have L:U^2<(M:R):=by dsimp[M];push_cast;exact nP (U^2)
 have av:(M:R)<=2*U^2:=by
  dsimp[M];push_cast;have aw:(⌊U^2⌋₊:R)<=U^2:=ma (by positivity)
  nlinarith
 have ax:N₁<=M:=by
  have:(N₁:R)<(M:R):=by
   have o:(N₁:R)<=U:=ma (by positivity)
   nlinarith
  exact_mod_cast this.le
 have P:1<=M:=by omega
 have Q:‖oD s-∑n∈ot 1 M,(n:C)^(-s)‖<=12:=by
  have S:=xz P J K;rw[k] at S
  have T:U/2<=‖s-1‖:=by
   calc
    U/2<=u:=z
    _<=|u|:=mq u
    _=|(s-1).im|:=by simp[l]
    _<=‖s-1‖:=nx (s-1)
  have V:‖s‖<=3*U:=by
   calc
    ‖s‖<=|s.re|+|s.im|:=l3 s
    _=1/2+u:=by rw[k,l,nV (by norm_num),nV r]
    _<=3*U:=by linarith
  have W:(M:R)^(1-(1/2:R))<=2*U:=by
   rw[show(1:R)-1/2=1/2 by norm_num]
   calc
    (M:R)^(1/2:R)<=(4*U^2)^(1/2:R):=m3 (n6 M) (by linarith) (by norm_num)
    _=2*U:=by
     rw[ik (by norm_num) (by positivity),show(4:R)=2^(2:R) by norm_num,<-nA (by norm_num),<-ni U 2,<-nA (by positivity)]
     norm_num
  have ay:(M:R)^(1-(1/2:R))/‖s-1‖<=4:=by
   have j:U≠0:=by linarith
   calc
    (M:R)^(1-(1/2:R))/‖s-1‖<=(2*U)/(U/2):=mV (by positivity) W (by positivity) T
    _=4:=by rw[Fq,mul_comm (2*U) 2,<-mul_assoc,show(2:R)*2=4 by norm_num,j9 4 j]
  have X:(M:R)^(-(1/2:R))<=1/U:=by
   calc
    (M:R)^(-(1/2:R))<=(U^2)^(-(1/2:R)):=nJ (by positivity) L.le (by norm_num)
    _=1/U:=by rw[<-ni U 2,<-nA (by positivity),show((2:N):R)*-(1/2:R)=-1 by norm_num,jK,lm]
  have az:‖s‖*(M:R)^(-(1/2:R))/(1/2:R)<=6:=by
   have j:U≠0:=by linarith
   calc
    ‖s‖*(M:R)^(-(1/2:R))/(1/2:R)=2*(‖s‖*(M:R)^(-(1/2:R))):=by ring
    _<=2*((3*U)*(1/U)):=oV (n3 V X (by positivity) (by positivity)) ms
    _=6:=by rw[lm,mul_inv_cancel_right₀ j];norm_num
  linarith
 have Y:(∑n∈ot 1 M,(n:C)^(-s))-(∑n∈ot 1 N₁,(n:C)^(-s))=∑n∈ou (N₁+1) (M+1),(n:C)^(-s):=by
  have a0:Disjoint (ot 1 N₁) (ou (N₁+1) (M+1)):=by rw[jU];intro n d e;have:=(Finset.mem_Icc.mp d).2;have:=(Finset.mem_Ico.mp e).1;omega
  have a1:ot 1 N₁∪ou (N₁+1) (M+1)=ot 1 M:=by ext n;simp only[fp,nY,lg];omega
  rw[<-a1,fq a0];ring
 have a2:‖∑n∈ou (N₁+1) (M+1),(n:C)^(-s)‖<=108:=by
  let a:N:=N₁+1;let b:N:=M+1;have f:1<=a:=by dsimp[a];omega
  have a3:U<(a:R):=by dsimp[a,N₁];push_cast;exact nP U
  have a4:(a:R)<=2*U:=by
   dsimp[a,N₁];push_cast;have:(⌊U⌋₊:R)<=U:=ma (by positivity)
   linarith
  have a5:(∑n∈ou a b,(n:C)^(-s))=∑n∈ou a b,(((n:R)^(-(1/2:R)):R):C)*z1 (-(u/(2*ol))*oi n):=by
   refine n1 rfl fun n p=>?_;have d:1<=n:=by have:=(Finset.mem_Ico.mp p).1;omega
   have h:=xA d s;simpa[k,l] using h
  rw[a5]
  have a6:∀m:N,a< m->m<=b->‖∑n∈ou a m,z1 (-(u/(2*ol))*oi n)‖<=(4*ol/U)*(m:R):=by
   intro m a7 _;rw[wo];have A:(0:R)<(m:R):=by exact_mod_cast (show 0< m by omega)
   let c:R:=u/(2*ol*(m:R));have B:0<c:=by dsimp[c];positivity
   have a8:(3:R)<ol:=i8
   have D:u/(2*ol*(a:R))<1/2:=by
    have q:(0:R)<(a:R):=by exact_mod_cast f
    rw[gX (by positivity) (by positivity)]
    nlinarith only[H,a3,a8,w]
   have a9:c<=u/(2*ol*(a:R)):=by
    have q:(0:R)<(a:R):=by exact_mod_cast f
    have aA:(a:R)<=(m:R):=by exact_mod_cast a7.le
    dsimp[c];gcongr
   have E:c<=1/2:=kA (jS a9 D);let g:N->R:=fun n=>(u/(2*ol))*oi n
   have aa:∀n,a<=n->n+3<=m->g (n+2)-g (n+1)<=g (n+1)-g n:=by
    intro n aB _;dsimp[g];rw[<-kq,<-kq];refine oV ?_ (by positivity)
    have F:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
    have d:(0:R)<((n+1:N):R):=by exact_mod_cast (show 0<n+1 by omega)
    have e:(0:R)<((n+2:N):R):=by exact_mod_cast (show 0<n+2 by omega)
    rw[<-iJ e.ne' d.ne',<-iJ d.ne' F.ne'];refine n4 (lS e d) ?_;rw[lv d F];push_cast;nlinarith
   have ab:∀n:N,1<=n->1/((n:R)+1)<=oi ((n:R)+1)-oi (n:R)/\oi ((n:R)+1)-oi (n:R)<=1/(n:R):=by
    intro n ac;have i:(0:R)<(n:R):=by exact_mod_cast ac
    have ad:oM oi (Icc (n:R) ((n:R)+1)):=by intro y t;exact(k0 (oZ i t.1).ne').continuousWithinAt
    have ae:∀y∈Ioo (n:R) ((n:R)+1),oJ oi y⁻¹ y:=fun y t=>lV (mb i t.1).ne';obtain⟨af,v,G⟩:=mh oi (fun y=>y⁻¹) (by linarith) ad ae
    have ag:oi ((n:R)+1)-oi (n:R)=1/af:=by
     have o:((n:R)+1)-(n:R)=1:=by ring
     rw[o,i7] at G;rw[<-G,lm]
    rw[ag];exact⟨np (mb i v.1) v.2.le,np i v.1.le⟩
   have ah:∀n,a<=n->n+1< m->c<=g (n+1)-g n/\g (n+1)-g n<=1-c:=by
    intro n d e;obtain⟨aC,aD⟩:=ab n (nc f d)
    have ai:g (n+1)-g n=(u/(2*ol))*(oi ((n:R)+1)-oi (n:R)):=by dsimp[g];push_cast;ring
    rw[ai];constructor
    ·have aE:(n:R)+1<=(m:R):=by exact_mod_cast e.le
     calc
      c=(u/(2*ol))*(1/(m:R)):=by dsimp[c];ring
      _<=(u/(2*ol))*(1/((n:R)+1)):=by gcongr
      _<=(u/(2*ol))*(oi ((n:R)+1)-oi (n:R)):=by gcongr
    ·have aF:(a:R)<=(n:R):=by exact_mod_cast d
     have q:(0:R)<(a:R):=by exact_mod_cast f
     calc
      (u/(2*ol))*(oi ((n:R)+1)-oi (n:R))<=(u/(2*ol))*(1/(n:R)):=by gcongr
      _<=(u/(2*ol))*(1/(a:R)):=by gcongr
      _=u/(2*ol*(a:R)):=by ring
      _<=1/2:=kA D
      _<=1-c:=by linarith
   have aj:=wm g a m B E aa ah;have ak:=wn B E
   have al:1/c<=(4*ol/U)*(m:R):=by
    have o:1/c=(2*ol/u)*(m:R):=by dsimp[c];field_simp[r.ne',Real.pi_pos.ne',A.ne']
    rw[o]
    have am:2*ol/u<=4*ol/U:=by
     have:2*ol/(U/2)=4*ol/U:=by ring
     rw[<-this];exact ng (by positivity) (by positivity) z
    exact oW am A.le
   have an:‖∑n∈ou a m,z1 ((u/(2*ol))*oi n)‖<=1/c:=by simpa[z1,g] using aj.trans ak
   rw[nV r];exact an.trans al
  have ao:=sA (fun n=>(n:R)^(-(1/2:R))) (fun n=>z1 (-(u/(2*ol))*oi n)) a b (c:=4*ol/U) (by positivity) (fun n _=>nD (n6 n) _) (fun n p _=>by
   have i:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
   exact nJ i (by exact_mod_cast jT n) (by norm_num))
   a6
  have ap:(a:R)*(a:R)^(-(1/2:R))<=2*U:=by
   have q:(0:R)<(a:R):=by exact_mod_cast f
   calc
    (a:R)*(a:R)^(-(1/2:R))=(a:R)^(1:R)*(a:R)^(-(1/2:R)):=by rw[nX]
    _=(a:R)^(1/2:R):=by rw[<-nn q];norm_num
    _<=(a:R)^(1:R):=n2 (by exact_mod_cast f) (by norm_num)
    _<=2*U:=by rw[nX];exact a4
  have aq:(∑n∈ou a b,(n:R)^(-(1/2:R)))<=4*U:=by
   have ar:ou a b⊆ot 1 M:=by intro n p;simp only[lg,nY,a,b] at p ⊢;omega
   calc
    (∑n∈ou a b,(n:R)^(-(1/2:R)))<=∑n∈ot 1 M,(n:R)^(-(1/2:R)):=nj ar fun _ _ _=>by positivity
    _<=2*(M:R)^(1/2:R):=wy M
    _<=2*(4*U^2)^(1/2:R):=by gcongr;linarith
    _=4*U:=by
     rw[ik (by norm_num) (by positivity),show(4:R)=2^(2:R) by norm_num,<-nA (by norm_num),<-ni U 2,<-nA (by positivity)]
     norm_num;ring
  have aG:4*ol<=16:=by linarith[fN]
  have j:U≠0:=by linarith
  calc
   ‖∑n∈ou a b,(((n:R)^(-(1/2:R)):R):C)*z1 (-(u/(2*ol))*oi n)‖<=(4*ol/U)*((a:R)*(a:R)^(-(1/2:R))+∑n∈ou a b,(n:R)^(-(1/2:R))):=ao
   _<=(16/U)*(2*U+4*U):=by
    refine n3 ?_ (nT ap aq) (by positivity) (by positivity)
    gcongr
   _=96:=by rw[show 2*U+4*U=6*U by ring,kE,show(16:R)*(6*U)=96*U by ring,j9 96 j]
   _<=108:=by norm_num
 have as:oD s-(∑n∈ot 1 N₁,(n:C)^(-s))=(oD s-∑n∈ot 1 M,(n:C)^(-s))+((∑n∈ot 1 M,(n:C)^(-s))-∑n∈ot 1 N₁,(n:C)^(-s)):=by ring
 change‖oD s-∑n∈ot 1 N₁,(n:C)^(-s)‖<=120;rw[as,Y];exact(mr _ _).trans (by linarith only[Q,a2])
lemma vH(m K:N):(∑n∈ot (m+1) (m+K),(1:R)/(((n-m:N):R)))=∑h∈ot 1 K,(1:R)/(h:R):=by
 induction K with
 |zero=>
  have a:ot (m+1) (m+0)=∅:=Finset.Icc_eq_empty (by omega)
  rw[a];simp
 |succ K ih=>
  rw[show m+(K+1)=(m+K)+1 by omega,lc (by omega:m+1<=(m+K)+1),lc (by omega:1<=K+1),ih,show(m+K+1)-m=K+1 by omega]
lemma sC{U:R}(v:oj 20<=U):(∫u:R in(U-oi U)..(2*U+oi U),‖oD ((1/2:C)+(u:C)*I)‖^2)<=70000*U*oi U:=by
 set L:R:=oi U;have d:0<U:=oZ (nf 20) v
 have j:20<=L:=by have G:=n4 (nf 20) v;rwa[mn] at G
 have aq:L<=U/2:=by
  have b:1+L/2<=oj (L/2):=by simpa[ki] using nB (L/2)
  have H:(1+L/2)^2<=U:=by
   have J:(oj (L/2))^2=U:=by rw[sq,<-mA,show L/2+L/2=L by ring,lD d]
   rw[<-J];exact oX (by positivity) b 2
  nlinarith only[H,j]
 have K:16<=U:=by linarith
 set A:R:=U-L;set B:R:=2*U+L;have k:A<=B:=by dsimp[A,B];linarith
 have w:B-A<=2*U:=by dsimp[A,B];linarith
 let N₁:N:=⌊U⌋₊;have e:1<=N₁:=la (by norm_num;linarith)
 have l:(N₁:R)<=U:=ma d.le;let P:R->C:=fun u=>∑n∈ot 1 N₁,(n:C)^(-((1/2:C)+(u:C)*I))
 have y:∀u:R,P u=∑n∈ot 1 N₁,(((n:R)^(-(1/2:R)):R):C)*(n:C)^(-((u:C)*I)):=by
  intro u;refine n1 rfl fun n a=>?_;have M:1<=n:=(Finset.mem_Icc.mp a).1;have o:(0:R)<(n:R):=by exact_mod_cast M
  have p:(n:C)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have Q:-((1/2:C)+(u:C)*I)=((-(1/2:R):R):C)+(-((u:C)*I)):=by push_cast;ring
  rw[Q,FV _ _ p,<-nG,<-mF o.le]
 have ar:oM (fun u:R=>‖oD ((1/2:C)+(u:C)*I)‖^2) (oB A B):=by
  refine ContinuousOn.pow (ContinuousOn.norm ?_) 2;intro u q;obtain⟨r,_⟩:=q;have as:0<u:=by dsimp[A] at r;linarith
  have S:((1/2:C)+(u:C)*I)≠1:=by intro h;have:=congrArg Complex.im h;simp at this;linarith
  have T:oN (fun t:R=>(1/2:C)+(t:C)*I):=by fun_prop
  exact(ke (g:=oD) (f:=fun t:R=>(1/2:C)+(t:C)*I) (nZ S).continuousAt T.continuousAt).continuousWithinAt
 have z:oN (fun u:R=>‖P u‖^2):=by
  simp_rw[y];refine gH (gk (wx _ fun n a=>?_)) 2;have p:(n:C)≠0:=Nat.cast_ne_zero.mpr (by have:=(Finset.mem_Icc.mp a).1;omega)
  refine iQ nw ?_;have b:oN (fun u:R=>-((u:C)*I)*os (n:C)):=by fun_prop
  refine b.cexp.congr fun u=>?_;rw[l9 p,mul_comm]
 have V:∀u∈oB A B,‖oD ((1/2:C)+(u:C)*I)‖^2<=2*‖P u‖^2+28800:=by
  intro u q;obtain⟨r,W⟩:=q;have X:U/2<=u:=by dsimp[A] at r;linarith
  have Y:u<=5*U/2:=by dsimp[B] at W;linarith
  have a0:‖oD ((1/2:C)+(u:C)*I)-P u‖<=120:=sB K X Y
  have a1:‖oD ((1/2:C)+(u:C)*I)‖<=‖P u‖+120:=by have b:=lh (oD ((1/2:C)+(u:C)*I)) (P u);linarith only[b,a0]
  have a2:=oY (oD ((1/2:C)+(u:C)*I));have a3:‖oD ((1/2:C)+(u:C)*I)‖^2<=(‖P u‖+120)^2:=oX a2 a1 2;nlinarith only[a3,mc (‖P u‖-120)]
 have a4:(∫u:R in A..B,‖P u‖^2)<=40*U*L:=by
  let c:N->C:=fun n=>(((n:R)^(-(1/2:R)):R):C)
  have i:∀n∈ot 1 N₁,‖c n‖=(n:R)^(-(1/2:R)):=by intro n _;dsimp[c];rw[n5,nN (nD (n6 n) _)]
  have a5:(∫u:R in A..B,‖P u‖^2)=∫u:R in A..B,‖∑n∈ot 1 N₁,c n*(n:C)^(-((u:C)*I))‖^2:=by refine nm fun u _=>?_;rw[y u]
  rw[a5];have a6:=vG (N₁:=1) (N₂:=N₁) nM c k
  have a7:(B-A)*(∑n∈ot 1 N₁,‖c n‖^2)<=4*U*L:=by
   have a8:(∑n∈ot 1 N₁,‖c n‖^2)<=2*L:=by
    have a9:(∑n∈ot 1 N₁,‖c n‖^2)=∑n∈ot 1 N₁,(1:R)/(n:R):=by
     refine n1 rfl fun n a=>?_;have o:(0:R)<(n:R):=by exact_mod_cast (Finset.mem_Icc.mp a).1
     rw[i n a,sq,<-nn o,show-(1/2:R)+-(1/2:R)=-1 by norm_num,jK,lm]
    rw[a9];have b:=xF N₁;have aa:max (1:R) (N₁:R)=(N₁:R):=nK (by exact_mod_cast e)
    rw[aa] at b;have ab:oi (N₁:R)<=L:=n4 (by exact_mod_cast e) l
    linarith
   calc
    (B-A)*(∑n∈ot 1 N₁,‖c n‖^2)<=(2*U)*(2*L):=n3 w a8 (nS fun _ _=>mc _) (by positivity)
    _=4*U*L:=by ring
  have ac:4*(∑n∈ot 1 N₁,‖c n‖)^2<=16*U:=by
   have ad:(∑n∈ot 1 N₁,‖c n‖)<=2*U^(1/2:R):=by
    calc
     (∑n∈ot 1 N₁,‖c n‖)=∑n∈ot 1 N₁,(n:R)^(-(1/2:R)):=n1 rfl fun n a=>i n a
     _<=2*(N₁:R)^(1/2:R):=wy N₁
     _<=2*U^(1/2:R):=by gcongr
   have au:(∑n∈ot 1 N₁,‖c n‖)^2<=(2*U^(1/2:R))^2:=oX (nS fun _ _=>oY _) ad 2
   have av:(2*U^(1/2:R))^2=4*U:=by rw[lZ,sq (U^(1/2:R)),<-nn d];norm_num
   linarith
  have ae:8*(∑m∈ot 1 N₁,∑n∈ot (m+1) (min N₁ (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))))<=16*U*L:=by
   have af:∀m∈ot 1 N₁,(∑n∈ot (m+1) (min N₁ (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))))<=2*L:=by
    intro m D;have ag:1<=m:=(Finset.mem_Icc.mp D).1;have s:(0:R)<(m:R):=by exact_mod_cast ag
    have ah:∀n∈ot (m+1) (min N₁ (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R)))<=(1:R)/(((n-m:N):R)):=by
     intro n a;have aw:m+1<=n:=(Finset.mem_Icc.mp a).1;have ai:n<=N₁:=nc (Finset.mem_Icc.mp a).2 (jc _ _);have aj:n∈ot 1 N₁:=Finset.mem_Icc.mpr ⟨by omega,ai⟩
     rw[i m D,i n aj];have ax:(n:R)^(-(1/2:R))<=(m:R)^(-(1/2:R)):=nJ s (by exact_mod_cast (show m<=n by omega)) (by norm_num)
     have ak:(m:R)^(-(1/2:R))*(m:R)^(-(1/2:R))*(m:R)=1:=by rw[<-nn s,show-(1/2:R)+-(1/2:R)=-1 by norm_num,jK,f2 s.ne']
     have E:((n-m:N):R)=(n:R)-(m:R):=FF (by omega)
     have ay:0<(n:R)-(m:R):=by rw[<-E];exact_mod_cast (show 0<n-m by omega)
     rw[E]
     calc
      (m:R)^(-(1/2:R))*(n:R)^(-(1/2:R))*((m:R)/((n:R)-(m:R)))<=(m:R)^(-(1/2:R))*(m:R)^(-(1/2:R))*((m:R)/((n:R)-(m:R))):=by gcongr
      _=((m:R)^(-(1/2:R))*(m:R)^(-(1/2:R))*(m:R))/((n:R)-(m:R)):=by ring
      _=1/((n:R)-(m:R)):=by rw[ak]
    have al:ot (m+1) (min N₁ (2*m))⊆ot (m+1) (m+N₁):=by intro n a;rw[nY] at a ⊢;have az:n<=N₁:=nc a.2 (jc _ _);omega
    calc
     (∑n∈ot (m+1) (min N₁ (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))))<=∑n∈ot (m+1) (min N₁ (2*m)),(1:R)/(((n-m:N):R)):=nd ah
     _<=∑n∈ot (m+1) (m+N₁),(1:R)/(((n-m:N):R)):=nj al fun _ _ _=>by positivity
     _=∑h∈ot 1 N₁,(1:R)/(h:R):=vH m N₁
     _<=1+oi (max 1 (N₁:R)):=xF N₁
     _<=2*L:=by
      rw[nK (by exact_mod_cast e)]
      have ab:oi (N₁:R)<=L:=n4 (by exact_mod_cast e) l
      linarith
   calc
    8*(∑m∈ot 1 N₁,∑n∈ot (m+1) (min N₁ (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))))<=8*(∑_m∈ot 1 N₁,(2*L)):=oV (nd af) (by norm_num)
    _=8*((N₁:R)*(2*L)):=by simp
    _<=8*(U*(2*L)):=oV (oW l (by positivity)) (by norm_num)
    _=16*U*L:=by ring
  have am:16*U<=20*U*L:=by nlinarith only[d,j]
  linarith only[a6,a7,ac,ae,am]
 have an:oI (fun u:R=>‖oD ((1/2:C)+(u:C)*I)‖^2) volume A B:=(by rwa[nE k]:oM _ (oA A B)).intervalIntegrable
 have ao:oI (fun u:R=>2*‖P u‖^2+28800) volume A B:=((z.const_mul 2).add nw).intervalIntegrable A B;have F:=nU k an ao V;rw[nL ((z.const_mul 2).intervalIntegrable A B) mo,n0,m9,lX] at F;have ap:(B-A)*28800<=57600*U:=by nlinarith only[w,d]
 nlinarith only[F,a4,ap,d,j]
lemma sD(K:N){σ:R}(a:1<σ):(∑x∈ot 1 K,(x:R)^(-σ))<=2+1/(σ-1):=by
 have b:oP (fun m:N=>1/((m:R)+1)^σ):=by have c:oP (fun m:N=>1/(m:R)^σ):=Real.summable_one_div_nat_rpow.mpr a;exact((mg 1).mpr c).congr fun m=>by push_cast;rfl
 have d:(∑x∈ot 1 K,(x:R)^(-σ))=∑m∈ov K,1/((m:R)+1)^σ:=by
  induction K with
  |zero=>simp
  |succ K ih=>
   rw[lc (by omega:1<=K+1),nz,ih]
   congr 1;have e:(0:R)<=(K:R)+1:=by positivity
   push_cast;rw[m5 e,lm]
 have f:(∑m∈ov K,1/((m:R)+1)^σ)<=∑' m:N,1/((m:R)+1)^σ:=b.sum_le_tsum (ov K) fun _ _=>by positivity
 have g:(∑' m:N,1/((m:R)+1)^σ)=‖oD (σ:C)‖:=by
  have h:=mP (s:=(σ:C)) (by simpa using a)
  have i:∀m:N,(1:C)/((m:C)+1)^(σ:C)=((1/((m:R)+1)^σ:R):C):=by
   intro m;have j:(0:R)<=(m:R)+1:=by positivity
   have k:((m:C)+1)=(((m:R)+1:R):C):=by push_cast;rfl
   rw[k,<-mF j];push_cast;rfl
  have l:0<=∑' m:N,1/((m:R)+1)^σ:=iz fun _=>by positivity
  rw[h,kX i,<-ii,n5,nN l]
 have o:‖oD (σ:C)‖<=2+1/(σ-1):=by simpa using wt (s:=(σ:C)) (by simpa using a)
 rw[d];exact f.trans (g.le.trans o)
lemma vI(K:N){σ:R}(V:1<σ):(∑n∈ot 1 K,(n.divisors.card:R)^2*(n:R)^(-σ))<=(2+1/(σ-1))^4:=by
 let S:Finset N:=ot 1 K;let Q:Finset ((N × N) × (N × N)):=(S ×ˢ S) ×ˢ (S ×ˢ S);let d:(N × N) × (N × N)->N:=fun q=>q.1.1*q.1.2*q.2.1*q.2.2;let e:Finset (Σ u:N,N × N):=S.sigma (fun n=>n.divisors ×ˢ n.divisors)
 let c:(Σ u:N,N × N)->(N × N) × (N × N):=fun p=>
  let g:=Nat.gcd p.2.1 p.2.2
  ((g,p.2.1/g),(p.2.2/g,p.1/Nat.lcm p.2.1 p.2.2))
 have i:∀p∈e,c p∈Q/\d (c p)=p.1/\(c p).1.1*(c p).1.2=p.2.1/\(c p).1.1*(c p).2.1=p.2.2:=by
  intro p hp;rcases p with⟨n,a,b⟩;simp only[e,Finset.mem_sigma,jq,FW] at hp;obtain⟨W,⟨l,aw⟩,⟨m,_⟩⟩:=hp;obtain⟨ax,j⟩:=Finset.mem_Icc.mp W;have h:0<n:=by omega
  have v:0<a:=iY l h;have X:0<b:=iY m h;have w:a<=n:=jB h l;have Y:b<=n:=jB h m;set g:N:=Nat.gcd a b;have k:0<g:=Nat.gcd_pos_of_pos_left b v;have y:g ∣ a:=Nat.gcd_dvd_left a b;have z:g ∣ b:=Nat.gcd_dvd_right a b;have A:g*(a/g)=a:=gr y;have B:g*(b/g)=b:=gr z;have D:g<=a:=jB v y;have a0:g<=b:=jB X z;have a1:0<a/g:=G1 D k;have a2:a/g<=a:=fQ a g;have a3:0<b/g:=G1 a0 k;have a4:b/g<=b:=fQ b g;have o:Nat.lcm a b ∣ n:=Nat.lcm_dvd l m;have a5:0<Nat.lcm a b:=iY o h;have a6:Nat.lcm a b<=n:=jB h o;have a7:Nat.lcm a b*(n/Nat.lcm a b)=n:=gr o;have a8:0<n/Nat.lcm a b:=G1 a6 a5;have a9:n/Nat.lcm a b<=n:=fQ n (Nat.lcm a b)
  have aa:a*(b/g)=Nat.lcm a b:=by
   apply Nat.eq_of_mul_eq_mul_left k
   calc
    g*(a*(b/g))=a*(g*(b/g)):=by ring
    _=a*b:=by rw[B]
    _=g*Nat.lcm a b:=(Nat.gcd_mul_lcm a b).symm
  have ab:c ⟨n,(a,b)⟩∈Q:=by have ac:c ⟨n,(a,b)⟩=((g,a/g),(b/g,n/Nat.lcm a b)):=rfl;rw[ac];simp only[Q,S,jq,nY];exact⟨⟨⟨k,D.trans (w.trans j)⟩,⟨a1,a2.trans (w.trans j)⟩⟩,⟨⟨a3,a4.trans (Y.trans j)⟩,⟨a8,a9.trans j⟩⟩⟩
  have ad:d (c ⟨n,(a,b)⟩)=n:=by dsimp[d,c];change g*(a/g)*(b/g)*(n/Nat.lcm a b)=n;rw[A,aa,a7]
  exact⟨ab,ad,A,B⟩
 have ae:Set.InjOn c (e:Set (Σ u:N,N × N)):=by
  intro E F G H s;rw[jX] at F H;obtain⟨_,J,L,M⟩:=i E F;obtain⟨_,P,T,U⟩:=i G H;rcases E with⟨af,ag,ah⟩;rcases G with⟨ai,aj,ak⟩;have al:af=ai:=by dsimp at J P;rw[<-J,<-P,s]
  have am:ag=aj:=by dsimp at L T;rw[<-L,<-T,s]
  have an:ah=ak:=by dsimp at M U;rw[<-M,<-U,s]
  subst al am an;rfl
 have ao:(∑n∈S,(n.divisors.card:R)^2*(n:R)^(-σ))=∑p∈e,(p.1:R)^(-σ):=by rw[Finset.sum_sigma];refine n1 rfl fun n _=>?_;simp[Finset.card_product,sq]
 have ap:e.image c⊆Q:=by intro q aq;obtain⟨p,hp,rfl⟩:=Finset.mem_image.mp aq;exact(i p hp).1
 have ar:(∑q∈Q,(d q:R)^(-σ))=(∑x∈S,(x:R)^(-σ))^4:=by
  have as:(∑r∈S ×ˢ S,((r.1*r.2:N):R)^(-σ))=(∑x∈S,(x:R)^(-σ))^2:=by rw[sq,gI,<-gs];refine n1 rfl fun r _=>?_;push_cast;exact ik (n6 _) (n6 _)
  dsimp[Q,d]
  have au:(∑q∈(S ×ˢ S) ×ˢ (S ×ˢ S),((q.1.1*q.1.2*q.2.1*q.2.2:N):R)^(-σ))=(∑r∈S ×ˢ S,((r.1*r.2:N):R)^(-σ))*(∑r∈S ×ˢ S,((r.1*r.2:N):R)^(-σ)):=by
   rw[gI,<-gs];refine n1 rfl fun q _=>?_;have av:(q.1.1*q.1.2*q.2.1*q.2.2:N)=(q.1.1*q.1.2)*(q.2.1*q.2.2):=by ring
   rw[av];push_cast;exact ik (by positivity) (by positivity)
  rw[au,as];ring
 calc
  (∑n∈S,(n.divisors.card:R)^2*(n:R)^(-σ))=∑p∈e,(p.1:R)^(-σ):=ao
  _=∑p∈e,(d (c p):R)^(-σ):=n1 rfl fun p hp=>by rw[(i p hp).2.1]
  _=∑q∈e.image c,(d q:R)^(-σ):=(h9 (f:=fun q=>(d q:R)^(-σ)) ae).symm
  _<=∑q∈Q,(d q:R)^(-σ):=nj ap fun _ _ _=>
   nD (n6 _) _
  _=(∑x∈S,(x:R)^(-σ))^4:=ar
  _<=(2+1/(σ-1))^4:=oX (nS fun _ _=>nD (n6 _) _) (sD K V) 4
def y2(M X n:N):Z:=∑p∈(ot 1 M ×ˢ ot 1 X).filter (fun p=>p.1*p.2=n),oy p.2
lemma sE(M X n:N):|(y2 M X n:R)|<=(n.divisors.card:R):=by
 rcases j7 n 0 with rfl|e
 ·have g:(ot 1 M ×ˢ ot 1 X).filter (fun p=>p.1*p.2=0)=∅:=by
   rw[Finset.filter_eq_empty_iff];intro p hp u;simp only[jq,nY] at hp;have:0<p.1*p.2:=Nat.mul_pos (by omega) (by omega)
   omega
  unfold y2;rw[g];simp
 ·let F:=(ot 1 M ×ˢ ot 1 X).filter (fun p=>p.1*p.2=n)
  have h:F⊆n.divisorsAntidiagonal:=by intro p hp;rw[lE];exact⟨(Finset.mem_filter.mp hp).2,e⟩
  have i:n.divisorsAntidiagonal.card<=n.divisors.card:=by
   have j:Set.InjOn Prod.snd (n.divisorsAntidiagonal:Set (N × N)):=by
    intro k f b a c;rw[jX,lE] at f a
    have l:0<b.2:=by
     by_contra v;have:b.2=0:=by omega
     rw[this,mul_zero] at a;exact a.2 a.1.symm
    have m:k.1=b.1:=by apply Nat.eq_of_mul_eq_mul_right l;rw[<-c,f.1,c,a.1]
    exact Prod.ext m c
   have o:n.divisorsAntidiagonal.image Prod.snd⊆n.divisors:=by intro d q;obtain⟨p,hp,rfl⟩:=Finset.mem_image.mp q;rw[lE] at hp;rw[FW];exact⟨⟨p.1,by rw[mul_comm,hp.1]⟩,e⟩
   rw[<-Finset.card_image_of_injOn j];exact j2 o
  have r:|y2 M X n|<=(F.card:Z):=by
   calc
    |∑p∈F,oy p.2|<=∑p∈F,|oy p.2|:=Finset.abs_sum_le_sum_abs _ _
    _<=∑_p∈F,(1:Z):=nd fun p _=>lq
    _=(F.card:Z):=by simp
  have s:F.card<=n.divisors.card:=(j2 h).trans i;have t:|(y2 M X n:R)|<=(F.card:R):=by exact_mod_cast r
  exact t.trans (by exact_mod_cast s)
lemma sF{X M:N}(f:1<=X)(g:X<=M)(w:C):(∑m∈ot 1 M,(m:C)^(-w))*zc X w-1=∑n∈ot (X+1) (M*X),((y2 M X n:Z):C)*(n:C)^(-w):=by
 unfold zc;let a:Finset (N × N):=ot 1 M ×ˢ ot 1 X
 have s:(∑m∈ot 1 M,(m:C)^(-w))*(∑k∈ot 1 X,((oy k:Z):C)*(k:C)^(-w))=∑p∈a,((oy p.2:Z):C)*((p.1*p.2:N):C)^(-w):=by rw[gI,<-gs];refine n1 rfl fun p _=>?_;rw[jr,iR p.1 p.2 (-w)];ring
 have t:∀p∈a,p.1*p.2∈ot 1 (M*X):=by intro p hp;simp only[a,jq,nY] at hp ⊢;exact⟨Nat.mul_pos hp.1.1 hp.2.1,Nat.mul_le_mul hp.1.2 hp.2.2⟩
 have u:(∑p∈a,((oy p.2:Z):C)*((p.1*p.2:N):C)^(-w))=∑n∈ot 1 (M*X),((y2 M X n:Z):C)*(n:C)^(-w):=by
  have v:(∑n∈ot 1 (M*X),∑p∈a.filter (fun p=>p.1*p.2=n),((oy p.2:Z):C)*((p.1*p.2:N):C)^(-w))=∑p∈a,((oy p.2:Z):C)*((p.1*p.2:N):C)^(-w):=by simp_rw[iP];rw[kL];refine n1 rfl fun p hp=>?_;simp[t p hp]
  rw[<-v];refine n1 rfl fun n _=>?_
  calc
   (∑p∈a.filter (fun p=>p.1*p.2=n),((oy p.2:Z):C)*((p.1*p.2:N):C)^(-w))=∑p∈a.filter (fun p=>p.1*p.2=n),((oy p.2:Z):C)*(n:C)^(-w):=by refine n1 rfl fun p hp=>?_;rw[(Finset.mem_filter.mp hp).2]
   _=((y2 M X n:Z):C)*(n:C)^(-w):=by rw[<-kC,y2,Int.cast_sum]
 rw[s,u]
 have J:X<=M*X:=by
  calc
   X=1*X:=(one_mul X).symm
   _<=M*X:=Nat.mul_le_mul_right X (nc f g)
 have y:Disjoint (ot 1 X) (ot (X+1) (M*X)):=by rw[jU];intro n i z;have:=(Finset.mem_Icc.mp i).2;have:=(Finset.mem_Icc.mp z).1;omega
 have A:ot 1 X∪ot (X+1) (M*X)=ot 1 (M*X):=by ext n;simp only[fp,nY];omega
 rw[<-A,fq y]
 have B:∀n∈ot 1 X,y2 M X n=if n=1 then 1 else 0:=by
  intro n d;obtain⟨i,j⟩:=Finset.mem_Icc.mp d
  have l:a.filter (fun p=>p.1*p.2=n)=n.divisorsAntidiagonal:=by
   ext p;simp only[a,jM,jq,nY,lE];constructor
   ·intro h;exact⟨h.2,by omega⟩
   ·rintro⟨b,_⟩
    have o:1<=p.1:=by
     by_contra e;have:p.1=0:=by omega
     rw[this,zero_mul] at b;omega
    have q:1<=p.2:=by
     by_contra e;have:p.2=0:=by omega
     rw[this,mul_zero] at b;omega
    have D:p.1<=n:=by rw[<-b];exact Nat.le_mul_of_pos_right p.1 q
    have E:p.2<=n:=by rw[<-b];exact Nat.le_mul_of_pos_left p.2 o
    exact⟨⟨⟨o,nc D (nc j g)⟩,⟨q,nc E j⟩⟩,b⟩
  have r:((ArithmeticFunction.zeta:ArithmeticFunction Z)*oy) n=(1:ArithmeticFunction Z) n:=by rw[ArithmeticFunction.coe_zeta_mul_moebius]
  simp only[ArithmeticFunction.mul_apply,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply,ArithmeticFunction.one_apply] at r;unfold y2;dsimp[a] at l;rw[l,<-r];refine n1 rfl fun x c=>?_
  have F:x.1≠0:=by rw[lE] at c;intro e;rw[e,zero_mul] at c;exact c.2 c.1.symm
  simp[F]
 have G:(∑n∈ot 1 X,((y2 M X n:Z):C)*(n:C)^(-w))=1:=by
  have H:1∈ot 1 X:=Finset.mem_Icc.mpr ⟨nM,f⟩
  calc
   (∑n∈ot 1 X,((y2 M X n:Z):C)*(n:C)^(-w))=∑n∈ot 1 X,(if n=1 then(1:C) else 0):=by
    refine n1 rfl fun n d=>?_;rw[B n d];split_ifs with h
    ·subst h;simp
    ·simp
   _=1:=by simp[H]
 rw[G];ring
lemma sG(m:N)(d:1<=m){L:R}(e:1<=L):(1+oi (m:R))*(m:R)^(-(1/L))<=L:=by
 have a:(0:R)<(m:R):=by exact_mod_cast d
 have b:0<L:=oZ mf e
 have f:1+oi (m:R)/L<=(m:R)^(1/L):=by
  rw[m4 a,show oi (m:R)*(1/L)=oi (m:R)/L by ring]
  simpa[ki] using nB (oi (m:R)/L)
 have c:=oW f (nl b.le (nD a.le (-(1/L))))
 have g:(m:R)^(1/L)*(L*(m:R)^(-(1/L)))=L:=by
  calc
   (m:R)^(1/L)*(L*(m:R)^(-(1/L)))=L*((m:R)^(1/L)*(m:R)^(-(1/L))):=by ring
   _=L*(m:R)^((1/L)+-(1/L)):=by rw[<-nn a]
   _=L:=by simp
 have h:(1+oi (m:R)/L)*(L*(m:R)^(-(1/L)))=(L+oi (m:R))*(m:R)^(-(1/L)):=by
  have:(1+oi (m:R)/L)*L=L+oi (m:R):=by field_simp[b.ne']
  calc
   (1+oi (m:R)/L)*(L*(m:R)^(-(1/L)))=((1+oi (m:R)/L)*L)*(m:R)^(-(1/L)):=by ring
   _=(L+oi (m:R))*(m:R)^(-(1/L)):=by rw[this]
 rw[h,g] at c;have i:(1+oi (m:R))*(m:R)^(-(1/L))<=(L+oi (m:R))*(m:R)^(-(1/L)):=oW (by linarith) (nD a.le _)
 exact i.trans c
lemma sH(n:N):(∑m∈ot 1 (n-1),(1:R)/(((n-m:N):R)))<=∑h∈ot 1 n,(1:R)/(h:R):=by
 let a:N->N:=fun m=>n-m
 have b:Set.InjOn a (ot 1 (n-1):Set N):=by intro k c l d e;rw[jX,nY] at c d;dsimp[a] at e;omega
 have g:(ot 1 (n-1)).image a⊆ot 1 n:=by intro h i;obtain⟨m,j,rfl⟩:=Finset.mem_image.mp i;rw[nY] at j ⊢;dsimp[a];omega
 calc
  (∑m∈ot 1 (n-1),(1:R)/((a m:N):R))=∑h∈(ot 1 (n-1)).image a,(1:R)/(h:R):=(h9 (f:=fun h:N=>(1:R)/(h:R)) b).symm
  _<=∑h∈ot 1 n,(1:R)/(h:R):=nj g fun _ _ _=>by positivity
lemma sI{U:R}(Y:oj 20<=U):(∫u:R in(U-oi U)..(2*U+oi U),‖oD (((1+1/oi U:R):C)+(u:C)*I)*zc ⌊U⌋₊ (((1+1/oi U:R):C)+(u:C)*I)-1‖^2)<=5000*(oi U)^8:=by
 set L:R:=oi U;have l:0<U:=oZ (nf 20) Y
 have a0:20<=L:=by have af:=n4 (nf 20) Y;rwa[mn] at af
 have o:0<L:=by linarith
 have a1:1<=U:=by
  have:(1:R)<=oj 20:=it (by norm_num)
  linarith
 set a:R:=1+1/L;have H:1<a:=by dsimp[a];linarith[lS mf o]
 set X:N:=⌊U⌋₊;have ag:1<=X:=la (by exact_mod_cast a1)
 have ah:(X:R)<=U:=ma l.le
 have ai:U<((X+1:N):R):=by push_cast;exact nP U
 set A:R:=U-L;set B:R:=2*U+L
 have bI:L<=U/2:=by
  have e:1+L/2<=oj (L/2):=by simpa[ki] using nB (L/2)
  have J:(1+L/2)^2<=U:=by
   have aj:(oj (L/2))^2=U:=by rw[sq,<-mA,show L/2+L/2=L by ring,lD l]
   rw[<-aj];exact oX (by positivity) e 2
  nlinarith only[J,a0]
 have a2:A<=B:=by dsimp[A,B];linarith
 have a3:B-A<=2*U:=by dsimp[A,B];linarith
 have z:oP (fun m:N=>1/((m:R)+1)^a):=by have e:oP (fun m:N=>1/(m:R)^a):=Real.summable_one_div_nat_rpow.mpr H;exact((mg 1).mpr e).congr fun m=>by push_cast;rfl
 obtain⟨i,a4⟩:∃i:N,
  (∑' m:N,1/((m:R)+1)^a)-
   (∑m∈ov i,1/((m:R)+1)^a)<1/U^2:=by
  have ak:=z.hasSum.tendsto_sum_nat
  have al:=(tendsto_order.mp ak).1 ((∑' m:N,1/((m:R)+1)^a)-1/U^2) (sub_lt_self _ (by positivity))
  obtain⟨i,a4⟩:=Filter.eventually_atTop.mp al
  exact⟨i,by linarith[a4 i nM]⟩
 let M:N:=max X i;have am:X<=M:=lx X i;have an:i<=M:=mC X i
 have ao:(∑' m:N,1/((m:R)+1)^a)-(∑m∈ov M,1/((m:R)+1)^a)<=1/U^2:=by
  have P:(∑m∈ov i,1/((m:R)+1)^a)<=∑m∈ov M,1/((m:R)+1)^a:=nj (Finset.range_mono an) fun _ _ _=>by positivity
  linarith
 have ap:∀u:R,‖oD ((a:C)+(u:C)*I)-∑m∈ot 1 M,(m:C)^(-((a:C)+(u:C)*I))‖<=1/U^2:=by
  intro u;let w:C:=(a:C)+(u:C)*I;have a5:w.re=a:=by simp[w]
  have aq:1<w.re:=by rw[a5];exact H
  have ar:(∑m∈ot 1 M,(m:C)^(-w))=∑k∈ov M,(1:C)/((k:C)+1)^w:=by
   induction M with
   |zero=>simp
   |succ K ih=>
    rw[lc (by omega:1<=K+1),nz,ih]
    congr 1;push_cast;rw[ja,lm]
  change‖oD w-∑m∈ot 1 M,(m:C)^(-w)‖<=1/U^2;rw[mP aq,ar]
  have S:∀k:N,‖(1:C)/((k:C)+1)^w‖=1/((k:R)+1)^a:=by
   intro k;have s:(0:R)<(k:R)+1:=by positivity
   have as:((k:C)+1)=(((k:R)+1:R):C):=by push_cast;rfl
   rw[mW,il,as,na s,a5]
  have au:oP (fun k:N=>(1:C)/((k:C)+1)^w):=Summable.of_norm (by simp_rw[S];exact z)
  have av:(∑' k:N,(1:C)/((k:C)+1)^w)-(∑k∈ov M,(1:C)/((k:C)+1)^w)=∑' k:N,(1:C)/(((k+M:N):C)+1)^w:=by
   have e:=au.sum_add_tsum_nat_add M;have T:(∑' k:N,(1:C)/(((k+M:N):C)+1)^w)=∑' k:N,(fun m:N=>(1:C)/((m:C)+1)^w) (k+M):=kX fun k=>by push_cast;rfl
   rw[T,<-e,ij]
  have aw:(∑' k:N,1/((k:R)+1)^a)-(∑k∈ov M,1/((k:R)+1)^a)=∑' k:N,1/(((k+M:N):R)+1)^a:=by
   have e:=z.sum_add_tsum_nat_add M;have T:(∑' k:N,1/(((k+M:N):R)+1)^a)=∑' k:N,(fun m:N=>1/((m:R)+1)^a) (k+M):=kX fun k=>by push_cast;rfl
   rw[T,<-e,ij]
  have ax:oP (fun k:N=>‖(1:C)/(((k+M:N):C)+1)^w‖):=by have ay:=(mg M).mpr z;refine ay.congr fun k=>?_;simpa[mz] using(S (k+M)).symm
  rw[av]
  calc
   ‖∑' k:N,(1:C)/(((k+M:N):C)+1)^w‖<=∑' k:N,‖(1:C)/(((k+M:N):C)+1)^w‖:=ll ax
   _=∑' k:N,1/(((k+M:N):R)+1)^a:=kX fun k=>by simpa[mz] using S (k+M)
   _=(∑' k:N,1/((k:R)+1)^a)-(∑k∈ov M,1/((k:R)+1)^a):=aw.symm
   _<=1/U^2:=ao
 have az:∀u:R,‖zc X ((a:C)+(u:C)*I)‖<=U:=by
  intro u;unfold zc
  calc
   ‖∑k∈ot 1 X,((oy k:Z):C)*(k:C)^(-((a:C)+(u:C)*I))‖<=∑k∈ot 1 X,‖((oy k:Z):C)*(k:C)^(-((a:C)+(u:C)*I))‖:=kw _ _
   _<=∑_k∈ot 1 X,(1:R):=by
    refine nd fun k V=>?_;have v:1<=k:=(Finset.mem_Icc.mp V).1;have s:(0:R)<(k:R):=by exact_mod_cast v
    rw[nh,<-nG,na s]
    have aA:‖((oy k:Z):C)‖<=1:=by rw[<-jp,n5,nb];exact_mod_cast lq
    have aB:(k:R)^(-((a:C)+(u:C)*I)).re<=1:=by
     have aC:(-((a:C)+(u:C)*I)).re=-a:=by simp
     rw[aC];exact kk (by exact_mod_cast v) (by linarith)
    exact(n3 aA aB (nD s.le _) mD).trans (by norm_num)
   _=(X:R):=by simp
   _<=U:=ah
 let K:N:=M*X;let c:N->C:=fun n=>((y2 M X n:Z):C)*(((n:R)^(-a):R):C);let Q:R->C:=fun u=>∑n∈ot (X+1) K,c n*(n:C)^(-((u:C)*I))
 have aD:∀u:R,(∑m∈ot 1 M,(m:C)^(-((a:C)+(u:C)*I)))*zc X ((a:C)+(u:C)*I)-1=Q u:=by
  intro u;rw[sF ag am ((a:C)+(u:C)*I)];dsimp[Q,K,c];refine n1 rfl fun n d=>?_;have p:1<=n:=by have:=(Finset.mem_Icc.mp d).1;omega
  have j:(0:R)<(n:R):=by exact_mod_cast p
  have W:(n:C)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have aE:-((a:C)+(u:C)*I)=((-a:R):C)+(-((u:C)*I)):=by push_cast;ring
  rw[aE,FV _ _ W,<-nG,<-mF j.le,mul_assoc]
 have D:∀n:N,1<=n->‖c n‖<=(n.divisors.card:R)*(n:R)^(-a):=by intro n _;dsimp[c];rw[nh,<-jp,n5,n5,nb,nN (nD (n6 n) _)];exact oW (sE M X n) (nD (n6 n) _)
 have aF:(∫u:R in A..B,‖Q u‖^2)<=2000*L^8:=by
  have aG:=vG (N₁:=X+1) (N₂:=K) (by omega) c a2
  have aH:(2+L)^4<=16*L^4:=by
   have aI:2+L<=2*L:=by linarith
   calc
    (2+L)^4<=(2*L)^4:=oX (by positivity) aI 4
    _=16*L^4:=by ring
  have a6:(∑n∈ot 1 K,(n.divisors.card:R)^2*(n:R)^(-a))<=16*L^4:=by
   have e:=vI K H
   have aJ:2+1/(a-1)=2+L:=by dsimp[a];field_simp[o.ne'];ring
   rw[aJ] at e;exact e.trans aH
  have aK:1<1+2/L:=by linarith[lS iA o]
  have aL:(∑n∈ot 1 K,(n.divisors.card:R)^2*(n:R)^(-(1+2/L)))<=L^4:=by
   have e:=vI K aK
   have aM:2+1/((1+2/L)-1)=2+L/2:=by field_simp[o.ne'];ring
   rw[aM] at e;have aN:(2+L/2)^4<=L^4:=oX (by positivity) (by linarith) 4
   exact e.trans aN
  have E:ot (X+1) K⊆ot 1 K:=Finset.Icc_subset_Icc_left (by omega)
  have aO:(B-A)*(∑n∈ot (X+1) K,‖c n‖^2)<=2*L^4:=by
   have aP:(∑n∈ot (X+1) K,‖c n‖^2)<=(1/U)*L^4:=by
    calc
     (∑n∈ot (X+1) K,‖c n‖^2)<=∑n∈ot (X+1) K,(1/U)*((n.divisors.card:R)^2*(n:R)^(-(1+2/L))):=by
      refine nd fun n d=>?_;have aQ:X+1<=n:=(Finset.mem_Icc.mp d).1;have a7:U<(n:R):=oZ ai (by exact_mod_cast aQ)
      have j:(0:R)<(n:R):=mb l a7
      have aR:‖c n‖^2<=(n.divisors.card:R)^2*(n:R)^(-2*a):=by
       have aS:=D n (by omega)
       have G:=oX (oY (c n)) aS 2;rw[lZ,sq ((n:R)^(-a)),<-nn j,show-a+-a=-2*a by ring] at G
       exact G
      have aT:(n:R)^(-2*a)=(n:R)^(-1:R)*(n:R)^(-(1+2/L)):=by rw[<-nn j];congr 1;dsimp[a];ring
      have aU:(n:R)^(-1:R)<=1/U:=by rw[jK,<-lm];exact np l a7.le
      calc
       ‖c n‖^2<=(n.divisors.card:R)^2*((n:R)^(-1:R)*(n:R)^(-(1+2/L))):=by rwa[aT] at aR
       _<=(n.divisors.card:R)^2*((1/U)*(n:R)^(-(1+2/L))):=oV (oW aU (nD j.le _)) (mc _)
       _=(1/U)*((n.divisors.card:R)^2*(n:R)^(-(1+2/L))):=by ring
     _=(1/U)*∑n∈ot (X+1) K,(n.divisors.card:R)^2*(n:R)^(-(1+2/L)):=by rw[<-nF]
     _<=(1/U)*∑n∈ot 1 K,(n.divisors.card:R)^2*(n:R)^(-(1+2/L)):=oV (nj E fun _ _ _=>by positivity) (by positivity)
     _<=(1/U)*L^4:=oV aL (by positivity)
   calc
    (B-A)*(∑n∈ot (X+1) K,‖c n‖^2)<=(2*U)*((1/U)*L^4):=n3 a3 aP (nS fun _ _=>mc _) (by positivity)
    _=2*L^4:=by field_simp[l.ne']
  have aV:4*(∑n∈ot (X+1) K,‖c n‖)^2<=1024*L^8:=by
   have aW:(∑n∈ot (X+1) K,‖c n‖)<=16*L^4:=by
    calc
     (∑n∈ot (X+1) K,‖c n‖)<=∑n∈ot (X+1) K,(n.divisors.card:R)^2*(n:R)^(-a):=by
      refine nd fun n d=>?_;have p:1<=n:=by have:=(Finset.mem_Icc.mp d).1;omega
      have aX:(1:R)<=(n.divisors.card:R):=by
       have aY:1∈n.divisors:=Nat.mem_divisors.mpr ⟨one_dvd n,by omega⟩
       have aZ:1<=n.divisors.card:=Finset.card_pos.mpr ⟨1,aY⟩;exact_mod_cast aZ
      have b0:(n.divisors.card:R)<=(n.divisors.card:R)^2:=by nlinarith only[aX]
      exact(D n p).trans (oW b0 (nD (n6 n) _))
     _<=∑n∈ot 1 K,(n.divisors.card:R)^2*(n:R)^(-a):=nj E fun _ _ _=>by positivity
     _<=16*L^4:=a6
   have bJ:(∑n∈ot (X+1) K,‖c n‖)^2<=(16*L^4)^2:=oX (nS fun _ _=>oY _) aW 2;linarith[show 4*(16*L^4)^2=1024*L^8 by ring]
  have b1:8*(∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))))<=512*L^5:=by
   let b:N->R:=fun k=>(k.divisors.card:R)^2*(k:R)^(-(1+2/L))
   have b2:∀m∈ot (X+1) K,∀n∈ot (m+1) (min K (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R)))<=b m*((1:R)/(((n-m:N):R)))+2*b n*((1:R)/(((n-m:N):R))):=by
    intro m q n d;have r:1<=m:=by have:=(Finset.mem_Icc.mp q).1;omega
    have bK:m+1<=n:=(Finset.mem_Icc.mp d).1;have b3:n<=2*m:=nc (Finset.mem_Icc.mp d).2 (kR _ _);have p:1<=n:=by omega
    have y:(0:R)<(m:R):=by exact_mod_cast r
    have j:(0:R)<(n:R):=by exact_mod_cast p
    have a8:((n-m:N):R)=(n:R)-(m:R):=FF (by omega)
    have b4:0<(n:R)-(m:R):=by rw[<-a8];exact_mod_cast (show 0<n-m by omega)
    have b5:=D m r;have b6:=D n p
    have b7:‖c m‖*‖c n‖<=((m.divisors.card:R)^2+(n.divisors.card:R)^2)*((m:R)^(-a)*(n:R)^(-a)):=by
     have e:‖c m‖*‖c n‖<=((m.divisors.card:R)*(n.divisors.card:R))*((m:R)^(-a)*(n:R)^(-a)):=by
      calc
       ‖c m‖*‖c n‖<=((m.divisors.card:R)*(m:R)^(-a))*((n.divisors.card:R)*(n:R)^(-a)):=n3 b5 b6 (oY _) (by positivity)
       _=((m.divisors.card:R)*(n.divisors.card:R))*((m:R)^(-a)*(n:R)^(-a)):=by ring
     have b8:(m.divisors.card:R)*(n.divisors.card:R)<=(m.divisors.card:R)^2+(n.divisors.card:R)^2:=by nlinarith only[mc ((m.divisors.card:R)-(n.divisors.card:R))]
     exact e.trans (oW b8 (by positivity))
    have b9:(m:R)^(-a)*(n:R)^(-a)*(m:R)<=(m:R)^(-(1+2/L)):=by
     have bL:(n:R)^(-a)<=(m:R)^(-a):=nJ y (by exact_mod_cast (show m<=n by omega)) (by linarith)
     calc
      (m:R)^(-a)*(n:R)^(-a)*(m:R)<=(m:R)^(-a)*(m:R)^(-a)*(m:R)^(1:R):=by rw[nX];gcongr
      _=(m:R)^(-a+-a+1):=by rw[<-nn y,<-nn y]
      _=(m:R)^(-(1+2/L)):=by congr 1;dsimp[a];ring
    have ba:(m:R)^(-a)*(n:R)^(-a)*(m:R)<=2*(n:R)^(-(1+2/L)):=by
     have bb:(m:R)^(-a)*(m:R)=(m:R)^(-(1/L)):=by
      calc
       (m:R)^(-a)*(m:R)=(m:R)^(-a)*(m:R)^(1:R):=by rw[nX]
       _=(m:R)^(-a+1):=by rw[<-nn y]
       _=(m:R)^(-(1/L)):=by congr 1;dsimp[a];ring
     have bc:(n:R)/2<=(m:R):=by
      have:(n:R)<=2*(m:R):=by exact_mod_cast b3
      linarith
     have bd:(2:R)^(1/L)<=2:=by
      calc
       (2:R)^(1/L)<=(2:R)^(1:R):=n2 (by norm_num) ((k4 o).mpr (by linarith))
       _=2:=nX 2
     have be:(m:R)^(-(1/L))<=2*(n:R)^(-(1/L)):=by
      calc
       (m:R)^(-(1/L))<=((n:R)/2)^(-(1/L)):=nJ (by positivity) bc (neg_nonpos.mpr (by positivity))
       _=(n:R)^(-(1/L))/(2:R)^(-(1/L)):=Real.div_rpow j.le ms _
       _=(2:R)^(1/L)*(n:R)^(-(1/L)):=by rw[m5 ms,div_inv_eq_mul,mul_comm]
       _<=2*(n:R)^(-(1/L)):=oW bd (nD j.le _)
     calc
      (m:R)^(-a)*(n:R)^(-a)*(m:R)=((m:R)^(-a)*(m:R))*(n:R)^(-a):=by ring
      _=(m:R)^(-(1/L))*(n:R)^(-a):=by rw[bb]
      _<=(2*(n:R)^(-(1/L)))*(n:R)^(-a):=oW be (nD j.le _)
      _=2*((n:R)^(-(1/L))*(n:R)^(-a)):=by ring
      _=2*(n:R)^(-(1+2/L)):=by rw[<-nn j];congr 2;dsimp[a];ring
    rw[a8];have a9:=oW b7 (mZ y.le b4.le);have bf:(((m.divisors.card:R)^2+(n.divisors.card:R)^2)*((m:R)^(-a)*(n:R)^(-a)))*((m:R)/((n:R)-(m:R)))=(m.divisors.card:R)^2*((m:R)^(-a)*(n:R)^(-a)*(m:R))*(1/((n:R)-(m:R)))+(n.divisors.card:R)^2*((m:R)^(-a)*(n:R)^(-a)*(m:R))*(1/((n:R)-(m:R))):=by ring
    rw[bf] at a9
    have bg:(m.divisors.card:R)^2*((m:R)^(-a)*(n:R)^(-a)*(m:R))*(1/((n:R)-(m:R)))<=b m*(1/((n:R)-(m:R))):=by dsimp[b];exact oW (oV b9 (mc _)) (by positivity)
    have bh:(n.divisors.card:R)^2*((m:R)^(-a)*(n:R)^(-a)*(m:R))*(1/((n:R)-(m:R)))<=2*b n*(1/((n:R)-(m:R))):=by
     have J:(n.divisors.card:R)^2*((m:R)^(-a)*(n:R)^(-a)*(m:R))<=2*b n:=by dsimp[b];have:=oV ba (mc (n.divisors.card:R));linarith
     exact oW J (by positivity)
    linarith only[a9,bg,bh]
   have aa:(∑k∈ot 1 K,b k*(1+oi (k:R)))<=16*L^5:=by
    calc
     (∑k∈ot 1 K,b k*(1+oi (k:R)))<=∑k∈ot 1 K,L*((k.divisors.card:R)^2*(k:R)^(-a)):=by
      refine nd fun k V=>?_;have v:1<=k:=(Finset.mem_Icc.mp V).1;have s:(0:R)<(k:R):=by exact_mod_cast v
      have bi:(k:R)^(-(1+2/L))=(k:R)^(-a)*(k:R)^(-(1/L)):=by rw[<-nn s];congr 1;dsimp[a];ring
      have bj:=sG k v (L:=L) (by linarith only[a0])
      dsimp[b];rw[bi]
      calc
       (k.divisors.card:R)^2*((k:R)^(-a)*(k:R)^(-(1/L)))*(1+oi (k:R))=((k.divisors.card:R)^2*(k:R)^(-a))*((1+oi (k:R))*(k:R)^(-(1/L))):=by ring
       _<=((k.divisors.card:R)^2*(k:R)^(-a))*L:=oV bj (by positivity)
       _=L*((k.divisors.card:R)^2*(k:R)^(-a)):=by ring
     _=L*∑k∈ot 1 K,(k.divisors.card:R)^2*(k:R)^(-a):=by rw[<-nF]
     _<=L*(16*L^4):=oV a6 o.le
     _=16*L^5:=by ring
   have bk:(∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),b m*((1:R)/(((n-m:N):R))))<=16*L^5:=by
    have bl:∀m∈ot (X+1) K,(∑n∈ot (m+1) (min K (2*m)),b m*((1:R)/(((n-m:N):R))))<=b m*(1+oi (m:R)):=by
     intro m q;have r:1<=m:=by have:=(Finset.mem_Icc.mp q).1;omega
     rw[<-nF];refine oV ?_ (by dsimp[b];positivity)
     have bm:ot (m+1) (min K (2*m))⊆ot (m+1) (m+m):=by intro n d;rw[nY] at d ⊢;have:n<=2*m:=nc d.2 (kR _ _);omega
     calc
      (∑n∈ot (m+1) (min K (2*m)),(1:R)/(((n-m:N):R)))<=∑n∈ot (m+1) (m+m),(1:R)/(((n-m:N):R)):=nj bm fun _ _ _=>by positivity
      _=∑h∈ot 1 m,(1:R)/(h:R):=vH m m
      _<=1+oi (max 1 (m:R)):=xF m
      _=1+oi (m:R):=by rw[nK (by exact_mod_cast r)]
    calc
     (∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),b m*((1:R)/(((n-m:N):R))))<=∑m∈ot (X+1) K,b m*(1+oi (m:R)):=nd bl
     _<=∑m∈ot 1 K,b m*(1+oi (m:R)):=nj E fun m q _=>by
      have r:1<=(m:R):=by exact_mod_cast (Finset.mem_Icc.mp q).1
      have bM:=nC r;dsimp[b];positivity
     _<=16*L^5:=aa
   have bn:(∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),2*b n*((1:R)/(((n-m:N):R))))<=32*L^5:=by
    have ab:(∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),2*b n*((1:R)/(((n-m:N):R))))<=∑m∈ot 1 K,∑n∈ot 1 K,(if m<n then 2*b n*((1:R)/(((n-m:N):R))) else 0):=by
     calc
      (∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),2*b n*((1:R)/(((n-m:N):R))))<=∑m∈ot 1 K,∑n∈ot (m+1) (min K (2*m)),2*b n*((1:R)/(((n-m:N):R))):=nj E fun _ _ _=>
       nS fun _ _=>by dsimp[b];positivity
      _<=∑m∈ot 1 K,∑n∈ot 1 K,(if m<n then 2*b n*((1:R)/(((n-m:N):R))) else 0):=by
       refine nd fun m _=>?_;rw[<-iP];refine nj ?_ fun _ _ _=>by dsimp[b];positivity
       intro n d;rw[nY] at d;rw[jM,nY];have:n<=K:=nc d.2 (jc _ _);exact⟨⟨by omega,this⟩,by omega⟩
    rw[kL] at ab
    calc
     (∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),2*b n*((1:R)/(((n-m:N):R))))<=∑n∈ot 1 K,∑m∈ot 1 K,(if m<n then 2*b n*((1:R)/(((n-m:N):R))) else 0):=ab
     _<=∑n∈ot 1 K,2*(b n*(1+oi (n:R))):=by
      refine nd fun n d=>?_;have p:1<=n:=(Finset.mem_Icc.mp d).1;rw[<-iP]
      have bo:(ot 1 K).filter (fun m=>m<n)=ot 1 (n-1):=by ext m;have bN:n<=K:=(Finset.mem_Icc.mp d).2;simp only[jM,nY];omega
      rw[bo,<-nF];have ac:=(sH n).trans (xF n);rw[nK (by exact_mod_cast p)] at ac
      have r:=oV ac (by dsimp[b];positivity:0<=2*b n)
      linarith
     _=2*∑n∈ot 1 K,b n*(1+oi (n:R)):=by rw[<-nF]
     _<=2*(16*L^5):=oV aa ms
     _=32*L^5:=by ring
   have bp:(∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))))<=48*L^5:=by
    calc
     (∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),‖c m‖*‖c n‖*((m:R)/((n:R)-(m:R))))<=∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),(b m*((1:R)/(((n-m:N):R)))+2*b n*((1:R)/(((n-m:N):R)))):=nd fun m q=>nd fun n d=>b2 m q n d
     _=(∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),b m*((1:R)/(((n-m:N):R))))+(∑m∈ot (X+1) K,∑n∈ot (m+1) (min K (2*m)),2*b n*((1:R)/(((n-m:N):R)))):=by simp only[mM]
     _<=16*L^5+32*L^5:=nT bk bn
     _=48*L^5:=by ring
   have bq:0<=L^5:=lT o.le 5;linarith only[bp,bq]
  have br:L^4<=L^8:=me (by linarith) (by omega)
  have bs:L^5<=L^8:=me (by linarith) (by omega)
  have bt:0<=L^8:=lT o.le 8;dsimp only[Q];linarith only[aG,aO,aV,b1,br,bs,bt]
 let F:R->C:=fun u=>
  oD ((a:C)+(u:C)*I)*zc X ((a:C)+(u:C)*I)-1
 have bu:oN (fun u:R=>‖F u‖^2):=by
  refine gH (gk (Fa (iQ ?_ ?_) nw)) 2
  ·refine continuous_iff_continuousAt.mpr fun u=>?_
   have bv:((a:C)+(u:C)*I)≠1:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
   have bw:oN (fun t:R=>(a:C)+(t:C)*I):=by fun_prop
   exact ke (g:=oD) (f:=fun t:R=>(a:C)+(t:C)*I) (nZ bv).continuousAt bw.continuousAt
  ·exact(xG X).continuous.comp (by fun_prop)
 have ad:oN (fun u:R=>‖Q u‖^2):=by
  refine gH (gk (wx _ fun n d=>?_)) 2;have W:(n:C)≠0:=Nat.cast_ne_zero.mpr (by have:=(Finset.mem_Icc.mp d).1;omega)
  refine iQ nw ?_;have e:oN (fun u:R=>-((u:C)*I)*os (n:C)):=by fun_prop
  refine e.cexp.congr fun u=>?_;rw[l9 W,mul_comm]
 have bx:∀u∈oB A B,‖F u‖^2<=2*‖Q u‖^2+2/U^2:=by
  intro u _
  have bz:F u-Q u=(oD ((a:C)+(u:C)*I)-∑m∈ot 1 M,(m:C)^(-((a:C)+(u:C)*I)))*zc X ((a:C)+(u:C)*I):=by rw[<-aD u];dsimp[F];ring
  have bA:‖F u-Q u‖<=1/U:=by
   rw[bz,nh]
   calc
    ‖oD ((a:C)+(u:C)*I)-∑m∈ot 1 M,(m:C)^(-((a:C)+(u:C)*I))‖*‖zc X ((a:C)+(u:C)*I)‖<=(1/U^2)*U:=n3 (ap u) (az u) (oY _) (by positivity)
    _=1/U:=by field_simp[l.ne']
  have bB:‖F u‖<=‖Q u‖+1/U:=by have e:=lh (F u) (Q u);linarith only[e,bA]
  have G:‖F u‖^2<=(‖Q u‖+1/U)^2:=oX (oY (F u)) bB 2;have bC:(‖Q u‖+1/U)^2<=2*‖Q u‖^2+2*(1/U)^2:=by nlinarith only[mc (‖Q u‖-1/U)]
  have bD:2*(1/U)^2=2/U^2:=by ring
  linarith only[G,bC,bD]
 have bE:oI (fun u:R=>2*‖Q u‖^2+2/U^2) volume A B:=((ad.const_mul 2).add nw).intervalIntegrable (μ:=volume) A B;have P:=nU a2 (bu.intervalIntegrable (μ:=volume) A B) bE bx;rw[nL ((ad.const_mul 2).intervalIntegrable (μ:=volume) A B) mo,n0,m9,lX] at P
 have bF:(B-A)*(2/U^2)<=4:=by
  have bG:(2*U)*(2/U^2)=4/U:=by
   have ae:U^2≠0:=mR 2 l.ne';apply Fg ae
   calc
    (2*U)*(2/U^2)*U^2=(2*U)*((2/U^2)*U^2):=by ring
    _=(2*U)*2:=by rw[kS 2 ae]
    _=((4/U)*U)*U:=by rw[kS 4 l.ne'];ring
    _=(4/U)*U^2:=by ring
  calc
   (B-A)*(2/U^2)<=(2*U)*(2/U^2):=oW a3 (by positivity)
   _=4/U:=bG
   _<=4:=ga (by norm_num) a1
 have bH:(1:R)<=L^8:=lQ (by linarith)
 change(∫u:R in A..B,‖F u‖^2)<=5000*L^8;linarith only[P,aF,bF,bH]
lemma sJ{w:C}(d:1/2<=w.re)(i:w.re<=2)(e:1<=|w.im|):‖oD w‖<=3*|w.im|+8:=by
 have a:0<w.re:=by linarith
 have f:w≠1:=by intro h;rw[h,FQ,j8] at e;linarith
 have g:=xz (a:=1) nM a f;simp only[fO,g9,l8,fs,Real.one_rpow] at g
 have b:1<=‖w-1‖:=by
  have c:|w.im|=|(w-1).im|:=by simp
  linarith[nx (w-1)]
 have j:‖w‖<=|w.im|+2:=by have c:=l3 w;rw[nV a] at c;linarith
 have k:1/‖w-1‖<=1:=(k4 (oZ mf b)).mpr b
 have l:‖w‖*1/w.re<=2*(|w.im|+2):=by
  rw[mul_one,nR a];have:(1/2:R)*(2*(|w.im|+2))<=w.re*(2*(|w.im|+2)):=oW d (by positivity)
  linarith
 calc
  ‖oD w‖<=‖oD w-1‖+‖(1:C)‖:=lh _ _
  _<=(1+2*(|w.im|+2))+1:=by rw[il];linarith
  _<=3*|w.im|+8:=by linarith[mi w.im]
lemma sK{σ U:R}(aC:5/8<=σ)(a4:oj 500<=U){c:C}(ai:c∈oF)(c8:σ<=c.re)(c9:U<=c.im)(ca:c.im<=2*U):(7/32:R)<=9216*oi U*U^(3-4*σ)*(∫u:R in(c.im-oi U)..(c.im+oi U),‖oD ((1/2:C)+(u:C)*I)‖^2)+1458*(oi U)^3*U^(4*(1-σ))*(∫u:R in(c.im-oi U)..(c.im+oi U),‖oD (((1+1/oi U:R):C)+(u:C)*I)*zc ⌊U⌋₊ (((1+1/oi U:R):C)+(u:C)*I)-1‖^2):=by
 set L:R:=oi U;have i:0<U:=oZ (nf 500) a4
 have G:500<=L:=by have aD:=n4 (nf 500) a4;rwa[mn] at aD
 have H:0<L:=by linarith
 have aE:oj 20<=U:=nc (Real.exp_le_exp.mpr (by norm_num)) a4
 have K:1<=U:=nc (it (by norm_num)) aE
 have cb:L<=U/2:=by
  have e:1+L/2<=oj (L/2):=by simpa[ki] using nB (L/2)
  have a5:(1+L/2)^2<=U:=by
   have a6:(oj (L/2))^2=U:=by rw[sq,<-mA,show L/2+L/2=L by ring,lD i]
   rw[<-a6];exact oX (by positivity) e 2
  nlinarith only[a5,G]
 set X:N:=⌊U⌋₊;set Y:R:=U^2;have a2:0<Y:=by dsimp[Y];positivity
 have aF:(X:R)<=U:=ma i.le;set d:R:=1+1/L;let A:R->R:=fun u=>‖oD ((1/2:C)+(u:C)*I)‖^2
 let B:R->R:=fun u=>
  ‖oD ((d:C)+(u:C)*I)*zc X ((d:C)+(u:C)*I)-1‖^2
 set β:R:=c.re;set γ:R:=c.im
 have cc:β<1:=by by_contra aj;push Not at aj;exact n9 aj ai
 have ak:c=(β:C)+(γ:C)*I:=by apply kP<;>simp[β,γ]
 let a:R:=1/2-β;let b:R:=d-β;have aG:a<=-(1/8:R):=by dsimp[a];linarith
 have aH:-(1/2:R)<a:=by dsimp[a];linarith
 have al:a<0:=by linarith
 have am:1/L<b:=by dsimp[b,d];linarith
 have a7:0<b:=mb (lS mf H) am
 have aI:b<=1/2:=by
  have an:1/L<=1/500:=np (by norm_num) G
  dsimp[b,d];linarith
 have aJ:b<=L:=by linarith
 have J:a<=b:=kA (mb al a7)
 have ao:b-a<=1:=by
  have an:1/L<=1/500:=np (by norm_num) G
  dsimp[a,b,d];linarith
 let g:C->C:=fun z=>
  (oD (c+z)*zc X (c+z)-1)*oq (z^2)*(Y:C)^z
 have aK:‖g 0‖=1:=by dsimp[g];have aL:oD c=0:=ai;rw[add_zero,aL,zero_mul,zero_sub,Fb (by norm_num:2≠0),kz,Complex.cpow_zero,mul_one,mul_one,lB,il]
 let V:Set C:={z:C|1<(c+z).im};have aM:IsOpen V:=h7 nw (Complex.continuous_im.comp (continuous_const.add continuous_id))
 have a8:Icc a b ×ℂ Icc (-L) L⊆V:=by
  intro z ⟨_,aN⟩;change 1<(c+z).im;rw[gg];have e:U-L<=γ+z.im:=by linarith[aN.1]
  linarith
 have a9:oK C g V:=by
  intro z aO
  have D:c+z≠1:=by
   intro e;have cd:(c+z).im=0:=by rw[e,FQ]
   change 1<(c+z).im at aO;linarith
  have aP:(Y:C)≠0:=Complex.ofReal_ne_zero.mpr a2.ne';have ap:oU C (fun w:C=>c+w) z:=differentiableAt_id.const_add c;have aQ:oU C (fun w:C=>oD (c+w)) z:=(nZ D).comp z ap;have aR:oU C (fun w:C=>zc X (c+w)) z:=(xG X (c+z)).comp z ap;have aS:oU C (fun w:C=>oq (w^2)) z:=(differentiableAt_id.pow 2).cexp;have aT:oU C (fun w:C=>(Y:C)^w) z:=differentiableAt_id.const_cpow (Or.inl aP);exact(((aQ.mul aR).sub (iI 1)).mul aS|>.mul aT).differentiableWithinAt
 have aU:1<=‖zJ (fun z=>g z/z) a b L‖:=by rw[<-aK];exact sx al a7 aJ aM a8 a9
 have aq:∀(s:R),|s|=L->∀x∈oB a b,‖g ((x:C)+(s:C)*I)/((x:C)+(s:C)*I)‖<=1/8:=by
  intro s M x j;let z:C:=(x:C)+(s:C)*I;have v:z.re=x:=by simp[z]
  have a3:z.im=s:=by simp[z]
  have ar:|x|<=1/2:=abs_le.mpr ⟨by linarith[j.1],by linarith[j.2]⟩
  have aV:x^2<=1:=by have as:=abs_le.mp ar;nlinarith only[as.1,as.2]
  have P:1<=‖z‖:=by
   calc
    (1:R)<=L:=by linarith
    _=|z.im|:=by rw[a3,M]
    _<=‖z‖:=nx z
  have aW:‖oq (z^2)‖<=oj (1-L^2):=by
   rw[mJ]
   have Q:(z^2).re=x^2-L^2:=by
    have aX:s^2=L^2:=by rw[<-sq_abs s,M]
    rw[sq,gy,v,a3,<-sq,<-sq,aX]
   rw[Q];exact Real.exp_le_exp.mpr (by linarith only[aV])
  have aY:‖(Y:C)^z‖<=oj L:=by
   rw[na a2,v];dsimp[Y];rw[<-ni U 2,<-nA i.le,show((2:N):R)*x=2*x by push_cast;rfl]
   calc
    U^(2*x)<=U^(1:R):=n2 K (by linarith[abs_le.mp ar])
    _=oj L:=by rw[nX,lD i]
  have aZ:1/2<=(c+z).re:=by rw[jO,v];dsimp[a] at j;linarith[j.1]
  have b0:(c+z).re<=2:=by
   rw[jO,v];have an:1/L<=1/500:=np (by norm_num) G
   dsimp[b,d] at j;linarith[j.2]
  have b1:1<=|(c+z).im|:=by
   rw[gg,a3];have b2:-L<=s:=(abs_le.mp (ko M)).1;have b3:1<=γ+s:=by linarith
   exact nc b3 (mq _)
  have ce:|(c+z).im|<=3*U:=by
   rw[gg,a3];have b2:s<=L:=(abs_le.mp (ko M)).2;have cf:-L<=s:=(abs_le.mp (ko M)).1;rw[nk (by linarith)]
   linarith
  have b4:‖oD (c+z)‖<=10*U:=by have e:=sJ aZ b0 b1;linarith
  have b5:‖zc X (c+z)‖<=U:=by
   unfold zc
   calc
    ‖∑k∈ot 1 X,((oy k:Z):C)*(k:C)^(-(c+z))‖<=∑k∈ot 1 X,‖((oy k:Z):C)*(k:C)^(-(c+z))‖:=kw _ _
    _<=∑_k∈ot 1 X,(1:R):=by
     refine nd fun k b6=>?_;have au:1<=k:=(Finset.mem_Icc.mp b6).1;have av:(0:R)<(k:R):=by exact_mod_cast au
     rw[nh,<-nG,na av]
     have b7:‖((oy k:Z):C)‖<=1:=by rw[<-jp,n5,nb];exact_mod_cast lq
     have b8:(k:R)^(-(c+z)).re<=1:=by rw[fZ];exact kk (by exact_mod_cast au) (by linarith)
     exact(n3 b7 b8 (nD av.le _) mD).trans (by norm_num)
    _=(X:R):=by simp
    _<=U:=aF
  have b9:‖oD (c+z)*zc X (c+z)-1‖<=11*oj (2*L):=by
   have aa:U^2=oj (2*L):=by have ba:U=oj L:=(lD i).symm;rw[ba,sq,<-mA,show L+L=2*L by ring]
   calc
    ‖oD (c+z)*zc X (c+z)-1‖<=‖oD (c+z)*zc X (c+z)‖+‖(1:C)‖:=lJ _ _
    _=‖oD (c+z)‖*‖zc X (c+z)‖+1:=by rw[nh,il]
    _<=(10*U)*U+1:=nT (n3 b4 b5 (oY _) (by positivity)) nM
    _<=11*U^2:=by nlinarith only[K]
    _=11*oj (2*L):=by rw[aa]
  have bb:‖g z‖<=11*oj (1+3*L-L^2):=by
   dsimp[g];rw[nh,nh]
   calc
    ‖oD (c+z)*zc X (c+z)-1‖*‖oq (z^2)‖*‖(Y:C)^z‖<=(11*oj (2*L))*oj (1-L^2)*oj L:=n3 (n3 b9 aW (oY _) (by positivity)) aY (oY _) (by positivity)
    _=11*(oj (2*L)*oj (1-L^2)*oj L):=by ring
    _=11*oj (1+3*L-L^2):=by rw[<-mA,<-mA];congr 2;ring
  have bc:11*oj (1+3*L-L^2)<=1/8:=by
   have bd:1+3*L-L^2<=-10:=by nlinarith only[G]
   have be:(2:R)<=oj 1:=by linarith[nB (1:R)]
   have bf:(1024:R)<=oj 10:=by
    calc
     (1024:R)=(2:R)^10:=by norm_num
     _<=(oj 1)^10:=oX ms be 10
     _=oj 10:=by rw[<-mI];norm_num
   have bg:oj (-10:R)<=1/1024:=by rw[FD];exact(inv_le_iff_one_le_mul₀ (nf 10)).mpr (by linarith[show(1:R)<=(1/1024:R)*1024 by norm_num,oV bf (by norm_num:(0:R)<=1/1024)])
   calc
    11*oj (1+3*L-L^2)<=11*oj (-10:R):=oV (Real.exp_le_exp.mpr bd) (by norm_num)
    _<=11*(1/1024:R):=oV bg (by norm_num)
    _<=1/8:=by norm_num
  rw[mW]
  calc
   ‖g z‖/‖z‖<=‖g z‖/1:=ng (oY _) mf P
   _=‖g z‖:=i7 _
   _<=1/8:=bb.trans bc
 let o:C:=∫x:R in a..b,g ((x:C)+((-L:R):C)*I)/((x:C)+((-L:R):C)*I);let p:C:=∫x:R in a..b,g ((x:C)+(L:C)*I)/((x:C)+(L:C)*I);let l:C:=∫y:R in(-L)..L,g ((b:C)+(y:C)*I)/((b:C)+(y:C)*I);let r:C:=∫y:R in(-L)..L,g ((a:C)+(y:C)*I)/((a:C)+(y:C)*I)
 have bh:‖o‖<=1/8:=by
  have e:=n8 (C:=1/8) (f:=fun x:R=>
   g ((x:C)+((-L:R):C)*I)/((x:C)+((-L:R):C)*I))
   (a:=a) (b:=b) fun x j=>by rw[mK J] at j;exact aq (-L) (by rw[kH,nV H]) x ⟨j.1.le,j.2⟩
  rw[nk (sub_nonneg.mpr J)] at e;change‖o‖<=(1/8:R)*(b-a) at e;nlinarith only[e,ao]
 have bi:‖p‖<=1/8:=by
  have e:=n8 (C:=1/8) (f:=fun x:R=>
   g ((x:C)+(L:C)*I)/((x:C)+(L:C)*I))
   (a:=a) (b:=b) fun x j=>by rw[mK J] at j;exact aq L (nV H) x ⟨j.1.le,j.2⟩
  rw[nk (sub_nonneg.mpr J)] at e;change‖p‖<=(1/8:R)*(b-a) at e;nlinarith only[e,ao]
 have bj:(3/4:R)<=‖r‖+‖l‖:=by
  have bk:zJ (fun z=>g z/z) a b L=o-p+I*l-I*r:=rfl
  have e:‖zJ (fun z=>g z/z) a b L‖<=‖o-p+I*l‖+‖r‖:=by rw[bk];simpa[nh,lR] using lJ (o-p+I*l) (I*r)
  have a5:‖o-p+I*l‖<=‖o-p‖+‖l‖:=by simpa[nh,lR] using mr (o-p) (I*l)
  have bl:‖o-p‖<=‖o‖+‖p‖:=lJ o p;linarith only[aU,e,a5,bl,bh,bi]
 have bm:(9/32:R)<=‖r‖^2+‖l‖^2:=by nlinarith only[bj,mc (‖r‖-‖l‖)]
 have bn:‖r‖^2<=9216*L*U^(3-4*σ)*(∫u:R in(γ-L)..(γ+L),A u)+1/16:=by
  let S:R->R:=fun y=>‖g ((a:C)+(y:C)*I)/((a:C)+(y:C)*I)‖
  let q:R->R:=fun y=>
   24*U^(1-2*σ)*(2*U^(1/2:R)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖+1)
  have m:-L<=L:=by linarith
  have ab:oM g (Icc a b ×ℂ Icc (-L) L):=(a9.mono a8).continuousOn
  have cg:oM S (oB (-L) L):=by
   refine ContinuousOn.norm (ContinuousOn.div ?_ (by fun_prop) fun y _ ac=>?_)
   ·exact ab.comp (by fun_prop) fun y E=>⟨by simp[J],by simpa using E⟩
   ·have:=congrArg Complex.re ac;simp at this;linarith
  have aw:oM q (oB (-L) L):=by
   refine ContinuousOn.mul m2 ((ContinuousOn.mul m2 (ContinuousOn.norm ?_)).add m2);intro y E;have bo:0<y+γ:=by linarith[E.1]
   have D:((1/2:C)+((y+γ:R):C)*I)≠1:=by intro h;have:=congrArg Complex.im h;simp at this;linarith
   have T:oN (fun t:R=>(1/2:C)+((t+γ:R):C)*I):=by fun_prop
   exact(ke (g:=oD) (f:=fun t:R=>(1/2:C)+((t+γ:R):C)*I) (nZ D).continuousAt T.continuousAt).continuousWithinAt
  have bp:∀y∈oB (-L) L,S y<=q y:=by
   intro y _;dsimp[S,q,g];let z:C:=(a:C)+(y:C)*I
   have P:(1/8:R)<=‖z‖:=by
    calc
     (1/8:R)<=-a:=by linarith
     _<=|a|:=fC a
     _=|z.re|:=by simp[z]
     _<=‖z‖:=nq z
   have ad:‖oq (z^2)‖<=3:=by
    rw[mJ];have Q:(z^2).re=a^2-y^2:=by rw[sq,gy];simp[z];ring
    have bq:a^2<=1:=by nlinarith only[aG,aH]
    have W:oj 1<=3:=by linarith[lG]
    have ae:a^2-y^2<=1:=by nlinarith only[bq,mc y]
    exact(Real.exp_le_exp.mpr (by rw[Q];exact ae)).trans W
   have af:‖(Y:C)^z‖<=U^(1-2*σ):=by
    rw[na a2];have v:z.re=1/2-β:=by simp[z,a]
    rw[v];dsimp[Y];rw[<-ni U 2,<-nA i.le];exact n2 K (by push_cast;linarith)
   have ag:c+z=(1/2:C)+((y+γ:R):C)*I:=by rw[ak];dsimp[z,a];push_cast;ring
   rw[ag,mW,nh,nh];have br:‖zc X ((1/2:C)+((y+γ:R):C)*I)‖<=2*U^(1/2:R):=(sz X (y+γ)).trans (by gcongr)
   have bs:‖oD ((1/2:C)+((y+γ:R):C)*I)*zc X ((1/2:C)+((y+γ:R):C)*I)-1‖<=2*U^(1/2:R)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖+1:=by
    calc
     ‖oD ((1/2:C)+((y+γ:R):C)*I)*zc X ((1/2:C)+((y+γ:R):C)*I)-1‖<=‖oD ((1/2:C)+((y+γ:R):C)*I)‖*‖zc X ((1/2:C)+((y+γ:R):C)*I)‖+1:=by have e:=lJ (oD ((1/2:C)+((y+γ:R):C)*I)*zc X ((1/2:C)+((y+γ:R):C)*I)) 1;rwa[nh,il] at e
     _<=‖oD ((1/2:C)+((y+γ:R):C)*I)‖*(2*U^(1/2:R))+1:=fR (oV br (oY _)) _
     _=2*U^(1/2:R)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖+1:=by ring
   have bt:∀t:R,0<=t->t/‖z‖<=8*t:=by
    intro t ah;have e:=ng ah (by norm_num:(0:R)<1/8) P
    linarith
   calc
    ‖oD ((1/2:C)+((y+γ:R):C)*I)*zc X ((1/2:C)+((y+γ:R):C)*I)-1‖*‖oq (z^2)‖*‖(Y:C)^z‖/‖z‖<=8*(‖oD ((1/2:C)+((y+γ:R):C)*I)*zc X ((1/2:C)+((y+γ:R):C)*I)-1‖*‖oq (z^2)‖*‖(Y:C)^z‖):=bt _ (by positivity)
    _<=8*((2*U^(1/2:R)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖+1)*3*U^(1-2*σ)):=oV (n3 (n3 bs ad (oY _) (by positivity)) af (oY _) (by positivity)) (by norm_num)
    _=24*U^(1-2*σ)*(2*U^(1/2:R)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖+1):=by ring
  have bu:oI S volume (-L) L:=(by rwa[nE m]:oM S (oA (-L) L)).intervalIntegrable
  have bv:oI q volume (-L) L:=(by rwa[nE m]:oM q (oA (-L) L)).intervalIntegrable
  have bw:‖r‖<=∫y:R in(-L)..L,q y:=(kT m).trans (nU m bu bv bp);have a0:=vC m aw
  have bx:‖r‖^2<=(2*L)*∫y:R in(-L)..L,(q y)^2:=by
   have e:=oX (oY r) bw 2;rw[show L- -L=2*L by ring] at a0
   exact e.trans a0
  have ch:oM (fun y:R=>A (y+γ)) (oB (-L) L):=by
   intro y E;have bo:0<y+γ:=by linarith[E.1]
   have D:((1/2:C)+((y+γ:R):C)*I)≠1:=by intro h;have:=congrArg Complex.im h;simp at this;linarith
   have T:oN (fun t:R=>(1/2:C)+((t+γ:R):C)*I):=by fun_prop
   have bz:ContinuousAt (fun t:R=>‖oD ((1/2:C)+((t+γ:R):C)*I)‖^2) y:=((ke (g:=oD) (f:=fun t:R=>(1/2:C)+((t+γ:R):C)*I) (nZ D).continuousAt T.continuousAt).norm).pow 2;exact bz.continuousWithinAt
  have bA:∀y∈oB (-L) L,(q y)^2<=4608*U^(3-4*σ)*A (y+γ)+1152*U^(2-4*σ):=by
   intro y _;dsimp[q,A];have aa:(U^(1-2*σ))^2=U^(2-4*σ):=by rw[sq,<-nn i];congr 1;ring
   have bB:U^(2-4*σ)*(U^(1/2:R))^2=U^(3-4*σ):=by rw[sq,<-nn i,<-nn i];congr 1;ring
   have bC:(2*U^(1/2:R)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖+1)^2<=8*(U^(1/2:R))^2*‖oD ((1/2:C)+((y+γ:R):C)*I)‖^2+2:=by nlinarith only[mc (2*U^(1/2:R)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖-1)]
   calc
    (24*U^(1-2*σ)*(2*U^(1/2:R)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖+1))^2=576*(U^(1-2*σ))^2*(2*U^(1/2:R)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖+1)^2:=by ring
    _<=576*U^(2-4*σ)*(8*(U^(1/2:R))^2*‖oD ((1/2:C)+((y+γ:R):C)*I)‖^2+2):=by rw[aa];exact oV bC (by positivity)
    _=4608*(U^(2-4*σ)*(U^(1/2:R))^2)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖^2+1152*U^(2-4*σ):=by ring
    _=4608*U^(3-4*σ)*‖oD ((1/2:C)+((y+γ:R):C)*I)‖^2+1152*U^(2-4*σ):=by rw[bB]
  have bD:oI (fun y=>(q y)^2) volume (-L) L:=by
   have bE:oM (fun y=>(q y)^2) (oA (-L) L):=by rw[nE m];exact aw.pow 2
   exact bE.intervalIntegrable
  have ax:oI (fun y=>4608*U^(3-4*σ)*A (y+γ)) volume (-L) L:=((by rwa[nE m]:oM (fun y=>A (y+γ)) (oA (-L) L)).const_mul _).intervalIntegrable
  have ay:=nU m bD (ax.add mo) bA;rw[nL ax mo,n0,m9,lX,jF A γ,show-L+γ=γ-L by ring,show L+γ=γ+L by ring,show L- -L=2*L by ring] at ay
  have bF:(2*L)*((2*L)*(1152*U^(2-4*σ)))<=1/16:=by
   have bG:U^(2-4*σ)<=U^(-(1/2:R)):=n2 K (by linarith only[aC])
   have bH:(L/14)^7<=U^(1/2:R):=by
    have e:L/14<=oj (L/14):=by linarith[nB (L/14)]
    have bI:(oj (L/14))^7=U^(1/2:R):=by
     rw[<-mI,show(7:N)*(L/14)=L/2 by push_cast;ring,m4 i]
     change oj (L/2)=oj (L*(1/2));congr 1;ring
    rw[<-bI];exact oX (by positivity) e 7
   have bJ:73728*L^2<=U^(1/2:R):=by
    have bK:73728*L^2<=(L/14)^7:=by
     have bL:(500:R)^5<=L^5:=oX (by norm_num) G 5
     have bM:(73728:R)*14^7<=500^5:=by norm_num
     have bN:(73728:R)<=L^5/14^7:=by
      rw[ny (by norm_num:(0:R)<14^7)]
      exact nc bM bL
     calc
      73728*L^2<=(L^5/14^7)*L^2:=oW bN (mc L)
      _=(L/14)^7:=by ring
    exact bK.trans bH
   have bO:U^(1/2:R)*U^(-(1/2:R))=1:=by rw[<-nn i];norm_num
   have az:=oW bJ (nD i.le (-(1/2:R)));rw[bO] at az;have bP:=oV bG (by positivity:0<=4608*L^2)
   have bQ:(2*L)*((2*L)*(1152*U^(2-4*σ)))=(4608*L^2)*U^(2-4*σ):=by ring
   have bR:73728*L^2*U^(-(1/2:R))=16*((4608*L^2)*U^(-(1/2:R))):=by ring
   linarith only[az,bP,bQ,bR]
  have bS:=oV ay (by positivity:0<=2*L)
  linarith only[bx,bS,bF]
 have bT:‖l‖^2<=1458*L^3*U^(4*(1-σ))*(∫u:R in(γ-L)..(γ+L),B u):=by
  let a1:R->R:=fun y=>‖g ((b:C)+(y:C)*I)/((b:C)+(y:C)*I)‖
  let F:R->R:=fun y=>
   27*L*U^(2-2*σ)* ‖oD ((d:C)+((y+γ:R):C)*I)*zc X ((d:C)+((y+γ:R):C)*I)-1‖
  have m:-L<=L:=by linarith
  have ab:oM g (Icc a b ×ℂ Icc (-L) L):=(a9.mono a8).continuousOn
  have ci:oM a1 (oB (-L) L):=by
   refine ContinuousOn.norm (ContinuousOn.div ?_ (by fun_prop) fun y _ ac=>?_)
   ·exact ab.comp (by fun_prop) fun y E=>⟨by simp[J],by simpa using E⟩
   ·have:=congrArg Complex.re ac;simp at this;linarith
  have bU:oN (fun u:R=>
   oD ((d:C)+(u:C)*I)*
    zc X ((d:C)+(u:C)*I)-1):=by
   refine Fa (iQ ?_ ?_) nw
   ·refine continuous_iff_continuousAt.mpr fun u=>?_;have D:((d:C)+(u:C)*I)≠1:=by intro h;have:=congrArg Complex.re h;simp[d] at this;linarith
    have T:oN (fun t:R=>(d:C)+(t:C)*I):=by fun_prop
    exact ke (g:=oD) (f:=fun t:R=>(d:C)+(t:C)*I) (nZ D).continuousAt T.continuousAt
   ·exact(xG X).continuous.comp (by fun_prop)
  have aA:oN F:=continuous_const.mul ((bU.comp (continuous_id.add nw)).norm)
  have bV:∀y∈oB (-L) L,a1 y<=F y:=by
   intro y _;dsimp[a1,F,g];let z:C:=(b:C)+(y:C)*I
   have P:1/L<=‖z‖:=by
    calc
     1/L<=b:=am.le
     _<=|b|:=mq b
     _=|z.re|:=by simp[z]
     _<=‖z‖:=nq z
   have ad:‖oq (z^2)‖<=3:=by
    rw[mJ];have Q:(z^2).re=b^2-y^2:=by rw[sq,gy];simp[z];ring
    have bW:b^2<=1:=by nlinarith only[a7,aI]
    have W:oj 1<=3:=by linarith[lG]
    have ae:b^2-y^2<=1:=by nlinarith only[bW,mc y]
    exact(Real.exp_le_exp.mpr (by rw[Q];exact ae)).trans W
   have af:‖(Y:C)^z‖<=9*U^(2-2*σ):=by
    rw[na a2];have v:z.re=1+1/L-β:=by simp[z,b,d]
    rw[v];dsimp[Y];rw[<-ni U 2,<-nA i.le,show((2:N):R)*(1+1/L-β)=(2/L)+(2-2*β) by push_cast;ring,nn i]
    have bX:U^(2/L)=oj 2:=by
     have bY:oi U*(2/L)=2:=by change L*(2/L)=2;exact lb 2 H.ne'
     rw[m4 i,bY]
    have bZ:oj 2<=9:=by
     have W:oj 1<=3:=by linarith[lG]
     have a6:oj 2=(oj 1)^2:=by rw[sq,<-mA];norm_num
     rw[a6];nlinarith only[W,nf 1]
    have c0:U^(2-2*β)<=U^(2-2*σ):=n2 K (by linarith)
    rw[bX];exact n3 bZ c0 (nD i.le _) (by norm_num)
   have ag:c+z=(d:C)+((y+γ:R):C)*I:=by rw[ak];dsimp[z,b];push_cast;ring
   rw[ag,mW,nh,nh]
   have c1:∀t:R,0<=t->t/‖z‖<=L*t:=by intro t ah;have e:=ng ah (lS mf H) P;rw[Fq,i7] at e;linarith
   calc
    ‖oD ((d:C)+((y+γ:R):C)*I)*zc X ((d:C)+((y+γ:R):C)*I)-1‖*‖oq (z^2)‖*‖(Y:C)^z‖/‖z‖<=L*(‖oD ((d:C)+((y+γ:R):C)*I)*zc X ((d:C)+((y+γ:R):C)*I)-1‖*‖oq (z^2)‖*‖(Y:C)^z‖):=c1 _ (by positivity)
    _<=L*(‖oD ((d:C)+((y+γ:R):C)*I)*zc X ((d:C)+((y+γ:R):C)*I)-1‖*3*(9*U^(2-2*σ))):=oV (n3 (oV ad (oY _)) af (oY _) (by positivity)) H.le
    _=27*L*U^(2-2*σ)*‖oD ((d:C)+((y+γ:R):C)*I)*zc X ((d:C)+((y+γ:R):C)*I)-1‖:=by ring
  have c2:oI a1 volume (-L) L:=(by rwa[nE m]:oM a1 (oA (-L) L)).intervalIntegrable
  have c3:‖l‖<=∫y:R in(-L)..L,F y:=(kT m).trans (nU m c2 (aA.intervalIntegrable (μ:=volume) (-L) L) bV);have a0:=vC m aA.continuousOn
  have aB:‖l‖^2<=(2*L)*∫y:R in(-L)..L,(F y)^2:=by
   have e:=oX (oY l) c3 2;rw[show L- -L=2*L by ring] at a0
   exact e.trans a0
  have c4:∀y:R,(F y)^2=(729*L^2*U^(4*(1-σ)))*B (y+γ):=by
   intro y;have c5:(U^(2-2*σ))^2=U^(4*(1-σ)):=by rw[sq,<-nn i];congr 1;ring
   change(27*L*U^(2-2*σ)*
    ‖oD ((d:C)+((y+γ:R):C)*I)*zc X ((d:C)+((y+γ:R):C)*I)-1‖)^2=
    (729*L^2*U^(4*(1-σ)))*B (y+γ)
   rw[lZ,show(27*L*U^(2-2*σ))^2=729*L^2*(U^(2-2*σ))^2 by ring,c5]
  have c6:(∫y:R in(-L)..L,(F y)^2)=∫y:R in(-L)..L,(729*L^2*U^(4*(1-σ)))*B (y+γ):=nm fun y _=>c4 y;rw[c6,n0,jF B γ,show-L+γ=γ-L by ring,show L+γ=γ+L by ring] at aB
  have c7:(2*L)*((729*L^2*U^(4*(1-σ)))*∫x:R in(γ-L)..(γ+L),B x)=1458*L^3*U^(4*(1-σ))*∫u:R in(γ-L)..(γ+L),B u:=by ring
  linarith only[aB,c7]
 linarith only[bm,bn,bT]
lemma sL{σ U:R}(S:5/8<=σ)(aS:σ<=1)(w:oj 500<=U):(((oF∩{s:C|σ<=s.re/\U<=s.im/\s.im<=2*U}).ncard:N):R)<=(2^42:R)*U^(4*(1-σ))*(oi U)^13:=by
 set L:R:=oi U;have G:0<U:=oZ (nf 500) w
 have a4:500<=L:=by have y:=n4 (nf 500) w;rwa[mn] at y
 have T:0<L:=by linarith
 have V:oj 20<=U:=nc (Real.exp_le_exp.mpr (by norm_num)) w
 have a5:L<=U/2:=by
  have i:1+L/2<=oj (L/2):=by simpa[ki] using nB (L/2)
  have E:(1+L/2)^2<=U:=by
   have a6:(oj (L/2))^2=U:=by rw[sq,<-mA,show L/2+L/2=L by ring,lD G]
   rw[<-a6];exact oX (by positivity) i 2
  nlinarith only[E,a4]
 set X:N:=⌊U⌋₊;set l:R:=1+1/L;set A:R:=U-L;set B:R:=2*U+L;have W:A<=B:=by dsimp[A,B];linarith
 let p:Set C:=oF∩{s:C|σ<=s.re/\U<=s.im/\s.im<=2*U}
 have a7:p⊆(Icc (5/8:R) 1 ×ℂ Icc U (2*U))∩oF:=by
  intro a ⟨Y,a8,a9,aa⟩
  have ab:a.re<1:=by by_contra q;push Not at q;exact n9 q Y
  exact⟨⟨⟨nc S a8,ab.le⟩,⟨a9,aa⟩⟩,Y⟩
 have o:p.Finite:=((isCompact_Icc.reProdIm jC).inter_riemannZetaZeros_finite).subset a7;let e:Finset C:=o.toFinset
 have ac:(p.ncard:R)=(e.card:R):=by dsimp[e];exact_mod_cast mT p o
 obtain⟨b,H,a0,ad⟩:=sy (D:=2*L) (by positivity) e
 have ae:(e.card:R)<=(200*L^2)*(b.card:R):=by
  let j:C->Finset C:=fun x=>e.filter (fun z=>|z.im-x.im|<=2*L)
  have af:e⊆b.biUnion j:=by intro z F;obtain⟨x,J,ag⟩:=ad z F;exact Finset.mem_biUnion.mpr ⟨x,J,Finset.mem_filter.mpr ⟨F,ag.le⟩⟩
  have ah:∀x∈b,((j x).card:R)<=200*L^2:=by
   intro x J;have ai:x∈p:=(ml o).mp (H J);obtain⟨_,_,aT,aU⟩:=ai;let c:N:=⌈2*L⌉₊+2;let d:Finset Z:=ot (-(c:Z)) (c:Z)
   let k:Z->Finset C:=fun m=>
    (yh (x.im+(m:R))).1.toFinset
   have aj:j x⊆d.biUnion k:=by
    intro z F;obtain⟨ak,al⟩:=Finset.mem_filter.mp F;obtain⟨a1,aV,_,_⟩:=(ml o).mp ak
    have aW:z.re<1:=by by_contra q;push Not at q;exact n9 q a1
    let m:Z:=⌊z.im-x.im⌋;have aX:(m:R)<=z.im-x.im:=Int.floor_le _;have aY:z.im-x.im<(m:R)+1:=F9 _
    have am:m∈d:=by
     rw[nY];have aZ:2*L<=(⌈2*L⌉₊:R):=f1 _;have b0:2*L+2<=((c:Z):R):=by dsimp[c];push_cast;linarith
     have b1:=abs_le.mp al;have i:(-((c:Z)):R)<(m:R)+1:=by linarith
     have E:(m:R)<((c:Z):R):=by linarith
     have b2:-(c:Z)< m+1:=by exact_mod_cast i
     have b3:m<(c:Z):=by exact_mod_cast E
     omega
    refine Finset.mem_biUnion.mpr ⟨m,am,?_⟩;dsimp[k];rw[ml];exact⟨a1,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
   have an:(d.card:R)<=5*L:=by
    have ao:d.card=2*c+1:=by dsimp[d];rw[Int.card_Icc];omega
    have ap:(c:R)<=2*L+3:=by
     dsimp[c];push_cast;have i:(⌈2*L⌉₊:R)<2*L+1:=j3 (by positivity)
     linarith
    have b4:(d.card:R)=2*(c:R)+1:=by exact_mod_cast ao
    linarith
   have aq:∀m∈d,((k m).card:R)<=40*L:=by
    intro m K;rw[nY] at K
    have ap:(c:R)<=2*L+3:=by
     dsimp[c];push_cast;have i:(⌈2*L⌉₊:R)<2*L+1:=j3 (by positivity)
     linarith
    have ar:-((c:Z):R)<=(m:R):=by exact_mod_cast K.1
    have as:(m:R)<=((c:Z):R):=by exact_mod_cast K.2
    rw[FT] at ar as
    have au:|x.im+(m:R)|+20<=U^2:=by
     have i:|x.im+(m:R)|<=2*U+2*L+3:=(Gg _ _).trans (by
      rw[nk (by linarith)]
      have b5:|(m:R)|<=2*L+3:=abs_le.mpr ⟨by linarith,by linarith⟩
      linarith)
     have av:20<=U:=by linarith
     nlinarith only[i,a5,av]
    have b6:oi (|x.im+(m:R)|+20)<=2*L:=by
     have y:=n4 (by positivity) au
     rw[mB] at y;push_cast at y;linarith
    have aw:=(yh (x.im+(m:R))).2;have ax:(k m).card=_:=(mT _ (yh (x.im+(m:R))).1).symm;have b7:((k m).card:R)<=16*oi (|x.im+(m:R)|+20):=by rw[ax];exact aw
    linarith
   have ay:(j x).card<=∑m∈d,(k m).card:=(j2 aj).trans jm
   calc
    ((j x).card:R)<=∑m∈d,((k m).card:R):=by exact_mod_cast ay
    _<=∑_m∈d,(40*L):=nd aq
    _=(d.card:R)*(40*L):=by simp
    _<=(5*L)*(40*L):=oW an (by positivity)
    _=200*L^2:=by ring
  have az:e.card<=∑x∈b,(j x).card:=(j2 af).trans jm
  calc
   (e.card:R)<=∑x∈b,((j x).card:R):=by exact_mod_cast az
   _<=∑_x∈b,(200*L^2):=nd ah
   _=(200*L^2)*(b.card:R):=by simp[mul_comm]
 let r:R->R:=fun u=>‖oD ((1/2:C)+(u:C)*I)‖^2
 let v:R->R:=fun u=>
  ‖oD ((l:C)+(u:C)*I)*zc X ((l:C)+(u:C)*I)-1‖^2
 have aA:∀a∈b,(7/32:R)<=9216*L*U^(3-4*σ)*(∫u:R in(a.im-L)..(a.im+L),r u)+1458*L^3*U^(4*(1-σ))*(∫u:R in(a.im-L)..(a.im+L),v u):=by intro a M;obtain⟨aB,aC,aD,aE⟩:=(ml o).mp (H M);exact sK S w aB aC aD aE
 have aF:oM r (oB A B):=by
  intro u aG;obtain⟨aH,_⟩:=aG;have b8:0<u:=by dsimp[A] at aH;linarith
  have P:((1/2:C)+(u:C)*I)≠1:=by intro h;have:=congrArg Complex.im h;simp at this;linarith
  have Q:oN (fun t:R=>(1/2:C)+(t:C)*I):=by fun_prop
  exact(((ke (g:=oD) (f:=fun t:R=>(1/2:C)+(t:C)*I) (nZ P).continuousAt Q.continuousAt).norm).pow 2).continuousWithinAt
 have aI:oM v (oB A B):=by
  refine Continuous.continuousOn (gH (gk (Fa (iQ ?_ ?_) nw)) 2)
  ·refine continuous_iff_continuousAt.mpr fun u=>?_;have P:((l:C)+(u:C)*I)≠1:=by intro h;have:=congrArg Complex.re h;simp[l] at this;linarith
   have Q:oN (fun t:R=>(l:C)+(t:C)*I):=by fun_prop
   exact ke (g:=oD) (f:=fun t:R=>(l:C)+(t:C)*I) (nZ P).continuousAt Q.continuousAt
  ·exact(xG X).continuous.comp (by fun_prop)
 have a2:∀a∈b,A<=a.im-L/\a.im+L<=B:=by intro a M;obtain⟨_,_,i,E⟩:=(ml o).mp (H M);exact⟨by dsimp[A];linarith,by dsimp[B];linarith⟩
 have aJ:=vD T W aF (fun _ _=>mc _) b a2 a0;have aK:=vD T W aI (fun _ _=>mc _) b a2 a0;have aL:(∫u:R in A..B,r u)<=70000*U*L:=sC V;have aM:(∫u:R in A..B,v u)<=5000*L^8:=sI V;have a3:=nd aA;simp only[lo,mm,mM,<-nF] at a3
 have aN:U^(3-4*σ)*U=U^(4*(1-σ)):=by
  calc
   U^(3-4*σ)*U=U^(3-4*σ)*U^(1:R):=by rw[nX]
   _=U^((3-4*σ)+1):=by rw[<-nn G]
   _=U^(4*(1-σ)):=by congr 1;ring
 have aO:9216*L*U^(3-4*σ)*(∑a∈b,∫u:R in(a.im-L)..(a.im+L),r u)<=645120000*U^(4*(1-σ))*L^11:=by
  have aP:L^2<=L^11:=me (by linarith) (by omega)
  calc
   9216*L*U^(3-4*σ)*(∑a∈b,∫u:R in(a.im-L)..(a.im+L),r u)<=9216*L*U^(3-4*σ)*(70000*U*L):=oV (aJ.trans aL) (by positivity)
   _=645120000*(U^(3-4*σ)*U)*L^2:=by ring
   _=645120000*U^(4*(1-σ))*L^2:=by rw[aN]
   _<=645120000*U^(4*(1-σ))*L^11:=oV aP (by positivity)
 have aQ:1458*L^3*U^(4*(1-σ))*(∑a∈b,∫u:R in(a.im-L)..(a.im+L),v u)<=7290000*U^(4*(1-σ))*L^11:=by
  calc
   1458*L^3*U^(4*(1-σ))*(∑a∈b,∫u:R in(a.im-L)..(a.im+L),v u)<=1458*L^3*U^(4*(1-σ))*(5000*L^8):=oV (aK.trans aM) (by positivity)
   _=7290000*U^(4*(1-σ))*L^11:=by ring
 have aR:(b.card:R)<=3000000000*U^(4*(1-σ))*L^11:=by
  have b9:(b.card:R)*(7/32:R)<=652410000*U^(4*(1-σ))*L^11:=by linarith only[a3,aO,aQ]
  linarith
 rw[ac]
 calc
  (e.card:R)<=(200*L^2)*(b.card:R):=ae
  _<=(200*L^2)*(3000000000*U^(4*(1-σ))*L^11):=oV aR (by positivity)
  _=600000000000*U^(4*(1-σ))*L^13:=by ring
  _<=(2^42:R)*U^(4*(1-σ))*L^13:=oW (oW (by norm_num) (nD G.le _)) (by positivity)
lemma sM{σ U:R}(k:5/8<=σ)(p:σ<=1)(l:oj 500<=U):(((oF∩{s:C|σ<=s.re/\U<=|s.im|/\|s.im|<=2*U}).ncard:N):R)<=(2^43:R)*U^(4*(1-σ))*(oi U)^13:=by
 have D:0<U:=oZ (nf 500) l;let a:Set C:=oF∩{s:C|σ<=s.re/\U<=s.im/\s.im<=2*U};let b:Set C:=oF∩{s:C|σ<=s.re/\-2*U<=s.im/\s.im<=-U};let g:Set C:=oF∩{s:C|σ<=s.re/\U<=|s.im|/\|s.im|<=2*U}
 have j:a.Finite:=by
  have q:a⊆(Icc (5/8:R) 1 ×ℂ Icc U (2*U))∩oF:=by
   intro i ⟨c,d,e,f⟩;have r:i.re<1:=by by_contra m;push Not at m;exact n9 m c
   exact⟨⟨⟨nc k d,r.le⟩,⟨e,f⟩⟩,c⟩
  exact((isCompact_Icc.reProdIm jC).inter_riemannZetaZeros_finite).subset q
 have o:conj '' b⊆a:=by
  rintro _ ⟨i,⟨c,d,e,f⟩,rfl⟩;refine⟨?_,?_,?_,?_⟩
  ·rw[gb,FS,c,map_zero]
  ·simpa using d
  ·simp;linarith
  ·simp;linarith
 have t:b.Finite:=by have u:Set.InjOn (fun z:C=>conj z) b:=fun _ _ _ _ h=>star_injective h;exact(j.subset o).of_finite_image u
 have E:b.ncard<=a.ncard:=by
  calc
   b.ncard=(conj '' b).ncard:=(Set.ncard_image_of_injective b star_injective).symm
   _<=a.ncard:=kF o j
 have v:g⊆a∪b:=by
  intro i ⟨c,d,e,f⟩;rcases Fy 0 i.im with w|y
  ·rw[nk w] at e f;exact Or.inl ⟨c,d,e,f⟩
  ·rw[fd y] at e f;exact Or.inr ⟨c,d,by linarith,by linarith⟩
 have A:g.ncard<=2*a.ncard:=by
  calc
   g.ncard<=(a∪b).ncard:=kF v (j.union t)
   _<=a.ncard+b.ncard:=gJ a b
   _<=2*a.ncard:=by omega
 have B:=sL k p l
 calc
  ((g.ncard:N):R)<=2*((a.ncard:N):R):=by exact_mod_cast A
  _<=2*((2^42:R)*U^(4*(1-σ))*(oi U)^13):=oV B ms
  _=(2^43:R)*U^(4*(1-σ))*(oi U)^13:=by ring
lemma sN:∃(J:R)(X:N),0<J/\∀(σ T:R),5/8<=σ->σ<=1->16<=T->(((oF∩{s:C|σ<=s.re/\|s.im|<=T}).ncard:N):R)<=J*T^(4*(1-σ))*(oi T)^X:=by
 let a:R:=oj 500;have l:0<a:=nf 500;let h:Set C:=(Icc (5/8:R) 1 ×ℂ Icc (-a) a)∩oF;have K:h.Finite:=(isCompact_Icc.reProdIm jC).inter_riemannZetaZeros_finite;let b:R:=(h.ncard:R)+1;have Y:0<b:=by dsimp[b];positivity
 refine⟨b+(2^45:R),14,by positivity,fun σ T u a0 ap=>?_⟩
 have L:0<T:=by linarith
 have a1:1<=T:=by linarith
 have aq:(2:R)<=oi T:=by
  have a2:(2:R)^4<=T:=by norm_num;linarith
  have v:=n4 (by positivity) a2
  rw[mB] at v;push_cast at v;linarith[x8]
 have M:1<=T^(4*(1-σ)):=ky a1 (by linarith)
 have P:1<=(oi T)^14:=lQ (by linarith)
 let f:Set C:=oF∩{s:C|σ<=s.re/\|s.im|<=T};by_cases z:T<=a
 ·have A:f⊆h:=by
   intro e ⟨i,q,B⟩;have t:e.re<1:=by by_contra o;push Not at o;exact n9 o i
   have Q:=abs_le.mp (B.trans z);exact⟨⟨⟨nc u q,t.le⟩,Q⟩,i⟩
  have ar:(f.ncard:R)<=b:=by
   have c:f.ncard<=h.ncard:=kF A K;have d:(f.ncard:R)<=(h.ncard:R):=by exact_mod_cast c
   dsimp[b];linarith
  calc
   ((f.ncard:N):R)<=b*1*1:=by linarith
   _<=(b+(2^45:R))*T^(4*(1-σ))*(oi T)^14:=by
    have a3:b<=b+(2^45:R):=by norm_num
    exact n3 (n3 a3 M mD (by positivity)) P mD (by positivity)
 ·push Not at z;let m:N:=⌊T/a⌋₊;have as:1<=m:=la (by exact_mod_cast (jj l).mpr z.le)
  let k:N:=Nat.log 2 m
  let zp:N->Set C:=fun j=>
   oF∩{s:C|σ<=s.re/\a*(2:R)^j<=|s.im|/\|s.im|<=2*(a*(2:R)^j)}
  have a4:∀j:N,(zp j).Finite:=by
   intro j;let g:R:=a*(2:R)^j
   have A:zp j⊆(Icc (5/8:R) 1 ×ℂ Icc (-2*g) (2*g))∩oF:=by
    intro e ⟨i,q,_,d⟩;have t:e.re<1:=by by_contra o;push Not at o;exact n9 o i
    have Q:=abs_le.mp d;exact⟨⟨⟨nc u q,t.le⟩,⟨by linarith,by linarith⟩⟩,i⟩
   exact((isCompact_Icc.reProdIm jC).inter_riemannZetaZeros_finite).subset A
  have a5:f⊆h∪⋃j∈ov (k+1),zp j:=by
   intro e ⟨i,q,B⟩;by_cases D:|e.im|<=a
   ·refine Or.inl ?_;have t:e.re<1:=by by_contra o;push Not at o;exact n9 o i
    exact⟨⟨⟨nc u q,t.le⟩,abs_le.mp D⟩,i⟩
   ·push Not at D;refine Or.inr ?_;let r:N:=⌊|e.im|/a⌋₊;have au:1<=r:=la (by exact_mod_cast (jj l).mpr D.le)
    have a6:r<=m:=Nat.floor_mono (ns B l.le);let j:N:=Nat.log 2 r;have S:j<=k:=Fr a6;have a7:2^j<=r:=j4 2 (by omega)
    have a8:r<2^(j+1):=kY (by norm_num:1<2) r
    have a9:a*(2:R)^j<=|e.im|:=by
     have c:((2^j:N):R)<=(r:R):=by exact_mod_cast a7
     have d:(r:R)<=|e.im|/a:=ma (by positivity)
     rw[ks,jY] at c;exact(F2 l).mp (c.trans d)
    have aa:|e.im|<=2*(a*(2:R)^j):=by
     have c:|e.im|/a<(r:R)+1:=nP _;have d:r+1<=2^(j+1):=a8;have p:(r:R)+1<=((2^(j+1):N):R):=by exact_mod_cast d
     rw[ks,jY,pow_succ] at p;have w:=(div_lt_iff₀' l).mp (oZ c p);linarith
    exact Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨i,q,a9,aa⟩
  have ab:(h∪⋃j∈ov (k+1),zp j).Finite:=K.union ((ov (k+1)).finite_toSet.biUnion fun j _=>a4 j)
  have ac:(⋃j∈ov (k+1),zp j).ncard<=∑j∈ov (k+1),(zp j).ncard:=by
   let E:N:=k+1;change(⋃j∈ov E,zp j).ncard<=∑j∈ov E,(zp j).ncard;induction E with
   |zero=>simp
   |succ n ih=>
    have ad:(⋃j∈ov (n+1),zp j)=(⋃j∈ov n,zp j)∪zp n:=by
     ext x;simp only[Set.mem_iUnion,Set.mem_union,l4];constructor
     ·rintro⟨j,F,y⟩;rcases Nat.lt_succ_iff_lt_or_eq.mp F with w|rfl
      ·exact Or.inl ⟨j,w,y⟩
      ·exact Or.inr y
     ·rintro(⟨j,w,y⟩|ae)
      ·exact⟨j,Nat.lt_succ_of_lt w,y⟩
      ·exact⟨n,Nat.lt_succ_self n,ae⟩
    rw[ad,nz];exact(gJ _ _).trans (gd ih _)
  have af:(f.ncard:R)<=b+∑j∈ov (k+1),((zp j).ncard:R):=by
   have c:f.ncard<=h.ncard+∑j∈ov (k+1),(zp j).ncard:=(kF a5 ab).trans ((gJ _ _).trans (Nat.add_le_add_left ac _));have d:(f.ncard:R)<=(h.ncard:R)+∑j∈ov (k+1),((zp j).ncard:R):=by exact_mod_cast c
   dsimp[b];linarith
  have ag:∀j∈ov (k+1),((zp j).ncard:R)<=(2^43:R)*T^(4*(1-σ))*(oi T)^13:=by
   intro j F;have S:j<=k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp F);let g:R:=a*(2:R)^j
   have G:a<=g:=by
    dsimp[g];have c:(1:R)<=(2:R)^j:=lQ (by norm_num)
    nlinarith only[l,c]
   have U:g<=T:=by
    have c:2^j<=2^k:=F3 (by norm_num) S
    have d:2^k<=m:=j4 2 (by omega)
    have p:((2^j:N):R)<=(m:R):=by exact_mod_cast (nc c d)
    have H:(m:R)<=T/a:=ma (by positivity)
    rw[ks,jY] at p;exact(F2 l).mp (p.trans H)
   have V:0<g:=oZ l G;have ah:=sM u a0 G;have ai:g^(4*(1-σ))<=T^(4*(1-σ)):=m3 V.le U (by linarith)
   have W:1<=g:=nc (it (by norm_num)) G
   have aj:(oi g)^13<=(oi T)^13:=oX (nC W) (n4 V U) 13;exact ah.trans (n3 (oV ai (by norm_num)) aj (lT (nC W) 13) (nl (by norm_num) (nD L.le _)))
  have ak:((k+1:N):R)<=4*oi T:=by
   have al:(2:R)^k<=T:=by
    have c:2^k<=m:=j4 2 (by omega)
    have d:((2^k:N):R)<=(m:R):=by exact_mod_cast c
    have p:(m:R)<=T/a:=ma (by positivity)
    have am:1<=a:=it (by norm_num)
    have H:T/a<=T:=ga L.le am;rw[ks,jY] at d;exact d.trans (p.trans H)
   have v:=n4 (by positivity) al
   rw[mB] at v;have av:(k:R)*(1/2:R)<=(k:R)*oi 2:=oV x8 (n6 k);push_cast;linarith
  have an:(∑j∈ov (k+1),((zp j).ncard:R))<=(2^45:R)*T^(4*(1-σ))*(oi T)^14:=by
   calc
    (∑j∈ov (k+1),((zp j).ncard:R))<=∑_j∈ov (k+1),((2^43:R)*T^(4*(1-σ))*(oi T)^13):=nd ag
    _=((k+1:N):R)*((2^43:R)*T^(4*(1-σ))*(oi T)^13):=by simp
    _<=(4*oi T)*((2^43:R)*T^(4*(1-σ))*(oi T)^13):=oW ak (by positivity)
    _=(2^45:R)*T^(4*(1-σ))*(oi T)^14:=by ring
  have ao:b<=b*T^(4*(1-σ))*(oi T)^14:=by
   calc
    b=b*1*1:=by ring
    _<=b*T^(4*(1-σ))*(oi T)^14:=n3 (oV M Y.le) P mD (by positivity)
  calc
   ((f.ncard:N):R)<=b+∑j∈ov (k+1),((zp j).ncard:R):=af
   _<=b*T^(4*(1-σ))*(oi T)^14+(2^45:R)*T^(4*(1-σ))*(oi T)^14:=nT ao an
   _=(b+(2^45:R))*T^(4*(1-σ))*(oi T)^14:=by ring
end Ee
noncomputable section
open Complex Finset Filter MeasureTheory Metric Real Set
open scoped Classical Topology ComplexConjugate Interval ArithmeticFunction.vonMangoldt Chebyshev BigOperators
namespace Ee
lemma yO(x:R):oJ (fun t:R=>(t:C)) (1:C) x:=(lk (x:C)).comp_ofReal
def z7(f:C->C)(a b c d:R):C:=(∫x:R in a..b,f ((x:C)+(c:C)*I))-(∫x:R in a..b,f ((x:C)+(d:C)*I))+I*(∫y:R in c..d,f ((b:C)+(y:C)*I))-I*(∫y:R in c..d,f ((a:C)+(y:C)*I))
def yb(a b c d:R)(z:C):Prop:=(z.re∈Icc a b/\(z.im=c\/z.im=d))\/(z.im∈Icc c d/\(z.re=a\/z.re=b))
def zr(f:C->C)(a b c d:R):Prop:=oM (fun x:R=>f ((x:C)+(c:C)*I)) (Icc a b)/\oM (fun x:R=>f ((x:C)+(d:C)*I)) (Icc a b)/\oM (fun y:R=>f ((b:C)+(y:C)*I)) (Icc c d)/\oM (fun y:R=>f ((a:C)+(y:C)*I)) (Icc c d)
lemma yu{f:C->C}{S:Set C}{a b c d:R}(e:oM f S)(g:∀z:C,yb a b c d z->z∈S):zr f a b c d:=by
 refine⟨?_,?_,?_,?_⟩
 ·exact e.comp (by fun_prop) fun x h=>g _ (Or.inl ⟨by simpa using h,Or.inl (by simp)⟩)
 ·exact e.comp (by fun_prop) fun x h=>g _ (Or.inl ⟨by simpa using h,Or.inr (by simp)⟩)
 ·exact e.comp (by fun_prop) fun y i=>g _ (Or.inr ⟨by simpa using i,Or.inr (by simp)⟩)
 ·exact e.comp (by fun_prop) fun y i=>g _ (Or.inr ⟨by simpa using i,Or.inl (by simp)⟩)
lemma vJ{f g:C->C}{a b c d:R}(e:zr f a b c d)(h:zr g a b c d):zr (fun z=>f z+g z) a b c d:=⟨e.1.add h.1,e.2.1.add h.2.1,e.2.2.1.add h.2.2.1,e.2.2.2.add h.2.2.2⟩
lemma sO{f g:C->C}{a b c d:R}(e:zr f a b c d)(h:zr g a b c d):zr (fun z=>f z-g z) a b c d:=⟨e.1.sub h.1,e.2.1.sub h.2.1,e.2.2.1.sub h.2.2.1,e.2.2.2.sub h.2.2.2⟩
lemma wz(α:C){f:C->C}{a b c d:R}(e:zr f a b c d):zr (fun z=>α*f z) a b c d:=⟨continuousOn_const.mul e.1,continuousOn_const.mul e.2.1,continuousOn_const.mul e.2.2.1,continuousOn_const.mul e.2.2.2⟩
lemma wA{e:Type*}(l:List e)(F:e->C->C){a b c d:R}(f:∀i∈l,zr (F i) a b c d):zr (fun z=>(l.map (fun i=>F i z)).sum) a b c d:=by
 induction l with
 |nil=>
  simp only[List.map_nil,List.sum_nil];exact⟨m2,m2,m2,m2⟩
 |cons i is ih=>
  simp only[mv,lC];exact vJ (f i md) (ih fun j g=>f j (nQ i g))
lemma xa{f:C->C}{a b c d:R}(l:a<=b)(m:c<=d)(q:oK C f (Icc a b ×ℂ Icc c d)):z7 f a b c d=0:=by
 let e:C:=(a:C)+(c:C)*I;let g:C:=(b:C)+(d:C)*I;have h:e.re=a:=by simp[e]
 have i:g.re=b:=by simp[g]
 have j:e.im=c:=by simp[e]
 have k:g.im=d:=by simp[g]
 have o:[[e.re,g.re]] ×ℂ [[e.im,g.im]]=Icc a b ×ℂ Icc c d:=by rw[h,i,j,k,nE l,nE m]
 have p:=k6 f e g (by rwa[o])
 simpa[z7,h,i,j,k,lX] using p
lemma wB{f g:C->C}{a b c d:R}(l:a<=b)(m:c<=d)(i:∀z:C,yb a b c d z->f z=g z):z7 f a b c d=z7 g a b c d:=by
 have j:oA a b=Icc a b:=nE l;have k:oA c d=Icc c d:=nE m;have o:(∫x:R in a..b,f ((x:C)+(c:C)*I))=∫x:R in a..b,g ((x:C)+(c:C)*I):=nm fun x e=>by rw[j] at e;exact i _ (Or.inl ⟨by simpa using e,Or.inl (by simp)⟩)
 have p:(∫x:R in a..b,f ((x:C)+(d:C)*I))=∫x:R in a..b,g ((x:C)+(d:C)*I):=nm fun x e=>by rw[j] at e;exact i _ (Or.inl ⟨by simpa using e,Or.inr (by simp)⟩)
 have q:(∫y:R in c..d,f ((b:C)+(y:C)*I))=∫y:R in c..d,g ((b:C)+(y:C)*I):=nm fun y h=>by rw[k] at h;exact i _ (Or.inr ⟨by simpa using h,Or.inr (by simp)⟩)
 have r:(∫y:R in c..d,f ((a:C)+(y:C)*I))=∫y:R in c..d,g ((a:C)+(y:C)*I):=nm fun y h=>by rw[k] at h;exact i _ (Or.inr ⟨by simpa using h,Or.inl (by simp)⟩)
 unfold z7;rw[o,p,q,r]
lemma xb{f g:C->C}{a b c d:R}(k:a<=b)(l:c<=d)(e:zr f a b c d)(h:zr g a b c d):z7 (fun z=>f z+g z) a b c d=z7 f a b c d+z7 g a b c d:=by
 have i:oA a b=Icc a b:=nE k;have j:oA c d=Icc c d:=nE l;have m:oI (fun x:R=>f ((x:C)+(c:C)*I)) volume a b:=(by rw[i];exact e.1:oM _ (oA a b)).intervalIntegrable
 have o:oI (fun x:R=>g ((x:C)+(c:C)*I)) volume a b:=(by rw[i];exact h.1:oM _ (oA a b)).intervalIntegrable
 have p:oI (fun x:R=>f ((x:C)+(d:C)*I)) volume a b:=(by rw[i];exact e.2.1:oM _ (oA a b)).intervalIntegrable
 have q:oI (fun x:R=>g ((x:C)+(d:C)*I)) volume a b:=(by rw[i];exact h.2.1:oM _ (oA a b)).intervalIntegrable
 have r:oI (fun y:R=>f ((b:C)+(y:C)*I)) volume c d:=(by rw[j];exact e.2.2.1:oM _ (oA c d)).intervalIntegrable
 have s:oI (fun y:R=>g ((b:C)+(y:C)*I)) volume c d:=(by rw[j];exact h.2.2.1:oM _ (oA c d)).intervalIntegrable
 have t:oI (fun y:R=>f ((a:C)+(y:C)*I)) volume c d:=(by rw[j];exact e.2.2.2:oM _ (oA c d)).intervalIntegrable
 have u:oI (fun y:R=>g ((a:C)+(y:C)*I)) volume c d:=(by rw[j];exact h.2.2.2:oM _ (oA c d)).intervalIntegrable
 unfold z7;rw[nL m o,nL p q,nL r s,nL t u];ring
lemma vK{f g:C->C}{a b c d:R}(e:a<=b)(h:c<=d)(i:zr f a b c d)(j:zr g a b c d):z7 (fun z=>f z-g z) a b c d=z7 f a b c d-z7 g a b c d:=by
 have k:zr (fun z=>-g z) a b c d:=by simpa using wz (-1:C) j
 have l:=xb e h i k
 have m:z7 (fun z=>-g z) a b c d=-z7 g a b c d:=by unfold z7;simp only[jd];ring
 simpa[jQ,m] using l
lemma vL(α:C){f:C->C}(a b c d:R):z7 (fun z=>α*f z) a b c d=α*z7 f a b c d:=by unfold z7;simp only[n0];ring
lemma sP{g:Type*}(l:List g)(F:g->C->C){a b c d:R}(h:a<=b)(k:c<=d)(e:∀i∈l,zr (F i) a b c d):z7 (fun z=>(l.map (fun i=>F i z)).sum) a b c d=(l.map (fun i=>z7 (F i) a b c d)).sum:=by
 induction l with
 |nil=> simp[z7]
 |cons i is ih=>
  simp only[mv,lC];rw[xb h k (e i md) (wA is F fun j f=>e j (nQ i f)),ih fun j f=>e j (nQ i f)]
lemma sQ{F f:C->C}(l:∀z:C,z≠0->oJ F (f z) z)(m:oM f {z:C|z≠0}){a b c d:R}(q:a≠0)(r:b≠0)(s:c≠0)(u:d≠0):z7 f a b c d=0:=by
 have o:∀y:R,y≠0->(∫x:R in a..b,f ((x:C)+(y:C)*I))=F ((b:C)+(y:C)*I)-F ((a:C)+(y:C)*I):=by
  intro y v;have e:∀x:R,((x:C)+(y:C)*I)≠0:=by intro x h;have:=congrArg Complex.im h;simp at this;exact v this
  have i:∀x∈oA a b,oJ (fun t:R=>F ((t:C)+(y:C)*I)) (f ((x:C)+(y:C)*I)) x:=by intro x _;have j:oJ (fun w:C=>w+(y:C)*I) (1:C) (x:C):=(lk (x:C)).add_const ((y:C)*I);have g:oJ (fun w:C=>F (w+(y:C)*I)) (f ((x:C)+(y:C)*I)*1) (x:C):=(l _ (e x)).comp (x:C) j;rw[mul_one] at g;exact g.comp_ofReal
  have k:oI (fun x:R=>f ((x:C)+(y:C)*I)) volume a b:=(m.comp (by fun_prop) fun x _=>e x).intervalIntegrable
  exact nv i k
 have p:∀x:R,x≠0->I*(∫y:R in c..d,f ((x:C)+(y:C)*I))=F ((x:C)+(d:C)*I)-F ((x:C)+(c:C)*I):=by
  intro x A;have e:∀y:R,((x:C)+(y:C)*I)≠0:=by intro y h;have:=congrArg Complex.re h;simp at this;exact A this
  have i:∀y∈oA c d,oJ (fun t:R=>F ((x:C)+(t:C)*I)) (I*f ((x:C)+(y:C)*I)) y:=by
   intro y _
   have j:oJ (fun w:C=>(x:C)+w*I) I (y:C):=by
    convert((lk (y:C)).mul_const I).const_add (x:C) using 1<;>try rfl
    ring
   have g:oJ (fun w:C=>F ((x:C)+w*I)) (f ((x:C)+(y:C)*I)*I) (y:C):=(l _ (e y)).comp (y:C) j;rw[mul_comm] at g;exact g.comp_ofReal
  have k:oI (fun y:R=>I*f ((x:C)+(y:C)*I)) volume c d:=(continuousOn_const.mul (m.comp (by fun_prop) fun y _=>e y)).intervalIntegrable
  rw[<-n0];exact nv i k
 unfold z7;rw[o c s,o d u,p b r,p a q];ring
lemma vM{a b c d:R}(B:a<0)(p:0<b)(l:c<0)(m:0<d):z7 (fun z:C=>(1:C)/z) a b c d=2*(ol:C)*I:=by
 have o:∀y:R,y≠0->(∫x:R in a..b,(1:C)/((x:C)+(y:C)*I))=os ((b:C)+(y:C)*I)-os ((a:C)+(y:C)*I):=by
  intro y q;have e:∀x:R,((x:C)+(y:C)*I)∈Complex.slitPlane:=by intro x;rw[ic];right;simpa using q
  have f:∀x:R,((x:C)+(y:C)*I)≠0:=fun x=>gV (e x)
  have g:∀x∈oA a b,oJ (fun t:R=>os ((t:C)+(y:C)*I)) ((1:C)/((x:C)+(y:C)*I)) x:=by intro x _;have i:oJ (fun t:R=>(t:C)+(y:C)*I) (1:C) x:=(yO x).add_const ((y:C)*I);exact i.clog_real (e x)
  have j:oI (fun x:R=>(1:C)/((x:C)+(y:C)*I)) volume a b:=(ka nw (by fun_prop) f).intervalIntegrable a b
  exact nv g j
 have r:I*(∫y:R in c..d,(1:C)/((b:C)+(y:C)*I))=os ((b:C)+(d:C)*I)-os ((b:C)+(c:C)*I):=by
  have e:∀y:R,((b:C)+(y:C)*I)∈Complex.slitPlane:=by intro y;rw[ic];left;simpa using p
  have f:∀y:R,((b:C)+(y:C)*I)≠0:=fun y=>gV (e y)
  have g:∀y∈oA c d,oJ (fun t:R=>os ((b:C)+(t:C)*I)) (I*((1:C)/((b:C)+(y:C)*I))) y:=by
   intro y _
   have i:oJ (fun t:R=>(b:C)+(t:C)*I) I y:=by
    convert((yO y).mul_const I).const_add (b:C) using 1<;>try rfl
    ring
   convert i.clog_real (e y) using 1<;>try rfl
   ring
  have j:oI (fun y:R=>I*((1:C)/((b:C)+(y:C)*I))) volume c d:=(continuous_const.mul (ka nw (by fun_prop) f)).intervalIntegrable c d
  rw[<-n0];exact nv g j
 have s:I*(∫y:R in c..d,(1:C)/((a:C)+(y:C)*I))=os (-((a:C)+(d:C)*I))-os (-((a:C)+(c:C)*I)):=by
  have e:∀y:R,(-((a:C)+(y:C)*I))∈Complex.slitPlane:=by intro y;rw[ic];left;simp;linarith
  have f:∀y:R,((a:C)+(y:C)*I)≠0:=by intro y h;have:=congrArg Complex.re h;simp at this;linarith
  have g:∀y∈oA c d,oJ (fun t:R=>os (-((a:C)+(t:C)*I))) (I*((1:C)/((a:C)+(y:C)*I))) y:=by
   intro y _
   have i:oJ (fun t:R=>-((a:C)+(t:C)*I)) (-I) y:=by
    convert(((yO y).mul_const I).const_add (a:C)).fun_neg using 1<;>try rfl
    ring
   convert i.clog_real (e y) using 1<;>try rfl
   have k:=f y;field_simp[k]
  have j:oI (fun y:R=>I*((1:C)/((a:C)+(y:C)*I))) volume c d:=(continuous_const.mul (ka nw (by fun_prop) f)).intervalIntegrable c d
  rw[<-n0];exact nv g j
 have u:∀z:C,0<z.im->os z-os (-z)=(ol:C)*I:=by intro z k;rw[os,os,lB,Complex.arg_neg_eq_arg_sub_pi_of_im_pos k];push_cast;ring
 have v:∀z:C,z.im<0->os z-os (-z)=-(ol:C)*I:=by intro z k;rw[os,os,lB,Complex.arg_neg_eq_arg_add_pi_of_im_neg k];push_cast;ring
 unfold z7;dsimp only;rw[o c l.ne,o d m.ne',r,s];have w:=u ((a:C)+(d:C)*I) (by simpa using m)
 have A:=v ((a:C)+(c:C)*I) (by simpa using l)
 linear_combination w-A
lemma sR{a b c d:R}{w:C}(e:w∈Ioo a b ×ℂ Ioo c d):z7 (fun z:C=>(1:C)/(z-w)) a b c d=2*(ol:C)*I:=by
 obtain⟨⟨k,l⟩,⟨m,o⟩⟩:=e
 have f:(∫x:R in a..b,(1:C)/(((x:C)+(c:C)*I)-w))=∫x:R in(a-w.re)..(b-w.re),(1:C)/((x:C)+((c-w.im:R):C)*I):=by rw[<-l6 (fun u:R=>(1:C)/((u:C)+((c-w.im:R):C)*I)) w.re];refine nm fun x _=>?_;congr 1;apply kP<;>simp
 have g:(∫x:R in a..b,(1:C)/(((x:C)+(d:C)*I)-w))=∫x:R in(a-w.re)..(b-w.re),(1:C)/((x:C)+((d-w.im:R):C)*I):=by rw[<-l6 (fun u:R=>(1:C)/((u:C)+((d-w.im:R):C)*I)) w.re];refine nm fun x _=>?_;congr 1;apply kP<;>simp
 have h:(∫y:R in c..d,(1:C)/(((b:C)+(y:C)*I)-w))=∫y:R in(c-w.im)..(d-w.im),(1:C)/(((b-w.re:R):C)+(y:C)*I):=by rw[<-l6 (fun v:R=>(1:C)/(((b-w.re:R):C)+(v:C)*I)) w.im];refine nm fun y _=>?_;congr 1;apply kP<;>simp
 have i:(∫y:R in c..d,(1:C)/(((a:C)+(y:C)*I)-w))=∫y:R in(c-w.im)..(d-w.im),(1:C)/(((a-w.re:R):C)+(y:C)*I):=by rw[<-l6 (fun v:R=>(1:C)/(((a-w.re:R):C)+(v:C)*I)) w.im];refine nm fun y _=>?_;congr 1;apply kP<;>simp
 have j:z7 (fun z:C=>(1:C)/(z-w)) a b c d=z7 (fun z:C=>(1:C)/z) (a-w.re) (b-w.re) (c-w.im) (d-w.im):=by unfold z7;rw[f,g,h,i]
 rw[j];exact vM (by linarith) (by linarith) (by linarith) (by linarith)
lemma vN{g:C->C}(p:oL C g){a b c d:R}(h:a<=b)(i:c<=d){w:C}(f:¬yb a b c d w):z7 (fun z:C=>g z/(z-w)) a b c d=if w∈Ioo a b ×ℂ Ioo c d then 2*(ol:C)*I*g w else 0:=by
 split_ifs with q
 ·have r:oL C (dslope g w):=by
   rw[<-lA];exact(m8 kM).mpr p.differentiableOn
  have j:∀z:C,yb a b c d z->z≠w:=by intro z e s;subst s;exact f e
  have t:z7 (fun z:C=>g z/(z-w)) a b c d=z7 (fun z:C=>dslope g w z+g w*((1:C)/(z-w))) a b c d:=by refine wB h i fun z e=>?_;have u:z-w≠0:=sub_ne_zero.mpr (j z e);rw[jo g (j z e),kg];field_simp[u];ring
  have v:zr (dslope g w) a b c d:=yu (S:=Set.univ) r.continuous.continuousOn fun _ _=>Set.mem_univ _
  have y:zr (fun z:C=>g w*((1:C)/(z-w))) a b c d:=by refine wz (g w) ?_;refine yu (S:={z:C|z≠w}) ?_ j;exact continuousOn_const.div (continuousOn_id.sub m2) fun z e=>sub_ne_zero.mpr e
  rw[t,xb h i v y,xa h i r.differentiableOn,zero_add,vL,sR q];ring
 ·have A:w∉Icc a b ×ℂ Icc c d:=by
   intro B;obtain⟨⟨k,l⟩,⟨m,o⟩⟩:=B;rcases jW k with D |E
   ·exact f (Or.inr ⟨⟨m,o⟩,Or.inl D.symm⟩)
   rcases jW l with F|G
   ·exact f (Or.inr ⟨⟨m,o⟩,Or.inr F⟩)
   rcases jW m with H|J
   ·exact f (Or.inl ⟨⟨k,l⟩,Or.inl H.symm⟩)
   rcases jW o with K|L
   ·exact f (Or.inl ⟨⟨k,l⟩,Or.inr K⟩)
   exact q ⟨⟨E,G⟩,⟨J,L⟩⟩
  have M:oK C (fun z:C=>g z/(z-w)) (Icc a b ×ℂ Icc c d):=by refine p.differentiableOn.div (differentiableOn_id.sub (mL w)) ?_;intro z e P;exact A ((sub_eq_zero.mp P) ▸ e)
  exact xa h i M
lemma sS{f:C->C}{a b:R}{M:N}(q:1<=M)(t:N->R)(c:∀k<M,t k<=t (k+1))(d:oM (fun y:R=>f ((b:C)+(y:C)*I)) (Icc (t 0) (t M)))(e:oM (fun y:R=>f ((a:C)+(y:C)*I)) (Icc (t 0) (t M))):(∑k∈ov M,z7 f a b (t k) (t (k+1)))=z7 f a b (t 0) (t M):=by
 have g:∀j k:N,j<=k->k<=M->t j<=t k:=by
  intro j k s E;obtain⟨m,rfl⟩:=kf s;induction m with
  |zero=>exact nM
  |succ m ih=> exact(ih (hI j m) (by omega)).trans (c (j+m) (by omega))
 suffices u:∀m:N,1<=m->m<=M->(∑k∈ov m,z7 f a b (t k) (t (k+1)))=z7 f a b (t 0) (t m) from u M q nM;intro m v F;obtain⟨r,rfl⟩:=kf v;induction r with
 |zero=>simp
 |succ r ih=>
  have w:1<=1+r:=by omega
  rw[show 1+(r+1)=(1+r)+1 by omega,nz,ih w (by omega)]
  set K:=1+r;have h:t 0<=t K:=g 0 K (G2 K) (by omega)
  have i:t K<=t (K+1):=c K (by omega)
  have l:t (K+1)<=t M:=g (K+1) M (by omega) nM
  have o:oA (t 0) (t K)⊆Icc (t 0) (t M):=by rw[nE h];exact Icc_subset_Icc_right (i.trans l)
  have p:oA (t K) (t (K+1))⊆Icc (t 0) (t M):=by rw[nE i];exact Icc_subset_Icc h l
  have z:oI (fun y:R=>f ((b:C)+(y:C)*I)) volume (t 0) (t K):=(d.mono o).intervalIntegrable;have A:oI (fun y:R=>f ((b:C)+(y:C)*I)) volume (t K) (t (K+1)):=(d.mono p).intervalIntegrable;have B:oI (fun y:R=>f ((a:C)+(y:C)*I)) volume (t 0) (t K):=(e.mono o).intervalIntegrable;have D:oI (fun y:R=>f ((a:C)+(y:C)*I)) volume (t K) (t (K+1)):=(e.mono p).intervalIntegrable;unfold z7;rw[<-nr z A,<-nr B D];ring
def y7(a:R)(s:C):C:=dslope (fun z:C=>oq ((a:C)*z)) 0 s/(a:C)
lemma sT(a:R):oL C (y7 a):=by
 have b:oL C (fun z:C=>oq ((a:C)*z)):=(differentiable_id.const_mul (a:C)).cexp
 have c:oL C (dslope (fun z:C=>oq ((a:C)*z)) 0):=by rw[<-lA];exact(m8 kM).mpr b.differentiableOn
 exact c.div_const (a:C)
lemma xH{a:R}{s:C}(b:s≠0):y7 a s=(oq ((a:C)*s)-1)/((a:C)*s):=by unfold y7;rw[jo _ b,kg,sub_zero,mul_zero,kz,Gc,mul_comm s (a:C)]
lemma sU{a:R}(d:a≠0)(s:C):y7 a s=∫t:R in(0:R)..1,oq (((a*t:R):C)*s):=by
 have b:(a:C)≠0:=Complex.ofReal_ne_zero.mpr d;rcases j7 s 0 with rfl|c
 ·simp only[mul_zero,kz,m9,sub_zero,one_smul];unfold y7;rw[dslope_same];have e:oJ (fun z:C=>oq ((a:C)*z)) (a:C) 0:=by simpa using((lk (0:C)).const_mul (a:C)).cexp
  rw[e.deriv,Gf b]
 ·rw[xH c];have f:(a:C)*s≠0:=je b c
  have g:∀t∈oA (0:R) 1,oJ (fun u:R=>oq ((u:C)*((a:C)*s))/((a:C)*s)) (oq (((a*t:R):C)*s)) t:=by
   intro t _
   have h:oJ (fun u:R=>(u:C)*((a:C)*s)) ((a:C)*s) t:=by
    convert(yO t).mul_const ((a:C)*s) using 1<;>try rfl
    ring
   have i:=h.cexp.div_const ((a:C)*s);convert i using 1<;>try rfl
   have j:((a*t:R):C)*s=(t:C)*((a:C)*s):=by push_cast;ring
   rw[j,j9 _ f]
  have k:oI (fun t:R=>oq (((a*t:R):C)*s)) volume 0 1:=(by fun_prop:oN _).intervalIntegrable 0 1
  rw[nv g k];simp[Go]
lemma sV{a:R}(c:0<a)(s:C):‖y7 a s‖<=oj (a*|s.re|):=by
 rw[sU c.ne']
 have d:∀t∈Set.uIoc (0:R) 1,‖oq (((a*t:R):C)*s)‖<=oj (a*|s.re|):=by
  intro t b;rw[mK mD] at b;rw[mJ];refine Real.exp_le_exp.mpr ?_;have e:((((a*t:R):C)*s)).re=(a*t)*s.re:=by simp
  rw[e]
  calc
   (a*t)*s.re<=|(a*t)*s.re|:=mq _
   _=(a*t)*|s.re|:=by rw[jl,nk (by nlinarith[b.1])]
   _<=(a*1)*|s.re|:=oW (by nlinarith[b.2]) (mi _)
   _=a*|s.re|:=by ring
 simpa using n8 d
lemma vO:oj (1/2:R)<=2:=by
 have a:(oj (1/2:R))^2<=(2:R)^2:=by rw[sq,<-mA];norm_num;linarith[lG]
 nlinarith[nf (1/2:R)]
lemma sW{a:R}(b:0<a)(c:a<=1/4){s:C}(d:|s.re|<=2):‖y7 a s‖<=2:=by
 calc
  ‖y7 a s‖<=oj (a*|s.re|):=sV b s
  _<=oj (1/2:R):=Real.exp_le_exp.mpr (by nlinarith[mi s.re])
  _<=2:=vO
lemma sX{a:R}(b:0<a)(g:a<=1/4){s:C}(i:|s.re|<=2)(c:s.im≠0):‖y7 a s‖<=4/(a*|s.im|):=by
 have d:s≠0:=fun h=>c (by simp[h])
 have j:0< |s.im|:=abs_pos.mpr c;rw[xH d,mW,nh,n5,nN b.le]
 have e:‖oq ((a:C)*s)-1‖<=4:=by
  calc
   ‖oq ((a:C)*s)-1‖<=‖oq ((a:C)*s)‖+‖(1:C)‖:=lJ _ _
   _=oj (a*s.re)+1:=by simp[mJ]
   _<=oj (1/2:R)+1:=by gcongr;have:s.re<=|s.re|:=mq s.re;nlinarith
   _<=2+1:=by linarith[vO]
   _<=4:=by norm_num
 have f:a*|s.im|<=a*‖s‖:=oV (nx s) b.le;exact mV (by norm_num) e (by positivity) f
def z0(U a:R)(s:C):C:=oq ((U:C)*s)*(y7 a s)^4
lemma yB(U a:R):oL C (z0 U a):=((differentiable_id.const_mul (U:C)).cexp).mul ((sT a).pow 4)
lemma sY{U a:R}(b:0<a):oj U<=(z0 U a 1).re/\(z0 U a 1).im=0:=by
 have c:y7 a 1=(((oj a-1)/a:R):C):=by rw[xH G0,mul_one,<-gz];push_cast;rfl
 have d:1<=(oj a-1)/a:=by rw[jj b];linarith[nB a]
 have e:z0 U a 1=((oj U*((oj a-1)/a)^4:R):C):=by unfold z0;rw[mul_one,c,<-gz];push_cast;rfl
 rw[e,lU,FA];refine⟨?_,rfl⟩;have f:(1:R)<=((oj a-1)/a)^4:=lQ d;nlinarith[nf U]
lemma xI(U:R){a:R}(b:0<a)(c:a<=1/4){s:C}(d:|s.re|<=2):‖z0 U a s‖<=16*oj (U*s.re):=by
 unfold z0;rw[nh,mJ,kl];have e:(((U:C)*s)).re=U*s.re:=by simp
 rw[e];have f:=oX (oY _) (sW b c d) 4;nlinarith[nf (U*s.re),show(2:R)^4=16 by norm_num]
lemma yP(U:R){a:R}(c:0<a)(d:a<=1/4){s:C}(e:|s.re|<=2)(f:s.im≠0):‖z0 U a s‖<=256*oj (U*s.re)/(a^4*|s.im|^4):=by
 unfold z0;rw[nh,mJ,kl];have g:(((U:C)*s)).re=U*s.re:=by simp
 rw[g];have b:=oX (oY _) (sX c d e f) 4;have h:(4/(a*|s.im|))^4=256/(a^4*|s.im|^4):=by ring
 rw[h] at b
 calc
  oj (U*s.re)*‖y7 a s‖^4<=oj (U*s.re)*(256/(a^4*|s.im|^4)):=oV b (nf _).le
  _=256*oj (U*s.re)/(a^4*|s.im|^4):=by ring
def yi:C->C:=dslope oq 0
def zV:C->C:=dslope yi 0
def zW:C->C:=dslope zV 0
def xc:C->C:=dslope zW 0
lemma sZ:oL C yi:=by rw[<-lA];exact(m8 kM).mpr Complex.differentiable_exp.differentiableOn
lemma vP:oL C zV:=by rw[<-lA];exact(m8 kM).mpr sZ.differentiableOn
lemma vQ:oL C zW:=by rw[<-lA];exact(m8 kM).mpr vP.differentiableOn
lemma r0:oL C xc:=by rw[<-lA];exact(m8 kM).mpr vQ.differentiableOn
lemma vR(w:C):oq w-(1+w+w^2/2+w^3/6)=w^4*∫t:R in(0:R)..1,(((1-t)^3/6:R):C)*oq ((t:C)*w):=by
 let P:R->C:=fun t=>
  (1+((1-t:R):C)*w+(((1-t:R):C)*w)^2/2+(((1-t:R):C)*w)^3/6)*oq ((t:C)*w)
 have c:∀t∈oA (0:R) 1,oJ P (w^4*((((1-t)^3/6:R):C)*oq ((t:C)*w))) t:=by
  intro t _
  have d:oJ (fun s:R=>((1-s:R):C)) (-1:C) t:=by
   have a:oJ (fun s:R=>(1:C)-(s:C)) (-(1:C)) t:=(yO t).const_sub (1:C);convert a using 1<;>try rfl
   ext s;push_cast;ring
  have b:oJ (fun s:R=>((1-s:R):C)*w) (-w) t:=by
   convert d.mul_const w using 1<;>try rfl
   ring
  have e:oJ (fun s:R=>1+((1-s:R):C)*w+(((1-s:R):C)*w)^2/2+(((1-s:R):C)*w)^3/6) (-w+(2*(((1-t:R):C)*w)^1*(-w))/2+(3*(((1-t:R):C)*w)^2*(-w))/6) t:=(((b.const_add 1).add ((b.pow 2).div_const 2)).add ((b.pow 3).div_const 6))
  have f:oJ (fun s:R=>oq ((s:C)*w)) (oq ((t:C)*w)*w) t:=by
   have a:oJ (fun s:R=>(s:C)*w) w t:=by
    convert(yO t).mul_const w using 1<;>try rfl
    ring
   exact a.cexp
  have g:=e.mul f;convert g using 1<;>try rfl
  push_cast;ring
 have h:oI (fun t:R=>w^4*((((1-t)^3/6:R):C)*oq ((t:C)*w))) volume 0 1:=(by fun_prop:oN _).intervalIntegrable 0 1
 rw[<-n0,nv c h];dsimp[P];simp
lemma r1(w:C):w^4*xc w=oq w-(1+w+w^2/2+w^3/6):=by
 have u:yi 0=1:=by simp[yi,dslope_same]
 have v:∀z:C,z*yi z=oq z-1:=by
  intro z;rcases j7 z 0 with rfl|b
  ·simp
  ·rw[yi,jo _ b,kg,sub_zero,kz,lb _ b]
 have l:∀z:C,z^2*zV z=oq z-1-z:=by
  intro z;rcases j7 z 0 with rfl|b
  ·simp
  ·rw[zV,jo _ b,kg,sub_zero,u]
   calc
    z^2*((yi z-1)/z)=z*(z*((yi z-1)/z)):=by ring
    _=z*(yi z-1):=by rw[lb _ b]
    _=z*yi z-z:=by ring
    _=oq z-1-z:=by rw[v]
 have m:∀z:C,‖z‖<=1->‖∫t:R in(0:R)..1,(((1-t)^3/6:R):C)*oq ((t:C)*z)‖<=3:=by
  intro z b
  have y:∀t∈Set.uIoc (0:R) 1,‖(((1-t)^3/6:R):C)*oq ((t:C)*z)‖<=3:=by
   intro t c;rw[mK mD] at c;have A:0<=(1-t)^3/6:=mZ (lT (by linarith[c.2]) 3) (by norm_num)
   have H:(1-t)^3/6<=1:=by
    have hp:(1-t)^3<=(1:R)^3:=oX (by linarith[c.2]) (by linarith[c.1]) 3
    linarith
   rw[nh,n5,nb,nk A,mJ]
   have B:(((t:C)*z)).re<=1:=by
    calc
     (((t:C)*z)).re<=‖(t:C)*z‖:=ji _
     _=|t| *‖z‖:=by rw[nh,n5,nb]
     _<=1*1:=n3 (by rw[nk c.1.le];exact c.2) b (oY _) mD
     _=1:=one_mul 1
   have J:oj (((t:C)*z)).re<=3:=(Real.exp_le_exp.mpr B).trans Real.exp_one_lt_three.le;nlinarith[nf (((t:C)*z)).re]
  simpa using n8 y
 let a:N->C:=fun n=>((1/((n:R)+1):R):C);have o:∀n:N,a n≠0:=by intro n;dsimp[a];exact Complex.ofReal_ne_zero.mpr (by positivity)
 have d:∀n:N,‖a n‖<=1:=by
  intro n;dsimp[a];rw[n5,nN (by positivity)]
  exact div_le_one_of_le₀ (by linarith) (by positivity)
 have e:Tendsto a atTop (𝓝 (0:C)):=by have p:=(Complex.continuous_ofReal.tendsto 0).comp k9;rw[kn] at p;exact p.congr fun n=>rfl
 have q:Tendsto (fun n:N=>‖a n‖) atTop (𝓝 0):=by simpa using e.norm
 have D:zV 0=1/2:=by
  have f:Tendsto (fun n:N=>zV (a n)) atTop (𝓝 (zV 0)):=(vP.continuous.tendsto 0).comp e
  have g:Tendsto (fun n:N=>zV (a n)) atTop (𝓝 (1/2:C)):=by
   rw[lN];refine squeeze_zero (fun _=>oY _) (fun n=>?_) (by simpa using q.const_mul (4:R))
   have b:=o n
   have h:zV (a n)-1/2=a n*(1/6+a n*∫t:R in(0:R)..1,(((1-t)^3/6:R):C)*oq ((t:C)*a n)):=by
    have i:=l (a n);have j:=vR (a n);have k:(a n)^2*(zV (a n)-1/2)=(a n)^2*(a n*(1/6+a n*∫t:R in(0:R)..1,(((1-t)^3/6:R):C)*oq ((t:C)*a n))):=by linear_combination i+j
    exact gK (mR 2 b) k
   rw[h,nh]
   have E:‖(1/6:C)+a n*∫t:R in(0:R)..1,(((1-t)^3/6:R):C)*oq ((t:C)*a n)‖<=4:=by
    calc
     ‖(1/6:C)+a n*_‖<=‖(1/6:C)‖+‖a n‖*‖∫t:R in(0:R)..1,_‖:=by rw[<-nh];exact mr _ _
     _<=1+1*3:=by
      have F:‖(1/6:C)‖<=1:=by norm_num
      exact nT F (n3 (d n) (m _ (d n)) (oY _) mD)
     _=4:=by norm_num
   linarith[oV E (oY (a n))]
  exact ie f g
 have r:∀z:C,z^3*zW z=oq z-1-z-z^2/2:=by
  intro z;rcases j7 z 0 with rfl|b
  ·simp
  ·rw[zW,jo _ b,kg,sub_zero,D]
   calc
    z^3*((zV z-1/2)/z)=z^2*(z*((zV z-1/2)/z)):=by ring
    _=z^2*(zV z-1/2):=by rw[lb _ b]
    _=z^2*zV z-z^2/2:=by ring
    _=oq z-1-z-z^2/2:=by rw[l]
 have G:zW 0=1/6:=by
  have f:Tendsto (fun n:N=>zW (a n)) atTop (𝓝 (zW 0)):=(vQ.continuous.tendsto 0).comp e
  have g:Tendsto (fun n:N=>zW (a n)) atTop (𝓝 (1/6:C)):=by
   rw[lN];refine squeeze_zero (fun _=>oY _) (fun n=>?_) (by simpa using q.const_mul (3:R))
   have b:=o n
   have h:zW (a n)-1/6=a n*∫t:R in(0:R)..1,(((1-t)^3/6:R):C)*oq ((t:C)*a n):=by
    have i:=r (a n);have j:=vR (a n);have k:(a n)^3*(zW (a n)-1/6)=(a n)^3*(a n*∫t:R in(0:R)..1,(((1-t)^3/6:R):C)*oq ((t:C)*a n)):=by linear_combination i+j
    exact gK (mR 3 b) k
   rw[h,nh];linarith[oV (m _ (d n)) (oY (a n))]
  exact ie f g
 rcases j7 w 0 with rfl|s
 ·simp
 ·rw[xc,jo _ s,kg,sub_zero,G]
  calc
   w^4*((zW w-1/6)/w)=w^3*(w*((zW w-1/6)/w)):=by ring
   _=w^3*(zW w-1/6):=by rw[lb _ s]
   _=w^3*zW w-w^3/6:=by ring
   _=oq w-(1+w+w^2/2+w^3/6):=by rw[r];ring
lemma xd{c:R}(J:0<c)(a:R):Tendsto (fun b:R=>
 ∫t:R in(-b)..b,oq ((a:C)*((c:C)+(t:C)*I))/((c:C)+(t:C)*I)^4)
 atTop (𝓝 (((2*ol*(max a 0^3/6):R):C))):=by
 let f:C->C:=fun z=>oq ((a:C)*z)/z^4
 have K:Tendsto (fun b:R=>b^(-3:R)) atTop (𝓝 0):=jg (by norm_num:(0:R)<3)
 rcases le_or_gt a 0 with m|m
 ·rw[nK m];simp only[ne_eq,OfNat.ofNat_ne_zero,f3,Fb,FG,mul_zero,kn];rw[lN];refine squeeze_zero' (nt fun _=>oY _) ?_ (by simpa only[mul_zero] using K.const_mul (4:R))
  filter_upwards[n7 (c+1)] with b V;have d:0<b:=by linarith
  have v:c<=b:=by linarith
  have o:-b<=b:=by linarith
  have W:oK C f (Icc c b ×ℂ Icc (-b) b):=by
   refine((differentiable_id.const_mul (a:C)).cexp.differentiableOn).div (differentiableOn_id.pow 4) fun z e=>mR 4 ?_;intro A;have j:z.re=0:=by simp[A]
   linarith[e.1.1,j]
  have L:=xa v o W;unfold z7 at L
  have X:∫t:R in(-b)..b,f ((c:C)+(t:C)*I)=(-I)*((∫x:R in c..b,f ((x:C)+((-b:R):C)*I))-(∫x:R in c..b,f ((x:C)+(b:C)*I))+I*(∫y:R in(-b)..b,f ((b:C)+(y:C)*I))):=by
   have q:I*∫y:R in(-b)..b,f ((c:C)+(y:C)*I)=(∫x:R in c..b,f ((x:C)+((-b:R):C)*I))-(∫x:R in c..b,f ((x:C)+(b:C)*I))+I*(∫y:R in(-b)..b,f ((b:C)+(y:C)*I)):=by linear_combination-L
   calc
    ∫t:R in(-b)..b,f ((c:C)+(t:C)*I)=(-I)*(I*∫y:R in(-b)..b,f ((c:C)+(y:C)*I)):=by rw[<-mul_assoc];simp
    _=_:=by rw[q]
  have B:∀z:C,0<=z.re->b<=‖z‖->‖f z‖<=1/b^4:=by
   intro z Y a0;dsimp[f];rw[mW,mJ,kl];have j:(((a:C)*z)).re=a*z.re:=by simp
   have k:oj (((a:C)*z)).re<=1:=by rw[j];exact Real.exp_le_one_iff.mpr (k7 m Y)
   have a1:b^4<=‖z‖^4:=oX d.le a0 4;exact mV mD k (by positivity) a1
  have D:‖∫x:R in c..b,f ((x:C)+((-b:R):C)*I)‖<=b^(-3:R):=by
   have g:∀x∈Set.uIoc c b,‖f ((x:C)+((-b:R):C)*I)‖<=1/b^4:=by
    intro x i;rw[mK v] at i;refine B _ (by simp;linarith[i.1]) ?_
    calc
     b=|(-b)|:=by rw[kH,nV d]
     _=|(((x:C)+((-b:R):C)*I)).im|:=by simp
     _<=‖(x:C)+((-b:R):C)*I‖:=nx _
   calc
    ‖∫x:R in c..b,f ((x:C)+((-b:R):C)*I)‖<=(1/b^4)*|b-c|:=n8 g
    _<=(1/b^4)*b:=by
     rw[nk (by linarith)]
     exact oV (by linarith) (by positivity)
    _=b^(-3:R):=by
     rw[m5 d.le,show(3:R)=((3:N):R) by norm_num,ni]
     field_simp[d.ne']
  have E:‖∫x:R in c..b,f ((x:C)+(b:C)*I)‖<=b^(-3:R):=by
   have g:∀x∈Set.uIoc c b,‖f ((x:C)+(b:C)*I)‖<=1/b^4:=by
    intro x i;rw[mK v] at i;refine B _ (by simp;linarith[i.1]) ?_
    calc
     b=|b|:=(nV d).symm
     _=|(((x:C)+(b:C)*I)).im|:=by simp
     _<=‖(x:C)+(b:C)*I‖:=nx _
   calc
    ‖∫x:R in c..b,f ((x:C)+(b:C)*I)‖<=(1/b^4)*|b-c|:=n8 g
    _<=(1/b^4)*b:=by
     rw[nk (by linarith)]
     exact oV (by linarith) (by positivity)
    _=b^(-3:R):=by
     rw[m5 d.le,show(3:R)=((3:N):R) by norm_num,ni]
     field_simp[d.ne']
  have a2:‖∫y:R in(-b)..b,f ((b:C)+(y:C)*I)‖<=2*b^(-3:R):=by
   have g:∀y∈Set.uIoc (-b) b,‖f ((b:C)+(y:C)*I)‖<=1/b^4:=by
    intro y _;refine B _ (by simp[d.le]) ?_
    calc
     b=|b|:=(nV d).symm
     _=|(((b:C)+(y:C)*I)).re|:=by simp
     _<=‖(b:C)+(y:C)*I‖:=nq _
   calc
    ‖∫y:R in(-b)..b,f ((b:C)+(y:C)*I)‖<=(1/b^4)*|b-(-b)|:=n8 g
    _=(1/b^4)*(2*b):=by rw[show b-(-b)=2*b by ring,nV (by positivity)]
    _=2*b^(-3:R):=by
     rw[m5 d.le,show(3:R)=((3:N):R) by norm_num,ni]
     field_simp[d.ne']
  rw[sub_zero];have a3:(∫t:R in(-b)..b,oq ((a:C)*((c:C)+(t:C)*I))/((c:C)+(t:C)*I)^4)=(-I)*((∫x:R in c..b,f ((x:C)+((-b:R):C)*I))-(∫x:R in c..b,f ((x:C)+(b:C)*I))+I*(∫y:R in(-b)..b,f ((b:C)+(y:C)*I))):=X;rw[a3,nh,lB,lR,one_mul]
  have a4:‖(∫x:R in c..b,f ((x:C)+((-b:R):C)*I))-(∫x:R in c..b,f ((x:C)+(b:C)*I))+I*(∫y:R in(-b)..b,f ((b:C)+(y:C)*I))‖<=4*b^(-3:R):=by
   calc
    ‖(∫x:R in c..b,f ((x:C)+((-b:R):C)*I))-(∫x:R in c..b,f ((x:C)+(b:C)*I))+I*(∫y:R in(-b)..b,f ((b:C)+(y:C)*I))‖<=‖(∫x:R in c..b,f ((x:C)+((-b:R):C)*I))-(∫x:R in c..b,f ((x:C)+(b:C)*I))‖+‖I*(∫y:R in(-b)..b,f ((b:C)+(y:C)*I))‖:=mr _ _
    _<=(‖∫x:R in c..b,f ((x:C)+((-b:R):C)*I)‖+‖∫x:R in c..b,f ((x:C)+(b:C)*I)‖)+‖∫y:R in(-b)..b,f ((b:C)+(y:C)*I)‖:=by
     gcongr
     ·exact lJ _ _
     ·rw[nh,lR,one_mul]
    _<=(b^(-3:R)+b^(-3:R))+2*b^(-3:R):=nT (nT D E) a2
    _=4*b^(-3:R):=by ring
  exact a4
 ·rw[m7 m.le];rw[lN];refine squeeze_zero' (nt fun _=>oY _) ?_ (by simpa only[mul_zero] using K.const_mul (4*oj (a*c)+2))
  filter_upwards[n7 (c+1)] with b V;have d:0<b:=by linarith
  have p:-b<=c:=by linarith
  have o:-b<=b:=by linarith
  let u:C->C:=fun z=>(a:C)^4*xc ((a:C)*z);let l:C->C:=fun z=>(1:C)/z^4+(a:C)/z^3+((a:C)^2/2)/z^2;let F:C->C:=fun z=>((a:C)^3/6)*((1:C)/z)
  have G:∀z:C,yb (-b) c (-b) b z->z≠0:=by intro z e a5;rw[a5] at e;rcases e with⟨_,h|h⟩|⟨_,h|h⟩<;>simp at h<;>linarith
  have a6:∀z:C,yb (-b) c (-b) b z->f z=(u z+l z)+F z:=by
   intro z e;have A:=G z e;have a7:=r1 ((a:C)*z);dsimp[f,u,l,F];have a8:oq ((a:C)*z)=((a:C)*z)^4*xc ((a:C)*z)+(1+(a:C)*z+((a:C)*z)^2/2+((a:C)*z)^3/6):=by linear_combination-a7
   rw[a8];field_simp[A];ring
  have M:oL C u:=(r0.comp (differentiable_id.const_mul (a:C))).const_mul ((a:C)^4)
  have a9:∀z:C,z≠0->oJ (fun w:C=>-(1:C)/(3*w^3)-(a:C)/(2*w^2)-((a:C)^2/2)/w) (l z) z:=by
   intro z e
   have q:oJ (fun w:C=>-(1:C)/(3*w^3)) ((1:C)/z^4) z:=by
    have H:=((gD 3 z).const_mul (3:C));have r:=(i9 z (-1:C)).div H (je (by norm_num) (mR 3 e))
    convert r using 1<;>try rfl
    field_simp[e];ring
   have aa:oJ (fun w:C=>(a:C)/(2*w^2)) (-(a:C)/z^3) z:=by
    have H:=((gD 2 z).const_mul (2:C));have r:=(i9 z (a:C)).div H (je (by norm_num) (mR 2 e))
    convert r using 1<;>try rfl
    field_simp[e];ring
   have ab:oJ (fun w:C=>((a:C)^2/2)*w⁻¹) (-(((a:C)^2/2)/z^2)) z:=by
    have r:=(hasDerivAt_inv e).const_mul ((a:C)^2/2);convert r using 1<;>try rfl
    field_simp[e]
   have ac:oJ (fun w:C=>((a:C)^2/2)/w) (-(((a:C)^2/2)/z^2)) z:=by simpa only[div_eq_mul_inv] using ab
   convert(q.sub aa).sub ac using 1<;>try rfl
   dsimp[l];ring
  have P:oM l {z:C|z≠0}:=by dsimp[l];refine((continuousOn_const.div (continuousOn_id.pow 4) fun z e=>mR 4 e).add (continuousOn_const.div (continuousOn_id.pow 3) fun z e=>mR 3 e)).add (continuousOn_const.div (continuousOn_id.pow 2) fun z e=>mR 2 e)
  have Q:zr u (-b) c (-b) b:=yu (S:=Set.univ) M.continuous.continuousOn fun _ _=>Set.mem_univ _;have T:zr l (-b) c (-b) b:=yu P G;have ad:zr F (-b) c (-b) b:=wz ((a:C)^3/6) (yu (S:={z:C|z≠0}) (continuousOn_const.div continuousOn_id fun z e=>e) G)
  have U:z7 f (-b) c (-b) b=I*(((2*ol*(a^3/6):R):C)):=by
   rw[wB p o a6,
    xb p o (vJ Q T) ad,
    xb p o Q T,
    xa p o M.differentiableOn,
    sQ a9 P (by linarith) J.ne' (by linarith) d.ne',
    vL,
    vM (by linarith) J (by linarith) d]
   push_cast;ring
  unfold z7 at U
  have ae:(∫t:R in(-b)..b,f ((c:C)+(t:C)*I))-(((2*ol*(a^3/6):R):C))=(-I)*(-(∫x:R in(-b)..c,f ((x:C)+((-b:R):C)*I))+(∫x:R in(-b)..c,f ((x:C)+(b:C)*I))+I*(∫y:R in(-b)..b,f (((-b:R):C)+(y:C)*I))):=by
   have q:I*((∫y:R in(-b)..b,f ((c:C)+(y:C)*I))-(((2*ol*(a^3/6):R):C)))=-(∫x:R in(-b)..c,f ((x:C)+((-b:R):C)*I))+(∫x:R in(-b)..c,f ((x:C)+(b:C)*I))+I*(∫y:R in(-b)..b,f (((-b:R):C)+(y:C)*I)):=by linear_combination U
   calc
    (∫t:R in(-b)..b,f ((c:C)+(t:C)*I))-(((2*ol*(a^3/6):R):C))=(-I)*(I*((∫y:R in(-b)..b,f ((c:C)+(y:C)*I))-(((2*ol*(a^3/6):R):C)))):=by rw[<-mul_assoc];simp
    _=_:=by rw[q]
  have D:‖∫x:R in(-b)..c,f ((x:C)+((-b:R):C)*I)‖<=2*oj (a*c)*b^(-3:R):=by
   have g:∀x∈Set.uIoc (-b) c,‖f ((x:C)+((-b:R):C)*I)‖<=oj (a*c)/b^4:=by
    intro x i;rw[mK p] at i;dsimp[f];rw[mW,mJ,kl];have j:(((a:C)*((x:C)+((-b:R):C)*I))).re=a*x:=by simp
    have k:oj (((a:C)*((x:C)+((-b:R):C)*I))).re<=oj (a*c):=by rw[j];exact Real.exp_le_exp.mpr (oV i.2 m.le)
    have s:b<=‖(x:C)+((-b:R):C)*I‖:=by
     calc
      b=|(-b)|:=by rw[kH,nV d]
      _=|(((x:C)+((-b:R):C)*I)).im|:=by simp
      _<=‖(x:C)+((-b:R):C)*I‖:=nx _
    exact mV (nf _).le k (by positivity) (oX d.le s 4)
   calc
    ‖∫x:R in(-b)..c,f ((x:C)+((-b:R):C)*I)‖<=(oj (a*c)/b^4)*|c-(-b)|:=n8 g
    _<=(oj (a*c)/b^4)*(2*b):=by
     rw[nk (by linarith)]
     exact oV (by linarith) (by positivity)
    _=2*oj (a*c)*b^(-3:R):=by
     rw[m5 d.le,show(3:R)=((3:N):R) by norm_num,ni]
     field_simp[d.ne']
  have E:‖∫x:R in(-b)..c,f ((x:C)+(b:C)*I)‖<=2*oj (a*c)*b^(-3:R):=by
   have g:∀x∈Set.uIoc (-b) c,‖f ((x:C)+(b:C)*I)‖<=oj (a*c)/b^4:=by
    intro x i;rw[mK p] at i;dsimp[f];rw[mW,mJ,kl];have j:(((a:C)*((x:C)+(b:C)*I))).re=a*x:=by simp
    have k:oj (((a:C)*((x:C)+(b:C)*I))).re<=oj (a*c):=by rw[j];exact Real.exp_le_exp.mpr (oV i.2 m.le)
    have s:b<=‖(x:C)+(b:C)*I‖:=by
     calc
      b=|b|:=(nV d).symm
      _=|(((x:C)+(b:C)*I)).im|:=by simp
      _<=‖(x:C)+(b:C)*I‖:=nx _
    exact mV (nf _).le k (by positivity) (oX d.le s 4)
   calc
    ‖∫x:R in(-b)..c,f ((x:C)+(b:C)*I)‖<=(oj (a*c)/b^4)*|c-(-b)|:=n8 g
    _<=(oj (a*c)/b^4)*(2*b):=by
     rw[nk (by linarith)]
     exact oV (by linarith) (by positivity)
    _=2*oj (a*c)*b^(-3:R):=by
     rw[m5 d.le,show(3:R)=((3:N):R) by norm_num,ni]
     field_simp[d.ne']
  have af:‖∫y:R in(-b)..b,f (((-b:R):C)+(y:C)*I)‖<=2*b^(-3:R):=by
   have g:∀y∈Set.uIoc (-b) b,‖f (((-b:R):C)+(y:C)*I)‖<=1/b^4:=by
    intro y _;dsimp[f];rw[mW,mJ,kl];have j:(((a:C)*(((-b:R):C)+(y:C)*I))).re=a*(-b):=by simp
    have k:oj (((a:C)*(((-b:R):C)+(y:C)*I))).re<=1:=by rw[j];exact Real.exp_le_one_iff.mpr (by nlinarith)
    have s:b<=‖((-b:R):C)+(y:C)*I‖:=by
     calc
      b=|(-b)|:=by rw[kH,nV d]
      _=|((((-b:R):C)+(y:C)*I)).re|:=by simp
      _<=‖((-b:R):C)+(y:C)*I‖:=nq _
    exact mV mD k (by positivity) (oX d.le s 4)
   calc
    ‖∫y:R in(-b)..b,f (((-b:R):C)+(y:C)*I)‖<=(1/b^4)*|b-(-b)|:=n8 g
    _=(1/b^4)*(2*b):=by rw[show b-(-b)=2*b by ring,nV (by positivity)]
    _=2*b^(-3:R):=by
     rw[m5 d.le,show(3:R)=((3:N):R) by norm_num,ni]
     field_simp[d.ne']
  have ag:(∫t:R in(-b)..b,oq ((a:C)*((c:C)+(t:C)*I))/((c:C)+(t:C)*I)^4)-(((2*ol*(a^3/6):R):C))=(-I)*(-(∫x:R in(-b)..c,f ((x:C)+((-b:R):C)*I))+(∫x:R in(-b)..c,f ((x:C)+(b:C)*I))+I*(∫y:R in(-b)..b,f (((-b:R):C)+(y:C)*I))):=ae;rw[ag,nh,lB,lR,one_mul]
  calc
   ‖-(∫x:R in(-b)..c,f ((x:C)+((-b:R):C)*I))+(∫x:R in(-b)..c,f ((x:C)+(b:C)*I))+I*(∫y:R in(-b)..b,f (((-b:R):C)+(y:C)*I))‖<=‖-(∫x:R in(-b)..c,f ((x:C)+((-b:R):C)*I))+(∫x:R in(-b)..c,f ((x:C)+(b:C)*I))‖+‖I*(∫y:R in(-b)..b,f (((-b:R):C)+(y:C)*I))‖:=mr _ _
   _<=(‖∫x:R in(-b)..c,f ((x:C)+((-b:R):C)*I)‖+‖∫x:R in(-b)..c,f ((x:C)+(b:C)*I)‖)+‖∫y:R in(-b)..b,f (((-b:R):C)+(y:C)*I)‖:=by
    gcongr
    ·simpa only[lB] using mr (-(∫x:R in(-b)..c,f ((x:C)+((-b:R):C)*I))) (∫x:R in(-b)..c,f ((x:C)+(b:C)*I))
    ·rw[nh,lR,one_mul]
   _<=(2*oj (a*c)*b^(-3:R)+2*oj (a*c)*b^(-3:R))+2*b^(-3:R):=nT (nT D E) af
   _=(4*oj (a*c)+2)*b^(-3:R):=by ring
def zn(a w:R):R:=(max w 0^3-4*max (w+a) 0^3+6*max (w+2*a) 0^3-4*max (w+3*a) 0^3+max (w+4*a) 0^3)/(6*a^4)
lemma r2{a w:R}(b:0<a)(c:w<=-4*a):zn a w=0:=by
 unfold zn;rw[nK (by linarith),nK (by linarith),nK (by linarith),nK (by linarith),nK (by linarith)]
 norm_num
lemma r3{a w:R}(d:0<a)(b:0<=w):zn a w=0:=by
 unfold zn;rw[m7 b,m7 (by linarith),m7 (by linarith),m7 (by linarith),m7 (by linarith)]
 have c:w^3-4*(w+a)^3+6*(w+2*a)^3-4*(w+3*a)^3+(w+4*a)^3=0:=by ring
 rw[c,FG]
lemma xe{a:R}(i:0<a)(w:R):0<=zn a w/\zn a w<=1/a:=by
 have g:0<6*a^4:=by positivity
 suffices h:0<=max w 0^3-4*max (w+a) 0^3+6*max (w+2*a) 0^3-4*max (w+3*a) 0^3+max (w+4*a) 0^3/\max w 0^3-4*max (w+a) 0^3+6*max (w+2*a) 0^3-4*max (w+3*a) 0^3+max (w+4*a) 0^3<=6*a^3 by
  unfold zn;refine⟨mZ h.1 g.le,?_⟩
  calc
   _/(6*a^4)<=(6*a^3)/(6*a^4):=ns h.2 g.le
   _=1/a:=by field_simp[i.ne']
 by_cases m:w<=-4*a
 ·rw[nK (by linarith),nK (by linarith),nK (by linarith),nK (by linarith),nK (by linarith)]
  simp only[ne_eq,OfNat.ofNat_ne_zero,f3,Fb,mul_zero,add_zero,ls];exact⟨nM,by positivity⟩
 by_cases o:w<=-3*a
 ·rw[nK (by linarith),nK (by linarith),nK (by linarith),nK (by linarith),m7 (by linarith)]
  have b:0<=w+4*a:=by linarith
  have c:w+4*a<=a:=by linarith
  have hp:(w+4*a)^3<=a^3:=oX b c 3;simp only[ne_eq,OfNat.ofNat_ne_zero,f3,Fb,mul_zero,ls,add_zero,zero_add];exact⟨by positivity,by linarith[show(0:R)<=a^3 by positivity]⟩
 by_cases p:w<=-2*a
 ·rw[nK (by linarith),nK (by linarith),nK (by linarith),m7 (by linarith),m7 (by linarith)]
  set u:R:=w+3*a;have b:0<=u:=by dsimp[u];linarith
  have c:u<=a:=by dsimp[u];linarith
  have d:(0:R)^3-4*0^3+6*0^3-4*(w+3*a)^3+(w+4*a)^3=a^3+3*a^2*u+3*u^2*(a-u):=by dsimp[u];ring
  have j:4*a^3-(a^3+3*a^2*u+3*u^2*(a-u))=3*(a-u)^2*(a+u):=by ring
  rw[d]
  have e:0<=a^3+3*a^2*u+3*u^2*(a-u):=by
   have:0<=a-u:=by linarith
   positivity
  have k:0<=3*(a-u)^2*(a+u):=by positivity
  exact⟨e,by linarith[show(0:R)<=a^3 by positivity]⟩
 by_cases q:w<=-a
 ·rw[nK (by linarith),nK (by linarith),m7 (by linarith),m7 (by linarith),m7 (by linarith)]
  set u:R:=-w-a;have b:0<=u:=by dsimp[u];linarith
  have c:u<=a:=by dsimp[u];linarith
  have d:(0:R)^3-4*0^3+6*(w+2*a)^3-4*(w+3*a)^3+(w+4*a)^3=a^3+3*a^2*u+3*u^2*(a-u):=by dsimp[u];ring
  have j:4*a^3-(a^3+3*a^2*u+3*u^2*(a-u))=3*(a-u)^2*(a+u):=by ring
  rw[d]
  have e:0<=a^3+3*a^2*u+3*u^2*(a-u):=by
   have:0<=a-u:=by linarith
   positivity
  have k:0<=3*(a-u)^2*(a+u):=by positivity
  exact⟨e,by linarith[show(0:R)<=a^3 by positivity]⟩
 by_cases l:w<=0
 ·rw[nK l,m7 (by linarith),m7 (by linarith),m7 (by linarith),m7 (by linarith)]
  have f:(0:R)^3-4*(w+a)^3+6*(w+2*a)^3-4*(w+3*a)^3+(w+4*a)^3=(-w)^3:=by ring
  rw[f];have b:0<=-w:=by linarith
  have c:-w<=a:=by linarith
  have hp:(-w)^3<=a^3:=oX b c 3;exact⟨by positivity,by linarith[show(0:R)<=a^3 by positivity]⟩
 ·rw[m7 (by linarith),m7 (by linarith),m7 (by linarith),m7 (by linarith),m7 (by linarith)]
  have f:w^3-4*(w+a)^3+6*(w+2*a)^3-4*(w+3*a)^3+(w+4*a)^3=0:=by ring
  rw[f];exact⟨nM,by positivity⟩
lemma r4{c b:R}(e:0<c)(r:0<b)(uQ:R){n:N}(Y:1<=n):Tendsto (fun d:R=>
 ((1/(2*ol):R):C)* ∫t:R in(-d)..d,z0 uQ b ((c:C)+(t:C)*I)*(n:C)^(-((c:C)+(t:C)*I)))
 atTop (𝓝 ((zn b (uQ-oi (n:R)):R):C)):=by
 have k:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
 have u:(n:C)≠0:=Complex.ofReal_ne_zero.mpr k.ne'
 have l:(b:C)≠0:=Complex.ofReal_ne_zero.mpr r.ne'
 set w:R:=uQ-oi (n:R)
 let J:R->R->C:=fun a d=>
  ∫t:R in(-d)..d,oq ((a:C)*((c:C)+(t:C)*I))/((c:C)+(t:C)*I)^4
 have v:∀d:R,(∫t:R in(-d)..d,z0 uQ b ((c:C)+(t:C)*I)*(n:C)^(-((c:C)+(t:C)*I)))=((1/b^4:R):C)*(J w d-4*J (w+b) d+6*J (w+2*b) d-4*J (w+3*b) d+J (w+4*b) d):=by
  intro d
  have y:∀t:R,z0 uQ b ((c:C)+(t:C)*I)*(n:C)^(-((c:C)+(t:C)*I))=((1/b^4:R):C)*((oq ((w:C)*((c:C)+(t:C)*I))/((c:C)+(t:C)*I)^4-4*(oq (((w+b:R):C)*((c:C)+(t:C)*I))/((c:C)+(t:C)*I)^4)+6*(oq (((w+2*b:R):C)*((c:C)+(t:C)*I))/((c:C)+(t:C)*I)^4)-4*(oq (((w+3*b:R):C)*((c:C)+(t:C)*I))/((c:C)+(t:C)*I)^4))+oq (((w+4*b:R):C)*((c:C)+(t:C)*I))/((c:C)+(t:C)*I)^4):=by
   intro t;set s:C:=(c:C)+(t:C)*I;have m:s≠0:=by intro h;have:=congrArg Complex.re h;simp[s] at this;linarith
   have z:(n:C)^(-s)=oq (-(((oi (n:R):R):C)*s)):=by rw[l9 u,<-nG,<-k2 k.le];congr 1;ring
   unfold z0;rw[xH m,z,Fz,lZ]
   have A:(oq ((b:C)*s)-1)^4=1-4*oq ((b:C)*s)+6*oq ((2:C)*(b:C)*s)-4*oq ((3:C)*(b:C)*s)+oq ((4:C)*(b:C)*s):=by
    have o:(oq ((b:C)*s))^2=oq ((2:C)*(b:C)*s):=by rw[sq,<-l0];congr 1;ring
    have p:(oq ((b:C)*s))^3=oq ((3:C)*(b:C)*s):=by rw[pow_succ,o,<-l0];congr 1;ring
    have B:(oq ((b:C)*s))^4=oq ((4:C)*(b:C)*s):=by rw[pow_succ,p,<-l0];congr 1;ring
    linear_combination B-4*p+6*o
   rw[A];have D:oq ((uQ:C)*s)*oq (-(((oi (n:R):R):C)*s))=oq ((w:C)*s):=by rw[<-l0];congr 1;dsimp[w];push_cast;ring
   have E:oq ((w:C)*s)*oq ((b:C)*s)=oq (((w+b:R):C)*s):=by rw[<-l0];congr 1;push_cast;ring
   have F:oq ((w:C)*s)*oq ((2:C)*(b:C)*s)=oq (((w+2*b:R):C)*s):=by rw[<-l0];congr 1;push_cast;ring
   have G:oq ((w:C)*s)*oq ((3:C)*(b:C)*s)=oq (((w+3*b:R):C)*s):=by rw[<-l0];congr 1;push_cast;ring
   have H:oq ((w:C)*s)*oq ((4:C)*(b:C)*s)=oq (((w+4*b:R):C)*s):=by rw[<-l0];congr 1;push_cast;ring
   have K:oq ((uQ:C)*s)*((1-4*oq ((b:C)*s)+6*oq ((2:C)*(b:C)*s)-4*oq ((3:C)*(b:C)*s)+oq ((4:C)*(b:C)*s))/((b:C)^4*s^4))*oq (-(((oi (n:R):R):C)*s))=((oq ((uQ:C)*s)*oq (-(((oi (n:R):R):C)*s)))*1-4*((oq ((uQ:C)*s)*oq (-(((oi (n:R):R):C)*s)))*oq ((b:C)*s))+6*((oq ((uQ:C)*s)*oq (-(((oi (n:R):R):C)*s)))*oq ((2:C)*(b:C)*s))-4*((oq ((uQ:C)*s)*oq (-(((oi (n:R):R):C)*s)))*oq ((3:C)*(b:C)*s))+(oq ((uQ:C)*s)*oq (-(((oi (n:R):R):C)*s)))*oq ((4:C)*(b:C)*s))/((b:C)^4*s^4):=by ring
   rw[K,D,mul_one,E,F,G,H];rw[iu,jh,Complex.ofReal_pow];field_simp[l,m]
  have f:∀a:R,oI (fun t:R=>oq ((a:C)*((c:C)+(t:C)*I))/((c:C)+(t:C)*I)^4) volume (-d) d:=by
   intro a;refine(ka (by fun_prop) (by fun_prop) fun t=>mR 4 ?_).intervalIntegrable (-d) d
   intro L;have:=congrArg Complex.re L;simp at this;linarith
  rw[nm fun t _=>y t,n0];congr 1;have g:=f w;have i:=(f (w+b)).const_mul (4:C);have j:=(f (w+2*b)).const_mul (6:C);have q:=(f (w+3*b)).const_mul (4:C);have M:=f (w+4*b);rw[nL (((g.sub i).add j).sub q) M,ly ((g.sub i).add j) q,nL (g.sub i) j,ly g i,n0,n0,n0]
 simp_rw[v]
 have P:=xd e w
 have Q:=(xd e (w+b)).const_mul (4:C)
 have S:=(xd e (w+2*b)).const_mul (6:C)
 have T:=(xd e (w+3*b)).const_mul (4:C)
 have U:=xd e (w+4*b)
 have V:=((((P.sub Q).add S).sub T).add U).const_mul (((1/(2*ol):R):C)*((1/b^4:R):C))
 have W:Tendsto (fun d:R=>
  ((1/(2*ol):R):C)* (((1/b^4:R):C)* (J w d-4*J (w+b) d+6*J (w+2*b) d-4*J (w+3*b) d+J (w+4*b) d)))
  atTop (𝓝 ((zn b w:R):C)):=by
  refine(V.congr fun d=>by ring).trans_eq ?_
  congr 1
  unfold zn
  have X:(ol:C)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp[X,l]
 exact W
lemma wC{s:C}(a:1<s.re):-oG oD s=LSeries ((fun n:N=>(Λ n:C))) s:=by rw[mS,<-gZ,<-lP a]
lemma yQ{a:R}(g:1<a)(t:R)(n:N):‖oz ((fun n:N=>(Λ n:C))) ((a:C)+(t:C)*I) n‖=(oz ((fun n:N=>(Λ n:C))) (a:C) n).re:=by
 rcases j7 n 0 with rfl|b
 ·simp
 ·have c:(0:R)<(n:R):=by exact_mod_cast (show 0<n by omega)
  rw[lK b,lK b,mW]
  have d:‖((fun n:N=>(Λ n:C)):N->C) n‖=Λ n:=by change‖((Λ n:R):C)‖=Λ n;rw[n5,nN mQ]
  have e:‖(n:C)^((a:C)+(t:C)*I)‖=(n:R)^a:=by rw[<-nG,na c];simp
  have f:(((fun n:N=>(Λ n:C)):N->C) n/(n:C)^(a:C))=(((Λ n/(n:R)^a:R):C)):=by change((Λ n:R):C)/((n:R):C)^(a:C)=_;rw[<-mF c.le];push_cast;rfl
  rw[d,e,f,lU]
lemma xJ{a:R}(b:1<a)(t:R):‖-oG oD ((a:C)+(t:C)*I)‖<=(-oG oD (a:C)).re/\0<=(-oG oD (a:C)).re:=by
 set s:C:=(a:C)+(t:C)*I;have c:1<s.re:=by simp[s,b]
 have d:1<(a:C).re:=by simpa using b
 have i:oP (oz ((fun n:N=>(Λ n:C))) s):=nI c;have e:oP (oz ((fun n:N=>(Λ n:C))) (a:C)):=nI d;have g:oP (fun n:N=>(oz ((fun n:N=>(Λ n:C))) (a:C) n).re):=(jL e.hasSum).summable;have h:oP (fun n:N=>‖oz ((fun n:N=>(Λ n:C))) s n‖):=g.congr fun n=>(yQ b t n).symm;have f:(-oG oD (a:C)).re=∑' n:N,(oz ((fun n:N=>(Λ n:C))) (a:C) n).re:=by rw[wC d,LSeries,gi e]
 refine⟨?_,?_⟩
 ·rw[wC c,LSeries,f]
  calc
   ‖∑' n:N,oz ((fun n:N=>(Λ n:C))) s n‖<=∑' n:N,‖oz ((fun n:N=>(Λ n:C))) s n‖:=ll h
   _=∑' n:N,(oz ((fun n:N=>(Λ n:C))) (a:C) n).re:=kX (yQ b t)
 ·rw[f]
  exact iz fun n=>by rw[<-yQ b 0 n];exact oY _
lemma xK{A B:R}(b:0<A)(c:A<=B):(∫t:R in A..B,(1:R)/t^4)<=1/(3*A^3):=by
 have e:∀t∈oA A B,oJ (fun u:R=>-(1:R)/(3*u^3)) ((1:R)/t^4) t:=by
  intro t a;rw[nE c] at a;have d:t≠0:=(oZ b a.1).ne';have f:=(gD 3 t).const_mul (3:R);have g:=(i9 t (-1:R)).div f (je (by norm_num) (mR 3 d))
  convert g using 1<;>try rfl
  field_simp[d];ring
 have h:oI (fun t:R=>(1:R)/t^4) volume A B:=by refine(ContinuousOn.div m2 (continuousOn_id.pow 4) fun t a=>?_).intervalIntegrable;rw[nE c] at a;exact mR 4 (oZ b a.1).ne'
 rw[nv e h];have i:0<B:=oZ b c;have j:-(1:R)/(3*B^3)<=0:=ln (by norm_num) (by positivity)
 have k:-(1:R)/(3*A^3)=-(1/(3*A^3)):=gZ _ _;linarith
lemma r5(U:R){a b c:R}(F:1<a)(v:a<=2)(m:0<b)(o:b<=1/4)(i:1<=c):(∫t:R in(-c)..c,‖z0 U b ((a:C)+(t:C)*I)‖)<=(32+512/b^4)*oj (U*a):=by
 let g:R->R:=fun t=>‖z0 U b ((a:C)+(t:C)*I)‖;have e:oN g:=((yB U b).continuous.comp (by fun_prop)).norm
 have w:=nr (e.intervalIntegrable (μ:=volume) (-c) (-1)) (e.intervalIntegrable (μ:=volume) (-1) c);have y:=nr (e.intervalIntegrable (μ:=volume) (-1) 1) (e.intervalIntegrable (μ:=volume) 1 c);have j:∀t:R,(((a:C)+(t:C)*I)).re=a:=fun _=>by simp
 have l:∀t:R,(((a:C)+(t:C)*I)).im=t:=fun _=>by simp
 have p:|a|<=2:=abs_le.mpr ⟨by linarith,v⟩
 have z:(∫t:R in(-1:R)..1,g t)<=32*oj (U*a):=by
  have k:∀t∈Icc (-1:R) 1,g t<=16*oj (U*a):=by
   intro t _;have f:=xI U m o (s:=(a:C)+(t:C)*I) (by rw[j];exact p)
   rwa[j] at f
  have h:=nU (by norm_num:(-1:R)<=1) (e.intervalIntegrable (μ:=volume) (-1) 1) (mo (μ:=volume)) k
  rw[m9,lX] at h;linarith
 have A:(∫t:R in(1:R)..c,g t)<=(256/b^4)*oj (U*a):=by
  have q:oI (fun t:R=>(1:R)/t^4) volume 1 c:=by refine(ContinuousOn.div m2 (continuousOn_id.pow 4) fun t d=>?_).intervalIntegrable;rw[nE i] at d;exact mR 4 (oZ mf d.1).ne'
  have k:∀t∈Icc (1:R) c,g t<=((256*oj (U*a))/b^4)*((1:R)/t^4):=by
   intro t d;have r:t≠0:=by linarith[d.1]
   have f:=yP U m o (s:=(a:C)+(t:C)*I) (by rw[j];exact p) (by rw[l];exact r)
   rw[j,l,nV (by linarith[d.1])] at f
   calc
    g t<=256*oj (U*a)/(b^4*t^4):=f
    _=((256*oj (U*a))/b^4)*((1:R)/t^4):=by ring
  have h:=nU i (e.intervalIntegrable 1 c) (q.const_mul _) k;rw[n0] at h;have u:=(xK mf i).trans (by norm_num:(1:R)/(3*1^3)<=1)
  calc
   (∫t:R in(1:R)..c,g t)<=((256*oj (U*a))/b^4)*1:=h.trans (oV u (by positivity))
   _=(256/b^4)*oj (U*a):=by ring
 have B:(∫t:R in(-c)..(-1:R),g t)<=(256/b^4)*oj (U*a):=by
  have D:(∫t:R in(-c)..(-1:R),g t)=∫t:R in(1:R)..c,g (-t):=by simp
  rw[D]
  have q:oI (fun t:R=>(1:R)/t^4) volume 1 c:=by refine(ContinuousOn.div m2 (continuousOn_id.pow 4) fun t d=>?_).intervalIntegrable;rw[nE i] at d;exact mR 4 (oZ mf d.1).ne'
  have k:∀t∈Icc (1:R) c,g (-t)<=((256*oj (U*a))/b^4)*((1:R)/t^4):=by
   intro t d;have r:-t≠0:=by linarith[d.1]
   have f:=yP U m o (s:=(a:C)+((-t:R):C)*I) (by rw[j];exact p) (by rw[l];exact r)
   rw[j,l,kH,nV (by linarith[d.1])] at f
   calc
    g (-t)<=256*oj (U*a)/(b^4*t^4):=f
    _=((256*oj (U*a))/b^4)*((1:R)/t^4):=by ring
  have h:=nU i ((e.comp continuous_neg).intervalIntegrable 1 c) (q.const_mul _) k;rw[n0] at h;have u:=(xK mf i).trans (by norm_num:(1:R)/(3*1^3)<=1)
  calc
   (∫t:R in(1:R)..c,g (-t))<=((256*oj (U*a))/b^4)*1:=h.trans (oV u (by positivity))
   _=(256/b^4)*oj (U*a):=by ring
 have E:32*oj (U*a)+(256/b^4)*oj (U*a)+(256/b^4)*oj (U*a)=(32+512/b^4)*oj (U*a):=by ring
 change(∫t:R in(-c)..c,g t)<=_;linarith[w,y,z,A,B,E]
lemma vS{S:Set C}(a:∀z∈S,z≠1)(c:∀z∈S,z∉oF):oM (oG oD) S:=by
 have d:IsOpen {z:C|z≠1}:=isOpen_ne
 have b:oK C oD {z:C|z≠1}:=fun z e=>
  (nZ e).differentiableWithinAt
 have f:oK C (oH oD) {z:C|z≠1}:=b.deriv d;have g:oG oD=fun z=>oH oD z/oD z:=by ext z;rw[mS]
 rw[g];exact(f.continuousOn.mono a).div (b.continuousOn.mono a) c
lemma wD{b:R}(c:1<b):oN (fun t:R=>-oG oD ((b:C)+(t:C)*I)):=by
 have d:oM (oG oD) {z:C|1<z.re}:=vS (fun z (a:1<z.re) e=>by rw[e] at a;norm_num at a) (fun z (a:1<z.re)=>n9 a.le)
 have f:IsOpen {z:C|1<z.re}:=h7 nw l5;refine Continuous.neg (continuous_iff_continuousAt.mpr fun t=>?_);exact(d.continuousAt (f.mem_nhds (by simp[c]))).comp (by fun_prop:oN (fun u:R=>(b:C)+(u:C)*I)).continuousAt
lemma r6(uQ:R){b d:R}(j:1<b)(E:b<=2)(p:0<d)(F:d<=1/4):Tendsto (fun a:R=>
 ((1/(2*ol):R):C)* ∫t:R in(-a)..a, (-oG oD ((b:C)+(t:C)*I))*z0 uQ d ((b:C)+(t:C)*I))
 atTop
 (𝓝 (((∑n∈ow 0 ⌊oj (uQ+4*d)⌋₊,
  (Λ n)*zn d (uQ-oi (n:R)):R):C))):=by
 let l:R:=∑n∈ow 0 ⌊oj (uQ+4*d)⌋₊,(Λ n)*zn d (uQ-oi (n:R))
 let m:R->C:=fun a=>
  ((1/(2*ol):R):C)* ∫t:R in(-a)..a,(-oG oD ((b:C)+(t:C)*I))*z0 uQ d ((b:C)+(t:C)*I)
 have G:1<(b:C).re:=by simpa using j
 let e:N->R:=fun n=>(oz ((fun n:N=>(Λ n:C))) (b:C) n).re
 have q:oP e:=(jL (nI G).hasSum).summable
 have H:∀n:N,0<=e n:=fun n=>by dsimp[e];rw[<-yQ j 0 n];exact oY _
 have J:Tendsto (fun c:N=>∑' k:N,e (k+c)) atTop (𝓝 0):=by
  have r:∀c:N,(∑' k:N,e (k+c))=(∑' n:N,e n)-∑n∈ov c,e n:=by intro c;have h:=q.sum_add_tsum_nat_add c;linarith
  simp_rw[r];simpa only[ls] using(lF (x:=∑' n:N,e n)).sub q.hasSum.tendsto_sum_nat
 let i:R:=(32+512/d^4)*oj (uQ*b)/(2*ol)
 have ak:0< i:=by dsimp[i];positivity
 rw[Metric.tendsto_atTop]
 intro ε al
 have K:∀ᶠ c:N in atTop,(∑' k:N,e (k+c))*i<ε/2:=by
  have L:Tendsto (fun c:N=>(∑' k:N,e (k+c))*i) atTop (𝓝 0):=by simpa using J.mul_const i
  exact L.eventually (gt_mem_nhds (by positivity))
 obtain⟨c,am,M⟩:=((n7 (⌊oj (uQ+4*d)⌋₊+1)).and K).exists
 let f:R->C:=fun a=>
  ((1/(2*ol):R):C)* ∫t:R in(-a)..a, (∑n∈ov c,oz ((fun n:N=>(Λ n:C))) ((b:C)+(t:C)*I) n)*z0 uQ d ((b:C)+(t:C)*I)
 have w:∀n:N,oN (fun t:R=>oz ((fun n:N=>(Λ n:C))) ((b:C)+(t:C)*I) n):=by
  intro n;rcases j7 n 0 with rfl|g
  ·simp only[f4];exact nw
  ·have P:(n:C)≠0:=Nat.cast_ne_zero.mpr g
   have Q:(fun t:R=>oz ((fun n:N=>(Λ n:C))) ((b:C)+(t:C)*I) n)=fun t:R=>((fun n:N=>(Λ n:C)):N->C) n*(n:C)^(-((b:C)+(t:C)*I)):=by ext t;rw[lK g,ja,div_eq_mul_inv]
   rw[Q];refine continuous_const.mul ?_;have S:∀t:R,(n:C)^(-((b:C)+(t:C)*I))=oq (os (n:C)*(-((b:C)+(t:C)*I))):=fun _=>l9 P _;simp_rw[S];fun_prop
 have T:Tendsto f atTop (𝓝 (l:C)):=by
  have U:∀a:R,f a=∑n∈ov c,if n=0 then(0:C) else((Λ n:R):C)*(((1/(2*ol):R):C)*∫t:R in(-a)..a,z0 uQ d ((b:C)+(t:C)*I)*(n:C)^(-((b:C)+(t:C)*I))):=by
   intro a;dsimp[f]
   have V:(∫t:R in(-a)..a,(∑n∈ov c,oz ((fun n:N=>(Λ n:C))) ((b:C)+(t:C)*I) n)*z0 uQ d ((b:C)+(t:C)*I))=∑n∈ov c,∫t:R in(-a)..a,oz ((fun n:N=>(Λ n:C))) ((b:C)+(t:C)*I) n*z0 uQ d ((b:C)+(t:C)*I):=by
    simp_rw[kC]
    exact kx fun n _=>
     ((w n).mul ((yB uQ d).continuous.comp (by fun_prop))).intervalIntegrable (-a) a
   rw[V,nF];refine n1 rfl fun n _=>?_;split_ifs with g
   ·subst g;simp
   ·have W:∀t:R,oz ((fun n:N=>(Λ n:C))) ((b:C)+(t:C)*I) n*z0 uQ d ((b:C)+(t:C)*I)=((Λ n:R):C)*(z0 uQ d ((b:C)+(t:C)*I)*(n:C)^(-((b:C)+(t:C)*I))):=by
     intro t;rw[lK g,ja,div_eq_mul_inv];change((Λ n:R):C)*((n:C)^((b:C)+(t:C)*I))⁻¹*_=_;ring
    simp_rw[W,n0];ring
  rw[funext U]
  have X:(l:C)=∑n∈ov c,if n=0 then(0:C) else(((Λ n)*zn d (uQ-oi (n:R)):R):C):=by
   dsimp[l];rw[gx]
   have Y:ow 0 ⌊oj (uQ+4*d)⌋₊⊆ov c:=by intro n u;rw[Finset.mem_Ioc] at u;rw[l4];omega
   have a0:(∑n∈ow 0 ⌊oj (uQ+4*d)⌋₊,(((Λ n)*zn d (uQ-oi (n:R)):R):C))=∑n∈ow 0 ⌊oj (uQ+4*d)⌋₊,if n=0 then(0:C) else(((Λ n)*zn d (uQ-oi (n:R)):R):C):=by
    refine n1 rfl fun n u=>?_;have g:n≠0:=by have:=(Finset.mem_Ioc.mp u).1;omega
    rw[if_neg g]
   rw[a0];refine iL Y fun n _ y=>?_;split_ifs with g
   ·rfl
   ·rw[Finset.mem_Ioc,not_and_or] at y;rcases y with an|z
    ·omega
    ·push Not at z;have a1:oj (uQ+4*d)<(n:R):=(nP (oj (uQ+4*d))).trans_le (by exact_mod_cast z)
     have ao:uQ+4*d<oi (n:R):=by rw[<-mn (uQ+4*d)];exact jz (nf _) a1
     rw[r2 p (by linarith),mul_zero,kn]
  rw[X];refine tendsto_finsetSum _ fun n _=>?_;split_ifs with g
  ·exact lF
  ·have r:=(r4 (by linarith:0<b) p uQ (Nat.one_le_iff_ne_zero.mpr g)).const_mul ((Λ n:R):C)
   simpa[k5] using r
 obtain⟨o,a2⟩:=(Metric.tendsto_atTop.mp T) (ε/2) (by positivity)
 refine⟨max 1 o,fun a A=>?_⟩
 have a3:1<=a:=(lx 1 o).trans A
 have a4:o<=a:=(mC 1 o).trans A
 have a5:‖f a-(l:C)‖<ε/2:=by simpa[G6] using a2 a a4
 have a6:‖m a-f a‖<=(∑' k:N,e (k+c))*i:=by
  have a7:=wD j;have v:oN (fun t:R=>z0 uQ d ((b:C)+(t:C)*I)):=(yB uQ d).continuous.comp (by fun_prop)
  have a8:oN (fun t:R=>∑n∈ov c,oz ((fun n:N=>(Λ n:C))) ((b:C)+(t:C)*I) n):=continuous_finsetSum _ fun n _=>w n;have a9:oI (fun t:R=>(-oG oD ((b:C)+(t:C)*I))*z0 uQ d ((b:C)+(t:C)*I)) volume (-a) a:=(a7.mul v).intervalIntegrable (-a) a;have aa:oI (fun t:R=>(∑n∈ov c,oz ((fun n:N=>(Λ n:C))) ((b:C)+(t:C)*I) n)*z0 uQ d ((b:C)+(t:C)*I)) volume (-a) a:=(a8.mul v).intervalIntegrable (-a) a
  have ab:m a-f a=((1/(2*ol):R):C)*∫t:R in(-a)..a,((-oG oD ((b:C)+(t:C)*I))-∑n∈ov c,oz ((fun n:N=>(Λ n:C))) ((b:C)+(t:C)*I) n)*z0 uQ d ((b:C)+(t:C)*I):=by dsimp[m,f];rw[<-kq,<-ly a9 aa];congr 1;refine nm fun t _=>?_;ring
  rw[ab,nh,n5,nN (by positivity)]
  have ac:∀t:R,‖((-oG oD ((b:C)+(t:C)*I))-∑n∈ov c,oz ((fun n:N=>(Λ n:C))) ((b:C)+(t:C)*I) n)*z0 uQ d ((b:C)+(t:C)*I)‖<=(∑' k:N,e (k+c))*‖z0 uQ d ((b:C)+(t:C)*I)‖:=by
   intro t;set s:C:=(b:C)+(t:C)*I;have B:1<s.re:=by simp[s,j]
   have ad:=nI B
   have ae:(-oG oD s)-∑n∈ov c,oz ((fun n:N=>(Λ n:C))) s n=∑' k:N,oz ((fun n:N=>(Λ n:C))) s (k+c):=by rw[wC B,LSeries];have h:=ad.sum_add_tsum_nat_add c;linear_combination-h
   rw[nh,ae];refine oW ?_ (oY _)
   have af:oP (fun k:N=>‖oz ((fun n:N=>(Λ n:C))) s (k+c)‖):=((mg c).mpr q).congr fun k=>
    (yQ j t (k+c)).symm
   calc
    ‖∑' k:N,oz ((fun n:N=>(Λ n:C))) s (k+c)‖<=∑' k:N,‖oz ((fun n:N=>(Λ n:C))) s (k+c)‖:=ll af
    _=∑' k:N,e (k+c):=kX fun k=>yQ j t (k+c)
  have ag:-a<=a:=by linarith
  have ah:oI (fun t:R=>(∑' k:N,e (k+c))*‖z0 uQ d ((b:C)+(t:C)*I)‖) volume (-a) a:=(v.norm.const_mul _).intervalIntegrable (-a) a;have D:=mj ag (nt fun t _=>ac t) ah;rw[n0] at D;have ai:=r5 uQ j E p F a3;have aj:0<=∑' k:N,e (k+c):=iz fun k=>H (k+c)
  calc
   (1/(2*ol))*‖∫t:R in(-a)..a,_‖<=(1/(2*ol))*((∑' k:N,e (k+c))*((32+512/d^4)*oj (uQ*b))):=oV (D.trans (oV ai aj)) (by positivity)
   _=(∑' k:N,e (k+c))*i:=by dsimp[i];ring
 rw[G6]
 calc
  ‖m a-(l:C)‖=‖(m a-f a)+(f a-(l:C))‖:=by congr 1;ring
  _<=‖m a-f a‖+‖f a-(l:C)‖:=mr _ _
  _<ε/2+ε/2:=add_lt_add (a6.trans_lt M) a5
  _=ε:=add_halves ε
lemma r7(U:R){b e a:R}(k:1<b)(z:b<=2)(q:0<e)(r:e<=1/4)(h:0<a):‖(((∑n∈ow 0 ⌊oj (U+4*e)⌋₊,(Λ n)*zn e (U-oi (n:R)):R):C))-((1/(2*ol):R):C)*∫t:R in(-a)..a,(-oG oD ((b:C)+(t:C)*I))*z0 U e ((b:C)+(t:C)*I)‖<=(256/(3*ol))*(-oG oD (b:C)).re*oj (U*b)/(e^4*a^3):=by
 let c:R->C:=fun t=>
  (-oG oD ((b:C)+(t:C)*I))*z0 U e ((b:C)+(t:C)*I)
 have o:oN c:=(wD k).mul ((yB U e).continuous.comp (by fun_prop))
 let i:R->C:=fun d=>((1/(2*ol):R):C)*∫t:R in(-d)..d,c t;let A:R:=(256/(3*ol))*(-oG oD (b:C)).re*oj (U*b)/(e^4*a^3);have E:Tendsto (fun d:R=>‖i d-i a‖) atTop (𝓝 ‖(((∑n∈ow 0 ⌊oj (U+4*e)⌋₊,(Λ n)*zn e (U-oi (n:R)):R):C))-i a‖):=((r6 U k z q r).sub lF).norm;refine fj E ?_;filter_upwards[n7 a] with d j;have u:0<=(-oG oD (b:C)).re:=(xJ k 0).2;have B:|b|<=2:=abs_le.mpr ⟨by linarith,z⟩
 have F:=nr (o.intervalIntegrable (μ:=volume) (-d) (-a)) (o.intervalIntegrable (μ:=volume) (-a) d);have G:=nr (o.intervalIntegrable (μ:=volume) (-a) a) (o.intervalIntegrable (μ:=volume) a d);have H:(∫t:R in(-d)..d,c t)-(∫t:R in(-a)..a,c t)=(∫t:R in(-d)..(-a),c t)+(∫t:R in a..d,c t):=by linear_combination-F-G
 let f:R:=(-oG oD (b:C)).re*(256*oj (U*b)/e^4);have D:0<=f:=nl u (by positivity)
 have J:‖∫t:R in a..d,c t‖<=f*(1/(3*a^3)):=by
  have v:oI (fun t:R=>f*((1:R)/t^4)) volume a d:=by refine((ContinuousOn.div m2 (continuousOn_id.pow 4) fun t g=>?_).const_mul f).intervalIntegrable;rw[nE j] at g;exact mR 4 (oZ h g.1).ne'
  have w:∀t∈Ioc a d,‖c t‖<=f*((1:R)/t^4):=by
   intro t g;have p:0<t:=mb h g.1;dsimp[c];rw[nh];have y:=(xJ k t).1;have l:=yP U q r (s:=(b:C)+(t:C)*I) (by simpa using B) (by simpa using p.ne')
   simp only[jO,gy,Gj,Gk,i5,i6,mul_zero,ls,add_zero,gg,F1,mul_one,zero_add,nV p] at l
   calc
    ‖-oG oD ((b:C)+(t:C)*I)‖*‖z0 U e ((b:C)+(t:C)*I)‖<=(-oG oD (b:C)).re*(256*oj (U*b)/(e^4*t^4)):=n3 y l (oY _) u
    _=f*((1:R)/t^4):=by dsimp[f];ring
  have m:=mj j (nt w) v;rw[n0] at m;exact m.trans (oV (xK h j) D)
 have K:‖∫t:R in(-d)..(-a),c t‖<=f*(1/(3*a^3)):=by
  have L:(∫t:R in(-d)..(-a),c t)=∫t:R in a..d,c (-t):=by simp
  rw[L]
  have v:oI (fun t:R=>f*((1:R)/t^4)) volume a d:=by refine((ContinuousOn.div m2 (continuousOn_id.pow 4) fun t g=>?_).const_mul f).intervalIntegrable;rw[nE j] at g;exact mR 4 (oZ h g.1).ne'
  have w:∀t∈Ioc a d,‖c (-t)‖<=f*((1:R)/t^4):=by
   intro t g;have p:0<t:=mb h g.1;dsimp[c];rw[nh];have y:=(xJ k (-t)).1;have l:=yP U q r (s:=(b:C)+((-t:R):C)*I) (by simpa using B) (by simp;linarith)
   simp only[jO,gy,Gj,Gk,i5,i6,mul_zero,ls,add_zero,gg,F1,mul_one,zero_add,kH,nV p] at l
   calc
    ‖-oG oD ((b:C)+((-t:R):C)*I)‖*‖z0 U e ((b:C)+((-t:R):C)*I)‖<=(-oG oD (b:C)).re*(256*oj (U*b)/(e^4*t^4)):=n3 y l (oY _) u
    _=f*((1:R)/t^4):=by dsimp[f];ring
  have m:=mj j (nt w) v;rw[n0] at m;exact m.trans (oV (xK h j) D)
 have M:i d-i a=((1/(2*ol):R):C)*((∫t:R in(-d)..(-a),c t)+(∫t:R in a..d,c t)):=by dsimp[i];rw[<-kq,H]
 rw[M,nh,n5,nN (by positivity)]
 calc
  (1/(2*ol))*‖(∫t:R in(-d)..(-a),c t)+(∫t:R in a..d,c t)‖<=(1/(2*ol))*(f*(1/(3*a^3))+f*(1/(3*a^3))):=oV ((mr _ _).trans (nT K J)) (by positivity)
  _=A:=by dsimp[f,A];ring
lemma vT{a:C}{b M:R}{f:C->C}(c:0<b)(e:oL C f)(g:∀z∈sphere a b,‖f z‖<=M):∀z∈closedBall a b,‖f z‖<=M:=by have h:DiffContOnCl C f (ball a b):=e.differentiableOn.diffContOnCl;intro z d;rw[<-closure_ball a c.ne'] at d;refine kW isBounded_ball h ?_ d;rw[frontier_ball a c.ne'];exact g
lemma r8{a:C}:∀(d:N) {f:C->C} {M:R},oL C f->f a≠0->(∀z∈sphere a 4,‖f z‖<=M)->M<(5/3:R)^d*‖f a‖->∃(j:List C) (g:C->C),(∀b∈j,b∈closedBall a (3/2))/\oL C g/\(∀z∈closedBall a (3/2),g z≠0)/\(5/3:R)^j.length*‖f a‖<=M/\∀z:C,f z=g z*(j.map (fun b=>z-b)).prod:=by
 intro d;induction d with
 |zero=>
  intro f M e _ h k;have W:‖f a‖<=M:=vT (by norm_num) e h a (lW (by norm_num))
  rw[g8,one_mul] at k;linarith
 |succ d ih=>
  intro f M e t h k;by_cases m:∃b∈closedBall a (3/2),f b=0
  ·obtain⟨b,o,p⟩:=m;let c:C->C:=dslope f b
   have u:oL C c:=by rw[<-lA];exact(m8 kM).mpr e.differentiableOn
   have l:∀z:C,f z=(z-b)*c z:=by
    intro z;rcases j7 z b with rfl|q
    ·simp[p]
    ·dsimp[c];rw[jo f q,kg,p,sub_zero,lb _ (sub_ne_zero.mpr q)]
   have X:‖b-a‖<=3/2:=mem_closedBall_iff_norm.mp o
   have v:∀z∈sphere a 4,‖c z‖<=(2/5:R)*M:=by
    intro z i;have Y:‖z-a‖=4:=mem_sphere_iff_norm.mp i
    have y:(5/2:R)<=‖z-b‖:=by
     calc
      (5/2:R)=4-3/2:=by norm_num
      _<=‖z-a‖-‖b-a‖:=by linarith
      _<=‖(z-a)-(b-a)‖:=norm_sub_norm_le _ _
      _=‖z-b‖:=by congr 1;ring
    have A:‖z-b‖*‖c z‖<=M:=by rw[<-nh,<-l z];exact h z i
    have B:=oW y (oY (c z));linarith
   have r:(2/3:R)*‖f a‖<=‖c a‖:=by
    have A:‖f a‖=‖a-b‖*‖c a‖:=by rw[l a,nh]
    have D:‖a-b‖<=3/2:=by rwa[fG]
    have B:=oW D (oY (c a));linarith
   have a0:0<‖f a‖:=norm_pos_iff.mpr t;have E:c a≠0:=norm_pos_iff.mp (by linarith)
   have F:(2/5:R)*M<(5/3:R)^d*‖c a‖:=by
    have G:(2/5:R)*M<(2/5:R)*((5/3:R)^(d+1)*‖f a‖):=js k (by norm_num)
    have a1:(2/5:R)*((5/3:R)^(d+1)*‖f a‖)=(5/3:R)^d*((2/3:R)*‖f a‖):=by rw[pow_succ];ring
    have a2:(5/3:R)^d*((2/3:R)*‖f a‖)<=(5/3:R)^d*‖c a‖:=oV r (by positivity)
    linarith
   obtain⟨s,g,H,J,K,L,P⟩:=ih u E v F;refine⟨b::s,g,?_,J,K,?_,?_⟩
   ·intro w Q;rcases List.mem_cons.mp Q with rfl|S
    ·exact o
    ·exact H w S
   ·simp only[k3,pow_succ];have G:(5/3:R)^s.length*((2/3:R)*‖f a‖)<=(2/5:R)*M:=(oV r (by positivity)).trans L
    linarith
   ·intro z;rw[l z,P z];simp only[mv,kD];ring
  ·have T:∀z∈closedBall a (3/2),f z≠0:=fun z i U=>m ⟨z,i,U⟩;have V:‖f a‖<=M:=vT (by norm_num) e h a (lW (by norm_num))
   refine⟨[],f,by simp,e,T,by simpa using V,fun z=>by simp⟩
lemma r9{a:C}{M:R}{f:C->C}(j:oL C f)(e:f a≠0)(k:∀z∈sphere a 4,‖f z‖<=M):∃(b:List C) (g:C->C),(∀d∈b,d∈closedBall a (3/2))/\oL C g/\(∀z∈closedBall a (3/2),g z≠0)/\(b.length:R)<=(5/2:R)*oi (M/‖f a‖)/\∀z:C,f z=g z*(b.map (fun d=>z-d)).prod:=by
 have h:0<‖f a‖:=norm_pos_iff.mpr e
 have l:∀n:N,1+(2/3:R)*(n:R)<=(5/3:R)^n:=by
  intro n;induction n with
  |zero=>simp
  |succ n ih=>
   rw[pow_succ,mz,l8];nlinarith[n6 (α:=R) n]
 let c:N:=⌊(3/2:R)*(M/‖f a‖)⌋₊+1
 have m:M<(5/3:R)^c*‖f a‖:=by
  have o:(3/2:R)*(M/‖f a‖)<(c:R):=by simpa[c] using nP ((3/2:R)*(M/‖f a‖))
  have i:M/‖f a‖<1+(2/3:R)*(c:R):=by linarith
  exact(g3 h).mp (i.trans_le (l c))
 obtain⟨b,g,p,q,r,s,t⟩:=r8 c j e k m
 have u:(2/5:R)<=oi (5/3:R):=by
  have o:=jZ (by norm_num:(0:R)<3/5)
  have i:oi (3/5:R)=-oi (5/3:R):=by rw[show(3/5:R)=(5/3:R)⁻¹ by norm_num,Real.log_inv]
  linarith
 have v:(b.length:R)<=(5/2:R)*oi (M/‖f a‖):=by
  have w:(5/3:R)^b.length<=M/‖f a‖:=(ny h).mpr s;have y:=n4 (by positivity) w
  rw[mB] at y;have A:=oV u (n6 (α:=R) b.length);linarith
 exact⟨b,g,p,q,r,v,t⟩
lemma ra(b:List C):oL C (fun w:C=>(b.map (fun a=>w-a)).prod):=by
 induction b with
 |nil=>
  simp only[List.map_nil,List.prod_nil];exact i0 1
 |cons a xs ih=>
  simp only[mv,kD];exact(differentiable_id.sub_const a).mul ih
lemma rb{a:List C}{z:C}(b:z∈a):(a.map (fun c=>z-c)).prod=0:=by
 induction a with
 |nil=>simp at b
 |cons c xs ih=>
  simp only[mv,kD];rcases List.mem_cons.mp b with rfl|d
  ·simp
  ·rw[ih d,mul_zero]
lemma rc{g:C->C}(h:oL C g)(d:List C){z:C}(e:g z*(d.map (fun a=>z-a)).prod≠0):oG (fun w:C=>g w*(d.map (fun a=>w-a)).prod) z=oG g z+(d.map (fun a=>(1:C)/(z-a))).sum:=by
 induction d with
 |nil=> simp
 |cons a xs ih=>
  simp only[mv,kD,lC] at e ⊢;let b:C->C:=fun w=>w-a;let c:C->C:=fun w=>g w*(xs.map (fun r=>w-r)).prod;have i:b z≠0:=lu (mY e);have f:c z≠0:=by dsimp[c];intro j;apply e;linear_combination (z-a)*j
  have k:oU C b z:=differentiableAt_id.sub_const a;have l:oU C c z:=(h.differentiableAt).mul (ra xs).differentiableAt;have m:(fun w:C=>g w*((w-a)*(xs.map (fun r=>w-r)).prod))=(fun w=>b w*c w):=by ext w;simp[b,c,Pi.mul_apply];ring
  rw[m,FB z i f k l,ih f]
  have o:oG b z=(1:C)/(z-a):=by dsimp[b];rw[mS,((gL z).sub_const a).deriv]
  rw[o];ring
lemma vU(s:C):oE s=0<->s∈oF:=by
 rw[gb];rcases j7 s 1 with rfl|a
 ·simp[ft]
 ·rw[nO a,f0,inv_eq_zero,sub_eq_zero];simp[a]
lemma rd(t:R):(1/48:R)<=‖oE (((5/4:R):C)+(t:C)*I)‖:=by
 let a:C:=((5/4:R):C)+(t:C)*I;have b:a.re=5/4:=by simp[a]
 have c:a≠1:=by intro h;have:=congrArg Complex.re h;rw[b,fz] at this;norm_num at this
 have d:(1/4:R)<=‖a-1‖:=by
  have e:|(a-1).re|=1/4:=by rw[F0,b,fz];norm_num
  rw[<-e];exact nq (a-1)
 have f:(1/12:R)<=‖oD a‖:=by
  have h:=wu (s:=a) (by rw[b];norm_num) (by rw[b];norm_num)
  rw[b] at h;linarith
 have g:a-1≠0:=sub_ne_zero.mpr c;have i:oE a=(a-1)*oD a:=by rw[nO c,<-mul_assoc,mul_inv_cancel₀ g,one_mul]
 rw[i,nh]
 calc
  (1/48:R)=(1/4:R)*(1/12:R):=by norm_num
  _<=‖a-1‖*‖oD a‖:=n3 d f (by positivity) (oY _)
lemma rf(uQ e:R){k l f i:R}(au:1/2<=k)(X:k<1)(Y:1<l)(av:l<=3/2)(a0:f< i)(aw:i-f<=1)(a1:f≠0)(a2:i≠0)(D:∀z:C,yb k l f i z->z∉oF):∃c:List C,(∀a∈c,a∈oF)/\(c.length:R)<=20*oi (|(f+i)/2|+20)/\z7 (fun z:C=>(-oG oD z)*z0 uQ e z) k l f i=(if(1:C)∈Ioo k l ×ℂ Ioo f i then 2*(ol:C)*I*z0 uQ e 1 else 0)-(c.map (fun a=>
 if a∈Ioo k l ×ℂ Ioo f i then 2*(ol:C)*I*z0 uQ e a else 0)).sum:=by
 have m:k<=l:=kA (mb X Y)
 have o:f<=i:=a0.le
 set b:R:=(f+i)/2
 let d:C:=((5/4:R):C)+(b:C)*I
 have E:d.re=5/4:=by simp[d]
 have F:d.im=b:=by simp[d]
 have a3:(1/48:R)<=‖oE d‖:=rd b
 have G:oE d≠0:=norm_pos_iff.mp (by linarith)
 let M:R:=5*(|b|+16)^5
 have a4:∀z∈sphere d 4,‖oE z‖<=M:=by
  intro z j;have H:‖z-d‖=4:=mem_sphere_iff_norm.mp j
  have a5:|z.re-5/4|<=4:=by
   calc
    |z.re-5/4|=|(z-d).re|:=by simp[E]
    _<=‖z-d‖:=nq _
    _=4:=H
  have ax:|z.im-b|<=4:=by
   calc
    |z.im-b|=|(z-d).im|:=by simp[F]
    _<=‖z-d‖:=nx _
    _=4:=H
  rw[F6] at a5
  have ay:|z.im|+12<=|b|+16:=by have J:|z.im|-|b|<=|z.im-b|:=jk z.im b;linarith
  calc
   ‖oE z‖<=5*(|z.im|+12)^5:=xE (by linarith) (by linarith)
   _<=5*(|b|+16)^5:=by gcongr
 obtain⟨c,g,az,t,a6,aA,u⟩:=r9 differentiable_riemannZeta₁ G a4
 have K:∀a∈c,a∈oF:=by intro a p;rw[<-vU,u a,rb p,mul_zero]
 have a7:(c.length:R)<=20*oi (|b|+20):=by
  have L:0<M:=by dsimp[M];positivity
  have a8:0<M/‖oE d‖:=lS L (norm_pos_iff.mpr G);have a9:(20:R)<=|b|+20:=by linarith[mi b]
  have aa:(240:R)<=(|b|+20)^3:=(by norm_num:(240:R)<=20^3).trans (oX (by norm_num) a9 3)
  have ab:M/‖oE d‖<=(|b|+20)^8:=by
   calc
    M/‖oE d‖<=M/(1/48:R):=ng L.le (by norm_num) a3
    _=240*(|b|+16)^5:=by dsimp[M];ring
    _<=(|b|+20)^3*(|b|+20)^5:=n3 aa (oX (by positivity) (by linarith) 5) (by positivity) (by positivity)
    _=(|b|+20)^8:=by ring
  have P:=n4 a8 ab;rw[mB] at P;push_cast at P;linarith
 have v:¬yb k l f i (1:C):=by
  rintro(⟨_,h|h⟩|⟨_,h|h⟩)<;>simp at h
  ·exact a1 h.symm
  ·exact a2 h.symm
  ·linarith
  ·linarith
 have Q:∀a∈c,¬yb k l f i a:=fun a p ac=>D a ac (K a p)
 have q:oL C (z0 uQ e):=yB uQ e
 have ad:oE=fun w:C=>g w*(c.map (fun a=>w-a)).prod:=funext u
 have ae:∀z:C,yb k l f i z->(-oG oD z)*z0 uQ e z=(z0 uQ e z/(z-1)-(c.map (fun a=>z0 uQ e z/(z-a))).sum)-oG g z*z0 uQ e z:=by
  intro z j;have y:z≠1:=fun h=>v (h ▸ j);have af:oD z≠0:=D z j
  have ag:oE z≠0:=fun ah=>
   af ((vU z).mp ah)
  have ai:z-1≠0:=sub_ne_zero.mpr y
  have aj:oG oD z=-(z-1)⁻¹+oG oE z:=by rw[mS,mS,lO y,nO y];field_simp[inv_ne_zero ai,ag]
  have ak:g z*(c.map (fun a=>z-a)).prod≠0:=by rwa[<-u z]
  have al:oG oE z=oG g z+(c.map (fun a=>(1:C)/(z-a))).sum:=by rw[ad];exact rc t c ak
  have am:(c.map (fun a=>(1:C)/(z-a))).sum*z0 uQ e z=(c.map (fun a=>z0 uQ e z/(z-a))).sum:=by
   clear*-;induction c with
   |nil=>simp
   |cons r rs ih=>
    simp only[mv,lC];rw[add_mul,ih,one_div_mul_eq_div]
  rw[aj,al]
  have an:(-(-(z-1)⁻¹+(oG g z+(c.map (fun a=>(1:C)/(z-a))).sum)))*z0 uQ e z=z0 uQ e z/(z-1)-(c.map (fun a=>(1:C)/(z-a))).sum*z0 uQ e z-oG g z*z0 uQ e z:=by rw[div_eq_mul_inv];ring
  rw[an,am]
 have T:oK C (fun z:C=>oG g z*z0 uQ e z) (Icc k l ×ℂ Icc f i):=by
  have ao:oK C (fun z:C=>oH g z/g z) (ball d (3/2)):=((t.differentiableOn (s:=ball d (3/2))).deriv isOpen_ball).div t.differentiableOn (fun z j=>a6 z (kr j))
  have ap:Icc k l ×ℂ Icc f i⊆ball d (3/2):=by
   intro z ⟨⟨aB,aC⟩,⟨aD,aE⟩⟩;rw[lw]
   have aF:‖z-d‖^2<(3/2:R)^2:=by
    rw[jy,mX];have J:(z-d).re=z.re-5/4:=by simp[E]
    have aq:(z-d).im=z.im-b:=by simp[F]
    rw[J,aq];have aG:(z.re-5/4)*(z.re-5/4)<=(3/4:R)^2:=by nlinarith
    have aH:(z.im-b)*(z.im-b)<=(1/2:R)^2:=by dsimp[b];nlinarith
    linarith
   nlinarith[oY (z-d)]
  have ar:(fun z:C=>oG g z*z0 uQ e z)=fun z:C=>(oH g z/g z)*z0 uQ e z:=by ext z;rw[mS]
  rw[ar];exact(ao.mono ap).mul q.differentiableOn
 have U:zr (fun z:C=>z0 uQ e z/(z-1)) k l f i:=yu (S:={z:C|z≠1}) (q.continuous.continuousOn.div (continuousOn_id.sub m2) fun z j=>sub_ne_zero.mpr j) (fun z j A=>v (A ▸ j))
 have B:∀a∈c,zr (fun z:C=>z0 uQ e z/(z-a)) k l f i:=fun a p=>
  yu (S:={z:C|z≠a})
   (q.continuous.continuousOn.div (continuousOn_id.sub m2) fun z j=>sub_ne_zero.mpr j)
   (fun z j A=>Q a p (A ▸ j))
 have as:zr (fun z:C=>oG g z*z0 uQ e z) k l f i:=by
  refine yu T.continuousOn fun z j=>?_;rcases j with⟨V,rfl|rfl⟩|⟨W,rfl|rfl⟩
  ·exact⟨V,⟨nM,o⟩⟩
  ·exact⟨V,⟨o,nM⟩⟩
  ·exact⟨⟨nM,m⟩,W⟩
  ·exact⟨⟨m,nM⟩,W⟩
 refine⟨c,K,a7,?_⟩
 rw[wB m o ae,
  vK m o (sO U (wA c _ B)) as,
  xa m o T,sub_zero,
  vK m o U (wA c _ B),
  vN q m o v,
  sP c _ m o B]
 congr 2
 exact List.map_congr_left fun a p=>
  vN q m o (Q a p)
lemma rg{M:N}(t:N->R)(q:∀k<M,t k<t (k+1)){a:R}(r:∀j≤M,t j≠a)(c:C):(∑k∈ov M,if t k<a/\a<t (k+1) then c else 0)=if t 0<a/\a<t M then c else 0:=by
 have s:∀j k:N,j<=k->k<=M->t j<=t k:=by
  intro j k u D;obtain⟨m,rfl⟩:=kf u;induction m with
  |zero=>exact nM
  |succ m ih=>exact(ih (hI j m) (by omega)).trans (q (j+m) (by omega)).le
 suffices h:∀m≤M,(∑k∈ov m,if t k<a/\a<t (k+1) then c else 0)=if t 0<a/\a<t m then c else 0 from h M nM;intro m E;induction m with
 |zero=>
  have v:¬(t 0<a/\a<t 0):=fun⟨w,y⟩=>FX a (mb y w);simp[v]
 |succ m ih=>
  rw[nz,ih (by omega)]
  have z:t 0<=t m:=s 0 m (G2 m) (by omega)
  have A:t m<t (m+1):=q m (by omega)
  rcases gF (r m (by omega)) with g|i
  ·have d:¬(t 0<a/\a<t m):=fun⟨_,h⟩=>not_lt_of_gt g h;have B:t 0<a:=jS z g;by_cases b:a<t (m+1)
   ·have l:t m<a/\a<t (m+1):=⟨g,b⟩;have o:t 0<a/\a<t (m+1):=⟨B,b⟩;rw[if_neg d,if_pos l,if_pos o,zero_add]
   ·have e:¬(t m<a/\a<t (m+1)):=fun⟨_,h⟩=>b h;have p:¬(t 0<a/\a<t (m+1)):=fun⟨_,h⟩=>b h;rw[if_neg d,if_neg e,if_neg p,add_zero]
  ·have e:¬(t m<a/\a<t (m+1)):=fun⟨h,_⟩=>not_lt_of_gt i h;have b:a<t (m+1):=mb i A;by_cases f:t 0<a
   ·have l:t 0<a/\a<t m:=⟨f,i⟩;have o:t 0<a/\a<t (m+1):=⟨f,b⟩;rw[if_pos l,if_neg e,if_pos o,add_zero]
   ·have d:¬(t 0<a/\a<t m):=fun⟨h,_⟩=>f h;have p:¬(t 0<a/\a<t (m+1)):=fun⟨h,_⟩=>f h;rw[if_neg d,if_neg e,if_neg p,add_zero]
lemma rh{α:Type*}[DecidableEq α](l:List α)(a:α->R)(e:∀x∈l,0<=a x):(l.map a).sum<=(l.length:R)*∑x∈l.toFinset,a x:=by
 induction l with
 |nil=>simp
 |cons x xs ih=>
  simp only[mv,lC,k3,List.toFinset_cons,mz,l8];have f:0<=a x:=e x md;have c:∀y∈xs,0<=a y:=fun y b=>e y (nQ x b);have g:=ih c;by_cases d:x∈xs.toFinset
  ·rw[Finset.insert_eq_of_mem d];have h:a x<=∑y∈xs.toFinset,a y:=Finset.single_le_sum (fun y b=>c y (List.mem_toFinset.mp b)) d;linarith
  ·rw[Finset.sum_insert d];have i:0<=∑y∈xs.toFinset,a y:=nS fun y b=>c y (List.mem_toFinset.mp b);have j:(0:R)<=(xs.length:R):=n6 _;nlinarith
lemma ri{uQ f e h c B_cut B_vert:R}(ai:0<=uQ)(T:0<f)(ac:f<=1/4)(U:1/2<=e)(aj:e<1)(ad:1<h)(aU:h<=3/2)(bR:20<=c)(ae:0<=B_cut)(aV:0<=B_vert)(aJ:∀d∈oF,d.re∈Icc (1/2:R) 2->d.im≠c/\d.im≠-c)(aK:∀d∈oF,|d.im|<=c->d.re≠e)(aL:∀σ∈Icc (1/2:R) 2,‖oG oD ((σ:C)+I*(c:C))‖<=B_cut/\‖oG oD ((σ:C)-I*(c:C))‖<=B_cut)(aW:∀t∈Icc (-c) c,‖oG oD ((e:C)+I*(t:C))‖<=B_vert):∃B:Finset C,(∀d∈B,d∈oF/\(5/8:R)<=d.re/\|d.im|<=c)/\‖((1/(2*ol):R):C)*(∫t:R in(-c)..c,(-oG oD ((h:C)+(t:C)*I))*z0 uQ f ((h:C)+(t:C)*I))-z0 uQ f 1‖<=1600*c*oi (c+20)*oj (uQ*(5/8))+320*oi (c+20)*(∑d∈B,oj (uQ*d.re))+256*B_cut*oj (uQ*h)/(ol*f^4*c^4)+16*c*B_vert*oj (uQ*e)/ol:=by
 have V:0<c:=by linarith
 have aM:e<=h:=kA (mb aj ad);have aX:-c<=c:=by linarith
 have X:((Icc (1/2:R) 2 ×ℂ Icc (-c) c)∩oF).Finite:=(isCompact_Icc.reProdIm jC).inter_riemannZetaZeros_finite;let ak:Finset C:=X.toFinset;let Y:Finset R:=insert (0:R) (ak.image Complex.im);let M:N:=4*⌈c⌉₊+4;have aY:1<=M:=by dsimp[M];omega
 have aN:(0:R)<(M:R):=by exact_mod_cast (show 0<M by omega)
 have bS:4*c<(M:R):=by
  have aZ:c<=(⌈c⌉₊:R):=f1 c;have b0:(M:R)=4*(⌈c⌉₊:R)+4:=by dsimp[M];push_cast;ring
  linarith
 have bT:(M:R)<=5*c:=by
  have aZ:(⌈c⌉₊:R)<c+1:=j3 V.le;have b0:(M:R)=4*(⌈c⌉₊:R)+4:=by dsimp[M];push_cast;ring
  linarith
 let o:R:=2*c/(M:R);have bU:0<o:=by dsimp[o];positivity
 have bV:o<1/2:=by dsimp[o];rw[g3 aN];linarith
 have al:0<o/2:=by positivity
 let u:N->R:=fun j=>-c+(j:R)*o
 let t:N->R:=fun j=>
  if j=0 then-c
  else if j=M then c
  else Classical.choose (x9 (a:=u j) (W:=o/2) al Y)
 have a0:t 0=-c:=by simp[t]
 have a1:t M=c:=by
  have b1:M≠0:=by omega
  simp[t,b1]
 have aO:∀j≤M,u j<=t j/\t j<=u j+o/2:=by
  intro j K;by_cases L:j=0
  ·subst L;simp[t,u];linarith
  by_cases a2:j=M
  ·subst a2;have b2:u M=c:=by dsimp[u,o];field_simp[aN.ne'];ring
   simp[t,L,b2];linarith
  ·simp only[t,L,a2,↓reduceIte];exact(Classical.choose_spec (x9 (a:=u j) (W:=o/2) al Y)).1
 have a3:∀k<M,t k<t (k+1)/\t (k+1)-t k<=1:=by
  intro k i;obtain⟨bW,bX⟩:=aO k i.le;obtain⟨bY,bZ⟩:=aO (k+1) (jN i);have c0:u (k+1)=u k+o:=by dsimp[u];push_cast;ring
  constructor<;>linarith
 have af:∀j≤M,-c<=t j/\t j<=c:=by
  intro j K
  have ag:∀a b:N,a<=b->b<=M->t a<=t b:=by
   intro a b am b3;obtain⟨m,rfl⟩:=kf am;induction m with
   |zero=>exact nM
   |succ m ih=>exact(ih (hI a m) (by omega)).trans (a3 (a+m) (by omega)).1.le
  exact⟨a0 ▸ ag 0 j (G2 j) K,a1 ▸ ag j M K nM⟩
 have an:∀j≤M,t j∉Y:=by
  intro j K a4;by_cases L:j=0
  ·subst L;rw[a0] at a4;rcases Finset.mem_insert.mp a4 with ao|ap
   ·linarith
   ·obtain⟨d,aq,ar⟩:=Finset.mem_image.mp ap;obtain⟨⟨as,_⟩,au⟩:=X.mem_toFinset.mp aq;exact(aJ d au as).2 ar
  by_cases a2:j=M
  ·subst a2;rw[a1] at a4;rcases Finset.mem_insert.mp a4 with ao|ap
   ·linarith
   ·obtain⟨d,aq,ar⟩:=Finset.mem_image.mp ap;obtain⟨⟨as,_⟩,au⟩:=X.mem_toFinset.mp aq;exact(aJ d au as).1 ar
  ·have aP:=(Classical.choose_spec (x9 (a:=u j) (W:=o/2) al Y)).2 (t j) a4;simp only[t,L,a2,↓reduceIte] at aP;rw[ls,j8] at aP;have c1:0<(o/2)/(2*((Y.card:R)+1)):=by positivity
   linarith
 have av:∀j≤M,t j≠0:=fun j K ao=>
  an j K (ao ▸ fH 0 _)
 let g:C->C:=fun z=>(-oG oD z)*z0 uQ f z
 have aQ:∀k:N,k<M->∃a5:List C,(∀d∈a5,d∈oF)/\(a5.length:R)<=20*oi (c+20)/\z7 g e h (t k) (t (k+1))=(if(1:C)∈Ioo e h ×ℂ Ioo (t k) (t (k+1)) then 2*(ol:C)*I*z0 uQ f 1 else 0)-(a5.map (fun d=>
  if d∈Ioo e h ×ℂ Ioo (t k) (t (k+1)) then 2*(ol:C)*I*z0 uQ f d else 0)).sum:=by
  intro k i
  obtain⟨b4,b5⟩:=a3 k i
  obtain⟨c2,_⟩:=af k i.le
  obtain⟨_,c3⟩:=af (k+1) (jN i)
  have b6:∀z:C,yb e h (t k) (t (k+1)) z->z∉oF:=by
   intro z E P;rcases E with⟨J,Q|Q⟩|⟨Q,J|J⟩
   ·have aw:z∈ak:=X.mem_toFinset.mpr ⟨⟨⟨U.trans J.1,J.2.trans (by linarith)⟩,⟨by linarith,by linarith⟩⟩,P⟩
    exact an k i.le (ip (Q ▸ mU Complex.im aw))
   ·have aw:z∈ak:=X.mem_toFinset.mpr ⟨⟨⟨U.trans J.1,J.2.trans (by linarith)⟩,⟨by linarith,by linarith⟩⟩,P⟩
    exact an (k+1) (jN i) (ip (Q ▸ mU Complex.im aw))
   ·exact aK z P (abs_le.mpr ⟨by linarith[Q.1],by linarith[Q.2]⟩) J
   ·exact n9 (by linarith) P
  obtain⟨a5,b7,b8,b9⟩:= rf uQ f U aj ad aU b4 b5 (av k i.le) (av (k+1) (jN i)) b6
  have c4:|(t k+t (k+1))/2|<=c:=abs_le.mpr ⟨by linarith,by linarith⟩
  have c5:oi (|(t k+t (k+1))/2|+20)<=oi (c+20):=n4 (by positivity) (by linarith)
  exact⟨a5,b7,b8.trans (by linarith),b9⟩
 let v:N->List C:=fun k=>
  if i:k<M then Classical.choose (aQ k i) else[]
 have ax:∀k<M,(∀d∈v k,d∈oF)/\((v k).length:R)<=20*oi (c+20)/\z7 g e h (t k) (t (k+1))=(if(1:C)∈Ioo e h ×ℂ Ioo (t k) (t (k+1)) then 2*(ol:C)*I*z0 uQ f 1 else 0)-((v k).map (fun d=>
  if d∈Ioo e h ×ℂ Ioo (t k) (t (k+1)) then 2*(ol:C)*I*z0 uQ f d else 0)).sum:=by
  intro k i
  dsimp[v]
  rw[dif_pos i]
  exact Classical.choose_spec (aQ k i)
 have ba:oM (fun y:R=>g ((h:C)+(y:C)*I)) (Icc (t 0) (t M)):=((wD ad).mul ((yB uQ f).continuous.comp (by fun_prop))).continuousOn
 have bb:oM (fun y:R=>g ((e:C)+(y:C)*I)) (Icc (t 0) (t M)):=by
  rw[a0,a1];have bc:oM (oG oD) {z:C|z.re=e/\z.im∈Icc (-c) c}:=vS (fun z E S=>by rw[S] at E;norm_num at E;linarith[E.1]) (fun z E P=>aK z P (abs_le.mpr E.2) E.1)
  have bd:oM (fun y:R=>-oG oD ((e:C)+(y:C)*I)) (Icc (-c) c):=(bc.comp (by fun_prop) fun y a6=>⟨by simp,by simpa using a6⟩).neg
  exact bd.mul (((yB uQ f).continuous.comp (by fun_prop)).continuousOn)
 have ay:z7 g e h (-c) c=2*(ol:C)*I*z0 uQ f 1-∑k∈ov M,((v k).map (fun d=>
  if d∈Ioo e h ×ℂ Ioo (t k) (t (k+1)) then 2*(ol:C)*I*z0 uQ f d else 0)).sum:=by
  rw[<-a0,<-a1,<-sS aY t (fun k i=>(a3 k i).1.le) ba bb]
  have be:(∑k∈ov M,z7 g e h (t k) (t (k+1)))=∑k∈ov M,((if(1:C)∈Ioo e h ×ℂ Ioo (t k) (t (k+1)) then 2*(ol:C)*I*z0 uQ f 1 else 0)-((v k).map (fun d=>
   if d∈Ioo e h ×ℂ Ioo (t k) (t (k+1)) then 2*(ol:C)*I*z0 uQ f d else 0)).sum):=
   n1 rfl fun k i=>(ax k (Finset.mem_range.mp i)).2.2
  rw[be,iK]
  congr 1
  have bf:∀k:N,((1:C)∈Ioo e h ×ℂ Ioo (t k) (t (k+1)))<->(t k<0/\0<t (k+1)):=by intro k;simp[Complex.mem_reProdIm,aj,ad]
  simp_rw[bf]
  rw[rg t (fun k i=>(a3 k i).1) av,a0,a1]
  have bg:-c<0/\0<c:=⟨by linarith,V⟩
  rw[if_pos bg]
 let l:N->List C:=fun k=>
  (v k).filter (fun d=>decide (d∈Ioo e h ×ℂ Ioo (t k) (t (k+1))))
 have bh:∀k:N,((v k).map (fun d=>
  if d∈Ioo e h ×ℂ Ioo (t k) (t (k+1)) then 2*(ol:C)*I*z0 uQ f d else 0)).sum=
  (2*(ol:C)*I)*((l k).map (z0 uQ f)).sum:=by
  intro k
  dsimp[l]
  induction(v k) with
  |nil=>simp
  |cons r rs ih=>
   by_cases az:r∈Ioo e h ×ℂ Ioo (t k) (t (k+1))
   ·simp[az,ih,mul_add]
   ·simp[az,ih]
 simp_rw[bh,<-nF] at ay;have aR:(2*(ol:C)*I)≠0:=je (je iC (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
 have bi:((1/(2*ol):R):C)*(∫y:R in(-c)..c,g ((h:C)+(y:C)*I))-z0 uQ f 1=-(∑k∈ov M,((l k).map (z0 uQ f)).sum)-((∫x:R in e..h,g ((x:C)+((-c:R):C)*I))-(∫x:R in e..h,g ((x:C)+(c:C)*I))-I*(∫y:R in(-c)..c,g ((e:C)+(y:C)*I)))/(2*(ol:C)*I):=by
  unfold z7 at ay;have bj:(ol:C)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have bk:(2*(ol:C)*I)*(((1/(2*ol):R):C)*(∫y:R in(-c)..c,g ((h:C)+(y:C)*I))-z0 uQ f 1)=(2*(ol:C)*I)*(-(∑k∈ov M,((l k).map (z0 uQ f)).sum)-((∫x:R in e..h,g ((x:C)+((-c:R):C)*I))-(∫x:R in e..h,g ((x:C)+(c:C)*I))-I*(∫y:R in(-c)..c,g ((e:C)+(y:C)*I)))/(2*(ol:C)*I)):=by
   have S:(2*(ol:C)*I)*((1/(2*ol):R):C)=I:=by push_cast;field_simp[bj]
   have bl:(2*(ol:C)*I)*(((∫x:R in e..h,g ((x:C)+((-c:R):C)*I))-(∫x:R in e..h,g ((x:C)+(c:C)*I))-I*(∫y:R in(-c)..c,g ((e:C)+(y:C)*I)))/(2*(ol:C)*I))=(∫x:R in e..h,g ((x:C)+((-c:R):C)*I))-(∫x:R in e..h,g ((x:C)+(c:C)*I))-I*(∫y:R in(-c)..c,g ((e:C)+(y:C)*I)):=lb _ aR
   calc
    (2*(ol:C)*I)*(((1/(2*ol):R):C)*(∫y:R in(-c)..c,g ((h:C)+(y:C)*I))-z0 uQ f 1)=((2*(ol:C)*I)*((1/(2*ol):R):C))*(∫y:R in(-c)..c,g ((h:C)+(y:C)*I))-(2*(ol:C)*I)*z0 uQ f 1:=by ring
    _=I*(∫y:R in(-c)..c,g ((h:C)+(y:C)*I))-(2*(ol:C)*I)*z0 uQ f 1:=by rw[S]
    _=-(2*(ol:C)*I)*(∑k∈ov M,((l k).map (z0 uQ f)).sum)-((∫x:R in e..h,g ((x:C)+((-c:R):C)*I))-(∫x:R in e..h,g ((x:C)+(c:C)*I))-I*(∫y:R in(-c)..c,g ((e:C)+(y:C)*I))):=by linear_combination ay
    _=(2*(ol:C)*I)*(-(∑k∈ov M,((l k).map (z0 uQ f)).sum))-(2*(ol:C)*I)*(((∫x:R in e..h,g ((x:C)+((-c:R):C)*I))-(∫x:R in e..h,g ((x:C)+(c:C)*I))-I*(∫y:R in(-c)..c,g ((e:C)+(y:C)*I)))/(2*(ol:C)*I)):=by rw[bl];ring
    _=_:=(kq _ _ _).symm
  exact gK aR bk
 have bm:‖∫x:R in e..h,g ((x:C)+((-c:R):C)*I)‖<=256*B_cut*oj (uQ*h)/(f^4*c^4):=by
  have a7:∀x∈Set.uIoc e h,‖g ((x:C)+((-c:R):C)*I)‖<=256*B_cut*oj (uQ*h)/(f^4*c^4):=by
   intro x p;rw[mK aM] at p;dsimp[g];rw[nh,lB];have a8:((x:C)+((-c:R):C)*I)=(x:C)-I*(c:C):=by push_cast;ring
   have a9:‖oG oD ((x:C)+((-c:R):C)*I)‖<=B_cut:=by rw[a8];exact(aL x ⟨U.trans p.1.le,p.2.trans (by linarith)⟩).2
   have H:=yP uQ T ac (s:=(x:C)+((-c:R):C)*I) (by simp;exact abs_le.mpr ⟨by linarith[p.1],by linarith[p.2]⟩) (by simp;linarith)
   simp only[jO,gy,Gj,Gk,i5,i6,mul_zero,ls,add_zero,gg,F1,mul_one,zero_add,kH,nV V] at H;have bn:oj (uQ*x)<=oj (uQ*h):=Real.exp_le_exp.mpr (oV p.2 ai)
   calc
    ‖oG oD ((x:C)+((-c:R):C)*I)‖*‖z0 uQ f ((x:C)+((-c:R):C)*I)‖<=B_cut*(256*oj (uQ*x)/(f^4*c^4)):=n3 a9 H (oY _) ae
    _<=B_cut*(256*oj (uQ*h)/(f^4*c^4)):=oV (ns (by linarith) (by positivity)) ae
    _=256*B_cut*oj (uQ*h)/(f^4*c^4):=by ring
  calc
   ‖∫x:R in e..h,g ((x:C)+((-c:R):C)*I)‖<=(256*B_cut*oj (uQ*h)/(f^4*c^4))*|h-e|:=n8 a7
   _<=(256*B_cut*oj (uQ*h)/(f^4*c^4))*1:=by
    rw[nk (by linarith)]
    exact oV (by linarith) (by positivity)
   _=256*B_cut*oj (uQ*h)/(f^4*c^4):=mul_one _
 have bo:‖∫x:R in e..h,g ((x:C)+(c:C)*I)‖<=256*B_cut*oj (uQ*h)/(f^4*c^4):=by
  have a7:∀x∈Set.uIoc e h,‖g ((x:C)+(c:C)*I)‖<=256*B_cut*oj (uQ*h)/(f^4*c^4):=by
   intro x p;rw[mK aM] at p;dsimp[g];rw[nh,lB];have a8:((x:C)+(c:C)*I)=(x:C)+I*(c:C):=by ring
   have a9:‖oG oD ((x:C)+(c:C)*I)‖<=B_cut:=by rw[a8];exact(aL x ⟨U.trans p.1.le,p.2.trans (by linarith)⟩).1
   have H:=yP uQ T ac (s:=(x:C)+(c:C)*I) (by simp;exact abs_le.mpr ⟨by linarith[p.1],by linarith[p.2]⟩) (by simp;linarith)
   simp only[jO,gy,Gj,Gk,i5,i6,mul_zero,ls,add_zero,gg,F1,mul_one,zero_add,nV V] at H;have bn:oj (uQ*x)<=oj (uQ*h):=Real.exp_le_exp.mpr (oV p.2 ai)
   calc
    ‖oG oD ((x:C)+(c:C)*I)‖*‖z0 uQ f ((x:C)+(c:C)*I)‖<=B_cut*(256*oj (uQ*x)/(f^4*c^4)):=n3 a9 H (oY _) ae
    _<=B_cut*(256*oj (uQ*h)/(f^4*c^4)):=oV (ns (by linarith) (by positivity)) ae
    _=256*B_cut*oj (uQ*h)/(f^4*c^4):=by ring
  calc
   ‖∫x:R in e..h,g ((x:C)+(c:C)*I)‖<=(256*B_cut*oj (uQ*h)/(f^4*c^4))*|h-e|:=n8 a7
   _<=(256*B_cut*oj (uQ*h)/(f^4*c^4))*1:=by
    rw[nk (by linarith)]
    exact oV (by linarith) (by positivity)
   _=256*B_cut*oj (uQ*h)/(f^4*c^4):=mul_one _
 have bp:‖∫y:R in(-c)..c,g ((e:C)+(y:C)*I)‖<=32*c*B_vert*oj (uQ*e):=by
  have a7:∀y∈Set.uIoc (-c) c,‖g ((e:C)+(y:C)*I)‖<=16*B_vert*oj (uQ*e):=by
   intro y a6;rw[mK aX] at a6;dsimp[g];rw[nh,lB];have a8:((e:C)+(y:C)*I)=(e:C)+I*(y:C):=by ring
   have a9:‖oG oD ((e:C)+(y:C)*I)‖<=B_vert:=by rw[a8];exact aW y ⟨a6.1.le,a6.2⟩
   have H:=xI uQ T ac (s:=(e:C)+(y:C)*I) (by simp;exact abs_le.mpr ⟨by linarith,by linarith⟩)
   have bq:(((e:C)+(y:C)*I)).re=e:=by simp
   rw[bq] at H
   calc
    ‖oG oD ((e:C)+(y:C)*I)‖*‖z0 uQ f ((e:C)+(y:C)*I)‖<=B_vert*(16*oj (uQ*e)):=n3 a9 H (oY _) aV
    _=16*B_vert*oj (uQ*e):=by ring
  calc
   ‖∫y:R in(-c)..c,g ((e:C)+(y:C)*I)‖<=(16*B_vert*oj (uQ*e))*|c-(-c)|:=n8 a7
   _=32*c*B_vert*oj (uQ*e):=by
    rw[show c-(-c)=2*c by ring,nV (by positivity)]
    ring
 let A:N->Finset C:=fun k=>
  ((l k).filter (fun d=>decide ((5/8:R)<=d.re))).toFinset
 let B:Finset C:=(ov M).biUnion A
 have aA:∀k<M,∀d∈A k,d∈oF/\(5/8:R)<=d.re/\t k<d.im/\d.im<t (k+1):=by intro k i d q;rw[FE,gl,f5] at q;obtain⟨aa,br⟩:=q;dsimp[l] at aa;rw[gl,f5] at aa;exact⟨(ax k i).1 d aa.1,br,aa.2.2.1,aa.2.2.2⟩
 have bs:∀d∈B,d∈oF/\(5/8:R)<=d.re/\|d.im|<=c:=by intro d q;obtain⟨k,aB,bt⟩:=Finset.mem_biUnion.mp q;have i:k<M:=Finset.mem_range.mp aB;obtain⟨E,ah,c6,c7⟩:=aA k i d bt;obtain⟨c8,_⟩:=af k i.le;obtain⟨_,c9⟩:=af (k+1) (jN i);exact⟨E,ah,abs_le.mpr ⟨by linarith,by linarith⟩⟩
 have bu:Set.PairwiseDisjoint (ov M:Set N) A:=by
  intro aC aD aE aF bv;rw[jX,l4] at aD aF;rw[Function.onFun,jU];intro d bw bx;obtain⟨_,_,ca,cb⟩:=aA aC aD d bw;obtain⟨_,_,cc,cd⟩:=aA aE aF d bx
  have aS:∀a b:N,a<=b->b<=M->t a<=t b:=by
   intro a b am b3;obtain⟨m,rfl⟩:=kf am;induction m with
   |zero=>exact nM
   |succ m ih=>exact(ih (hI a m) (by omega)).trans (a3 (a+m) (by omega)).1.le
  rcases gF bv with aG|bz
  ·have ag:=aS (aC+1) aE aG aF.le;linarith
  ·have ag:=aS (aE+1) aC bz aD.le;linarith
 have bA:∀k∈ov M,‖((l k).map (z0 uQ f)).sum‖<=320*oi (c+20)*oj (uQ*(5/8))+320*oi (c+20)*(∑d∈A k,oj (uQ*d.re)):=by
  intro k aB;have i:k<M:=Finset.mem_range.mp aB;have aT:((v k).length:R)<=20*oi (c+20):=(ax k i).2.1;have bB:0<=oi (c+20):=nC (by linarith)
  have bC:∀d∈l k,‖z0 uQ f d‖<=16*oj (uQ*d.re):=by intro d q;dsimp[l] at q;rw[gl,f5] at q;exact xI uQ T ac (abs_le.mpr ⟨by linarith[q.2.1.1],by linarith[q.2.1.2]⟩)
  have bD:∀D:List C,(∀d∈D,‖z0 uQ f d‖<=16*oj (uQ*d.re))->‖(D.map (z0 uQ f)).sum‖<=(D.map (fun d=>16*oj (uQ*d.re))).sum:=by
   intro D;induction D with
   |nil=>simp
   |cons r rs ih=>
    intro ab;simp only[mv,lC];exact(mr _ _).trans (nT (ab r md) (ih fun w aH=>ab w (nQ r aH)))
  have ce:=bD (l k) bC;let F:List C:=(l k).filter (fun d=>decide ((5/8:R)<=d.re));let G:List C:=(l k).filter (fun d=>!decide ((5/8:R)<=d.re))
  have cf:((l k).map (fun d=>16*oj (uQ*d.re))).sum=(G.map (fun d=>16*oj (uQ*d.re))).sum+(F.map (fun d=>16*oj (uQ*d.re))).sum:=by
   dsimp[G,F];clear*-;induction(l k) with
   |nil=>simp
   |cons r rs ih=>
    by_cases ah:(5/8:R)<=r.re
    ·simp[ah,ih];ring
    ·simp[ah,ih];ring
  have cg:(G.map (fun d=>16*oj (uQ*d.re))).sum<=320*oi (c+20)*oj (uQ*(5/8)):=by
   have bE:∀d∈G,16*oj (uQ*d.re)<=16*oj (uQ*(5/8)):=by
    intro d q;dsimp[G] at q;rw[gl] at q;have aG:d.re<5/8:=by simpa using q.2
    exact oV (Real.exp_le_exp.mpr (oV aG.le ai)) (by norm_num)
   have bF:∀D:List C,(∀d∈D,16*oj (uQ*d.re)<=16*oj (uQ*(5/8)))->(D.map (fun d=>16*oj (uQ*d.re))).sum<=(D.length:R)*(16*oj (uQ*(5/8))):=by
    intro D;induction D with
    |nil=>simp
    |cons r rs ih=>
     intro ab;simp only[mv,lC,k3,mz,l8];have az:=ab r md;have ch:=ih fun w aH=>ab w (nQ r aH);linarith
   have bG:=bF G bE
   have bH:(G.length:R)<=20*oi (c+20):=by have aI:G.length<=(v k).length:=(jG _ _).trans (jG _ _);exact(Nat.cast_le.mpr aI).trans aT
   calc
    (G.map (fun d=>16*oj (uQ*d.re))).sum<=(20*oi (c+20))*(16*oj (uQ*(5/8))):=bG.trans (oW bH (by positivity))
    _=320*oi (c+20)*oj (uQ*(5/8)):=by ring
  have ci:(F.map (fun d=>16*oj (uQ*d.re))).sum<=320*oi (c+20)*(∑d∈A k,oj (uQ*d.re)):=by
   have S:=rh F (fun d=>16*oj (uQ*d.re)) (fun _ _=>by positivity)
   have bI:(F.length:R)<=20*oi (c+20):=by have aI:F.length<=(v k).length:=(jG _ _).trans (jG _ _);exact(Nat.cast_le.mpr aI).trans aT
   have bJ:∑d∈F.toFinset,16*oj (uQ*d.re)=16*∑d∈A k,oj (uQ*d.re):=by dsimp[A,F];rw[nF]
   rw[bJ] at S;have bK:0<=16*∑d∈A k,oj (uQ*d.re):=nl (by norm_num) (nS fun _ _=>(nf _).le)
   calc
    (F.map (fun d=>16*oj (uQ*d.re))).sum<=(20*oi (c+20))*(16*∑d∈A k,oj (uQ*d.re)):=S.trans (oW bI bK)
    _=320*oi (c+20)*(∑d∈A k,oj (uQ*d.re)):=by ring
  linarith
 have bL:‖∑k∈ov M,((l k).map (z0 uQ f)).sum‖<=1600*c*oi (c+20)*oj (uQ*(5/8))+320*oi (c+20)*(∑d∈B,oj (uQ*d.re)):=by
  have bM:(∑k∈ov M,∑d∈A k,oj (uQ*d.re))=∑d∈B,oj (uQ*d.re):=(Finset.sum_biUnion bu).symm;have bB:0<=oi (c+20):=nC (by linarith)
  calc
   ‖∑k∈ov M,((l k).map (z0 uQ f)).sum‖<=∑k∈ov M,‖((l k).map (z0 uQ f)).sum‖:=kw _ _
   _<=∑k∈ov M,(320*oi (c+20)*oj (uQ*(5/8))+320*oi (c+20)*(∑d∈A k,oj (uQ*d.re))):=nd bA
   _=(M:R)*(320*oi (c+20)*oj (uQ*(5/8)))+320*oi (c+20)*(∑d∈B,oj (uQ*d.re)):=by rw[mM,lo,kd,mm,<-nF,bM]
   _<=(5*c)*(320*oi (c+20)*oj (uQ*(5/8)))+320*oi (c+20)*(∑d∈B,oj (uQ*d.re)):=by gcongr
   _=1600*c*oi (c+20)*oj (uQ*(5/8))+320*oi (c+20)*(∑d∈B,oj (uQ*d.re)):=by ring
 refine⟨B,bs,?_⟩;change‖((1/(2*ol):R):C)*(∫y:R in(-c)..c,g ((h:C)+(y:C)*I))-z0 uQ f 1‖<=_;rw[bi]
 have bN:‖(2*(ol:C)*I)‖=2*ol:=by rw[nh,nh,Fl,n5,lR,nN Real.pi_pos.le,mul_one]
 have bO:‖((∫x:R in e..h,g ((x:C)+((-c:R):C)*I))-(∫x:R in e..h,g ((x:C)+(c:C)*I))-I*(∫y:R in(-c)..c,g ((e:C)+(y:C)*I)))/(2*(ol:C)*I)‖<=256*B_cut*oj (uQ*h)/(ol*f^4*c^4)+16*c*B_vert*oj (uQ*e)/ol:=by
  rw[mW,bN]
  have bP:‖(∫x:R in e..h,g ((x:C)+((-c:R):C)*I))-(∫x:R in e..h,g ((x:C)+(c:C)*I))-I*(∫y:R in(-c)..c,g ((e:C)+(y:C)*I))‖<=(256*B_cut*oj (uQ*h)/(f^4*c^4)+256*B_cut*oj (uQ*h)/(f^4*c^4))+32*c*B_vert*oj (uQ*e):=by
   calc
    ‖(∫x:R in e..h,g ((x:C)+((-c:R):C)*I))-(∫x:R in e..h,g ((x:C)+(c:C)*I))-I*(∫y:R in(-c)..c,g ((e:C)+(y:C)*I))‖<=‖(∫x:R in e..h,g ((x:C)+((-c:R):C)*I))-(∫x:R in e..h,g ((x:C)+(c:C)*I))‖+‖I*(∫y:R in(-c)..c,g ((e:C)+(y:C)*I))‖:=lJ _ _
    _<=(‖∫x:R in e..h,g ((x:C)+((-c:R):C)*I)‖+‖∫x:R in e..h,g ((x:C)+(c:C)*I)‖)+‖∫y:R in(-c)..c,g ((e:C)+(y:C)*I)‖:=by
     gcongr
     ·exact lJ _ _
     ·rw[nh,lR,one_mul]
    _<=_:=nT (nT bm bo) bp
  calc
   ‖_‖/(2*ol)<=((256*B_cut*oj (uQ*h)/(f^4*c^4)+256*B_cut*oj (uQ*h)/(f^4*c^4))+32*c*B_vert*oj (uQ*e))/(2*ol):=ns bP (by positivity)
   _=256*B_cut*oj (uQ*h)/(ol*f^4*c^4)+16*c*B_vert*oj (uQ*e)/ol:=by have bQ:ol≠0:=Real.pi_pos.ne';field_simp[bQ,T.ne',V.ne'];ring
 calc
  ‖-(∑k∈ov M,((l k).map (z0 uQ f)).sum)-_‖<=‖-(∑k∈ov M,((l k).map (z0 uQ f)).sum)‖+‖_‖:=lJ _ _
  _=‖∑k∈ov M,((l k).map (z0 uQ f)).sum‖+‖_‖:=by rw[lB]
  _<=(1600*c*oi (c+20)*oj (uQ*(5/8))+320*oi (c+20)*(∑d∈B,oj (uQ*d.re)))+(256*B_cut*oj (uQ*h)/(ol*f^4*c^4)+16*c*B_vert*oj (uQ*e)/ol):=nT bL bO
  _=_:=by ring
lemma rj:AntitoneOn (fun u:R=>oi u/u) (Ici (oj 1)):=by
 have b:∀u:R,oj 1<=u->oJ (fun x:R=>oi x/x) ((1-oi u)/u^2) u:=by
  intro u a;have c:0<u:=oZ (nf 1) a;have e:=(lV c.ne').div (lk u) c.ne';convert e using 1<;>try rfl
  dsimp;rw[f2 c.ne',mul_one]
 refine kB (convex_Ici (oj 1)) ?_ ?_ ?_
 ·exact fun u a=>(b u a).continuousAt.continuousWithinAt
 ·rw[interior_Ici];exact fun u a=>(b u (kA a)).differentiableAt.differentiableWithinAt
 ·rw[interior_Ici];intro u a;have d:oj 1<=u:=kA a;rw[(b u d).deriv]
  have f:1<=oi u:=by rw[<-mn 1];exact n4 (nf 1) d
  exact ln (by linarith) (mc u)
lemma rk:∃(b g:R),0<b/\20<=g/\∀e:R,g<=e->∀a∈oF,|a.im|<=e->b*oi (oi e)/oi e<=1-a.re:=by
 obtain⟨b,l,D⟩:=se;have m:((Icc (5/8:R) 1 ×ℂ Icc (-16:R) 16)∩oF).Finite:=(isCompact_Icc.reProdIm jC).inter_riemannZetaZeros_finite;let k:Finset C:=m.toFinset
 have E:∀z∈k,0<1-z.re:=by
  intro z F;have G:oD z=0:=(m.mem_toFinset.mp F).2
  have s:z.re<1:=by by_contra o;exact n9 (not_lt.mp o) G
  linarith
 let d:R:=if f:k.Nonempty then min (1/4) (k.inf' f (fun z=>1-z.re)) else(1/4)
 have t:0<d:=by
  dsimp[d];split_ifs with f
  ·exact Gn (by norm_num) ((Fp f).mpr E)
  ·norm_num
 have Y:d<=1/4:=by
  dsimp[d];split_ifs with f
  ·exact jc _ _
  ·exact nM
 have H:∀a∈oF,|a.im|<=16->d<=1-a.re:=by
  intro a i p;by_cases J:(5/8:R)<=a.re
  ·have s:a.re<1:=by
    by_contra o;exact n9 (not_lt.mp o) i
   have u:a∈k:=m.mem_toFinset.mpr ⟨⟨⟨J,s.le⟩,abs_le.mp p⟩,i⟩;dsimp[d];split_ifs with f
   ·exact(kR _ _).trans (Finset.inf'_le _ u)
   ·exact False.elim (f ⟨a,u⟩)
  ·linarith
 let j:R:=max 4 ((2*b/d)^2+1);let g:R:=max 20 (oj j);have v:20<=g:=lx _ _
 have w:oj 1<=oi 16:=by
  have K:(16:R)=(2:R)^4:=by norm_num
  rw[K,mB];push_cast;linarith[lG,Fs]
 refine⟨b,g,l,v,fun e y a i p=>?_⟩;have a0:20<=e:=v.trans y;have A:oj 1<=oi e:=w.trans (n4 (by norm_num) (by linarith))
 by_cases q:16<=|a.im|
 ·have a1:=D a i q;have L:oj 1<=oi |a.im|:=w.trans (n4 (by norm_num) q)
  have M:oi |a.im|<=oi e:=n4 (by linarith) p
  have B:=rj L A M;dsimp only at B
  calc
   b*oi (oi e)/oi e=b*(oi (oi e)/oi e):=by ring
   _<=b*(oi (oi |a.im|)/oi |a.im|):=oV B l.le
   _=b*oi (oi |a.im|)/oi |a.im|:=by ring
   _<=1-a.re:=by linarith
 ·have P:=H a i (kA (not_le.mp q));have Q:oj j<=e:=(mC _ _).trans y
  have a2:j<=oi e:=by rw[<-mn j];exact n4 (nf _) Q
  set c:R:=oi e;have r:0<c:=oZ (nf 1) A
  have S:oi c<=2*c^(1/2:R):=by
   have h:=Fc r.le (ε:=(1:R)/2) (by norm_num)
   linarith
  have T:2*b/d<=c^(1/2:R):=by
   have U:(2*b/d)^2<=c:=by have:(2*b/d)^2+1<=j:=mC _ _;linarith
   rw[<-f6,<-FH (by positivity:0<=2*b/d)]
   exact f7 U
  have V:c^(1/2:R)*c^(1/2:R)=c:=by rw[<-nn r];norm_num
  have W:b*oi c/c<=d:=by
   rw[nR r];have a3:(2*b/d)*d=2*b:=kS _ t.ne'
   have X:2*b<=d*c^(1/2:R):=by have:=oW T t.le;linarith
   calc
    b*oi c<=b*(2*c^(1/2:R)):=oV S l.le
    _=(2*b)*c^(1/2:R):=by ring
    _<=(d*c^(1/2:R))*c^(1/2:R):=oW X (by positivity)
    _=d*(c^(1/2:R)*c^(1/2:R)):=by ring
    _=d*c:=by rw[V]
  exact W.trans P
lemma rl{e p uQ b:R}{d:N}(ao:0<e)(ap:2<=uQ)(aq:16<=b)(G:b<=oj uQ)(H:b^(4:N)<=oj (uQ/2))(J:∀σ:R,5/8<=σ->σ<=1->(((oF∩{s:C|σ<=s.re/\|s.im|<=b}).ncard:N):R)<=e*b^(4*(1-σ))*(oi b)^d) (K:∀a∈oF,|a.im|<=b->p*oi (oi b)/oi b<=1-a.re) (L:((d+6:N):R)*oi uQ<=(1/2:R)*(p*oi (oi b)/oi b)*uQ) (i:Finset C) (k:∀a∈i,a∈oF/\(5/8:R)<=a.re/\|a.im|<=b):(∑a∈i,oj (uQ*a.re))<=2*e*oj 1*oj uQ/uQ^5:=by
 have g:0<uQ:=by linarith
 have w:0<b:=by linarith
 set q:R:=p*oi (oi b)/oi b;let o:C->N:=fun a=>⌊(1-a.re)*uQ⌋₊
 have M:∀a∈i,o a∈ov (⌊uQ⌋₊+1):=by intro a P;obtain⟨_,y,_⟩:=k a P;rw[l4,G7];refine Nat.floor_mono ?_;nlinarith
 rw[<-Finset.sum_fiberwise_of_maps_to M]
 have Q:∀j∈ov (⌊uQ⌋₊+1),(∑a∈i with o a=j,oj (uQ*a.re))<=e*oj 1*oj uQ/uQ^6:=by
  intro j _;set f:Finset C:=i.filter (fun a=>o a=j);rcases f.eq_empty_or_nonempty with S|⟨ρ₀,A⟩
  ·rw[S,nH];positivity
  ·set c:R:=max (5/8:R) (1-((j:R)+1)/uQ);have B:5/8<=c:=lx _ _
   have D:∀a∈f,c<=a.re:=by
    intro a h;obtain⟨r,t⟩:=Finset.mem_filter.mp h;obtain⟨_,y,_⟩:=k a r;refine max_le y ?_
    have T:(1-a.re)*uQ<(j:R)+1:=by rw[<-t];exact nP _
    have ar:1-a.re<((j:R)+1)/uQ:=(lt_div_iff₀ g).mpr T;linarith
   obtain⟨U,_⟩:=Finset.mem_filter.mp A;obtain⟨E,_,V⟩:=k ρ₀ U;have as:q<=1-ρ₀.re:=K ρ₀ E V
   have W:ρ₀.re<1:=by by_contra l;exact n9 (not_lt.mp l) E
   have X:c<=ρ₀.re:=D ρ₀ A;have Y:c<=1:=X.trans W.le;have a0:q<=1-c:=by linarith
   have a1:0<=1-c:=by linarith
   have a2:∀a∈f,oj (uQ*a.re)<=oj 1*oj (uQ*c):=by
    intro a h;obtain⟨r,t⟩:=Finset.mem_filter.mp h;obtain⟨a3,_,_⟩:=k a r
    have u:a.re<1:=by by_contra l;exact n9 (not_lt.mp l) a3
    have a4:(j:R)<=(1-a.re)*uQ:=by rw[<-t];exact ma (nl (by linarith[u]) g.le)
    have a5:1-((j:R)+1)/uQ<=c:=mC _ _;have v:=oV a5 g.le;have a6:uQ*(1-((j:R)+1)/uQ)=uQ-((j:R)+1):=by field_simp[g.ne']
    rw[a6] at v;rw[<-mA];exact Real.exp_le_exp.mpr (by linarith)
   let m:Set C:=oF∩{s:C|c<=s.re/\|s.im|<=b}
   have a7:m.Finite:=by
    have a8:m⊆(Icc (5/8:R) 1 ×ℂ Icc (-b) b)∩oF:=by
     intro z ⟨F,a9,aa⟩;have u:z.re<1:=by by_contra l;exact n9 (not_lt.mp l) F
     exact⟨⟨⟨B.trans a9,u.le⟩,abs_le.mp aa⟩,F⟩
    exact((isCompact_Icc.reProdIm jC).inter_riemannZetaZeros_finite).subset a8
   have ab:(f:Set C)⊆m:=by intro a h;rw[jX] at h;obtain⟨ac,_,ad⟩:=k a (Finset.mem_filter.mp h).1;exact⟨ac,D a h,ad⟩
   have ae:(f.card:R)<=e*b^(4*(1-c))*(oi b)^d:=by
    have af:f.card<=m.ncard:=by rw[<-F7 f];exact kF ab a7
    exact(by exact_mod_cast af:(f.card:R)<=(m.ncard:R)).trans (J c B Y)
   have ag:b^(4*(1-c))*oj (uQ*c)<=oj uQ/uQ^(d+6):=by
    have ah:b^(4*(1-c))<=oj ((uQ/2)*(1-c)):=by
     have ai:b^(4*(1-c))=((b^(4:N):R))^(1-c):=by rw[<-ni b 4,<-nA w.le];push_cast;rfl
     rw[ai]
     calc
      ((b^(4:N):R))^(1-c)<=(oj (uQ/2))^(1-c):=m3 (by positivity) H a1
      _=oj ((uQ/2)*(1-c)):=by rw[m4 (nf _),mn]
    have au:((d+6:N):R)*oi uQ<=(1/2:R)*(1-c)*uQ:=by
     have v:(1/2:R)*q*uQ<=(1/2:R)*(1-c)*uQ:=oW (oV a0 (by norm_num)) g.le
     exact L.trans v
    have aj:oj (-(((d+6:N):R)*oi uQ))=(uQ^(d+6))⁻¹:=by rw[FD,mI,lD g]
    calc
     b^(4*(1-c))*oj (uQ*c)<=oj ((uQ/2)*(1-c))*oj (uQ*c):=oW ah (nf _).le
     _=oj (uQ+(-((1/2:R)*(1-c)*uQ))):=by rw[<-mA];congr 1;ring
     _<=oj (uQ+(-(((d+6:N):R)*oi uQ))):=Real.exp_le_exp.mpr (by linarith)
     _=oj uQ*oj (-(((d+6:N):R)*oi uQ)):=mA _ _
     _=oj uQ/uQ^(d+6):=by rw[aj,div_eq_mul_inv]
   have ak:(oi b)^d<=uQ^d:=by
    have al:oi b<=uQ:=by rw[<-mn uQ];exact n4 w G
    exact oX (nC (by linarith)) al d
   have am:uQ^d/uQ^(d+6)=1/uQ^6:=by rw[fF];field_simp[g.ne']
   calc
    (∑a∈f,oj (uQ*a.re))<=∑_ρ∈f,(oj 1*oj (uQ*c)):=nd a2
    _=(f.card:R)*(oj 1*oj (uQ*c)):=by rw[lo,mm]
    _<=(e*b^(4*(1-c))*(oi b)^d)*(oj 1*oj (uQ*c)):=oW ae (by positivity)
    _=e*oj 1*(oi b)^d*(b^(4*(1-c))*oj (uQ*c)):=by ring
    _<=e*oj 1*uQ^d*(oj uQ/uQ^(d+6)):=by refine n3 (oV ak (by positivity)) ag (by positivity) (by positivity)
    _=e*oj 1*oj uQ*(uQ^d/uQ^(d+6)):=by ring
    _=e*oj 1*oj uQ/uQ^6:=by rw[am];ring
 have an:((⌊uQ⌋₊+1:N):R)<=2*uQ:=by have a4:(⌊uQ⌋₊:R)<=uQ:=ma g.le;push_cast;linarith
 calc
  (∑j∈ov (⌊uQ⌋₊+1),∑a∈i with o a=j,oj (uQ*a.re))<=∑_j∈ov (⌊uQ⌋₊+1),(e*oj 1*oj uQ/uQ^6):=nd Q
  _=((⌊uQ⌋₊+1:N):R)*(e*oj 1*oj uQ/uQ^6):=by rw[lo,kd,mm]
  _<=(2*uQ)*(e*oj 1*oj uQ/uQ^6):=oW an (by positivity)
  _=2*e*oj 1*oj uQ/uQ^5:=by field_simp[g.ne']
lemma xf(b:R)(k:N){ε:R}(f:0<ε):∀ᶠ y:R in atTop,b*(oi y)^k<=y^ε:=by
 by_cases d:b<=0
 ·filter_upwards[n7 (1:R)] with y c;have i:b*(oi y)^k<=0:=k7 d (lT (nC c) k);exact i.trans (nD (by linarith) ε)
 ·push Not at d;let m:N:=k+1;have j:(0:R)<(m:R):=by dsimp[m];positivity
  let α:R:=ε/(2*(m:R));have l:0<α:=lS f (by positivity)
  let a:R:=b*(1/α)^m;have w:0<a:=by dsimp[a];positivity
  let o:R:=max (oj 1) ((max 1 a)^(2/ε));filter_upwards[n7 o] with y c;have g:oj 1<=y:=(lx _ _).trans c;have e:0<y:=oZ (nf 1) g;have p:1<=oi y:=by rw[<-mn 1];exact n4 (nf 1) g
  have q:oi y<=(1/α)*y^α:=by have h:=Fc e.le l;linarith[show y^α/α=(1/α)*y^α by ring]
  have r:(oi y)^k<=(1/α)^m*y^(ε/2):=by
   have s:(oi y)^k<=(oi y)^m:=me p (jT k)
   have t:((1/α)*y^α)^m=(1/α)^m*y^(ε/2):=by rw[lZ,<-ni (y^α) m,<-nA e.le];congr 1;dsimp[α];field_simp[j.ne']
   exact s.trans ((oX (by linarith) q m).trans_eq t)
  have u:a<=y^(ε/2):=by
   have v:(max 1 a)^(2/ε)<=y:=(mC _ _).trans c
   calc
    a<=max 1 a:=mC 1 a
    _=((max 1 a)^(2/ε))^(ε/2):=by rw[<-nA (by positivity),show(2/ε)*(ε/2)=1 by field_simp[f.ne'],nX]
    _<=y^(ε/2):=m3 (by positivity) v (by positivity)
  calc
   b*(oi y)^k<=b*((1/α)^m*y^(ε/2)):=oV r d.le
   _=a*y^(ε/2):=by dsimp[a];ring
   _<=y^(ε/2)*y^(ε/2):=oW u (by positivity)
   _=y^ε:=by rw[<-nn e];congr 1;ring
def xg(y h:R):=∑p∈(ow 0 ⌊y+h⌋₊).filter Nat.Prime,(Λ p)*zn (1/4*oi (1+h/y)) (oi y-oi p)
lemma yR{x:R}(a:0<=x)(b:x<=1):1/8*x<=1/4*oi (1+x):=by
 have h:=jZ (inv_pos.mpr (by positivity:0<1+x))
 rw[Real.log_inv] at h
 have c:x/2+(1+x)⁻¹<=1:=by field_simp;nlinarith
 linarith
lemma rm:∃τ:R,0<τ/\τ<1/\∀ᶠ y:R in atTop,∀h:R,y^τ<=h->h<=y->y/2<=xg y h/\xg y h<=17*y:=by
 obtain⟨g,A,cb,cc,aB⟩:=rk;obtain⟨r,B,aC,aD⟩:=sN;obtain⟨l,cd,aE⟩:=su;obtain⟨m,aF,aG⟩:=sv;obtain⟨af,ce,aH⟩:=vx;let a:R:=min (1/16:R) (g/(12*((B:R)+6)));have M:0<a:=Gn (by norm_num) (by positivity)
 have G:a<=1/16:=jc _ _
 have aI:12*a*((B:R)+6)<=g:=by
  have e:a<=g/(12*((B:R)+6)):=kR _ _;have D:=(ny (by positivity:(0:R)<12*((B:R)+6))).mp e
  linarith only[D]
 let H:R:=1-a;have aJ:0<H:=by dsimp[H];linarith only[G]
 have aK:H<1:=by dsimp[H];linarith only[M]
 refine⟨H,aJ,aK,?_⟩;let P:R:=max (max 20 (af+1)) (max ((2/(3*a))^2+1) ((25600*r*oj 1)+1));let aL:R:=max (oj P) (max ((2:R)^(1/a)) (max ((max 40 A)^(2/(3*a))) ((2:R)^(32:R))))
 filter_upwards[n7 aL,
  xf 24576000 1 (by positivity:0<a/2),
  xf (10*256*4096*l) 2 (by positivity:0<2*a),
  xf (320*m*oj (2/(3*a))) 3 (by norm_num:(0:R)<5/16),
  xf 64000 1 (by norm_num:(0:R)<9/32),
  xf 640 1 (by norm_num:(0:R)<7/16)] with
  y a0 aM aN aO aP aQ h ag a1
 have ah:oj P<=y:=(lx _ _).trans a0;have c:0<y:=oZ (nf _) ah;set uQ:R:=oi y;have E:oj uQ=y:=lD c
 have Q:P<=uQ:=by dsimp[uQ];rw[<-mn P];exact n4 (nf _) ah
 have u:20<=uQ:=((lx _ _).trans (lx _ _)).trans Q;have i:0<uQ:=by linarith only[u]
 have J:1<=y:=by rw[<-E];exact it i.le
 have ai:=(nW c H).trans_le ag
 have aR:y^(-a)<=h/y:=by rw[ny c,<-Real.rpow_add_one c.ne',ki,<-jQ];exact ag
 set d:R:=(1/4:R)*oi (1+h/y)
 have aS:uQ+4*d=oi (y+h):=by
  dsimp[uQ,d];have K:y*(1+h/y)=y+h:=by field_simp[c.ne']
  rw[<-K,Real.log_mul c.ne' (by positivity)]
  ring
 have aT:oj (uQ+4*d)=y+h:=by rw[aS,lD (by positivity)]
 have a2:d<=1/4:=by
  have h:=jZ (by positivity:0<1+h/y)
  unfold d;linarith[(k4 c).mpr a1]
 have aj:1/8*y^(-a)<=d:=by exact nc (oV aR (by norm_num)) (yR (by positivity) ((k4 c).mpr a1))
 have v:0<d:=oZ (by positivity) aj
 have ak:1/d<=8*y^a:=by
  rw[nR v];have a3:=oV aj (by positivity:(0:R)<=8*y^a)
  have a4:(8*y^a)*((1/8:R)*y^(-a))=1:=by
   calc
    (8*y^a)*((1/8:R)*y^(-a))=y^a*y^(-a):=by ring
    _=y^(a+-a):=(nn c a (-a)).symm
    _=1:=by simp
  linarith only[a3,a4]
 have al:1/d^4<=4096*y^(4*a):=by
  have hp:=oX (by positivity) ak 4
  have aU:(1/d)^4=1/d^4:=one_div_pow d 4
  have aV:(8*y^a)^4=4096*y^(4*a):=by rw[lZ,<-ni (y^a) 4,<-nA c.le];norm_num;ring_nf
  rwa[aU,aV] at hp
 set f:R:=1+1/uQ;have a5:1<f:=by dsimp[f];linarith only[lS mf i]
 have am:f<=3/2:=by
  dsimp[f];have e:1/uQ<=1/20:=np (by norm_num) u
  linarith only[e]
 have an:oj (uQ*f)<=3*y:=by
  have K:uQ*f=uQ+1:=by dsimp[f];field_simp[i.ne']
  rw[K,mA,E];linarith only[oV Real.exp_one_lt_three.le c.le]
 have aW:(-oG oD (f:C)).re<=2*uQ:=by
  have aX:0<1/uQ:=by positivity
  have aY:1/uQ<=1/2:=(np (by norm_num) u).trans (by norm_num)
  have hp:=aH (1/uQ) aX aY;rw[fP] at hp;have aZ:af+1<=uQ:=((mC _ _).trans (lx _ _)).trans Q;change(-oG oD (((1+1/uQ:R):C))).re<=2*uQ;simp only[Fd] at hp ⊢;linarith only[hp,aZ]
 set T:R:=y^((3/2:R)*a)
 have ao:max 40 A<=T:=by
  have S:(max 40 A)^(2/(3*a))<=y:=((lx _ _).trans ((mC _ _).trans (mC _ _))).trans a0
  calc
   max 40 A=((max 40 A)^(2/(3*a)))^((3/2:R)*a):=by rw[<-nA (by positivity),show(2/(3*a))*((3/2:R)*a)=1 by field_simp[M.ne'],nX]
   _<=y^((3/2:R)*a):=m3 (by positivity) S (by positivity)
 have ap:40<=T:=(lx _ _).trans ao;have w:20<=T:=by linarith only[ap]
 have U:0<T:=by linarith only[w]
 have a6:0<=oi T:=nC (by linarith only[w])
 have b0:A<=T:=(mC _ _).trans ao
 have V:oi T=(3/2:R)*a*uQ:=by dsimp[T,uQ];rw[fe c]
 have aq:oi T<=uQ:=by rw[V];nlinarith only[G,i]
 have ar:2*T<=y^(1/8:R):=by
  have b1:(2:R)<=y^(1/32:R):=by
   have b2:(2:R)^(32:R)<=y:=((mC _ _).trans ((mC _ _).trans (mC _ _))).trans a0
   calc
    (2:R)=((2:R)^(32:R))^(1/32:R):=by rw[<-nA ms];norm_num
    _<=y^(1/32:R):=m3 (by positivity) b2 (by norm_num)
  have b3:T<=y^(3/32:R):=n2 J (by linarith only[G])
  calc
   2*T<=y^(1/32:R)*y^(3/32:R):=n3 b1 b3 (by positivity) (by positivity)
   _=y^(1/8:R):=by rw[<-nn c];norm_num
 obtain⟨b,o,b4,b5⟩:=aE T w;obtain⟨z,a7,b6,b7⟩:=aG T w;have W:20<=b:=w.trans o.1;have L:0<b:=by linarith only[W]
 have a8:0<=m*T*(oi T)^3:=nl (nl aF.le U.le) (lT a6 3);have b8:A<=b:=b0.trans o.1;have a9:b<=2*T:=by linarith only[o.2,w]
 have as:b<=y^(1/8:R):=a9.trans ar
 have au:y^(1/8:R)<=y:=by
  calc
   y^(1/8:R)<=y^(1:R):=n2 J (by norm_num)
   _=y:=nX y
 have cf:b<=y:=as.trans au
 have b9:b+20<=y:=by
  have e:b+20<=2*T:=by linarith only[o.2,ap]
  exact e.trans (ar.trans au)
 have av:oi (b+20)<=uQ:=n4 (by linarith only[L]) b9
 have ba:z<1:=by
  have bb:(2:R)<oi T:=by
   have bc:(2:R)^4<T:=by norm_num;linarith only[w]
   have j:=jz (by positivity) bc
   rw[mB] at j;push_cast at j;linarith only[j,Fs]
  have e:1/oi T<1/2:=one_div_lt_one_div_of_lt iA bb;linarith only[a7.2,e]
 obtain⟨X,bd,be⟩:= ri (B_cut:=l*(oi T)^2)
  (B_vert:=m*T*(oi T)^3)
  i.le v a2 a7.1 ba a5 am W
  (by positivity) a8 b4
  (fun F bf bg=>b6 F bf (bg.trans o.2))
  b5
  (fun t aw=>b7 t ⟨by linarith only[aw.1,o.2],by linarith only[aw.2,o.2]⟩)
 have bh:‖(((∑n∈ow 0 ⌊y+h⌋₊,(Λ n)*zn d (uQ-oi (n:R)):R):C))-((1/(2*ol):R):C)*∫t:R in(-b)..b,(-oG oD ((f:C)+(t:C)*I))*z0 uQ d ((f:C)+(t:C)*I)‖<=(1/10:R)*y:=by
  have S:=r7 uQ a5 (am.trans (by norm_num)) v a2 L
  rw[aT] at S
  have aa:256/(3*ol)<=100:=by
   rw[nR (by positivity)]
   linarith only[i8]
  have bi:y^((9/2:R)*a)<=b^3:=by
   have bj:T^3=y^((9/2:R)*a):=by dsimp[T];rw[<-ni,<-nA c.le];congr 1;push_cast;ring
   rw[<-bj];exact oX U.le o.1 3
  have ab:y*y^(4*a)/y^((9/2:R)*a)=y*(y^(a/2))⁻¹:=by
   have e:y^(4*a)/y^((9/2:R)*a)=y^(-(a/2)):=by rw[<-fg c];congr 1;ring
   rw[mw,e,m5 c.le]
  have q:2457600*uQ*(y^(a/2))⁻¹<=1/10:=by
   rw[<-div_eq_mul_inv,nR (nW c _)];have e:24576000*uQ<=y^(a/2):=by simpa only[gt] using aM
   linarith only[e]
  calc
   _<=(256/(3*ol))*(-oG oD (f:C)).re*oj (uQ*f)*(1/d^4)/b^3:=by
    have:(256/(3*ol))*(-oG oD (f:C)).re*oj (uQ*f)/(d^4*b^3)=(256/(3*ol))*(-oG oD (f:C)).re*oj (uQ*f)*(1/d^4)/b^3:=by ring
    exact S.trans_eq this
   _<=100*(2*uQ)*(3*y)*(4096*y^(4*a))/y^((9/2:R)*a):=by
    have bk:0<=(-oG oD (f:C)).re:=(xJ a5 0).2
    have bl:(256/(3*ol))*(-oG oD (f:C)).re*oj (uQ*f)*(1/d^4)<=100*(2*uQ)*(3*y)*(4096*y^(4*a)):=by
     have bm:(256/(3*ol))*(-oG oD (f:C)).re<=100*(2*uQ):=n3 aa aW bk (by norm_num)
     have bn:(256/(3*ol))*(-oG oD (f:C)).re*oj (uQ*f)<=100*(2*uQ)*(3*y):=n3 bm an (nf _).le (by positivity)
     exact n3 bn al (by positivity) (by positivity)
    exact mV (by positivity) bl (by positivity) bi
   _=(2457600*uQ*(y^(a/2))⁻¹)*y:=by
    calc
     100*(2*uQ)*(3*y)*(4096*y^(4*a))/y^((9/2:R)*a)=2457600*uQ*(y*y^(4*a)/y^((9/2:R)*a)):=by ring
     _=(2457600*uQ*(y^(a/2))⁻¹)*y:=by rw[ab];ring
   _<=(1/10:R)*y:=oW q c.le
 have bo:256*(l*(oi T)^2)*oj (uQ*f)/(ol*d^4*b^4)<=(1/10:R)*y:=by
  have bp:(oi T)^2<=uQ^2:=oX a6 aq 2
  have bq:y^(6*a)<=b^4:=by
   have br:T^4=y^(6*a):=by dsimp[T];rw[<-ni,<-nA c.le];congr 1;push_cast;ring
   rw[<-br];exact oX U.le o.1 4
  have bs:(3:R)<=ol:=Real.pi_gt_three.le
  have ab:y*y^(4*a)/y^(6*a)=y*(y^(2*a))⁻¹:=by
   have e:y^(4*a)/y^(6*a)=y^(-(2*a)):=by rw[<-fg c];congr 1;ring
   rw[mw,e,m5 c.le]
  have q:(256*4096*l)*uQ^2*(y^(2*a))⁻¹<=1/10:=by rw[<-div_eq_mul_inv,nR (nW c _)];dsimp[uQ];linarith only[aN]
  calc
   256*(l*(oi T)^2)*oj (uQ*f)/(ol*d^4*b^4)=(256*l*(oi T)^2*oj (uQ*f)*(1/d^4))/(ol*b^4):=by field_simp[v.ne']
   _<=(256*l*uQ^2*(3*y)*(4096*y^(4*a)))/(3*y^(6*a)):=by
    refine mV (by positivity) ?_ (by positivity) (n3 bs bq (by positivity) (by positivity))
    refine n3
     (n3 (oV bp (by positivity)) an (nf _).le (by positivity))
     al (by positivity) (by positivity)
   _=((256*4096*l)*uQ^2*(y^(2*a))⁻¹)*y:=by
    calc
     (256*l*uQ^2*(3*y)*(4096*y^(4*a)))/(3*y^(6*a))=(256*4096*l)*uQ^2*(y*y^(4*a)/y^(6*a)):=by field_simp
     _=((256*4096*l)*uQ^2*(y^(2*a))⁻¹)*y:=by rw[ab];ring
   _<=(1/10:R)*y:=oW q c.le
 have bt:16*b*(m*T*(oi T)^3)*oj (uQ*z)/ol<=(1/10:R)*y:=by
  have bu:(oi T)^3<=uQ^3:=oX a6 aq 3
  have bv:oj (uQ*z)<=oj (2/(3*a))*y^(1/2:R):=by
   have K:uQ*z<=(1/2:R)*uQ+2/(3*a):=by
    calc
     uQ*z<=uQ*(1/2+1/oi T):=oV a7.2 i.le
     _=(1/2:R)*uQ+uQ/((3/2:R)*a*uQ):=by rw[V];ring
     _=(1/2:R)*uQ+2/(3*a):=by congr 1;field_simp[i.ne',M.ne']
   calc
    oj (uQ*z)<=oj ((1/2:R)*uQ+2/(3*a)):=Real.exp_le_exp.mpr K
    _=oj (2/(3*a))*oj ((1/2:R)*uQ):=by rw[mA,mul_comm]
    _=oj (2/(3*a))*y^(1/2:R):=by congr 1;rw[m4 c,mul_comm]
  have bw:T^2<=y^(3/16:R):=by
   have bx:T^2=y^(3*a):=by dsimp[T];rw[<-ni,<-nA c.le];congr 1;push_cast;ring
   rw[bx];exact n2 J (by linarith only[G])
  have bz:y^(3/16:R)*y^(1/2:R)=y*(y^(5/16:R))⁻¹:=by rw[<-nn c,show(3/16:R)+1/2=1+-(5/16:R) by norm_num,nn c,nX,m5 c.le]
  have q:(32*m*oj (2/(3*a)))*uQ^3*(y^(5/16:R))⁻¹<=1/10:=by rw[<-div_eq_mul_inv,nR (nW c _)];dsimp[uQ];linarith only[aO]
  have bA:(1:R)<=ol:=by linarith only[i8]
  calc
   16*b*(m*T*(oi T)^3)*oj (uQ*z)/ol<=16*b*(m*T*(oi T)^3)*oj (uQ*z):=ga (nl (nl (by positivity) a8) (nf _).le) bA
   _<=16*(2*T)*(m*T*uQ^3)*(oj (2/(3*a))*y^(1/2:R)):=by
    refine n3
     (n3 (by linarith only[a9]) (oV bu (by positivity)) a8 (by positivity))
     bv (nf _).le (by positivity)
   _=(32*m*oj (2/(3*a)))*uQ^3*(T^2*y^(1/2:R)):=by ring
   _<=(32*m*oj (2/(3*a)))*uQ^3*(y^(3/16:R)*y^(1/2:R)):=oV (oW bw (by positivity)) (by positivity)
   _=((32*m*oj (2/(3*a)))*uQ^3*(y^(5/16:R))⁻¹)*y:=by rw[bz];ring
   _<=(1/10:R)*y:=oW q c.le
 have bB:1600*b*oi (b+20)*oj (uQ*(5/8))+320*oi (b+20)*(∑F∈X,oj (uQ*F.re))<=(1/10:R)*y:=by
  have bC:1600*b*oi (b+20)*oj (uQ*(5/8))<=(1/20:R)*y:=by
   have bD:oj (uQ*(5/8))=y^(5/8:R):=by rw[m4 c]
   have bE:T<=y^(3/32:R):=n2 J (by linarith only[G])
   have bF:y^(3/32:R)*y^(5/8:R)=y*(y^(9/32:R))⁻¹:=by rw[<-nn c,show(3/32:R)+5/8=1+-(9/32:R) by norm_num,nn c,nX,m5 c.le]
   have q:3200*uQ*(y^(9/32:R))⁻¹<=1/20:=by
    rw[<-div_eq_mul_inv,nR (nW c _)];have e:64000*uQ<=y^(9/32:R):=by simpa only[gt] using aP
    linarith only[e]
   rw[bD]
   calc
    1600*b*oi (b+20)*y^(5/8:R)<=1600*(2*y^(3/32:R))*uQ*y^(5/8:R):=by
     refine oW
      (n3 (by linarith only[a9,bE]) av (nC (by linarith only[L])) (by positivity))
      (by positivity)
    _=3200*uQ*(y^(3/32:R)*y^(5/8:R)):=by ring
    _=(3200*uQ*(y^(9/32:R))⁻¹)*y:=by rw[bF];ring
    _<=(1/20:R)*y:=oW q c.le
  have bG:320*oi (b+20)*(∑F∈X,oj (uQ*F.re))<=(1/20:R)*y:=by
   have bH:b^(4:N)<=oj (uQ/2):=by
    calc
     b^(4:N)<=(y^(1/8:R))^(4:N):=oX L.le as 4
     _=y^(1/2:R):=by rw[<-ni,<-nA c.le];norm_num
     _=oj (uQ/2):=by rw[m4 c];congr 1;ring
   have bI:((B+6:N):R)*oi uQ<=(1/2:R)*(g*oi (oi b)/oi b)*uQ:=by
    have bJ:b<=T^2:=by nlinarith only[o.2,w]
    have bK:oi b<=3*a*uQ:=by have j:=n4 L bJ;rw[mB,V] at j;push_cast at j;linarith only[j]
    have ac:uQ^(1/2:R)<=oi b:=by
     have bL:(2/(3*a))^2<=uQ:=by have ad:(2/(3*a))^2+1<=uQ:=((lx _ _).trans (mC _ _)).trans Q;linarith only[ad]
     have ae:2/(3*a)<=uQ^(1/2:R):=by
      rw[<-f6,<-FH (by positivity:0<=2/(3*a))]
      exact f7 bL
     have bM:uQ^(1/2:R)*uQ^(1/2:R)=uQ:=by rw[<-nn i];norm_num
     have e:uQ^(1/2:R)<=(3/2:R)*a*uQ:=by
      have a3:=oW ae (by positivity:0<=(3/2:R)*a*uQ^(1/2:R))
      have a4:(2/(3*a))*((3/2:R)*a*uQ^(1/2:R))=uQ^(1/2:R):=by field_simp[M.ne']
      have bN:uQ^(1/2:R)*((3/2:R)*a*uQ^(1/2:R))=(3/2:R)*a*uQ:=by
       calc
        uQ^(1/2:R)*((3/2:R)*a*uQ^(1/2:R))=(3/2:R)*a*(uQ^(1/2:R)*uQ^(1/2:R)):=by ring
        _=(3/2:R)*a*uQ:=by rw[bM]
      linarith only[a3,a4,bN]
     exact e.trans (V ▸ n4 U o.1)
    have bO:(1/2:R)*oi uQ<=oi (oi b):=by have j:=n4 (nW i _) ac;rwa[fe i] at j
    have bP:0<oi b:=oZ (nW i _) ac;have bQ:0<=oi uQ:=nC (by linarith only[u])
    have bR:1<=oi b:=(ky (by linarith only[u]) (by norm_num)).trans ac
    have bS:((1/2:R)*oi uQ)/(3*a*uQ)<=oi (oi b)/oi b:=mV (nC bR) bO bP bK
    have aa:((B+6:N):R)<=g/(12*a):=by
     rw[ny (by positivity)]
     push_cast;linarith only[aI]
    calc
     ((B+6:N):R)*oi uQ<=(g/(12*a))*oi uQ:=oW aa bQ
     _=(1/2:R)*g*(((1/2:R)*oi uQ)/(3*a*uQ))*uQ:=by
      refine Fg (by positivity:12*a*uQ≠0) ?_
      have e:((g/(12*a))*oi uQ)*(12*a*uQ)=((g/(12*a))*(12*a))*(oi uQ*uQ):=by ring
      have D:((1/2:R)*g*(((1/2:R)*oi uQ)/(3*a*uQ))*uQ)*(12*a*uQ)=((((1/2:R)*oi uQ)/(3*a*uQ))*(3*a*uQ))*(2*g*uQ):=by ring
      rw[e,D,kS _ (by positivity),kS _ (by positivity)]
      ring
     _<=(1/2:R)*g*(oi (oi b)/oi b)*uQ:=oW (oV bS (by positivity)) i.le
     _=(1/2:R)*(g*oi (oi b)/oi b)*uQ:=by ring
   have ax:=rl aC (by linarith only[u]) (by linarith only[W]) (by rwa[E]) bH (fun σ e D=>aD σ b e D (by linarith only[W])) (aB b b8) bI X bd
   rw[E] at ax
   have bT:25600*r*oj 1<=uQ^4:=by
    have e:25600*r*oj 1<=uQ:=by have ad:25600*r*oj 1+1<=uQ:=((mC _ _).trans (mC _ _)).trans Q;linarith only[ad]
    have D:uQ<=uQ^4:=by
     calc
      uQ=uQ^1:=(gt uQ).symm
      _<=uQ^4:=me (by linarith only[u]) (by omega)
    exact e.trans D
   have bU:640*r*oj 1/uQ^4<=1/20:=by
    have bV:0<r*oj 1:=by positivity
    rw[nR (by positivity)]
    linarith only[bT,bV]
   calc
    320*oi (b+20)*(∑F∈X,oj (uQ*F.re))<=320*uQ*(2*r*oj 1*y/uQ^5):=n3 (oV av (by norm_num)) ax (nS fun _ _=>(nf _).le) (by positivity)
    _=(640*r*oj 1/uQ^4)*y:=by field_simp[i.ne'];norm_num
    _<=(1/20:R)*y:=oW bU c.le
  linarith only[bC,bG]
 have bW:(∑n∈(ow 0 ⌊y+h⌋₊).filter (fun n=>¬n.Prime),(Λ n)*zn d (uQ-oi (n:R)))<=(1/10:R)*y:=by
  have bX:h<=y:=a1;have ay:2<=y:=by linarith only[u,nB uQ,E]
  have az:y+h<=2*y:=by linarith only[bX]
  have bY:2*y<=y^2:=by nlinarith only[ay]
  have bZ:(∑n∈(ow 0 ⌊y+h⌋₊).filter (fun n=>¬n.Prime),Λ n)<=8*uQ*y^(1/2:R):=by
   rw[<-Chebyshev.psi_sub_theta_eq_sum_not_prime (y+h)];have e:=Chebyshev.psi_sub_theta_le (x:=y+h) (by linarith only[ay,ai])
   have ae:Real.sqrt (y+h)<=2*y^(1/2:R):=by
    rw[<-f6]
    calc
     Real.sqrt (y+h)<=Real.sqrt (4*y):=f7 (by linarith only[az,c])
     _=Real.sqrt 4*Real.sqrt y:=Real.sqrt_mul (by norm_num) y
     _=2*Real.sqrt y:=by rw[show(4:R)=2^2 by norm_num,FH ms]
   have c0:oi (y+h)<=2*uQ:=by
    have j:=n4 (by positivity) (az.trans bY)
    rw[mB] at j;push_cast at j;exact j
   calc
    ψ (y+h)-θ (y+h)<=2*Real.sqrt (y+h)*oi (y+h):=e
    _<=2*(2*y^(1/2:R))*(2*uQ):=n3 (oV ae ms) c0 (nC (by linarith only[J,ai])) (by positivity)
    _=8*uQ*y^(1/2:R):=by ring
  have c1:1/d<=8*y^(1/16:R):=ak.trans (oV (n2 J G) (by norm_num))
  have c2:y^(1/16:R)*y^(1/2:R)=y*(y^(7/16:R))⁻¹:=by rw[<-nn c,show(1/16:R)+1/2=1+-(7/16:R) by norm_num,nn c,nX,m5 c.le]
  have q:64*uQ*(y^(7/16:R))⁻¹<=1/10:=by
   rw[<-div_eq_mul_inv,nR (nW c _)];have e:640*uQ<=y^(7/16:R):=by simpa only[gt] using aQ
   linarith only[e]
  calc
   (∑n∈(ow 0 ⌊y+h⌋₊).filter (fun n=>¬n.Prime),(Λ n)*zn d (uQ-oi (n:R)))<=∑n∈(ow 0 ⌊y+h⌋₊).filter (fun n=>¬n.Prime),(Λ n)*(1/d):=by
    refine nd fun n _=>
     oV (xe v _).2 mQ
   _=(1/d)*∑n∈(ow 0 ⌊y+h⌋₊).filter (fun n=>¬n.Prime),Λ n:=by rw[<-kC,mul_comm]
   _<=(8*y^(1/16:R))*(8*uQ*y^(1/2:R)):=n3 c1 bZ (nS fun _ _=>mQ) (by positivity)
   _=(64*uQ*(y^(7/16:R))⁻¹)*y:=by
    calc
     (8*y^(1/16:R))*(8*uQ*y^(1/2:R))=64*uQ*(y^(1/16:R)*y^(1/2:R)):=by ring
     _=(64*uQ*(y^(7/16:R))⁻¹)*y:=by rw[c2];ring
   _<=(1/10:R)*y:=oW q c.le
 set k:R:=∑n∈ow 0 ⌊y+h⌋₊,(Λ n)*zn d (uQ-oi (n:R))
 have c3:‖(k:C)-z0 uQ d 1‖<=(4/10:R)*y:=by
  set Y:C:=((1/(2*ol):R):C)*∫t:R in(-b)..b,(-oG oD ((f:C)+(t:C)*I))*z0 uQ d ((f:C)+(t:C)*I)
  calc
   ‖(k:C)-z0 uQ d 1‖=‖((k:C)-Y)+(Y-z0 uQ d 1)‖:=by congr 1;ring
   _<=‖(k:C)-Y‖+‖Y-z0 uQ d 1‖:=mr _ _
   _<=(1/10:R)*y+((1/10:R)*y+(1/10:R)*y+(1/10:R)*y):=nT bh (be.trans (by linarith only[bo,bt,bB]))
   _=(4/10:R)*y:=by ring
 have c4:y<=(z0 uQ d 1).re:=by have h:=(sY (U:=uQ) v).1;rwa[E] at h
 have c5:(6/10:R)*y<=k:=by
  have c6:(z0 uQ d 1).re-k<=‖(k:C)-z0 uQ d 1‖:=by have e:(z0 uQ d 1-(k:C)).re<=‖z0 uQ d 1-(k:C)‖:=ji _;rw[fG] at e;simpa only[gM,lU] using e
  linarith only[c4,c6,c3]
 have aA:(∑p∈(ow 0 ⌊y+h⌋₊).filter Nat.Prime,(Λ p)*zn d (uQ-oi (p:R)))+(∑n∈(ow 0 ⌊y+h⌋₊).filter (fun n=>¬n.Prime),(Λ n)*zn d (uQ-oi (n:R)))=k:=Finset.sum_filter_add_sum_filter_not (ow 0 ⌊y+h⌋₊) Nat.Prime _;have c7:=xI uQ v a2 (s:=1) (by norm_num)
 rw[Fe,mul_one,E] at c7
 have c8:k<=17*y:=by have c9:=iE (k:C) (z0 uQ d 1) 0;rw[sub_zero,sub_zero,n5,nb] at c9;linarith[mq k]
 have ca:0<=∑n∈(ow 0 ⌊y+h⌋₊).filter (fun n=>¬n.Prime),Λ n*zn d (uQ-oi n):=nS fun n _=>nl mQ (xe v _).1;change xg y h+_=_ at aA;constructor<;>linarith only[aA,ca,c8,c5,bW]
end Ee
end
namespace Gg
open Finset Filter
lemma vV{α β:Type*}[DecidableEq β]{s:Finset α}{t:Finset β}{f:α->R}{g:β->R}(i:α->β)(d:Set.InjOn i s)(e:s.image i⊆t)(h:∀a∈s,f a<=g (i a))(j:∀b∈t,b∉s.image i->0<=g b):∑a∈s,f a<=∑b∈t,g b:=by have c:=nj e j;rw[h9 d] at c;exact(nd h).trans c
lemma xL:Tendsto (fun j:N=>(2:R)^j) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt hO
end Gg
namespace Gg
open Finset
open scoped ComplexConjugate
abbrev zh:=ArithmeticFunction C
def wE(g:C->C):Prop:=∃vC:R,0<vC/\∃d:N,∀s:C,‖g s‖<=oj (vC*(1+‖s‖)^d)
structure zO where
 Q:R
 hQ:0<Q
 r:N
 weight:Fin r->R
 shift:Fin r->C
 hw:∀j,0<weight j
 hs:∀j,0<=(shift j).re
 root:C
 hr:‖root‖=1
def zO.degree(A:zO):R:=2*∑j,A.weight j
def zO.zP(A:zO)(s:C):C:=(A.Q:C)^s*∏j,Complex.Gamma (A.weight j*s+A.shift j)
structure yv(a:zh)(A:zO)(m:N)(g:C->C):Prop where
 entire:oL C g
 z9:wE g
 series:∀s:C,1<s.re->iq a s (g s/(s-1)^m)
 equation:∀s:C,0<s.re->s.re<1-> A.zP s*(g s/(s-1)^m)= A.root*conj (A.zP (1-conj s)*(g (1-conj s)/((1-conj s)-1)^m))
def zK(a:zh):Prop:=∀ε:R,0<ε->∃vC:R,∀n:N,‖a n‖<=vC*(n:R)^ε
def yp(b:N->N->C) (s:C) (i:Nat.Primes × N):=b i.1.val (i.2+1)*((i.1.val:C)^(-s))^(i.2+1)
def vW(a:zh):Prop:=∃(c d:R) (b:N->N->C),c<1/2/\0<d/\(∀p:N,p.Prime->∀j:N,0<j->‖b p j‖<=d*(p:R)^((j:R)*c))/\∀s:C,1<s.re->oP (yp b s)/\LSeries a s=oq (∑' i,yp b s i)
def zv(x:R):Finset N:=(Icc 1 ⌊x⌋₊).filter Nat.Prime
def xM(a b:zh)(x:R):C:=∑p∈zv x,a p*conj (b p)/(p:C)
def W(x:R):=oi 2^39*oi x+39/2*oi 2^40*oi (oi x)
end Gg
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Gg
def vX(a:zh):Prop:=∃θ vC:R,θ<1/2/\0<vC/\∀p:N,p.Prime->∃b:N->C,b 1=a p/\(∀j:N,0<j->‖b j‖<=vC*(p:R)^((j:R)*θ))/\∀z:C,‖z‖<(p:R)⁻¹->∃l:C,oT (fun j:N=>b (j+1)*z^(j+1)) l/\oT (fun j:N=>a (p^j)*z^j) (oq l)
structure xN(a:zh):Prop where
 mult:a.IsMultiplicative
 ramanujan:zK a
 euler:vX a
 analytic:∃(A:zO) (m:N) (g:C->C),yv a A m g
end Gg
end
namespace Gg
open Filter Finset Real
open scoped Topology
def y3(g:C->C):Prop:=∃vC:R,0<vC/\∀z:C,‖g z‖<=exp (vC*(1+‖z‖)^2)
lemma y3.rn{g:C->C}(a:y3 g):wE g:=by obtain⟨b,c,h⟩:=a;exact⟨b,c,2,h⟩
lemma y3.mul{g h:C->C}(a:y3 g)(b:y3 h):y3 (fun z=>g z*h z):=by
 obtain⟨c,f,d⟩:=a;obtain⟨D,i,e⟩:=b;refine⟨c+D,by positivity,fun z=>?_⟩
 rw[nh,add_mul,exp_add];exact n3 (d z) (e z) (oY _) (lM _).le
lemma y3.wF{g:C->C}(b:y3 g)(a:C):y3 (fun z=>g (a*z)):=by
 obtain⟨c,d,h⟩:=b;refine⟨c*(1+‖a‖)^2,by positivity,fun z=>(h _).trans ?_⟩
 rw[nh,mul_assoc,<-lZ];gcongr;nlinarith[oY a,oY z]
lemma ro{q:R}(a:0<q):y3 (fun z:C=>(q:C)^(-z)):=by
 refine⟨1+|log q|,by positivity,fun z=>?_⟩
 rw[na a,fS a,Ft]
 calc
  _<=|log q*(-z).re|:=mq _
  _<=|log q| *‖z‖:=by rw[jl,Fd,kH];exact oV (nq _) (mi _)
  _<=_:=n3 (by linarith) (by nlinarith[oY z]) (by positivity) (by positivity)
lemma rp(z:C)(i:N):‖1+z/((i+1:N):C)‖<=exp (z.re*((i+1:N):R)⁻¹+‖z‖^2/2*(((i+1:N):R)^2)⁻¹):=by apply le_of_sq_le_sq _ (lM _).le;rw[sq (exp _),<-exp_add];refine nc ?_ (gN _);rw[<-kJ,ki (1:C),Complex.normSq_add,Complex.normSq_one,Complex.normSq_div,Complex.normSq_natCast,map_one,mul_one,<-nG,Complex.div_ofReal_re,kJ];exact ko (by ring)
lemma rq(z:C)(n:N):(Complex.GammaSeq z n)⁻¹=z*(∏i∈range n,(1+z/((i+1:N):C)))/(n:C)^z:=by
 rw[Complex.GammaSeq,inv_div,prod_range_succ',g4,add_zero,Nat.factorial_eq_prod_range_add_one,g5];have h (i:N):1+z/((i+1:N):C)=(z+((i+1:N):C))/((i+1:N):C):=by rw[add_div,Gf (Nat.cast_ne_zero.mpr (hV i)),ki]
 simp_rw[h,FY];rw[mul_div_assoc',Gc];ring
def xO:R:=∑' i:N,(((i+1:N):R)^2)⁻¹
lemma rr:0<=xO:=iz fun _=>by positivity
lemma rt(z:C){n:N}(b:0<n):‖(Complex.GammaSeq z n)⁻¹‖<=exp (‖z‖+‖z‖+‖z‖^2/2*xO):=by
 have c:∑i∈range n,(((i+1:N):R)^2)⁻¹<=xO:=((mg 1).mpr (summable_nat_pow_inv.mpr (by decide:1<2))).sum_le_tsum _ fun _ _=>by positivity
 have d:(∑i∈range n,((i+1:N):R)⁻¹)=(harmonic n:R):=by simp[harmonic]
 have e:log n<=(harmonic n:R):=by simpa using log_le_harmonic_floor (n:R) (by positivity)
 have g:=harmonic_le_one_add_log n;have j:z.re*(↑(harmonic n)-log n)<=‖z‖:=(oW (ji z) (sub_nonneg.mpr e)).trans (iM (oY _) (by linarith))
 rw[rq,mW,nh,Gi,Complex.norm_natCast_cpow_of_pos b,fS (by positivity)]
 calc
  _<=exp ‖z‖*(∏i∈range n,exp (z.re*((i+1:N):R)⁻¹+‖z‖^2/2*(((i+1:N):R)^2)⁻¹))/exp (log n*z.re):=by apply ns _ (lM _).le;exact n3 (by linarith[gN ‖z‖]) (prod_le_prod (fun i _=>oY _) (fun i _=>rp z i)) (f8 (fun _ _=>oY _)) (lM _).le
  _<=_:=by rw[<-exp_sum,<-exp_add,<-exp_sub,Ft,G8,<-f9,<-f9,d];linarith[oV c (show 0<=‖z‖^2/2 by positivity)]
lemma ru:y3 (fun z=>(Complex.Gamma z)⁻¹):=by
 have a:=rr;refine⟨2+xO,by positivity,fun z=>?_⟩
 change‖(Complex.Gamma z)⁻¹‖<=_;by_cases b:Complex.Gamma z=0
 ·rw[b,inv_zero,lz];exact(lM _).le
 have h:=((Complex.GammaSeq_tendsto_Gamma z).inv₀ b).norm
 refine(fj h ((mH 0).mono fun n c=>
  rt z c)).trans (exp_le_exp.mpr ?_)
 nlinarith[oY z,nl a (oY z),nl a (mc ‖z‖)]
end Gg
noncomputable section
open Filter Real MeasureTheory Set
open scoped Topology
namespace Gg
lemma xP{u a b:R}(c:0<u)(e:0<=a)(d:0<b):u^a*exp (-b*u)<=exp (a^2/b):=by
 rw[fS c,<-exp_add,Ft,ny d];have f:=jH (sqrt_pos_of_pos c);rw[log_sqrt c.le] at f;have h:=oW (show log u<=2*√u by linarith) (nl e d.le)
 nlinarith[mc (a-b*√u),congrArg (fun x:R=>b^2*x) (sq_sqrt c.le)]
def xh(f:R->C)(k:R):Prop:=∀t:R,0<t->f (1/t)=(↑(t^k):C)*f t
def xi(f:R->C):Prop:=∃b vC:R,0<b/\0<=vC/\∀t:R,1<=t->‖f t‖<=vC*exp (-b*t)
lemma xi.vY{f:R->C}(h:xi f)(r:R):f=O[atTop] fun x=>x^r:=by obtain⟨b,a,c,_,d⟩:=h;refine Asymptotics.IsBigO.trans (g:=fun t:R=>exp (-b*t)) (Asymptotics.IsBigO.of_bound a ?_) (isLittleO_exp_neg_mul_rpow_atTop c r).isBigO;filter_upwards[n7 1] with x e;simpa only[mN (lM _).le] using d x e
def yw(t:R):=if t<=1 then(1:R) else t^(-2:R)
lemma rv:oS yw (Ioi 0):=by
 rw[<-Ioc_union_Ioi_eq_Ioi (zero_le_one:(0:R)<=1),Fu];refine⟨(Fv (C:=(1:R)) (by simp[G9])).congr_fun ?_ iH, (gu (by norm_num:(-2:R)< -1) mf).congr_fun ?_ my⟩
 ·exact fun t a=>by simp[yw,a.2]
 ·exact fun t a=>by simp[yw,not_le.mpr (mem_Ioi.mp a)]
lemma rx{f:R->C}{k b a:R}(q:0<k)(h:xh f k)(g:0<b)(i:0<=a)(j:∀t:R,1<=t->‖f t‖<=a*exp (-b*t))(z:C)(t:R)(d:0<t):‖(t:C)^(z-1) • f t‖<=(a*exp ((k+1+‖z‖)^2/b))*yw t:=by
 rw[norm_smul,na d,gM,Fe];have r:=oY z;have s:=(abs_le.mp (nq z)).1;have v:=ji z;by_cases e:t<=1
 ·let u:=1/t;have c:0<u:=one_div_pos.mpr d;have l:1<=u:=(jj d).mpr e;have m:=h u c;rw[show 1/u=t by simp[u]] at m
  have p:t^(z.re-1)=u^(1-z.re):=by rw[show t=u⁻¹ by simp[u],inv_rpow c.le,<-iS c.le,neg_sub]
  rw[yw,if_pos e,mul_one,m,nh,n5,mN (l2 c k).le,p,<-mul_assoc,<-i1 c]
  calc
   _<=u^(k+1+‖z‖)*(a*exp (-b*u)):=n3 (kt l (by linarith)) (j u l) (oY _) (by positivity)
   _<=_:=by rw[kV];exact oV (xP c (by positivity) g) i
 ·have o:=(not_le.mp e).le;rw[yw,if_neg e]
  calc
   _<=t^(k+1+‖z‖+(-2:R))*(a*exp (-b*t)):=n3 (kt o (by linarith)) (j t o) (oY _) (by positivity)
   _=(a*(t^(k+1+‖z‖)*exp (-b*t)))*t^(-2:R):=by rw[i1 d];ring
   _<=_:=oW (oV (xP d (by positivity) g) i) (by positivity)
lemma ry{f:R->C}{k:R}(c:0<k)(h:xh f k)(d:xi f):y3 (mellin f):=by
 obtain⟨b,a,e,g,i⟩:=d;let D:=a*∫t in Ioi (0:R),yw t;refine⟨1+|D|+(k+1)^2/b,by positivity,fun z=>?_⟩
 let E:=(k+1+‖z‖)^2/b;have o:=oY z
 have j:D<=exp ((1+|D|)*(1+‖z‖)^2):=by
  refine nc (mq _) (nc ?_ (gN _));have p:=iT (show 0<=1+|D| by positivity) (show(1:R)<=(1+‖z‖)^2 by nlinarith)
  linarith
 have l:E<=(k+1)^2/b*(1+‖z‖)^2:=by unfold E;rw[kE,<-lZ];gcongr;nlinarith
 calc
  ‖mellin f z‖<=∫t in Ioi (0:R),(a*exp E)*yw t:=by
   exact norm_integral_le_of_norm_le (rv.integrable.const_mul _) ((gm my).mono fun t m=>
    rx c h e g i z t m)
  _=D*exp E:=by rw[k8];unfold D;ring
  _<=_:=by rw[add_mul,exp_add];exact n3 j (exp_le_exp.mpr l) (lM _).le (lM _).le
end Gg
end
namespace Gg
open Set Real MeasureTheory Filter
open scoped ComplexConjugate Topology
def zE(k q:R)(n:N):R:=q*(n:R)^k⁻¹
def theta(a:zh)(k q t:R):C:=∑' n,a n*(↑(exp (-zE k q n*t)):C)
lemma zK.summable{a:zh}(b:zK a){s:C}(e:1<s.re):LSeriesSummable a s:=by
 let x:=(1+s.re)/2;obtain⟨c,d⟩:=b (x-1) (by unfold x;linarith)
 exact LSeriesSummable_of_le_const_mul_rpow (x:=x) (by unfold x;linarith) ⟨c,fun n _=>d n⟩
lemma zK.yS{a:zh}(b:zK a){s:C}(c:1<s.re):oP (fun n:N=>‖a n‖/(n:R)^s.re):=by have h:oP (oz a s):=b.summable c;refine h.norm.congr fun n=>?_;rw[LSeries.norm_term_eq];by_cases d:n=0<;>simp[d]
lemma rz{q k:R}(a:0<q){n:N}(b:n≠0):0<zE k q n:=by unfold zE;positivity
lemma rA{q k:R}(c:0<k)(a:0<q){n:N}(b:n≠0):q<=zE k q n:=by apply iT a.le;exact one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr b) (by positivity)
lemma wG{a:zh}(d:zK a){k q t:R}(e:0<k)(f:0<q)(g:0<t):oP fun n:N=>‖a n‖*exp (-zE k q n*t):=by
 have h:oP (fun n:N=>‖a n‖/(n:R)^(2:R)):=by simpa using d.yS (s:=2) (by norm_num)
 apply(h.mul_right (exp ((k*2)^2/(q*t)))).of_nonneg_of_le (fun n=>by positivity)
 intro n;by_cases i:n=0
 ·simp[i]
 have b:0<(n:R):=by positivity
 have c:=xP (l2 b k⁻¹) (show 0<=k*2 by positivity) (lY f g)
 rw[<-gO b.le,ku e.ne',show-(q*t)*(n:R)^k⁻¹=-zE k q n*t by unfold zE;ring] at c
 rw[kE,ny (by positivity)]
 exact nc (by ring_nf;exact nM) (oV c (oY (a n)))
lemma vZ{a:zh}(b:zK a){k q t:R}(c:0<k)(d:0<q)(e:0<t):oT (fun n:N=>a n*(↑(exp (-zE k q n*t)):C)) (theta a k q t):=by apply Summable.hasSum;exact(wG b c d e).of_norm_bounded fun n=>by rw[nh,n5,mN (lM _).le]
lemma rB{a:zh}(c:zK a){k q:R}(d:0<k)(e:0<q):oM (theta a k q) (Ioi 0):=by
 intro t b;have h:=half_pos (mem_Ioi.mp b);suffices oM (theta a k q) (Ioi (t/2)) from(this.continuousAt (Ioi_mem_nhds (half_lt_self (mem_Ioi.mp b)))).continuousWithinAt
 refine continuousOn_tsum (f:=fun(n:N) (x:R)=>
  a n*(↑(exp (-zE k q n*x)):C)) (fun _=>by fun_prop)
  (wG c d e h) ?_
 intro n x i;rw[nh,n5,mN (lM _).le];have j:0<=zE k q n:=by unfold zE;positivity
 exact oV (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_Ioi.mp i).le (neg_nonpos.mpr j))) (oY _)
lemma rC{a:zh}(e:zK a){k q:R}(c:0<k)(b:0<q):xi (theta a k q):=by
 let u (n:N):=‖a n‖*exp (-zE k q n*(1/2));have f:oP u:=wG e c b (by norm_num)
 refine⟨q/2,∑' n,u n,half_pos b,iz (fun n=>by unfold u;positivity),fun t h=>?_⟩
 refine tsum_of_norm_bounded (f.hasSum.mul_right _) ?_;intro n;by_cases d:n=0
 ·simp[d,u]
 have g:=rA c b d;unfold u;rw[nh,n5,mN (lM _).le,mul_assoc,<-exp_add];refine oV (exp_le_exp.mpr ?_) (oY _);nlinarith[nl (sub_nonneg.mpr g) (show 0<=t by linarith)]
lemma rD{a:zh}(b:∀n,conj (a n)=a n)(k q t:R):conj (theta a k q t)=theta a k q t:=by simp only[theta,Complex.conj_tsum,fI,km,b]
lemma rE{f:R->C}(a:∀t,conj (f t)=f t)(s:C):mellin f (conj s)=conj (mellin f s):=by
 unfold mellin;rw[<-integral_conj];apply fW my;intro t b;have h:(t:C).arg≠π:=by rw[Complex.arg_ofReal_of_nonneg (mem_Ioi.mp b).le];exact pi_pos.ne
 change(t:C)^(conj s-1)*f t=conj ((t:C)^(s-1)*f t);rw[fI,a,show conj s-1=conj (s-1) by simp,Complex.cpow_conj _ _ h,km]
lemma rF{f:R->C}{k:R}(c:0<k)(d:oM f (Ioi 0))(e:xi f)(h:xh f k):oL C (mellin f)/\∀z:C,mellin f (k-z)=mellin f z:=by
 let P:WeakFEPair C:={f:=f,g:=f,k:=k,ε:=1,f₀:=0,g₀:=0,hf_int:=d.locallyIntegrableOn my,hg_int:=d.locallyIntegrableOn my,hk:=c,hε:=G0,h_feq:=fun x i=>by simpa using h x i,hf_top:=fun r=>by simpa using e.vY r,hg_top:=fun r=>by simpa using e.vY r}
 have a:IsStrongFEPair P:=⟨rfl,rfl⟩;refine⟨by rw[<-show P.f=f from rfl,<-a.Λ_eq];exact a.differentiable_Λ,fun z=>?_⟩
 have b:=P.functional_equation z;rw[a.Λ_eq,a.symm_Λ_eq] at b;change mellin f (k-z)=(1:C) • mellin f z at b;rwa[one_smul] at b
end Gg
noncomputable section
open Filter Finset Real
namespace Gg
section Extension
variable {vR:Type*} [CommMonoidWithZero vR]
def zd(v:N->vR):ArithmeticFunction vR :=⟨fun n=>if Squarefree n then∏p∈n.primeFactors,v p else 0,by simp⟩
lemma zB(v:N->vR){n:N}(h:Squarefree n):zd v n=∏p∈n.primeFactors,v p:=by simp[zd,h]
lemma zL(v:N->vR){n:N}(h:¬Squarefree n):zd v n=0:=by simp[zd,h]
@[simp] lemma rG (v:N->vR):zd v 1=1:=by simp[zB v squarefree_one]
lemma yT(v:N->vR){p:N}(h:p.Prime):zd v p=v p:=by rw[zB v h.prime.squarefree,h.primeFactors,Finset.prod_singleton]
lemma u0(v:N->vR){p:N}(hp:p.Prime){k:N}(a:2<=k):zd v (p^k)=0:=by apply zL;intro b;apply Nat.squarefree_iff_prime_squarefree.mp b p hp;rw[<-sq];exact pow_dvd_pow _ a
lemma wH(v:N->vR):(zd v).IsMultiplicative:=by
 refine⟨rG v,fun{m n} c=>?_⟩;by_cases a:Squarefree m
 ·by_cases b:Squarefree n
  ·rw[zB v ((gP c).mpr ⟨a,b⟩),zB v a,zB v b,Nat.primeFactors_mul a.ne_zero b.ne_zero,prod_union c.disjoint_primeFactors]
  ·rw[zL v b,mul_zero];exact zL v (fun h=>b ((gP c).mp h).2)
 ·rw[zL v a,zero_mul];exact zL v (fun h=>a ((gP c).mp h).1)
end Extension
lemma wI{v:N->R}(a:∀p,0<=v p)(n:N):0<=zd v n:=by
 by_cases h:Squarefree n
 ·rw[zB v h];exact f8 (fun p _=>a p)
 ·rw[zL v h]
lemma u1{v w:N->R}(b:∀p,0<=v p)(h:∀p:N,p.Prime->v p<=w p)(n:N):zd v n<=zd w n:=by
 by_cases a:Squarefree n
 ·rw[zB v a,zB w a];exact prod_le_prod (fun p _=>b p) (fun p hp=>h p (kb hp))
 ·rw[zL v a,zL w a]
lemma rH{K:Type*}[NormedField K](v:N->K)(n:N):‖zd v n‖=zd (fun p=>‖v p‖) n:=by
 by_cases a:Squarefree n
 ·rw[zB _ a,zB _ a,Gi]
 ·rw[zL _ a,zL _ a,lz]
lemma rI(v:N->R)(n:N):zd v n/(n:R)=zd (fun p=>v p/(p:R)) n:=by
 by_cases h:Squarefree n
 ·rw[zB _ h,zB _ h,FY,<-g5,mx h]
 ·rw[zL _ h,zL _ h,FG]
lemma rJ{v:N->R}(c:∀p,0<=v p)(f:oP v)(s:Finset N):∑n∈s,zd v n<=exp (∑' p,v p):=by
 let t:=s.biUnion Nat.primeFactors;classical
 calc
  _=∑n∈s.filter Squarefree,zd v n:=(Gh (filter_subset _ _) fun n d g=>
   zL v (fun h=>g (mem_filter.mpr ⟨d,h⟩))).symm
  _<=∑r∈t.powerset,∏p∈r,v p:=by
   refine vV Nat.primeFactors ?_ ?_ ?_ (fun _ _ _=>f8 fun p _=>c p)
   ·intro a e b i j;have k:=(mem_filter.mp e).2;have l:=(mem_filter.mp i).2;exact(mx k).symm.trans ((congrArg (fun r:Finset N=>∏p∈r,p) j).trans (mx l))
   ·intro r m;obtain⟨a,e,rfl⟩:=mem_image.mp m;exact mem_powerset.mpr fun _ hp=>mem_biUnion.mpr ⟨a,(mem_filter.mp e).1,hp⟩
   ·exact fun _ d=>(zB v (mem_filter.mp d).2).le
  _=∏p∈t,(1+v p):=(prod_one_add _).symm
  _<=∏p∈t,exp (v p):=by refine prod_le_prod (fun p _=>fD mD (c p)) fun p _=>?_;rw[ki];exact gN _
  _<=_:=by rw[<-exp_sum,Ft];exact f.sum_le_tsum t fun p _=>c p
lemma rK{v:N->R}(a:∀p,0<=v p)(b:oP v):oP (fun n=>zd v n):=summable_of_sum_le (wI a) (rJ a b)
lemma rL{v:N->R}(a:∀p,0<=v p)(b:oP fun p=>v p/p):oP (fun n=>zd v n/n):=by simp_rw[rI];exact rK (fun p=>mZ (a p) (by positivity)) b
lemma rM{v:N->C}(i:∀ε:R,0<ε->∀ᶠ p:N in atTop,p.Prime->‖v p‖<=(p:R)^ε):zK (zd v):=by
 intro ε f;obtain⟨a,j⟩:=eventually_atTop.1 (i ε f);let c (p:N):=if p<a then max 1 ‖v p‖else 1;have b (p:N):1<=c p:=by unfold c;split<;>simp
 have d (p:N):0<=c p:=zero_le_one.trans (b p);refine⟨∏p∈range a,c p,fun n=>?_⟩;by_cases e:Squarefree n
 ·rw[zB _ e,Gi]
  calc
   _<=∏p∈n.primeFactors,(c p*(p:R)^ε):=by
    apply prod_le_prod (fun _ _=>oY _);intro p hp;have h:=kb hp;by_cases g:p<a
    ·refine nc (show‖v p‖<=c p by simp[c,g]) ?_
     exact iT (d _) (one_le_rpow (by exact_mod_cast h.one_lt.le) f.le)
    ·exact(j p (le_of_not_gt g) h).trans (jI (by positivity) (b _))
   _<=_:=by
    rw[fv,finsetProd_rpow _ _ (fun _ _=>by positivity),<-g5,mx e]
    apply oW _ (by positivity)
    calc
     _=∏p∈n.primeFactors∩range a,c p:=by symm;refine prod_subset inter_subset_left ?_;intro p hp k;have h:¬p<a:=fun h=>k (mem_inter.mpr ⟨hp,mem_range.mpr h⟩);simp[c,h]
     _<=_:=prod_le_prod_of_subset_of_one_le inter_subset_right (fun _ _=>d _) (fun _ _ _=>b _)
 ·rw[zL _ e,lz];exact nl (f8 fun _ _=>d _) (by positivity)
lemma rN{v:N->C}{a:R}(e:a<1/2)(c:∀p:N,p.Prime->‖v p‖<=(p:R)^a):vX (zd v):=by
 refine⟨a,1,e,mf,fun p hp=>?_⟩;let b (j:N):=(-1:C)^(j+1)*(v p)^j/j;have i:(1:R)<p:=by exact_mod_cast hp.one_lt
 refine⟨b,by simp[b,yT v hp],?_,?_⟩
 ·intro j k;simp only[b,mW,nh,kl,lB,il,Ga,one_mul,g7];rw[mul_comm (j:R),fw (by positivity)]
  exact(ga (by positivity) (by exact_mod_cast k)).trans (oX (oY _) (c _ hp) _)
 ·intro z l;have m:‖v p‖<=p:=(c p hp).trans (kv i.le (by linarith))
  have d:‖v p*z‖<1:=by rw[nh];exact(oW m (oY z)).trans_lt ((js l (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity:(p:R)≠0)))
  have o:1+v p*z≠0:=by intro h;rw[ki,add_eq_zero_iff_eq_neg] at h;simp[h] at d
  refine⟨os (1+v p*z),?_,?_⟩
  ·have h:=Complex.hasSum_taylorSeries_log d
   have q:=(ix (f:=fun j:N=>
    (-1:C)^(j+1)*(v p*z)^j/j) (g:=os (1+v p*z)) 1).mpr
    (by simpa using h)
   refine q.congr_fun ?_;intro j;unfold b;rw[lZ];ring
  ·rw[Complex.exp_log o];let F (j:N):=zd v (p^j)*z^j
   have r:oT (fun j=>F (j+2)) 0:=by
    have s (j:N):F (j+2)=0:=by simp[F,u0 v hp (Nat.le_add_left 2 j)]
    simp_rw[s];exact hasSum_zero
   simpa[F,gQ,yT v hp] using(ix 2).mp r
end Gg
end
namespace Gg
open Real
open scoped ComplexConjugate
def xQ{k q:R}(a:0<k)(b:0<q):zO:=⟨q^(-k),l2 b _,1,fun _=>k,fun _=>0,fun _=>a,fun _=>nM,1,il⟩
lemma rO{k q:R}(b:0<k)(a:0<q)(s:C):(xQ b a).zP s=(q:C)^(-(k*s))*Complex.Gamma (k*s):=by change(↑(q^(-k)):C)^s*(∏_:Fin 1,Complex.Gamma (k*s+0))=_;simp only[add_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin,gt];rw[<-g0 a.le,Fk,Gp]
def continuation(a:zh)(k q:R)(s:C):C:=mellin (theta a k q) (k*s)*(q:C)^(k*s)*(Complex.Gamma (k*s))⁻¹
lemma u2(a:zh){k q:R}(c:0<k)(b:0<q)(s:C)(d:0<s.re):(xQ c b).zP s*continuation a k q s=mellin (theta a k q) (k*s):=by
 have e:Complex.Gamma (k*s)≠0:=j0 (by rw[kG];positivity)
 have f:(q:C)^(k*s)≠0:=Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr b.ne'));rw[rO,continuation,ja];field_simp
lemma rP{k q:R}(a:0<k)(b:0<q)(n:N)(r:R):zE k q n^(k*r)=q^(k*r)*(n:R)^r:=by rw[zE,FI b.le (by positivity),<-gO (by positivity:0<=(n:R)),ku a.ne']
lemma rQ{k q:R}(a:0<k)(b:0<q)(n:N)(s:C):(zE k q n:C)^(k*s)=(q:C)^(k*s)*(n:C)^s:=by rw[zE,k5,Complex.mul_cpow_ofReal_nonneg b.le (by positivity),<-g0 (by positivity:0<=(n:R)),iv,ku (Complex.ofReal_ne_zero.mpr a.ne'),nG]
lemma rR{a:zh}(f:zK a){k q:R}(d:0<k)(b:0<q)(s:C)(g:0<s.re)(h:oP (fun n:N=>‖a n‖/(n:R)^s.re)):iq a s (continuation a k q s):=by
 have e:0<((k:C)*s).re:=by rw[kG];exact lY d g
 have i:oP fun n:N=>‖a n‖/zE k q n^((k:C)*s).re:=by simp_rw[kG,rP d b,mul_comm (q^(k*s.re)),<-Gc];exact h.div_const _
 have H:=hasSum_mellin (a:=a) (p:=zE k q) (F:=theta a k q) (fun n=>by
  by_cases c:n=0
  ·exact .inl (by simp[c])
  ·exact .inr (rz b c)) e (fun _ j=>vZ f d b j) i
 refine((H.mul_right ((q:C)^(k*s))).mul_right ((Complex.Gamma (k*s))⁻¹)).congr_fun ?_;intro n;by_cases c:n=0
 ·simp[c]
 rw[lK c,rQ d b];have l:=j0 e;have m:(q:C)^(k*s)≠0:=Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr b.ne'));field_simp
lemma rS{a:zh}(b:zK a){k q:R}(d:0<k)(e:0<q)(s:C)(c:1<s.re):iq a s (continuation a k q s):=rR b d e s (zero_lt_one.trans c) (b.yS c)
lemma rT{a:zh}(d:zK a)(i:∀n,conj (a n)=a n){k q:R}(b:0<k)(c:0<q)(h:xh (theta a k q) k):yv a (xQ b c) 0 (continuation a k q):=by
 have g:=rC d b c;obtain⟨j,l⟩:=rF b (rB d b c) g h;refine⟨?_,?_,?_,?_⟩
 ·have e:oL C (fun z:C=>(k:C)*z):=by fun_prop
  exact((j.comp e).mul (e.const_cpow (.inl (Complex.ofReal_ne_zero.mpr c.ne')))).mul (Complex.differentiable_one_div_Gamma.comp e)
 ·have m:y3 (fun z:C=>(q:C)^(k*z)):=by simpa only[Gp,neg_neg] using(ro c).wF (-(k:C))
  exact((((ry b h g).wF k).mul m).mul (ru.wF k)).rn
 ·intro s f;rw[g8,i7];exact rS d b c s f
 ·intro s f p
  have o:0<(1-conj s).re:=by rw[gM,Fe,G5];linarith
  rw[g8,i7,g8,i7,u2 a b c s f,u2 a b c _ o,kq,mul_one,l];change _=(1:C)*_;rw[one_mul,show(k:C)*conj s=conj (k*s) by simp,rE (rD i k q),fJ]
end Gg
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Gg
lemma yc{x:R}{p:N}:p∈zv x<->p.Prime/\(p:R)<=x:=by
 rw[zv,mem_filter,mem_Icc];constructor
 ·rintro⟨⟨_,h⟩,hp⟩;exact⟨hp,(fa hp.ne_zero).mp h⟩
 ·rintro⟨hp,h⟩;exact⟨⟨hp.one_lt.le,la h⟩,hp⟩
end Gg
end
namespace Gg
open Real Finset
def ze(x y:R):=zv y \ zv x
@[simp] lemma yj {x y:R} {p:N}:
 p∈ze x y<->p.Prime/\x<p/\(p:R)<=y:=by
 rw[ze,Finset.mem_sdiff,yc,yc]
 exact⟨fun h=>⟨h.1.1,lt_of_not_ge (fun a=>h.2 ⟨h.1.1,a⟩),h.1.2⟩,fun h=>⟨⟨h.1,h.2.2⟩,fun a=>h.2.1.not_ge a.2⟩⟩
lemma u3:Monotone zv:=by intro x y h p hp;obtain⟨hp,a⟩:=yc.mp hp;exact yc.mpr ⟨hp,a.trans h⟩
lemma wJ{M:Type*}[AddCommGroup M](f:N->M){x y:R}(h:x<=y):∑p∈ze x y,f p=∑p∈zv y,f p-∑p∈zv x,f p:=by exact eq_sub_of_add_eq (sum_sdiff (u3 h))
lemma u4(x:R):Chebyshev.theta x=∑p∈zv x,log p:=by unfold Chebyshev.theta zv;rw[show Ioc 0 ⌊x⌋₊=Icc 1 ⌊x⌋₊ by ext n;simp;omega]
lemma xR{x y:R}(a:2<=x)(b:y<=2*x)(c:0<y):log y<=2*log x:=by
 have d:0<x:=by linarith
 calc
  _<=log (2*x):=l7 c b
  _=log 2+log x:=log_mul iC d.ne'
  _<=_:=by linarith[l7 iA a]
lemma xS(k:N){a c:R}(e:0<a)(f:0<c):∀ᶠ x:R in atTop,log x^k<=c*x^a:=by filter_upwards[((isLittleO_log_rpow_rpow_atTop (k:R) e).def f),n7 1] with x b d;rw[ni,mN (lT (log_nonneg d) _),mN (iD (zero_le_one.trans d) _)] at b;exact b
def xT(e:R):Prop:=∀ᶠ x:R in atTop,∀y:R,x^e<=y-x->y<=2*x->(y-x)/(32*log x)<=((ze x y).card:R)/\((ze x y).card:R)<=4194304*(y-x)/log x
instance:Nonempty (oC (0:R) 1):=⟨⟨1/2,by constructor<;>norm_num⟩⟩
def wK:=Classical.epsilon (fun e:oC (0:R) 1=>xT e)
def E:R:=wK
lemma xj:0<E:=wK.property.1
lemma yU:E<1:=wK.property.2
structure zi:Prop where
 yx:xT E
end Gg
noncomputable section
open Real Finset Filter Ee
namespace Gg
lemma u5{x h:R}(b:0<x)(j:0<h)(c:h<=x):xg x h=∑p∈ze x (x+h),log p*zn (1/4*log (1+h/x)) (log x-log p):=by
 have d:0<1/4*log (1+h/x):=oZ (by positivity) (yR (by positivity) ((k4 b).mpr c))
 unfold xg;rw[show Ioc 0 ⌊x+h⌋₊=Icc 1 ⌊x+h⌋₊ by ext n;simp;omega]
 symm
 refine(kN (s₂:=ze x (x+h)) rfl (g:=fun p=>
  ArithmeticFunction.vonMangoldt p*zn (1/4*log (1+h/x)) (log x-log p)) ?_).trans ?_
 ·exact fun p hp=>by rw[ArithmeticFunction.vonMangoldt_apply_prime (yj.mp hp).1]
 ·apply Gh (show ze x (x+h)⊆zv (x+h) from sdiff_subset);intro p hp e;have a:=yc.mp (show p∈zv (x+h) from hp);have f:(p:R)<=x:=le_of_not_gt fun i=>e (yj.mpr ⟨a.1,i,a.2⟩);rw[r3 d (sub_nonneg.mpr (l7 (Nat.cast_pos.mpr a.1.pos) f)),mul_zero]
lemma rU{x h z p:R}(c:0<z)(q:0<h)(e:32*h<=z)(s:z=x-h)(hp:x<p)(t:p<=x+h):z/(196608*h)<=zn (1/4*log (1+32*h/z)) (log z-log p):=by
 let a:=1/4*log (1+32*h/z);let r:=log p-log z
 have f:4*(h/z)<=a:=by
  unfold a;have v:=yR (by positivity) ((k4 c).mpr e)
  simp only[mw] at v ⊢;linarith
 have g:a<=8*(h/z):=by
  unfold a;have v:=jH (by positivity:0<1+32*h/z)
  simp only[mw] at v ⊢;linarith
 have i:0<a:=oZ (by positivity) f
 have j:0<p:=by linarith
 have d:r=log (1+(p-z)/z):=by rw[show 1+(p-z)/z=p/z by field_simp;ring,log_div j.ne' c.ne']
 have k:h/z<=(p-z)/z:=ns (by linarith) c.le
 have u:(p-z)/z<=2*(h/z):=by rw[<-mw];exact ns (by linarith) c.le
 have l:0<(p-z)/z:=oZ (by positivity) k
 have m:a<=16*r:=by rw[d];linarith[yR l.le ((k4 c).mpr (by linarith))]
 have w:r<=a:=by rw[d];linarith[jH (by positivity:0<1+(p-z)/z)]
 have y:0<r:=by linarith
 have o:zn a (log z-log p)=r^3/(6*a^4):=by
  rw[show log z-log p=-r by unfold r;ring,zn,nK (by linarith:-r<=0),m7 (by linarith:0<=-r+a),m7 (by linarith:0<=-r+2*a),m7 (by linarith:0<=-r+3*a),m7 (by linarith:0<=-r+4*a)]
  ring
 change _<=zn a _;rw[o];apply nc (b:=1/(24576*a))
 ·rw[<-mw,ny c] at g;field_simp;linarith
 ·field_simp;linarith only[oX i.le m 3]
lemma rV:∃e:oC (0:R) 1,xT e:=by
 obtain⟨e,o,v,w⟩:=rm;obtain⟨X,q⟩:=eventually_atTop.mp w;refine⟨⟨e,o,v⟩,?_⟩;unfold xT;filter_upwards[n7 2,n7 (2*X)] with x A L y j B;let h:=y-x;have b:0<x:=by linarith
 have D:0<log x:=kI (by linarith)
 have r:=(l2 b e).trans_le (show x^e<=h from j);have k:h<=x:=by unfold h;linarith
 have s:x+h=y:=by unfold h;ring
 have l:x<=y:=by linarith
 have E:((ze x y).card:R)*log x<=∑p∈ze x y,log p:=by rw[<-mm,<-ia];exact kh fun p hp=>l7 b (yj.mp hp).2.1.le
 constructor
 ·let a:=1/4*log (1+h/x);have c:1/8*(h/x)<=a:=yR (by positivity) ((k4 b).mpr k)
  have f:0<a:=oZ (by positivity) c
  have d:=(q x (by linarith) h j k).1
  rw[u5 b r k,s] at d
  have m:x/2<=∑_p∈ze x y,2*log x*(1/a):=by refine d.trans (kh fun p hp=>?_);obtain⟨_,hp,F⟩:=yj.mp hp;exact n3 (xR A (F.trans B) (b.trans hp)) (xe f _).2 (xe f _).1 (by positivity)
  rw[ia,mm] at m;field_simp at m c;rw[nR (by positivity)]
  linarith only[m,c,s]
 rw[ny D];by_cases g:32*h<=x-h
 ·let z:=x-h;have i:0<z:=by unfold z;linarith
  have G:X<=z:=by unfold z;linarith
  have H:z^e<=32*h:=(ju i.le (show z<=x by unfold z;linarith) o.le).trans (by change x^e<=h at j;linarith)
  have d:=(q z G (32*h) H g).2;rw[u5 i (by positivity) g] at d
  have J:ze x y⊆ze z (z+32*h):=by intro p hp;obtain⟨hp,t,K⟩:=yj.mp hp;unfold z;exact yj.mpr ⟨hp,by linarith,by linarith⟩
  have c:=yR (by positivity) ((k4 i).mpr (show 32*h<=z from g))
  have f:0<1/4*log (1+32*h/z):=oZ (by positivity) c
  have u:(∑p∈ze x y,log p)*(z/(196608*h))<=17*z:=by
   rw[Gd];refine nc (kh fun p hp=>?_) ((jb J ?_).trans d)
   ·obtain⟨_,t,K⟩:=yj.mp hp;exact oV (rU i r (show 32*h<=z from g) rfl t (by linarith)) (lj _)
   ·exact fun p _ _=>nl (lj _) (xe f _).1
  field_simp at u;linarith
 ·have u:=Chebyshev.theta_le_log4_mul_x (b.le.trans l);have M:=oW (jH (by norm_num:(0:R)<4)) (b.le.trans l)
  rw[wJ _ l,<-u4,<-u4] at E;linarith[Chebyshev.theta_nonneg x]
lemma rW:zi:=⟨Classical.epsilon_spec rV⟩
end Gg
end
namespace Gg
open Real Finset Filter
lemma u6{M:Type*}[AddCommMonoid M](f:N->M)(a:∀p,¬Nat.Prime p->f p=0)(x:R):∑p∈zv x,f p=∑p∈range (⌊x⌋₊+1),f p:=by
 apply Gh
 ·intro p h;exact mem_range.mpr (Nat.lt_succ_of_le (la (yc.mp h).2))
 ·intro p hp b;apply a;intro h;exact b (yc.mpr ⟨h,(fa h.ne_zero).mp (Nat.lt_succ_iff.mp (mem_range.mp hp))⟩)
namespace Dyadic
def z8(p:N):=Nat.log 2 p
def rank(j n:N):=((range n).filter fun p=>p.Prime/\z8 p=j).card
def y8(d p:N):Prop:=p.Prime/\(z8 p)^d ∣ rank (z8 p) (p+1)
instance (d p:N):Decidable (y8 d p):=by unfold y8;infer_instance
def zC(d p:N):R:=if p.Prime then((z8 p:R)^d)⁻¹ else 0
def y4(d p:N):R:=if y8 d p then 1 else 0
lemma rX{p j:N}(hp:p≠0):z8 p=j<->2^j<=p/\p<2^(j+1):=by
 constructor
 ·rintro rfl;exact⟨j4 2 hp,kY hO _⟩
 exact fun h=>g1 h.1 h.2
lemma u7{p:N}(hp:p.Prime):0<z8 p:=Nat.log_pos hO hp.two_le
lemma u8(j n:N):rank j (n+1)=rank j n+if n.Prime/\z8 n=j then 1 else 0:=by simp only[rank,range_add_one,filter_insert];split<;>simp
lemma yx(d j n:N):(∑p∈range n,if z8 p=j then y4 d p else 0)=((rank j n/j^d:N):R):=by
 induction n with
 |zero=>simp[rank]
 |succ n ih=>
  rw[gQ,ih,u8];by_cases a:z8 n=j
  ·by_cases hp:n.Prime
   ·simp[a,hp,Nat.succ_div,y4,y8,u8]
   ·simp[hp,y4,y8]
  simp[a]
lemma y5(d j n:N):(∑p∈range n,if z8 p=j then zC d p else 0)=rank j n/(j:R)^d:=by
 calc
  _=∑_p∈(range n).filter (fun p=>p.Prime/\z8 p=j),((j:R)^d)⁻¹:=by rw[sum_filter];apply kN rfl;intro p _;by_cases hp:z8 p=j<;>simp[hp,zC]
  _=_:=by rw[ia,mm,<-div_eq_mul_inv];rfl
lemma u9(n r:N):((n/r:N):R)<=(n:R)/r/\(n:R)/r<=((n/r:N):R)+1:=by
 by_cases a:r=0
 ·simp[a]
 have b:0<(r:R):=by positivity
 rw[ny b,nR b];constructor
 ·exact_mod_cast Nat.div_mul_le_self n r
 exact_mod_cast (Nat.lt_mul_div_succ n (lH a)).le.trans_eq (Nat.mul_comm r (n/r+1))
lemma rY(d j n:N):(∑p∈range n,if z8 p=j then y4 d p else 0)<=∑p∈range n,if z8 p=j then zC d p else 0:=by rw[yx,y5,<-ks];exact(u9 _ _).1
lemma rZ(d n:N):(∑p∈range n,y4 d p)<=∑p∈range n,zC d p:=by
 have h (f:N->R):(∑j∈range n,∑p∈range n,if z8 p=j then f p else 0)=∑p∈range n,f p:=by rw[sum_comm];refine kN rfl fun p hp=>?_;have a:z8 p∈range n:=mem_range.mpr ((Nat.log_le_self 2 p).trans_lt (mem_range.mp hp));simp[a]
 rw[<-h (y4 d),<-h (zC d)];exact kh fun j _=>rY d j n
lemma ua{p:N}(hp:p.Prime):z8 p*log 2<=log p/\log p<((z8 p:R)+1)*log 2:=by
 obtain⟨b,c⟩:=(rX hp.ne_zero).mp (rfl:z8 p=z8 p);have h:=l7 (by positivity:(0:R)<2^z8 p) (show(2:R)^z8 p<=p by exact_mod_cast b)
 have a:=log_lt_log (Nat.cast_pos.mpr hp.pos) (show(p:R)<2^(z8 p+1) by exact_mod_cast c)
 rw[log_pow] at h;rw[log_pow,mz,l8] at a;exact⟨h,a⟩
lemma ub{p:N}(hp:p.Prime)(a:4<=log p):log p<=z8 p:=by
 have b:=oV (show log 2<=3/4 by linarith[log_two_lt_d9]) (show(0:R)<=(z8 p:R)+1 by positivity)
 linarith[(ua hp).2]
lemma q0(d p:N)(a:4<=log p):zC d p<=(log p^d)⁻¹:=by
 rw[zC];split
 next hp=>
  have b:0<log p:=by linarith
  exact fb (by positivity) (oX b.le (ub hp a) d)
 exact inv_nonneg.mpr (lT (lj _) _)
lemma q1{x y:R}(e:2<=x)(f:y<=2*x){p:N}(hp:p∈ze x y):z8 p=z8 ⌊x⌋₊\/z8 p=z8 ⌊x⌋₊+1:=by
 obtain⟨hp,a,g⟩:=yj.mp hp;have c:=kY (b:=2) hO ⌊x⌋₊;have h:x<(2:R)^(z8 ⌊x⌋₊+1):=(nP _).trans_le (by unfold z8;exact_mod_cast c)
 have d:p<2^(z8 ⌊x⌋₊+1+1):=by
  have:(p:R)<2^(z8 ⌊x⌋₊+1+1):=by rw[pow_succ];linarith
  exact_mod_cast this
 have i:z8 p<z8 ⌊x⌋₊+1+1:=(Nat.log_lt_iff_lt_pow hO hp.ne_zero).mpr d;have j:z8 ⌊x⌋₊<=z8 p:=Fr (Fo a.le);omega
lemma uc(d j:N){x y:R}(h:x<=y):|∑p∈ze x y,(if z8 p=j then y4 d p-zC d p else 0)|<=1:=by
 let f (p:N):=if z8 p=j then y4 d p-zC d p else 0;have b (p:N) (hp:¬p.Prime):f p=0:=by simp[f,zC,y4,y8,hp]
 have a (n:N):-1<=∑p∈range n,f p/\∑p∈range n,f p<=0:=by
  have e (p:N):f p=(if z8 p=j then y4 d p else 0)-(if z8 p=j then zC d p else 0):=by unfold f;split<;>simp
  simp only[e,jA,yx,y5,<-ks];have c:=u9 (rank j n) (j^d);constructor<;>linarith[c.1,c.2]
 change|∑p∈ze x y,f p|<=1;rw[wJ f h,u6 f b,u6 f b,F6];constructor<;>linarith[(a (⌊y⌋₊+1)).1,(a (⌊x⌋₊+1)).2,(a (⌊x⌋₊+1)).1,(a (⌊y⌋₊+1)).2]
lemma q2(d:N){x y:R}(b:2<=x)(h:x<=y)(c:y<=2*x):|(((ze x y).filter (y8 d)).card:R)-∑p∈ze x y,zC d p|<=2:=by
 let j:=z8 ⌊x⌋₊;let E (k p:N):=if z8 p=k then y4 d p-zC d p else 0
 have e:(((ze x y).filter (y8 d)).card:R)-∑p∈ze x y,zC d p=(∑p∈ze x y,E j p)+∑p∈ze x y,E (j+1) p:=by rw[<-sum_boole,<-jA,<-G8];apply kN rfl;intro p hp;rcases q1 b c hp with a|a<;>simp[E,y4,j,a]
 rw[e];exact(Gg _ _).trans ((nT (uc d j h) (uc d (j+1) h)).trans (by norm_num))
lemma q3(d:N){x y:R}(q:2<=x)(i:4<=log x)(j:y<=2*x):(ze x y).card/(2*log x)^d<=∑p∈ze x y,zC d p/\∑p∈ze x y,zC d p<=(ze x y).card/log x^d:=by
 have k:0<log x:=by linarith
 have a:0<x:=by linarith
 have b (p:N) (hp:p∈ze x y):((2*log x)^d)⁻¹<=zC d p/\zC d p<=(log x^d)⁻¹:=by
  obtain⟨hp,c,l⟩:=yj.mp hp;have e:=l7 a c.le;have m:=l7 (a.trans c) (l.trans j);rw[log_mul iC a.ne'] at m;have f:0<(z8 p:R):=Nat.cast_pos.mpr (u7 hp)
  have o:(z8 p:R)<=2*log x:=by linarith[(ua hp).1,log_two_lt_d9,oV (show(2:R)/3<=log 2 by linarith[log_two_gt_d9]) f.le]
  rw[zC,if_pos hp];exact⟨fb (by positivity) (oX f.le o _),fb (by positivity) (oX k.le (e.trans (ub hp (i.trans e))) _)⟩
 have g:=kh (s:=ze x y) (fun p hp=>(b p hp).1);have h:=kh (s:=ze x y) (fun p hp=>(b p hp).2);rw[ia,mm,<-div_eq_mul_inv] at g h;exact⟨g,h⟩
lemma q4(h:zi)(d:N):∀ᶠ x:R in atTop,∀y:R,x^(E:R)<=y-x->y<=2*x->(y-x)/(2^(d+6)*log x^(d+1))<=(((ze x y).filter (y8 d)).card:R)/\(((ze x y).filter (y8 d)).card:R)<=4194305*(y-x)/log x^(d+1):=by
 filter_upwards[h.yx,n7 2,tendsto_log_atTop.eventually_ge_atTop 4,
  xS (d+1) xj (by positivity:(0:R)<1/(2*2^(d+6)))]
  with x a c k e y f b
 have u:0<log x:=by linarith
 have l:x<=y:=by linarith[iD (by linarith:0<=x) (E)]
 have g:=abs_le.mp (q2 d c l b);obtain⟨m,o⟩:=q3 d c k b;obtain⟨a,p⟩:=a y f b;have i:=(ns a (by positivity:0<=(2*log x)^d)).trans m
 have q:=o.trans (ns p (by positivity:0<=log x^d))
 rw[Gc] at i
 have j:2<=(y-x)/(2^(d+6)*log x^(d+1)):=by
  rw[lm,inv_mul_eq_div,ny (by positivity)] at e
  rw[ny (by positivity)]
  linarith only[f,e]
 have r:(y-x)/(32*log x*(2*log x)^d)=2*((y-x)/(2^(d+6)*log x^(d+1))):=by rw[lZ,fF,pow_succ];field_simp;ring
 have s:4194304*(y-x)/log x/log x^d=4194304*((y-x)/log x^(d+1)):=by rw[pow_succ];field_simp
 have t:(y-x)/(2^(d+6)*log x^(d+1))<=(y-x)/log x^(d+1):=by
  apply ng (by linarith) (by positivity)
  exact jI (by positivity) (lQ Fw)
 constructor
 ·linarith only[g,i,j,r]
 ·rw[show 4194305*(y-x)/log x^(d+1)=4194305*((y-x)/log x^(d+1)) by ring]
  linarith only[g,q,j,s,t]
end Dyadic
end Gg
noncomputable section
open Real Finset
namespace Gg
def yV:=Dyadic.zC 37
def zl:=Dyadic.y8 37
instance (p:N):Decidable (zl p):=inferInstanceAs (Decidable (Dyadic.y8 37 p))
def y6(x y:R):=(ze x y).filter zl
def yC(x y:R):=(ze x y).filter (fun p=>¬zl p)
@[simp] lemma xk {p:N} {x y:R}:
 p∈y6 x y<->(p.Prime/\x<p/\(p:R)<=y)/\zl p:=by
 simp[y6]
@[simp] lemma yW {p:N} {x y:R}:
 p∈yC x y<->(p.Prime/\x<p/\(p:R)<=y)/\¬zl p:=by
 simp[yC]
lemma ud(p:N):0<=yV p/\yV p<=1:=by
 unfold yV Dyadic.zC;split
 next hp=>
  exact⟨by positivity,fx (lQ (Nat.one_le_cast.mpr (Dyadic.u7 hp)))⟩
 exact⟨nM,mD⟩
lemma q5{p:N}(hp:zl p):p.Prime:=hp.1
lemma zi.wL(h:zi):∀ᶠ x:R in atTop,∀y:R,x^(E:R)<=y-x->y<=2*x->(y-x)/(2^43*log x^38)<=((y6 x y).card:R)/\((y6 x y).card:R)<=4194305*(y-x)/log x^38:=Dyadic.q4 h 37
lemma zi.q6(h:zi):∀ᶠ x:R in atTop,∀y:R,x^(E:R)<=y-x->y<=2*x->(y-x)/(64*log x)<=((yC x y).card:R):=by
 filter_upwards[h.yx,h.wL,n7 1,tendsto_log_atTop.eventually_ge_atTop 268435520] with x d e f g y a b;have i:0<log x:=by linarith
 have m:=iD (nc mD f) (E);have hp:268435520<=log x^37:=g.trans (le_self_pow₀ (by linarith) (by decide))
 have j:4194305*(y-x)/log x^38<=(y-x)/(64*log x):=by
  rw[pow_succ,lv (by positivity) (by positivity)]
  linarith only[oW hp (nl (show 0<=y-x by linarith) i.le)]
 have k:((y6 x y).card:R)+(yC x y).card=(ze x y).card:=by exact_mod_cast card_filter_add_card_filter_not (s:=ze x y) zl
 have l:=(e y a b).2.trans j;have c:=(d y a b).1;rw[show(y-x)/(32*log x)=2*((y-x)/(64*log x)) by field_simp;ring] at c
 linarith only[k,l,c]
end Gg
end
namespace Gg
open Filter Finset Real
open scoped ComplexConjugate
def zX(p:N):R:=(log p^3)⁻¹
lemma xU(p:N):0<=zX p:=inv_nonneg.mpr (lT (lj p) _)
lemma wM(k:N)(a:1<k):oP (fun n:N=>(log n^k)⁻¹/(n:R)):=by
 apply(summable_condensed_iff_of_eventually_nonneg _ _).mp
 ·refine((summable_nat_pow_inv.mpr a).mul_right (log 2^k)⁻¹).congr ?_;intro n;simp only[ks,jY,log_pow,lZ,mul_inv_rev];rw[lb _ (by positivity),mul_comm]
 ·filter_upwards with n;exact mZ (inv_nonneg.mpr (lT (lj n) _)) (by positivity)
 ·filter_upwards[n7 2] with n b;have c:(1:R)<n:=by exact_mod_cast b
  have d:=kI c;have e:=lj (n+1);gcongr;all_goals omega
lemma q7:oP fun n=>zX n^2/n:=by
 convert wM 6 (by decide) using 1
 ext n;simp only[zX,inv_pow,<-fE]
end Gg
noncomputable section
open Real Finset
namespace Gg
lemma q8{f g w:N->R}(h:∀k,∑i∈range k,f i<=∑i∈range k,g i)(b:∀i,0<=w i)(c:Antitone w)(n:N):∑i∈range n,f i*w i<=∑i∈range n,g i*w i:=by
 suffices ∀m:N,(∑i∈range m,(g i-f i))*w m<=∑i∈range m,(g i-f i)*w i by
  have d:=this n;have e:0<=∑i∈range n,(g i-f i):=by rw[jA];exact sub_nonneg.mpr (h _)
  have a:=(nl e (b n)).trans d;simp_rw[sub_mul,jA] at a;exact sub_nonneg.mp a
 intro m;induction m with
 |zero=>simp
 |succ m ih=>
  apply nc (oV (c (jT m)) (by rw[jA];exact sub_nonneg.mpr (h _)))
  rw[gQ,gQ,add_mul];exact fR ih _
lemma q9(k:N):AntitoneOn (fun x:R=>log x^k/x) (Set.Ici (exp (k:R))):=by
 have a {x:R} (a:x∈Set.Ici (exp (k:R))):0<x:=(lM _).trans_le a;have b {x:R} (h:x∈Set.Ici (exp (k:R))):=((lV (a h).ne').pow k).div (gL x) (a h).ne';apply kB (convex_Ici _) (fun _ h=>(b h).continuousAt.continuousWithinAt) (fun _ h=>(b (gn h)).differentiableAt.differentiableWithinAt);intro x h;have c:=a (gn h);have d:=(Real.le_log_iff_exp_le c).mpr (gn h);rw[(b (gn h)).deriv];apply ln _ (mc _);rw[mul_assoc,f2 c.ne',mul_one,mul_one];apply sub_nonpos.mpr;cases k with
 |zero=>simp
 |succ k=>
  rw[Nat.succ_sub_one,gw];exact oW d (lT ((n6 _).trans d) _)
lemma qa:oP (fun p:N=>(if zl p then log p^35 else 0)/(p:R)):=by
 let y (p:N):=max (exp 35) (p:R);let w (p:N):=log (y p)^35/y p;have a (p:N):exp 35<=y p:=lx _ _;have e (p:N):0<y p:=(lM _).trans_le (a p);have b (p:N):0<=w p:=mZ (lT (log_nonneg ((one_le_exp (by norm_num)).trans (a p))) _) (e p).le
 have k:Antitone w:=by
  intro i j l;apply q9 35
  ·simpa using a i
  ·simpa using a j
  ·exact max_le_max nM (Nat.cast_le.mpr l)
 have c:=(mO (R:=R)).eventually_ge_atTop (exp 35);have d (p:N) (hp:exp 35<=(p:R)):w p=log p^35/(p:R):=by simp[w,y,nK hp]
 have m:oP fun p=>yV p*w p:=by
  have o:oP fun p:N=>(log p^2)⁻¹/(p:R):=wM 2 (by decide)
  refine(o.of_nonneg_of_le (g:=fun p:N=>if exp 35<=(p:R) then yV p*w p else 0) (fun p=>by split;exact nl (ud p).1 (b p);exact nM) ?_).congr_atTop ?_
  ·intro p;split
   next h=>
    have q:0<log (y p):=kI ((one_lt_exp_iff.mpr (by norm_num)).trans_le (a p))
    have r:=d p h
    have s:y p=p:=nK h
    rw[s] at q
    apply nc (oW
     (Dyadic.q0 37 p (by have u:=(kU ((lM 35).trans_le h)).mpr h;linarith)) (b p))
    rw[r]
    exact ko (by rw[<-mw];congr 1;field_simp)
   next=>positivity
  ·filter_upwards[c] with p hp;exact if_pos hp
 let f (p:N):R:=if zl p then 1 else 0;have t:oP fun p=>f p*w p:=summable_of_sum_range_le (fun p=>nl (by unfold f;split<;>norm_num) (b p)) (fun n=>(q8 (f:=f) (g:=yV) (Dyadic.rZ 37) b k n).trans (m.sum_le_tsum _ (fun i _=>nl (ud i).1 (b i))))
 apply t.congr_atTop;filter_upwards[c] with p hp;rw[d p hp];simp[f,ite_mul,ite_div]
end Gg
end
namespace Gg
open Real Finset
inductive Mode
 |large
 deriving DecidableEq
namespace Mode
def δ(_:Mode):=(1-E)/16
def z9(d:Mode):N:=⌈d.δ⁻¹⌉₊
def k(d:Mode):R:=d.z9+4
def σ(_:Mode):R:=0
def β(d:Mode):=d.k⁻¹
def zT(_:Mode):R:=1/8
def z5(d:Mode) (x:R):=x^(1-d.δ)
variable (d:Mode)
lemma zw:0<d.k:=by unfold k;positivity
lemma xl:0<d.δ:=by unfold δ;linarith[yU]
lemma ue:d.δ<1:=by unfold δ;linarith[xj]
lemma wN:0<d.z9:=Nat.ceil_pos.mpr (inv_pos.mpr d.xl)
lemma xV:0<=d.σ:=nM
lemma xW:d.σ<d.β:=inv_pos.mpr d.zw
lemma wO:0<d.β:=d.xW
lemma xm:d.β<1/2:=by
 rw[β,inv_eq_one_div,gX d.zw (by norm_num),k]
 linarith[n6 (α:=R) d.z9]
lemma uf:1<=d.σ+d.β+d.δ*d.z9:=by have h:=oV (f1 d.δ⁻¹) d.xl.le;rw[mul_inv_cancel₀ d.xl.ne'] at h;change 1<=d.δ*d.z9 at h;linarith[d.wO,d.xV]
lemma qb:0<d.zT:=by norm_num[zT]
lemma qc:d.δ<(1-E)*d.zT:=by unfold δ zT;linarith[yU]
lemma zQ{x:R}(a:0<x):0<d.z5 x:=l2 a _
lemma qd{x:R}(a:1<=x):1<=d.z5 x:=ky a (sub_nonneg.mpr d.ue.le)
lemma qe{x y:R}(a:0<=x)(b:x<=y):d.z5 x<=d.z5 y:=ju a b (sub_nonneg.mpr d.ue.le)
lemma xn{x:R}(a:0<x):d.z5 x=x/x^d.δ:=by rw[z5,rpow_sub a,rpow_one]
lemma ug{a ε:R}(e:0<ε):∀ᶠ x in atTop,a*d.z5 x<=ε*x:=by
 filter_upwards[(iy d.xl).eventually_ge_atTop (a/ε),mH 0] with x b c;rw[d.xn c,<-mw,nR (by positivity)]
 rw[nR e] at b;linarith only[oW b c.le]
def zx(p:N):R:=if zl p then(if d=large then log p^20 else 0) else zX p
def b(Y:R)(p:N):R:=if Y<=(p:R) then 2*d.zx p else 0
def B(Y:R) (n:N):=zd (d.b Y) n
def u(Y:R) (n:N):=if n.Prime/\¬zl n then 0 else d.B Y n
lemma yX(p:N):0<=d.zx p:=by
 unfold zx;split
 ·split<;>positivity
 ·exact xU _
lemma yD(Y:R)(p:N):0<=d.b Y p:=by
 unfold b;split
 ·exact nl ms (d.yX _)
 ·exact nM
lemma xX(Y:R)(n:N):0<=d.B Y n:=wI (d.yD Y) n
lemma xY(Y:R)(n:N):0<=d.u Y n:=by
 unfold u;split
 ·exact nM
 ·exact d.xX _ _
lemma xo(Y:R)(n:N):d.u Y n<=d.B Y n:=by
 unfold u;split
 ·exact d.xX _ _
 ·exact nM
lemma yE{n:N}{Y:R}(a:0<d.B Y n):Squarefree n/\∀p∈n.primeFactors,Y<=(p:R):=by
 unfold B at a
 have b:Squarefree n:=by by_contra h;rw[zL _ h] at a;exact FX _ a
 refine⟨b,fun p hp=>?_⟩;by_contra h;rw[zB _ b,prod_eq_zero hp (show d.b Y p=0 from if_neg h)] at a;exact FX _ a
lemma uh{n:N}{Y:R}(c:0<d.B Y n)(h:n≠1):Y<=(n:R):=by obtain⟨a,hp⟩:=d.yE c;obtain⟨p,e,b⟩:=fk h;exact(hp p (Nat.mem_primeFactors.mpr ⟨e,b,a.ne_zero⟩)).trans (Nat.cast_le.mpr (jB a.ne_zero.bot_lt b))
end Mode
def yq(p:N):R:=8*((log p^2)⁻¹+if zl p then log p^35 else 0)
def U(n:N):R:=zd yq n
lemma wP(p:N):0<=yq p:=by have:=lj p;unfold yq;split<;>positivity
lemma yF(n:N):0<=U n:=wI wP n
lemma wQ:oP fun n:N=>U n/n:=by apply rL wP;simp only[yq,mw,add_div];exact((wM 2 (by decide)).add qa).mul_left _
lemma Mode.qf(d:Mode){Y:R}(a:exp 2<=Y)(p:N):d.b Y p<=yq p:=by
 unfold Mode.b;split
 next hp=>
  have e:=(kU ((lM 2).trans_le (a.trans hp))).mpr (a.trans hp)
  have b:1<=log p:=by linarith
  have f:0<log p:=by linarith
  unfold Mode.zx yq
  by_cases h:zl p
  ·rw[if_pos h,if_pos h];split
   ·have c:=me b (show 20<=(35:N) by decide)
    linarith[show 0<=(log p^2)⁻¹ by positivity,show 0<=log p^20 by positivity]
   ·rw[mul_zero];positivity
  ·rw[if_neg h,if_neg h,add_zero,zX];have c:=fb (show 0<log p^2 by positivity) (me b (show 2<=(3:N) by decide))
   linarith[show 0<=(log p^3)⁻¹ by positivity]
 next=>exact wP p
lemma Mode.wR(d:Mode){Y:R}(a:exp 2<=Y)(n:N):d.B Y n<=U n:=u1 (d.yD _) (fun p _=>d.qf a p) n
lemma Mode.qg(d:Mode){p:N}{Y:R}(a:exp 2<=Y)(hp:Y<=(p:R)):d.b Y p^3*log p^4<=yq p^2:=by
 have b:=(kU ((lM 2).trans_le (a.trans hp))).mpr (a.trans hp);have c:1<=log p:=by linarith
 have e:0<log p:=by linarith
 rw[Mode.b,if_pos hp,Mode.zx,yq];by_cases h:zl p
 ·rw[if_pos h,if_pos h];split
  ·calc
    _=8*log p^64:=by ring
    _<=64*log p^70:=by gcongr<;>norm_num
    _=(8*log p^35)^2:=by ring
    _<=_:=by gcongr;exact iZ (by positivity)
  ·simp only[mul_zero,Fb (by decide:3≠0),zero_mul];positivity
 ·rw[if_neg h,if_neg h,add_zero,zX];field_simp;linarith
lemma qh(s:Finset N)(w:N->R)(b:∀p∈s,2<=w p):∑p∈s,w p<=∏p∈s,w p:=by
 induction s using Fh with
 |empty=>simp
 |@insert i s c ih=>
  rw[sum_insert c,prod_insert c];have h:=b i (fT ..);have a:∀p∈s,2<=w p:=fun p hp=>b p (mem_insert_of_mem hp);by_cases d:s=∅
  ·simp[d]
  obtain⟨j,e⟩:=nonempty_iff_ne_empty.mpr d;have f:2<=∑p∈s,w p:=(a j e).trans (single_le_sum (fun p hp=>by linarith[a p hp]) e)
  apply nc _ (oV (ih a) (by linarith))
  linarith[nl (sub_nonneg.mpr h) (sub_nonneg.mpr f)]
lemma Mode.qi(d:Mode){Y:R}(g:exp 2<=Y){n:N}(i:0<d.B Y n){a b:N}(hp:∀p:N,Y<=(p:R)->d.b Y p^a*log p^4<=yq p^b):d.B Y n^a*log n^4<=U n^b:=by
 obtain⟨c,e⟩:=d.yE i
 have k:log n<=∏p∈n.primeFactors,log p:=by
  have l:∏p∈n.primeFactors,(p:R)=n:=by rw[<-g5,mx c]
  have j:=log_prod (s:=n.primeFactors) (f:=fun p:N=>(p:R)) (fun p h=>Nat.cast_ne_zero.mpr (kb h).ne_zero);rw[l] at j;rw[j];apply qh;intro p h;exact(kU ((lM 2).trans_le (g.trans (e p h)))).mpr (g.trans (e p h))
 apply nc (oV (oX (lj _) k 4) (lT i.le _));rw[Mode.B,U,zB _ c,zB _ c,<-prod_pow,<-prod_pow,<-prod_pow,<-fv];exact prod_le_prod (fun p _=>nl (lT (d.yD _ _) _) (by positivity)) (fun p h=>hp p (e p h))
lemma Mode.ui(d:Mode){Y:R}(a:exp 2<=Y){n:N}(b:0<d.B Y n):d.B Y n^3*log n^4<=U n^2:=d.qi a b (fun _ hp=>d.qg a hp)
lemma Mode.xZ(d:Mode)(Y:R){a b:N}(h:Squarefree (a*b)):d.B Y (a*b)=d.B Y a*d.B Y b:=(wH _).map_mul_of_coprime (ge h)
lemma qj{a b:N}(h:Squarefree (a*b)):U (a*b)=U a*U b:=(wH _).map_mul_of_coprime (ge h)
lemma qk{f:N->R}(b:oP f)(c:∀n,0<=f n){ε:R}(l:0<ε):∀ᶠ Y:R in atTop,∀s:Finset N,(∀n∈s,Y<=(n:R))->∑n∈s,f n<=ε:=by
 obtain⟨a,d⟩:=(b.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds (show(∑' i,f i)-ε<∑' i,f i by linarith))).exists
 filter_upwards[n7 (a:R)] with Y e s g
 have j:Disjoint (range a) s:=disjoint_right.mpr fun n k h=>
  (not_lt_of_ge (Nat.cast_le.mp (e.trans (g n k)))) (mem_range.mp h)
 have h:=b.sum_le_tsum (range a∪s) (fun n _=>c n);rw[sum_union j] at h;change(∑' i,f i)-ε<∑i∈range a,f i at d;linarith
lemma ql{ε:R}(a:0<ε):∀ᶠ Y:R in atTop,∀s:Finset N,(∀n∈s,Y<=(n:R))->∑n∈s,U n/n<=ε:=qk wQ (fun n=>mZ (yF n) (by positivity)) a
end Gg
noncomputable section
open Real Finset
namespace Gg
def yk{a:N}(v:Fin a->R)(x:R)(i:Fin a):R:=∏j∈univ.erase i,(x-v j)/(v i-v j)
lemma qm{a:N}(v:Fin a->R)(i:Fin a):oN (fun x=>yk v x i):=by unfold yk;apply continuous_finsetProd;exact fun j _=>(continuous_id.sub nw).div_const _
lemma qn{a:N}{v:Fin a->R}{x B:R}(c:1<=B)(h:∀i j,i≠j->|(x-v j)/(v i-v j)|<=B)(i:Fin a):|yk v x i|<=B^a:=by
 rw[yk,abs_prod];apply nc (b:=∏_∈univ.erase i,B)
 ·exact prod_le_prod (fun _ _=>mi _) (fun j d=>h _ _ (mem_erase.mp d).1.symm)
 rw[prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];exact me c (Fm ..)
open Polynomial in
lemma qo{a:N}{v:Fin a->R}(h:Function.Injective v)(x:R){m:N}(c:m<a):∑i,yk v x i*(v i-x)^m=(x-x)^m:=by
 have d:((X-Polynomial.C x)^m).degree<((univ:Finset (Fin a)).card:WithBot N):=by rw[degree_pow,degree_X_sub_C,nsmul_one,card_univ,Fintype.card_fin];exact_mod_cast c
 have b:=congrArg (eval x) (Lagrange.eq_interpolate (v:=v) (s:=univ) h.injOn d);rw[Lagrange.interpolate_apply,eval_finsetSum] at b;simp only[eval_pow,eval_sub,eval_X,eval_C,eval_mul,Lagrange.basis,eval_prod,Lagrange.basisDivisor] at b;rw[b];apply kN rfl;intro i _;rw[mul_comm];congr 1;apply prod_congr rfl;intro j _;exact div_eq_inv_mul _ _
def y9(f:R->R)(a:N)(x y:R):R:=∑m∈range a,((m.factorial:R)⁻¹*(y-x)^m)*fl m f x
lemma qp{a:N}{v:Fin a->R}(h:Function.Injective v)(x z:R)(f:R->R):∑i,yk v x i*y9 f a (z*x) (z*v i)=y9 f a (z*x) (z*x):=by
 simp only[y9,f9];rw[sum_comm];apply kN rfl;intro m b
 calc
  _=(m.factorial:R)⁻¹*z^m*(∑i,yk v x i*(v i-x)^m)*fl m f (z*x):=by rw[f9,Gd];apply kN rfl;intro i _;rw[<-kq,lZ];ring
  _=_:=by rw[qo h _ (mem_range.mp b),<-kq,lZ];ring
lemma qq{a:N}(c:0<a)(f:R->R)(x:R):y9 f a x x=f x:=by
 unfold y9;rw[sum_eq_single_of_mem 0 (mem_range.mpr c)]
 ·simp
 ·intro b _ d;simp[Fb d]
lemma qr{a:N}{f:R->R}(e:0<a)(c:∀m:N,ContDiff R m f){x y:R}(b:x<y):∃u∈oC x y,f y-y9 f a x y=fl a f u*(y-x)^a/(a.factorial:R):=by
 obtain⟨n,rfl⟩:=gf e.ne';obtain⟨u,d,g⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (n:=n) b.ne (by simpa using(c (n+1)).contDiffOn (s:=oA x y))
 rw[Set.uIoo_of_lt b] at d;refine⟨u,d,?_⟩;rw[<-g,taylor_within_apply,y9];congr 1;refine kN rfl ?_;intro m _;rw[iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc b.ne) (c m).contDiffAt Set.left_mem_uIcc,lX]
lemma wS{x a b r:R}(c:0<x)(e:0<r)(g:r<=1)(h:x<=a)(d:a<b)(l:b<=4*x):r/4*(x^r/x)*(b-a)<=b^r-a^r/\b^r-a^r<=x^r/x*(b-a):=by
 obtain⟨u,i,j⟩:=mh (fun t=>t^r) (fun t=>r*t^(r-1)) d (jJ e.le).continuousOn (fun t m=>
  hasDerivAt_rpow_const (.inl ((c.trans_le h).trans m.1).ne'))
 have f:=h.trans i.1.le;have k:=c.trans_le f;have o:=i.2.le.trans l;change r*u^(r-1)=(b^r-a^r)/(b-a) at j;rw[<-(Ge (sub_pos.mpr d).ne').mp j];constructor
 ·apply oW _ (sub_nonneg.mpr d.le);rw[rpow_sub_one k.ne',show r/4*(x^r/x)=r*(x^r/(4*x)) by ring]
  exact oV (mV (by positivity) (ju c.le f e.le) k o) e.le
 ·apply oW _ (sub_nonneg.mpr d.le);rw[<-rpow_sub_one c.ne'];exact(h6 (by positivity) g).trans (iU c f (sub_nonpos.mpr g))
lemma qs{b:N}{p:Fin b->R}{x r H a:R}(d:0<x)(c:0<r)(f:r<=1)(s:0<H)(l:1<=a)(hp:∀i,x<p i/\p i<=4*x/\p i-x<=a*H)(m:∀i j,i<j->H<=p j-p i)(i:Fin b):|yk (fun j=>p j^r) (x^r) i|<=(4*a/r)^b:=by
 have t:0<a:=zero_lt_one.trans_le l;have o:1<=4*a/r:=(jj c).mpr (by linarith)
 have g (i j:Fin b) (e:i<j):r/4*(x^r/x)*H<=p j^r-p i^r:=by
  have h:=m i j e;apply nc (oV h (by positivity:0<=r/4*(x^r/x)))
  exact(wS d c f (hp i).1.le (by linarith) (hp j).2.1).1
 apply qn o;intro i j e
 have k:r/4*(x^r/x)*H<=|p i^r-p j^r|:=by
  rcases gF e with h|h
  ·rw[iN];exact(g i j h).trans (mq _)
  ·exact(g j i h).trans (mq _)
 have q:=fK d.le (hp j).1 c;rw[Gm,iN,nV (sub_pos.mpr q),nR (oZ (by positivity) k)]
 calc
  _<=x^r/x*(p j-x):=(wS d c f nM (hp j).1 (hp j).2.1).2
  _<=x^r/x*(a*H):=oV (hp j).2.2 (by positivity)
  _=4*a/r*(r/4*(x^r/x)*H):=by field_simp
  _<=_:=oV k (by positivity)
end Gg
end
namespace Gg
open Real Finset
namespace Mode
def α(d:Mode):=d.k⁻¹
lemma yy(d:Mode):0<d.α:=inv_pos.mpr d.zw
lemma uj(d:Mode):d.α<=1:=by linarith[show d.α<1/2 from d.xm]
def yG(d:Mode):R:=2*d.z9+1
lemma wT(d:Mode):1<=d.yG:=by unfold yG;simp
lemma wU(d:Mode):0<d.yG:=zero_lt_one.trans_le d.wT
lemma uk(d:Mode){x y:R}(a:0<x)(b:x<=y)(c:y<=2*x):d.z5 y<=2*d.z5 x:=by rw[d.xn a,d.xn (a.trans_le b),<-mw];exact mV (by positivity) c (by positivity) (ju a.le b d.xl.le)
lemma qt(d:Mode):∀ᶠ s:R in atTop,2*s^(E:R)<=d.z5 s:=by
 have a:0<1-d.δ-E:=by unfold δ;linarith[yU]
 filter_upwards[(iy a).eventually_ge_atTop 2,mH 0] with s b c;rwa[rpow_sub c,ny (by positivity)] at b
end Mode
structure zY(d:Mode) (s:R) where
 M:N
 size:d.z5 s/(128*log s)<=(M:R)
 base:2<=s
 p:Fin M->Fin d.z9->N
 primes:∀a i,(p a i).Prime/\¬zl (p a i)
 loc:∀a i,s<p a i/\(p a i:R)<=2*s/\(p a i:R)-s<=2*d.z9*d.z5 s
 inj:∀i,Function.Injective fun a=>p a i
 sep:∀a b i j,i<j->d.z5 s<=(p b j:R)-p a i
def yd(d:Mode) (s:R) (i:Fin d.z9):=s+2*(i.val:R)*d.z5 s
def yH(d:Mode) (s:R) (i:Fin d.z9):=yC (yd d s i) (yd d s i+d.z5 s)
def zY.ye{d:Mode}{s:R}(A:zY d s):Prop:=A.M=⌈d.z5 s/(128*log s)⌉₊/\∃h:∀i,A.M<=(yH d s i).card,∀a i,A.p a i=(yH d s i).orderEmbOfFin rfl (Fin.castLE (h i) a)
lemma zY.ye.w0{d:Mode}{s:R}{A B:zY d s}(b:A.ye)(c:B.ye):A=B:=by
 cases A with
 |mk M _ _ p _ _ _ _=>
  cases B with
  |mk e _ _ f _ _ _ _=>
   have j:M=e:=b.1.trans c.1.symm;subst e;obtain⟨h,hp⟩:=b.2;obtain⟨k,g⟩:=c.2;have l:p=f:=by funext a i;exact(hp a i).trans (g a i).symm
   subst f;rfl
lemma zi.qu(h:zi)(d:Mode):∀ᶠ s:R in atTop,∃A:zY d s,A.ye:=by
 obtain⟨X,y⟩:=eventually_atTop.mp h.q6;filter_upwards[n7 2,n7 X,d.qt,d.ug (a:=2*d.z9) one_pos] with s o z l H;have c:0<s:=by linarith
 have e:=d.zQ c;have B:0<log s:=kI (by linarith)
 let M:=⌈d.z5 s/(128*log s)⌉₊
 have q (i:Fin d.z9):s<=yd d s i/\yd d s i+d.z5 s<=s+2*d.z9*d.z5 s/\yd d s i+d.z5 s<=2*s:=by
  have f:=(Nat.cast_le (α:=R)).mpr i.isLt;rw[kZ] at f
  have D:yd d s i+d.z5 s<=s+2*d.z9*d.z5 s:=by unfold yd;linarith only[oW f e.le,e]
  exact⟨jv (by positivity),D,by linarith⟩
 have r (i:Fin d.z9):M<=(yH d s i).card:=by
  obtain⟨m,_,J⟩:=q i;have t:yd d s i<=2*s:=by linarith
  have u:=c.trans_le m;have K:=B.trans_le (l7 c m)
  have L:(yd d s i)^(E:R)<=d.z5 s:=by refine nc (ju u.le t xj.le) ?_;rw[FI ms c.le];exact nc (oW (kv Fw yU.le) (by positivity)) l
  have v:=y _ (z.trans m) (yd d s i+d.z5 s) (by linarith) (by linarith)
  rw[ij] at v;apply Nat.ceil_le.mpr;exact nc (ng e.le (by positivity) (by linarith[xR o t u])) v
 let p (a:Fin M) (i:Fin d.z9):=(yH d s i).orderEmbOfFin rfl (Fin.castLE (r i) a);have mem (a:Fin M) (i:Fin d.z9):p a i∈yH d s i:=(yH d s i).orderEmbOfFin_mem rfl _;refine⟨⟨M,f1 _,o,p,?_,?_,?_,?_⟩,rfl,r,fun _ _=>rfl⟩
 ·intro a i;exact⟨(yW.mp (mem a i)).1.1,(yW.mp (mem a i)).2⟩
 ·intro a i;obtain⟨_,l,w⟩:=(yW.mp (mem a i)).1;obtain⟨g,k,F⟩:=q i;exact⟨g.trans_lt l,w.trans F,by linarith only[w,k]⟩
 ·intro i;exact((yH d s i).orderEmbOfFin rfl).injective.comp (Fin.castLE_injective _)
 ·intro a b i j G;have g:=(yW.mp (mem a i)).1.2.2;have k:=(yW.mp (mem b j)).1.2.1;have f:(i.val:R)+1<=j.val:=by exact_mod_cast (show i.val+1<=j.val from G)
  unfold yd at g k;linarith only[g,k,oW f e.le]
def Mode.yY(d:Mode):=(4*d.yG/d.α)^d.z9
lemma Mode.wV(d:Mode):0<d.yY:=Gb (lS (lY (by norm_num) d.wU) d.yy) _
namespace zY
variable {d:Mode} {s:R} (A:zY d s)
def yr(z:Fin A.M × Fin d.z9):=A.p z.1 z.2
include A in
lemma yf:0<s:=oZ iA A.base
lemma positive:0<(A.M:R):=by have a:=kI (one_lt_two.trans_le A.base);exact oZ (lS (d.zQ A.yf) (by positivity)) A.size
lemma ul:Function.Injective A.yr:=by
 rintro⟨a,i⟩ ⟨b,j⟩ h;change A.p a i=A.p b j at h;have f:=d.zQ A.yf;rcases lt_trichotomy i j with e|rfl|e
 ·have c:=A.sep a b i j e;rw[h,ls] at c;exact False.elim (f.not_ge c)
 ·exact Prod.ext (A.inj i h) rfl
 ·have c:=A.sep b a j i e;rw[h,ls] at c;exact False.elim (f.not_ge c)
def wW(a:Fin A.M)(i:Fin d.z9):R:=(A.p a i:R)^d.α
lemma qv(a:Fin A.M):Function.Injective (A.wW a):=by apply StrictMono.injective;intro i j b;exact fK (by positivity:0<=(A.p a i:R)) (sub_pos.mp ((d.zQ A.yf).trans_le (A.sep a a i j b))) d.yy
def coeff(x:R):N->R:=Function.extend A.yr (fun z=>yk (A.wW z.1) (x^d.α) z.2/A.M) 0
lemma wX(x:R)(z:Fin A.M × Fin d.z9):A.coeff x (A.yr z)=yk (A.wW z.1) (x^d.α) z.2/A.M:=A.ul.extend_apply _ _ z
lemma xp(x:R){p:N}(h:¬∃z,A.yr z=p):A.coeff x p=0:=fL _ _ p h
lemma qw(p:N):oN (fun x=>A.coeff x p):=by
 by_cases h:∃z,A.yr z=p
 ·obtain⟨z,rfl⟩:=h;simp_rw[A.wX];exact((qm _ _).comp (jJ d.yy.le)).div_const _
 ·simp_rw[A.xp _ h];exact nw
def yZ(s x:R):Prop:=1<=x/\x<=s/\s<=x+1
lemma um{x:R}(b:yZ s x)(a:Fin A.M)(i:Fin d.z9):x<A.p a i/\(A.p a i:R)<=4*x/\(A.p a i:R)-x<=d.yG*d.z5 s:=by
 obtain⟨b,c,e⟩:=b;obtain⟨f,h,g⟩:=A.loc a i
 exact⟨c.trans_lt f,by linarith,by unfold Mode.yG;linarith only[e,g,d.qd (b.trans c)]⟩
lemma un{x:R}(a:yZ s x)(z:Fin A.M × Fin d.z9):|A.coeff x (A.yr z)|<=d.yY/A.M:=by
 rw[A.wX,Gm,Nat.abs_cast];apply ns _ (by positivity)
 exact qs (zero_lt_one.trans_le a.1) d.yy d.uj (d.zQ A.yf) d.wT (A.um a z.1) (A.sep z.1 z.1) z.2
lemma uo{f:N->R}(a:∀p,(¬∃z,A.yr z=p)->f p=0):oT f (∑z,f (A.yr z)):=by rw[<-h9 A.ul.injOn];exact hasSum_sum_of_ne_finset_zero (fun p hp=>a p (by simpa using hp))
lemma qx{x:R}(a:yZ s x):∑' p,|A.coeff x p|<=d.z9*d.yY:=by
 rw[(A.uo (f:=fun p=>|A.coeff x p|) (fun _ hp=>by rw[A.xp x hp,j8])).tsum_eq]
 apply nc (kh fun z _=>A.un a z);rw[ia,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mm,jr];have:=A.positive;exact ko (by field_simp)
lemma qy{x:R}(z:R)(f:R->R):∑' p,A.coeff x p*y9 f d.z9 (z*x^d.α) (z*(p:R)^d.α)=f (z*x^d.α):=by
 let F (p:N):=y9 f d.z9 (z*x^d.α) (z*(p:R)^d.α);rw[(A.uo (f:=fun p=>A.coeff x p*F p) (fun _ hp=>by rw[A.xp x hp,zero_mul])).tsum_eq,Fintype.sum_prod_type]
 calc
  _=∑_a:Fin A.M,f (z*x^d.α)/A.M:=by refine kN rfl fun a _=>?_;have b:=qp (A.qv a) (x^d.α) z f;rw[qq d.wN] at b;rw[<-b,Finset.sum_div];refine kN rfl fun i _=>?_;rw[A.wX,kE];rfl
  _=_:=by rw[ia,card_univ,Fintype.card_fin,mm,lb _ A.positive.ne']
end zY
end Gg
noncomputable section
open Real Finset
namespace Gg
def Mode.zI(d:Mode):=4*d.yG
def Mode.yz(d:Mode):=256*d.yY
def Mode.x0(d:Mode):=(d.z9:R)*d.yY
lemma Mode.uq(d:Mode):1<=d.zI:=by unfold zI;linarith[d.wT]
lemma Mode.xq(d:Mode):0<d.zI:=zero_lt_one.trans_le d.uq
lemma Mode.xr(d:Mode):0<d.yz:=lY (by norm_num) d.wV
lemma Mode.ur(d:Mode):0<d.x0:=lY (Nat.cast_pos.mpr d.wN) d.wV
structure zj(d:Mode) (Y:R) where
 D:R->N->R
 base:2<=Y
 meas:∀p,oO fun x=>D x p
 loc:∀{x p},D x p≠0->Y<=x/\p.Prime/\¬zl p/\x<p/\(p:R)<=4*x/\(p:R)-x<d.zI*d.z5 x
 size:∀{x p},D x p≠0->|D x p|<=d.yz*log p/d.z5 p
 x0:∀x,∑' p,|D x p|<=d.x0
 poly:∀{x},Y<=x->∀(z:R) (f:R->R),∑' p,D x p*y9 f d.z9 (z*x^d.α) (z*(p:R)^d.α)=f (z*x^d.α)
namespace zY
variable {d:Mode} {s:R} (A:zY d s)
lemma qz{x:R}(b:yZ s x){p:N}(hp:A.coeff x p≠0):p.Prime/\¬zl p/\x<p/\(p:R)<=4*x/\(p:R)-x<d.zI*d.z5 x:=by
 obtain⟨⟨a,i⟩,rfl⟩:=not_not.mp (mt (A.xp x (p:=p)) hp);obtain⟨e,f,g⟩:=A.um b a i;refine⟨(A.primes a i).1,(A.primes a i).2,e,f,g.trans_lt ?_⟩;obtain⟨b,h,k⟩:=b;have c:=zero_lt_one.trans_le b;have j:=d.uk c h (by linarith)
 unfold Mode.zI;linarith only[oV j d.wU.le,lY d.wU (d.zQ c)]
lemma qA{x:R}(e:yZ s x){p:N}(hp:A.coeff x p≠0):|A.coeff x p|<=d.yz*log p/d.z5 p:=by
 obtain⟨z,rfl⟩:=not_not.mp (mt (A.xp x (p:=p)) hp);have h:=A.loc z.1 z.2;have a:=A.yf;have f:=kI (one_lt_two.trans_le A.base);have b:s<(A.yr z:R):=h.1;have c:=l7 a b.le;have g:=d.wV;have j:=d.zQ a;have i:=d.uk a b.le h.2.1;apply nc (A.un e z)
 calc
  _<=d.yY/(d.z5 s/(128*log s)):=ng g.le (by positivity) A.size
  _=d.yz*log s/(2*d.z5 s):=by unfold Mode.yz;field_simp;ring
  _<=_:=mV (nl d.xr.le (f.le.trans c)) (oV c d.xr.le) (d.zQ (a.trans b)) i
end zY
def zj.ye{d:Mode}{Y:R}(A:zj d Y):Prop:=∀x:R,Y<=x->∃B:zY d (↑(⌊x⌋₊+1:N)),B.ye/\A.D x=B.coeff x
lemma zj.ye.w0{d:Mode}{Y:R}{A B:zj d Y}(e:A.ye)(f:B.ye):A=B:=by
 have g:A.D=B.D:=by
  funext x p;by_cases a:Y<=x
  ·obtain⟨U,h,i⟩:=e x a;obtain⟨V,j,k⟩:=f x a;rw[i,k,h.w0 j]
  have b (c:zj d Y):c.D x p=0:=by by_contra l;exact a (c.loc l).1
  rw[b,b]
 cases A;cases B;cases g;rfl
lemma zi.qB(h:zi)(d:Mode):∀ᶠ Y:R in atTop,∃A:zj d Y,A.ye:=by
 classical
 obtain⟨X,j⟩:=eventually_atTop.mp (h.qu d);let g (n:N) (x:R) (p:N):=if b:X<=(n:R) then(j n b).choose.coeff x p else 0;let e (x:R):=⌊x⌋₊+1;have m:oO e:=measurable_id.nat_floor.add_const _;filter_upwards[n7 X,n7 2] with Y o q;let D (x:R) (p:N):=if Y<=x then g (e x) x p else 0
 have i {x:R} (a:Y<=x):∃A:zY d (e x),A.ye/\zY.yZ (e x) x/\D x=A.coeff x:=by
  have l:x<(e x:R):=by simpa[e] using nP x
  have b:=o.trans (a.trans l.le);refine⟨(j _ b).choose,(j _ b).choose_spec,⟨by linarith,l.le,?_⟩,?_⟩
  ·simp only[e,mz,l8];exact fR (ma (by linarith:0<=x)) _
  ·funext p;simp only[D,if_pos a,g,dif_pos b]
 have k {x:R} {p:N} (hp:D x p≠0):Y<=x:=by by_contra h;exact hp (if_neg h)
 refine⟨⟨D,q,?_,?_,?_,?_,?_⟩,?_⟩
 ·intro p
  have r:oO (fun z:R × N=>g z.2 z.1 p):=by
   apply ir;intro n;by_cases b:X<=(n:R)
   ·simp only[g,dif_pos b];exact((j _ b).choose.qw p).measurable
   ·simp only[g,dif_neg b];exact lr
  exact Measurable.ite FJ (r.comp (measurable_id.prodMk m)) lr
 ·intro x p hp;obtain⟨A,_,a,c⟩:=i (k hp);exact⟨k hp,A.qz a (c ▸ hp)⟩
 ·intro x p hp;obtain⟨A,_,a,c⟩:=i (k hp);rw[c] at hp ⊢;exact A.qA a hp
 ·intro x;by_cases a:Y<=x
  ·obtain⟨A,_,a,c⟩:=i a;rw[c];exact A.qx a
  ·simp only[D,if_neg a,j8,tsum_zero];exact d.ur.le
 ·intro x a z f;obtain⟨A,_,_,c⟩:=i a;rw[c];exact A.qy z f
 ·intro x a;obtain⟨A,s,_,c⟩:=i a;exact⟨A,s,c⟩
lemma zi.qC(h:zi)(d:Mode):∀ᶠ Y:R in atTop,Nonempty (zj d Y):=(h.qB d).mono (fun _ a=>⟨a.choose⟩)
namespace zj
variable {d:Mode} {Y:R} (A:zj d Y)
include A in
lemma yf:0<Y:=zero_lt_two.trans_le A.base
lemma us{x:R}{p:N}(hp:A.D x p≠0):Y<=(p:R)/\p.Prime/\¬zl p:=by obtain⟨a,b,c,d,_⟩:=A.loc hp;exact⟨a.trans d.le,b,c⟩
lemma w1{x:R}{p:N}(hp:A.D x p≠0):(p:R)-d.zI*d.z5 p<x/\x<=p/\(p:R)/4<=x:=by obtain⟨b,_,_,a,e,c⟩:=A.loc hp;have h:=d.qe (A.yf.le.trans b) a.le;exact⟨by linarith only[c,oV h d.xq.le],a.le,by linarith⟩
lemma wY{x:R}{f:N->R}(h:∀p,A.D x p=0->f p=0):oP f:=by apply i2 (s:=zv (4*x));intro p hp;apply h;by_contra b;have a:=A.loc b;exact hp (yc.mpr ⟨a.2.1,a.2.2.2.2.1⟩)
end zj
end Gg
end
namespace Gg
open Real
def jt(k:R)(m:N)(v:R):R:=(-v)^m/((m.factorial:R)*Gamma (k+m))
def J(k v:R):R:=∑' m:N,jt k m v
lemma x1{k:R}(c:0<k)(v:R):oP fun m=>jt k m v:=by
 have a (m:N):Gamma (k+1)<=Gamma (k+(m:R)+1):=by
  induction m with
  |zero=>simp
  |succ m ih=>
   rw[kZ,<-FN,Gamma_add_one (by positivity:k+(m:R)+1≠0)]
   exact ih.trans (jI (lL (by positivity)).le (by linarith[(n6 m:(0:R)<=m)]))
 apply Summable.of_norm_bounded_eventually_nat ((gR |v|).div_const (Gamma (k+1)));filter_upwards[n7 1] with m b;obtain⟨i,rfl⟩:=gf (Nat.ne_of_gt b);rw[jt,mW,kl,lB,nb,mN (nl (n6 _) (lL (by positivity)).le),<-Gc]
 apply ng (by positivity) (lL (by positivity))
 rw[kZ,<-FN];exact a _
lemma w2{k:R}(a:0<k)(v:R):J k v=1/Gamma k+∑' m:N,jt k (m+1) v:=by rw[J,(x1 a v).tsum_eq_zero_add];simp[jt]
@[simp] lemma qD {k:R} (a:0<k):J k 0=1/Gamma k:=by simp[w2 a,jt]
lemma qE(k:R)(m:N)(v:R):oJ (jt k (m+1)) (-jt (k+1) m v) v:=by
 have a:=(((gL v).neg).fun_pow (m+1)).div_const (((m+1).factorial:R)*Gamma (k+↑(m+1:N)));convert a using 1<;>try rfl
 rw[jt,iw,jr,kZ,gA,show k+1+(m:R)=k+(m+1:R) by ring]
 rw[show((m:R)+1)*(m.factorial:R)*Gamma (k+(m+1:R))=((m:R)+1)*((m.factorial:R)*Gamma (k+(m+1:R))) by ring]
 simp only[Pi.neg_apply];rw[show((m:R)+1)*(-v)^m*(-1)=((m:R)+1)*(-(-v)^m) by ring,FZ _ _ (by positivity:(m:R)+1≠0),gZ]
lemma w3{k:R}(b:0<k)(v:R):oJ (J k) (-J (k+1) v) v:=by
 let a:=|v|+1;have c:v∈oC (-a) a:=by rw[Set.mem_Ioo];unfold a;constructor<;>linarith[mq v,fC v]
 have e:0<k+1:=by linarith
 have h:=hasDerivAt_tsum_of_isPreconnected (g:=fun m=>jt k (m+1)) (g':=fun m x=>-jt (k+1) m x) (x1 e a).norm isOpen_Ioo (convex_Ioo (-a) a).isPreconnected (fun m x _=>qE k m x) (fun m x d=>by have f:|x|<=|a|:=(abs_le.mpr ⟨d.1.le,d.2.le⟩).trans (mq _);rw[lB,jt,jt,mW,mW,kl,kl,lB,lB,nb,nb];gcongr;exact f) c ((mg 1).mpr (x1 b v)) c
 rw[tsum_neg] at h;exact(h.const_add (1/Gamma k)).congr_of_eventuallyEq (nt (w2 b))
lemma qF{k:R}(a:0<k)(m:N)(v:R):k*jt (k+1) (m+1) v-jt k (m+1) v=v*jt (k+1+1) m v:=by
 simp only[jt,iw,kZ,jr,pow_succ];rw[show k+1+(m+1:R)=k+((m:R)+1)+1 by ring,show k+1+1+(m:R)=k+((m:R)+1)+1 by ring,Gamma_add_one (by positivity)]
 have b:=lL (show 0<k+((m:R)+1) by positivity)
 field_simp;ring
lemma ut{k:R}(a:0<k)(v:R):k*J (k+1) v-J k v=v*J (k+1+1) v:=by
 have b:0<k+1:=by linarith
 have d:k*(1/Gamma (k+1))=1/Gamma k:=by rw[Gamma_add_one a.ne'];have:=lL a;field_simp
 rw[w2 b,w2 a,mul_add,d,add_sub_add_left_eq_sub];have c:=(mg 1).mpr (x1 b v);have e:=(mg 1).mpr (x1 a v);have f:=x1 (show 0<k+1+1 by linarith) v
 rw[<-c.tsum_mul_left,<-(c.mul_left k).tsum_sub e,J,<-f.tsum_mul_left];exact kX fun m=>qF a m v
def w4(k v:R):=J k v^2+v*J (k+1) v^2
lemma uu{k:R}(a:0<k)(v:R):oJ (w4 k) ((1-2*k)*J (k+1) v^2) v:=by
 have h:=((w3 a v).fun_pow 2).add ((gL v).mul ((w3 (show 0<k+1 by linarith) v).fun_pow 2))
 convert h using 1<;>try rfl
 ·norm_num;linarith only[congrArg (fun z=>z*J (k+1) v) (ut a v)]
lemma uv{k:R}(d:1/2<=k){v:R}(b:0<=v):w4 k v<=(1/Gamma k)^2:=by
 have a:0<k:=by linarith
 have c:Antitone (w4 k):=by apply antitone_of_deriv_nonpos (fun x=>(uu a x).differentiableAt);intro x;rw[(uu a x).deriv];exact k7 (by linarith) (mc _)
 simpa[w4,qD a] using c b
def zR(k r:R):Prop:=∃vC:R,0<vC/\∀v:R,0<v->v^r*|J k v|<=vC
lemma zR.zero{k:R}(b:1/2<=k):zR k 0:=by
 have c:=lL (show 0<k by linarith)
 refine⟨1/Gamma k,by positivity,fun v a=>?_⟩
 rw[rpow_zero,one_mul];apply(G3 (mi _) (by positivity)).mp
 rw[sq_abs];exact nc (jv (nl a.le (mc _))) (uv b a.le)
lemma zR.qG{k:R}(b:1/2<=k):zR (k+1) (1/2):=by
 have c:=lL (show 0<k by linarith)
 refine⟨1/Gamma k,by positivity,fun v a=>?_⟩
 apply(G3 (by positivity) (by positivity)).mp
 rw[lZ,<-sqrt_eq_rpow,sq_sqrt a.le,sq_abs];exact nc (iZ (mc _)) (uv b a.le)
lemma zR.qH{k r:R}(b:0<k)(h:zR k r)(c:zR (k+1) r):zR (k+1+1) (r+1):=by
 obtain⟨d,e,h⟩:=h;obtain⟨D,f,c⟩:=c;refine⟨k*D+d,by positivity,fun v a=>?_⟩
 rw[i1 a,rpow_one,mul_assoc]
 calc
  _=v^r*|k*J (k+1) v-J k v|:=by rw[ut b,jl,nV a]
  _<=v^r*(|k*J (k+1) v|+|J k v|):=oV (abs_sub _ _) (by positivity)
  _<=_:=by rw[jl,nV b,mul_add,kV];exact nT (oV (c v a) b.le) (h v a)
lemma uw(n:N){r k:R}(b:r=0\/r=1/2)(a:2*((n:R)+r)+1/2<=k):zR k (n+r):=by
 induction n generalizing k with
 |zero=>
  rw[g4,zero_add];rcases b with rfl|rfl
  ·exact zR.zero (by simpa using a)
  ·norm_num at a;simpa using zR.qG (k:=k-1) (by linarith)
 |succ n ih=>
  rw[kZ] at a ⊢;have c:=n6 (α:=R) n;have d:0<=r:=by rcases b with rfl|rfl<;>norm_num
  have h:=(ih (k:=k-2) (by linarith)).qH (by linarith) (ih (by linarith))
  rwa[show k-2+1+1=k by ring,show(n:R)+r+1=n+1+r by ring] at h
lemma wZ{k:R}(a:0<k):oL R (J k):=fun v=>(w3 a v).differentiableAt
lemma ux{k:R}(a:0<k):oH (J k)=-J (k+1):=funext fun v=>(w3 a v).deriv
lemma qI{k:R}(a:0<k)(n:N):ContDiff R n (J k):=by
 induction n generalizing k with
 |zero=>simpa only[g4,contDiff_zero] using(wZ a).continuous
 |succ n ih=>
  rw[kZ,contDiff_succ_iff_deriv,ux a];exact⟨wZ a,by simp,(ih (by linarith:0<k+1)).neg⟩
lemma qJ{k:R}(a:0<k)(n:N)(v:R):|fl n (J k) v|=|J (k+n) v|:=by
 induction n generalizing k with
 |zero=>simp
 |succ n ih=>
  rw[iteratedDeriv_succ',ux a,iteratedDeriv_neg,kH,ih (by linarith),kZ,show k+1+(n:R)=k+(n+1:R) by ring]
end Gg
noncomputable section
open MeasureTheory Real Filter Set
namespace Gg
def zs(k q t x:R):=exp (-(q*t)*x^k⁻¹)
def ys(k q x y:R):=q^k/k*J k (q^2*x^k⁻¹*y^k⁻¹)
lemma v0(k q t x:R):0<zs k q t x:=lM _
lemma qK{k q t s:R}(a:0<k)(b:0<q)(c:0<t)(d:-1<s):oS (fun x:R=>x^s*zs k q t x) (Ioi 0):=i3 d (inv_pos.mpr a) (lY b c)
def jn(k a v:R) (m:N) (y:R):=jt k m (v*y^k⁻¹)*exp (-a*y^k⁻¹)
lemma w5(k a v:R)(m:N){y:R}(b:0<y):jn k a v m y=jt k m v*(y^(k⁻¹*(m:R))*exp (-a*y^k⁻¹)):=by rw[jn,jt,jt,fw b.le,<-Gp,lZ];ring
lemma qL{k a:R}(b:0<k)(c:0<a)(v:R)(m:N):oS (jn k a v m) (Ioi 0):=by
 have d:-1<k⁻¹*(m:R):=oZ (by norm_num:(-1:R)<0) (by positivity)
 apply((i3 d (inv_pos.mpr b) c).const_mul (jt k m v)).congr;filter_upwards[gm my] with y e;exact(w5 _ _ _ _ e).symm
lemma uy{k a:R}(c:0<k)(b:0<a)(v:R)(m:N):∫y in Ioi 0,jn k a v m y=k*a^(-k)*((-v/a)^m/(m.factorial:R)):=by
 have d:-1<k⁻¹*(m:R):=oZ (by norm_num:(-1:R)<0) (by positivity)
 have e:(k⁻¹*(m:R)+1)/k⁻¹=k+m:=by field_simp;ring
 rw[fc (g:=fun y=>jt k m v*
  (y^(k⁻¹*(m:R))*exp (-a*y^k⁻¹))) (by filter_upwards[gm my] with y f;exact w5 _ _ _ _ f)]
 rw[k8,integral_rpow_mul_exp_neg_mul_rpow (inv_pos.mpr c) d b,gZ,e,neg_add,i1 b,iS b.le (m:R),FK,jt,Fz];have h:=lL (show 0<k+(m:R) by positivity)
 field_simp
lemma qM{k:R}(c:0<k)(a v:R)(m:N){y:R}(b:0<y):‖jn k a v m y‖=jn k a (-|v|) m y:=by
 have d:=lL (show 0<k+(m:R) by positivity)
 rw[w5 _ _ _ _ b,w5 _ _ _ _ b,jt,jt,nh,mW,kl,lB,nb,neg_neg,mN (by positivity),mN (by positivity)]
lemma qN{k a:R}(b:0<k)(c:0<a)(v:R):∫y:R in Ioi 0,J k (v*y^k⁻¹)*exp (-a*y^k⁻¹)=k*a^(-k)*exp (-v/a):=by
 have d:oP fun m=>∫y in Ioi 0,‖jn k a v m y‖:=by apply((gR (-(-|v|)/a)).mul_left (k*a^(-k))).congr;intro m;rw[<-uy b c];apply fc;filter_upwards[gm my] with y e;exact(qM b _ _ _ e).symm
 have h:=integral_tsum_of_summable_integral_norm (qL b c v) d;simp_rw[uy b c,fi] at h;have f (z:R):exp z=∑' n:N,z^n/(n.factorial:R):=by rw[Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
 rw[f (-v/a),h];apply fc;exact nt fun y=>by simp[jn,J,tsum_mul_right]
lemma v1{k q t:R}(c:0<k)(a:0<q)(b:0<t)(x:R):∫y in Ioi 0,ys k q x y*zs k q t y=t^(-k)*zs k q t⁻¹ x:=by
 simp only[ys,zs,mul_assoc (q^k/k)];rw[k8,qN c (lY a b),FI a.le b.le,iS a.le k,show-(q^2*x^k⁻¹)/(q*t)=-(q*t⁻¹)*x^k⁻¹ by field_simp]
 have:=l2 a k;field_simp
end Gg
end
namespace Gg
open Real
lemma zR.qO{a:N}{k r:R}(g:0<a)(d:0<k)(s:0<=r)(i:zR (k+a) (r+a)):∃b:R,0<b/\∀v w:R,0<v->v<w->|J k w-y9 (J k) a v w|<=b*v^(-r)*((w-v)/v)^a:=by
 obtain⟨b,j,h⟩:=i;refine⟨b,j,fun v w c e=>?_⟩;obtain⟨u,⟨f,_⟩,l⟩:=qr g (qI d) e;have m:=c.trans f;have o:=h u m
 have p:|J (k+a) u|<=b/v^(r+a):=by
  rw[ny (by positivity),mul_comm]
  exact nc (oW (ju c.le f.le (by positivity)) (mi _)) o
 rw[l,Gm,jl,qJ d,abs_pow,nV (sub_pos.mpr e),Nat.abs_cast];have q:(1:R)<=a.factorial:=by exact_mod_cast gY a
 calc
  _<=|J (k+a) u| *(w-v)^a:=ga (by positivity) q
  _<=b/v^(r+a)*(w-v)^a:=oW p (by positivity)
  _=_:=by rw[i1 c,FK,iS c.le,Fz];ring
lemma qP{α X P z S W:R}(a:0<X)(b:X<P)(c:P<=4*X)(d:0<z)(e:0<α)(f:α<=1)(g:P-X<=S*W):(z*P^α-z*X^α)/(z*X^α)<=S*(W/X):=by
 have h:=(wS a e f nM b c).2;rw[<-kq,FZ _ _ d.ne',nR (by positivity)]
 apply h.trans;rw[show S*(W/X)*X^α=X^α/X*(S*W) by ring]
 exact oV g (by positivity)
end Gg
noncomputable section
open Real Filter MeasureTheory
namespace Gg
namespace Mode
def ρ(d:Mode):=d.k*d.β
def τ(d:Mode):=d.k-2*d.ρ
def yl(d:Mode):=d.δ*d.z9
def omega(d:Mode) (Y x:R):=x^(-d.β)*if Y<=x then x^(-d.yl) else 1
variable (d:Mode)
lemma qQ:0<d.ρ:=lY d.zw d.wO
lemma v2:d.ρ=1:=mul_inv_cancel₀ d.zw.ne'
lemma qR:0<d.τ:=by rw[τ,d.v2,k];linarith[n6 (α:=R) d.z9]
lemma qS:zR d.k d.ρ:=by rw[d.v2];simpa using uw 1 (r:=0) (k:=d.k) (.inl rfl) (by unfold k;norm_num;linarith[n6 (α:=R) d.z9])
lemma qT:zR (d.k+d.z9) (d.ρ+d.z9):=by rw[d.v2,ki 1];simpa using uw (d.z9+1) (r:=0) (k:=d.k+d.z9) (.inl rfl) (by unfold k;push_cast;linarith)
lemma qU{q x y:R}(a:0<q)(b:0<x)(c:0<y):q^d.k*(q^2*y^d.α*x^d.α)^(-d.ρ)=q^d.τ*x^(-d.β)*y^(-d.β):=by
 have e:d.α*(-d.ρ)=-d.β:=by rw[α,ρ,mul_neg,ku d.zw.ne']
 rw[FI (by positivity) (by positivity),FI (by positivity) (by positivity),<-gO c.le,<-gO b.le,e,<-rpow_natCast_mul a.le,jY,mul_neg,τ,rpow_sub a,iS a.le]
 ring
lemma qV(q x y:R):ys d.k q x y=q^d.k/d.k*J d.k (q^2*y^d.α*x^d.α):=by rw[ys,Mode.α,mul_right_comm (q^2)]
lemma qW{x p z:R}(a:0<x)(hp:x<p)(c:p<=4*x)(b:0<z)(e:p-x<=d.zI*d.z5 x):((z*p^d.α-z*x^d.α)/(z*x^d.α))^d.z9<=d.zI^d.z9*x^(-d.yl):=by
 have f:=qP a hp c b d.yy d.uj e;have g:=js (fK a.le hp d.yy) b;apply nc (oX (mZ (sub_nonneg.mpr g.le) (by positivity)) f d.z9)
 rw[lZ,d.xn a,yl,iS a.le,fw a.le];rw[show x/x^d.δ/x=(x^d.δ)⁻¹ by field_simp,inv_pow]
end Mode
namespace zj
variable {d:Mode} {Y:R} (A:zj d Y)
def K(q x y:R):=ys d.k q x y-∑' p:N,A.D x p*ys d.k q p y
def x2(z x:R):=J d.k (z*x^d.α)-∑' p:N,A.D x p*J d.k (z*(p:R)^d.α)
lemma qX(q x y:R):A.K q x y=q^d.k/d.k*A.x2 (q^2*y^d.α) x:=by simp only[K,Mode.qV d,x2,kq,<-fi];congr 1;apply kX;intro p;ring
lemma qY(d:Mode):∃a:R,0<a/\∀{Y:R} (A:zj d Y),∀x z:R,Y<=x->0<z->|A.x2 z x|<=a*(z*x^d.α)^(-d.ρ)*x^(-d.yl):=by
 obtain⟨B,r,h⟩:=zR.qO d.wN d.zw d.qQ.le d.qT;have s:=d.xq;have t:=d.ur;refine⟨d.x0*B*d.zI^d.z9,by positivity,fun{Y} A x z e f=>?_⟩
 have g:=A.yf.trans_le e;let a:=B*(z*x^d.α)^(-d.ρ)*(d.zI^d.z9*x^(-d.yl));have j:0<a:=by unfold a;positivity
 let P (p:N):=y9 (J d.k) d.z9 (z*x^d.α) (z*(p:R)^d.α);let F (p:N):=J d.k (z*(p:R)^d.α);have b:oP (fun p=>A.D x p*P p):=A.wY (x:=x) (fun _ h=>by rw[h,zero_mul])
 have c:oP (fun p=>A.D x p*F p):=A.wY (x:=x) (fun _ h=>by rw[h,zero_mul])
 have k:oP (fun p=>|A.D x p|):=A.wY (x:=x) (fun _ h=>by rw[h,j8])
 have l:A.x2 z x=∑' p,(A.D x p*P p-A.D x p*F p):=by rw[b.tsum_sub c];exact congrArg (fun u=>u-∑' p,A.D x p*F p) (A.poly e z (J d.k)).symm
 rw[l,<-nb];apply nc (ll (b.sub c).norm)
 calc
  _<=∑' p,|A.D x p| *a:=by
   apply(b.sub c).norm.tsum_le_tsum _ (k.mul_right a);intro p;by_cases hp:A.D x p=0
   ·simp[hp]
   obtain⟨_,_,_,i,m,o⟩:=A.loc hp;have q:=h (z*x^d.α) (z*(p:R)^d.α) (by positivity) (js (fK g.le i d.yy) f)
   rw[nb,<-kq,jl,iN];exact oV (q.trans (oV (d.qW g i m f o.le) (by positivity))) (mi _)
  _<=d.x0*a:=by rw[tsum_mul_right];exact oW (A.x0 x) j.le
  _=_:=by unfold a;ring
lemma qZ(d:Mode):∃a:R,0<a/\∀{Y:R} (A:zj d Y),∀q x y:R,0<q->0<x->0<y->|A.K q x y|<=a*q^d.τ*d.omega Y x*y^(-d.β):=by
 obtain⟨a,f,h⟩:=qY d;obtain⟨B,r,g⟩:=d.qS;have s:=d.zw;refine⟨(a+B)/d.k,by positivity,fun{Y} A q x y i j k=>?_⟩
 let z:=q^2*y^d.α;have l:0<z:=by unfold z;positivity
 have e:0<z*x^d.α:=by positivity
 have m:|A.x2 z x|<=(a+B)*(z*x^d.α)^(-d.ρ)*(if Y<=x then x^(-d.yl) else 1):=by
  split
  next b=>
   exact(h A _ _ b l).trans (by gcongr;linarith)
  next b=>
   have c (p:N):A.D x p=0:=by by_contra c;exact b (A.loc c).1
   simp only[x2,c,zero_mul,tsum_zero,sub_zero,mul_one]
   rw[iS e.le,<-div_eq_mul_inv,ny (by positivity),mul_comm]
   exact(g _ e).trans (iZ f.le)
 rw[A.qX,jl,nV (by positivity:0<q^d.k/d.k)]
 apply nc (oV m (by positivity:0<=q^d.k/d.k))
 unfold Mode.omega;have o:q^d.k*(z*x^d.α)^(-d.ρ)=q^d.τ*x^(-d.β)*y^(-d.β):=d.qU i j k;exact ko (by linear_combination (a+B)/d.k*(if Y<=x then x^(-d.yl) else 1)*o)
lemma p0(q:R):oO (fun z:R × R=>A.K q z.1 z.2):=by
 have b:=(wZ d.zw).continuous.measurable;have a:=(jJ d.yy.le).measurable;apply Measurable.sub
 ·exact measurable_const.mul (b.comp ((measurable_const.mul (a.comp iV)).mul (a.comp i4)))
 ·apply Measurable.tsum;intro i;exact((A.meas i).comp iV).mul (measurable_const.mul (b.comp (measurable_const.mul (a.comp i4))))
end zj
end Gg
end
namespace Gg
open Real Filter MeasureTheory Set
abbrev z2:=N ⊕ R
def pt:z2->R:=Sum.elim Nat.cast id
lemma x3:oO pt:=(fy _).sumElim Fi
@[simp] lemma w6 (n:N):pt (.inl n)=n:=rfl
@[simp] lemma w7 (x:R):pt (.inr x)=x:=rfl
def za:Measure z2:=(Measure.count:Measure N).map Sum.inl+(volume.restrict (Ioi (0:R))).map Sum.inr
instance:SFinite za:=by unfold za;infer_instance
lemma v3{f:z2->R}(h:oO (fun x:R=>f (.inr x))):oO f:=by
 have a:f=Sum.elim (fun n:N=>f (.inl n)) (fun x:R=>f (.inr x)):=by ext z;cases z<;>rfl
 exact a.symm ▸ (fy _).sumElim h
lemma w8{f:z2->R}(a:oO f)(b:oP fun n:N=>f (.inl n))(c:oS (fun x:R=>f (.inr x)) (Ioi 0)):oQ f za:=by rw[za,integrable_add_measure,jw a.aestronglyMeasurable measurable_inl.aemeasurable,jw a.aestronglyMeasurable measurable_inr.aemeasurable];exact⟨integrable_count_iff.mpr b.norm,c⟩
lemma v4{f:z2->R}(c:oQ f za):∫z,f z ∂za=(∑' n:N,f (.inl n))+∫x:R in Ioi 0,f (.inr x):=by obtain⟨a,b⟩:=integrable_add_measure.mp c;have d:=(jw a.aestronglyMeasurable measurable_inl.aemeasurable).mp a;rw[za,integral_add_measure a b,integral_map measurable_inl.aemeasurable a.aestronglyMeasurable,integral_map measurable_inr.aemeasurable b.aestronglyMeasurable];congr 1;change ∫n,(f∘Sum.inl) n ∂(Measure.count:Measure N)=_;rw[integral_countable d];simp[Measure.real]
lemma p1{f:z2->R}(b:oQ f za):oP fun n:N=>f (.inl n):=by have a:=(integrable_add_measure.mp b).1;have c:=(jw a.aestronglyMeasurable measurable_inl.aemeasurable).mp a;exact(integrable_count_iff.mp c).of_norm
namespace Mode
def zq(d:Mode)(Y:R):z2->R:=Sum.elim (fun n=>d.u Y n*(n:R)^(-d.σ)) (fun x:R=>if 0<x then x^(-d.β) else 0)
def zb(d:Mode)(Y:R):z2->R:=Sum.elim (fun p:N=>if Y<=(p:R)/\p.Prime/\¬zl p then zX p*(p:R)^(-d.σ) else 0) (fun x:R=>if 0<x then x^(-d.β) else 0)
variable (d:Mode) (Y:R)
lemma uz(z:z2):0<=d.zq Y z:=by
 cases z with
 |inl n=>exact nl (d.xY _ _) (iD (n6 _) _)
 |inr x=>simp only[zq,Sum.elim_inr];split<;>positivity
lemma w9(z:z2):0<=d.zb Y z:=by
 cases z with
 |inl p=>
  simp only[zb,Sum.elim_inl];split
  ·exact nl (xU _) (iD (n6 _) _)
  ·exact nM
 |inr x=>simp only[zb,Sum.elim_inr];split<;>positivity
lemma v5:oO (d.zq Y):=by apply v3;simp only[zq,Sum.elim_inr];exact Measurable.ite my (measurable_id.pow_const _) lr
lemma p2:oO (d.zb Y):=by apply v3;exact(d.v5 Y).comp Ff
lemma p3:d.zq Y (.inl 0)=0:=by simp[zq,u,B]
end Mode
namespace zj
variable {d:Mode} {Y:R} (A:zj d Y)
def L(q x:R) (v:z2):=if 0<Sum.elim (fun _:N=>(0:R)) id v then A.K q x (pt v) else-A.D x (Sum.elim id (fun _=>(0:N)) v)
@[simp] lemma uA (q x:R) (p:N):A.L q x (.inl p)=-A.D x p:=by simp[L]
lemma uB(q x:R){y:R}(a:0<y):A.L q x (.inr y)=A.K q x y:=by simp[L,a]
lemma p4(q x:R){y:R}(a:y<=0):A.L q x (.inr y)=0:=by
 have h:A.D x 0=0:=by by_contra h;exact Nat.not_prime_zero (A.us h).2.1
 simp[L,a.not_gt,h]
lemma xt(q:R):oO (fun t:z2 × z2=>
 A.L q (pt t.1) t.2):=by
 have b:oO (Sum.elim (fun _:N=>(0:R)) id):=measurable_const.sumElim Fi
 have c:oO (Sum.elim id (fun _:R=>(0:N))):=measurable_id.sumElim lr
 have d:oO (fun t:R × N=>A.D t.1 t.2):=ir A.meas
 have a:oO (fun t:z2 × z2=>pt t.1):=x3.comp iV
 have e:oO (fun t:z2 × z2=>pt t.2):=x3.comp i4
 have f:oO (fun t:z2 × z2=>Sum.elim id (fun _:R=>(0:N)) t.2):=c.comp i4
 have g:=(A.p0 q).comp (a.prodMk e)
 have h:=(d.comp (a.prodMk f)).neg
 unfold L
 apply Measurable.ite
 ·exact measurableSet_lt lr (b.comp i4)
 ·exact g
 ·exact h
end zj
end Gg
noncomputable section
open Real Filter MeasureTheory Set
namespace Gg
namespace Mode
variable (d:Mode)
lemma p5(Y:R):oO (d.omega Y):=by unfold omega;exact(measurable_id.pow_const _).mul (Measurable.ite FJ (measurable_id.pow_const _) lr)
lemma p6{Y:R}(e:exp 2<=Y):oQ (fun u=>d.zq Y u*d.omega Y (pt u)) za:=by
 have b:=(lM _).trans_le e;apply w8 (f:=fun u=>d.zq Y u*d.omega Y (pt u)) ((d.v5 Y).mul ((d.p5 Y).comp x3))
 ·apply Summable.of_norm_bounded_eventually_nat wQ;filter_upwards[tendsto_natCast_atTop_atTop.eventually_ge_atTop Y,tendsto_natCast_atTop_atTop.eventually_ge_atTop (1:R)] with n g k;have i:=b.trans_le g;rw[w6];simp only[zq,Sum.elim_inl,omega,if_pos g];rw[mN (nl (nl (d.xY _ _) (by positivity)) (by positivity)),mul_assoc,<-i1 i,<-i1 i,div_eq_mul_inv,<-rpow_neg_one]
  apply n3 ((d.xo Y n).trans (d.wR e n)) _ (by positivity) (yF _)
  apply kt k;unfold yl;linarith[d.uf]
 ·rw[<-Ioo_union_Ici_eq_Ioi b,Fu];constructor
  ·have c:-1< -d.β+-d.β:=by linarith[d.xm]
   have l:=(intervalIntegrable_iff_integrableOn_Ioc_of_le b.le).mp (intervalIntegral.intervalIntegrable_rpow' c);apply(l.mono_set Ioo_subset_Ioc_self).congr_fun _ measurableSet_Ioo;intro x a;dsimp only[w7];simp only[zq,Sum.elim_inr,if_pos a.1,omega,if_neg a.2.not_ge,mul_one,i1 a.1]
  ·rw[integrableOn_Ici_iff_integrableOn_Ioi]
   have c:-d.β+(-d.β+-d.yl)< -1:=by have h:=d.uf;unfold yl;linarith[d.xW]
   apply(gu c b).congr_fun _ my;intro x a;have j:=b.trans a;dsimp only[w7];simp only[zq,Sum.elim_inr,if_pos j,omega,if_pos (kA (show Y<x from a)),i1 j]
end Mode
namespace zj
variable {d:Mode} {Y:R} (A:zj d Y)
def zt(q:R) (v u:z2):=d.zq Y u*|A.L q (pt u) v|
def zM(q:R)(v:z2):Prop:=oQ (A.zt q v) za/\∫u,A.zt q v u ∂za<=d.zb Y v/2
lemma uC(q:R)(v u:z2):0<=A.zt q v u:=nl (d.uz _ _) (mi _)
lemma v6(q:R)(v:z2):oO (A.zt q v):=(d.v5 _).mul (continuous_abs.measurable.comp ((A.xt q).comp (measurable_id.prodMk (lr (a:=v)))))
lemma p7(i:exp 2<=Y){b q:R}(j:0<q)(h:∀q x y:R,0<q->0<x->0<y->|A.K q x y|<=b*q^d.τ*d.omega Y x*y^(-d.β))(k:(∫u,d.zq Y u*d.omega Y (pt u) ∂za)*(b*q^d.τ)<=1/2):∀y:R,A.zM q (.inr y):=by
 intro y;let w (u:z2):=d.zq Y u*d.omega Y (pt u);have l:oQ w za:=d.p6 i;by_cases a:0<y
 ·have e (u:z2):A.zt q (.inr y) u<=w u*(b*q^d.τ*y^(-d.β)):=by
   unfold zt w;rw[A.uB _ _ a,mul_assoc];by_cases c:0<pt u
   ·exact oV ((h _ _ _ j c a).trans (ko (by ring))) (d.uz _ _)
   ·have m:d.zq Y u=0:=by
     cases u with
     |inl n=>
      have:n=0:=by simpa using c
      subst n;exact d.p3 _
     |inr x=>exact if_neg c
    rw[m,zero_mul,zero_mul]
  have f:=l.mul_const (b*q^d.τ*y^(-d.β));have g:oQ (A.zt q (.inr y)) za:=f.mono' (A.v6 _ _).aestronglyMeasurable (nt fun u=>by rw[mN (A.uC _ _ _)];exact e u)
  refine⟨g,(fm g f e).trans ?_⟩;rw[gS,<-mul_assoc];simp only[Mode.zb,Sum.elim_inr,if_pos a];exact(oW k (by positivity:0<=y^(-d.β))).trans (ko (by ring))
 ·have o:A.zt q (.inr y)=0:=by
   ext u;simp[zt,A.p4 _ _ (not_lt.mp a)]
  simp[zM,o,Mode.zb,a]
lemma p8(e:exp 2<=Y):∃q:R,0<q/\∀y:R,A.zM q (.inr y):=by
 let w (u:z2):=d.zq Y u*d.omega Y (pt u);obtain⟨a,_,h⟩:=qZ d;obtain⟨t,b,g⟩:=((mH (0:R)).and ((iy d.qR).eventually_ge_atTop (2*a*(∫u,w u ∂za)))).exists;let q:=t⁻¹;have c:0<q:=inv_pos.mpr b
 have f:(∫u,w u ∂za)*(a*q^d.τ)<=1/2:=by
  unfold q;rw[inv_rpow b.le,<-div_eq_mul_inv,<-mw,nR (by positivity)]
  linarith
 exact⟨q,c,A.p7 e c (h A) f⟩
end zj
end Gg
end
namespace Gg
open Filter
variable {X:Type*} [MeasurableSpace X]
def zm(w f:X->R):Prop:=oO f/\∀x,|f x|<=w x
def yI(w f g:X->R)(r:R):Prop:=∀x,|f x-g x|<=r*w x
lemma p9{w:X->R}(i:∀x,0<=w x)(F:(X->R)->X->R)(q:∀f,zm w f->zm w (F f))(j:∀f g,zm w f->zm w g->∀r:R,0<=r->yI w f g r->yI w (F f) (F g) (r/2)):∃f,zm w f/\F f=f:=by
 let u (n:N):=F^[n] (0:X->R);have c (n:N):u (n+1)=F (u n):=Function.iterate_succ_apply' _ _ _
 have b (n:N):zm w (u n):=by
  induction n with
  |zero=>exact⟨lr,fun x=>by simpa[u] using i x⟩
  |succ n ih=>rw[c];exact q _ ih
 let r (a:N):=2*((1:R)/2)^a;have h (a:N):0<=r a:=by unfold r;positivity
 have k (a n m:N) (l:a<=n) (d:a<=m):yI w (u n) (u m) (r a):=by
  induction a generalizing n m with
  |zero=>
   intro x;apply(abs_sub _ _).trans;rw[show r 0=2 by simp[r],two_mul]
   exact nT ((b n).2 _) ((b m).2 _)
  |succ a ih=>
   cases n with
   |zero=>omega
   |succ n=>
    cases m with
    |zero=>omega
    |succ m=>
     rw[c n,c m,show r (a+1)=r a/2 by unfold r;rw[pow_succ];ring]
     exact j _ _ (b _) (b _) _ (h _) (ih _ _ (by omega) (by omega))
 have o (x:X):Tendsto (fun n=>r n*w x) atTop (nhds 0):=by
  have s:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:R)<=1/2) (by norm_num)
  simpa[r] using(s.const_mul 2).mul_const (w x)
 have t (x:X):CauchySeq fun n=>u n x:=by apply cauchySeq_of_le_tendsto_0 _ _ (o x);intro n m a l d;exact(Real.dist_eq _ _).trans_le (k a n m l d x)
 choose f e using(fun x=>cauchySeq_tendsto_of_complete (t x))
 have p:zm w f:=by refine⟨measurable_of_tendsto_metrizable (f:=u) (fun n=>(b n).1) (tendsto_pi_nhds.mpr e),fun x=>?_⟩;exact fj (e x).abs (nt fun n=>(b n).2 x)
 have v (n:N):yI w (u n) f (r n):=by intro x;exact fj ((e x).const_sub (u n x)).abs ((n7 n).mono fun m d=>k n n m nM d x)
 refine⟨f,p,?_⟩;funext x
 have y:Tendsto (fun n=>u (n+1) x) atTop (nhds (F f x)):=by apply tendsto_iff_dist_tendsto_zero.mpr;apply tendsto_of_tendsto_of_tendsto_of_le_of_le lF (o x) (fun _=>dist_nonneg);intro n;dsimp only;rw[Real.dist_eq,c];exact(j _ _ (b n) p _ (h n) (v n) x).trans (oW (FM (h _)) (i x))
 exact ie y ((e x).comp (fU 1))
end Gg
noncomputable section
open Real Finset
namespace Gg
lemma pa{v v' b:N->R}{r:R}(k:0<=r)(s:Finset N)(a:∀i∈s,0<=b i)(h:∀i∈s,|v i|<=b i/2/\|v' i|<=b i/2/\|v i-v' i|<=r*(b i/2)):|∏i∈s,v i|<=∏i∈s,b i/\|(∏i∈s,v i)-∏i∈s,v' i|<=r*∏i∈s,b i:=by
 induction s using Fh with
 |empty=>simpa using k
 |@insert i s c ih=>
  have e (j:N) (d:j∈s):=a j (mem_insert_of_mem d);have f:=a i (fT ..);have p:=f8 e;obtain⟨g,l⟩:=ih e (fun j d=>h j (mem_insert_of_mem d));obtain⟨m,a,o⟩:=h i (fT ..);rw[prod_insert c,prod_insert c,prod_insert c,jl];refine⟨n3 (m.trans (FM f)) g (mi _) f,?_⟩;rw[show v i*(∏j∈s,v j)-v' i*(∏j∈s,v' j)=(v i-v' i)*(∏j∈s,v j)+v' i*((∏j∈s,v j)-∏j∈s,v' j) by ring]
  apply nc (Gg _ _);rw[jl,jl];exact(nT (n3 o g (mi _) (by positivity)) (n3 a l (mi _) (by positivity))).trans (ko (by ring))
lemma pb{v v' b:N->R}{r σ:R}(c:0<=r)(d:∀p,0<=b p)(h:∀p:N,p.Prime->|v p|<=b p*(p:R)^(-σ)/2/\|v' p|<=b p*(p:R)^(-σ)/2/\|v p-v' p|<=r*(b p*(p:R)^(-σ)/2))(n:N):|zd v n|<=zd b n*(n:R)^(-σ)/\|zd v n-zd v' n|<=r*(zd b n*(n:R)^(-σ)):=by
 by_cases a:Squarefree n
 ·have e:=pa (v:=v) (v':=v') (b:=fun p=>b p*(p:R)^(-σ)) c n.primeFactors (fun p _=>nl (d _) (by positivity)) (fun p hp=>h _ (kb hp))
  rw[fv,Real.finsetProd_rpow _ _ (fun p _=>n6 p),<-g5,mx a] at e;rwa[zB _ a,zB _ a,zB _ a]
 ·simp[zL _ a]
def zF(d:Mode)(v:N->R):Prop:=∀p:N,zl p->|v p|<=d.zx p*(p:R)^(-d.σ)
def zy(Y:R)(v:N->R)(w:z2->R)(p:N):R:=if Y<=(p:R) then(if zl p then v p else w (.inl p)) else 0
def zZ(Y:R)(v:N->R)(w:z2->R):z2->R:=Sum.elim (fun n=>zd (zy Y v w) n-w (.inl n)) (fun x=>-w (.inr x))
lemma pc(Y:R)(v:N->R)(w:z2->R)(n:N):zZ Y v w (.inl n)+w (.inl n)=zd (zy Y v w) n:=sub_add_cancel _ _
lemma zm.uD{d:Mode}{Y:R}{w:z2->R}(b:zm (d.zb Y) w){n:N}(h:¬(Y<=(n:R)/\n.Prime/\¬zl n)):w (.inl n)=0:=by have a:=b.2 (.inl n);rw[Mode.zb,Sum.elim_inl,if_neg h] at a;exact abs_nonpos_iff.mp a
lemma zm.uE{d:Mode}{Y:R}{w:z2->R}(b:zm (d.zb Y) w)(v:N->R)(n:N):zZ Y v w (.inl n)=if n.Prime/\¬zl n then 0 else zd (zy Y v w) n:=by
 rw[zZ,Sum.elim_inl];split
 next h=>
  rw[yT _ h.1,zy]
  by_cases a:Y<=(n:R)
  ·rw[if_pos a,if_neg h.2,ls]
  ·rw[if_neg a,b.uD (fun h=>a h.1),ls]
 next h=>rw[b.uD (fun c=>h c.2),sub_zero]
lemma zF.bound{d:Mode}{Y:R}{w:z2->R}{v:N->R}(b:zF d v)(c:zm (d.zb Y) w){p:N}(hp:p.Prime):|zy Y v w p|<=d.b Y p*(p:R)^(-d.σ)/2:=by
 unfold zy Mode.b;split
 next h=>
  rw[show 2*d.zx p*(p:R)^(-d.σ)/2=d.zx p*(p:R)^(-d.σ) by ring]
  split
  next a=>exact b p a
  next a=>
   have e:=c.2 (.inl p)
   rw[Mode.zb,Sum.elim_inl,if_pos ⟨h,hp,a⟩] at e
   rwa[Mode.zx,if_neg a]
 next=>simp
lemma zF.uF{d:Mode}{Y r:R}{w a:z2->R}{v:N->R}(c:zF d v)(b:zm (d.zb Y) w)(e:zm (d.zb Y) a)(f:0<=r)(g:yI (d.zb Y) w a r)(u:z2):|zZ Y v w u|<=d.zq Y u/\|zZ Y v w u-zZ Y v a u|<=r*d.zq Y u:=by
 cases u with
 |inr x=>
  change|-w (.inr x)|<=_/\|-w (.inr x)- -a (.inr x)|<=_;rw[kH,neg_sub_neg,iN];exact⟨b.2 _,g _⟩
 |inl n=>
  rw[b.uE,e.uE,Mode.zq,Sum.elim_inl,Mode.u];split;next=>simp
  next=>
   apply pb f (d.yD Y)
   intro p hp
   refine⟨c.bound b hp,c.bound e hp,?_⟩
   unfold zy Mode.b
   split
   next h=>
    rw[show 2*d.zx p*(p:R)^(-d.σ)/2=d.zx p*(p:R)^(-d.σ) by ring]
    split
    next=>
     rw[ls,j8]
     exact nl f (nl (d.yX _) (by positivity))
    next i=>
     have j:=g (.inl p)
     rw[Mode.zb,Sum.elim_inl,if_pos ⟨h,hp,i⟩] at j
     rwa[Mode.zx,if_neg i]
   next=>simp
lemma zF.wa{d:Mode}{Y:R}{w:z2->R}{v:N->R}(b:zF d v)(a:zm (d.zb Y) w):zm (d.zq Y) (zZ Y v w):=⟨v3 ((a.1.comp Ff).neg),fun u=>(b.uF a a nM (fun _=>by simp) u).1⟩
end Gg
end
namespace Gg.zj
open Real MeasureTheory Filter
variable {d:Mode} {Y:R} (A:zj d Y) {q:R}
def ya(q:R) (z:z2->R) (v:z2):=∫u,z u*A.L q (pt u) v ∂za
lemma pd{z:z2->R}(a:oO z):oO (A.ya q z):=by have b:gT (Function.uncurry (fun u v=>z u*A.L q (pt u) v)):=((a.comp iV).mul (A.xt q)).stronglyMeasurable;exact(b.integral_prod_left (μ:=za)).measurable
lemma wb(c:∀v,A.zM q v){z:z2->R}(b:zm (d.zq Y) z)(v:z2):oQ (fun u=>z u*A.L q (pt u) v) za:=by have e:=(A.xt q).comp (measurable_id.prodMk (lr (a:=v)));refine(c v).1.mono' (b.1.mul e).aestronglyMeasurable (nt ?_);intro u;rw[nb,jl];exact oW (b.2 u) (mi _)
lemma uG(a:∀v,A.zM q v){z:z2->R}(b:zm (d.zq Y) z)(v:z2):∫u,‖z u*A.L q (pt u) v‖∂za<=d.zb Y v/2:=by apply nc _ (a v).2;refine fm (A.wb a b v).norm (a v).1 ?_;intro u;simp only[nb,jl];exact oW (b.2 u) (mi _)
lemma pe(b:∀v,A.zM q v){z:z2->R}(a:zm (d.zq Y) z):zm (d.zb Y) (A.ya q z):=by refine⟨A.pd a.1,fun v=>?_⟩;rw[<-nb];exact(g2 _).trans ((A.uG b a v).trans (FM (d.w9 _ _)))
lemma pf(a:∀v,A.zM q v){z b:z2->R}{r:R}(f:zm (d.zq Y) z)(g:zm (d.zq Y) b)(h:0<=r)(i:yI (d.zq Y) z b r):yI (d.zb Y) (A.ya q z) (A.ya q b) (r/2):=by
 intro v;have c:=A.wb a f v;have e:=A.wb a g v;rw[ya,ya,<-fM c e,<-nb];apply nc (g2 _)
 apply nc (fm (c.sub e).norm ((a v).1.const_mul r) (fun u=>by change‖z u*A.L q (pt u) v-b u*A.L q (pt u) v‖<=r*A.zt q v u;rw[<-sub_mul,nb,jl,zt,<-mul_assoc];exact oW (i u) (mi _)))
 rw[k8];exact(oV (a v).2 h).trans (ko (by ring))
lemma pg(c:∀v,A.zM q v){v:N->R}(a:zF d v):∃w,zm (d.zb Y) w/\A.ya q (zZ Y v w)=w:=by
 apply p9 (d.w9 Y) (fun w=>A.ya q (zZ Y v w))
 ·exact fun w b=>A.pe c (a.wa b)
 ·intro w h b e r f g;exact A.pf c (a.wa b) (a.wa e) f (fun u=>(a.uF b e f g u).2)
lemma ph(b:∀v,A.zM q v){z:z2->R}(a:zm (d.zq Y) z){g:R->R}(e:oO g)(f:oQ (fun v=>d.zb Y v*g (pt v)) za):oQ (Function.uncurry (fun u v=>z u*A.L q (pt u) v*g (pt v))) (za.prod za):=by let H (u v:z2):=z u*A.L q (pt u) v*g (pt v);have c:gT (Function.uncurry H):=(((a.1.comp iV).mul (A.xt q)).mul ((e.comp x3).comp i4)).stronglyMeasurable;apply(integrable_prod_iff' c.aestronglyMeasurable).mpr;refine⟨nt (fun v=>(A.wb b a v).mul_const (g (pt v))),?_⟩;have h:gT (Function.uncurry (fun u v=>‖H u v‖)):=c.norm;apply(f.norm.div_const 2).mono' (h.integral_prod_left (μ:=za)).aestronglyMeasurable;refine nt fun v=>?_;change‖∫u,‖H u v‖∂za‖<=‖d.zb Y v*g (pt v)‖/2;rw[mN (integral_nonneg (fun _=>oY _))];unfold H;simp_rw[nh _ (g (pt v)),gS,mN (d.w9 Y v)];exact(oW (A.uG b a v) (oY (g (pt v)))).trans (ko (by ring))
lemma pj(h:∀v,A.zM q v){v:N->R}(k:zF d v){w:z2->R}(l:zm (d.zb Y) w)(m:A.ya q (zZ Y v w)=w){g:R->R}(o:oO g)(p:oQ (fun v=>d.zb Y v*g (pt v)) za)(r:∀x,∫u,A.L q x u*g (pt u) ∂za=-g x):oT (fun n:N=>zd (zy Y v w) n*g n) 0:=by
 let z:=zZ Y v w;let H (i j:z2):=z i*A.L q (pt i) j*g (pt j);have a:oQ (Function.uncurry H) (za.prod za):=A.ph h (k.wa l) o p;have c (i:z2):∫j,H i j ∂za=z i*(-g (pt i)):=by simp only[H,mul_assoc,k8,r]
 have e (j:z2):∫i,H i j ∂za=w j*g (pt j):=by rw[<-congrFun m j,ya,<-gS]
 let F (u:z2):=(∫i,H i u ∂za)-∫j,H u j ∂za;have f:oQ F za:=a.integral_prod_right.sub a.integral_prod_left
 have b:∫u,F u ∂za=0:=by exact(fM a.integral_prod_right a.integral_prod_left).trans (sub_eq_zero.mpr (integral_integral_swap a).symm)
 have s (n:N):F (.inl n)=zd (zy Y v w) n*g n:=by unfold F;rw[e,c,w6,<-pc Y v w n];unfold z;ring
 have t (x:R):F (.inr x)=0:=by unfold F;rw[e,c];simp[z,zZ]
 rw[v4 f] at b;simp only[t,integral_zero,add_zero] at b;simpa only[s,b] using(show oT (fun n:N=>F (.inl n)) 0 from b ▸ (p1 f).hasSum)
end Gg.zj
noncomputable section
open Real Filter MeasureTheory Set Finset
namespace Gg
def yJ(k q t x:R):=zs k q t x-t^(-k)*zs k q t⁻¹ x
lemma wc{k:R}(a:0<k)(q t:R):oN (zs k q t):=(continuous_const.mul (jJ (inv_nonneg.mpr a.le))).rexp
lemma pk{k:R}(a:0<k)(q t:R):oO (yJ k q t):=((wc a q t).sub ((wc a q t⁻¹).const_mul _)).measurable
lemma uH{k q t:R}(c:0<k)(d:0<q)(a:0<t)(x:R):oS (fun y=>ys k q x y*zs k q t y) (Ioi 0):=by by_contra h;have b:=v1 c d a x;rw[integral_undef h] at b;exact(lY (l2 a _) (v0 ..)).ne b
namespace zj
variable {d:Mode} {Y:R} (A:zj d Y)
lemma uI{x:R}{p:N}(hp:p∉zv (4*x)):A.D x p=0:=by by_contra h;exact hp (yc.mpr ⟨(A.loc h).2.1,(A.loc h).2.2.2.2.1⟩)
def xu(q x t:R):=∑p∈zv (4*x),A.D x p*zs d.k q t p
lemma pl{q t:R}(a:0<q)(b:0<t)(x:R):oS (fun y=>A.K q x y*zs d.k q t y) (Ioi 0)/\(∫y in Ioi 0,A.K q x y*zs d.k q t y)=t^(-d.k)*(zs d.k q t⁻¹ x-A.xu q x t⁻¹):=by
 let f (p:N) (y:R):=A.D x p*(ys d.k q p y*zs d.k q t y);have h (p:N) (_:p∈zv (4*x)):oS (f p) (Ioi 0):=(uH d.zw a b p).const_mul _
 have g:(fun y=>A.K q x y*zs d.k q t y)=fun y=>ys d.k q x y*zs d.k q t y-∑p∈zv (4*x),f p y:=by
  funext y;rw[K,sub_mul,G4 (s:=zv (4*x)) (fun p hp=>by rw[A.uI hp,zero_mul]),Gd]
  simp only[f,mul_assoc]
 rw[g];have c:=uH d.zw a b x;have e:=integrable_finsetSum _ h;refine⟨c.sub e,?_⟩;rw[fM c e,integral_finsetSum _ h,v1 d.zw a b,kq,xu,f9];congr 1;apply kN rfl;intro p _;unfold f;rw[k8,v1 d.zw a b,kV]
lemma uJ{q t:R}(g:0<q)(h:0<t)(x:R):oQ (fun j=>A.L q x j*zs d.k q t (pt j)) za/\(∫j,A.L q x j*zs d.k q t (pt j) ∂za)=-A.xu q x t+t^(-d.k)*(zs d.k q t⁻¹ x-A.xu q x t⁻¹):=by
 obtain⟨i,k⟩:=A.pl g h x;let f (j:z2):=A.L q x j*zs d.k q t (pt j);have l:oO (A.L q x):=(A.xt q).comp ((lr (a:=Sum.inr x)).prodMk Fi);have b:EqOn (fun y=>A.K q x y*zs d.k q t y) (fun y=>f (.inr y)) (Ioi 0):=fun y m=>by simp only[f,A.uB q x (show 0<y from m),w7]
 have c (p:N) (hp:p∉zv (4*x)):f (.inl p)=0:=by simp[f,A.uI hp]
 have e:oQ f za:=w8 (f:=f) (l.mul ((wc d.zw q t).measurable.comp x3)) (i2 c) (i.congr_fun b my);refine⟨e,?_⟩;rw[v4 e,G4 c,<-fW my b,k];simp[f,xu,sum_neg_distrib]
lemma pm{q t:R}(b:0<q)(a:0<t)(x:R):∫j,A.L q x j*yJ d.k q t (pt j) ∂za=-yJ d.k q t x:=by obtain⟨c,e⟩:=A.uJ b a x;obtain⟨f,g⟩:=A.uJ b (inv_pos.mpr a) x;simp only[yJ,kq,kV (A.L q x _) (t^(-d.k))];rw[fM c (f.const_mul _),k8,e,g,inv_inv,inv_rpow a.le];have h:=l2 a (-d.k);field_simp;ring
end zj
lemma uK{n:N}(a:exp 1<=(n:R)):zX n<=1:=by have h:=(kU ((lM 1).trans_le a)).mpr a;exact fx (lQ h)
lemma uL(d:Mode)(Y:R){q t:R}(c:0<q)(e:0<t):oQ (fun u=>d.zb Y u*zs d.k q t (pt u)) za:=by
 refine w8 ((d.p2 Y).mul ((wc d.zw q t).measurable.comp x3)) ?_ ?_
 ·apply Summable.of_norm_bounded_eventually_nat ((Real.summable_nat_rpow_inv.mpr (by norm_num:(1:R)<2)).mul_left (exp ((d.k*2)^2/(q*t))))
  filter_upwards[tendsto_natCast_atTop_atTop.eventually (n7 (exp 1))] with n a;have b:0<(n:R):=(lM 1).trans_le a;have f:=xP (l2 b d.k⁻¹) (nl d.zw.le (by norm_num:(0:R)<=2)) (lY c e)
  rw[<-gO b.le,ku d.zw.ne'] at f
  have g:d.zb Y (.inl n)<=1:=by
   simp only[Mode.zb,Sum.elim_inl];split
   ·exact(h6 (iD b.le _) (uK a)).trans (iX ((one_le_exp (by norm_num)).trans a) (neg_nonpos.mpr d.xV))
   ·exact mD
  rw[mN (nl (d.w9 Y _) (v0 ..).le),w6,<-div_eq_mul_inv,ny (by positivity)]
  exact nc (oW (h6 (v0 ..).le g) (by positivity)) (by rw[mul_comm];exact f)
 ·apply(qK d.zw c e (show-1< -d.β by linarith[d.xm])).congr_fun _ my
  intro x h;simp[Mode.zb,show 0<x from h]
lemma pn(d:Mode)(Y:R){q t:R}(a:0<q)(b:0<t):oQ (fun u=>d.zb Y u*yJ d.k q t (pt u)) za:=by simp only[yJ,kq,kV (d.zb Y _) (t^(-d.k))];exact(uL d Y a b).sub ((uL d Y a (inv_pos.mpr b)).const_mul _)
def zS(v:N->R):zh:=zd (fun p=>(v p:C))
lemma uM(v:N->R)(n:N):zS v n=↑(zd v n):=by
 by_cases a:Squarefree n
 ·simp[zS,zB _ a,Complex.ofReal_prod]
 ·simp[zS,zL _ a]
lemma uN{v:N->R}(a:zK (zS v)){k q t:R}(b:0<k)(c:0<q)(d:0<t):oT (fun n:N=>(↑(zd v n):C)*(zs k q t n:C)) (theta (zS v) k q t):=by
 have e (n:N):exp (-zE k q n*t)=zs k q t n:=by unfold zE zs;ring_nf
 simpa only[e,uM] using vZ a b c d
lemma zj.po{d:Mode}{Y q:R}(A:zj d Y)(b:0<q)(f:∀j,A.zM q j){v:N->R}(g:zF d v){w:z2->R}(h:zm (d.zb Y) w)(i:A.ya q (zZ Y v w)=w)(c:zK (zS (zy Y v w))):xh (theta (zS (zy Y v w)) d.k q) d.k:=by intro t a;have e:=Complex.hasSum_ofReal.mpr (A.pj f g h i (pk d.zw q t) (pn d Y b a) (A.pm b a));simp only[yJ,kn,k5,Fx,kq,kV _ (↑(t^(-d.k)):C)] at e;have k:=sub_eq_zero.mp (((uN c d.zw b a).sub ((uN c d.zw b (inv_pos.mpr a)).mul_left (↑(t^(-d.k)):C))).unique e);rw[lm,k,<-mul_assoc,<-k5,iS a.le,mul_inv_cancel₀ (l2 a d.k).ne',jh,one_mul]
end Gg
end
namespace Gg
open Real Finset
lemma xv{m n:N}(a:m≠0)(b:n≠0):log ((m*n:N):R)=log m+log n:=by rw[jr,log_mul (Nat.cast_ne_zero.mpr a) (Nat.cast_ne_zero.mpr b)]
lemma uO{T M:R}(o:0<T){n:N}(c:n≠0)(e:∀p∈n.primeFactors,log p<=M)(f:T<=log n):∃a b:N,n=a*b/\T<=log a/\log a<=T+M:=by
 induction n using fu with
 |h n ih=>
  have i:n≠1:=by rintro rfl;simp at f;linarith
  obtain⟨p,hp,g⟩:=fk i;have q:=e p (Nat.mem_primeFactors.mpr ⟨hp,g,c⟩);obtain⟨m,rfl⟩:=g;have d:=mY c;by_cases h:T<=log m
  ·obtain⟨a,b,j,k,l⟩:=ih m (by
    simpa only[one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (lH d)) d (fun _ hp=>e _ (fX (dvd_mul_left ..) c hp)) h
   exact⟨a,p*b,by rw[j];ring,k,l⟩
  ·exact⟨p*m,1,by simp,f,by rw[xv hp.ne_zero d];linarith⟩
def ym(d:Mode)(Y x:R)(n:N):Prop:=∃k:N,k ∣ n/\Y<=(k:R)/\(k:R)<=d.z5 x/\d.B Y n*(log x/10)^4<=U k
lemma Mode.wd{d:Mode}{Y:R}{a b:N}(h:0<d.B Y (a*b)):0<d.B Y a/\0<d.B Y b:=by rw[d.xZ Y (d.yE h).1] at h;exact⟨pos_of_mul_pos_left h (d.xX _ _),pos_of_mul_pos_right h (d.xX _ _)⟩
lemma pp{d:Mode}{Y x:R}{a b:N}(i:1<x)(e:0<d.B Y (a*b))(j:((a*b:N):R)<=x) (k:0<log a) (o:d.δ*log x<=log b) (l:d.B Y (a*b)*(log x/10)^4<=U a):ym d Y x (a*b):=by
 have c:=(d.yE e).1.ne_zero;have f:=lu c;have m:=mY c;have g:=zero_lt_one.trans i;refine⟨a,Fj ..,d.uh (Mode.wd e).1 ?_,?_,l⟩
 ·rintro rfl;simp at k
 ·have h:=l7 (Nat.cast_pos.mpr (lH c)) j;rw[xv f m] at h;rw[<-log_le_log_iff (Nat.cast_pos.mpr (lH f)) (d.zQ g),Mode.z5,log_rpow g];linarith
lemma we{Y x:R}{a b c:N}(f:exp 2<=Y)(g:1<x)(e:0<Mode.large.B Y (a*b*c))(i:((a*b*c:N):R)<=x) (q:log x/10<=log a) (r:log x/10<=log b) (s:log x/10<=log c) (t:Mode.large.B Y c<=Mode.large.B Y a) (u:Mode.large.B Y c<=Mode.large.B Y b):ym .large Y x (a*b*c):=by
 have j:=kI g;have v:0<=log x/10:=by positivity
 have h:=(Mode.large.yE e).1;have d:Squarefree (a*b):=Squarefree.squarefree_of_dvd (Fj ..) h;have k:=lu d.ne_zero;have l:=mY d.ne_zero;obtain⟨m,w⟩:=Mode.wd e;obtain⟨o,p⟩:=Mode.wd m;apply pp g e i (by rw[xv k l];linarith) (by norm_num[Mode.δ];linarith[lY xj j])
 apply(G3 (by positivity) (yF _)).mp
 rw[qj d,lZ (U a) (U b),Mode.xZ _ _ h,Mode.xZ _ _ d]
 calc
  _=Mode.large.B Y a^2*Mode.large.B Y b^2*Mode.large.B Y c*Mode.large.B Y c*(log x/10)^4*(log x/10)^4:=by ring
  _<=Mode.large.B Y a^2*Mode.large.B Y b^2*Mode.large.B Y a*Mode.large.B Y b*log a^4*log b^4:=by gcongr
  _=(Mode.large.B Y a^3*log a^4)*(Mode.large.B Y b^3*log b^4):=by ring
  _<=_:=n3 (Mode.large.ui f o) (Mode.large.ui f p) (by positivity) (by positivity)
lemma pq{Y x:R}{n:N}(i:exp 2<=Y)(g:1<x)(d:0<Mode.large.B Y n)(f:(n:R)<=x)(r:9/10*log x<=log n)(s:∀p∈n.primeFactors,log p<=1/8*log x):ym .large Y x n:=by
 have j:=(Mode.large.yE d).1.ne_zero;have t:0<log x/10:=lS (kI g) (by norm_num)
 obtain⟨a,m,rfl,k,u⟩:=uO t j s (by linarith)
 have l:=mY j;rw[xv (lu j) l] at r;obtain⟨b,c,rfl,o,v⟩:=uO t l (fun p hp=>s _ (fX (dvd_mul_left ..) j hp)) (by linarith)
 rw[xv (lu l) (mY l)] at r;have q:log x/10<=log c:=by linarith
 rcases Fy (Mode.large.B Y b) (Mode.large.B Y a) with h|h
 ·rcases Fy (Mode.large.B Y c) (Mode.large.B Y b) with e|e
  ·rw[<-mul_assoc] at d f ⊢;exact we i g d f k o q (e.trans h) e
  ·rw[show a*(b*c)=a*c*b by ring] at d f ⊢
   exact we i g d f k q o h e
 ·rcases Fy (Mode.large.B Y c) (Mode.large.B Y a) with e|e
  ·rw[<-mul_assoc] at d f ⊢;exact we i g d f k o q e (e.trans h)
  ·rw[mul_comm a] at d f ⊢;exact we i g d f o q k h e
lemma pr(d:Mode){Y x:R}{n:N}(a:exp 2<=Y)(b:1<x)(c:0<d.B Y n)(e:(n:R)<=x)(f:9/10*log x<=log n)(g:∀p∈n.primeFactors,log p<=d.zT*log x):ym d Y x n:=by
 cases d with
 |large=>exact pq a b c e f g
end Gg
noncomputable section
open Real Finset
namespace Gg
lemma uP{s t:Finset N}{r:N->Finset N}{f:N->R}{g:N->N->R}(e:∀k m,0<=g k m)(h:∀n∈s,∃k∈t,∃m∈r k,n=k*m/\f n<=g k m):∑n∈s,f n<=∑k∈t,∑m∈r k,g k m:=by
 classical
 let S:=t.sigma (α:=fun _=>N) r
 have i:∀n,∃z:Σ _:N,N,n∈s->z∈S/\n=z.1*z.2/\f n<=g z.1 z.2:=by
  intro n;by_cases c:n∈s
  ·obtain⟨k,j,m,l,o,p⟩:=h n c;exact⟨⟨k,m⟩,fun _=>⟨mem_sigma.mpr ⟨j,l⟩,o,p⟩⟩
  ·exact⟨⟨0,0⟩,fun h=>False.elim (c h)⟩
 choose z d using i;rw[<-sum_sigma t r (fun z:Σ _:N,N=>g z.1 z.2)];refine vV z ?_ ?_ (fun n c=>(d n c).2.2) (fun a _ _=>e a.1 a.2)
 ·intro a q b u h;exact(d a q).2.1.trans (by rw[h,<-(d b u).2.1])
 ·intro v h;obtain⟨n,c,rfl⟩:=mem_image.mp h;exact(d n c).1
def x4(x H:R) (k:N):=Ioc ⌊(x-H)/k⌋₊ ⌊x/k⌋₊
lemma ps{x H:R}{k m:N}(a:0<(k:R))(d:H<=x)(b:x-H<((k*m:N):R)) (c:((k*m:N):R)<=x):m∈x4 x H k:=by rw[x4,mem_Ioc,Nat.floor_lt (mZ (sub_nonneg.mpr d) a.le)];rw[jr,mul_comm] at b c;exact⟨(g3 a).mpr b,la ((ny a).mpr c)⟩
lemma pu{x H:R}{k:N}(a:0<(k:R))(b:(k:R)<=H):((x4 x H k).card:R)<=2*H/k:=by
 have e:=a.trans_le b;rw[x4,Nat.card_Ioc];by_cases h:⌊(x-H)/k⌋₊<=⌊x/k⌋₊
 ·rw[FF h];by_cases c:0<=x
  ·have f:=ma (mZ c a.le);have d:=nP ((x-H)/k);have g:1<=H/k:=(jj a).mpr b;rw[Go] at d ⊢;rw[mw];linarith
  ·rw[Nat.floor_of_nonpos (ln (not_le.mp c).le a.le),g4];exact nc (sub_nonpos.mpr (by positivity)) (by positivity)
 ·rw[Nat.sub_eq_zero_of_le (not_le.mp h).le,g4];positivity
def wf(Y H:R):=(Icc 1 ⌊H⌋₊).filter fun k:N=>Y<=(k:R)
lemma xw{Y H:R}{k:N}(c:0<Y):k∈wf Y H<->Y<=(k:R)/\(k:R)<=H:=by
 rw[wf,mem_filter,mem_Icc];constructor
 ·rintro⟨⟨a,b⟩,d⟩;exact⟨d,(fa (Nat.ne_of_gt a)).mp b⟩
 ·rintro⟨a,b⟩;exact⟨⟨Nat.cast_pos.mp (c.trans_le a),la b⟩,a⟩
lemma pv{d:Mode}{x H Y ε:R}(b:0<Y)(l:∀t:Finset N,(∀k∈t,Y<=(k:R))->∑k∈t,U k/k<=ε)(f:1<x)(h:d.z5 x<=H)(o:H<=x){s:Finset N}(p:∀n∈s,x-H<n/\(n:R)<=x/\ym d Y x n):∑n∈s,d.u Y n<=20000*ε*H/log x^4:=by
 have c:=kI f;have y:=(d.zQ (zero_lt_one.trans f)).trans_le h;let t:=wf Y H;have i (k:N) (a:k∈t):=(xw b).mp a
 have j:∑n∈s,d.u Y n*(log x/10)^4<=∑k∈t,∑_m∈x4 x H k,U k:=by apply uP (g:=fun k _=>U k) (fun k _=>yF _);intro n q;obtain⟨c,e,k,r,a,u,v⟩:=p n q;obtain⟨m,rfl⟩:=r;exact⟨k,(xw b).mpr ⟨a,u.trans h⟩,m,ps (b.trans_le a) o c e,rfl,(oW (d.xo _ _) (by positivity)).trans v⟩
 have w:∑k∈t,∑_m∈x4 x H k,U k<=2*H*ε:=by
  apply nc _ (oV (l t (fun k a=>(i k a).1)) (by positivity:0<=2*H))
  rw[f9];refine kh ?_;intro k a;obtain⟨c,e⟩:=i k a;rw[ia,mm,<-mw,mul_div_right_comm];exact oW (pu (b.trans_le c) e) (yF _)
 rw[<-Gd,Fz] at j;rw[ny (by positivity)]
 linarith only[j,w]
end Gg
end
namespace Gg
open Real Finset
lemma Mode.uQ(d:Mode)(Y:R)(p:N):d.b Y p<=2*d.zx p:=by
 unfold Mode.b;split
 ·exact nM
 ·exact nl ms (d.yX _)
lemma zi.pw(h:zi){ε:R}(g:0<ε):∀ᶠ l:R in atTop,∀y:R,l^(E:R)<=y-l->y<=2*l->∀(d:Mode) (Y:R),(∑p∈y6 l y,d.b Y p)<=ε*(y-l)/log l^4/\(∑p∈ze l y,d.b Y p)<=(8388608+ε)*(y-l)/log l^4:=by
 filter_upwards[h.yx,h.wL,n7 2,tendsto_log_atTop.eventually_ge_atTop ((8388610*2^20)/ε),tendsto_log_atTop.eventually_ge_atTop 1] with l i j k m o y a b d Y;have c:0<l:=by linarith
 have q:0<log l:=by linarith
 have t:0<=y-l:=(iD c.le _).trans a
 have u:8388610*2^20<=ε*log l^14:=by rw[mul_comm ε,<-nR g];exact m.trans (le_self_pow₀ o (by decide))
 have f:(∑p∈y6 l y,d.b Y p)<=ε*(y-l)/log l^4:=by
  calc
   _<=∑_p∈y6 l y,2*(2*log l)^20:=by
    refine kh fun p hp=>(d.uQ Y p).trans ?_;obtain⟨⟨_,hp,r⟩,e⟩:=xk.mp hp;rw[Mode.zx,if_pos e];gcongr;split
    ·exact oX (lj _) (xR k (r.trans b) (c.trans hp)) _
    ·positivity
   _<=4194305*(y-l)/log l^38*(2*(2*log l)^20):=by rw[ia,mm];exact oW (j _ a b).2 (by positivity)
   _=(8388610*2^20)*(y-l)/log l^18:=by field_simp;ring
   _<=(ε*log l^14)*(y-l)/log l^18:=by gcongr
   _=_:=by field_simp
 refine⟨f,?_⟩
 have s:(∑p∈yC l y,d.b Y p)<=8388608*(y-l)/log l^4:=by
  calc
   _<=∑_p∈yC l y,2*(log l^3)⁻¹:=by refine kh fun p hp=>(d.uQ Y p).trans ?_;obtain⟨⟨_,hp,_⟩,e⟩:=yW.mp hp;rw[Mode.zx,if_neg e,zX];exact oV (fb (by positivity) (oX q.le (l7 c hp.le) _)) ms
   _<=4194304*(y-l)/log l*(2*(log l^3)⁻¹):=by
    rw[ia,mm];apply oW _ (by positivity)
    exact nc (Nat.cast_le.mpr (card_filter_le _ _)) (i y a b).2
   _=_:=by field_simp;ring
 rw[<-jf _ zl,add_mul,add_div,ki];exact nT s f
lemma Mode.px(d:Mode){x H m:R}(c:1<x)(a:0< m)(f:x^d.zT<=x/m)(e:d.z5 x<=H)(i:H<=x/2):((x-H)/m)^(E:R)<=x/m-(x-H)/m/\x/m<=2*((x-H)/m):=by
 have b:=zero_lt_one.trans c
 have g:x^d.δ<=(x/m)^((1-E):R):=by apply nc (kt c.le d.qc.le);rw[mul_comm,gO b.le];exact ju (by positivity) f (sub_nonneg.mpr yU.le)
 have h:(x/m)^(E:R)*x^d.δ<=x/m:=by
  apply nc (oV g (by positivity))
  rw[<-i1 (by positivity),show(E:R)+(1-E)=1 by ring,rpow_one]
 have j:=(d.zQ b).trans_le e;constructor
 ·calc
   _<=(x/m)^(E:R):=by
    apply ju (mZ (by linarith) a.le) _ xj.le
    gcongr;linarith
   _<=d.z5 x/m:=by rw[d.xn b,div_right_comm];exact(ny (by positivity)).mpr h
   _<=_:=by rw[Go];linarith[ns e a.le]
 ·rw[<-mw];exact ns (by linarith) a.le
lemma Mode.py(d:Mode)(X:R):∀ᶠ x:R in atTop,∀m H:R,0< m->x^d.zT<=x/m->H<=x/2->X<=(x-H)/m/\log x/16<=log ((x-H)/m):=by
 filter_upwards[(iy d.qb).eventually_ge_atTop (2*X),mH 1,tendsto_log_atTop.eventually_ge_atTop (16*log 2)] with x h a i m H b c e;have f:=zero_lt_one.trans a
 have g:x^d.zT/2<=(x-H)/m:=by rw[ny b,kE];linarith only[(ny b).mp c,e]
 refine⟨by linarith,?_⟩
 apply nc _ (l7 (by positivity) g)
 rw[log_div (by positivity) iC,log_rpow f]
 cases d<;>norm_num[Mode.zT]<;>linarith[kI a]
lemma zi.pz(h:zi)(d:Mode){ε:R}(b:0<ε):∀ᶠ x:R in atTop,∀m H Y:R,0< m->x^d.zT<=x/m->d.z5 x<=H->H<=x/2->(∑p∈y6 ((x-H)/m) (x/m),d.b Y p)<=16^4*ε*H/log x^4/m/\(∑p∈ze ((x-H)/m) (x/m),d.b Y p)<=16^4*(8388608+ε)*H/log x^4/m:=by
 obtain⟨X,k⟩:=eventually_atTop.mp (h.pw b);filter_upwards[d.py X,mH 1] with x l a m H Y e f g i;obtain⟨o,q⟩:=l m H e f i;have j:=d.px a e f g i;obtain⟨r,s⟩:=k _ o _ j.1 j.2 d Y;have t:=kI a;have u:=(d.zQ (zero_lt_one.trans a)).trans_le g
 have bound {c:R} (v:0<c):c*(x/m-(x-H)/m)/log ((x-H)/m)^4<=16^4*c*H/log x^4/m:=by
  rw[show x/m-(x-H)/m=H/m by ring]
  apply nc (ng (by positivity) (by positivity:0<(log x/16)^4) (oX (by positivity) q _))
  exact ko (by field_simp)
 exact⟨r.trans (bound b),s.trans (bound (by positivity))⟩
end Gg
noncomputable section
open Real Finset
namespace Gg
def xx(d:Mode) (Y x:R):=(wf Y x).filter fun k:N=>x^d.zT<=x/k
def v7(x H:R) (k:N):=ze ((x-H)/k) (x/k)
lemma pA{d:Mode}{Y x H:R}(c:exp 2<=Y)(g:1<x){n:N}(r:0<d.u Y n)(i:¬n.Prime)(j:x-H<n)(a:(n:R)<=x)(s:9/10*log x<=log n)(t:¬ym d Y x n):∃k∈xx d Y x,∃p∈v7 x H k,n=k*p/\d.u Y n<=U k*d.b Y p:=by
 have e:=r.trans_le (d.xo _ _);have u:=(d.yE e).1;have h:¬∀p∈n.primeFactors,log p<=d.zT*log x:=fun h=>t (pr d c g e a s h);push Not at h;obtain⟨p,hp,v⟩:=h;obtain⟨b,⟨k,f⟩,l⟩:=Nat.mem_primeFactors.mp hp;rw[mul_comm] at f;subst n;have w:=lu l;have m:0<(k:R):=Nat.cast_pos.mpr (lH w)
 have y:k≠1:=by intro f;rw[f,one_mul] at i;exact i b
 have z:=d.uh (Mode.wd e).1 y;have A:(k:R)<=x:=(Nat.cast_le.mpr (jB (lH l) (Fj ..))).trans a;rw[jr,mul_comm] at a j;have o:=(ny m).mpr a;have q:=zero_lt_one.trans g
 have B:x^d.zT<=x/k:=by apply nc _ o;rw[<-log_le_log_iff (l2 q _) (Nat.cast_pos.mpr b.pos),log_rpow q];exact v.le
 refine⟨k,mem_filter.mpr ⟨(xw ((lM _).trans_le c)).mpr ⟨z,A⟩,B⟩,p,yj.mpr ⟨b,(g3 m).mpr j,o⟩,rfl,(d.xo _ _).trans ?_⟩;rw[d.xZ _ u,show d.B Y p=d.b Y p from yT _ b];exact oW (d.wR c _) (d.yD _ _)
lemma pB{d:Mode}{Y x H ε:R}(b:exp 2<=Y)(c:1<x)(y:0<H)(z:0<ε)(e:∀t:Finset N,(∀k∈t,Y<=(k:R))->∑k∈t,U k/k<=ε)(f:∀k∈xx d Y x,(∑p∈v7 x H k,d.b Y p)<=16^4*(8388608+ε)*H/log x^4/k){s:Finset N}(h:∀n∈s,0<d.u Y n/\¬n.Prime/\x-H<n/\(n:R)<=x/\9/10*log x<=log n/\¬ym d Y x n):∑n∈s,d.u Y n<=16^4*(8388608+ε)*H/log x^4*ε:=by
 have i:=(lM _).trans_le b;have j:=e (xx d Y x) (fun _ a=>((xw i).mp (mem_filter.mp a).1).1);have A:=kI c;apply nc _ (oV j (by positivity:0<=16^4*(8388608+ε)*H/log x^4))
 apply nc (uP (t:=xx d Y x) (r:=v7 x H)
  (g:=fun k p=>U k*d.b Y p)
  (fun k p=>nl (yF k) (d.yD _ _)) (fun n l=>by obtain⟨m,o,q,u,v,w⟩:=h n l;exact pA b c m o q u v w))
 rw[f9];refine kh ?_;intro k a;rw[<-f9,<-mw,mul_comm _ (U k),mw];exact oV (f k a) (yF _)
lemma pC{d:Mode}{Y x H:R}{s:Finset N}(a:∀n∈s,0<d.u Y n/\n.Prime/\x-H<n/\(n:R)<=x):∑n∈s,d.u Y n<=∑p∈y6 (x-H) x,d.b Y p:=by
 apply nc (b:=∑p∈s,d.b Y p)
 ·apply kh;intro p hp;exact(d.xo _ _).trans (yT _ (a _ hp).2.1).le
 apply jb _ (fun p _ _=>d.yD _ _);intro n c;obtain⟨h,hp,e,f⟩:=a n c;apply xk.mpr;refine⟨⟨hp,e,f⟩,?_⟩;by_contra g;rw[Mode.u,if_pos ⟨hp,g⟩] at h;exact FX _ h
lemma zi.pD(h:zi)(d:Mode){ε:R}(D:0<ε):∀ᶠ Y:R in atTop,∀x H:R,Y<=x->d.z5 x<=H->H<=x/2->∀s:Finset N,(∀n∈s,x-H<n/\(n:R)<=x)->∑n∈s,d.u Y n<=ε*H/log x^4:=by
 classical
 let e:=min 1 (ε/600000000000);have i:0<e:=by unfold e;positivity
 have E:16^4*e+16^4*(8388608+e)*e+20000*e<=ε:=by have b:e<=1:=jc ..;have c:e<=ε/600000000000:=kR ..;linarith only[D,c,oW b i.le]
 obtain⟨X,F⟩:=eventually_atTop.mp (h.pz d i);filter_upwards[ql i,n7 X,n7 (exp 2),tendsto_log_atTop.eventually_ge_atTop (10*log 2)] with Y p G m J x H o j q s f;have l:=(lM _).trans_le m;have g:=(one_lt_exp_iff.mpr (by norm_num:(0:R)<2)).trans_le (m.trans o)
 have u:=zero_lt_one.trans g;have W:=kI g;have v:=(d.zQ u).trans_le j
 have K (n:N) (a:n∈s):9/10*log x<=log n:=by
  have b:=l7 (by positivity:0<x/2) (by linarith[(f n a).1]:x/2<=n)
  rw[log_div u.ne' iC] at b;linarith only[b,J,l7 l o]
 have w:=F x (G.trans o)
 have L:x^d.zT<=x/1:=by rw[i7];exact kv g.le (by cases d<;>norm_num[Mode.zT])
 have y:=(w 1 H Y one_pos L j q).1;simp only[i7] at y;have M (k:N) (z:k∈xx d Y x):=(w k H Y (l.trans_le ((xw l).mp (mem_filter.mp z).1).1) (mem_filter.mp z).2 j q).2;let t:=s.filter fun n=>0<d.u Y n;let r:=t.filter fun n=>¬n.Prime
 have A (n:N) (a:n∈r):n∈s/\0<d.u Y n/\¬n.Prime:=by obtain⟨b,c⟩:=mem_filter.mp a;exact⟨(mem_filter.mp b).1,(mem_filter.mp b).2,c⟩
 have P:(∑n∈t with n.Prime,d.u Y n)<=16^4*e*H/log x^4:=by apply nc _ y;apply pC;intro n a;obtain⟨b,c⟩:=mem_filter.mp a;exact⟨(mem_filter.mp b).2,c,f n (mem_filter.mp b).1⟩
 have Q:(∑n∈r with ym d Y x n,d.u Y n)<=20000*e*H/log x^4:=by
  apply pv l p g j (by linarith)
  intro n a;obtain⟨b,c⟩:=mem_filter.mp a;have B:=f n (A n b).1;exact⟨B.1,B.2,c⟩
 have S:(∑n∈r with¬ym d Y x n,d.u Y n)<=16^4*(8388608+e)*H/log x^4*e:=by apply pB m g v i p M;intro n a;obtain⟨b,c⟩:=mem_filter.mp a;obtain⟨a,T,U⟩:=A n b;exact⟨T,U,(f n a).1,(f n a).2,K n a,c⟩
 have V:∑n∈s,d.u Y n=∑n∈t,d.u Y n:=(sum_filter_of_ne (fun n _ a=>(d.xY _ _).lt_of_ne (Ne.symm a))).symm;rw[V,<-jf _ Nat.Prime,<-jf r (ym d Y x)];apply nc (nT P (nT Q S));apply nc _ (ns (oW E v.le) (by positivity:0<=log x^4))
 exact ko (by ring)
end Gg
end
namespace Gg
open Real Filter MeasureTheory Set Finset
lemma uR{x y r:R}(a:0<x)(b:x/4<=y)(c:0<=r)(d:r<=1):y^(-r)<=4*x^(-r):=by
 apply nc (iU (by positivity) b (neg_nonpos.mpr c))
 rw[div_rpow a.le (by norm_num),iS (by norm_num:(0:R)<=4),div_inv_eq_mul,mul_comm]
 exact oW (kv (by norm_num) d) (by positivity)
lemma pE{p H a:R}{f:R->R}(i:0<H)(j:0<a)(k:oO f)(l:∀x,f x≠0->p-H<x/\x<=p/\|f x|<=a):oS f (Ioi 0)/\∫x in Ioi 0,f x<=H*a:=by
 let g:=(Set.Ioc (p-H) p).indicator (fun _=>a);have b:oQ g:=(Fv (C:=a) (s:=Set.Ioc (p-H) p) (by rw[G9];exact ENNReal.ofReal_ne_top)).integrable_indicator iH
 have c (x:R):0<=g x:=Set.indicator_nonneg (fun _ _=>j.le) _
 have h (x:R):‖f x‖<=g x:=by
  by_cases d:f x=0
  ·rw[d,lz];exact c _
  obtain⟨m,o,q⟩:=l x d;unfold g;rwa[Set.indicator_of_mem (show x∈Set.Ioc (p-H) p from⟨m,o⟩),nb]
 have e:=b.mono' k.aestronglyMeasurable (nt h);refine⟨e.integrableOn,?_⟩;apply nc (fm e.integrableOn b.integrableOn (fun x=>(mq _).trans (by simpa using h x)))
 apply nc (integral_mono_measure Measure.restrict_le_self (nt c) b);unfold g;rw[integral_indicator_const _ iH,volume_real_Ioc,sub_sub_cancel,m7 i.le,lX]
def Mode.yA(d:Mode):=1/(16*d.zI*d.yz)
lemma Mode.v8(d:Mode):0<d.yA:=lS one_pos (lY (lY (by norm_num) d.xq) d.xr)
namespace zj
variable {d:Mode} {Y:R} (A:zj d Y)
lemma pF(q:R){p:N}(f:Y<=(p:R))(b:log p^4<=d.yA*(p:R)^(d.β-d.σ)):oS (fun x:R=>A.zt q (.inl p) (.inr x)) (Ioi 0)/\∫x:R in Ioi 0,A.zt q (.inl p) (.inr x)<=zX p*(p:R)^(-d.σ)/4:=by
 have e:=(one_lt_two.trans_le A.base).trans_le f;have hp:=zero_lt_one.trans e;have v:=kI e;have g:=d.zQ hp;have w:=d.xr;have i:=d.xq;let a:=4*(p:R)^(-d.β)*(d.yz*log p/d.z5 p)
 have h (x:R) (j:A.zt q (.inl p) (.inr x)≠0):(p:R)-d.zI*d.z5 p<x/\x<=p/\|A.zt q (.inl p) (.inr x)|<=a:=by
  have c:A.D x p≠0:=fun b=>j (by simp[zt,b])
  have k:=A.yf.trans_le (A.loc c).1;obtain⟨l,m,o⟩:=A.w1 c;refine⟨l,m,?_⟩;rw[nk (A.uC _ _ _),zt,uA,w7,kH];change(if 0<x then x^(-d.β) else 0)*_<=_;rw[if_pos k];exact n3 (uR hp o d.wO.le (by linarith[d.xm])) (A.size c) (mi _) (by positivity)
 obtain⟨r,s⟩:=pE (lY i g) (show 0<a by unfold a;positivity) ((A.v6 _ _).comp Ff) h
 refine⟨r,s.trans ?_⟩;have t:(p:R)^(-d.σ)=(p:R)^(d.β-d.σ)*(p:R)^(-d.β):=by rw[<-i1 hp,show d.β-d.σ+-d.β=-d.σ by ring]
 have u:log p^4/d.yA<=(p:R)^(d.β-d.σ):=(div_le_iff₀' d.v8).mpr b;rw[t];apply nc _ (ns (oV (oW u (by positivity:0<=(p:R)^(-d.β))) (xU p)) (by norm_num:(0:R)<=4))
 unfold a zX Mode.yA;exact ko (by field_simp;ring)
lemma pG(q:R){p:N}(g:Y<=(p:R))(h:∀s:Finset N,(∀n∈s,(p:R)-d.zI*d.z5 p<n/\(n:R)<=p)->∑n∈s,d.u Y n<=d.yA*(d.zI*d.z5 p)/log p^4):oP (fun n:N=>A.zt q (.inl p) (.inl n))/\∑' n:N,A.zt q (.inl p) (.inl n)<=zX p*(p:R)^(-d.σ)/4:=by
 have e:=(one_lt_two.trans_le A.base).trans_le g;have hp:=zero_lt_one.trans e;have k:=kI e;have l:=d.zQ hp;have m:=d.xr;have o:=d.xq;let s:=(range p).filter fun n:N=>A.D n p≠0
 have f (n:N) (b:n∉s):A.zt q (.inl p) (.inl n)=0:=by
  have a:A.D n p=0:=by by_contra a;exact b (mem_filter.mpr ⟨mem_range.mpr (Nat.cast_lt.mp (A.loc a).2.2.2.1),a⟩)
  simp[zt,a]
 refine⟨i2 f,?_⟩;rw[G4 f];let c:=4*(p:R)^(-d.σ)*(d.yz*log p/d.z5 p)
 have i:∑n∈s,A.zt q (.inl p) (.inl n)<=(∑n∈s,d.u Y n)*c:=by rw[Gd];refine kh ?_;intro n b;have a:=(mem_filter.mp b).2;have r:=A.yf.trans_le (A.loc a).1;rw[zt,uA,w6,kH];change(d.u Y n*(n:R)^(-d.σ))*_<=_;rw[mul_assoc];apply oV _ (d.xY _ _);exact n3 (uR hp (A.w1 a).2.2 d.xV (by linarith[d.xW,d.xm])) (A.size a) (mi _) (by positivity)
 apply i.trans
 have j:=h s (fun n b=>
  ⟨(A.w1 (mem_filter.mp b).2).1,(A.w1 (mem_filter.mp b).2).2.1⟩)
 apply nc (oW j (show 0<=c by unfold c;positivity))
 unfold c Mode.yA zX;exact ko (by field_simp;ring)
lemma pH(q:R){p:N}(a:Y<=(p:R)/\p.Prime/\¬zl p)(b:log p^4<=d.yA*(p:R)^(d.β-d.σ))(c:∀s:Finset N,(∀n∈s,(p:R)-d.zI*d.z5 p<n/\(n:R)<=p)->∑n∈s,d.u Y n<=d.yA*(d.zI*d.z5 p)/log p^4):A.zM q (.inl p):=by obtain⟨e,g⟩:=A.pF q a.1 b;obtain⟨f,i⟩:=A.pG q a.1 c;have h:=w8 (A.v6 q (.inl p)) f e;refine⟨h,?_⟩;rw[v4 h];simp only[Mode.zb,Sum.elim_inl,if_pos a];linarith
lemma pI(q:R){p:N}(a:¬(Y<=(p:R)/\p.Prime/\¬zl p)):A.zM q (.inl p):=by
 have b (x:R):A.D x p=0:=by by_contra h;exact a (A.us h)
 have c:A.zt q (.inl p)=0:=by ext u;simp[zt,b]
 simp[zM,c,Mode.zb,a]
end zj
lemma zi.pJ(h:zi)(d:Mode):∀ᶠ Y:R in atTop,∀(A:zj d Y) (q:R) (p:N),A.zM q (.inl p):=by
 obtain⟨X,b⟩:=eventually_atTop.mp (xS 4 (sub_pos.mpr d.xW) d.v8);obtain⟨c,e⟩:=eventually_atTop.mp (d.ug (a:=d.zI) (by norm_num:(0:R)<1/2))
 filter_upwards[h.pD d d.v8,n7 X,n7 c] with Y f g i A q p;by_cases a:Y<=(p:R)/\p.Prime/\¬zl p
 ·apply A.pH q a (b p (g.trans a.1));have hp:=A.yf.trans_le a.1;apply f p _ a.1
  ·exact jI (d.zQ hp).le d.uq
  ·linarith only[e p (i.trans a.1)]
 ·exact A.pI q a
lemma zi.pK(h:zi)(d:Mode):∀ᶠ Y:R in atTop,∃(A:zj d Y) (q:R),0<q/\∀v,A.zM q v:=by
 filter_upwards[h.qC d,h.pJ d,n7 (exp 2)] with Y a b c;obtain⟨A⟩:=a;obtain⟨q,e,f⟩:=A.p8 c;refine⟨A,q,e,?_⟩;rintro(p|y)
 ·exact b A q p
 ·exact f y
end Gg
noncomputable section
open Real
open scoped ComplexConjugate
namespace Gg
variable {d:Mode} {Y:R} {v:N->R} {w:z2->R}
lemma Mode.uS(d:Mode){p:N}(hp:exp 1<=(p:R)):d.zx p<=log p^20:=by
 have a:=(kU ((lM 1).trans_le hp)).mpr hp;unfold zx;split
 ·split<;>first|exact nM|positivity
 ·exact(uK hp).trans (lQ a)
lemma zF.zx(a:zF d v)(b:zm (d.zb Y) w){p:N}(hp:p.Prime):|zy Y v w p|<=d.zx p*(p:R)^(-d.σ):=by
 apply(a.bound b hp).trans;unfold Mode.b;split
 ·exact ko (by ring)
 ·rw[zero_mul,FG];exact nl (d.yX p) (by positivity)
lemma zF.wg(a:zF d v)(b:zm (d.zb Y) w){p:N}(hp:p.Prime):|zy Y v w p|<=d.zx p:=(a.zx b hp).trans (iM (d.yX p) (iX (Nat.one_le_cast.mpr hp.one_le) (neg_nonpos.mpr d.xV)))
lemma zF.ramanujan(b:zF d v)(c:zm (d.zb Y) w):zK (zS (zy Y v w)):=by apply rM;intro ε e;filter_upwards[tendsto_natCast_atTop_atTop.eventually (n7 (exp 1)),tendsto_natCast_atTop_atTop.eventually (xS 20 e mf)] with p hp a h;rw[n5,nb];rw[one_mul] at a;exact(b.wg c h).trans ((d.uS hp).trans a)
lemma zF.yS(a:zF d v)(b:zm (d.zb Y) w)(c:exp 2<=Y):oP fun n:N=>‖zS (zy Y v w) n‖/(n:R):=by
 apply wQ.of_nonneg_of_le (fun n=>by positivity)
 intro n;rw[zS,rH];apply ns _ (n6 n);apply nc _ (d.wR c n);apply u1 (fun _=>oY _);intro p hp;rw[n5,nb];unfold Mode.b;split
 ·exact(a.wg b hp).trans (by linarith[d.yX p])
 next h=>simp[zy,h]
structure v9(d:Mode){q:R}(hq:0<q)(a:zh):Prop where
 member:xN a
 entire:yv a (xQ d.zw hq) 0 (continuation a d.k q)
 real:∀n,conj (a n)=a n
 linear:∀p:N,p.Prime->∀j:N,2<=j->a (p^j)=0
 yS:oP fun n:N=>‖a n‖/(n:R)
lemma zj.pL{q:R}(A:zj d Y)(g:exp 2<=Y)(j:∀p:N,Y<=(p:R)->log p^20<=(p:R)^((1:R)/4))(c:0<q)(k:∀u,A.zM q u)(a:zF d v)(b:zm (d.zb Y) w)(l:A.ya q (zZ Y v w)=w):v9 d c (zS (zy Y v w)):=by
 have e:=a.ramanujan b;have m:=A.po c k a b l e;have h (n:N):conj (zS (zy Y v w) n)=zS (zy Y v w) n:=by rw[uM,km]
 have i:=rT e h d.zw c m;refine⟨⟨wH _,e,?_,_,_,_,i⟩,i,h,fun _ hp _ o=>u0 _ hp o,a.yS b g⟩;apply rN (by norm_num:(1:R)/4<1/2)
 intro p hp;rw[n5,nb];by_cases f:Y<=(p:R)
 ·have r:=j p f;exact(a.wg b hp).trans ((d.uS ((Real.exp_le_exp.mpr (by norm_num:(1:R)<=2)).trans (g.trans f))).trans r)
 ·rw[zy,if_neg f,j8];positivity
lemma zi.pM(h:zi)(d:Mode):∀ᶠ Y:R in atTop,∃(q:R) (a:0<q),∀v:N->R,zF d v->∃w,zm (d.zb Y) w/\v9 d a (zS (zy Y v w)):=by
 obtain⟨X,f⟩:=eventually_atTop.mp (xS 20 (show(0:R)<1/4 by norm_num) mf)
 filter_upwards[h.pK d,n7 (exp 2),n7 X] with Y g i j;obtain⟨A,q,a,b⟩:=g;refine⟨q,a,?_⟩;intro v c;obtain⟨w,e,k⟩:=A.pg b c;refine⟨w,e,A.pL i ?_ a b c e k⟩;intro p hp;simpa only[one_mul] using f p (j.trans hp)
end Gg
end
namespace Gg
open Real Finset
open scoped Topology
lemma pN{f g:C->C}(a:oL C f)(b:oL C g){z:C}(c:f=ᶠ[𝓝 z] g):f=g:=AnalyticOnNhd.eq_of_eventuallyEq (fun z _=>a.analyticAt z) (fun z _=>b.analyticAt z) c
lemma pO{a:zh}(b:a.IsMultiplicative)(s:C){m n:N}(h:Nat.Coprime m n):oz a s (m*n)=oz a s m*oz a s n:=by
 simp only[gq (show a 0=0 by simp),b.map_mul_of_coprime h,jr,iR]
 ring
lemma pP{a:zh}(b:a.IsMultiplicative)(s:C):oz a s 1=1:=by simp[b.map_one]
lemma pQ{a:zh}(b:a.IsMultiplicative){s u:C}(f:iq a s u):HasProd (fun p:Nat.Primes=>∑' e:N,oz a s (p.val^e)) u:=by have c:oT (oz a s) u:=f;have d:=EulerProduct.eulerProduct_hasProd (pP b s) (pO b s) c.summable.norm (f4 a s);rw[c.tsum_eq] at d;exact d
end Gg
noncomputable section
open Real Filter Finset Metric
open scoped Topology
namespace Gg
def va(a:zh) (p:N) (z:C):=∑' j:N,a (p^j)*z^j
def uT(b:N->C) (z:C):=∑' j:N,b (j+1)*z^(j+1)
lemma pR(a:zh)(p:N)(s:C):va a p ((p:C)^(-s))=∑' j:N,oz a s (p^j):=by unfold va;apply kX;intro j;rw[gq (show a 0=0 by simp),ks,<-iW,Complex.cpow_nat_mul]
end Gg
end
namespace Gg
open Real Filter Metric
def uU(b:N->C) (z:C):=oq (uT b z)
structure wh(p:N)(θ vC:R)(b:N->C):Prop where
 prime:p.Prime
 exponent:θ<1/2
 positive:0<vC
 bound:∀j:N,0<j->‖b j‖<=vC*(p:R)^((j:R)*θ)
namespace wh
variable {p:N} {θ vC:R} {b:N->C} (h:wh p θ vC b)
include h
lemma pS(j:N)(z:C):‖b (j+1)*z^(j+1)‖<=vC*((p:R)^θ*‖z‖)^(j+1):=by have a:=h.bound _ (fA j);rw[mul_comm (↑(j+1:N):R),gO (n6 _),FK] at a;rw[nh,kl,lZ,<-mul_assoc];exact oW a (by positivity)
end wh
end Gg
noncomputable section
open Real
open scoped Topology
namespace Gg
lemma vb{p:N}(hp:p.Prime)(s:C):‖(p:C)^(-s)‖=(p:R)^(-s.re):=by rw[<-nG,na (Nat.cast_pos.mpr hp.pos),Fd]
lemma pT{p:N}(hp:p.Prime){s:C}(a:1<s.re):‖(p:C)^(-s)‖<(p:R)⁻¹:=by rw[vb hp,<-rpow_neg_one];exact gv (Nat.one_lt_cast.mpr hp.one_lt) (neg_lt_neg a)
lemma pU{a:zh}(k:zK a){c d:R}{b:N->N->C}(l:c<1/2)(m:0<d)(g:∀p:N,p.Prime->b p 1=a p/\∀j:N,0<j->‖b p j‖<=d*(p:R)^((j:R)*c)){s:C}(o:1<s.re):oP (yp b s):=by
 let q:=(2:R)^(c-s.re);have r:0<q:=l2 (by norm_num) _
 have i:c-s.re<0:=by linarith
 have t:q<1:=by simpa using gv (show(1:R)<2 by norm_num) i
 let first(p:Nat.Primes):=‖a p.val‖/(p.val:R)^s.re
 let e (p:Nat.Primes):=d*(p.val:R)^((c-s.re)*2);have u:oP first:=(k.yS o).comp_injective Subtype.val_injective
 have v:oP e:=((summable_nat_rpow.mpr (by linarith:(c-s.re)*2< -1)).comp_injective (Subtype.val_injective (p:=Nat.Prime))).mul_left d
 have w:oP (fun j:N=>if j=0 then(1:R) else 0):=(hasSum_single 0 (by intro j y;simp[y])).summable
 have z:oP (fun j:N=>q^(j-1)):=by rw[<-mg 1];simpa using summable_geometric_of_lt_one r.le t
 have A:=u.mul_of_nonneg w (fun _=>by unfold first;positivity) (fun _=>by split<;>simp)
 have B:=v.mul_of_nonneg z (fun _=>by unfold e;positivity) (fun _=>by positivity)
 apply(A.add B).of_norm_bounded;rintro⟨p,j⟩;have hp:Nat.Prime p.val:=p.property;have f:0<(p.val:R):=Nat.cast_pos.mpr hp.pos;cases j with
 |zero=>
  simp only[yp,Nat.zero_add,gt,↓reduceIte,mul_one,first,(g _ hp).1,nh,vb hp,iS f.le,<-div_eq_mul_inv]
  exact jv (by unfold e;positivity)
 |succ j=>
  have h:wh p.val c d (b p.val):=⟨hp,l,m,(g _ hp).2⟩;apply(h.pS (j+1) ((p.val:C)^(-s))).trans;have D:(p.val:R)^(c-s.re)<=q:=iU (by norm_num:(0:R)<2) (by exact_mod_cast hp.two_le) i.le
  simp only[hV,↓reduceIte,mul_zero,zero_add,gA,vb hp,<-i1 f,<-jQ,e,gO f.le (c-s.re) 2,rpow_two];rw[show j+1+1=2+j by omega,fF,<-mul_assoc]
  exact oV (oX (by positivity) D j) (by positivity)
lemma pV{b:N->N->C}{s:C}(h:oP (yp b s)):HasProd (fun p:Nat.Primes=>uU (b p.val) ((p.val:C)^(-s))) (oq (∑' i,yp b s i)):=by rw[h.tsum_prod];exact h.prod.hasSum.cexp
lemma xN.pW{a:zh}(c:xN a):vW a:=by
 classical
 obtain⟨j,k,f,g,hp⟩:=c.euler;choose! b d using hp;refine⟨j,k,b,f,g,fun p h=>(d p h).2.1,fun s e=>?_⟩;have i:=pU (a:=a) (b:=b) c.ramanujan f g (fun p h=>⟨(d p h).1,(d p h).2.1⟩) e;have m:oP (oz a s):=c.ramanujan.summable e;have o:=pQ c.mult (s:=s) m.hasSum;refine⟨i,o.unique ((pV i).congr_fun ?_)⟩;intro p;rw[<-pR];obtain⟨l,q,r⟩:=(d _ p.property).2.2 _ (pT p.property e);rw[va,uU,uT,q.tsum_eq,r.tsum_eq]
end Gg
end
namespace Gg
open Finset
open scoped Topology ComplexConjugate
def yK(f:C->C) (s:C):=conj (f (1-conj s))
lemma uV{f:C->C}(h:oL C f):oL C (yK f):=by
 let F:=fun z:C=>f (1-z);have b:oL C F:=h.comp ((i0 _).sub differentiable_id)
 have c:Tendsto (conj:C->C) (𝓝[≠] 0) (𝓝[≠] 0):=by simpa using Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin (x:=(0:C)) (s:={(0:C)}ᶜ) (t:={(0:C)}ᶜ) (by intro z d;simpa using d)
 intro z;have e:=((b (conj z)).hasDerivAt.tendsto_slope_zero.comp c);have g:=Complex.continuous_conj.continuousAt.tendsto.comp e;apply HasDerivAt.differentiableAt (f':=conj (oH F (conj z)));rw[hasDerivAt_iff_tendsto_slope_zero];simpa only[gW,lX,fI,map_inv₀,map_sub,map_add,fJ,yK,F] using g
def value(m:N) (g:C->C) (s:C):=g s/(s-1)^m
namespace zO
variable (A:zO)
def wi(s:C):=(A.Q:C)^(-s)*∏j,(Complex.Gamma (A.weight j*s+A.shift j))⁻¹
def yg(m:N) (s:C):=(s-1)^m*A.wi s
lemma pX:oL C A.wi:=by
 apply Differentiable.mul
 ·exact differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr A.hQ.ne'))
 ·apply Differentiable.fun_finsetProd;intro j _;exact Complex.differentiable_one_div_Gamma.comp (f:=fun s:C=>A.weight j*s+A.shift j) (by fun_prop)
lemma pY(m:N):oL C (A.yg m):=((differentiable_id.sub (i0 _)).pow _).mul A.pX
lemma uW(s:C):A.wi s=(A.zP s)⁻¹:=by rw[wi,zP,ja,mul_inv,Finset.prod_inv_distrib]
lemma pZ{s:C}(a:0<s.re):A.zP s≠0:=by apply je (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr A.hQ.ne')));apply prod_ne_zero_iff.mpr;intro j _;apply j0;rw[Complex.add_re,kG];exact add_pos_of_pos_of_nonneg (lY (A.hw j) a) (A.hs j)
lemma uX{s:C}(a:0<s.re)(h:s≠1)(m:N)(g:C->C):g s=A.zP s*value m g s*A.yg m s:=by rw[yg,value,uW];have b:=A.pZ a;have c:=sub_ne_zero.mpr h;field_simp
end zO
namespace yv
variable {a:zh} {A:zO} {m:N} {g:C->C} (h:yv a A m g)
include h in
lemma o0(s:C):g s*yK (A.yg m) s=A.root*yK g s*A.yg m s:=by
 suffices (fun z=>g z*yK (A.yg m) z)=(fun z=>A.root*yK g z*A.yg m z) from congrFun this s;have d:=A.pY m;apply pN (h.entire.mul (uV d)) (((i0 _).mul (uV h.entire)).mul d) (z:=1/2)
 filter_upwards[(h7 (nw (y:=(0:R))) l5).mem_nhds
  (show(1/2:C)∈{z|0<z.re} by norm_num),
  (h7 l5 (nw (y:=(1:R)))).mem_nhds (show(1/2:C)∈{z|z.re<1} by norm_num)] with z a b
 change 0<z.re at a;change z.re<1 at b;have e:0<(1-conj z).re:=by simp;linarith
 have f:z≠1:=by intro i;simp[i] at b
 have j:1-conj z≠1:=by simp;intro c;simp[c] at a
 have c:A.zP z*value m g z=A.root*conj (A.zP (1-conj z)*value m g (1-conj z)):=h.equation z a b;change g z*conj (A.yg m (1-conj z))=A.root*conj (g (1-conj z))*A.yg m z;rw[A.uX a f m g,A.uX e j m g,c,fI _ (_*_) (A.yg _ _)];ring
end yv
end Gg
noncomputable section
open Real Finset
namespace Gg
def yL(a:R->R):Prop:=∃vC:R,0<vC/\∀ᶠ x:R in atTop,∀y:R,x<=y->y<=2*x->a x<=a y/\a y<=a x+vC
lemma o1{a b:R}(g:0<=a)(h:0<=b):yL (fun x=>a*log x+b*log (log x)):=by
 have o:=kI hO;refine⟨(a+b)*log 2+1,by positivity,?_⟩
 filter_upwards[n7 2] with x l y d i;have c:0<x:=by linarith
 have e:0<log x:=kI (by linarith)
 have f:=l7 c d;have m:=l7 e f;have j:=l7 (c.trans_le d) i;have k:=l7 (e.trans_le f) (xR l i (c.trans_le d));rw[log_mul iC c.ne'] at j;rw[log_mul iC e.ne'] at k;exact⟨nT (oV f g) (oV m h),by linarith only[oV j g,oV k h]⟩
lemma o2:yL (fun x=>log (log x)):=by simpa using o1 (a:=0) (b:=1) nM mD
def zp(j:N):=y6 (2^j) (2^(j+1))
def yM(p:N):=Nat.log 2 (p-1)
lemma o3{j p:N}(hp:zl p):p∈zp j<->2^j<p/\p<=2^(j+1):=by rw[zp,xk,and_iff_left hp,and_iff_right (q5 hp)];norm_cast
lemma o4{j p:N}(hp:p∈zp j):yM p=j:=by obtain⟨a,b⟩:=(o3 (xk.mp hp).2).mp hp;exact g1 (by omega) (by omega)
lemma uY{p:N}(hp:1<p):(2:R)^yM p<p/\(p:R)<=2^(yM p+1):=by
 have h:=j4 2 (show p-1≠0 by omega)
 have a:=kY (by decide:1<2) (p-1)
 unfold yM;norm_cast;omega
lemma vc:Tendsto (fun p:N=>(2:R)^yM p) atTop atTop:=by
 refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num:(0:R)<1/2))
 filter_upwards[mH 1] with p hp;have h:=(uY hp).2;rw[pow_succ] at h;linarith
def y0(a:R->R) (p:N):=
 let j:=yM p
 √((p:R)*(a (2^(j+1))-a (2^j))/(zp j).card)
def y5(a:R->R) (x:R):=∑p∈zv x,if zl p then(y0 a p)^2/p else 0
lemma uZ(a:R->R):Monotone (y5 a):=by intro x y h;apply jb (u3 h);intro p _ _;split<;>positivity
lemma zi.t0(h:zi):∀ᶠ x:R in atTop,x/(2^43*log x^38)<=((y6 x (x*2)).card:R):=by
 filter_upwards[h.wL,n7 1] with x a b;have c:=(a (x*2) (by linarith[kv b (yU.le)]) (by linarith)).1
 rwa[show x*2-x=x by ring] at c
lemma zi.o5(h:zi){a:R->R}(d:yL a):∀ᶠ j:N in atTop,y5 a (2^(j+1))-y5 a (2^j)=a (2^(j+1))-a (2^j):=by
 obtain⟨_,_,e⟩:=d;filter_upwards[xL.eventually h.t0,xL.eventually e,xL.eventually (mH 1)] with j f g i;have b:(2:R)^j<=2^(j+1):=me Fw (jT _);have k:=(g _ b (by rw[pow_succ,mul_comm])).1
 have c:0<((zp j).card:R):=by rw[zp,pow_succ];have m:=kI i;exact oZ (by positivity) f
 unfold y5;rw[<-wJ _ b,<-sum_filter];change(∑p∈zp j,y0 a p^2/p)=_
 calc
  _=∑_p∈zp j,(a (2^(j+1))-a (2^j))/(zp j).card:=by
   refine kN rfl ?_;intro p hp;have l:(0:R)<p:=by exact_mod_cast (xk.mp hp).1.1.pos
   unfold y0;rw[o4 hp];dsimp;rw[Real.sq_sqrt (by exact mZ (nl l.le (sub_nonneg.mpr k)) c.le)]
   field_simp
  _=_:=by rw[ia,mm,lb _ c.ne']
lemma zi.o6(h:zi){a:R->R}(g:yL a):∃B:R,∀ᶠ x:R in atTop,|y5 a x-a x|<=B:=by
 obtain⟨c,m⟩:=eventually_atTop.mp (h.o5 g);obtain⟨o,_,p⟩:=g;obtain⟨M,f⟩:=eventually_atTop.mp (xL.eventually p);let E:=y5 a (2^c)-a (2^c)
 have k (j:N) (b:c<=j):y5 a (2^j)-a (2^j)=E:=by
  induction j,b using Nat.le_induction with
  |base=>rfl
  |succ i q ih=>linarith[m i q]
 refine⟨|E|+o,?_⟩;filter_upwards[n7 ((2:R)^(max c M)),n7 1] with x r s;obtain⟨j,b,d⟩:=exists_nat_pow_near s hO
 have e:max c M<=j:=by by_contra! t;exact d.not_ge ((me Fw t).trans r)
 obtain⟨l,e⟩:=max_le_iff.mp e;have u:=(f j e x b (by rw[mul_comm];simpa[pow_succ] using d.le)).1
 have v:=(f j e _ (b.trans d.le) (by rw[pow_succ,mul_comm])).2
 have w:=(f j e x b (by rw[mul_comm];simpa[pow_succ] using d.le)).2
 rw[F6];constructor<;>linarith[k j l,k (j+1) (Nat.le_succ_of_le l),uZ a b,uZ a d.le,fC E,mq E]
lemma zi.o7(h:zi){b:R->R}(g:yL b)(t:R):∀ᶠ p:N in atTop,|t*y0 b p|<=log p^20:=by
 obtain⟨a,i,j⟩:=g;let K:=√(a*2^44);filter_upwards[vc.eventually h.t0,vc.eventually j,vc.eventually (mH 1),mH 1,(tendsto_log_atTop.comp mO).eventually_ge_atTop (|t| *K)] with p c k l hp m;let x:=(2:R)^yM p;have o:0<x:=by unfold x;positivity
 have d:0<log x:=kI l;obtain⟨q,e⟩:=uY hp;rw[pow_succ] at e;have f:=l7 o q.le;have r:=(k (x*2) (by change x<=x*2;linarith) (by change x*2<=2*x;linarith)).2
 have s:0<((y6 x (x*2)).card:R):=oZ (by change 0<x/(2^43*log x^38);positivity) c
 have u:y0 b p<=K*log x^19:=by
  unfold y0 zp;dsimp only;rw[pow_succ,Real.sqrt_le_iff];constructor
  ·unfold K;positivity
  have v:K^2=a*2^44:=Real.sq_sqrt (by positivity)
  rw[lZ,v,nR s]
  calc
   _<=(p:R)*a:=oV (by linarith only[r]) (by positivity)
   _<=(x*2)*a:=oW e i.le
   _=a*2^44*(log x^19)^2*(x/(2^43*log x^38)):=by field_simp
   _<=_:=oV c (by positivity)
 have w:0<=y0 b p:=Real.sqrt_nonneg _;rw[jl,nk w,gw]
 calc
  _<=|t| *(K*log x^19):=oV u (mi _)
  _=|t| *K*log x^19:=by ring
  _<=_:=n3 m (oX d.le f _) (by positivity) (d.le.trans f)
def wj(b:R->R)(t:R)(a:zh):Prop:=∀ᶠ p:N in atTop,p.Prime->(zl p->a p=↑(t*y0 b p))/\(¬zl p->‖a p‖<=zX p)
def t1(a b:zh)(t:R)(c:R->R):Prop:=∃vC:R,∀ᶠ x:R in atTop,‖xM a b x-↑(t*c x)‖<=vC
open scoped ComplexConjugate in
lemma wj.o8{c:R->R}{t v:R}{a b:zh}(g:wj c t a)(i:wj c v b)(h:zi)(j:yL c):t1 a b (t*v) c:=by
 let δ (p:N):=if p.Prime then(a p*conj (b p)/(p:C)-↑(t*v*(if zl p then y0 c p^2/(p:R) else 0))) else 0
 have k:oP δ:=by
  apply Summable.of_norm_bounded_eventually_nat q7;filter_upwards[g,i] with p hp f;unfold δ;split
  next e=>
   by_cases d:zl p
   ·rw[if_pos d,(hp e).1 d,(f e).1 d,km];push_cast;rw[show(↑t*↑(y0 c p)*(↑v*↑(y0 c p))/(p:C)-↑t*↑v*(↑(y0 c p)^2/(p:C)))=0 by ring,lz]
    positivity
   ·rw[if_neg d,mul_zero,kn,sub_zero,mW,nh,RCLike.norm_conj,g7,sq];exact ns (n3 ((hp e).2 d) ((f e).2 d) (oY _) (xU _)) (by positivity)
  next=>rw[lz];positivity
 obtain⟨B,l⟩:=h.o6 j;refine⟨(∑' p,‖δ p‖)+|t*v| *B,?_⟩;filter_upwards[l] with x m;apply(iE _ (↑(t*v*y5 c x):C) _).trans;apply nT
 ·have o:xM a b x-↑(t*v*y5 c x)=∑p∈zv x,δ p:=by
   rw[xM,y5,f9,gx,<-jA];exact kN rfl fun p hp=>(if_pos (yc.mp hp).1).symm
  rw[o];exact(kw _ _).trans (k.norm.sum_le_tsum _ fun _ _=>oY _)
 ·rw[<-Fx,<-kq,n5,nb,jl];exact oV m (mi _)
end Gg
end
namespace Gg
open Real Finset
def xy(a:R->R) (t:R) (p:N):=if|t*y0 a p|<=log p^20 then t*y0 a p else 0
lemma t2(a:R->R)(t:R):zF .large (xy a t):=by
 intro p hp;simp only[Mode.zx,hp,↓reduceIte,Mode.σ,neg_zero,rpow_zero,mul_one,xy];split
 ·assumption
 ·rw[j8];positivity
lemma zi.o9(h:zi){b:R->R}(e:yL b):∃(q:R) (c:0<q) (a:R->zh),(∀t,v9 .large c (a t))/\(∀t v:R,t1 (a t) (a v) (t*v) b):=by
 obtain⟨Y,q,c,i⟩:=(h.pM .large).exists;choose w j k using fun t=>i (xy b t) (t2 b t);let a:=fun t=>zS (zy Y (xy b t) (w t))
 have f (t:R):wj b t (a t):=by
  filter_upwards[tendsto_natCast_atTop_atTop.eventually (n7 Y),h.o7 e t] with p hp l g;unfold a zS;rw[yT _ g];refine⟨fun d=>by rw[zy,if_pos hp,if_pos d,xy,if_pos l],fun d=>?_⟩
  rw[n5,nb];simpa only[Mode.zx,if_neg d] using(t2 b t).wg (j t) g
 exact⟨q,c,a,k,fun t v=>(f t).o8 (f v) h e⟩
end Gg
noncomputable section
open OMA.S_wp_selberg_s_orthogonality_conjecture
open Finset
open scoped ComplexConjugate
namespace Gg
def yt(i:Nat.Primes × N):=i.1.val^(i.2+1)
lemma t3:Function.Injective yt:=by intro i j h;obtain⟨a,b⟩:=Nat.Prime.pow_inj i.1.property j.1.property h;exact Prod.ext (Subtype.ext a) b
lemma oa(i:Nat.Primes × N):2<=yt i:=i.1.property.two_le.trans (Nat.le_self_pow (hV _) _)
lemma ob{a:zh}{g:C->C}(l:vW a)(m:∀s:C,1<s.re->iq a s (g s)):eulerProduct g:=by
 classical
 obtain⟨o,p,b,q,r,u,v⟩:=l;let d (i:Nat.Primes × N):=b i.1.val (i.2+1);let B:=Function.extend yt d (fun _=>(0:C));have f (i):B (yt i)=d i:=t3.extend_apply d _ i;have e (n) (c:n∉Set.range yt):B n=0:=fL _ _ _ c;refine⟨B,p,o,r,q,?_,?_,?_⟩
 ·intro n _ c;apply e;rintro⟨i,rfl⟩;exact c ⟨_,_,i.1.property,fA i.2,rfl⟩
 ·intro n _;by_cases c:n∈Set.range yt
  ·obtain⟨i,rfl⟩:=c;rw[f,yt,ks,<-ni,<-nA (by positivity)]
   exact u _ i.1.property _ (fA _)
  ·rw[e _ c,lz];positivity
 intro s h;obtain⟨w,y⟩:=v s h;let t (n:N):=dirichletTerm B n s;have j (n) (c:n∉Set.range yt):t n=0:=by simp only[t,dirichletTerm,e n c,FG]
 have z:oT t (∑' i,yp b s i):=by refine(t3.hasSum_iff j).mp (w.hasSum.congr_fun ?_);intro i;simp only[gp,t,dirichletTerm,f,d,yp];rw[yt,ks,<-iW,div_eq_mul_inv,<-ja,<-Complex.cpow_mul_nat,Gp,mul_comm s]
 have A (n:N) (c:n∈range 2):t n=0:=by apply j;rintro⟨i,rfl⟩;exact(not_lt.mpr (oa i)) (mem_range.mp c)
 have k:oT (fun n=>t (n+2)) (∑' i,yp b s i):=by rw[ix 2,sum_eq_zero A,add_zero];exact z
 exact⟨k.summable.norm,by rw[<-(m s h).LSeries_eq,y,k.tsum_eq]⟩
lemma oc{g:C->C}(b:oL C g)(c:wE g):finiteOrderContinuation g:=by
 obtain⟨a,j,d,e⟩:=c;let T:=1+a*2^d;let B:=a*(1+T)^d;have k:1<=T:=by unfold T;exact jv (by positivity)
 have f:0<=B:=by
  have:0<T:=by linarith
  unfold B;positivity
 refine⟨0,g,oj B,((d+1:N):R),b,nf _,by positivity,fun _ _=>by simp,fun s=>?_⟩
 apply(e s).trans;rw[<-mA,Real.exp_le_exp,ni];by_cases h:‖s‖<=T
 ·apply le_add_of_le_of_nonneg _ (by positivity)
  unfold B;gcongr
 ·apply le_add_of_nonneg_of_le f;have i:=le_of_not_ge h
  calc
   _<=a*(2*‖s‖)^d:=by gcongr;linarith
   _=‖s‖^d*(a*2^d):=by rw[lZ];ring
   _<=‖s‖^d*‖s‖:=by gcongr;unfold T at i;linarith
   _=_:=(pow_succ _ _).symm
lemma od{a:zh}{A:zO}{g:C->C}(h:yv a A 0 g):functionalEquation g:=by
 refine⟨A.r,A.Q,A.weight,A.shift,A.root,A.hQ,fun j=>⟨A.hw j,A.hs j⟩,A.hr,fun s _ _ e f=>?_⟩;have c (z:C) (i:gammaRegular A.weight A.shift z):A.zP z≠0:=je (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr A.hQ.ne'))) (prod_ne_zero_iff.mpr fun j _=>Complex.Gamma_ne_zero (i j))
 have d (z):completed g A.Q A.weight A.shift z=A.zP z*g z:=by unfold completed zO.zP;ring
 rw[d,d];change A.zP s*g s=A.root*conj (A.zP (1-conj s)*g (1-conj s));have b:=h.o0 s;simp only[yK,zO.yg,g8,one_mul,zO.uW,map_inv₀] at b;have k:=c _ e;have l:conj (A.zP (1-conj s))≠0:=(map_ne_zero_iff _ (starRingEnd C).injective).mpr (c _ f);rw[fI];field_simp at b;linear_combination b
lemma oe{a:zh}{A:zO}{g:C->C}(b:xN a)(h:yv a A 0 g):∃F:SelbergSeries,F.coefficient=(a:N->C):=by
 have d (s:C) (c:1<s.re):iq a s (g s):=by simpa only[g8,i7] using h.series s c
 refine⟨⟨g,a,b.mult.map_one,?_,oc h.entire h.z9,?_,od h,ob b.pW d⟩,rfl⟩
 ·intro s c
  have f:oT (fun n:N=>oz a s (n+1)) (g s):=by rw[ix 1,sum_range_one,f4,add_zero];exact d s c
  have e:oT (fun n:N=>dirichletTerm a (n+1) s) (g s):=f.congr_fun fun n=>lK (hV _) _ _;exact⟨e,e.summable.norm⟩
 ·intro ε i;obtain⟨j,k⟩:=b.ramanujan ε i
  exact⟨max j 1,zero_lt_one.trans_le (mC _ _),fun n _=>
   (k n).trans (oW (lx _ _) (by positivity))⟩
end Gg
open Gg
lemma og(F:SelbergSeries)(B:R)(h:∀ᶠ x:N in atTop,‖primeCorrelation F F x-(1/2:C)*(oi (oi x):C)‖<=B):¬(type_of% @OMA.S_wp_selberg_s_orthogonality_conjecture.main):=by
 intro e;obtain⟨m,c,_,f⟩:=e.1 F;have d:Tendsto (fun x:N=>oi (oi x)) atTop atTop:=Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp mO);obtain⟨x,g,i,a,j⟩:= (h.and ((n7 2).and ((d.eventually (n7 0)).and (d.eventually (mH (2*(B+c))))))).exists;have k:=abs_le.mp ((nq _).trans g);have l:=abs_le.mp ((nq _).trans (f x i));norm_num[gM,Complex.mul_re] at k l;change 0<=oi (oi x) at a;change 2*(B+c)<oi (oi x) at j;by_cases o:m<=0
 ·have b:(m:R)<=0:=by exact_mod_cast o
  linarith[k7 b a]
 ·have p:(1:Z)<=m:=by omega
  have b:(1:R)<=m:=by exact_mod_cast p
  linarith[oW b a]
lemma oh(h:zi):¬(type_of% @OMA.S_wp_selberg_s_orthogonality_conjecture.main):=by
 obtain⟨q,j,a,b,c⟩:=h.o9 o2;let t:=Real.sqrt (1/2);have d:t*t=1/2:=Real.mul_self_sqrt (by norm_num)
 obtain⟨F,e⟩:=oe (b t).member (b t).entire;obtain⟨B,f⟩:=c t t;apply og F B;have g:Tendsto (fun n:N=>(n:R)) atTop atTop:=mO;filter_upwards[g.eventually f] with n i
 have hp:zv n=(ov (n+1)).filter Nat.Prime:=by ext p;rw[yc,jM,l4,Nat.cast_le,G7,and_comm]
 rw[primeCorrelation,e];simpa only[xM,hp,d,Complex.star_def,k5,iu,jh,Complex.ofReal_ofNat] using i
end
theorem OMA.disproof:¬(type_of% @OMA.S_wp_selberg_s_orthogonality_conjecture.main):=oh Gg.rW
end
