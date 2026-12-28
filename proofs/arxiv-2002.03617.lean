import OMAStatements.S_arxiv_2002_03617
open ChartedSpace renaming locallyCompactSpace->iC,locallyConnectedSpace->iD
open Complex renaming norm_deriv_le_of_forall_mem_sphere_norm_le->iE,norm_real->iF,continuous_conj->iG,ofReal_ne_zero->iH,I->iI,volume_closedBall->iJ,real_smul->iK,normSq_eq_norm_sq->iL,conjCLE->iM,conj_ofReal->iN,ofRealCLM->iO,ofRealCLM_apply->iP,mul_conj'->iQ,conj_conj->iR,ofReal_re->iS,ofReal_zero->iT,ofReal_one->iU,reCLM->iV,continuous_ofReal->iW,re_add_im->jA,I_mul_I->jB,ext->jC,I_sq->jD,norm_I->jE,mul_conj->jF,add_re->jG,re_ofReal_mul->jH,continuous_re->jI,ofReal_mul->jJ,re_mul_ofReal->jK,sub_re->jL,measurable_re->jM,ofReal_inv->jN,measurable_ofReal->jO
open ContinuousAt renaming comp->jP,continuousWithinAt->jQ,clm_comp->jR
open ContinuousLinearMap renaming restrictScalars->jS,proj->jT,opNorm_le_bound->jU,id->jV,isOpen_injective->jW,id_apply->jX,smulRightL->jY,ext->jZ,continuous->kA,inr->kB,continuous_det->kC,det->kD,map_zero->kE,coe_toContinuousLinearEquivOfDetNeZero->kF,comp_apply->kG,apply->kH,mul->kI,integral_apply->kJ,coe_restrictScalars'->kK,pi->kL,lsmul->kM,adjoint->kN,adjoint_inner_left->kO,adjoint_inner_right->kP
open ContinuousOn renaming aemeasurable->kQ,isOpen_inter_preimage->kR,mul->kS,integrableOn_compact->kT,measurable_piecewise->kU
open DifferentiableAt renaming comp->kV,fun_sum->kW
open DifferentiableOn renaming diffContOnCl->kX,const_smul->kY,fun_sum->kZ,const_mul->lA
open ENNReal renaming ofReal->lB,ofReal_eq_zero->lC,ofReal_ne_top->lE,coe_toNNReal->lF,div_ne_top->lG,le_div_iff_mul_le->lH,smul_def->lJ,continuous_pow->lK,mul_ne_top->lL,coe_ne_top->lM,ofReal_natCast->lN,ofReal_mul->lO,ofReal_le_ofReal->lP,le_tsum->lQ,ofReal_pow->lR,tsum_le_tsum->lS,tsum_mul_right->lT,tsum_geometric->lU,mul_lt_top->lV,inv_lt_top->lW,coe_pow->lX,rpow_natCast->lY,coe_mul->lZ,inv_mul_cancel->mA,inv_ne_top->mC,ofReal_lt_top->mG,ofReal_coe_nnreal->mH,ofReal_le_ofReal_iff->mI,tsum_eq_iSup_sum->mK,ofReal_sum_of_nonneg->mL,sum_le_tsum->mM,ofReal_one->mN,ofReal_pos->mO,tsum_mul_left->mP,ne_top_of_tsum_ne_top->mR,toReal_nonneg->mS,summable_toReal->mU,toReal_mul->mV,toReal_ofReal->mX,mul_div_cancel->mY,div_le_div_left->mZ,one_le_ofReal->nA,coe_add->nB,coe_one->nC,pow_ne_top->nE,ofReal_toReal->nF,add_lt_top->nG,ofReal_inv_of_pos->nH,mul_inv->nI,mul_inv_cancel->nJ,coe_lt_top->nK,sum_lt_top->nL,pow_lt_top->nM,lt_add_right->nN,ofReal_tsum_of_nonneg->nO,ofReal_add->nP,tsum_toReal_eq->nQ,toReal_mono->nR,inv_pow->nS,mul_div_mul_left->nT,add_ne_top->nU,one_ne_top->nV,sum_ne_top->nW,inv_ne_zero->nX,inv_le_inv->nY,one_lt_top->nZ,tsum_comp_le_tsum_of_injective->oA,coe_le_coe->oB,summable->oC,tsum_add->oD,div_ne_zero->oE,tendsto_toReal->oF,zero_ne_top->oG,toReal_zero->oH,toReal_pow->oI,mul_div_cancel_right->oJ,tendsto_ofReal->oK,rpow_ofNat->oL,lintegral_mul_le_Lp_mul_Lq->oM,rpow_mul->oN,pow_lt_top_iff->oO,toReal_pos->oP,continuous_ofReal->oQ,tendsto_atTop_zero_of_tsum_ne_top->oR,ofReal_le_one->oS
open Filter.Eventually renaming of_forall->oT
open Finset renaming sum_const->oU,single_le_sum->oV,mem_univ->oX,sum_eq_single->oY,induction_on->oZ,sum_eq_zero->pA,sum_insert->pB,sum_sub_distrib->pC,sum_const_zero->pE,sum_congr->pF,sum_le_sum->pG,sum_nonneg->pH,sum_mul_sq_le_sq_mul_sq->pI,univ->pJ,range->pK,sum_range->pL,card_univ->pM,sum_range_succ->pN,mul_sum->pO,sum_mul->pP,sum_apply->pQ,mem_range->pR,sum_mul_sum->pS,sum_comm->pT,sum_add_distrib->pU,sum_div->pV,mem_insert_self->pW,mem_insert->pX,mem_insert_of_mem->pY,measurable_fun_sum->pZ,sum_neg_distrib->qA,univ_unique->qB,sum_singleton->qC
open Function renaming uncurry->qD,Injective->qE,injective_id->qF,comp_apply->qG,update_of_ne->qH,comp->qI,comp_def->qJ,support->qK
open InnerProductSpace renaming gramSchmidtNormed->qL,gramSchmidt_orthogonal->qM,gramSchmidtNormed_unit_length'->qN,span_gramSchmidtNormed_range->qO,span_gramSchmidt->qP,toDual->qQ,toDual_symm_apply->qR
open LinearMap renaming ext->qS,zero_apply->qT,range->qU,proj->qV,pi_apply_eq_sum_univ->qW,det_restrictScalars->qX,det_id->qY,det_comp->qZ,det->rA,det_toMatrix'->rB,toMatrix'_apply->rC,bot_lt_ker_of_det_eq_zero->rD,ker->rE,mem_ker->rF,mem_range_self->rG,comp_apply->rH,mkContinuous_norm_le->rI,ker_eq_bot'->rJ,exists_antilipschitzWith->rK,fst->rL
open MDifferentiable renaming comp->rM,comp_mdifferentiableOn->rN,continuous->rO,const_smul->rP,add->rQ,sub->rR,pow->rS,mdifferentiableOn->rT
open MDifferentiableAt renaming comp->rU,mdifferentiableWithinAt->rV
open Measurable renaming ennreal_tsum->rW,tsum->rX,lintegral_prod_right'->rY,aemeasurable->rZ
open MeasureTheory.Measure renaming prod_restrict->sB,measure_pos_of_mem_nhds->sC,map_right_mul_eq_modularCharacterFun_smul->sF,modularCharacterFun->sG,map->sH,map_apply->sJ,restrict_le_self->sK,restrict_univ->sL,haar->sM,eqOn_open_of_ae_eq->sO,restrict_apply->sP
open Metric renaming closedBall->sQ,ball->sR,nhds_basis_closedBall->sS,isOpen_ball->sT,mem_ball_self->sU,mem_nhds_iff->sV,ball_mem_nhds->sW,sphere_subset_closedBall->sX,ball_subset_closedBall->sY,mem_closedBall->sZ,mem_ball->tA,closedBall_subset_closedBall->tB,isClosed_closedBall->tC,mem_closedBall_self->tD,sphere->tE,nhds_basis_ball->tF,ball_subset_ball->tG,cthickening->tH,mem_cthickening_of_dist_le->tI,cthickening_mono->tJ
open NNReal renaming coe_nonneg->tK,pi->tL,coe_le_coe->tM,sqrt->tN
open Nat renaming le_succ->tO,find->tP,find_spec->tQ,le_add_right->tR,le_add_left->tS,zero_le->tT,unpair->tU,cast_nonneg->tV
open Or renaming inl->tW,inr->tX
open Pi renaming single->tY,mul_apply->tZ,add_apply->uA,smul_apply->uB,sub_apply->uC,zero_apply->uD,single_smul->uE,single_eq_of_ne->uF,single_eq_same->uG
open QuotientGroup renaming mk->uH,eq->uI,out_eq'->uJ
open Real renaming pi->uK,circleAverage_def->uM,two_pi_pos->uN,toNNReal->uO,norm_eq_abs->uP,sqrt_nonneg->uQ,sq_sqrt->uR,le_coe_toNNReal->uS,sqrt->uT,sqrt_mul->uU,sqrt_le_sqrt->uV,sqrt_sq->uW,continuous_sqrt->uX,sqrt_zero->uY,norm_of_nonneg->uZ,exp->vA,log->vB,hasDerivAt_log->vC,contDiff_exp->vD,smoothTransition->vE,le_sqrt_of_sq_le->vF,exp_add->vG,continuous_exp->vI,exp_pos->vJ,exp_nat_mul->vK,hasDerivAt_exp->vL,exp_le_exp->vM,exp_log->vN,exp_neg->vO
open Set renaming mul_mem_mul->vP,inv_mem_inv->vQ,mem_mul->vR,pow_subset_pow_right->vS,piecewise_eq_of_mem->vT
open Subgroup renaming closure->vU,mem_top->vV,closure_induction->vW,connectedComponentOfOne->vX
open Submodule renaming mem_top->vY,span->vZ,subset_span->wA,coe_norm->wB,ne_bot_iff->wC,sum_mem->wD,smul_mem->wE,coe_sum->wF,coe_smul->wG,coe_add->wH,mem_orthogonal->wI,span_induction->wJ
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal Pointwise ComplexConjugate
namespace OMA.S_arxiv_2002_03617
alias wK:=closure_ball
alias wL:=one_ne_zero
alias wM:=mul_inv_cancel₀
alias wN:=enorm_integral_le_lintegral_enorm
alias wO:=volume_preserving_pi
alias wP:=mem_preimage
alias wQ:=norm_smul
alias wR:=add_sub_cancel_left
alias wS:=mul_le_mul_of_nonneg_right
alias wT:=norm_nonneg
alias wU:=differentiable_id
alias wV:=measurableSet_closedBall
alias wW:=measurableSet_Ioc
alias wX:=continuous_const
alias wY:=continuous_circleMap
alias wZ:=continuous_snd
alias xA:=continuous_fst
alias xB:=continuous_enorm
alias xC:=setLIntegral_const
alias xD:=setLIntegral_mono'
alias xE:=lintegral_congr
alias xF:=sub_zero
alias xG:=smul_eq_mul
alias xH:=measure_mono
alias xI:=lintegral_indicator
alias xJ:=lintegral_mono
alias xK:=indicator_of_mem
alias xL:=indicator_of_notMem
alias xM:=lintegral_map
alias xN:=lintegral_smul_measure
alias xO:=mul_le_mul_left
alias xP:=contMDiff_mul_left
alias xQ:=mdifferentiableOn_iff_differentiableOn
alias xR:=local_compact_nhds
alias xS:=mem_chart_source
alias xT:=isCompact_closedBall
alias xU:=half_pos
alias xV:=lintegral_mono_set
alias xX:=mem_image_of_mem
alias xY:=mul_ne_zero
alias xZ:=mem_nhdsWithin_of_mem_nhds
alias yA:=mem_of_mem_nhds
alias yB:=mem_interior_iff_mem_nhds
alias yC:=mem_iUnion₂
alias yD:=nsmul_eq_mul
alias yE:=pow_zero
alias yF:=isCompact_singleton
alias yG:=pow_succ
alias yH:=pow_le_pow_right₀
alias yI:=one_le_pow₀
alias yJ:=isOpen_interior
alias yK:=continuous_const_mul
alias yL:=inv_mul_cancel
alias yM:=interior_subset
alias yN:=mul_inv_cancel_left
alias yO:=pow_unbounded_of_one_lt
alias yP:=lt_of_le_of_lt
alias yQ:=zero_le_one
alias yR:=mul_le_mul
alias yS:=mul_nonneg
alias yT:=inv_mul_le_iff₀
alias yU:=le_trans
alias yV:=le_of_eq
alias yW:=lintegral_tsum
alias yX:=measurable_const
alias yY:=one_le_mul_of_one_le_of_one_le
alias yZ:=mul_le_mul_of_nonneg_left
alias zA:=le_mul_of_one_le_left
alias zB:=mem_univ
alias zC:=norm_add_le
alias zE:=norm_mul
alias zF:=contDiffAt_const
alias zG:=differentiableAt_const
alias zH:=continuousAt_const
alias zI:=zero_add
alias zJ:=inter_mem
alias zK:=convex_ball
alias zL:=fderiv_fun_add
alias zM:=lt_top_iff_ne_top
alias zN:=map_zero
alias zO:=min_le_left
alias zP:=min_le_right
alias zQ:=dist_eq_norm
alias zR:=le_div_iff₀
alias zS:=hasDerivAt_id
alias zU:=norm_zero
alias zV:=add_zero
alias zX:=zero_smul
alias zY:=mdifferentiable_chart
alias zZ:=fderiv_pi
alias aA0:=differentiableOn_pi
alias aA1:=closure_minimal
alias aA2:=isClosed_closure
alias aA3:=inner_smul_left
alias aA4:=inner_smul_right
alias aA5:=mul_zero
alias aA6:=inner_sum
alias aA7:=inner_self_eq_norm_sq_to_K
alias aA8:=sq_nonneg
alias aA9:=map_smul
alias aB0:=pow_le_pow_left₀
alias aB1:=mul_div_assoc
alias aB2:=div_lt_iff₀
alias aB3:=lt_of_pow_lt_pow_left₀
alias aB4:=eLpNorm_nnreal_pow_eq_lintegral
alias aB5:=two_ne_zero
alias aB6:=ne_top_of_le_ne_top
alias aB7:=continuous_id
alias aB8:=mul_le_mul_right
alias aB9:=lintegral_const_mul'
alias aC0:=lintegral_withDensity_eq_lintegral_mul
alias aC1:=integral_congr_ae
alias aC2:=ae_of_all
alias aC3:=abs_nonneg
alias aC4:=mem_iUnion
alias aC5:=le_mul_of_one_le_right
alias aC6:=pow_nonneg
alias aC7:=zero_lt_one
alias aC8:=norm_inv
alias aC9:=norm_sum_le
alias aD0:=mul_le_mul'
alias aD1:=div_eq_mul_inv
alias aD2:=pow_ne_zero
alias aD3:=inv_nonneg
alias aD4:=pow_le_pow_iff_left₀
alias aD5:=le_self_add
alias aD6:=pow_le_pow_left'
alias aD7:=le_add_self
alias aD8:=univ_mem
alias aD9:=setLIntegral_lt_top_of_isCompact
alias aE0:=lintegral_add_compl
alias aE1:=div_le_iff₀
alias aE2:=subset_closure
alias aE3:=continuous_finsetSum
alias aE4:=enorm_lt_top
alias aE5:=isClosed_le
alias aE6:=closure_mono
alias aE7:=inter_subset_left
alias aE8:=le_of_lt
alias aE9:=inv_mul_cancel₀
alias aF0:=enorm_mul
alias aF1:=enorm_ne_top
alias aF2:=contMDiff_mul_right
alias aF3:=exists_isOpen_superset_and_isCompact_closure
alias aF4:=lintegral_add_left
alias aF5:=mul_le_of_le_one_left
alias aF6:=setLIntegral_le_lintegral
alias aF7:=tendsto_pow_atTop_nhds_zero_of_lt_one
alias aF8:=hasFDerivAt_integral_of_dominated_of_fderiv_le
alias aF9:=lintegral_mul_const
alias aG0:=measurable_fst
alias aG1:=lintegral_const_mul
alias aG2:=lintegral_mul_left_eq_self
alias aG3:=sub_self
alias aG4:=enorm_eq_nnnorm
alias aG5:=eventually_ge_atTop
alias aG6:=measurable_one
alias aG7:=lintegral_indicator_one
alias aG8:=measurable_snd
alias aG9:=zero_mul
alias aH0:=tendsto_const_nhds
alias aH1:=self_mem_nhdsWithin
alias aH2:=lintegral_congr_ae
alias aH3:=ae_restrict_of_ae
alias aH4:=measure_eq_zero_iff_ae_notMem
alias aH5:=circleMap_mem_sphere
alias aH6:=dist_triangle
alias aH7:=continuous_iff_continuousAt
alias aH8:=eventually_nhdsWithin_iff
alias aH9:=isOpen_compl_singleton
alias aI0:=setLIntegral_congr_fun_ae
alias aI1:=mul_eq_zero
alias aI2:=continuousOn_const
alias aI3:=measure_ball_lt_top
alias aI4:=ae_restrict_mem
alias aI5:=setLIntegral_congr_fun
alias aI6:=withDensity_absolutelyContinuous
alias aI7:=inv_mul_cancel_left
alias aI8:=mem_ofPred_eq
alias aI9:=exists_between
alias aJ0:=isCompact_empty
alias aJ1:=integral_const_mul
alias aJ2:=mem_connectedComponent
alias aJ3:=mem_nhds_iff
alias aJ4:=add_apply
alias aJ5:=smul_apply
alias aJ6:=integral_div
alias aJ7:=integral_sub
alias aJ8:=integral_add
alias aJ9:=fderiv_const_add
alias aK0:=eventually_all
alias aK1:=div_le_div_iff₀
alias aK2:=continuous_pi
alias aK3:=withDensity_apply
alias aK4:=inter_subset_right
alias aK5:=integrableOn_iff_integrable_of_support_subset
alias aK6:=setIntegral_eq_integral_of_forall_compl_eq_zero
alias aK7:=setIntegral_congr_fun
alias aK8:=tsupport_mul_subset_right
alias aK9:=integrable_finsetSum
alias aL0:=integral_finsetSum
alias aL1:=ofReal_integral_eq_lintegral_ofReal
alias aL2:=integral_ofReal
alias aL3:=lintegral_mono_ae
alias aL4:=integral_neg
alias aL5:=sub_sub_cancel
alias aL6:=contDiff_const
alias aL7:=norm_neg
alias aL8:=contDiff_id
alias aL9:=sub_eq_zero
alias aM0:=contDiffAt_infty
alias aM1:=measurable_of_restrict_of_restrict_compl
alias aM2:=continuousOn_iff_continuous_domRestrict
alias aM3:=differentiableAt_inv
alias aM4:=norm_div
alias aM5:=sub_nonneg
alias aM6:=frontier_subset_closure
alias aM7:=memℓp_gen
alias aM8:=union_subset
alias aM9:=empty_subset
alias aN0:=isCompact_iUnion
alias aN1:=iUnion_subset
alias aN2:=lintegral_add_left'
alias aN3:=lintegral_finsetSum'
alias aN4:=lintegral_liminf_le'
alias aN5:=integral_conj
alias aN6:=tendsto_lintegral_of_dominated_convergence'
alias aN7:=tendsto_integral_of_dominated_convergence
alias aN8:=mul_right_comm
alias aN9:=tendsto_one_div_add_atTop_nhds_zero_nat
alias aO0:=add_pos_of_pos_of_nonneg
alias aO1:=inner_zero_right
section
variable {G:Type*}[TopologicalSpace G][Group G]
def a0(n:ℕ)[ChartedSpace (V n) G](f:G->ℂ):Prop:=MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ) f
structure PW(G:Type*)[TopologicalSpace G][Group G][MeasurableSpace G]
 (μ:Measure G)where
 w:G->ℝ
 one_le:∀x,1<=w x
 mul_le:∀x y,w (x*y)<=w x*w y
 inv:∀x,w x⁻¹=w x
 meas:Measurable w
 locBound:∀x:G,∃U:Set G,IsOpen U/\x∈U/\∃C:ℝ,∀y∈U,w y<=C
 proper:∀R:ℝ,∃K:Set G,IsCompact K/\{x| w x<=R}⊆K
 dom:∀v:Weight G,∃(k:ℕ)(C:ℝ),∀x,v.val x<=C*w x^k
 integ:∃s:ℕ,∫⁻x,lB ((w x^s)⁻¹)∂μ<⊤
def a7(w:G->ℝ)(k:ℕ)(C:ℝ)(f:G->ℂ):Prop:=∀x,‖f x‖<=C*w x^k
noncomputable def Sq(a:ℕ->G->ℂ)(x:G):ENNReal:=∑'i,‖a i x‖ₑ^2
noncomputable def Th{J:ℕ}(t:Fin J->G->ℂ)(x:G):ENNReal:=1+∑j,‖t j x‖ₑ^2
def a8(s:G->ENNReal):Prop:=∀x:G,∃U:Set G,IsOpen U/\x∈U/\∃C:ℝ≥0,∀y∈U,s y<=C
def a9(n:ℕ)[ChartedSpace (V n) G]{J:ℕ}(t:Fin J->G->ℂ)(x:G):Prop:=∀v:TangentSpace 𝓘(ℂ,V n) x,(∀j,mfderiv 𝓘(ℂ,V n) 𝓘(ℂ) (t j) x v=0)->v=0
def b7(n:ℕ)[ChartedSpace (V n) G][MeasurableSpace G](μ:Measure G):Prop:=∀U∈𝓝 (1:G),∃W:Set G,W⊆U/\IsCompact W/\W∈𝓝 (1:G)/\∃c:ℝ≥0,∀f:G->ℂ,a0 n f->∀x:G,‖f x‖ₑ^2<=c*∫⁻y in(λz=>x*z) '' W,‖f y‖ₑ^2∂μ
def b8(n:ℕ)(G:Type*)[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G](μ:Measure G):Prop:=∀(J:ℕ)(t:Fin J->G->ℂ),(∀j,a0 n (t j))->∀K O:Set G,IsCompact K->IsOpen O->K⊆O->IsCompact (closure O)->(∀x∈closure O\interior K,a9 n t x)->∃C:ℝ≥0,0<C/\∀a:ℕ->G->ℂ,(∀i,a0 n (a i))->a8 (Sq a)->∀(N:ℕ)(F:G->ℂ),a0 n F->∃h:G->ℂ,a0 n h/\
 (∫⁻x in K,‖h x-F x‖ₑ^2/(Sq a x^N*Th t x)∂μ)+(∫⁻x in Kᶜ,‖h x‖ₑ^2/(Sq a x^N*Th t x)∂μ)<=
 C*∫⁻x in O\K,‖F x‖ₑ^2/(Sq a x^N*Th t x)∂μ
def b9(n:ℕ)(G:Type*)[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G](μ:Measure G):Prop:=∀a:ℕ->G->ℂ,(∀i,a0 n (a i))->a8 (Sq a)->(∀x,Sq a x≠0)->∀(J:ℕ)(t:Fin J->G->ℂ),(∀j,a0 n (t j))->∀(N:ℕ)(F:G->ℂ),a0 n F->(∫⁻x,‖F x‖ₑ^2/(Sq a x^(n+2+N)*Th t x)∂μ)<⊤->∃f:ℕ->G->ℂ,(∀i,a0 n (f i))/\(∀x,HasSum (λi=>a i x*f i x) (F x))/\∑'i,∫⁻x,‖f i x‖ₑ^2/(Sq a x^(n+1+N)*Th t x)∂μ<=(1+n)*∫⁻x,‖F x‖ₑ^2/(Sq a x^(n+2+N)*Th t x)∂μ
structure c0(n:ℕ)(G:Type*)[TopologicalSpace G][Group G][ChartedSpace (V n) G] where
 g:Fin n->G->ℂ
 exp:∀j,expType (n:=n) (g j)
 zero:∀j,g j 1=0
 D:Set G
 isOpen:IsOpen D
 one_mem:(1:G)∈D
 compact:IsCompact (closure D)
 imm:∀x∈closure D,a9 n g x
 r:ℝ≥0
 r_pos:0< r
 front:∀x∈frontier D,(r:ENNReal)<=∑j,‖g j x‖ₑ^2
def c3(n:ℕ)[ChartedSpace (V n) G](w:G->ℝ):Prop:=∃(k:ℕ)(η:ℝ)(K:Set G),0<η/\IsCompact K/\∀y:G,(∀f:G->ℂ,a0 n f->a7 w k 1 f->‖f y-f 1‖<η)->y∈K
structure c5(n:ℕ)[ChartedSpace (V n) G](w:G->ℝ)(k₁:ℕ)where
 a:ℕ->G->ℂ
 hol:∀i,a0 n (a i)
 k:ℕ
 c:ℕ->ℝ
 c_nonneg:∀i,0<=c i
 c_sum:Summable (λi=>c i^2)
 bound:∀i,a7 w k (c i) (a i)
 proper:∀R:ℝ≥0,∃K:Set G,IsCompact K/\{x| Sq a x<=R}⊆K
 B:ℝ≥0
 dom:∀f:G->ℂ,a0 n f->a7 w k₁ 1 f->∀x,‖f x‖ₑ^2<=B*Sq a x
end
section
lemma c6{g:ℂ->ℂ}(hg:DifferentiableOn ℂ g (sQ 0 1)):lB (2*uK)*‖g 0‖ₑ<=∫⁻θ in Ioc 0 (2*uK),‖g (circleMap 0 1 θ)‖ₑ:=by
 have h1:DiffContOnCl ℂ g (sR 0 |1|):=by
  rw[abs_one];exact kX (by rwa[wK _ wL])
 have h2:=h1.circleAverage;rw[uM]at h2;have h3:(2*uK)•g 0=∫θ in Ioc 0 (2*uK),g (circleMap 0 1 θ):=by
  rw[←h2,smul_smul,wM uN.ne',one_smul,intervalIntegral.integral_of_le uN.le]
 calc
  _=‖(2*uK)•g 0‖ₑ:=by rw[enorm_smul,Real.enorm_of_nonneg uN.le]
  _<=_:=by rw[h3];exact wN _
lemma c7(n:ℕ)(θ r:ℝ)(h:V n->ENNReal):∫⁻z in sQ (0:V n) r,h (circleMap 0 1 θ•z)=∫⁻z in sQ (0:V n) r,h z:=by
 have hu:‖circleMap 0 1 θ‖=1:=by simp
 have hu0:circleMap 0 1 θ≠0:=norm_ne_zero_iff.1 (by rw[hu];exact wL);have h1:MeasurePreserving (λz:V n=>circleMap 0 1 θ•z) volume volume:=by
  have h2:MeasurePreserving (λz:ℂ=>circleMap 0 1 θ*z) volume volume:=by
   have h3:=(rotation (Circle.exp θ)).measurePreserving;have h4:(λz:ℂ=>circleMap 0 1 θ*z)=rotation (Circle.exp θ):=by
    funext z;simp[circleMap]
   rw[h4];exact h3
  exact wO (λ_:Fin n=>h2)
 have h5:=h1.setLIntegral_comp_preimage_emb (Homeomorph.smulOfNeZero (circleMap 0 1 θ) hu0).measurableEmbedding h (sQ (0:V n) r);have h6:(λz:V n=>circleMap 0 1 θ•z)⁻¹' sQ (0:V n) r=sQ (0:V n) r:=by
  ext z;rw[wP,mem_closedBall_zero_iff,mem_closedBall_zero_iff,wQ,hu,one_mul]
 rwa[h6]at h5
lemma c8{n:ℕ}{f:V n->ℂ}{p:V n}{r:ℝ}(hf:DifferentiableOn ℂ f (sQ p r)):volume (sQ (0:V n) r)*‖f p‖ₑ<=∫⁻y in sQ p r,‖f y‖ₑ:=by
 have hmaps:∀z∈sQ (0:V n) r,∀ζ:ℂ,‖ζ‖<=1->p+ζ•z∈sQ p r:=by
  intro z hz ζ hζ;rw[mem_closedBall_zero_iff]at hz;rw[mem_closedBall_iff_norm,wR,wQ]
  calc
   ‖ζ‖*‖z‖<=1*‖z‖:=wS hζ (wT _)
   _<= r:=by rwa[one_mul]
 have h1:∀z∈sQ (0:V n) r,lB (2*uK)*‖f p‖ₑ<=∫⁻θ in Ioc 0 (2*uK),‖f (p+circleMap 0 1 θ•z)‖ₑ:=by
  intro z hz;have hd:Differentiable ℂ (λζ:ℂ=>p+ζ•z):=(wU.smul_const z).const_add p;have h:=c6 (g:=λζ=>f (p+ζ•z)) (hf.comp hd.differentiableOn (λζ hζ=>hmaps z hz ζ (mem_closedBall_zero_iff.1 hζ)));simpa using h
 have hae:AEMeasurable (qD λ(z:V n)(θ:ℝ)=>
  ‖f (p+circleMap 0 1 θ•z)‖ₑ)
  ((volume.restrict (sQ (0:V n) r)).prod
    (volume.restrict (Ioc 0 (2*uK)))):=by
  rw[sB];refine kQ ?_ (wV.prod wW);have hc:Continuous (λq:V n×ℝ=>p+circleMap 0 1 q.2•q.1):=wX.add (((wY 0 1).comp wZ).smul xA);exact xB.comp_continuousOn (hf.continuousOn.comp hc.continuousOn (λq hq=>hmaps q.1 hq.1 _ (by simp)))
 have htr:∫⁻z in sQ (0:V n) r,‖f (p+z)‖ₑ=∫⁻y in sQ p r,‖f y‖ₑ:=by
  have h5:=(measurePreserving_add_left (volume:Measure (V n)) p).setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft p) (λy=>‖f y‖ₑ) (sQ p r);have h6:(λz:V n=>p+z)⁻¹' sQ p r=sQ (0:V n) r:=by
   ext z;rw[wP,mem_closedBall_iff_norm,wR,mem_closedBall_zero_iff]
  rwa[h6]at h5
 have h2:lB (2*uK)*(volume (sQ (0:V n) r)*‖f p‖ₑ)<=lB (2*uK)*∫⁻y in sQ p r,‖f y‖ₑ:=by
  calc
   _=∫⁻_ in sQ (0:V n) r,lB (2*uK)*‖f p‖ₑ:=by rw[xC];ring
   _<=∫⁻z in sQ (0:V n) r,∫⁻θ in Ioc 0 (2*uK),‖f (p+circleMap 0 1 θ•z)‖ₑ:=xD wV h1
   _=∫⁻θ in Ioc 0 (2*uK),∫⁻z in sQ (0:V n) r,‖f (p+circleMap 0 1 θ•z)‖ₑ:=lintegral_lintegral_swap hae
   _=∫⁻_ in Ioc 0 (2*uK),∫⁻y in sQ p r,‖f y‖ₑ:=by
    refine xE λθ=>?_;rw[c7 n θ r (λz=>‖f (p+z)‖ₑ),htr]
   _=_:=by rw[xC,Real.volume_Ioc,xF,mul_comm]
 have hpi:lB (2*uK)≠0:=by rw[Ne,lC,not_le];exact uN
 exact(ENNReal.mul_le_mul_iff_right hpi lE).1 h2
variable {G:Type*}[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G]{μ:Measure G}[μ.IsHaarMeasure]
lemma c9[LocallyCompactSpace G]{W Y:Set G}(hW:IsCompact W)(hW1:W∈𝓝 (1:G))
 (hY:IsCompact Y):∃M:ℝ≥0,∀y∈Y,∀q:G->ENNReal,Measurable q->∀Z:Set G,MeasurableSet Z->(∀z∈Z,z*y∈W)->∫⁻z in Z,q (z*y)∂μ<=M*∫⁻z in W,q z∂μ:=by
 have hW0:μ W≠0:=(sC μ hW1).ne';have hWt:μ W≠⊤:=hW.measure_lt_top.ne;have hYt:μ (W*Y⁻¹)≠⊤:=(hW.mul hY.inv).measure_lt_top.ne;refine⟨(μ (W*Y⁻¹)/μ W).toNNReal,λy hy q hq Z hZ hZW=>?_⟩;rw[lF (lG hYt hW0)];have hmap:=sF μ y;have h1:(sG y:ENNReal)<=μ (W*Y⁻¹)/μ W:=by
  rw[lH (tW hW0) (tW hWt)];have h2:(sH (·*y) μ) W=(sG y:ENNReal)*μ W:=by rw[hmap,Measure.smul_apply,lJ,xG]
  rw[←h2,sJ (measurable_mul_const y) hW.measurableSet];refine xH λz hz=>?_;have:=vP (show z*y∈W from hz) (vQ.2 hy);rwa[mul_inv_cancel_right]at this
 calc
  ∫⁻z in Z,q (z*y)∂μ=∫⁻z,Z.indicator (λz=>q (z*y)) z∂μ:=
   (xI hZ _).symm
  _<=∫⁻z,W.indicator q (z*y)∂μ:=by
   refine xJ λz=>?_;by_cases hz:z∈Z
   ·rw[xK hz,xK (hZW z hz)]
   ·rw[xL hz];exact bot_le
  _=∫⁻z,W.indicator q z∂(sH (·*y) μ):=(xM (hq.indicator hW.measurableSet) (measurable_mul_const y)).symm
  _=(sG y:ENNReal)*∫⁻z in W,q z∂μ:=by
   rw[hmap,xN,xI hW.measurableSet,lJ,xG]
  _<=_:=xO h1 _
variable {n:ℕ}[ChartedSpace (V n) G][LieGroup 𝓘(ℂ,V n) ω G]
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G] in
lemma d0{f:G->ℂ}(hf:a0 n f)(g:G):a0 n (λx=>f (g*x)):=by
 have hm:MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λx:G=>g*x):=(xP (I:=𝓘(ℂ,V n)) (n:=ω) (a:=g)).mdifferentiable (by simp);exact rM hf hm
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G] in
lemma d5{f:G->ℂ}(hf:a0 n f)(x:G):DifferentiableOn ℂ (λv=>f ((chartAt (V n) x).symm v)) (chartAt (V n) x).target:=by
 have:IsManifold 𝓘(ℂ,V n) 1 G:=IsManifold.of_le (n:=ω) le_top;rw[←xQ];exact rN hf (mdifferentiableOn_atlas_symm (I:=𝓘(ℂ,V n)) (chart_mem_atlas (V n) x))
theorem d6:b7 n μ:=by
 have:LocallyCompactSpace G:=iC (V n) G;intro U hU;obtain⟨W,hW,hWU,hWc⟩:=xR hU;obtain⟨V0,hV0o,hV01,hV0W⟩:=exists_open_nhds_one_mul_subset hW;obtain⟨e,he⟩:∃e:OpenPartialHomeomorph G (V n),e=chartAt (V n) (1:G):=⟨_,rfl⟩;have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have hT:e.target∩e.symm⁻¹' V0∈𝓝 (e 1):=by
  refine(e.isOpen_inter_preimage_symm hV0o).mem_nhds ⟨e.map_source h1s,?_⟩;rw[wP,e.left_inv h1s];exact hV01
 obtain⟨R,hR,hRT⟩:=sS.mem_iff.1 hT;have hYc:IsCompact (e.symm '' sQ (e 1) R):=
  (xT _ _).image_of_continuousOn (e.continuousOn_symm.mono λv hv=>(hRT hv).1);obtain⟨M,hM⟩:=c9 (μ:=μ) hWc hW hYc;obtain⟨Z,hZdef⟩:∃Z:Set G,Z=V0∩Inv.inv⁻¹' (e.source∩e⁻¹' sR (e 1) (R/2)):=⟨_,rfl⟩;have hZo:IsOpen Z:=by
  rw[hZdef];exact hV0o.inter ((e.isOpen_inter_preimage sT).preimage continuous_inv)
 have h1Z:(1:G)∈Z:=by
  rw[hZdef];refine⟨hV01,?_⟩;rw[wP,inv_one];exact⟨h1s,sU (xU hR)⟩
 have hZW:Z⊆W:=by
  intro z hz;rw[hZdef]at hz;have:=hV0W (vP hz.1 hV01);rwa[mul_one]at this
 have hZ0:μ Z≠0:=(hZo.measure_pos μ ⟨1,h1Z⟩).ne';have hZt:μ Z≠⊤:=((xH hZW).trans_lt hWc.measure_lt_top).ne;have hB0:volume (sQ (0:V n) (R/2))≠0:=(Metric.measure_closedBall_pos volume _ (xU hR)).ne';have hBt:volume (sQ (0:V n) (R/2))≠⊤:=(xT _ _).measure_lt_top.ne;have hB't:volume (sQ (e 1) R)≠⊤:=(xT _ _).measure_lt_top.ne;have key:∀F:G->ℂ,a0 n F->
  (μ Z*volume (sQ (0:V n) (R/2)))*‖F 1‖ₑ^2<=(volume (sQ (e 1) R)*M)*∫⁻y in W,‖F y‖ₑ^2∂μ:=by
  intro F hF;have hFc:Continuous F:=rO hF;have h2:∀z∈Z,volume (sQ (0:V n) (R/2))*‖F 1‖ₑ^2<=∫⁻v in sQ (e 1) R,‖F (z*e.symm v)‖ₑ^2:=by
   intro z hz;rw[hZdef]at hz;obtain⟨-,hz1,hz2⟩:=hz;have hsub:sQ (e z⁻¹) (R/2)⊆sQ (e 1) R:=by
    refine Metric.closedBall_subset_closedBall' ?_;have:dist (e z⁻¹) (e 1)<R/2:=hz2;linarith
   have hd:DifferentiableOn ℂ (λv=>F (z*e.symm v)^2) (sQ (e z⁻¹) (R/2)):=by
    have h3:=d5 (n:=n) (d0 (n:=n) hF z) 1;rw[←he]at h3;exact(h3.mono λv hv=>(hRT (hsub hv)).1).pow 2
   have h4:=c8 hd;simp only[e.left_inv hz1,mul_inv_cancel,enorm_pow]at h4;exact h4.trans (xV hsub)
  have hae:AEMeasurable (qD λ(z:G)(v:V n)=>‖F (z*e.symm v)‖ₑ^2) ((μ.restrict Z).prod (volume.restrict (sQ (e 1) R))):=by
   rw[sB];refine kQ ?_ (hZo.measurableSet.prod wV);have hc:ContinuousOn (λq:G×V n=>q.1*e.symm q.2) (Z×ˢ sQ (e 1) R):=continuousOn_fst.mul (e.continuousOn_symm.comp continuousOn_snd
    λq hq=>(hRT hq.2).1);exact(lK 2).comp_continuousOn (xB.comp_continuousOn (hFc.comp_continuousOn hc))
  calc
   _=∫⁻_ in Z,volume (sQ (0:V n) (R/2))*‖F 1‖ₑ^2∂μ:=by rw[xC];ring
   _<=∫⁻z in Z,(∫⁻v in sQ (e 1) R,‖F (z*e.symm v)‖ₑ^2)∂μ:=xD hZo.measurableSet h2
   _=∫⁻v in sQ (e 1) R,(∫⁻z in Z,‖F (z*e.symm v)‖ₑ^2∂μ):=lintegral_lintegral_swap hae
   _<=∫⁻_ in sQ (e 1) R,M*∫⁻y in W,‖F y‖ₑ^2∂μ:=by
    refine xD wV λv hv=>?_;refine hM _ (xX _ hv) (λy=>‖F y‖ₑ^2) (hFc.measurable.enorm.pow_const 2) Z hZo.measurableSet λz hz=>?_;rw[hZdef]at hz;exact hV0W (vP hz.1 (hRT hv).2)
   _=_:=by rw[xC];ring
 have hc0:μ Z*volume (sQ (0:V n) (R/2))≠0:=xY hZ0 hB0;have hct:μ Z*volume (sQ (0:V n) (R/2))≠⊤:=lL hZt hBt;have hdt:volume (sQ (e 1) R)*(M:ENNReal)≠⊤:=lL hB't lM;refine⟨W,hWU,hWc,hW,((volume (sQ (e 1) R)*(M:ENNReal))/(μ Z*volume (sQ (0:V n) (R/2)))).toNNReal,λf hf x=>?_⟩;rw[lF (lG hdt hc0)];have h5:=key _ (d0 (n:=n) hf x);have h6:=(measurePreserving_mul_left μ x).setLIntegral_comp_emb (measurableEmbedding_mulLeft x) (λy=>‖f y‖ₑ^2) W;rw[←h6];simp only[mul_one]at h5;rw[←ENNReal.mul_div_right_comm,lH (tW hc0) (tW hct),mul_comm];exact h5
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G] in
lemma d7(w:Weight G){K:Set G}(hK:IsCompact K):∃D:ℝ,∀x∈K,w.val x<=D:=by
 refine hK.induction_on (p:=λK=>∃D:ℝ,∀x∈K,w.val x<=D) ⟨0,by simp⟩ ?_ ?_ ?_
 ·rintro s t hst ⟨D,hD⟩;exact⟨D,λx hx=>hD x (hst hx)⟩
 ·rintro s t ⟨D,hD⟩ ⟨D',hD'⟩;refine⟨max D D',λx hx=>?_⟩;rcases hx with hx| hx
  ·exact(hD x hx).trans (le_max_left _ _)
  ·exact(hD' x hx).trans (le_max_right _ _)
 ·intro x _;obtain⟨U,hU,hxU,C,hC⟩:=w.locBound x;exact⟨U,xZ (hU.mem_nhds hxU),C,hC⟩
omit[T2Space G][SecondCountableTopology G] in
lemma d8{B:Set G}(hB:IsCompact B)(hB1:B∈𝓝 (1:G)):∃L:ℕ,∀j:ℕ,μ (B^j)<=(L:ENNReal)^j*μ B:=by
 have h1B:(1:G)∈B:=yA hB1;obtain⟨t,ht⟩:=compact_covered_by_mul_left_translates (hB.mul hB) ⟨1,yB.2 hB1⟩;have hstep:∀j:ℕ,μ (B^(j+2))<=(t.card:ENNReal)*μ (B^(j+1)):=by
  intro j;have hsub:B^(j+2)⊆⋃g∈t,(λh=>g*h)⁻¹' (B^(j+1)):=by
   intro y hy;rw[add_comm,pow_add,pow_two]at hy;obtain⟨b,hb,a,ha,rfl⟩:=vR.1 hy;obtain⟨g,hg,hgb⟩:=yC.1 (ht hb);refine yC.2 ⟨g,hg,?_⟩;rw[wP,pow_succ',←mul_assoc];exact vP hgb ha
  calc
   _<=μ (⋃g∈t,(λh=>g*h)⁻¹' (B^(j+1))):=xH hsub
   _<=∑g∈t,μ ((λh=>g*h)⁻¹' (B^(j+1))):=measure_biUnion_finset_le _ _
   _=_:=by simp only[measure_preimage_mul,oU,yD]
 have hsucc:∀j:ℕ,μ (B^(j+1))<=(t.card:ENNReal)^j*μ B:=by
  intro j
  induction j with
  | zero=>simp
  | succ j ih=>
    calc
     _<=(t.card:ENNReal)*μ (B^(j+1)):=hstep j
     _<=(t.card:ENNReal)*((t.card:ENNReal)^j*μ B):=by gcongr
     _=_:=by rw[←mul_assoc,←pow_succ']
 exact⟨t.card,λj=>
  (xH (vS h1B (tO j))).trans (hsucc j)⟩
omit[SecondCountableTopology G] in
lemma d9[LocallyCompactSpace G]{B:Set G}(hB:IsCompact B)(hB1:B∈𝓝 (1:G))(hBinv:B⁻¹=B)(hgen:∀x:G,∃m:ℕ,x∈B^m):Nonempty (PW G μ):=by
 classical
 have h1B:(1:G)∈B:=yA hB1;have hcpt:∀k:ℕ,IsCompact (B^k):=by
  intro k
  induction k with
  | zero=>rw[yE];exact yF
  | succ k ih=>rw[yG];exact ih.mul hB
 have hmeas:∀k:ℕ,MeasurableSet (B^k):=λk=>(hcpt k).measurableSet;have hle:∀x(m:ℕ),x∈B^m->(2:ℝ)^tP (hgen x)<=2^m:=λx m hm=>
  yH one_le_two (Nat.find_min' _ hm);have hinv:∀x(m:ℕ),x∈B^m->x⁻¹∈B^m:=by
  intro x m hx;rw[←hBinv,inv_pow];exact vQ.2 hx
 refine⟨⟨λx=>2^tP (hgen x),λx=>yI one_le_two,λx y=>?_,
  λx=>?_,?_,λx=>?_,λR=>?_,λv=>?_,?_⟩⟩
 ·rw[←pow_add];refine hle _ _ ?_;rw[pow_add];exact vP (tQ (hgen x)) (tQ (hgen y))
 ·refine le_antisymm (hle _ _ (hinv _ _ (tQ (hgen x)))) (hle _ _ ?_);have:=hinv _ _ (tQ (hgen x⁻¹));rwa[inv_inv]at this
 ·exact(measurable_from_nat (f:=λk:ℕ=>(2:ℝ)^k)).comp (measurable_find hgen λk=>hmeas k)
 ·refine⟨(λy=>x⁻¹*y)⁻¹' interior B,yJ.preimage (yK _),?_,2^(tP (hgen x)+1),λy hy=>hle _ _ ?_⟩
  ·rw[Set.mem_preimage,yL];exact yB.2 hB1
  ·rw[yG];have h3:=vP (tQ (hgen x)) (yM hy);rwa[yN]at h3
 ·obtain⟨k,hk⟩:=yO R (one_lt_two:(1:ℝ)<2);refine⟨B^k,hcpt k,λx hx=>?_⟩;have h4:(2:ℝ)^tP (hgen x)<2^k:=yP hx hk;exact vS h1B ((pow_lt_pow_iff_right₀ one_lt_two).1 h4).le (tQ (hgen x))
 ·obtain⟨D,hD⟩:=d7 v hB;obtain⟨k,hk⟩:=yO D (one_lt_two:(1:ℝ)<2);have hv0:∀x,0<=v.val x:=λx=>yQ.trans (v.one_le x);have hb:∀m:ℕ,∀x∈B^m,v.val x<=v.val 1*((2:ℝ)^k)^m:=by
   intro m
   induction m with
   | zero=>
     intro x hx;rw[yE,Set.mem_one]at hx;rw[hx,yE,mul_one]
   | succ m ih=>
     intro x hx;rw[yG]at hx;obtain⟨a,ha,b,hb,rfl⟩:=vR.1 hx
     calc
      _<=v.val a*v.val b:=v.mul_le a b
      _<=(v.val 1*((2:ℝ)^k)^m)*2^k:=yR (ih a ha) ((hD b hb).trans hk.le) (hv0 b) (yS (hv0 1) (by positivity))
      _=_:=by rw[yG ((2:ℝ)^k)];ring
  refine⟨k,v.val 1,λx=>?_⟩;refine(hb _ x (tQ (hgen x))).trans_eq ?_;rw[←pow_mul,←pow_mul,mul_comm k]
 ·obtain⟨L,hL⟩:=d8 (μ:=μ) hB hB1;obtain⟨s,hs⟩:=yO ((L:ℝ)*2) (one_lt_two:(1:ℝ)<2);have hq:lB ((2:ℝ)^s)⁻¹*L<=lB 2⁻¹:=by
   rw[←lN L,←lO (by positivity)];refine lP ?_;rw[yT (by positivity)];linarith
  refine⟨s,?_⟩
  calc
   ∫⁻x,lB (((2:ℝ)^tP (hgen x))^s)⁻¹∂μ
   <=∫⁻x,∑'j:ℕ,(B^j).indicator (λ_=>lB ((2:ℝ)^s)⁻¹^j) x∂μ:=by
    refine xJ λx=>?_;refine yU (yV ?_) (lQ (tP (hgen x)));rw[xK (tQ (hgen x)),←lR (by positivity),inv_pow,←pow_mul,←pow_mul,mul_comm s]
   _=∑'j:ℕ,lB ((2:ℝ)^s)⁻¹^j*μ (B^j):=by
    rw[yW λj=>(yX.indicator (hmeas j)).aemeasurable];exact tsum_congr λj=>lintegral_indicator_const (hmeas j) _
   _<=∑'j:ℕ,lB 2⁻¹^j*μ B:=by
    refine lS λj=>?_
    calc
     _<=lB ((2:ℝ)^s)⁻¹^j*((L:ENNReal)^j*μ B):=by
      gcongr;exact hL j
     _=(lB ((2:ℝ)^s)⁻¹*L)^j*μ B:=by rw[mul_pow,mul_assoc]
     _<=_:=by gcongr
   _=(1-lB 2⁻¹)⁻¹*μ B:=by rw[lT,lU]
   _<⊤:=by
    refine lV (lW.2 (tsub_pos_iff_lt.2 ?_)) hB.measure_lt_top;rw[ENNReal.ofReal_lt_one];norm_num
omit[LieGroup 𝓘(ℂ,V n) ω G] in
include n in
theorem e0(hG:∃K:Set G,IsCompact K/\vU K=⊤):Nonempty (PW G μ):=by
 have:LocallyCompactSpace G:=iC (V n) G;obtain⟨K,hK,hKtop⟩:=hG;obtain⟨N,hN,hN1⟩:=exists_compact_mem_nhds (1:G);have hA:IsCompact (K∪N):=hK.union hN;have hBinv:((K∪N)∪(K∪N)⁻¹)⁻¹=(K∪N)∪(K∪N)⁻¹:=by rw[Set.union_inv,inv_inv,Set.union_comm]
 refine d9 (B:=(K∪N)∪(K∪N)⁻¹) (hA.union hA.inv) (mem_of_superset hN1 λx hx=>tW (tX hx)) hBinv λx=>?_;have hx:x∈vU K:=by rw[hKtop];exact vV x
 refine vW (p:=λx _=>∃m:ℕ,x∈((K∪N)∪(K∪N)⁻¹)^m) ?_ ?_ ?_ ?_ hx
 ·intro x hx;exact⟨1,by rw[pow_one];exact tW (tW hx)⟩
 ·exact⟨0,by rw[yE];exact Set.one_mem_one⟩
 ·rintro x y- -⟨a,ha⟩ ⟨b,hb⟩;exact⟨a+b,by rw[pow_add];exact vP ha hb⟩
 ·rintro x-⟨a,ha⟩;refine⟨a,?_⟩;rw[←hBinv,inv_pow];exact vQ.2 ha
end
section
variable {G:Type*}[TopologicalSpace G][Group G]
lemma e6(w:Weight G)(c:ℝ)(hc:1<=c):∃w':Weight G,∀x,w'.val x=c*w.val x:=by
 have h0:∀x,0<=w.val x:=λx=>yQ.trans (w.one_le x);have hc0:0<=c:=yQ.trans hc;refine⟨⟨λx=>c*w.val x,λx=>?_,λx y=>?_,λx=>?_⟩,λx=>rfl⟩
 ·exact yY hc (w.one_le x)
 ·calc
   c*w.val (x*y)<=c*(w.val x*w.val y):=
    yZ (w.mul_le x y) hc0
   _<=c*(c*(w.val x*w.val y)):=yZ (zA (yS (h0 x) (h0 y)) hc) hc0
   _=_:=by ring
 ·obtain⟨U,hU,hxU,C,hC⟩:=w.locBound x;exact⟨U,hU,hxU,c*C,λy hy=>yZ (hC y hy) hc0⟩
lemma e7(a b:Weight G):∃w:Weight G,∀x,w.val x=a.val x+b.val x:=by
 have ha:∀x,0<a.val x:=λx=>by linarith[a.one_le x]
 have hb:∀x,0<b.val x:=λx=>by linarith[b.one_le x]
 refine⟨⟨λx=>a.val x+b.val x,λx=>?_,λx y=>?_,λx=>?_⟩,λx=>rfl⟩
 ·linarith[a.one_le x,b.one_le x]
 ·have h1:=a.mul_le x y;have h2:=b.mul_le x y;have h3:=mul_pos (ha x) (hb y);have h4:=mul_pos (hb x) (ha y);nlinarith[h1,h2,h3,h4]
 ·obtain⟨U,hU,hxU,C,hC⟩:=a.locBound x;obtain⟨U',hU',hxU',C',hC'⟩:=b.locBound x;exact⟨U∩U',hU.inter hU',⟨hxU,hxU'⟩,C+C',
   λy hy=>add_le_add (hC y hy.1) (hC' y hy.2)⟩
variable {n:ℕ}[ChartedSpace (V n) G]
lemma e8(c:ℂ):expType (n:=n) (λ_:G=>c):=
 ⟨mdifferentiable_const,⟨λ_=>1+‖c‖,λ_=>by linarith[wT c],
   λ_ _=>by nlinarith[wT c],
   λ_=>⟨univ,isOpen_univ,zB _,1+‖c‖,λ_ _=>le_rfl⟩⟩,
   λ_=>by change‖c‖<=1+‖c‖;linarith⟩
lemma e9{f g:G->ℂ}(hf:expType (n:=n) f)(hg:expType (n:=n) g):expType (n:=n) (λx=>f x+g x):=by
 obtain⟨hf,v,hv⟩:=hf;obtain⟨hg,w,hw⟩:=hg;obtain⟨u,hu⟩:=e7 v w;exact⟨hf.add hg,u,λx=>by rw[hu];exact(zC _ _).trans (add_le_add (hv x) (hw x))⟩
lemma f4{f:G->ℂ}(hf:expType (n:=n) f)(c:ℂ):expType (n:=n) (λx=>c*f x):=by
 obtain⟨hf,v,hv⟩:=hf;obtain⟨u,hu⟩:=e6 v (1+‖c‖) (by linarith[wT c]);refine⟨rP c hf,u,λx=>?_⟩;rw[hu,zE];exact yR (by linarith) (hv x) (wT _) (by linarith[wT c])
variable[LieGroup 𝓘(ℂ,V n) ω G]
lemma f5{f:G->ℂ}(hf:expType (n:=n) f)(g:G):expType (n:=n) (λx=>f (g*x)):=by
 obtain⟨hf,v,hv⟩:=hf;obtain⟨u,hu⟩:=e6 v (v.val g) (v.one_le g);exact⟨d0 hf g,u,λx=>by rw[hu];exact(hv _).trans (v.mul_le g x)⟩
lemma f6{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)){p q:V n}(hp:p∈e.target)(hq:q∈e.target)(hpq:e.symm p*e.symm q∈e.source):ContDiffAt ℂ ω (λa:V n×V n=>e (e.symm a.1*e.symm a.2)) (p,q):=by
 subst he;have hs:∀{y:V n},y∈(chartAt (V n) (1:G)).target->ContMDiffAt 𝓘(ℂ,V n) 𝓘(ℂ,V n) ω (chartAt (V n) (1:G)).symm y:=λhy=>
  (contMDiffOn_chart_symm (I:=𝓘(ℂ,V n)) (n:=ω) (x:=(1:G))).contMDiffAt ((chartAt (V n) (1:G)).open_target.mem_nhds hy);have h1:ContMDiffAt 𝓘(ℂ,V n×V n) 𝓘(ℂ,V n) ω (λa:V n×V n=>(chartAt (V n) (1:G)).symm a.1) (p,q):=ContMDiffAt.comp (p,q) (hs hp) contDiff_fst.contMDiff.contMDiffAt;have h2:ContMDiffAt 𝓘(ℂ,V n×V n) 𝓘(ℂ,V n) ω (λa:V n×V n=>(chartAt (V n) (1:G)).symm a.2) (p,q):=ContMDiffAt.comp (p,q) (hs hq) contDiff_snd.contMDiff.contMDiffAt;have h3:ContMDiffAt 𝓘(ℂ,V n×V n) 𝓘(ℂ,V n) ω (λa:V n×V n=>(chartAt (V n) (1:G)).symm a.1*(chartAt (V n) (1:G)).symm a.2) (p,q):=h1.mul h2;have h4:=(contMDiffOn_chart (I:=𝓘(ℂ,V n)) (n:=ω) (x:=(1:G))).contMDiffAt ((chartAt (V n) (1:G)).open_source.mem_nhds hpq);exact(ContMDiffAt.comp (p,q) h4 h3).contDiffAt
lemma f7[IsTopologicalGroup G](hsep:separatesIdentity (G:=G) (n:=n)){e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)){v:V n}(hv:∀f:G->ℂ,expType (n:=n) f->fderiv ℂ (λp=>f (e.symm p)) (e 1) v=0):v=0:=by
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;have hs1:e.symm (e 1)=1:=e.left_inv h1s;obtain⟨Φ,hΦ⟩:∃Φ:V n->V n->V n,Φ=λp y=>e (e.symm p*e.symm y):=⟨_,rfl⟩;have hΦ1:∀p∈e.target,Φ p (e 1)=p:=by
  intro p hp;rw[hΦ];change e (e.symm p*e.symm (e 1))=p;rw[hs1,mul_one,e.right_inv hp]
 have hΦd:∀p∈e.target,ContDiffAt ℂ ω (qD Φ) (p,e 1):=by
  intro p hp;rw[hΦ];exact f6 he hp h1t (by rw[hs1,mul_one];exact e.map_target hp)
 obtain⟨X,hX⟩:∃X:V n->V n,X=λp=>fderiv ℂ (Φ p) (e 1) v:=⟨_,rfl⟩;have hXc:ContDiffAt ℝ 1 X (e 1):=by
  have h1:ContDiffAt ℂ 1 (λp=>fderiv ℂ (Φ p) ((λ_:V n=>e 1) p)) (e 1):=ContDiffAt.fderiv (n:=ω) (hΦd _ h1t) zF le_top;rw[hX];exact(h1.clm_apply zF).restrict_scalars ℝ
 have hX1:X (e 1)=v:=by
  have h1:Φ (e 1)=ᶠ[𝓝 (e 1)]id:=by
   filter_upwards[e.open_target.mem_nhds h1t]with y hy;rw[hΦ];change e (e.symm (e 1)*e.symm y)=y;rw[hs1,one_mul,e.right_inv hy]
  rw[hX];change fderiv ℂ (Φ (e 1)) (e 1) v=v;rw[h1.fderiv_eq,fderiv_id];rfl
 have hfd:∀f:G->ℂ,expType (n:=n) f->∀p∈e.target,DifferentiableAt ℂ (λp=>f (e.symm p)) p:=by
  intro f hf p hp;have h1:=d5 (n:=n) hf.1 (1:G);rw[←he]at h1;exact h1.differentiableAt (e.open_target.mem_nhds hp)
 have hzero:∀f:G->ℂ,expType (n:=n) f->∀p∈e.target,fderiv ℂ (λp=>f (e.symm p)) p (X p)=0:=by
  intro f hf p hp;have hd:DifferentiableAt ℂ (Φ p) (e 1):=kV (e 1) (f:=λy:V n=>(p,y)) ((hΦd p hp).differentiableAt (by simp)) ((zG p).prodMk differentiableAt_id);have hev:(λy=>f (e.symm p*e.symm y))=ᶠ[𝓝 (e 1)](λp=>f (e.symm p))∘Φ p:=by
   have hc:ContinuousAt (λy=>e.symm p*e.symm y) (e 1):=zH.mul (e.continuousAt_symm h1t);have hm:e.source∈𝓝 (e.symm p*e.symm (e 1)):=by
    rw[hs1,mul_one];exact e.open_source.mem_nhds (e.map_target hp)
   filter_upwards[hc.preimage_mem_nhds hm]with y hy;rw[hΦ];change f (e.symm p*e.symm y)=f (e.symm (e (e.symm p*e.symm y)));rw[e.left_inv hy]
  have h:=hv _ (f5 (n:=n) hf (e.symm p));have hf':DifferentiableAt ℂ (λp=>f (e.symm p)) (Φ p (e 1)):=by rw[hΦ1 p hp];exact hfd f hf p hp
  rw[hev.fderiv_eq,fderiv_comp (e 1) hf' hd,hΦ1 p hp]at h;rw[hX];exact h
 obtain⟨α,hα0,ε,hε,hα⟩:=hXc.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0;rw[zero_sub,zI]at hα;have hd0:HasDerivAt α v 0:=by
  have:=hα 0 ⟨neg_lt_zero.2 hε,hε⟩;rwa[hα0,hX1]at this
 have hnhds:Ioo (-ε) ε∩α⁻¹' e.target∈𝓝 (0:ℝ):=zJ (Ioo_mem_nhds (neg_lt_zero.2 hε) hε) (hd0.continuousAt.preimage_mem_nhds (by rw[hα0];exact e.open_target.mem_nhds h1t));obtain⟨δ,hδ,hball⟩:=sV.1 hnhds;have hconst:∀t∈sR (0:ℝ) δ,α t=e 1:=by
  intro t ht;have h1:e.symm (α t)=1:=by
   by_contra hne;obtain⟨f,hf,hfne⟩:=hsep _ hne;refine hfne ?_;have hD:∀s∈sR (0:ℝ) δ,HasDerivAt (λs=>f (e.symm (α s))) 0 s:=by
    intro s hs;have h2:=((hfd f hf _ (hball hs).2).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hα s (hball hs).1);have h3:=hzero f hf _ (hball hs).2;have h4:(jS ℝ (fderiv ℂ (λp=>f (e.symm p)) (α s))) (X (α s))=0:=h3;rw[h4]at h2;exact h2
   have h5:=sT.is_const_of_deriv_eq_zero (zK (0:ℝ) δ).isPreconnected (λs hs=>(hD s hs).differentiableAt.differentiableWithinAt) (λs hs=>(hD s hs).deriv) ht (sU hδ);simp only[hα0,hs1]at h5;exact h5
  rw[←e.right_inv (hball ht).2,h1]
 have hev:α=ᶠ[𝓝 0]λ_=>e 1:=by filter_upwards[sW (0:ℝ) hδ]with t ht using hconst t ht
 exact hd0.unique ((hasDerivAt_const (0:ℝ) (e 1)).congr_of_eventuallyEq hev)
lemma f8[IsTopologicalGroup G](hsep:separatesIdentity (G:=G) (n:=n)){e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G))(L:V n→L[ℂ] ℂ):∃g:G->ℂ,expType (n:=n) g/\g 1=0/\fderiv ℂ (λp=>g (e.symm p)) (e 1)=L:=by
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;have hfd:∀f:G->ℂ,expType (n:=n) f->DifferentiableAt ℂ (λp=>f (e.symm p)) (e 1):=by
  intro f hf;have h1:=d5 (n:=n) hf.1 (1:G);rw[←he]at h1;exact h1.differentiableAt (e.open_target.mem_nhds h1t)
 obtain⟨S,hS⟩:∃S:Submodule ℂ (V n→L[ℂ] ℂ),∀L,L∈S↔∃f:G->ℂ,expType (n:=n) f/\fderiv ℂ (λp=>f (e.symm p)) (e 1)=L:=by
  refine⟨{carrier:={L| ∃f:G->ℂ,expType (n:=n) f/\fderiv ℂ (λp=>f (e.symm p)) (e 1)=L}
          add_mem':=?_,zero_mem':=?_,smul_mem':=?_},λL=>Iff.rfl⟩
  ·rintro - -⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩;exact⟨_,e9 hf hg,zL (hfd f hf) (hfd g hg)⟩
  ·refine⟨_,e8 0,?_⟩;simp
  ·rintro c-⟨f,hf,rfl⟩;exact⟨_,f4 hf c,fderiv_const_mul (hfd f hf) c⟩
 have htop:S=⊤:=by
  by_contra hne;obtain⟨φ,hφ0,hφ⟩:=S.exists_le_ker_of_lt_top (zM.2 hne);have hrep:∀M:V n→L[ℂ] ℂ,φ M=M (λj=>φ (jT (R:=ℂ) (φ:=λ_:Fin n=>ℂ) j)):=by
   intro M;have h1:M=∑j,M (tY j 1)•jT (R:=ℂ) (φ:=λ_:Fin n=>ℂ) j:=by
    ext u
    conv_lhs=>rw[pi_eq_sum_univ' u]
    simp[map_sum,mul_comm]
   conv_lhs=>rw[h1]
   conv_rhs=>rw[h1]
   simp[map_sum]
  have hv0:=f7 hsep he (v:=λj=>φ (jT (R:=ℂ) (φ:=λ_:Fin n=>ℂ) j)) (λf hf=>by rw[←hrep];exact hφ ((hS _).2 ⟨f,hf,rfl⟩));refine hφ0 (qS λM=>?_);rw[hrep,hv0,zN,qT]
 obtain⟨f,hf,hfL⟩:=(hS L).1 (by rw[htop];exact vY);refine⟨λx=>f x+-f 1,e9 hf (e8 _),add_neg_cancel _,?_⟩;rw[←hfL];exact fderiv_add_const _
lemma f9{m:ℕ}{f:V m->V m}{s:Set (V m)}(hs:IsOpen s)(hf:DifferentiableOn ℂ f s){p₀:V m}(hp₀:p₀∈s):ContinuousAt (fderiv ℂ f) p₀:=by
 obtain⟨R,hR,hRs⟩:=sS.mem_iff.1 (hs.mem_nhds hp₀);have huc:=(xT p₀ R).uniformContinuousOn_of_continuous (hf.continuousOn.mono hRs);rw[Metric.uniformContinuousOn_iff]at huc;rw[Metric.continuousAt_iff];intro ε hε;obtain⟨r,hr⟩:∃r:ℝ,r=R/2:=⟨_,rfl⟩;have hr0:0< r:=by rw[hr];exact xU hR
 obtain⟨δ,hδ,hδu⟩:=huc (ε/2*r) (by positivity);refine⟨min δ r,lt_min hδ hr0,λ{p}hp=>?_⟩;have hpδ:dist p p₀<δ:=hp.trans_le (zO _ _);have hpr:dist p p₀< r:=hp.trans_le (zP _ _);have hin:∀q:V m,dist q p₀< r->∀u:V m,‖u‖<= r->q+u∈sQ p₀ R:=by
  intro q hq u hu;rw[mem_closedBall_iff_norm];rw[zQ]at hq
  calc
   ‖q+u-p₀‖=‖(q-p₀)+u‖:=by congr 1;abel
   _<=‖q-p₀‖+‖u‖:=zC _ _
   _<=R:=by linarith
 have hp₀r:dist p₀ p₀< r:=by rwa[dist_self]
 have hbound:‖fderiv ℂ f p-fderiv ℂ f p₀‖<=ε/2:=by
  refine jU _ (xU hε).le λv=>?_;rcases eq_or_ne v 0 with rfl| hv
  ·simp
  have hv0:0< ‖v‖:=norm_pos_iff.2 hv;have hball:∀ζ:ℂ,ζ∈sQ (0:ℂ) (r/‖v‖)->‖ζ•v‖<= r:=by
   intro ζ hζ;rw[mem_closedBall_zero_iff,zR hv0]at hζ;rwa[wQ]
  have hline:∀q:V m,HasDerivAt (λζ:ℂ=>q+ζ•v) v 0:=by
   intro q;have:=((zS (0:ℂ)).smul_const v).const_add q;rwa[one_smul]at this
  have hd1:∀q:V m,dist q p₀< r->DifferentiableOn ℂ (λζ:ℂ=>f (q+ζ•v)) (sQ (0:ℂ) (r/‖v‖)):=by
   intro q hq;have hdl:Differentiable ℂ (λζ:ℂ=>q+ζ•v):=(wU.smul_const v).const_add q;exact hf.comp hdl.differentiableOn λζ hζ=>hRs (hin q hq _ (hball ζ hζ))
  have hd2:∀q:V m,dist q p₀< r->HasDerivAt (λζ:ℂ=>f (q+ζ•v)) (fderiv ℂ f q v) 0:=by
   intro q hq;have hqs:q∈s:=by
    have:=hRs (hin q hq 0 (by rw[zU];exact hr0.le));rwa[zV]at this
   have h1:HasFDerivAt f (fderiv ℂ f q) (q+(0:ℂ)•v):=by
    rw[zX,zV];exact(hf.differentiableAt (hs.mem_nhds hqs)).hasFDerivAt
   exact h1.comp_hasDerivAt (0:ℂ) (hline q)
  have h3:=iE (c:=0) (R:=r/‖v‖) (C:=ε/2*r) (f:=λζ:ℂ=>f (p+ζ•v)-f (p₀+ζ•v)) (div_pos hr0 hv0)
   (kX (((hd1 p hpr).sub (hd1 p₀ hp₀r)).mono Metric.closure_ball_subset_closedBall))
   (λζ hζ=>by
     have hζ':=hball ζ (sX hζ);have h4:=hδu _ (hin p hpr _ hζ') _ (hin p₀ hp₀r _ hζ') (by rwa[dist_add_right]);rw[zQ]at h4;exact h4.le);rw[((hd2 p hpr).fun_sub (hd2 p₀ hp₀r)).deriv]at h3
  calc
   _=‖fderiv ℂ f p v-fderiv ℂ f p₀ v‖:=by rw[sub_apply]
   _<=ε/2*r/(r/‖v‖):=h3
   _=_:=by field_simp
 rw[zQ];linarith
lemma g7{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)){g:Fin n->G->ℂ}(hg:∀j,a0 n (g j)){x:G}(hx:x∈e.source)(hinj:qE (fderiv ℂ (λp j=>g j (e.symm p)) (e x))):a9 n g x:=by
 have:IsManifold 𝓘(ℂ,V n) 1 G:=IsManifold.of_le (n:=ω) le_top;have heM:e.MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n):=by rw[he];exact zY (I:=𝓘(ℂ,V n)) (1:G)
 have hd:∀j,DifferentiableAt ℂ (λp=>g j (e.symm p)) (e x):=by
  intro j;have h1:=d5 (n:=n) (hg j) (1:G);rw[←he]at h1;exact h1.differentiableAt (e.open_target.mem_nhds (e.map_source hx))
 intro v hv;obtain⟨u,hu⟩:∃u:V n,u=mfderiv 𝓘(ℂ,V n) 𝓘(ℂ,V n) e x v:=⟨_,rfl⟩
 suffices h0:u=0 by
  refine heM.mfderiv_injective hx ?_;rw[zN,←hu];exact h0
 refine hinj ?_;rw[zN,zZ hd];funext j;have hev:g j=ᶠ[𝓝 x](λp=>g j (e.symm p))∘e:=by
  filter_upwards[e.open_source.mem_nhds hx]with y hy;change g j y=g j (e.symm (e y));rw[e.left_inv hy]
 have h2:=hv j;rw[hev.mfderiv_eq,mfderiv_comp x (hd j).mdifferentiableAt (heM.mdifferentiableAt hx),mfderiv_eq_fderiv]at h2;rw[hu];exact h2
theorem g9[IsTopologicalGroup G][T2Space G](hsep:separatesIdentity (G:=G) (n:=n)):Nonempty (c0 n G):=by
 obtain⟨e,he⟩:∃e:OpenPartialHomeomorph G (V n),e=chartAt (V n) (1:G):=⟨_,rfl⟩;have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;choose g hg hg1 hgd using λj:Fin n=>
  f8 hsep he (jT (R:=ℂ) (φ:=λ_:Fin n=>ℂ) j);obtain⟨F,hF⟩:∃F:V n->V n,F=λp j=>g j (e.symm p):=⟨_,rfl⟩;have hgD:∀j,DifferentiableOn ℂ (λp=>g j (e.symm p)) e.target:=by
  intro j;have h1:=d5 (n:=n) (hg j).1 (1:G);rwa[←he]at h1
 have hFd:DifferentiableOn ℂ F e.target:=by rw[hF];exact aA0.2 hgD
 have hF1:fderiv ℂ F (e 1)=jV ℂ (V n):=by
  rw[hF,zZ λj=>(hgD j).differentiableAt (e.open_target.mem_nhds h1t)];ext u j;simp[hgd]
 have hF0:F (e 1)=0:=by
  rw[hF];funext j;change g j (e.symm (e 1))=0;rw[e.left_inv h1s,hg1]
 have hinj:∀ᶠp in 𝓝 (e 1),qE (fderiv ℂ F p):=by
  refine(f9 e.open_target hFd h1t).eventually (jW.mem_nhds ?_);change qE (fderiv ℂ F (e 1));rw[hF1];exact qF
 have hlow:∀ᶠp in 𝓝 (e 1),‖p-e 1‖/2<=‖F p‖:=by
  have h1:HasFDerivAt F (jV ℂ (V n)) (e 1):=by rw[←hF1];exact(hFd.differentiableAt (e.open_target.mem_nhds h1t)).hasFDerivAt
  filter_upwards[h1.isLittleO.def (xU one_pos)]with p hp;rw[hF0,xF,jX]at hp;have h2:=norm_sub_norm_le (p-e 1) (F p);rw[norm_sub_rev]at hp;linarith
 obtain⟨ρ,hρ,hball⟩:=sS.mem_iff.1 ((hinj.and hlow).and (e.open_target.mem_nhds h1t));have hKc:IsCompact (e.symm '' sQ (e 1) ρ):=
  (xT _ _).image_of_continuousOn (e.continuousOn_symm.mono λv hv=>(hball hv).2);have hDo:IsOpen (e.source∩e⁻¹' sR (e 1) ρ):=e.isOpen_inter_preimage sT;have hcl:closure (e.source∩e⁻¹' sR (e 1) ρ)⊆e.symm '' sQ (e 1) ρ:=aA1 (λx hx=>⟨e x,sY hx.2,e.left_inv hx.1⟩) hKc.isClosed;refine⟨⟨g,hg,hg1,e.source∩e⁻¹' sR (e 1) ρ,hDo,⟨h1s,sU hρ⟩,hKc.of_isClosed_subset aA2 hcl,λx hx=>?_,(uO (ρ/2))^2,by positivity,λx hx=>?_⟩⟩
 ·obtain⟨p,hp,rfl⟩:=hcl hx;have hpt:=(hball hp).2;refine g7 he (λj=>(hg j).1) (e.map_target hpt) ?_;rw[e.right_inv hpt,←hF];exact(hball hp).1.1
 ·rw[frontier,hDo.interior_eq]at hx;obtain⟨p,hp,rfl⟩:=hcl hx.1;have hpt:=(hball hp).2;have hpρ:ρ<=‖p-e 1‖:=by
   by_contra hlt;refine hx.2 ⟨e.map_target hpt,?_⟩;rw[wP,e.right_inv hpt,mem_ball_iff_norm];exact not_le.1 hlt
  have hFp:ρ/2<=‖F p‖:=by linarith[(hball hp).1.2]
  have hex:∃j,ρ/2<=‖F p j‖:=by
   by_contra hno
   push Not at hno
   exact absurd ((pi_norm_lt_iff (xU hρ)).2 hno) (not_lt.2 hFp)
  obtain⟨j,hj⟩:=hex;rw[hF]at hj;have h5:((uO (ρ/2):ℝ≥0):ENNReal)<=‖g j (e.symm p)‖ₑ:=by
   rw[←ofReal_norm];exact lP hj
  calc
   _=((uO (ρ/2):ℝ≥0):ENNReal)^2:=by rw[lX]
   _<=‖g j (e.symm p)‖ₑ^2:=by gcongr
   _<=_:=oV (f:=λj=>‖g j (e.symm p)‖ₑ^2) (λ_ _=>bot_le) (oX j)
end
section
theorem i5{R:Type*}[NormedAddCommGroup R][InnerProductSpace ℂ R][TopologicalSpace.SeparableSpace R]:∃e:ℕ->R,(∀i j,i≠j->(inner ℂ (e i) (e j):ℂ)=0)/\(∀i,‖e i‖=1\/e i=0)/\∀y:R,∀ε:ℝ,0<ε->∃(s:Finset ℕ)(a:ℕ->ℂ),‖y-∑i∈s,a i•e i‖<ε:=by
 set u:=TopologicalSpace.denseSeq R with hu;refine⟨qL ℂ u,?_,?_,?_⟩
 ·intro i j hij;rw[qL,qL,aA3,aA4,qM ℂ u hij,aA5,aA5]
 ·intro i;by_cases h:qL ℂ u i=0
  ·exact tX h
  ·exact tW (qN h)
 ·intro y ε hε;obtain⟨m,hm⟩:=(TopologicalSpace.denseRange_denseSeq R).exists_dist_lt y hε;have h1:u m∈vZ ℂ (range (qL ℂ u)):=by
   rw[qO,qP];exact wA (mem_range_self m)
  obtain⟨a,ha⟩:=(Finsupp.mem_span_range_iff_exists_finsupp).1 h1;refine⟨a.support,a,?_⟩;have h2:∑i∈a.support,a i•qL ℂ u i=u m:=ha;rw[h2,←zQ];exact hm
variable {R:Type*}[NormedAddCommGroup R][InnerProductSpace ℂ R]
theorem i6(e:ℕ->R)(h0:∀i j,i≠j->(inner ℂ (e i) (e j):ℂ)=0)(h1:∀i,‖e i‖=1\/e i=0)(y:R)(s:Finset ℕ)(j:ℕ)(hj:j∈s):(inner ℂ (e j) (y-∑i∈s,(inner ℂ (e i) y:ℂ)•e i):ℂ)=0:=by
 rw[inner_sub_right,aA6,oY j]
 ·rw[aA4];rcases h1 j with h| h
  ·rw[aA7,h];simp
  ·simp[h]
 ·intro i _ hij;rw[aA4,h0 j i (Ne.symm hij),aA5]
 ·intro h;exact absurd hj h
theorem i7(e:ℕ->R)(h0:∀i j,i≠j->(inner ℂ (e i) (e j):ℂ)=0)(a:ℕ->ℂ)(s:Finset ℕ):‖∑i∈s,a i•e i‖^2=∑i∈s,‖a i‖^2*‖e i‖^2:=by
 classical
 induction s using oZ with
 | empty=>simp
 | insert j s hj ih=>
   have h:(inner ℂ (a j•e j) (∑i∈s,a i•e i):ℂ)=0:=by
    rw[aA6];refine pA λi hi=>?_;have hji:j≠i:=λh=>hj (h▸hi);rw[aA3,aA4,h0 j i hji,aA5,aA5]
   rw[pB hj,pB hj,norm_add_sq (𝕜:=ℂ),ih,h,wQ];simp only[zN];ring
theorem i8(e:ℕ->R)(h0:∀i j,i≠j->(inner ℂ (e i) (e j):ℂ)=0)(h1:∀i,‖e i‖=1\/e i=0)(y:R)(s:Finset ℕ)(a:ℕ->ℂ):‖y-∑i∈s,a i•e i‖^2=‖y-∑i∈s,(inner ℂ (e i) y:ℂ)•e i‖^2+‖∑i∈s,((inner ℂ (e i) y:ℂ)-a i)•e i‖^2:=by
 have h:y-∑i∈s,a i•e i=(y-∑i∈s,(inner ℂ (e i) y:ℂ)•e i)+∑i∈s,((inner ℂ (e i) y:ℂ)-a i)•e i:=by
  simp only[sub_smul,pC]
  abel
 have h2:(inner ℂ (y-∑i∈s,(inner ℂ (e i) y:ℂ)•e i) (∑i∈s,((inner ℂ (e i) y:ℂ)-a i)•e i):ℂ)=0:=by
  rw[aA6];refine pA λj hj=>?_;rw[aA4,inner_eq_zero_symm.1 (i6 e h0 h1 y s j hj),aA5]
 rw[h,norm_add_sq (𝕜:=ℂ),h2];simp
theorem i9{F:Type*}[AddCommGroup F][Module ℂ F]{L:Type*}[NormedAddCommGroup L][InnerProductSpace ℂ L][SecondCountableTopology L](T:F→ₗ[ℂ]L):∃b:ℕ->F,(∀i,‖T (b i)‖=1\/T (b i)=0)/\(∀i j,i≠j->(inner ℂ (T (b i)) (T (b j)):ℂ)=0)/\
 (∀f:F,∀s:Finset ℕ,∑i∈s,‖(inner ℂ (T (b i)) (T f):ℂ)‖^2<=‖T f‖^2)/\
 ∀(φ:F→ₗ[ℂ]ℂ)(E:ℝ),0<=E->(∀f,‖φ f‖^2<=E*‖T f‖^2)->(∀f,HasSum (λi=>(inner ℂ (T (b i)) (T f):ℂ)*φ (b i)) (φ f))/\∀s:Finset ℕ,∑i∈s,‖φ (b i)‖^2<=E:=by
 classical
 obtain⟨e,h0,h1,h2⟩:=i5 (R:=qU T);have hex:∀i,∃z:F,T z=(e i:L):=λi=>(e i).2;choose b hb using hex;have h0':∀i j,i≠j->(inner ℂ (T (b i)) (T (b j)):ℂ)=0:=by
  intro i j hij;rw[hb,hb];exact h0 i j hij
 have h1':∀i,‖T (b i)‖=1\/T (b i)=0:=by
  intro i;rw[hb];rcases h1 i with h| h
  ·exact tW h
  ·right;rw[h];rfl
 have h3:∀i,‖T (b i)‖<=1:=by
  intro i;rcases h1' i with h| h
  ·exact h.le
  ·rw[h];simp
 refine⟨b,h1',h0',?_,?_⟩
 ·intro f s;have h:=i8 (λi=>T (b i)) h0' h1' (T f) s (λ_=>0);simp only[zX,pE,xF]at h;have h5:=i7 (λi=>T (b i)) h0' (λi=>(inner ℂ (T (b i)) (T f):ℂ)) s;have h4:∀i∈s,‖(inner ℂ (T (b i)) (T f):ℂ)‖^2*‖T (b i)‖^2=‖(inner ℂ (T (b i)) (T f):ℂ)‖^2:=by
   intro i _;rcases h1' i with h| h
   ·rw[h];ring
   ·rw[h];simp
  rw[pF rfl h4]at h5;have h6:=aA8 ‖T f-∑i∈s,(inner ℂ (T (b i)) (T f):ℂ)•T (b i)‖;linarith
 ·intro φ E hE hφ;constructor
  ·intro f;have key:Tendsto (λs:Finset ℕ=>
    ∑i∈s,(inner ℂ (T (b i)) (T f):ℂ)*φ (b i)) atTop (𝓝 (φ f)):=by
    rw[Metric.tendsto_atTop];intro ε hε;have hE1:0<E+1:=by linarith
    have hδ:0<ε/(E+1):=div_pos hε hE1;obtain⟨s0,a,ha⟩:=h2 ⟨T f,f,rfl⟩ (ε/(E+1)) hδ;have ha':‖T f-∑i∈s0,a i•T (b i)‖<ε/(E+1):=by
     have h:=ha;rw[wB]at h;push_cast at h;simpa only[hb]using h
    refine⟨s0,λs hs=>?_⟩;have h7:∑i∈s,(if i∈s0 then a i else 0)•T (b i)=∑i∈s0,a i•T (b i):=by
     rw[←Finset.sum_subset hs]
     ·refine pF rfl λi hi=>?_;rw[if_pos hi]
     ·intro i _ hi;rw[if_neg hi,zX]
    have h8:=i8 (λi=>T (b i)) h0' h1' (T f) s (λi=>if i∈s0 then a i else 0);rw[h7]at h8;have h9:=hφ (f-∑i∈s,(inner ℂ (T (b i)) (T f):ℂ)•b i);simp only[map_sub,map_sum,aA9,xG]at h9;have h10:=aA8 ‖∑i∈s,((inner ℂ (T (b i)) (T f):ℂ)-(if i∈s0 then a i else 0))•T (b i)‖;have h11:‖T f-∑i∈s0,a i•T (b i)‖^2<=(ε/(E+1))^2:=aB0 (wT _) ha'.le 2;have h12:E*(ε/(E+1))^2<ε^2:=by
     rw[div_pow,←aB1,aB2 (by positivity)];have h14:0<ε^2:=by positivity
     have h15:E<(E+1)^2:=by nlinarith
     rw[mul_comm];exact mul_lt_mul_of_pos_left h15 h14
    have h13:‖φ f-∑i∈s,(inner ℂ (T (b i)) (T f):ℂ)*φ (b i)‖^2<ε^2:=by
     refine yP h9 (yP ?_ h12);exact yZ (by linarith) hE
    rw[dist_comm,zQ];exact aB3 2 hε.le h13
   simpa only[HasSum,SummationFilter.unconditional_filter]using key
  ·intro s;have h:=hφ (∑i∈s,conj (φ (b i))•b i);simp only[map_sum,aA9,xG]at h;rw[i7 (λi=>T (b i)) h0' (λi=>conj (φ (b i))) s]at h;have h4:∑i∈s,conj (φ (b i))*φ (b i)=((∑i∈s,‖φ (b i)‖^2:ℝ):ℂ):=by
    push_cast;refine pF rfl λi _=>?_;rw[Complex.conj_mul']
   have h5:∑i∈s,‖conj (φ (b i))‖^2*‖T (b i)‖^2<=∑i∈s,‖φ (b i)‖^2:=by
    refine pG λi _=>?_;rw[RCLike.norm_conj];have h6:‖T (b i)‖^2<=1:=pow_le_one₀ (wT _) (h3 i);nlinarith[aA8 ‖φ (b i)‖]
   have h7:0<=∑i∈s,‖φ (b i)‖^2:=pH λi _=>aA8 _;rw[h4,iF,uP,sq_abs]at h;by_contra hlt
   push Not at hlt
   have h8:=yZ h5 hE;nlinarith
end
section
variable {G:Type*}[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G]{n:ℕ}[ChartedSpace (V n) G][LieGroup 𝓘(ℂ,V n) ω G][MeasurableSpace G][BorelSpace G]{μ:Measure G}[μ.IsHaarMeasure]
theorem j0(z:ℂ):‖z‖ₑ^2=lB (‖z‖^2):=by rw[lR (wT _),ofReal_norm]
theorem j3{X:Type*}[MeasurableSpace X](f:X->ℂ)(ν:Measure X):eLpNorm f 2 ν^2=∫⁻y,‖f y‖ₑ^2∂ν:=by
 have h:=aB4 (f:=f) (μ:=ν) (p:=2) aB5;have h3:((2:ℝ≥0):ℝ)=((2:ℕ):ℝ):=by norm_num
 rw[h3]at h;simp only[lY]at h;exact_mod_cast h
theorem j4(hM:b7 n μ)(ρ:G->ENNReal)(hρf:∀x,ρ x≠⊤)(hρ:∀x:G,∃U∈𝓝 x,∃δ:ENNReal,δ≠0/\∀y∈U,δ<=ρ y)(x:G):∃E:ℝ≥0,∀f:G->ℂ,a0 n f->‖f x‖ₑ^2<=E*∫⁻y,‖f y‖ₑ^2*ρ y∂μ:=by
 obtain⟨U,hU,δ,hδ,hUδ⟩:=hρ x;have hδt:δ≠⊤:=aB6 (hρf x) (hUδ x (yA hU));have hcm:Continuous (λz:G=>x*z):=wX.mul aB7;have hU':(λz=>x*z)⁻¹' U∈𝓝 (1:G):=by
  apply hcm.continuousAt.preimage_mem_nhds;simpa using hU
 obtain⟨W,hWU,hWc,-,c,hc⟩:=hM _ hU';refine⟨c*δ.toNNReal⁻¹,λf hf=>(hc f hf x).trans ?_⟩;have hW:∀y∈(λz=>x*z) '' W,δ<=ρ y:=by
  rintro _ ⟨z,hz,rfl⟩;exact hUδ _ (hWU hz)
 have hWm:MeasurableSet ((λz=>x*z) '' W):=(hWc.image hcm).measurableSet;have hδ0:δ.toNNReal≠0:=by
  rw[Ne,ENNReal.toNNReal_eq_zero_iff]
  tauto
 rw[lZ,ENNReal.coe_inv hδ0,lF hδt,mul_assoc];refine aB8 ?_ _
 calc
  ∫⁻y in(λz=>x*z) '' W,‖f y‖ₑ^2∂μ
  <=∫⁻y in(λz=>x*z) '' W,δ⁻¹*(‖f y‖ₑ^2*ρ y)∂μ:=by
   refine xD hWm λy hy=>?_
   calc
    ‖f y‖ₑ^2=δ⁻¹*(‖f y‖ₑ^2*δ):=by rw[mul_left_comm,mA hδ hδt,mul_one]
    _<=_:=by gcongr;exact hW y hy
  _=δ⁻¹*∫⁻y in(λz=>x*z) '' W,‖f y‖ₑ^2*ρ y∂μ:=aB9 _ _ (mC.2 hδ)
  _<=_:=by gcongr;exact sK
def j5(n:ℕ)[ChartedSpace (V n) G](ν:Measure G):Submodule ℂ (G->ℂ) where
 carrier:={f| a0 n f/\MemLp f 2 ν}
 add_mem':=λha hb=>⟨rQ ha.1 hb.1,ha.2.add hb.2⟩
 zero_mem':=⟨mdifferentiable_const,MemLp.zero⟩
 smul_mem':=λc _ ha=>⟨rP c ha.1,ha.2.const_smul c⟩
noncomputable def j6(n:ℕ)[ChartedSpace (V n) G](ν:Measure G):j5 n ν→ₗ[ℂ]Lp ℂ 2 ν where
 toFun f:=f.2.2.toLp f.1
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
theorem j7(hM:b7 n μ)(ρ:G->ENNReal)(hρm:Measurable ρ)(hρf:∀x,ρ x≠⊤)(hρ:∀x:G,∃U∈𝓝 x,∃δ:ENNReal,δ≠0/\∀y∈U,δ<=ρ y):∃b:ℕ->G->ℂ,(∀i,a0 n (b i)/\∫⁻y,‖b i y‖ₑ^2*ρ y∂μ<=1)/\(∀i,∫⁻y,‖b i y‖ₑ^2*ρ y∂μ=1\/∀x,b i x=0)/\(∀i j,i≠j->∫y,(ρ y).toReal•(conj (b i y)*b j y)∂μ=0)/\
 (∀f,a0 n f->∫⁻y,‖f y‖ₑ^2*ρ y∂μ<⊤->∃c:ℕ->ℂ,(∀i,c i=∫y,(ρ y).toReal•(conj (b i y)*f y)∂μ)/\∑'i,‖c i‖ₑ^2<=∫⁻y,‖f y‖ₑ^2*ρ y∂μ/\∀x,HasSum (λi=>c i*b i x) (f x))/\
 ∀(x:G)(E:ENNReal),(∀f,a0 n f->∫⁻y,‖f y‖ₑ^2*ρ y∂μ<⊤->‖f x‖ₑ^2<=E*∫⁻y,‖f y‖ₑ^2*ρ y∂μ)->Sq b x<=E:=by
 have:LocallyCompactSpace G:=iC (V n) G;set ν:=μ.withDensity ρ with hν;have:SigmaFinite ν:=SigmaFinite.withDensity_of_ne_top' hρf;have:Fact ((2:ENNReal)≠⊤):=⟨by norm_num⟩;have hI:∀f:G->ℂ,a0 n f->eLpNorm f 2 ν^2=∫⁻y,‖f y‖ₑ^2*ρ y∂μ:=by
  intro f hf;have hc:Continuous f:=rO hf;rw[j3,hν,aC0 μ hρm (hc.measurable.enorm.pow_const 2)];refine xE λy=>?_;simp only[tZ];rw[mul_comm]
 have hmem:∀f:G->ℂ,a0 n f->∫⁻y,‖f y‖ₑ^2*ρ y∂μ<⊤->MemLp f 2 ν:=by
  intro f hf hfin;have hc:Continuous f:=rO hf;refine⟨hc.aestronglyMeasurable,?_⟩;rw[zM];intro h;have h1:=hI f hf;rw[h]at h1;rw[←h1]at hfin;simp at hfin
 have hT:∀f:j5 n ν,lB (‖j6 n ν f‖^2)=∫⁻y,‖f.1 y‖ₑ^2*ρ y∂μ:=by
  intro f;rw[←hI f.1 f.2.1,lR (wT _),ofReal_norm];congr 1;exact Lp.enorm_toLp f.2.2
 have hlt:∀f:j5 n ν,∫⁻y,‖f.1 y‖ₑ^2*ρ y∂μ<⊤:=by
  intro f;rw[←hT];exact mG
 have hreal:∀(x:G)(E:ℝ≥0)(f:j5 n ν),‖f.1 x‖ₑ^2<=E*∫⁻y,‖f.1 y‖ₑ^2*ρ y∂μ->‖f.1 x‖^2<=E*‖j6 n ν f‖^2:=by
  intro x E f h;rw[←hT,j0,←mH,←lO E.coe_nonneg]at h;exact(mI (by positivity)).1 h
 obtain⟨b,hb1,hb0,hb2,hb3⟩:=i9 (j6 n ν);let ev:G->(j5 n ν→ₗ[ℂ]ℂ):=λx=>(qV x).comp (j5 n ν).subtype;have hin:∀f g:j5 n ν,(inner ℂ (j6 n ν f) (j6 n ν g):ℂ)=∫y,(ρ y).toReal•(conj (f.1 y)*g.1 y)∂μ:=by
  intro f g;have h1:∀ᵐy∂ν,(inner ℂ ((j6 n ν f) y) ((j6 n ν g) y):ℂ)=conj (f.1 y)*g.1 y:=by
   filter_upwards[f.2.2.coeFn_toLp,g.2.2.coeFn_toLp]with y hy1 hy2;have e1:(j6 n ν f) y=f.1 y:=hy1;have e2:(j6 n ν g) y=g.1 y:=hy2;rw[e1,e2,RCLike.inner_apply,mul_comm]
  rw[L2.inner_def,aC1 h1];exact integral_withDensity_eq_integral_toReal_smul hρm (aC2 _ λx=>zM.2 (hρf x)) _
 have hone:∀i,∫⁻y,‖(b i).1 y‖ₑ^2*ρ y∂μ=1\/∀x,(b i).1 x=0:=by
  intro i;rcases hb1 i with h| h
  ·left;rw[←hT,h];simp
  ·right;intro x;obtain⟨E,hE⟩:=j4 hM ρ hρf hρ x;have h1:=hE (b i).1 (b i).2.1;rw[←hT,h]at h1;simpa using h1
 refine⟨λi=>(b i).1,λi=>⟨(b i).2.1,?_⟩,hone,
  λi j hij=>(hin (b i) (b j)).symm.trans (hb0 i j hij),?_,?_⟩
 ·rcases hone i with h| h
  ·exact h.le
  ·simp[h]
 ·intro f hf hfin;let f':j5 n ν:=⟨f,hf,hmem f hf hfin⟩;refine⟨λi=>(inner ℂ (j6 n ν (b i)) (j6 n ν f'):ℂ),?_,?_,?_⟩
  ·exact λi=>hin (b i) f'
  ·rw[mK];refine iSup_le λs=>?_;have h1:=hT f';change _=∫⁻y,‖f y‖ₑ^2*ρ y∂μ at h1;rw[←h1];simp only[j0];rw[←mL (λi _=>aA8 _)];exact lP (hb2 f' s)
  ·intro x;obtain⟨E,hE⟩:=j4 hM ρ hρf hρ x;exact(hb3 (ev x) E E.2 (λg=>hreal x E g (hE g.1 g.2.1))).1 f'
 ·intro x E hE;by_cases hEt:E=⊤
  ·rw[hEt];exact le_top
  lift E to ℝ≥0 using hEt
  rw[Sq,mK];refine iSup_le λs=>?_;simp only[j0];rw[←mL (λi _=>aA8 _),←mH];exact lP ((hb3 (ev x) E E.2 (λg=>hreal x E g (hE g.1 g.2.1 (hlt g)))).2 s)
theorem j8(w:G->ℝ)(h1:∀x,1<=w x)(hloc:∀x:G,∃U:Set G,IsOpen U/\x∈U/\∃C:ℝ,∀y∈U,w y<=C)(k:ℕ)(x:G)(ε:ℝ)(hε:0<ε):∃U∈𝓝 x,∀f:G->ℂ,a0 n f->a7 w k 1 f->∀z∈U,‖f z-f x‖<=ε:=by
 have:IsManifold 𝓘(ℂ,V n) 1 G:=IsManifold.of_le (n:=ω) le_top;obtain⟨V',hV',hxV,C,hC⟩:=hloc x;have hC1:1<=C:=(h1 x).trans (hC x hxV);have hM0:0<C ^k:=by positivity
 set e:=extChartAt 𝓘(ℂ,V n) x with he;have hn:e.target∩e.symm⁻¹' V'∈𝓝 (e x):=zJ (extChartAt_target_mem_nhds x) (extChartAt_preimage_mem_nhds (hV'.mem_nhds hxV));obtain⟨r,hr,hball⟩:=sV.1 hn;set δ:=min r (ε*r/(2*C ^k))with hδdef;have hδ:0<δ:=lt_min hr (by positivity);refine⟨e.source∩e⁻¹' sR (e x) δ,zJ (extChartAt_source_mem_nhds x) ((continuousAt_extChartAt x).preimage_mem_nhds (sW _ hδ)),?_⟩;intro f hf hfA z hz;have hx:e.symm (e x)=x:=extChartAt_to_inv x;have hzz:e.symm (e z)=z:=e.left_inv hz.1;have hd:DifferentiableOn ℂ (f∘e.symm) (sR (e x) r):=by
  rw[←xQ];have h2:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ,V n) e.symm e.target:=mdifferentiableOn_extChartAt_symm;exact(rN hf h2).mono λy hy=>(hball hy).1
 have hb:∀y∈sR (e x) r,‖f (e.symm y)‖<=C ^k:=by
  intro y hy;have h3:=hfA (e.symm y);rw[one_mul]at h3;exact h3.trans (aB0 (yQ.trans (h1 _)) (hC _ (hball hy).2) k)
 have hmaps:MapsTo (f∘e.symm) (sR (e x) r) (sQ ((f∘e.symm) (e x)) (2*C ^k)):=by
  intro y hy;rw[sZ,zQ];refine(norm_sub_le _ _).trans ?_;have h4:=hb y hy;have h5:=hb (e x) (sU hr);simp only[qG];linarith
 have hz2:dist (e z) (e x)<δ:=hz.2;have h6:=Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps (tA.2 (hz2.trans_le (zO _ _)));simp only[qG,hx,hzz]at h6;rw[zQ (f z)]at h6;refine h6.trans ?_;have h7:dist (e z) (e x)<=ε*r/(2*C ^k):=hz2.le.trans (zP _ _)
 calc
  2*C ^k/r*dist (e z) (e x)<=2*C ^k/r*(ε*r/(2*C ^k)):=by gcongr
  _=ε:=by field_simp
theorem j9{α ι:Type*}[Finite ι](S:Set α)(φ:α->ι->ℂ)(hb:∀i,∃M:ℝ,∀a∈S,‖φ a i‖<=M)(ε:ℝ)(hε:0<ε):∃t:Set α,t.Finite/\t⊆S/\∀a∈S,∃a'∈t,∀i,‖φ a i-φ a' i‖<ε:=by
 classical
 have:=Fintype.ofFinite ι;choose M hM using hb;have h1:φ '' S⊆sQ 0 (∑i,|M i|):=by
  rintro _ ⟨a,ha,rfl⟩;rw[mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (pH λi _=>aC3 _)];intro i;exact(hM i a ha).trans ((le_abs_self _).trans (oV (f:=λi=>|M i|) (λi _=>aC3 _) (oX i)))
 have h2:TotallyBounded (φ '' S):=(xT (0:ι->ℂ) (∑i,|M i|)).totallyBounded.subset h1;obtain⟨u,huS,huf,hu⟩:=Metric.finite_approx_of_totallyBounded h2 ε hε;obtain⟨t,htS,htf,htu⟩:=(Set.exists_subset_image_finite_and (p:=λv=>v=u)).1 ⟨u,huS,huf,rfl⟩;refine⟨t,htf,htS,λa ha=>?_⟩;have h3:=hu (xX φ ha);simp only[aC4]at h3;obtain⟨y,hy,hay⟩:=h3;rw[←htu]at hy;obtain⟨a',ha',rfl⟩:=hy;refine⟨a',ha',λi=>?_⟩;rw[tA,dist_pi_lt_iff hε]at hay;rw[←zQ];exact hay i
theorem k1(P:PW G μ)(k₁ k:ℕ)(hk:k₁<k)(ε:ℝ)(hε:0<ε):∃t:Set (G->ℂ),t.Finite/\(∀g∈t,a0 n g/\a7 P.w k₁ 1 g)/\∀f,a0 n f->a7 P.w k₁ 1 f->∃g∈t,∀x,‖f x-g x‖<=ε*P.w x^k:=by
 have hw0:∀x,0<=P.w x:=λx=>yQ.trans (P.one_le x);obtain⟨C,hC,hCw⟩:=P.proper (2/ε);have hε3:0<ε/3:=by positivity
 choose U hU hUf using λx:G=>j8 (n:=n) P.w P.one_le P.locBound k₁ x (ε/3) hε3;obtain⟨s,-,hs⟩:=hC.elim_nhds_subcover U (λx _=>hU x);obtain⟨t,htf,htS,ht⟩:=j9 {f:G->ℂ| a0 n f/\a7 P.w k₁ 1 f} (λf(i:s)=>f i.1) (λi=>⟨1*P.w i.1^k₁,λf hf=>hf.2 i.1⟩) (ε/3) hε3;refine⟨t,htf,λg hg=>htS hg,λf hf hfA=>?_⟩;obtain⟨g,hg,hfg⟩:=ht f ⟨hf,hfA⟩;obtain⟨hgH,hgA⟩:=htS hg;refine⟨g,hg,λx=>?_⟩;by_cases hx:P.w x<=2/ε
 ·have h1:=hs (hCw hx);simp only[aC4]at h1;obtain⟨i,hi,hxi⟩:=h1;have h2:=hUf i f hf hfA x hxi;have h3:=hUf i g hgH hgA x hxi;have h4:=(hfg ⟨i,hi⟩).le;simp only[]at h4;have h5:f x-g x=(f x-f i)+(f i-g i)-(g x-g i):=by ring
  have h6:‖f x-g x‖<=ε:=by
   rw[h5];refine(norm_sub_le _ _).trans ?_;have h7:=zC (f x-f i) (f i-g i);linarith
  exact h6.trans (aC5 hε.le (yI (P.one_le x)))
 ·push Not at hx
  have h1:=hfA x;have h2:=hgA x;rw[one_mul]at h1 h2;have h3:2<=ε*P.w x:=by
   rw[aB2 hε]at hx;linarith
  have h4:0<=P.w x^k₁:=aC6 (hw0 x) _
  calc
   ‖f x-g x‖<=‖f x‖+‖g x‖:=norm_sub_le _ _
   _<=2*P.w x^k₁:=by linarith
   _<=(ε*P.w x)*P.w x^k₁:=wS h3 h4
   _=ε*P.w x^(k₁+1):=by ring
   _<=ε*P.w x^k:=by
    gcongr
    ·exact P.one_le x
    ·exact hk
theorem k2(f:G->ℂ)(hf:a0 n f)(u:G)(c:ℂ):a0 n (λz=>c*f (u*z)):=by
 have h1:MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λz:G=>u*z):=(xP (I:=𝓘(ℂ,V n)) (n:=ω) (a:=u)).mdifferentiable (by simp);exact rP c (rM hf h1)
theorem k3(f:G->ℂ)(hf:a0 n f)(y:G):a0 n (λu=>f (u⁻¹*y)):=by
 have h1:MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λu:G=>u⁻¹*y):=(((contMDiff_inv 𝓘(ℂ,V n) ω).mul contMDiff_const)).mdifferentiable (by simp);exact rM hf h1
theorem k4(P:PW G μ)(hN:c3 n P.w):∃k₀:ℕ,∀k≥k₀,∀M:ℝ,∃K:Set G,IsCompact K/\∀x,(∀f,a0 n f->a7 P.w k 1 f->‖f x‖<=M)->x∈K:=by
 obtain⟨k₁,η,K,hη,hK,hY⟩:=hN;refine⟨k₁+1,λk hk M0=>?_⟩;have hw0:∀x,0<P.w x:=λx=>aC7.trans_le (P.one_le x);have hwk:∀x,P.w x^k₁<=P.w x^k:=λx=>yH (P.one_le x) (by omega);set M:=max M0 1 with hMdef;have hM1:1<=M:=le_max_right _ _;set ε:=η/(4*M^2)with hεdef;have hε:0<ε:=by positivity
 obtain⟨t,htf,htS,ht⟩:=k1 (n:=n) P k₁ k (by omega) ε hε;set Z:={x:G| ∀f,a0 n f->a7 P.w k 1 f->‖f x‖<=M} with hZ;have hscale:∀x∈Z,∀(f:G->ℂ)(A:ℝ),0<A->a0 n f->(∀u,‖f u‖<=A*P.w u^k)->‖f x‖<=A*M:=by
  intro x hx f A hA hf hfA;have h1:=hx (λz=>((A:ℂ)⁻¹)*f z) (rP _ hf) (by
   intro u;rw[zE,aC8,iF,uP,abs_of_pos hA,one_mul,yT hA];exact hfA u);rw[zE,aC8,iF,uP,abs_of_pos hA,yT hA]at h1;exact h1
 have:=htf.to_subtype;obtain⟨s,hsf,hsZ,hs⟩:=j9 Z (λx(g:t)=>g.1 x)
  (λg=>⟨M,λx hx=>hx g.1 (htS g.1 g.2).1 (λu=>((htS g.1 g.2).2 u).trans (by rw[one_mul,one_mul];exact hwk u))⟩) ε hε;refine⟨⋃x∈s,(λz=>x*z) '' K,hsf.isCompact_biUnion λx _=>hK.image (wX.mul aB7),?_⟩;intro y hy0;have hy:y∈Z:=λf hf hfA=>(hy0 f hf hfA).trans (le_max_left _ _);obtain⟨x,hxs,hxy⟩:=hs y hy;have hx:x∈Z:=hsZ hxs;refine yC.2 ⟨x,hxs,x⁻¹*y,?_,by simp⟩;have hD:∀g,a0 n g->a7 P.w k₁ 1 g->‖g y-g x‖<=3*ε*M:=by
  intro g hg hgA;obtain⟨h,hht,hgh⟩:=ht g hg hgA;have hd:a0 n (λz=>g z-h z):=rR hg (htS h hht).1;have h1:=hscale x hx _ ε hε hd hgh;have h2:=hscale y hy _ ε hε hd hgh;have h3:=(hxy ⟨h,hht⟩).le;simp only[]at h1 h2 h3;have h5:g y-g x=(g y-h y)+(h y-h x)-(g x-h x):=by ring
  rw[h5];refine(norm_sub_le _ _).trans ?_;have h7:=zC (g y-h y) (h y-h x);nlinarith
 refine hY _ λf hf hfA=>?_;have hF:∀u,‖f (u⁻¹*y)-f (u⁻¹*x)‖<=(3*ε*M)*P.w u^k:=by
  intro u;have hc:0<P.w u^k₁:=pow_pos (hw0 u) _;have h1:=hD (λz=>((P.w u^k₁:ℝ):ℂ)⁻¹*f (u⁻¹*z)) (k2 f hf _ _) (by
   intro z;rw[zE,aC8,iF,uP,abs_of_pos hc,one_mul,yT hc,←mul_pow];refine(hfA _).trans ?_;rw[one_mul];refine aB0 (hw0 _).le ?_ _;have h2:=P.mul_le u⁻¹ z;rwa[P.inv]at h2);rw[←mul_sub,zE,aC8,iF,uP,abs_of_pos hc,yT hc,mul_comm]at h1;exact h1.trans (yZ (hwk u) (by positivity))
 have h1:=hscale x hx (λu=>f (u⁻¹*y)-f (u⁻¹*x)) (3*ε*M) (by positivity) (rR (k3 f hf y) (k3 f hf x)) hF;simp only[yL]at h1;refine h1.trans_lt ?_;have h2:3*ε*M*M=3/4*η:=by
  rw[hεdef];field_simp
 rw[h2];linarith
theorem k5(c d:ℕ->ℂ)(z:ℂ)(h:HasSum (λi=>c i*d i) z):‖z‖ₑ^2<=(∑'i,‖c i‖ₑ^2)*∑'i,‖d i‖ₑ^2:=by
 have key:Tendsto (λs:Finset ℕ=>∑i∈s,c i*d i) atTop (𝓝 z):=by simpa only[HasSum,SummationFilter.unconditional_filter]using h
 have h2:Tendsto (λs:Finset ℕ=>‖∑i∈s,c i*d i‖ₑ^2) atTop (𝓝 (‖z‖ₑ^2)):=(((lK 2).comp xB).tendsto z).comp key;refine le_of_tendsto' h2 λs=>?_;have h3:‖∑i∈s,c i*d i‖^2<=(∑i∈s,‖c i‖^2)*∑i∈s,‖d i‖^2:=by
  refine(aB0 (wT _) (aC9 _ _) 2).trans ?_;simp only[zE];exact pI s _ _
 calc
  ‖∑i∈s,c i*d i‖ₑ^2=lB (‖∑i∈s,c i*d i‖^2):=j0 _
  _<=lB ((∑i∈s,‖c i‖^2)*∑i∈s,‖d i‖^2):=lP h3
  _=(∑i∈s,‖c i‖ₑ^2)*∑i∈s,‖d i‖ₑ^2:=by
   simp only[j0];rw[lO (pH λi _=>aA8 _),mL (λi _=>aA8 _),mL (λi _=>aA8 _)]
  _<=_:=aD0 (mM s) (mM s)
theorem k6(z:ℂ)(A:ENNReal)(hA:A≠⊤)(h:‖z‖ₑ^2<=A):‖z‖^2<=A.toReal:=by
 rw[j0]at h;exact(ENNReal.ofReal_le_iff_le_toReal hA).1 h
theorem k7(P:PW G μ)(hM:b7 n μ)(N:ℕ):∃C:ℝ≥0,∀f:G->ℂ,a0 n f->∀x,‖f x‖ₑ^2<=C*lB (P.w x^N)*∫⁻y,‖f y‖ₑ^2*lB ((P.w y^N)⁻¹)∂μ:=by
 have hw0:∀x,0<P.w x:=λx=>aC7.trans_le (P.one_le x);obtain⟨U,hU,h1U,A,hA⟩:=P.locBound 1;have hA1:1<=A:=(P.one_le 1).trans (hA 1 h1U);have hA0:0<A:=aC7.trans_le hA1;obtain⟨W,hWU,hWc,-,c,hc⟩:=hM U (hU.mem_nhds h1U);refine⟨c*(A^N).toNNReal,λf hf x=>(hc f hf x).trans ?_⟩;have hcm:Continuous (λz:G=>x*z):=wX.mul aB7;have hWm:MeasurableSet ((λz=>x*z) '' W):=(hWc.image hcm).measurableSet;have hB:lB (A^N)*lB (P.w x^N)≠⊤:=lL lE lE;rw[lZ,mul_assoc,mul_assoc,←mul_assoc ((A^N).toNNReal:ENNReal)];refine aB8 ?_ _;change _<=lB (A^N)*lB (P.w x^N)*_
 calc
  ∫⁻y in(λz=>x*z) '' W,‖f y‖ₑ^2∂μ
  <=∫⁻y in(λz=>x*z) '' W,(lB (A^N)*lB (P.w x^N))*(‖f y‖ₑ^2*lB ((P.w y^N)⁻¹))∂μ:=by
   refine xD hWm λy hy=>?_;obtain⟨z,hz,rfl⟩:=hy;have h1:1<=lB (A^N)*lB (P.w x^N)*lB ((P.w (x*z)^N)⁻¹):=by
    rw[←lO (by positivity),
     ←lO (yS (by positivity) (aC6 (hw0 x).le _)),
     ←mN];refine lP ?_;rw[←aD1,one_le_div (pow_pos (hw0 _) _),←mul_pow];refine aB0 (hw0 _).le ?_ _;rw[mul_comm A];exact(P.mul_le x z).trans (yZ (hA z (hWU hz)) (hw0 x).le)
   calc
    ‖f (x*z)‖ₑ^2=1*‖f (x*z)‖ₑ^2:=(one_mul _).symm
    _<=_:=xO h1 _
    _=_:=by ring
  _=(lB (A^N)*lB (P.w x^N))*∫⁻y in(λz=>x*z) '' W,‖f y‖ₑ^2*lB ((P.w y^N)⁻¹)∂μ:=aB9 _ _ hB
  _<=_:=by gcongr;exact sK
theorem k8(P:PW G μ)(hM:b7 n μ)(hN:c3 n P.w)(k₁:ℕ):∃k₁'≥k₁,Nonempty (c5 n P.w k₁'):=by
 have hw0:∀x,0<P.w x:=λx=>aC7.trans_le (P.one_le x);obtain⟨k₀,hk₀⟩:=k4 P hN;obtain⟨s,hs⟩:=P.integ;set m:=max k₁ k₀ with hm;set N:=2*m+s with hNdef;set I:=∫⁻x,lB ((P.w x^s)⁻¹)∂μ with hI;have hρ:∀x:G,∃U∈𝓝 x,∃δ:ENNReal,δ≠0/\∀y∈U,δ<=lB ((P.w y^N)⁻¹):=by
  intro x;obtain⟨U,hU,hxU,C,hC⟩:=P.locBound x;have hC0:0<C:=(hw0 x).trans_le (hC x hxU);refine⟨U,hU.mem_nhds hxU,lB ((C ^N)⁻¹),?_,λy hy=>?_⟩
  ·exact(mO.2 (by positivity)).ne'
  ·exact lP (inv_anti₀ (pow_pos (hw0 y) _) (aB0 (hw0 y).le (hC y hy) _))
 obtain⟨b,hb1,-,-,hb2,hb3⟩:=j7 hM (λx=>lB ((P.w x^N)⁻¹)) (P.meas.pow_const N).inv.ennreal_ofReal (λx=>lE) hρ;obtain⟨C₁,hC₁⟩:=k7 P hM N;obtain⟨C₂,hC₂⟩:=k7 P hM (N+s);have hSq:∀x,Sq b x<=C₁*lB (P.w x^N):=
  λx=>hb3 x _ λf hf _=>hC₁ f hf x;set J:ℕ->ENNReal:=λi=>
  ∫⁻y,‖b i y‖ₑ^2*lB ((P.w y^(N+s))⁻¹)∂μ with hJdef;have hJ:∑'i,J i<=C₁*I:=by
  have hme:∀i,AEMeasurable (λy=>‖b i y‖ₑ^2*lB ((P.w y^(N+s))⁻¹)) μ:=λi=>
   (((rO (hb1 i).1).measurable.enorm.pow_const 2).mul
     (P.meas.pow_const _).inv.ennreal_ofReal).aemeasurable;have hts:∑'i,J i=∫⁻y,∑'i,‖b i y‖ₑ^2*lB ((P.w y^(N+s))⁻¹)∂μ:=(yW hme).symm;rw[hts,hI,←aB9 _ _ lM];refine xJ λy=>?_;simp only[];rw[lT]
  calc
   Sq b y*lB ((P.w y^(N+s))⁻¹)
   <=C₁*lB (P.w y^N)*lB ((P.w y^(N+s))⁻¹):=xO (hSq y) _
   _=C₁*lB ((P.w y^s)⁻¹):=by
    rw[mul_assoc,←lO (aC6 (hw0 y).le _)];congr 2;have h1:P.w y^N≠0:=aD2 _ (hw0 y).ne';rw[pow_add (P.w y) N s,mul_inv,←mul_assoc,wM h1,one_mul]
 have hJs:∑'i,(C₂:ENNReal)*J i≠⊤:=by
  rw[mP];exact lL lM (aB6 (lL lM hs.ne) hJ)
 have hJi:∀i,(C₂:ENNReal)*J i≠⊤:=mR hJs;have hdom:∀f:G->ℂ,a0 n f->a7 P.w m 1 f->∀x,‖f x‖ₑ^2<=I*Sq b x:=by
  intro f hf hfA x;have h1:∫⁻y,‖f y‖ₑ^2*lB ((P.w y^N)⁻¹)∂μ<=I:=by
   refine xJ λy=>?_;simp only[j0];rw[←lO (aA8 _)];refine lP ?_;have h2:=hfA y;rw[one_mul]at h2;have h3:‖f y‖^2<=(P.w y^m)^2:=aB0 (wT _) h2 2
   calc
    ‖f y‖^2*(P.w y^N)⁻¹<=(P.w y^m)^2*(P.w y^N)⁻¹:=
     wS h3 (aD3.2 (aC6 (hw0 y).le _))
    _=(P.w y^s)⁻¹:=by
     have h4:=(hw0 y).ne';rw[hNdef,pow_add,←pow_mul,mul_comm m 2];field_simp
  obtain⟨c,-,hc,hcs⟩:=hb2 f hf (h1.trans_lt hs);exact(k5 c (λi=>b i x) (f x) (hcs x)).trans (xO (hc.trans h1) _)
 refine⟨m,le_max_left _ _,⟨{
  a:=b
  hol:=λi=>(hb1 i).1
  k:=N+s
  c:=λi=>√((C₂*J i).toReal)
  c_nonneg:=λi=>uQ _
  c_sum:=?_
  bound:=?_
  proper:=?_
  B:=I.toNNReal
  dom:=?_}⟩⟩
 ·simp only[uR mS];exact mU hJs
 ·intro i x;have hW1:1<=P.w x^(N+s):=yI (P.one_le x);have h1:=hC₂ (b i) (hb1 i).1 x;have h2:(C₂:ENNReal)*lB (P.w x^(N+s))*J i=C₂*J i*lB (P.w x^(N+s)):=by ring
  have h3:=k6 _ _ (lL (hJi i) lE) (h1.trans_eq h2);rw[mV (a:=C₂*J i),mX (by linarith)]at h3;have h4:0<=(C₂*J i).toReal:=mS;refine(aD4 (wT _) (yS (uQ _) (by linarith)) aB5).1 ?_;rw[mul_pow,uR h4];refine h3.trans (yZ ?_ h4);nlinarith
 ·intro R;obtain⟨K,hK,hKx⟩:=hk₀ m (le_max_right _ _) (√((I*R).toReal));refine⟨K,hK,λx hx=>hKx x λf hf hfA=>?_⟩;have h1:‖f x‖ₑ^2<=I*R:=(hdom f hf hfA x).trans (aB8 hx _);have h2:=k6 _ _ (lL hs.ne lM) h1;exact(le_abs_self _).trans (Real.abs_le_sqrt h2)
 ·intro f hf hfA x;rw[lF hs.ne];exact hdom f hf hfA x
end
section
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][ChartedSpace (V n) G][LieGroup 𝓘(ℂ,V n) ω G][MeasurableSpace G][BorelSpace G]{μ:Measure G}[μ.IsHaarMeasure]
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma k9(P:PW G μ){f:G->ℂ}(hf:a0 n f){k:ℕ}{C:ℝ}(h:a7 P.w k C f):expType (n:=n) f:=by
 have hw:∀x,0<=P.w x^k:=λx=>aC6 (by linarith[P.one_le x]) _;have hm:(1:ℝ)<= max 1 C:=le_max_left _ _;refine⟨hf,⟨λx=>max 1 C*P.w x^k,λx=>?_,λx y=>?_,λx=>?_⟩,
  λx=>?_⟩
 ·exact yY hm (yI (P.one_le x))
 ·have h1:P.w (x*y)^k<=P.w x^k*P.w y^k:=by
   rw[←mul_pow];exact aB0 (by linarith[P.one_le (x*y)]) (P.mul_le x y) k
  calc
   max 1 C*P.w (x*y)^k<= max 1 C*(P.w x^k*P.w y^k):=
    yZ h1 (by linarith)
   _<=(max 1 C*max 1 C)*(P.w x^k*P.w y^k):=wS (by nlinarith) (yS (hw x) (hw y))
   _=max 1 C*P.w x^k*(max 1 C*P.w y^k):=by ring
 ·obtain⟨U,hU,hxU,C',hC'⟩:=P.locBound x;refine⟨U,hU,hxU,max 1 C*C'^k,λy hy=>?_⟩;exact yZ (aB0 (by linarith[P.one_le y]) (hC' y hy) k) (by linarith)
 ·exact(h x).trans (wS (le_max_right _ _) (hw x))
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][BorelSpace G][μ.IsHaarMeasure] in
lemma l0(P:PW G μ){K:Set G}(hK:IsCompact K):∃M:ℝ≥0,1<=M/\∀x∈K,P.w x<=M:=by
 choose U hU hx C hC using P.locBound;obtain⟨t,-,ht⟩:=hK.elim_nhds_subcover U (λx _=>(hU x).mem_nhds (hx x));refine⟨1+∑x∈t,(C x).toNNReal,aD5,λy hy=>?_⟩;obtain⟨x,hxt,hyx⟩:=yC.1 (ht hy);have h1:(C x).toNNReal<=∑x∈t,(C x).toNNReal:=oV (f:=λx=>(C x).toNNReal) (λ_ _=>zero_le) hxt;have h2:((C x).toNNReal:ℝ)<=((∑x∈t,(C x).toNNReal:ℝ≥0):ℝ):=by exact_mod_cast h1
 have h3:=(hC x y hyx).trans (uS (C x));rw[NNReal.coe_add,NNReal.coe_one];linarith
lemma l1(z:ℂ):‖z‖ₑ^2=lB (‖z‖^2):=by rw[lR (wT _),ofReal_norm]
lemma l2{z:ℂ}{t:ℝ}(ht:0<=t):‖z‖ₑ^2<=lB (t^2)↔‖z‖<=t:=by
 rw[l1,mI (by positivity)];exact aD4 (wT _) ht aB5
omit[SecondCountableTopology G][μ.IsHaarMeasure] in
lemma l3{f:G->ℂ}{W A:Set G}{c:ℝ≥0}{x:G}{D:G->ENNReal}{E:ENNReal}(hE0:E≠0)(hEt:E≠⊤)(hW:IsCompact W)(hf:‖f x‖ₑ^2<=c*∫⁻y in(λz=>x*z) '' W,‖f y‖ₑ^2∂μ)(hA:∀z∈W,x*z∈A)(hD:∀z∈W,D (x*z)<=E):‖f x‖ₑ^2<=c*(E*∫⁻y in A,‖f y‖ₑ^2/D y∂μ):=by
 refine hf.trans (aB8 ?_ _);have hc:IsCompact ((λz=>x*z) '' W):=hW.image (yK x)
 calc
  ∫⁻y in(λz=>x*z) '' W,‖f y‖ₑ^2∂μ
  <=∫⁻y in(λz=>x*z) '' W,E*(‖f y‖ₑ^2/D y)∂μ:=by
   refine xD hc.measurableSet ?_;rintro _ ⟨z,hz,rfl⟩
   calc
    ‖f (x*z)‖ₑ^2=E*(‖f (x*z)‖ₑ^2/E):=
     (mY hE0 hEt).symm
    _<=_:=aB8 (mZ (hD z hz) _) _
  _=E*∫⁻y in(λz=>x*z) '' W,‖f y‖ₑ^2/D y∂μ:=aB9 _ _ hEt
  _<=_:=by
   refine aB8 (xV ?_) _;rintro _ ⟨z,hz,rfl⟩;exact hA z hz
def l4(w:G->ℝ)(D:G->ENNReal):Prop:=∃(k:ℕ)(C:ℝ≥0),∀x,D x<=C*lB (w x)^k
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][BorelSpace G][μ.IsHaarMeasure] in
lemma l5(P:PW G μ)(x:G):1<=lB (P.w x):=nA.2 (P.one_le x)
omit[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G] in
lemma l6(w:G->ℝ)(C:ℝ≥0):l4 w (λ_=>(C:ENNReal)):=⟨0,C,λx=>by simp⟩
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][BorelSpace G][μ.IsHaarMeasure] in
lemma l7(P:PW G μ){D E:G->ENNReal}(hD:l4 P.w D)(hE:l4 P.w E):l4 P.w (λx=>D x+E x):=by
 obtain⟨k,C,h⟩:=hD;obtain⟨l,C',h'⟩:=hE;refine⟨k+l,C+C',λx=>?_⟩;rw[nB,add_mul];exact add_le_add ((h x).trans (aB8 (yH (l5 P x) (tR k l)) _)) ((h' x).trans (aB8 (yH (l5 P x) (tS l k)) _))
omit[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G] in
lemma l8{w:G->ℝ}{D E:G->ENNReal}(hD:l4 w D)(hE:l4 w E):l4 w (λx=>D x*E x):=by
 obtain⟨k,C,h⟩:=hD;obtain⟨l,C',h'⟩:=hE;refine⟨k+l,C*C',λx=>?_⟩;rw[lZ,pow_add,mul_mul_mul_comm];exact aD0 (h x) (h' x)
omit[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G] in
lemma l9{w:G->ℝ}{D:G->ENNReal}(hD:l4 w D)(N:ℕ):l4 w (λx=>D x^N):=by
 induction N with
 | zero=>simpa using l6 w 1
 | succ N ih=>simpa[yG]using l8 ih hD
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][BorelSpace G][μ.IsHaarMeasure] in
lemma m0(P:PW G μ){ι:Type*}(s:Finset ι){D:ι->G->ENNReal}(h:∀i,l4 P.w (D i)):l4 P.w (λx=>∑i∈s,D i x):=by
 classical
 induction s using oZ with
 | empty=>simpa using l6 P.w 0
 | insert i s hi ih=>simpa[pB hi]using l7 P (h i) ih
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][BorelSpace G][μ.IsHaarMeasure] in
lemma m3(P:PW G μ){f:G->ℂ}{k:ℕ}{C:ℝ}(h:a7 P.w k C f)(x:G):‖f x‖ₑ^2<=lB (C ^2)*lB (P.w x)^(2*k):=by
 have hw:0<=P.w x:=by linarith[P.one_le x]
 have hC:0<=C*P.w x^k:=(wT _).trans (h x);refine((l2 hC).2 (h x)).trans (yV ?_);rw[mul_pow,lO (by positivity),←pow_mul,mul_comm k 2,lR hw]
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma m4(P:PW G μ){f:G->ℂ}(hf:expType (n:=n) f):∃(k:ℕ)(C:ℝ),a7 P.w k C f:=by
 obtain⟨-,v,hv⟩:=hf;obtain⟨k,C,h⟩:=P.dom v;exact⟨k,C,λx=>(hv x).trans (h x)⟩
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma m5(P:PW G μ){f:G->ℂ}(hf:expType (n:=n) f):l4 P.w (λx=>‖f x‖ₑ^2):=by
 obtain⟨k,C,h⟩:=m4 P hf;exact⟨2*k,(C ^2).toNNReal,m3 P h⟩
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma m6(P:PW G μ){J:ℕ}{t:Fin J->G->ℂ}(ht:∀j,expType (n:=n) (t j)):l4 P.w (Th t):=by
 have h:=l7 P (l6 P.w 1) (m0 P pJ (λj=>m5 P (ht j)));simp only[nC]at h;exact h
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][BorelSpace G][μ.IsHaarMeasure] in
lemma m7(P:PW G μ){D:G->ENNReal}(hD:l4 P.w D):a8 D:=by
 intro x;obtain⟨k,C,h⟩:=hD;obtain⟨U,hU,hxU,C',hC'⟩:=P.locBound x;refine⟨U,hU,hxU,C*C'.toNNReal^k,λy hy=>(h y).trans ?_⟩;rw[lZ,lX];exact aB8 (aD6 (lP (hC' y hy)) k) _
omit[T2Space G][SecondCountableTopology G][BorelSpace G][μ.IsHaarMeasure] in
lemma m8(P:PW G μ){D:G->ENNReal}(hD:l4 P.w D){K:Set G}(hK:IsCompact K):∃C:ℝ≥0,1<=C/\∀x∈K,D x<=C:=by
 obtain⟨k,C,h⟩:=hD;obtain⟨M,-,hM⟩:=l0 P hK;refine⟨1+C*M^k,aD5,λx hx=>(h x).trans ?_⟩;rw[nB,lZ,lX];refine yU (aB8 (aD6 ?_ k) _) aD7;rw[←mH];exact lP (hM x hx)
theorem m9(P:PW G μ)(hM:b7 n μ)(k:ℕ)(C:ℝ≥0):∃A:ℝ≥0,∀(f:G->ℂ)(D:G->ENNReal),a0 n f->(∀x,D x<=C*lB (P.w x)^k)->∀x,‖f x‖ₑ^2<=A*lB (P.w x)^k*∫⁻y,‖f y‖ₑ^2/D y∂μ:=by
 obtain⟨W,-,hWc,-,c,hc⟩:=hM univ aD8;obtain⟨M,hM1,hMb⟩:=l0 P hWc;refine⟨c*((C+1)*M^k),λf D hf hD x=>?_⟩;have hM0:(M:ENNReal)≠0:=by
  have:M≠0:=by
   rintro rfl;exact absurd hM1 (by simp)
  exact_mod_cast this
 have hw0:lB (P.w x)≠0:=(aC7.trans_le (l5 P x)).ne';have hE0:((C:ENNReal)+1)*(M*lB (P.w x))^k≠0:=xY (by simp) (aD2 _ (xY hM0 hw0));have hEt:((C:ENNReal)+1)*(M*lB (P.w x))^k≠⊤:=lL (by simp) (nE (lL lM lE));have hDE:∀z∈W,D (x*z)<=((C:ENNReal)+1)*(M*lB (P.w x))^k:=by
  intro z hz;refine(hD _).trans (aD0 aD5 (aD6 ?_ k));rw[←mH,←lO (tK M)];refine lP ((P.mul_le x z).trans ?_);rw[mul_comm];exact wS (hMb z hz) (by linarith[P.one_le x])
 have h:=l3 (μ:=μ) (A:=univ) (D:=D) hE0 hEt hWc (hc f hf x) (λ_ _=>zB _) hDE;rw[sL]at h;refine h.trans (yV ?_);push_cast;rw[mul_pow];ring
theorem n0(P:PW G μ)(hM:b7 n μ)(k:ℕ)(C:ℝ≥0):∃A:ℝ≥0,∀(f:G->ℂ)(D:G->ENNReal),a0 n f->(∀x,D x<=C*lB (P.w x)^k)->∫⁻y,‖f y‖ₑ^2/D y∂μ<⊤->a7 P.w k (uT (A*(∫⁻y,‖f y‖ₑ^2/D y∂μ).toReal)) f/\expType (n:=n) f:=by
 obtain⟨A,hA⟩:=m9 (n:=n) P hM k C;refine⟨A,λf D hf hD hI=>?_⟩;have key:a7 P.w k (uT (A*(∫⁻y,‖f y‖ₑ^2/D y∂μ).toReal)) f:=by
  intro x;have hw:1<=P.w x^k:=yI (P.one_le x);rw[←l2 (by positivity)];refine(hA f D hf hD x).trans ?_;set I:=∫⁻y,‖f y‖ₑ^2/D y∂μ;rw[←nF hI.ne,←mH,
   ←lR (by linarith[P.one_le x]),←lO (by positivity),
   ←lO (by positivity),mX mS];refine lP ?_;rw[mul_pow,uR (by positivity)];have h0:0<=(A:ℝ)*I.toReal:=by positivity
  nlinarith[yZ hw (yS h0 (yQ.trans hw))]
 exact⟨key,k9 P hf key⟩
omit[IsTopologicalGroup G][SecondCountableTopology G] in
lemma n3{K:Set G}(hK:IsCompact K){h:G->ℂ}(hh:Continuous h):∫⁻x in K,‖h x‖ₑ^2∂μ<⊤:=by
 have:=aD9 (μ:=μ) hK.measure_lt_top.ne hK (f:=λx=>‖h x‖₊^2) (by fun_prop);refine lt_of_eq_of_lt (xE λx=>?_) this;rw[lX];rfl
omit[IsTopologicalGroup G][SecondCountableTopology G] in
lemma n4{K:Set G}(hK:IsCompact K){h:G->ℂ}(hh:Continuous h){D D':G->ENNReal}(h1:∀x,1<=D x)(h2:∀x,D' x<=D x)(h3:∫⁻x in Kᶜ,‖h x‖ₑ^2/D' x∂μ<⊤):∫⁻x,‖h x‖ₑ^2/D x∂μ<⊤:=by
 rw[←aE0 _ hK.measurableSet];refine nG.2 ⟨?_,yP (xJ λx=>mZ (h2 x) _) h3⟩;refine yP (xJ λx=>?_) (n3 (μ:=μ) hK hh);exact(mZ (h1 x) _).trans_eq (div_one _)
lemma n5(B:ℝ≥0){δ:ℝ}(hδ:0<δ):∃N:ℕ,(B:ENNReal)*((4:ENNReal)^N)⁻¹<=lB (δ^2):=by
 obtain⟨N,hN⟩:=yO ((B:ℝ)/δ^2) (by norm_num:(1:ℝ)<4);refine⟨N,?_⟩;have e:((4:ENNReal)^N)⁻¹=lB (((4:ℝ)^N)⁻¹):=by
  rw[nH (by positivity),lR (by norm_num),ENNReal.ofReal_ofNat]
 rw[e,←mH,←lO (tK B)];refine lP ?_;rw[aB2 (by positivity)]at hN;rw[←aD1,aE1 (by positivity)];linarith
lemma n6(hH:b8 n G μ){J:ℕ}{t:Fin J->G->ℂ}(ht:∀j,a0 n (t j)){K O:Set G}(hK:IsCompact K)(hO:IsOpen O)(hKO:K⊆O)(hOc:IsCompact (closure O))(himm:∀x∈closure O\interior K,a9 n t x){a:ℕ->G->ℂ}(ha:∀i,a0 n (a i))(hab:a8 (Sq a)){F:G->ℂ}(hF:a0 n F){σ:ℝ≥0}(hσ:0<σ)(hS:∀x∈O\K,4*(σ:ENNReal)<=Sq a x){W:Set G}(hW:IsCompact W){c:ℝ≥0}
 (hc:∀f:G->ℂ,a0 n f->∀x:G,‖f x‖ₑ^2<=c*∫⁻y in(λz=>x*z) '' W,‖f y‖ₑ^2∂μ)
 {T:ℝ≥0}(hT:1<=T):
 ∃B:ℝ≥0,∀N:ℕ,∃h:G->ℂ,a0 n h/\∫⁻x in Kᶜ,‖h x‖ₑ^2/(Sq a x^N*Th t x)∂μ<⊤/\
  (∀x,(∀z∈W,x*z∈K)->(∀z∈W,Sq a (x*z)<=σ)->(∀z∈W,Th t (x*z)<=T)->‖h x-F x‖ₑ^2<=B*((4:ENNReal)^N)⁻¹)/\
  (∀x,(∀z∈W,x*z∈Kᶜ)->(∀z∈W,Sq a (x*z)<=σ)->(∀z∈W,Th t (x*z)<=T)->‖h x‖ₑ^2<=B*((4:ENNReal)^N)⁻¹):=by
 obtain⟨C,-,hC⟩:=hH J t ht K O hK hO hKO hOc himm;have hI:∫⁻x in closure O,‖F x‖ₑ^2∂μ<⊤:=n3 hOc hF.continuous;set I:=∫⁻x in closure O,‖F x‖ₑ^2∂μ with hIdef;refine⟨c*T*C*I.toNNReal,λN=>?_⟩;obtain⟨h,hh,hb⟩:=hC a ha hab N F hF;have hσ0:(σ:ENNReal)≠0:=by exact_mod_cast hσ.ne'
 have hσN:(σ:ENNReal)^N≠0:=aD2 _ hσ0;have hσN':(σ:ENNReal)^N≠⊤:=nE lM;have h4:(4:ENNReal)^N≠0:=aD2 _ (by norm_num);have h4':(4:ENNReal)^N≠⊤:=nE (by norm_num);have hq:(((4:ENNReal)*σ)^N)⁻¹=((4:ENNReal)^N)⁻¹*((σ:ENNReal)^N)⁻¹:=by rw[mul_pow,nI (tW h4) (tW h4')]
 have hq':(((4:ENNReal)*σ)^N)⁻¹≠⊤:=by
  rw[hq];exact lL (mC.2 h4) (mC.2 hσN)
 have hR:∫⁻x in O\K,‖F x‖ₑ^2/(Sq a x^N*Th t x)∂μ<=(((4:ENNReal)*σ)^N)⁻¹*I:=by
  calc
   ∫⁻x in O\K,‖F x‖ₑ^2/(Sq a x^N*Th t x)∂μ
   <=∫⁻x in O\K,(((4:ENNReal)*σ)^N)⁻¹*‖F x‖ₑ^2∂μ:=by
    refine xD (hO.measurableSet.diff hK.measurableSet) λx hx=>?_;rw[mul_comm _ (‖F x‖ₑ^2),←aD1];refine mZ ?_ _
    calc
     ((4:ENNReal)*σ)^N<=Sq a x^N*1:=by
      rw[mul_one];exact aD6 (hS x hx) N
     _<=_:=aB8 aD5 _
   _=(((4:ENNReal)*σ)^N)⁻¹*∫⁻x in O\K,‖F x‖ₑ^2∂μ:=aB9 _ _ hq'
   _<=_:=aB8 (xV (sdiff_subset.trans aE2)) _
 have hb':=hb.trans (aB8 hR (C:ENNReal));have hfinal:∀A:ENNReal,A<=C*((((4:ENNReal)*σ)^N)⁻¹*I)->c*(((σ:ENNReal)^N*T)*A)<=((c*T*C*I.toNNReal:ℝ≥0):ENNReal)*((4:ENNReal)^N)⁻¹:=by
  intro A hA;refine(aB8 (aB8 hA _) _).trans (yV ?_);rw[hq];push_cast;rw[lF hI.ne]
  calc
   (c:ENNReal)*((σ:ENNReal)^N*T*(C*(((4:ENNReal)^N)⁻¹*((σ:ENNReal)^N)⁻¹*I)))
   =((σ:ENNReal)^N*((σ:ENNReal)^N)⁻¹)*(c*T*C*I*((4:ENNReal)^N)⁻¹):=by ring
   _=_:=by rw[nJ hσN hσN',one_mul]
 have hT0:(T:ENNReal)≠0:=by
  have:T≠0:=(aC7.trans_le hT).ne';exact_mod_cast this
 have hE0:(σ:ENNReal)^N*T≠0:=xY hσN hT0;have hEt:(σ:ENNReal)^N*T≠⊤:=lL hσN' lM;refine⟨h,hh,?_,λx h1 h2 h3=>?_,λx h1 h2 h3=>?_⟩
 ·refine yP (aD7.trans hb') ?_;exact lV nK (lV hq'.lt_top hI)
 ·refine(l3 (D:=λx=>Sq a x^N*Th t x) (f:=λx=>h x-F x) hE0 hEt hW (hc _ (hh.sub hF) x) h1
   λz hz=>aD0 (aD6 (h2 z hz) N) (h3 z hz)).trans ?_;exact hfinal _ (aD5.trans hb')
 ·refine(l3 (D:=λx=>Sq a x^N*Th t x) hE0 hEt hW (hc _ hh x) h1
   λz hz=>aD0 (aD6 (h2 z hz) N) (h3 z hz)).trans ?_;exact hfinal _ (aD7.trans hb')
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][MeasurableSpace G][BorelSpace G][Group G][ChartedSpace (V n) G] in
lemma n7(g:Fin n->G->ℂ)(x:G):Sq (λi=>if h:i<n then g ⟨i,h⟩ else 0) x=∑j,‖g j x‖ₑ^2:=by
 unfold Sq;rw[tsum_eq_sum (s:=pK n),pL]
 ·refine pF rfl λj _=>?_;simp
 ·intro i hi;have:¬i<n:=by simpa using hi
  simp[this]
omit[TopologicalSpace G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G][Group G] in
lemma n8(g:Fin n->G->ℂ)(σ:ℝ≥0)(x:G)(h:∀j,‖g j x‖<=2*uT (σ/(4*(n+1)))):∑j,‖g j x‖ₑ^2<=(σ:ENNReal):=by
 have hn:(0:ℝ)<n+1:=by positivity
 have h2:(2*uT (σ/(4*(n+1))))^2=σ/(n+1):=by
  rw[mul_pow,uR (by positivity)];field_simp;ring
 calc
  ∑j,‖g j x‖ₑ^2<=∑_j:Fin n,lB (σ/(n+1)):=by
   refine pG λj _=>?_;rw[←h2];exact(l2 (by positivity)).2 (h j)
  _=lB (n*(σ/(n+1))):=by
   rw[oU,pM,Fintype.card_fin,yD,lO (by positivity),lN]
  _<=lB σ:=by
   refine lP ?_;rw[←aB1,aE1 hn];nlinarith[tK σ]
  _=σ:=mH
lemma n9(hM:b7 n μ)(hH:b8 n G μ)(crd:c0 n G):∃(K W:Set G)(τ:ℝ)(B:ℝ≥0),0<τ/\IsCompact K/\IsCompact W/\(1:G)∈W/\
 (∀z∈W,∀j,‖crd.g j z‖<=τ)/\∀N:ℕ,∃h:G->ℂ,a0 n h/\∫⁻x,‖h x‖ₑ^2/Th crd.g x^(N+1)∂μ<⊤/\‖h 1-1‖ₑ^2<=B*((4:ENNReal)^N)⁻¹/\∀y,(∀z∈W,y*z∉K)->(∀z∈W,∀j,‖crd.g j (y*z)‖<=2*τ)->‖h y‖ₑ^2<=B*((4:ENNReal)^N)⁻¹:=by
 set s:G->ENNReal:=λx=>∑j,‖crd.g j x‖ₑ^2 with hs;have hgc:∀j,Continuous (crd.g j):=λj=>(crd.exp j).1.continuous;have hsc:Continuous s:=by
  refine aE3 _ λj _=>?_;exact(lK 2).comp (hgc j).enorm
 have hst:∀x,s x≠⊤:=λx=>
  (nL.2 λj _=>nM aE4).ne;set σ:ℝ≥0:=crd.r/16 with hσdef;have hσ:0<σ:=div_pos crd.r_pos (by norm_num);have h16:(crd.r:ENNReal)=16*σ:=by
  have:crd.r=16*σ:=by
   rw[hσdef];field_simp
  exact_mod_cast this
 have hσ0:(σ:ENNReal)≠0:=by exact_mod_cast hσ.ne'
 have hlt:∀p q:ENNReal,p<q->p*σ<q*σ:=λp q hpq=>
  ENNReal.mul_lt_mul_left hσ0 lM hpq;set K:Set G:=closure crd.D∩{x| s x<=4*σ} with hKdef;set O:Set G:=crd.D∩{x| s x<8*σ} with hOdef;have hK:IsCompact K:=crd.compact.inter_right (aE5 hsc wX);have hO:IsOpen O:=crd.isOpen.inter (isOpen_lt hsc wX);have hKO:K⊆O:=by
  rintro x ⟨hx,hx'⟩;refine⟨?_,yP hx' (hlt 4 8 (by norm_num))⟩;by_contra hxD;have hf:x∈frontier crd.D:=by
   rw[crd.isOpen.frontier_eq];exact⟨hx,hxD⟩
  have h1:=(crd.front x hf).trans hx';rw[h16]at h1;exact absurd h1 (not_le.2 (hlt 4 16 (by norm_num)))
 have hOD:closure O⊆closure crd.D:=aE6 aE7;have hOc:IsCompact (closure O):=crd.compact.of_isClosed_subset aA2 hOD;set τ:ℝ:=uT (σ/(4*(n+1)))with hτdef;have hτ:0<τ:=Real.sqrt_pos.2 (by positivity);have hU:crd.D∩{x| ∀j,‖crd.g j x‖<τ}∈𝓝 (1:G):=by
  refine Filter.inter_mem (crd.isOpen.mem_nhds crd.one_mem) ?_;refine Filter.eventually_all.2 λj=>?_;have h1:Tendsto (λx=>‖crd.g j x‖) (𝓝 1) (𝓝 0):=by
   have:=(hgc j).norm.tendsto 1;rwa[crd.zero j,zU]at this
  exact h1.eventually (gt_mem_nhds hτ)
 obtain⟨W,hWU,hWc,hWn,c,hc⟩:=hM _ hU;set a:ℕ->G->ℂ:=λi=>if h:i<n then crd.g ⟨i,h⟩ else 0 with hadef
 have hSa:∀x,Sq a x=s x:=λx=>n7 crd.g x;have ha:∀i,a0 n (a i):=by
  intro i;by_cases h:i<n
  ·have e:a i=crd.g ⟨i,h⟩:=by simp[hadef,h]
   rw[e];exact(crd.exp ⟨i,h⟩).1
  ·have e:a i=λ_:G=>(0:ℂ):=by
    funext x;simp[hadef,h]
   rw[e];exact mdifferentiable_const
 have hab:a8 (Sq a):=by
  intro x;refine⟨{y| s y< s x+1},isOpen_lt hsc wX,nN (hst x) wL,(s x+1).toNNReal,λy hy=>?_⟩;rw[lF (by simp[hst x]),hSa];exact aE8 hy
 obtain⟨B,hB⟩:=n6 (T:=1+σ) hH (λj=>(crd.exp j).1) hK hO hKO hOc (λx hx=>crd.imm x (hOD hx.1)) ha hab (mdifferentiable_const:a0 n (λ_:G=>(1:ℂ))) hσ
  (λx hx=>by
    rw[hSa];by_contra h;exact hx.2 ⟨aE2 hx.1.1,aE8 (not_le.1 h)⟩) hWc hc aD5;have hTh:∀x,s x<=σ->Th crd.g x<=((1+σ:ℝ≥0):ENNReal):=λx hx=>by
  rw[nB,nC];exact add_le_add le_rfl hx
 have hW1:∀z∈W,s z<=σ:=λz hz=>
  n8 crd.g σ z λj=>by
   have:=(hWU hz).2 j;change‖crd.g j z‖<=2*τ;linarith
 refine⟨K,W,τ,B,hτ,hK,hWc,yA hWn,λz hz j=>((hWU hz).2 j).le,
  λN=>?_⟩;obtain⟨h,hh,hfin,h1,h2⟩:=hB N;refine⟨h,hh,?_,?_,λy hy hy'=>?_⟩
 ·refine n4 hK hh.continuous (λx=>yI aD5) (λx=>?_) hfin;rw[yG];refine xO (aD6 ?_ N) _;rw[hSa];exact aD7
 ·refine h1 1 (λz hz=>?_) (λz hz=>?_) (λz hz=>?_)<;>rw[one_mul]
  ·refine⟨aE2 (hWU hz).1,(hW1 z hz).trans ?_⟩;simpa using(hlt 1 4 (by norm_num)).le
  ·rw[hSa];exact hW1 z hz
  ·exact hTh z (hW1 z hz)
 ·have hs':∀z∈W,s (y*z)<=σ:=λz hz=>n8 crd.g σ _ (hy' z hz);exact h2 y hy (λz hz=>by rw[hSa];exact hs' z hz) (λz hz=>hTh _ (hs' z hz))
theorem o0(hM:b7 n μ)(hH:b8 n G μ)(crd:c0 n G):∃h:G->ℂ,a0 n h/\h 1=1/\∃N:ℕ,∫⁻x,‖h x‖ₑ^2/Th crd.g x^N∂μ<⊤:=by
 obtain⟨K,W,τ,B,-,-,-,-,-,hB⟩:=n9 hM hH crd;obtain⟨N,hN⟩:=n5 B (by norm_num:(0:ℝ)<1/2);obtain⟨h,hh,hfin,h1,-⟩:=hB N;have h2:‖h 1-1‖<=1/2:=(l2 (by norm_num)).1 (h1.trans hN);have h3:h 1≠0:=by
  intro h0;rw[h0]at h2;norm_num at h2
 refine⟨λx=>(h 1)⁻¹*h x,mdifferentiable_const.mul hh,aE9 h3,N+1,?_⟩;have e:∀x,‖(h 1)⁻¹*h x‖ₑ^2/Th crd.g x^(N+1)=‖(h 1)⁻¹‖ₑ^2*(‖h x‖ₑ^2/Th crd.g x^(N+1)):=λx=>by rw[aF0,mul_pow,aB1]
 have ht:‖(h 1)⁻¹‖ₑ^2≠⊤:=nE aF1;rw[xE e,aB9 _ _ ht];exact lV ht.lt_top hfin
theorem o1(P:PW G μ)(hM:b7 n μ)(hH:b8 n G μ)(crd:c0 n G):c3 n P.w:=by
 obtain⟨K,W,τ,B,hτ,hK,hW,h1W,hWτ,hB⟩:=n9 hM hH crd;obtain⟨N,hN⟩:=n5 B (by norm_num:(0:ℝ)<1/4);obtain⟨h,hh,hfin,h1,h2⟩:=hB N;obtain⟨k0,C0,hD⟩:=l9 (m6 P crd.exp) (N+1);obtain⟨A,hA⟩:=n0 (n:=n) P hM k0 C0;have hhA:=(hA h _ hh hD hfin).1;set Ch:=uT (A*(∫⁻y,‖h y‖ₑ^2/Th crd.g y^(N+1)∂μ).toReal)with hCh;have hCh0:0<=Ch:=uQ _;choose kg Cg hg using λj=>m4 P (crd.exp j);obtain⟨M,hM1,hMb⟩:=l0 P hW;set k:=k0+∑j,kg j with hk;set L:ℝ:=1+Ch+∑j,|Cg j| *(M:ℝ)^kg j with hLdef
 have hsum0:∀j∈pJ,0<=|Cg j| *(M:ℝ)^kg j:=λj _=>by positivity
 have hL:0<L:=by
  have:=pH hsum0;rw[hLdef];linarith
 have hw0:∀x,0<=P.w x:=λx=>by linarith[P.one_le x]
 have hInA:∀(f:G->ℂ)(l:ℕ)(C:ℝ),a7 P.w l C f->l<=k->C<=L->a7 P.w k 1 (λx=>((L:ℂ))⁻¹*f x):=by
  intro f l C hf hl hC x;rw[zE,aC8,iF,uP,abs_of_pos hL,yT hL,one_mul]
  calc
   ‖f x‖<=C*P.w x^l:=hf x
   _<=L*P.w x^l:=wS hC (aC6 (hw0 x) _)
   _<=L*P.w x^k:=yZ (yH (P.one_le x) hl) hL.le
 have hη:0< min (1/4) τ:=lt_min (by norm_num) hτ;refine⟨k,min (1/4) τ/L,K*W⁻¹,div_pos hη hL,hK.mul hW.inv,λy hy=>?_⟩;have use:∀(f:G->ℂ)(l:ℕ)(C:ℝ),a0 n f->a7 P.w l C f->l<=k->C<=L->‖f y-f 1‖< min (1/4) τ:=by
  intro f l C hf hfA hl hC;have h3:‖((L:ℂ))⁻¹*f y-((L:ℂ))⁻¹*f 1‖< min (1/4) τ/L:=hy _ (mdifferentiable_const.mul hf) (hInA f l C hfA hl hC);rwa[←mul_sub,zE,aC8,iF,uP,abs_of_pos hL,inv_mul_lt_iff₀ hL,mul_div_cancel₀ _ hL.ne']at h3
 by_contra hyK;have a1:‖h y-h 1‖<1/4:=by
  refine(use h k0 Ch hh hhA (tR _ _) ?_).trans_le (zO _ _);have:=pH hsum0;rw[hLdef];linarith
 have a2:‖h 1-1‖<=1/4:=(l2 (by norm_num)).1 (h1.trans hN);have a3:∀z∈W,∀j,‖crd.g j (y*z)‖<=2*τ:=by
  intro z hz j;have hhol:a0 n (λx=>crd.g j (x*z)):=
   (crd.exp j).1.comp ((aF2 (I:=𝓘(ℂ,V n)) (n:=ω) (a:=z)).mdifferentiable (by simp));have hA':a7 P.w (kg j) (|Cg j| *(M:ℝ)^kg j) (λx=>crd.g j (x*z)):=by
   intro x
   calc
    ‖crd.g j (x*z)‖<=Cg j*P.w (x*z)^kg j:=hg j _
    _<=|Cg j| *P.w (x*z)^kg j:=wS (le_abs_self _) (aC6 (hw0 _) _)
    _<=|Cg j| *(M*P.w x)^kg j:=by
     refine yZ (aB0 (hw0 _) ?_ _) (aC3 _);refine(P.mul_le x z).trans ?_;rw[mul_comm];exact wS (hMb z hz) (hw0 x)
    _=_:=by rw[mul_pow,mul_assoc]
  have h4:=use _ _ _ hhol hA'
   ((oV (f:=kg) (λ_ _=>tT _) (oX j)).trans
     (tS _ _))
   (by
     have:=oV hsum0 (oX j);rw[hLdef];linarith);have h5:=h4.trans_le (zP _ _);simp only[one_mul]at h5;have h6:=norm_sub_norm_le (crd.g j (y*z)) (crd.g j z);linarith[hWτ z hz j]
 have a4:‖h y‖<=1/4:=by
  refine(l2 (by norm_num)).1 ((h2 y (λz hz hzK=>hyK ?_) a3).trans hN);exact vR.2 ⟨y*z,hzK,z⁻¹,vQ.2 hz,by group⟩
 have a5:‖(1:ℂ)‖<=‖h y‖+‖h y-h 1‖+‖h 1-1‖:=by
  calc
   ‖(1:ℂ)‖=‖h y-(h y-h 1)-(h 1-1)‖:=by congr 1;ring
   _<=_:=(norm_sub_le _ _).trans (by linarith[norm_sub_le (h y) (h y-h 1)])
 rw[norm_one]at a5;linarith
omit[T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G] in
lemma o2(b:G){J:ℕ}{t:Fin J->G->ℂ}(ht:∀j,a0 n (t j)){y:G}(h:a9 n t (b*y)):a9 n (λj x=>t j (b*x)) y:=by
 intro v hv;have hL:∀c:G,MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λx=>c*x):=λc=>
  (xP (I:=𝓘(ℂ,V n)) (n:=ω) (a:=c)).mdifferentiable (by simp);have h1:mfderiv 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λx=>b*x) y v=0:=by
  refine h _ λj=>?_;have h2:=hv j;have h3:=mfderiv_comp_apply (I:=𝓘(ℂ,V n)) (I':=𝓘(ℂ,V n)) (I'':=𝓘(ℂ)) y (g:=t j) (f:=λx=>b*x) (ht j (b*y)) (hL b y) v;exact h3.symm.trans h2
 have h4:=(hL b⁻¹ (b*y)).hasMFDerivAt.comp y (hL b y).hasMFDerivAt;have h5:=h4.congr_of_eventuallyEq (f₁:=id) (oT λx=>by simp);have h6:=hasMFDerivAt_unique h5 (hasMFDerivAt_id y);have h7:=congrArg (λL=>L v) h6;change mfderiv 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λx=>b⁻¹*x) (b*y) (mfderiv 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λx=>b*x) y v)=v at h7;rw[←h7,h1];exact zN _
omit[T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G][IsTopologicalGroup G] in
lemma o3{f:G->ℂ}(hf:expType (n:=n) f)(b:G):expType (n:=n) (λx=>f (b*x)):=by
 obtain⟨hf,w,hw⟩:=hf;refine⟨hf.comp ((xP (I:=𝓘(ℂ,V n)) (n:=ω) (a:=b)).mdifferentiable (by simp)),⟨λx=>w.val b*w.val x,λx=>?_,λx y=>?_,λx=>?_⟩,
  λx=>(hw _).trans (w.mul_le b x)⟩
 ·exact yY (w.one_le b) (w.one_le x)
 ·have h1:=w.one_le b;have h2:=w.one_le x;have h3:=w.one_le y
  calc
   w.val b*w.val (x*y)<=w.val b*(w.val x*w.val y):=
    yZ (w.mul_le x y) (by linarith)
   _<=(w.val b*w.val b)*(w.val x*w.val y):=wS (by nlinarith) (by positivity)
   _=_:=by ring
 ·obtain⟨U,hU,hxU,C,hC⟩:=w.locBound x;exact⟨U,hU,hxU,w.val b*C,λy hy=>
   yZ (hC y hy) (by linarith[w.one_le b])⟩
omit[T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G] in
lemma o4(crd:c0 n G){Q:Set G}(hQ:IsCompact Q):∃(J:ℕ)(t:Fin J->G->ℂ),(∀j,expType (n:=n) (t j))/\∀x∈Q,a9 n t x:=by
 obtain⟨s,-,hs⟩:=hQ.elim_nhds_subcover (λx=>(λy=>x⁻¹*y)⁻¹' crd.D)
  (λx _=>(crd.isOpen.preimage (yK _)).mem_nhds (by simpa using crd.one_mem));let e:=s.equivFin;refine⟨s.card*n,λq y=>crd.g (finProdFinEquiv.symm q).2 ((e.symm (finProdFinEquiv.symm q).1:G)⁻¹*y),λq=>o3 (crd.exp _) _,?_⟩;intro y hy v hv;obtain⟨x,hxs,hxy⟩:=yC.1 (hs hy);refine o2 x⁻¹ (λj=>(crd.exp j).1) (crd.imm _ (aE2 hxy)) v
  λj=>?_;have key:∀f f':G->ℂ,f=f'->mfderiv 𝓘(ℂ,V n) 𝓘(ℂ) f y v=0->mfderiv 𝓘(ℂ,V n) 𝓘(ℂ) f' y v=0:=by
  rintro f _ rfl h;exact h
 refine key _ _ ?_ (hv (finProdFinEquiv (e ⟨x,hxs⟩,j)));funext z;simp
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma o5(P:PW G μ){k₁:ℕ}(gen:c5 n P.w k₁):l4 P.w (Sq gen.a):=by
 refine⟨2*gen.k,(∑'i,gen.c i^2).toNNReal,λx=>?_⟩
 calc
  Sq gen.a x<=∑'i,lB (gen.c i^2)*lB (P.w x)^(2*gen.k):=
   lS λi=>m3 P (gen.bound i) x
  _=_:=by
   rw[lT,
    ←nO (λi=>aA8 _) gen.c_sum];rfl
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G] in
lemma o6{a:ℕ->G->ℂ}(ha:∀i,a0 n (a i))(R:ENNReal):IsClosed {x| Sq a x<=R}:=by
 have h:LowerSemicontinuous (Sq a):=lowerSemicontinuous_tsum λi=>
  ((lK 2).comp (ha i).continuous.enorm).lowerSemicontinuous;exact h.isClosed_preimage R
theorem o7(P:PW G μ)(hM:b7 n μ)(hH:b8 n G μ)(crd:c0 n G){k₁:ℕ}(gen:c5 n P.w k₁):compactOpenDense (G:=G) (n:=n):=by
 have:LocallyCompactSpace G:=iC (V n) G;intro f hf K0 hK0 ε hε;have hSP:l4 P.w (Sq gen.a):=o5 P gen;obtain⟨W,-,hWc,-,c,hc⟩:=hM univ aD8;obtain⟨σ,hσ1,hσ⟩:=m8 P hSP (hK0.mul hWc);set K:Set G:={x| Sq gen.a x<=((4*σ:ℝ≥0):ENNReal)} with hKdef;obtain⟨K',hK',hKK'⟩:=gen.proper (4*σ);have hK:IsCompact K:=hK'.of_isClosed_subset (o6 gen.hol _) hKK';obtain⟨O,hO,hKO,hOc⟩:=aF3 hK;obtain⟨J,t,ht,himm⟩:=o4 crd hOc;obtain⟨T,hT1,hT⟩:=m8 P (m6 P ht) (hK0.mul hWc);obtain⟨B,hB⟩:=n6 hH (λj=>(ht j).1) hK hO hKO hOc (λx hx=>himm x hx.1) gen.hol (m7 P hSP) hf (aC7.trans_le hσ1)
  (λx hx=>by
    have h1:¬Sq gen.a x<=((4*σ:ℝ≥0):ENNReal):=hx.2;have h2:=(not_le.1 h1).le;rwa[lZ]at h2) hWc hc hT1;obtain⟨N,hN⟩:=n5 B (xU hε);obtain⟨h,hh,hfin,h1,-⟩:=hB N;refine⟨h,?_,λx hx=>?_⟩
 ·have hP:l4 P.w (λx=>1+Sq gen.a x^N*Th t x):=by
   have h3:=l7 P (l6 P.w 1) (l8 (l9 hSP N) (m6 P ht));simp only[nC]at h3;exact h3
  obtain⟨k,C,hkC⟩:=hP;obtain⟨A,hA⟩:=n0 (n:=n) P hM k C;exact(hA h _ hh hkC (n4 hK hh.continuous (λx=>aD5) (λx=>aD7) hfin)).2
 ·have hm:∀z∈W,x*z∈K0*W:=λz hz=>vP hx hz;have h3:=h1 x (λz hz=>(hσ _ (hm z hz)).trans (by exact_mod_cast zA (zero_le:0<=σ) (by norm_num:(1:ℝ≥0)<=4))) (λz hz=>hσ _ (hm z hz)) (λz hz=>hT _ (hm z hz));have h4:=(l2 (xU hε).le).1 (h3.trans hN);rw[norm_sub_rev];linarith
structure o8(n:ℕ)[ChartedSpace (V n) G](w:G->ℝ)(q:(G->ℂ)->ℝ):Prop where
 nonneg:∀f,0<=q f
 add:∀f g,expType (n:=n) f->expType (n:=n) g->q (λx=>f x+g x)<=q f+q g
 mul:∀f g,expType (n:=n) f->expType (n:=n) g->q (λx=>f x*g x)<=q f*q g
 bdd:∀k:ℕ,∃C:ℝ,0<C/\∀(f:G->ℂ)(c:ℝ),0<=c->a0 n f->a7 w k c f->
  q f<=C*c
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma o9(P:PW G μ){f g:G->ℂ}(hf:expType (n:=n) f)(hg:expType (n:=n) g):expType (n:=n) (λx=>f x+g x):=by
 obtain⟨k,C,h⟩:=m4 P hf;obtain⟨l,D,h'⟩:=m4 P hg;refine k9 P (k:=k+l) (C:=|C|+|D|) (hf.1.add hg.1) λx=>?_;have hw:=P.one_le x;have h1:C*P.w x^k<=|C| *P.w x^(k+l):=yR (le_abs_self _) (yH hw (tR k l)) (by positivity) (aC3 _)
 have h2:D*P.w x^l<=|D| *P.w x^(k+l):=yR (le_abs_self _) (yH hw (tS l k)) (by positivity) (aC3 _)
 rw[add_mul];exact(zC _ _).trans (add_le_add ((h x).trans h1) ((h' x).trans h2))
omit[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G] in
lemma p4{w:G->ℝ}{f g:G->ℂ}{k l:ℕ}{C D:ℝ}(hf:a7 w k C f)(hg:a7 w l D g):a7 w (k+l) (C*D) (λx=>f x*g x):=by
 intro x;rw[zE,pow_add,mul_mul_mul_comm];exact yR (hf x) (hg x) (wT _) ((wT _).trans (hf x))
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma p5(P:PW G μ){f g:G->ℂ}(hf:expType (n:=n) f)(hg:expType (n:=n) g):expType (n:=n) (λx=>f x*g x):=by
 obtain⟨k,C,h⟩:=m4 P hf;obtain⟨l,D,h'⟩:=m4 P hg;exact k9 P (hf.1.mul hg.1) (p4 h h')
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma p6(P:PW G μ)(c:ℂ):expType (n:=n) (λ_:G=>c):=k9 P (k:=0) (C:=‖c‖) mdifferentiable_const λx=>by simp
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma p7(P:PW G μ)(f:G->ℂ):f∈expAlgebra (G:=G) (n:=n)↔expType (n:=n) f:=by
 refine⟨λhf=>?_,λhf=>Algebra.subset_adjoin hf⟩;refine Algebra.adjoin_induction (p:=λf _=>expType (n:=n) f) (λx hx=>hx) ?_ ?_ ?_ hf
 ·exact λc=>p6 P c
 ·exact λf g _ _ hf hg=>o9 P hf hg
 ·exact λf g _ _ hf hg=>p5 P hf hg
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma p8(P:PW G μ)(p:Seminorm ℂ (expAlgebra (G:=G) (n:=n)))(hpm:∀f g,p (f*g)<=p f*p g)
 (hpb:∀w:Weight G,∃C:ℝ,0<C/\∀f:expAlgebra (G:=G) (n:=n),(∀x,‖(f:G->ℂ) x‖<=w.val x)->p f<=C):
 ∃q:(G->ℂ)->ℝ,o8 n P.w q/\∀f:expAlgebra (G:=G) (n:=n),q (f:G->ℂ)=p f:=by
 classical
 let q:(G->ℂ)->ℝ:=λf=>if h:f∈expAlgebra (G:=G) (n:=n) then p ⟨f,h⟩ else 0
 have hq:∀f:expAlgebra (G:=G) (n:=n),q (f:G->ℂ)=p f:=λf=>by simp only[q,f.2,dite_true]
 have hq':∀(f:G->ℂ)(h:f∈expAlgebra (G:=G) (n:=n)),q f=p ⟨f,h⟩:=
  λf h=>hq ⟨f,h⟩;refine⟨q,⟨λf=>?_,λf g hf hg=>?_,λf g hf hg=>?_,λk=>?_⟩,hq⟩
 ·by_cases h:f∈expAlgebra (G:=G) (n:=n)
  ·rw[hq' f h];exact apply_nonneg p _
  ·simp only[q,h,dite_false,le_refl]
 ·have hf':=(p7 P f).2 hf;have hg':=(p7 P g).2 hg;have e:q (λx=>f x+g x)=p ⟨f+g,add_mem hf' hg'⟩:=hq' (f+g) _;rw[hq' f hf',hq' g hg',e];exact map_add_le_add p ⟨f,hf'⟩ ⟨g,hg'⟩
 ·have hf':=(p7 P f).2 hf;have hg':=(p7 P g).2 hg;have e:q (λx=>f x*g x)=p ⟨f*g,mul_mem hf' hg'⟩:=hq' (f*g) _;rw[hq' f hf',hq' g hg',e];exact hpm ⟨f,hf'⟩ ⟨g,hg'⟩
 ·have hw:∀x,0<=P.w x:=λx=>by linarith[P.one_le x]
  obtain⟨C,hC,h⟩:=hpb ⟨λx=>P.w x^k,λx=>yI (P.one_le x),
   λx y=>by
    rw[←mul_pow];exact aB0 (hw _) (P.mul_le x y) k,
   λx=>by
    obtain⟨U,hU,hxU,C',hC'⟩:=P.locBound x;exact⟨U,hU,hxU,C'^k,λy hy=>aB0 (hw y) (hC' y hy) k⟩⟩;refine⟨C,hC,λf c hc hf hfc=>?_⟩;have hf':=(p7 P f).2 (k9 P hf hfc);rw[hq' f hf'];refine le_of_forall_pos_le_add λε hε=>?_;have hd:0<c+ε/C:=by positivity
  have h1:=h (((c+ε/C:ℝ):ℂ)⁻¹•⟨f,hf'⟩) λx=>by
   change‖((c+ε/C:ℝ):ℂ)⁻¹*f x‖<=P.w x^k;rw[zE,aC8,iF,uP,abs_of_pos hd,yT hd];refine(hfc x).trans (wS ?_ (aC6 (hw x) k));linarith[div_pos hε hC]
  rw[map_smul_eq_mul,aC8,iF,uP,abs_of_pos hd,yT hd]at h1;refine h1.trans (yV ?_);field_simp
lemma p9(P:PW G μ)(hM:b7 n μ)(hS:b9 n G μ){k₁:ℕ}(gen:c5 n P.w k₁)(hne:∀x,Sq gen.a x≠0){q:(G->ℂ)->ℝ}(hq:o8 n P.w q):∃Pa:ℝ,0<=Pa/\∀(J:ℕ)(t:Fin J->G->ℂ),(∀j,expType (n:=n) (t j))->∀(Q:ℝ)(N:ℕ),0<=Q->
 (∀F:G->ℂ,a0 n F->∫⁻x,‖F x‖ₑ^2/(Sq gen.a x^(n+1+N)*Th t x)∂μ<⊤->q F<=Q*uT (∫⁻x,‖F x‖ₑ^2/(Sq gen.a x^(n+1+N)*Th t x)∂μ).toReal)->
 ∀F:G->ℂ,a0 n F->∫⁻x,‖F x‖ₑ^2/(Sq gen.a x^(n+2+N)*Th t x)∂μ<⊤->q F<=Q*Pa*uT (∫⁻x,‖F x‖ₑ^2/(Sq gen.a x^(n+2+N)*Th t x)∂μ).toReal:=by
 obtain⟨Ca,hCa,hCab⟩:=hq.bdd gen.k;have hqa:∀i,q (gen.a i)<=Ca*gen.c i:=λi=>
  hCab _ _ (gen.c_nonneg i) (gen.hol i) (gen.bound i);have hsa:Summable (λi=>q (gen.a i)^2):=by
  refine Summable.of_nonneg_of_le (λi=>aA8 _) (λi=>?_) (gen.c_sum.mul_left (Ca^2));rw[←mul_pow];exact aB0 (hq.nonneg _) (hqa i) 2
 set Sa:=∑'i,q (gen.a i)^2 with hSa;refine⟨uT Sa*uT (1+n),by positivity,?_⟩;intro J t ht Q N hQ hyp F hF hFI;obtain⟨f,hfh,hfs,hfI⟩:=hS gen.a gen.hol (m7 P (o5 P gen)) hne J t (λj=>(ht j).1) N F hF hFI;set I:=∫⁻x,‖F x‖ₑ^2/(Sq gen.a x^(n+2+N)*Th t x)∂μ with hI;set Ii:ℕ->ENNReal:=λi=>
  ∫⁻x,‖f i x‖ₑ^2/(Sq gen.a x^(n+1+N)*Th t x)∂μ with hIi;have hn1:((1:ENNReal)+n)=lB (1+n):=by
  rw[nP (by norm_num) (by positivity),mN,lN]
 have hbt:(1+n:ENNReal)*I<⊤:=by
  rw[hn1];exact lV mG hFI
 have hst:∑'i,Ii i≠⊤:=(hfI.trans_lt hbt).ne;have hit:∀i,Ii i<⊤:=λi=>(lQ i).trans_lt hst.lt_top;set u:ℕ->ℝ:=λi=>uT (Ii i).toReal with hu;have hu2:∀i,u i^2=(Ii i).toReal:=λi=>uR mS;have hus:Summable (λi=>u i^2):=by
  simp only[hu2];exact mU hst
 have hut:∑'i,u i^2<=(1+n)*I.toReal:=by
  simp only[hu2];rw[←nQ λi=>(hit i).ne];refine(nR hbt.ne hfI).trans (yV ?_);rw[mV,hn1,mX (by positivity)]
 obtain⟨k',C',hkC⟩:=l8 (l9 (o5 P gen) (n+1+N)) (m6 P ht);obtain⟨A,hA⟩:=n0 (n:=n) P hM k' C';have hfA:∀i,a7 P.w k' (uT A*u i) (f i):=λi=>by
  have h:=(hA (f i) _ (hfh i) hkC (hit i)).1;rwa[uU (tK A)]at h
 have hfe:∀i,expType (n:=n) (f i):=λi=>k9 P (hfh i) (hfA i);have hae:∀i,expType (n:=n) (gen.a i):=λi=>k9 P (gen.hol i) (gen.bound i);set e:ℕ->ℝ:=λi=>gen.c i*(uT A*u i)with he;have hu0:∀i,0<=u i:=λi=>uQ _;have he0:∀i,0<=e i:=λi=>
  yS (gen.c_nonneg i) (yS (uQ _) (hu0 i));have hes:Summable e:=by
  refine Summable.of_nonneg_of_le he0 (λi=>?_) ((gen.c_sum.add hus).mul_left (uT A));have h1:gen.c i*u i<=gen.c i^2+u i^2:=by nlinarith[aA8 (gen.c i-u i),aA8 (gen.c i),aA8 (u i)]
  calc
   e i=uT A*(gen.c i*u i):=by simp only[he];ring
   _<=_:=yZ h1 (uQ _)
 have hterm:∀i,a7 P.w (gen.k+k') (e i) (λx=>gen.a i x*f i x):=λi=>
  p4 (gen.bound i) (hfA i);obtain⟨Cb,hCb,hCbb⟩:=hq.bdd (gen.k+k');have hpart:∀m:ℕ,expType (n:=n) (λx=>∑i∈pK m,gen.a i x*f i x)/\q (λx=>∑i∈pK m,gen.a i x*f i x)<=∑i∈pK m,q (gen.a i)*(Q*u i):=by
  intro m
  induction m with
  | zero=>
    simp only[Finset.range_zero,Finset.sum_empty];refine⟨p6 P 0,?_⟩;have:=hCbb (λ_=>0) 0 le_rfl mdifferentiable_const (λx=>by simp);simpa using this
  | succ m ih=>
    simp only[pN];have h1:=p5 P (hae m) (hfe m);refine⟨o9 P ih.1 h1,(hq.add _ _ ih.1 h1).trans (add_le_add ih.2 ?_)⟩;exact(hq.mul _ _ (hae m) (hfe m)).trans (yZ (hyp (f m) (hfh m) (hit m)) (hq.nonneg _))
 have hbound:∀m:ℕ,q F<=Q*(uT Sa*uT (1+n))*uT I.toReal+Cb*∑'i,e (i+m):=by
  intro m;have hrest:a7 P.w (gen.k+k') (∑'i,e (i+m)) (λx=>F x+(-1)*∑i∈pK m,gen.a i x*f i x):=by
   intro x;have h1:HasSum (λi=>gen.a (i+m) x*f (i+m) x) (F x-∑i∈pK m,gen.a i x*f i x):=(hasSum_nat_add_iff' m).2 (hfs x);have h2:Summable (λi=>e (i+m)*P.w x^(gen.k+k')):=((summable_nat_add_iff m).2 hes).mul_right _;have h3:=tsum_of_norm_bounded h2.hasSum (λi=>hterm (i+m) x);rw[h1.tsum_eq,tsum_mul_right]at h3;simp only[neg_one_mul,←sub_eq_add_neg];exact h3
  have hneg:a0 n (λx=>F x+(-1)*∑i∈pK m,gen.a i x*f i x):=hF.add (mdifferentiable_const.mul (hpart m).1.1);have h4:=hCbb _ _ (tsum_nonneg λi=>he0 _) hneg hrest;have h5:=hq.add _ _ (hpart m).1 (k9 P hneg hrest);have h6:(λx=>∑i∈pK m,gen.a i x*f i x+(F x+(-1)*∑i∈pK m,gen.a i x*f i x))=F:=by
   funext x;ring
  rw[h6]at h5;have h7:∑i∈pK m,q (gen.a i)*(Q*u i)<=Q*(uT Sa*uT (1+n))*uT I.toReal:=by
   calc
    ∑i∈pK m,q (gen.a i)*(Q*u i)
    =Q*∑i∈pK m,q (gen.a i)*u i:=by
     rw[pO];exact pF rfl λi _=>by ring
    _<=Q*(uT Sa*uT ((1+n)*I.toReal)):=by
     refine yZ ?_ hQ;refine(Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_;refine yR (uV ?_) (uV ?_) (uQ _) (uQ _)
     ·exact hsa.sum_le_tsum _ λi _=>aA8 _
     ·exact(hus.sum_le_tsum _ λi _=>aA8 _).trans hut
    _=_:=by
     rw[uU (by positivity)];ring
  linarith[(hpart m).2]
 have hlim:Tendsto (λm:ℕ=>Q*(uT Sa*uT (1+n))*uT I.toReal+Cb*∑'i,e (i+m)) atTop (𝓝 (Q*(uT Sa*uT (1+n))*uT I.toReal+Cb*0)):=((tendsto_sum_nat_add e).const_mul Cb).const_add _;rw[aA5,zV]at hlim;exact ge_of_tendsto' hlim hbound
lemma q6(P:PW G μ)(hM:b7 n μ)(hS:b9 n G μ){k₁:ℕ}(gen:c5 n P.w k₁)(hne:∀x,Sq gen.a x≠0){q:(G->ℂ)->ℝ}(hq:o8 n P.w q):∃θ:ℝ,1<=θ/\∀(J:ℕ)(t:Fin J->G->ℂ),(∀j,expType (n:=n) (t j))->∃Q:ℝ,0<=Q/\∀(N:ℕ)(F:G->ℂ),a0 n F->∫⁻x,‖F x‖ₑ^2/(Sq gen.a x^(n+1+N)*Th t x)∂μ<⊤->q F<=Q*θ^N*uT (∫⁻x,‖F x‖ₑ^2/(Sq gen.a x^(n+1+N)*Th t x)∂μ).toReal:=by
 obtain⟨Pa,hPa,hstep⟩:=p9 P hM hS gen hne hq;refine⟨Pa+1,by linarith,λJ t ht=>?_⟩;obtain⟨k',C',hkC⟩:=l8 (l9 (o5 P gen) (n+1)) (m6 P ht);obtain⟨A,hA⟩:=n0 (n:=n) P hM k' C';obtain⟨Cb,hCb,hCbb⟩:=hq.bdd k';refine⟨Cb*uT A,by positivity,λN=>?_⟩
 induction N with
 | zero=>
   intro F hF hFI;have h:=hCbb F _ (uQ _) hF (hA F _ hF hkC hFI).1;rw[uU (tK A),←mul_assoc]at h;simpa using h
 | succ N ih=>
   intro F hF hFI;have hN:n+1+(N+1)=n+2+N:=by ring
   rw[hN]at hFI⊢;refine(hstep J t ht (Cb*uT A*(Pa+1)^N) N (by positivity) ih F hF hFI).trans ?_;refine wS ?_ (uQ _);rw[yG,←mul_assoc];exact yZ (by linarith) (by positivity)
lemma q7(u v:ℂ):‖u-v‖ₑ^2<=2*‖u‖ₑ^2+2*‖v‖ₑ^2:=by
 have h2:(2:ENNReal)=lB 2:=by simp
 rw[l1,l1,l1,h2,←lO (by norm_num),
  ←lO (by norm_num),←nP (by positivity) (by positivity)];refine lP ?_;nlinarith[norm_sub_le u v,aA8 (‖u‖-‖v‖),wT (u-v),wT u,wT v]
lemma q8{A:Set G}{u v:G->ℂ}(hu:Continuous u){D:G->ENNReal}(hD:Measurable D):∫⁻x in A,‖u x-v x‖ₑ^2/D x∂μ<=2*∫⁻x in A,‖u x‖ₑ^2/D x∂μ+2*∫⁻x in A,‖v x‖ₑ^2/D x∂μ:=by
 calc
  ∫⁻x in A,‖u x-v x‖ₑ^2/D x∂μ
  <=∫⁻x in A,(2*(‖u x‖ₑ^2/D x)+2*(‖v x‖ₑ^2/D x))∂μ:=by
   refine xJ λx=>?_;rw[←aB1,←aB1,←ENNReal.add_div];exact ENNReal.div_le_div_right (q7 _ _) _
  _=_:=by
   have hm:Measurable (λx=>2*(‖u x‖ₑ^2/D x)):=((hu.enorm.measurable.pow_const 2).div hD).const_mul 2;rw[aF4 hm,aB9 _ _ (by norm_num),aB9 _ _ (by norm_num)]
lemma q9{a:ℕ->G->ℂ}(ha:∀i,a0 n (a i)){J:ℕ}{t:Fin J->G->ℂ}(ht:∀j,a0 n (t j))(N:ℕ):Measurable (λx=>Sq a x^N*Th t x):=by
 have h1:Measurable (Sq a):=rW λi=>(ha i).continuous.enorm.measurable.pow_const 2;have h2:Continuous (Th t):=wX.add (aE3 _ λj _=>
  (lK 2).comp (ht j).continuous.enorm);exact(h1.pow_const N).mul h2.measurable
lemma r6{X:ENNReal}{C:ℝ≥0}{s θ:ℝ}(hs:0<= s)(hθ:0<θ){N:ℕ}(h:X<=C*lB (s^2)*((lB (θ^2))⁻¹)^N):X<⊤/\uT X.toReal<=uT C*s*θ⁻¹^N:=by
 have e:(C:ENNReal)*lB (s^2)*((lB (θ^2))⁻¹)^N=lB ((uT C*s*θ⁻¹^N)^2):=by
  rw[←mH,←nH (by positivity),
   ←lR (by positivity),←lO (by positivity),
   ←lO (by positivity)];congr 1;rw[mul_pow,mul_pow,uR (tK C)];ring
 rw[e]at h;refine⟨h.trans_lt mG,?_⟩;exact(uV (ENNReal.toReal_le_of_le_ofReal (aA8 _) h)).trans_eq (uW (by positivity))
lemma r7{θ:ℝ}(hθ:1<=θ)(a j k:ℕ):θ^(a+j)*(2*θ)⁻¹^(k+j)<=θ^a*(1/2)^j:=by
 have h1:(2*θ)⁻¹^k<=1:=pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith));have h2:θ^j*(2*θ)⁻¹^j=(1/2)^j:=by
  rw[←mul_pow];congr 1;field_simp
 calc
  θ^(a+j)*(2*θ)⁻¹^(k+j)
  =θ^a*(θ^j*(2*θ)⁻¹^j)*(2*θ)⁻¹^k:=by ring
  _<=θ^a*(θ^j*(2*θ)⁻¹^j)*1:=yZ h1 (by positivity)
  _=_:=by rw[h2,mul_one]
lemma r8(P:PW G μ){f g:G->ℂ}(hf:expType (n:=n) f)(hg:expType (n:=n) g):expType (n:=n) (λx=>f x-g x):=by
 have h:=o9 P hf (p5 P (p6 P (-1)) hg);simpa only[neg_one_mul,←sub_eq_add_neg]using h
lemma r9(P:PW G μ){q:(G->ℂ)->ℝ}(hq:o8 n P.w q){f g:G->ℂ}(hf:expType (n:=n) f)(hg:expType (n:=n) g):q f<=q g+q (λx=>f x-g x):=by
 have h:=hq.add g _ hg (r8 P hf hg);simpa only[add_sub_cancel]using h
theorem s4(P:PW G μ)(hM:b7 n μ)(hH:b8 n G μ)(hS:b9 n G μ)(crd:c0 n G){k₁:ℕ}(gen:c5 n P.w k₁){q:(G->ℂ)->ℝ}(hq:o8 n P.w q){b:G->ℂ}(hb:expType (n:=n) b){N₀:ℕ}(hbI:∫⁻x,‖b x‖ₑ^2/Sq gen.a x^N₀∂μ<⊤):∃Y:Set G,IsCompact Y/\Y.Nonempty/\∃C:ℝ,0<C/\∀f:G->ℂ,expType (n:=n) f->∀s:ℝ,0<= s->(∀x∈Y,‖f x‖<= s)->q (λx=>b x*f x)<=C*s:=by
 have:LocallyCompactSpace G:=iC (V n) G;have hSP:l4 P.w (Sq gen.a):=o5 P gen;set β:ℝ≥0:=gen.B+1 with hβdef;have hβ:∀x,1<=(β:ENNReal)*Sq gen.a x:=by
  intro x;have h:=gen.dom (λ_=>1) mdifferentiable_const (λx=>by simpa using yI (P.one_le x)) x;simp only[enorm_one,one_pow]at h;refine h.trans (xO ?_ _);rw[hβdef,nB];exact aD5
 have hβ0:(β:ENNReal)≠0:=by
  rw[hβdef,nB];simp
 have hne:∀x,Sq gen.a x≠0:=λx h=>by
  have h1:=hβ x;rw[h,aA5]at h1;simp at h1
 obtain⟨θ,hθ,hdiv⟩:=q6 P hM hS gen hne hq;have hθ0:0<2*θ:=by linarith
 set ρ:ℝ≥0:=((2*θ)^2).toNNReal with hρdef;have hρe:(ρ:ENNReal)=lB ((2*θ)^2):=rfl;have hρ1:1<=(ρ:ENNReal):=by
  rw[hρe];exact nA.2 (yI (by linarith))
 have hρ0:(ρ:ENNReal)≠0:=(aC7.trans_le hρ1).ne';set r:ENNReal:=(ρ:ENNReal)⁻¹ with hrdef;have hr1:r<=1:=ENNReal.inv_le_one.2 hρ1;have hrt:∀N:ℕ,r^N≠⊤:=λN=>nE (mC.2 hρ0);set K:Set G:={x| Sq gen.a x<=(ρ:ENNReal)} with hKdef;obtain⟨K',hK',hKK'⟩:=gen.proper ρ;have hK:IsCompact K:=hK'.of_isClosed_subset (o6 gen.hol _) hKK';have hKc:∀x∉K,(ρ:ENNReal)<=Sq gen.a x:=λx hx=>(not_le.1 hx).le;obtain⟨O,hO,hKO,hOc⟩:=aF3 hK;obtain⟨J,t,ht,himm⟩:=o4 crd hOc;obtain⟨C,-,hC⟩:=hH J t (λj=>(ht j).1) K O hK hO hKO hOc (λx hx=>himm x hx.1);obtain⟨Q,hQ,hQd⟩:=hdiv J t ht;have hIb:∫⁻x in closure O,‖b x‖ₑ^2∂μ<⊤:=n3 hOc hb.1.continuous;set Ib:=∫⁻x in closure O,‖b x‖ₑ^2∂μ with hIbdef;set D:ℕ->G->ENNReal:=λN x=>Sq gen.a x^N*Th t x with hDdef;have hDm:∀N,Measurable (D N):=λN=>q9 gen.hol (λj=>(ht j).1) N;set C1:ℝ≥0:=C*Ib.toNNReal with hC1;have hE:∀f:G->ℂ,expType (n:=n) f->∀s:ℝ,0<= s->(∀x∈closure O,‖f x‖<= s)->∃h:ℕ->G->ℂ,(∀N,a0 n (h N))/\∀N,∫⁻x in K,‖h N x-b x*f x‖ₑ^2/D N x∂μ+∫⁻x in Kᶜ,‖h N x‖ₑ^2/D N x∂μ<=C1*lB (s^2)*r^N:=by
  intro f hf s hs hfs;choose h hh hb' using λN=>hC gen.a gen.hol (m7 P hSP) N (λx=>b x*f x) (hb.1.mul hf.1);refine⟨h,hh,λN=>(hb' N).trans ?_⟩
  calc
   (C:ENNReal)*∫⁻x in O\K,‖b x*f x‖ₑ^2/(Sq gen.a x^N*Th t x)∂μ
   <=C*∫⁻x in O\K,(r^N*lB (s^2))*‖b x‖ₑ^2∂μ:=by
    refine aB8 (xD (hO.measurableSet.diff hK.measurableSet) λx hx=>?_) _
    calc
     ‖b x*f x‖ₑ^2/(Sq gen.a x^N*Th t x)
     <=‖b x*f x‖ₑ^2/(ρ:ENNReal)^N:=by
      refine mZ ?_ _
      calc
       (ρ:ENNReal)^N<=Sq gen.a x^N*1:=by
        rw[mul_one];exact aD6 (hKc x hx.2) N
       _<=_:=aB8 aD5 _
     _=r^N*‖f x‖ₑ^2*‖b x‖ₑ^2:=by
      rw[aF0,mul_pow,aD1,nS];ring
     _<=_:=xO (aB8 ((l2 hs).2 (hfs x (aE2 hx.1))) _) _
   _=C*((r^N*lB (s^2))*∫⁻x in O\K,‖b x‖ₑ^2∂μ):=by rw[aB9 _ _ (lL (hrt N) lE)]
   _<=C*((r^N*lB (s^2))*Ib):=aB8 (aB8 (xV (sdiff_subset.trans aE2)) _) _
   _=_:=by
    rw[hC1,lZ,lF hIb.ne];ring
 have hshift:∀(N:ℕ)(x:G)(a:ENNReal),a/D (N+1) x<=β*(a/D N x):=by
  intro N x a;have h1:D N x<=β*D (N+1) x:=by
   calc
    D N x=1*D N x:=(one_mul _).symm
    _<=(β*Sq gen.a x)*D N x:=xO (hβ x) _
    _=_:=by simp only[hDdef];ring
  calc
   a/D (N+1) x=(β*a)/(β*D (N+1) x):=
    (nT _ _ hβ0 lM).symm
   _<=(β*a)/D N x:=mZ h1 _
   _=_:=aB1 _ _ _
 have hshiftI:∀(A:Set G)(N:ℕ)(g:G->ℂ),∫⁻x in A,‖g x‖ₑ^2/D (N+1) x∂μ<=β*∫⁻x in A,‖g x‖ₑ^2/D N x∂μ:=
  λA N g=>(xJ λx=>hshift N x _).trans_eq (aB9 _ _ lM);have hlow:∀(N:ℕ)(x:G)(a:ENNReal),a/D N x<=(β:ENNReal)^N*a:=by
  intro N x a;have h1:1<=(β:ENNReal)^N*D N x:=by
   calc
    (1:ENNReal)<=(β*Sq gen.a x)^N*Th t x:=
     one_le_mul (yI (hβ x)) aD5
    _=_:=by simp only[hDdef];ring
  calc
   a/D N x=((β:ENNReal)^N*a)/((β:ENNReal)^N*D N x):=
    (nT _ _ (aD2 _ hβ0) (nE lM)).symm
   _<=((β:ENNReal)^N*a)/1:=mZ h1 _
   _=_:=div_one _
 set C2:ℝ≥0:=(2+2*β)*C1 with hC2;set C3:ℝ≥0:=2*C1+2*β^(n+1)*Ib.toNNReal with hC3;set X2:ℝ:=Q*uT C2*θ with hX2;set X3:ℝ:=Q*uT C3 with hX3;have hX2':0<=X2:=by positivity
 have hX3':0<=X3:=by positivity
 refine⟨insert 1 (closure O),hOc.insert 1,insert_nonempty _ _,X3+2*X2+1,
  by positivity,λf hf s hs hfs'=>?_⟩;have hfs:∀x∈closure O,‖f x‖<= s:=λx hx=>hfs' x (mem_insert_of_mem _ hx);obtain⟨h,hh,hEN⟩:=hE f hf s hs hfs;set F:G->ℂ:=λx=>b x*f x with hF;have hFe:expType (n:=n) F:=p5 P hb hf;have hFc:Continuous F:=hFe.1.continuous;set s2:ENNReal:=lB (s^2)with hs2;have hs2t:s2≠⊤:=lE;have hrle:∀N m:ℕ,r^(N+m)<= r^m:=λN m=>by
  rw[pow_add];exact aF5 (by simp) (pow_le_one' hr1 N)
 have hEt:∀N,(C1:ENNReal)*s2*r^N<⊤:=λN=>
  (lL (lL lM hs2t) (hrt N)).lt_top;have hhe:∀N,expType (n:=n) (h N):=by
  intro N;have hP:l4 P.w (λx=>1+D N x):=by
   have h3:=l7 P (l6 P.w 1) (l8 (l9 hSP N) (m6 P ht));simp only[nC]at h3;exact h3
  obtain⟨k,C',hkC⟩:=hP;obtain⟨A,hA⟩:=n0 (n:=n) P hM k C';exact(hA (h N) _ (hh N) hkC (n4 hK (hh N).continuous (λx=>aD5) (λx=>aD7) ((aD7.trans (hEN N)).trans_lt (hEt N)))).2
 have hfirst:∫⁻x,‖h (n+1) x‖ₑ^2/D (n+1) x∂μ<=C3*s2*r^0:=by
  rw[←aE0 _ hK.measurableSet];have h1:∫⁻x in K,‖h (n+1) x‖ₑ^2/D (n+1) x∂μ<=2*∫⁻x in K,‖h (n+1) x-F x‖ₑ^2/D (n+1) x∂μ+2*∫⁻x in K,‖F x‖ₑ^2/D (n+1) x∂μ:=by
   have h2:=q8 (μ:=μ) (A:=K) (u:=λx=>h (n+1) x-F x) (v:=λx=>-F x) ((hh (n+1)).continuous.sub hFc) (hDm (n+1));simpa only[sub_neg_eq_add,sub_add_cancel,enorm_neg]using h2
  have h2:∫⁻x in K,‖F x‖ₑ^2/D (n+1) x∂μ<=(β:ENNReal)^(n+1)*s2*Ib:=by
   calc
    ∫⁻x in K,‖F x‖ₑ^2/D (n+1) x∂μ
    <=∫⁻x in K,((β:ENNReal)^(n+1)*s2)*‖b x‖ₑ^2∂μ:=by
     refine xD hK.measurableSet λx hx=>?_;refine(hlow (n+1) x _).trans ?_;rw[hF,mul_assoc];refine aB8 ?_ _;rw[aF0,mul_pow,mul_comm];exact xO ((l2 hs).2 (hfs x (aE2 (hKO hx)))) _
    _=((β:ENNReal)^(n+1)*s2)*∫⁻x in K,‖b x‖ₑ^2∂μ:=aB9 _ _ (lL (nE lM) hs2t)
    _<=_:=aB8 (xV (hKO.trans aE2)) _
  have h3:=(hEN (n+1)).trans (aB8 (pow_le_one' hr1 (n+1)) _);set a1:=∫⁻x in K,‖h (n+1) x-F x‖ₑ^2/D (n+1) x∂μ;set a2:=∫⁻x in Kᶜ,‖h (n+1) x‖ₑ^2/D (n+1) x∂μ
  calc
   _<=(2*a1+2*((β:ENNReal)^(n+1)*s2*Ib))+2*a2:=
    add_le_add (h1.trans (add_le_add le_rfl (aB8 h2 _))) (zA (by simp) (by norm_num))
   _=2*(a1+a2)+2*((β:ENNReal)^(n+1)*s2*Ib):=by ring
   _<=2*(C1*s2*1)+2*((β:ENNReal)^(n+1)*s2*Ib):=add_le_add (aB8 h3 _) le_rfl
   _=_:=by
    rw[hC3];push_cast;rw[lF hIb.ne];ring
 have hdiff:∀N,∫⁻x,‖h (N+1) x-h N x‖ₑ^2/D (N+1) x∂μ<=C2*s2*r^N:=by
  intro N;rw[←aE0 _ hK.measurableSet];have h1:=q8 (μ:=μ) (A:=K) (u:=λx=>h (N+1) x-F x) (v:=λx=>h N x-F x) ((hh (N+1)).continuous.sub hFc) (hDm (N+1));simp only[sub_sub_sub_cancel_right]at h1;have h2:=q8 (μ:=μ) (A:=Kᶜ) (u:=h (N+1)) (v:=h N) (hh (N+1)).continuous (hDm (N+1));have h3:=hshiftI K N (λx=>h N x-F x);have h4:=hshiftI Kᶜ N (h N);have h5:=(hEN (N+1)).trans (aB8 ((pow_le_pow_right_of_le_one' hr1 (tO N))) _);have h6:=hEN N;set a1:=∫⁻x in K,‖h (N+1) x-F x‖ₑ^2/D (N+1) x∂μ;set a2:=∫⁻x in Kᶜ,‖h (N+1) x‖ₑ^2/D (N+1) x∂μ;set b1:=∫⁻x in K,‖h N x-F x‖ₑ^2/D N x∂μ;set b2:=∫⁻x in Kᶜ,‖h N x‖ₑ^2/D N x∂μ
  calc
   _<=(2*a1+2*(β*b1))+(2*a2+2*(β*b2)):=
    add_le_add (h1.trans (add_le_add le_rfl (aB8 h3 _))) (h2.trans (add_le_add le_rfl (aB8 h4 _)))
   _=2*(a1+a2)+2*β*(b1+b2):=by ring
   _<=2*(C1*s2*r^N)+2*β*(C1*s2*r^N):=add_le_add (aB8 h5 _) (aB8 h6 _)
   _=_:=by
    rw[hC2];push_cast;ring
 set t':Fin (J+1)->G->ℂ:=Fin.cons f t with ht'def;have ht':∀j,expType (n:=n) (t' j):=by
  intro j;refine Fin.cases ?_ (λi=>?_) j
  ·simpa[ht'def]using hf
  ·simpa[ht'def]using ht i
 have hTh':∀x,Th t' x=Th t x+‖f x‖ₑ^2:=by
  intro x;simp only[Th,ht'def,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ];ring
 obtain⟨Q',hQ',hQd'⟩:=hdiv (J+1) t' ht';set Ib0:=∫⁻x,‖b x‖ₑ^2/Sq gen.a x^N₀∂μ with hIb0;set Cf:ℝ≥0:=2*C1*(s^2).toNNReal+2*Ib0.toNNReal with hCf;have hrem:∀m,∫⁻x,‖F x-h (N₀+m) x‖ₑ^2/(Sq gen.a x^(N₀+m)*Th t' x)∂μ<=Cf*lB ((1:ℝ)^2)*r^m:=by
  intro m;have hDD:∀x,D (N₀+m) x<=Sq gen.a x^(N₀+m)*Th t' x:=λx=>by
   rw[hTh'];exact aB8 aD5 _
  rw[←aE0 _ hK.measurableSet];have h1:∫⁻x in K,‖F x-h (N₀+m) x‖ₑ^2/(Sq gen.a x^(N₀+m)*Th t' x)∂μ<=∫⁻x in K,‖h (N₀+m) x-F x‖ₑ^2/D (N₀+m) x∂μ:=by
   refine xJ λx=>?_;rw[enorm_sub_rev];exact mZ (hDD x) _
  have h2:=q8 (μ:=μ) (A:=Kᶜ) (u:=F) (v:=h (N₀+m)) hFc (q9 gen.hol (λj=>(ht' j).1) (N₀+m));have h3:∫⁻x in Kᶜ,‖h (N₀+m) x‖ₑ^2/(Sq gen.a x^(N₀+m)*Th t' x)∂μ<=∫⁻x in Kᶜ,‖h (N₀+m) x‖ₑ^2/D (N₀+m) x∂μ:=xJ λx=>mZ (hDD x) _;have h4:∫⁻x in Kᶜ,‖F x‖ₑ^2/(Sq gen.a x^(N₀+m)*Th t' x)∂μ<= r^m*Ib0:=by
   calc
    ∫⁻x in Kᶜ,‖F x‖ₑ^2/(Sq gen.a x^(N₀+m)*Th t' x)∂μ
    <=∫⁻x in Kᶜ,r^m*(‖b x‖ₑ^2/Sq gen.a x^N₀)∂μ:=by
     refine xD hK.measurableSet.compl λx hx=>?_;have hT0:Th t' x≠0:=by simp[Th]
     have hTt:Th t' x≠⊤:=by
      refine nU.2 ⟨nV,?_⟩;exact(nL.2 λj _=>nM aE4).ne
     have hfT:‖f x‖ₑ^2<=Th t' x:=by
      rw[hTh'];exact aD7
     have hρm:(ρ:ENNReal)^m≠0:=aD2 _ hρ0;have hρm':(ρ:ENNReal)^m≠⊤:=nE lM
     calc
      ‖F x‖ₑ^2/(Sq gen.a x^(N₀+m)*Th t' x)
      <=(‖b x‖ₑ^2*Th t' x)/((Sq gen.a x^N₀*(ρ:ENNReal)^m)*Th t' x):=by
       refine ENNReal.div_le_div ?_ ?_
       ·rw[hF,aF0,mul_pow];exact aB8 hfT _
       ·rw[pow_add];exact xO (aB8 (aD6 (hKc x hx) m) _) _
      _=‖b x‖ₑ^2/(Sq gen.a x^N₀*(ρ:ENNReal)^m):=ENNReal.mul_div_mul_right _ _ hT0 hTt
      _=_:=by
       rw[aD1,aD1,nI (tX hρm') (tX hρm),nS (a:=(ρ:ENNReal))];ring
    _=r^m*∫⁻x in Kᶜ,‖b x‖ₑ^2/Sq gen.a x^N₀∂μ:=aB9 _ _ (hrt m)
    _<=_:=aB8 (aF6 _ _) _
  have h5:=(hEN (N₀+m)).trans (aB8 (hrle N₀ m) _);set a1:=∫⁻x in K,‖h (N₀+m) x-F x‖ₑ^2/D (N₀+m) x∂μ;set a2:=∫⁻x in Kᶜ,‖h (N₀+m) x‖ₑ^2/D (N₀+m) x∂μ
  calc
   _<=2*a1+(2*(r^m*Ib0)+2*a2):=
    add_le_add (h1.trans (zA (by simp) (by norm_num))) (h2.trans (add_le_add (aB8 h4 _) (aB8 h3 _)))
   _=2*(a1+a2)+2*(r^m*Ib0):=by ring
   _<=2*(C1*s2*r^m)+2*(r^m*Ib0):=add_le_add (aB8 h5 _) le_rfl
   _=_:=by
    have e:s2=(((s^2).toNNReal:ℝ≥0):ENNReal):=rfl;rw[hCf,e];push_cast;rw[lF hbI.ne];simp;ring
 have q0:q (h (n+1))<=X3*s:=by
  obtain⟨g1,g2⟩:=r6 hs hθ0 hfirst;refine(hQd 0 (h (n+1)) (hh _) g1).trans ?_
  calc
   _<=Q*θ^0*(uT C3*s*(2*θ)⁻¹^0):=
    yZ g2 (by positivity)
   _=_:=by rw[hX3];ring
 have qd:∀j,q (λx=>h (n+1+(j+1)) x-h (n+1+j) x)<=X2*s*(1/2)^j:=by
  intro j;obtain⟨g1,g2⟩:=r6 hs hθ0 (hdiff (n+1+j));refine(hQd (j+1) _ ((hh _).sub (hh _)) g1).trans ?_
  calc
   _<=Q*θ^(j+1)*(uT C2*s*(2*θ)⁻¹^(n+1+j)):=
    yZ g2 (by positivity)
   _=Q*uT C2*s*(θ^(1+j)*(2*θ)⁻¹^(n+1+j)):=by ring
   _<=Q*uT C2*s*(θ^1*(1/2)^j):=yZ (r7 hθ 1 j (n+1)) (by positivity)
   _=_:=by rw[hX2];ring
 have qr:∀j,q (λx=>F x-h (n+1+(N₀+j)) x)<=Q'*uT Cf*θ^N₀*(1/2)^j:=by
  intro j;have hj:N₀+(n+1+j)=n+1+(N₀+j):=by ring
  have h1:=hrem (n+1+j);rw[hj]at h1;obtain⟨g1,g2⟩:=r6 yQ hθ0 h1;refine(hQd' (N₀+j) _ (hFe.1.sub (hh _)) g1).trans ?_
  calc
   _<=Q'*θ^(N₀+j)*(uT Cf*1*(2*θ)⁻¹^(n+1+j)):=
    yZ g2 (by positivity)
   _=Q'*uT Cf*(θ^(N₀+j)*(2*θ)⁻¹^(n+1+j)):=by ring
   _<=Q'*uT Cf*(θ^N₀*(1/2)^j):=yZ (r7 hθ N₀ j (n+1)) (by positivity)
   _=_:=by ring
 have qs:∀j,q (h (n+1+j))<=X3*s+2*(X2*s)*(1-(1/2)^j):=by
  intro j
  induction j with
  | zero=>simpa using q0
  | succ j ih=>
    refine(r9 P hq (hhe _) (hhe (n+1+j))).trans ?_;refine(add_le_add ih (qd j)).trans (yV ?_);ring
 have hall:∀j:ℕ,q F<=(X3*s+2*(X2*s))+Q'*uT Cf*θ^N₀*(1/2)^j:=by
  intro j;refine(r9 P hq hFe (hhe (n+1+(N₀+j)))).trans ?_;have h1:=qs (N₀+j);have h2:0<=2*(X2*s)*(1/2)^(N₀+j):=by positivity
  linarith[qr j]
 have hlim:Tendsto (λj:ℕ=>(X3*s+2*(X2*s))+Q'*uT Cf*θ^N₀*(1/2)^j) atTop (𝓝 ((X3*s+2*(X2*s))+Q'*uT Cf*θ^N₀*0)):=((aF7 (by norm_num) (by norm_num)).const_mul _).const_add _;rw[aA5,zV]at hlim;refine(ge_of_tendsto' hlim hall).trans ?_;linarith
theorem s5(P:PW G μ)(hM:b7 n μ)(hH:b8 n G μ)(hS:b9 n G μ)(crd:c0 n G){k₁:ℕ}(gen:c5 n P.w k₁)(p:Seminorm ℂ (expAlgebra (G:=G) (n:=n)))(hpm:∀f g,p (f*g)<=p f*p g)
 (hpb:∀w:Weight G,∃C:ℝ,0<C/\∀f:expAlgebra (G:=G) (n:=n),(∀x,‖(f:G->ℂ) x‖<=w.val x)->p f<=C)
 (b:expAlgebra (G:=G) (n:=n)){N₀:ℕ}
 (hbI:∫⁻x,‖(b:G->ℂ) x‖ₑ^2/Sq gen.a x^N₀∂μ<⊤):
 ∃K:Set G,IsCompact K/\K.Nonempty/\∃C:ℝ,0<C/\∀f:expAlgebra (G:=G) (n:=n),∀s:ℝ,0<= s->(∀x∈K,‖(f:G->ℂ) x‖<= s)->p (b*f)<=C*s:=by
 obtain⟨q,hq,hqp⟩:=p8 P p hpm hpb;obtain⟨K,hK,hKn,C,hC,h⟩:=s4 P hM hH hS crd gen hq ((p7 P _).1 b.2) hbI;refine⟨K,hK,hKn,C,hC,λf s hs hfs=>?_⟩;have h1:=h f ((p7 P _).1 f.2) s hs hfs;rw[←hqp];exact h1
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][TopologicalSpace G][Group G][ChartedSpace (V n) G][BorelSpace G][μ.IsHaarMeasure] in
theorem s6{F:V n->G->ℂ}{p₀:V n}{R:ℝ}(hR:0<R)(hd:∀y,DifferentiableOn ℂ (λp=>F p y) (sR p₀ R))(hm:∀p,AEStronglyMeasurable (F p) μ)(B:G->ℝ)(hB:Integrable B μ)(hle:∀ᵐy∂μ,∀p∈sR p₀ R,‖F p y‖<=B y):DifferentiableAt ℂ (λp=>∫y,F p y∂μ) p₀:=by
 have hb:∀p∈sR p₀ (R/2),sR p (R/2)⊆sR p₀ R:=λp hp=>
  Metric.ball_subset_ball' (by rw[tA]at hp;linarith);have hda:∀p∈sR p₀ R,∀y,HasFDerivAt (λp=>F p y) (fderiv ℂ (λp=>F p y) p) p:=
  λp hp y=>((hd y).differentiableAt (sT.mem_nhds hp)).hasFDerivAt;have hp0:p₀∈sR p₀ R:=sU hR;refine(aF8 (F':=λp y=>fderiv ℂ (λp=>F p y) p) (bound:=λy=>2*B y/(R/2)) (sW p₀ (xU hR)) (oT hm) ?_ ?_ ?_ ?_ ?_).differentiableAt
 ·exact hB.mono' (hm p₀) (hle.mono λy hy=>hy p₀ hp0)
 ·have hv:∀v:V n,AEStronglyMeasurable (λy=>fderiv ℂ (λp=>F p y) p₀ v) μ:=by
   intro v;refine aestronglyMeasurable_of_tendsto_ae (u:=atTop) (f:=λ(k:ℕ)y=>(k:ℂ)•(F (p₀+(k:ℂ)⁻¹•v) y-F p₀ y)) (λk=>?_) (oT λy=>?_)
   ·have h1:=((hm (p₀+(k:ℂ)⁻¹•v)).sub (hm p₀)).const_smul (k:ℂ);exact h1
   refine(hda p₀ hp0 y).lim v ?_;simp only[Complex.norm_natCast];exact tendsto_natCast_atTop_atTop
  have he:(λy=>fderiv ℂ (λp=>F p y) p₀)=λy=>∑j:Fin n,jY ℂ (V n) ℂ (jT (R:=ℂ) (φ:=λ_:Fin n=>ℂ) j) (fderiv ℂ (λp=>F p y) p₀ (λk=>if j=k then 1 else 0)):=by
   funext y;refine jZ λv=>?_;have h1:=qW (fderiv ℂ (λp=>F p y) p₀).toLinearMap v;rw[_root_.sum_apply];exact h1
  rw[he];exact Finset.aestronglyMeasurable_fun_sum _ λj _=>
   (kA _).comp_aestronglyMeasurable (hv _)
 ·refine hle.mono λy hy p hp=>?_;refine Complex.norm_fderiv_le_div_of_mapsTo_ball ((hd y).mono (hb p hp)) (λq hq=>?_) (xU hR);rw[mem_closedBall_iff_norm];have h1:=hy q (hb p hp hq);have h2:=hy p (hb p hp (sU (xU hR)))
  calc
   ‖F q y-F p y‖<=‖F q y‖+‖F p y‖:=norm_sub_le _ _
   _<=2*B y:=by linarith
 ·exact(hB.const_mul 2).div_const _
 ·exact oT λy p hp=>hda p (hb p hp (sU (xU hR))) y
lemma s7(a b:ENNReal):a*b<=a^2+b^2:=by
 rw[sq,sq];rcases le_total a b with h| h
 ·exact(aD0 h le_rfl).trans aD7
 ·exact(aD0 le_rfl h).trans aD5
omit[T2Space G][LieGroup 𝓘(ℂ,V n) ω G] in
include n in
lemma s8(ρ:G->ENNReal)(hρm:Measurable ρ){h:G->ℂ}(hhc:Continuous h){K:Set G}(hK:IsCompact K){C:ℝ≥0}(hC:∀x∈K,∫⁻y,‖h (x⁻¹*y)‖ₑ^2*ρ y∂μ<=C):∫⁻y,(∫⁻z in K,‖h (z⁻¹*y)‖ₑ^2∂μ)*ρ y∂μ<⊤:=by
 have hLC:LocallyCompactSpace G:=iC (V n) G;have e1:∀y,(∫⁻z in K,‖h (z⁻¹*y)‖ₑ^2∂μ)*ρ y=∫⁻z in K,‖h (z⁻¹*y)‖ₑ^2*ρ y∂μ:=by
  intro y;have e2:Continuous (λz:G=>‖h (z⁻¹*y)‖ₑ^2):=(lK 2).comp (hhc.comp (continuous_inv.mul wX)).enorm;exact(aF9 _ e2.measurable).symm
 have hq:Continuous (λs:G×G=>‖h (s.2⁻¹*s.1)‖ₑ^2):=
  (lK 2).comp (hhc.comp (wZ.inv.mul xA)).enorm;have hq2:Measurable (λs:G×G=>‖h (s.2⁻¹*s.1)‖ₑ^2*ρ s.1):=hq.measurable.mul (hρm.comp aG0)
 calc
  _=∫⁻y,∫⁻z in K,‖h (z⁻¹*y)‖ₑ^2*ρ y∂μ∂μ:=xE e1
  _=∫⁻z in K,∫⁻y,‖h (z⁻¹*y)‖ₑ^2*ρ y∂μ∂μ:=lintegral_lintegral_swap (f:=λy z=>‖h (z⁻¹*y)‖ₑ^2*ρ y) hq2.aemeasurable
  _<=∫⁻_ in K,(C:ENNReal)∂μ:=setLIntegral_mono yX λz hz=>hC z hz
  _=C*μ K:=xC _ _
  _<⊤:=lV nK hK.measure_lt_top
theorem s9(hM:b7 n μ)(ρ:G->ENNReal)(hρm:Measurable ρ)(hρf:∀x,ρ x≠⊤){b h:G->ℂ}(hb:a0 n b)(hbI:∫⁻y,‖b y‖ₑ^2*ρ y∂μ<⊤)(hh:a0 n h)
 (hloc:∀K:Set G,IsCompact K->∃C:ℝ≥0,∀x∈K,∫⁻y,‖h (x⁻¹*y)‖ₑ^2*ρ y∂μ<=C):
 a0 n (λx=>∫y,(ρ y).toReal•(conj (b y)*h (x⁻¹*y))∂μ):=by
 have hLC:LocallyCompactSpace G:=iC (V n) G;have:IsManifold 𝓘(ℂ,V n) 1 G:=IsManifold.of_le (n:=ω) le_top;obtain⟨W,-,hW,hW1,c,hc⟩:=hM univ aD8;intro x₀;obtain⟨Q,hQ,hQ0⟩:=exists_compact_mem_nhds x₀;have hK:IsCompact (Q*W):=hQ.mul hW;obtain⟨C,hC⟩:=hloc _ hK;obtain⟨Φ,hΦ⟩:∃Φ:G->ENNReal,Φ=λy=>∫⁻z in Q*W,‖h (z⁻¹*y)‖ₑ^2∂μ:=⟨_,rfl⟩;have hhc:Continuous h:=hh.continuous;have hbc:Continuous b:=hb.continuous;have hq:Measurable (λs:G×G=>‖h (s.2⁻¹*s.1)‖ₑ^2):=
  ((lK 2).comp
    (hhc.comp (wZ.inv.mul xA)).enorm).measurable;have hΦm:Measurable Φ:=by
  rw[hΦ];exact hq.lintegral_prod_right'
 have h1:∀x∈Q,∀y,‖h (x⁻¹*y)‖ₑ^2<=c*Φ y:=by
  intro x hx y;refine(hc (λu=>h (u⁻¹*y)) (k3 h hh y) x).trans ?_;rw[hΦ];refine aD0 le_rfl (xV ?_);rintro _ ⟨z,hz,rfl⟩;exact vP hx hz
 have h2:∫⁻y,Φ y*ρ y∂μ<⊤:=by
  rw[hΦ];exact s8 (n:=n) ρ hρm hhc hK hC
 have hbm:Measurable (λy=>‖b y‖ₑ^2*ρ y):=(hbc.enorm.measurable.pow_const 2).mul hρm;have hBm:Measurable (λy=>‖b y‖ₑ^2*ρ y+c*(Φ y*ρ y)):=hbm.add ((hΦm.mul hρm).const_mul _);have hBI:∫⁻y,‖b y‖ₑ^2*ρ y+c*(Φ y*ρ y)∂μ≠⊤:=by
  have e3:Measurable (λy=>Φ y*ρ y):=hΦm.mul hρm;rw[aF4 hbm,aG1 _ e3];exact(nG.2 ⟨hbI,lV nK h2⟩).ne
 obtain⟨e,he⟩:∃e,e=chartAt (V n) x₀:=⟨_,rfl⟩;have hx:x₀∈e.source:=by rw[he];exact xS _ x₀
 have hn:{p| p∈e.target/\e.symm p∈Q}∈𝓝 (e x₀):=by
  refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx)) ?_;refine(e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds ?_;rwa[e.left_inv hx]
 obtain⟨R,hR,hRs⟩:=sV.1 hn;have hD:DifferentiableAt ℂ (λp=>∫y,(ρ y).toReal•(conj (b y)*h ((e.symm p)⁻¹*y))∂μ) (e x₀):=by
  refine s6 (F:=λp y=>(ρ y).toReal•(conj (b y)*h ((e.symm p)⁻¹*y))) hR (λy=>?_) (λp=>?_) _ (integrable_toReal_of_lintegral_ne_top hBm.aemeasurable hBI) ?_
  ·have h3:=d5 (k3 h hh y) x₀;rw[←he]at h3;have h5:=((h3.mono λp hp=>(hRs hp).1).const_mul (conj (b y))).const_smul (ρ y).toReal;exact h5
  ·exact hρm.ennreal_toReal.aestronglyMeasurable.smul
    ((iG.comp hbc).mul
      (hhc.comp (wX.mul aB7))).aestronglyMeasurable
  ·refine(ae_lt_top hBm hBI).mono λy hy p hp=>?_;rw[←toReal_enorm];refine nR hy.ne ?_;have e2:‖(ρ y).toReal•(conj (b y)*h ((e.symm p)⁻¹*y))‖ₑ=‖b y‖ₑ*‖h ((e.symm p)⁻¹*y)‖ₑ*ρ y:=by
    rw[enorm_smul,aF0,Real.enorm_eq_ofReal mS,nF (hρf y),mul_comm,RCLike.enorm_conj]
   rw[e2,←mul_assoc,←add_mul];refine aD0 ((s7 _ _).trans ?_) le_rfl;exact add_le_add le_rfl (h1 _ (hRs hp).2 y)
 have h4:MDifferentiableAt 𝓘(ℂ,V n) 𝓘(ℂ,V n) e x₀:=by
  rw[he];exact mdifferentiableAt_atlas (chart_mem_atlas _ x₀) (xS _ x₀)
 refine(hD.mdifferentiableAt.comp x₀ h4).congr_of_eventuallyEq ?_;filter_upwards[e.open_source.mem_nhds hx]with x hx';simp only[qG,e.left_inv hx']
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure][ChartedSpace (V n) G] in
lemma t6(P:PW G μ){f:G->ℂ}{C:ℝ≥0}{k:ℕ}(h:∀x,‖f x‖ₑ^2<=C*lB (P.w x)^k):a7 P.w k (uT C) f:=by
 intro x;have h0:0<=P.w x:=by linarith[P.one_le x]
 refine(l2 (by positivity)).1 ((h x).trans ?_);rw[mul_pow,uR C.coe_nonneg,lO C.coe_nonneg,mH,
  ←lR h0];refine aD0 le_rfl (lP ?_);rw[←pow_mul];exact yH (P.one_le x) (by omega)
lemma t7(P:PW G μ){T:ℕ->G->ℂ}(hT:∀m,a0 n (T m)){k:ℕ}{C:ℝ}(hC:0<C)(hb:∀m,a7 P.w k C (T m))(h0:∀x,Tendsto (λm=>T m x) atTop (𝓝 0)){ε:ℝ}(hε:0<ε):∃m,a7 P.w (k+1) ε (T m):=by
 obtain⟨K,hK,hKs⟩:=P.proper (C/ε);have hw:∀x,0<P.w x:=λx=>by linarith[P.one_le x]
 choose U hU hUe using λx=>j8 (n:=n) P.w P.one_le P.locBound k x (ε/(2*C)) (by positivity);obtain⟨t,-,ht⟩:=hK.elim_nhds_subcover U (λx _=>hU x);have h1:∀ᶠm in atTop,∀x∈t,‖T m x‖<ε/2:=by
  rw[Filter.eventually_all_finset];intro x _;have:=(h0 x).norm;rw[zU]at this;exact this.eventually_lt_const (xU hε)
 obtain⟨m,hm⟩:=h1.exists;refine⟨m,λx=>?_⟩;by_cases hx:P.w x<=C/ε
 ·obtain⟨z,hz,hxz⟩:=yC.1 (ht (hKs hx));have h2:=hUe z (λx=>(C:ℂ)⁻¹*T m x) (by simpa using k2 (T m) (hT m) 1 (C:ℂ)⁻¹)
   (λy=>by
     rw[zE,aC8,iF,uP,abs_of_pos hC,one_mul,yT hC];exact hb m y) x hxz;rw[←mul_sub,zE,aC8,iF,uP,abs_of_pos hC,yT hC]at h2;have h3:C*(ε/(2*C))=ε/2:=by field_simp
  rw[h3]at h2;have h4:‖T m x‖<=‖T m x-T m z‖+‖T m z‖:=by
   calc
    ‖T m x‖=‖(T m x-T m z)+T m z‖:=by rw[sub_add_cancel]
    _<=_:=zC _ _
  have h5:ε*1<=ε*P.w x^(k+1):=yZ (yI (P.one_le x)) hε.le;linarith[hm z hz]
 ·rw[not_le,aB2 hε]at hx;refine(hb m x).trans ?_;have h6:=pow_pos (hw x) k;rw[yG];nlinarith
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma t8(P:PW G μ){k₁:ℕ}(gen:c5 n P.w k₁)(x:G):Sq gen.a x≠⊤:=by
 obtain⟨k,C,h⟩:=o5 P gen;exact((h x).trans_lt (lV nK (nM mG))).ne
lemma t9(P:PW G μ){k₁:ℕ}(gen:c5 n P.w k₁){f:G->ℂ}(hf:a0 n f){c:ℝ}(hc:0<=c)(hfb:a7 P.w k₁ c f)(x:G):‖f x‖ₑ^2<=lB (c^2)*(gen.B*Sq gen.a x):=by
 rcases hc.eq_or_lt with rfl| hc
 ·have h1:f x=0:=norm_le_zero_iff.1 (by simpa using hfb x);simp[h1]
 ·have h1:=gen.dom (λx=>(c:ℂ)⁻¹*f x)
   (by simpa using k2 f hf 1 (c:ℂ)⁻¹) (λy=>by
     rw[zE,aC8,iF,uP,abs_of_pos hc,one_mul,yT hc];exact hfb y) x;have h2:f x=(c:ℂ)*((c:ℂ)⁻¹*f x):=by rw[mul_inv_cancel_left₀ (iH.2 hc.ne')]
  have h3:‖(c:ℂ)‖ₑ^2=lB (c^2):=by rw[l1,iF,uP,sq_abs]
  calc
   ‖f x‖ₑ^2=lB (c^2)*‖(c:ℂ)⁻¹*f x‖ₑ^2:=by rw[←h3,←mul_pow,←aF0,←h2]
   _<=_:=aD0 le_rfl h1
lemma u1(P:PW G μ){k₁:ℕ}(gen:c5 n P.w k₁)(x:G):1<=gen.B*Sq gen.a x:=by
 have h1:=gen.dom (λ_=>1) mdifferentiable_const (λy=>by
  rw[norm_one,one_mul];exact yI (P.one_le y)) x;simpa using h1
lemma u2(P:PW G μ){k₁:ℕ}(gen:c5 n P.w k₁)(x:G):Sq gen.a x≠0:=by
 intro h;have h1:=u1 P gen x;rw[h,aA5]at h1;exact absurd h1 (by simp)
lemma u3(P:PW G μ){k₁:ℕ}(gen:c5 n P.w k₁){f:G->ℂ}(hf:a0 n f){c:ℝ}(hc:0<=c)(hfb:a7 P.w k₁ c f)(u v:G):‖f (u⁻¹*v)‖ₑ^2<=lB (c^2)*(gen.B*Sq gen.a u*(gen.B*Sq gen.a v)):=by
 have hw:∀x,0<=P.w x:=λx=>by linarith[P.one_le x]
 obtain⟨t,ht⟩:∃t,t=(gen.B*Sq gen.a v).toReal:=⟨_,rfl⟩;have ht0:0<=t:=by rw[ht];exact mS
 have htv:lB t=gen.B*Sq gen.a v:=by rw[ht,nF (lL lM (t8 P gen v))]
 have h1:∀u,‖f (u⁻¹*v)‖<=c*uT t*P.w u^k₁:=by
  intro u;have h2:=t9 P gen (f:=λz=>f (u⁻¹*z)) (by simpa using k2 f hf u⁻¹ 1)
   (c:=c*P.w u^k₁) (yS hc (aC6 (hw u) _)) (λz=>by
     refine(hfb _).trans ?_;rw[mul_assoc,←mul_pow];refine yZ (aB0 (hw _) ?_ _) hc;have:=P.mul_le u⁻¹ z;rwa[P.inv]at this) v;rw[←htv,←lO (aA8 _)]at h2;refine(l2 (yS (yS hc (uQ _)) (aC6 (hw u) _))).1 (h2.trans (yV (congrArg _ ?_)));rw[mul_pow,mul_pow,mul_pow,uR ht0];ring
 have h3:=t9 P gen (k3 f hf v) (yS hc (uQ t)) h1 u;refine h3.trans (yV ?_);rw[mul_pow,uR ht0,lO (aA8 _),htv];ring
lemma u4(P:PW G μ){k₁:ℕ}(gen:c5 n P.w k₁)(crd:c0 n G)(hg:∀j,∃c:ℝ,a7 P.w k₁ c (crd.g j)):∃C:ℝ≥0,∀u v:G,Th crd.g (u⁻¹*v)<=C*(Sq gen.a u*Sq gen.a v):=by
 choose c hc using hg;refine⟨(1+∑j,(|c j|^2).toNNReal)*(gen.B*gen.B),λu v=>?_⟩;have hw:∀x,0<=P.w x:=λx=>by linarith[P.one_le x]
 have h1:(1:ENNReal)<=gen.B*Sq gen.a u*(gen.B*Sq gen.a v):=one_le_mul (u1 P gen u) (u1 P gen v);have h2:∀j,‖crd.g j (u⁻¹*v)‖ₑ^2<=lB (|c j|^2)*(gen.B*Sq gen.a u*(gen.B*Sq gen.a v)):=λj=>
  u3 P gen (crd.exp j).1 (aC3 _) (λx=>(hc j x).trans (wS (le_abs_self _) (aC6 (hw x) _))) u v
 calc
  Th crd.g (u⁻¹*v)<=gen.B*Sq gen.a u*(gen.B*Sq gen.a v)+
   ∑j,lB (|c j|^2)*(gen.B*Sq gen.a u*(gen.B*Sq gen.a v)):=
   add_le_add h1 (pG λj _=>h2 j)
  _=_:=by
   rw[←pP];push_cast;simp only[lB];ring
lemma u5(P:PW G μ)(crd:c0 n G){k₁:ℕ}(gen:c5 n P.w k₁)(hg:∀j,∃c:ℝ,a7 P.w k₁ c (crd.g j)){h:G->ℂ}{N:ℕ}(hI:∫⁻x,‖h x‖ₑ^2/Th crd.g x^N∂μ<⊤):∃C:ℝ≥0,∀x,∫⁻y,‖h (x⁻¹*y)‖ₑ^2*(Sq gen.a y^N)⁻¹∂μ<=C*Sq gen.a x^N:=by
 obtain⟨C,hC⟩:=u4 P gen crd hg;refine⟨C ^N*(∫⁻x,‖h x‖ₑ^2/Th crd.g x^N∂μ).toNNReal,λx=>?_⟩;have hp:∀y,‖h (x⁻¹*y)‖ₑ^2*(Sq gen.a y^N)⁻¹<=C ^N*Sq gen.a x^N*(‖h (x⁻¹*y)‖ₑ^2/Th crd.g (x⁻¹*y)^N):=by
  intro y;have s0:Sq gen.a y^N≠0:=aD2 _ (u2 P gen y);have s1:Sq gen.a y^N≠⊤:=nE (t8 P gen y);have t0:Th crd.g (x⁻¹*y)^N≠0:=aD2 _ (ne_of_gt (lt_of_lt_of_le one_pos aD5));have t1:Th crd.g (x⁻¹*y)^N≠⊤:=by
   refine nE (nU.2 ⟨nV,?_⟩);exact nW.2 λj _=>nE aF1
  have h2:Th crd.g (x⁻¹*y)^N<=C ^N*Sq gen.a x^N*Sq gen.a y^N:=by
   rw[mul_assoc,←mul_pow,←mul_pow];exact aD6 (hC x y) N
  have h3:(Sq gen.a y^N)⁻¹<=C ^N*Sq gen.a x^N*(Th crd.g (x⁻¹*y)^N)⁻¹:=by
   calc
    (Sq gen.a y^N)⁻¹=Th crd.g (x⁻¹*y)^N*(Th crd.g (x⁻¹*y)^N)⁻¹*
     (Sq gen.a y^N)⁻¹:=by rw[nJ t0 t1,one_mul]
    _<=C ^N*Sq gen.a x^N*Sq gen.a y^N*(Th crd.g (x⁻¹*y)^N)⁻¹*(Sq gen.a y^N)⁻¹:=aD0 (aD0 h2 le_rfl) le_rfl
    _=C ^N*Sq gen.a x^N*(Th crd.g (x⁻¹*y)^N)⁻¹*(Sq gen.a y^N*(Sq gen.a y^N)⁻¹):=by ring
    _=_:=by rw[nJ s0 s1,mul_one]
  calc
   _<=‖h (x⁻¹*y)‖ₑ^2*(C ^N*Sq gen.a x^N*(Th crd.g (x⁻¹*y)^N)⁻¹):=
    aD0 le_rfl h3
   _=_:=by rw[aD1];ring
 have hx1:(C:ENNReal)^N*Sq gen.a x^N≠⊤:=lL (nE lM) (nE (t8 P gen x))
 calc
  _<=∫⁻y,C ^N*Sq gen.a x^N*(‖h (x⁻¹*y)‖ₑ^2/Th crd.g (x⁻¹*y)^N)∂μ:=
   xJ hp
  _=C ^N*Sq gen.a x^N*∫⁻y,‖h (x⁻¹*y)‖ₑ^2/Th crd.g (x⁻¹*y)^N∂μ:=aB9 _ _ hx1
  _=C ^N*Sq gen.a x^N*∫⁻y,‖h y‖ₑ^2/Th crd.g y^N∂μ:=by rw[aG2 (λy=>‖h y‖ₑ^2/Th crd.g y^N) x⁻¹]
  _=_:=by
   rw[lZ,lF hI.ne,lX];ring
theorem u6(P:PW G μ)(hM:b7 n μ)(crd:c0 n G){k₁:ℕ}(gen:c5 n P.w k₁)(hg:∀j,∃c:ℝ,a7 P.w k₁ c (crd.g j)){h:G->ℂ}(hh:a0 n h)(h1:h 1=1){N:ℕ}(hI:∫⁻x,‖h x‖ₑ^2/Th crd.g x^N∂μ<⊤):∃α b:ℕ->expAlgebra (G:=G) (n:=n),(∀i,∫⁻x,‖(b i:G->ℂ) x‖ₑ^2/Sq gen.a x^N∂μ<⊤)/\∀p:Seminorm ℂ (expAlgebra (G:=G) (n:=n)),(∀f g,p (f*g)<=p f*p g)->
 (∀w:Weight G,∃C:ℝ,0<C/\∀f:expAlgebra (G:=G) (n:=n),(∀x,‖(f:G->ℂ) x‖<=w.val x)->p f<=C)->
 ∃m:ℕ,p (1-∑i∈pK m,α i*b i)<=1/2:=by
 obtain⟨C,hC⟩:=u5 P crd gen hg hI;have hSm:Measurable (Sq gen.a):=rX λi=>(gen.hol i).continuous.enorm.measurable.pow_const 2;have hpS:l4 P.w (λx=>Sq gen.a x^N):=l9 (o5 P gen) N;obtain⟨ρ,hρ⟩:∃ρ:G->ENNReal,ρ=λy=>(Sq gen.a y^N)⁻¹:=⟨_,rfl⟩;have hρm:Measurable ρ:=by rw[hρ];exact(hSm.pow_const N).inv
 have hρf:∀x,ρ x≠⊤:=λx=>by
  rw[hρ];exact mC.2 (aD2 _ (u2 P gen x))
 have hρl:∀x:G,∃U∈𝓝 x,∃δ:ENNReal,δ≠0/\∀y∈U,δ<=ρ y:=by
  intro x;obtain⟨U,hU,hxU,c,hc⟩:=m7 P hpS x;refine⟨U,hU.mem_nhds hxU,(c:ENNReal)⁻¹,nX.2 lM,
   λy hy=>?_⟩;rw[hρ];exact nY.2 (hc y hy)
 have hC':∀x,∫⁻y,‖h (x⁻¹*y)‖ₑ^2*ρ y∂μ<=C*Sq gen.a x^N:=by rw[hρ];exact hC
 obtain⟨b,hb1,-,-,hb4,hb5⟩:=j7 (n:=n) hM ρ hρm hρf hρl;have hfin:∀x,∫⁻y,‖h (x⁻¹*y)‖ₑ^2*ρ y∂μ<⊤:=λx=>
  (hC' x).trans_lt (lV nK (nM (t8 P gen x).lt_top));obtain⟨α,hα⟩:∃α:ℕ->G->ℂ,α=λi x=>
  ∫y,(ρ y).toReal•(conj (b i y)*h (x⁻¹*y))∂μ:=⟨_,rfl⟩;have hαH:∀i,a0 n (α i):=by
  intro i;rw[hα];refine s9 hM ρ hρm hρf (hb1 i).1 ((hb1 i).2.trans_lt nZ) hh ?_;intro K hK;obtain⟨c,-,hc⟩:=m8 P hpS hK;refine⟨C*c,λx hx=>(hC' x).trans ?_⟩;rw[lZ];exact aD0 le_rfl (hc x hx)
 have hα2:∀x,∑'i,‖α i x‖ₑ^2<=C*Sq gen.a x^N/\HasSum (λi=>α i x*b i x) 1:=by
  intro x;obtain⟨c,hc1,hc2,hc3⟩:=hb4 (λy=>h (x⁻¹*y)) (by simpa using k2 h hh x⁻¹ 1) (hfin x);have e:∀i,c i=α i x:=λi=>by rw[hc1 i,hα]
  simp only[e]at hc2 hc3;have h2:=hc3 x;rw[yL,h1]at h2;exact⟨hc2.trans (hC' x),h2⟩
 obtain⟨k,C₁,hk⟩:=hpS;obtain⟨A,hA⟩:=m9 (n:=n) P hM k C₁;have hbS:∀x,Sq b x<=A*lB (P.w x)^k:=by
  intro x;refine hb5 x _ λf hf _=>?_;have h2:=hA f _ hf hk x;rw[hρ];simpa only[aD1]using h2
 have hαS:∀x,∑'i,‖α i x‖ₑ^2<=C*(C₁*lB (P.w x)^k):=λx=>
  (hα2 x).1.trans (aD0 le_rfl (hk x));have hbE:∀i,expType (n:=n) (b i):=λi=>
  k9 P (hb1 i).1 (t6 P λx=>(lQ i).trans (hbS x));have hαE:∀i,expType (n:=n) (α i):=λi=>
  k9 P (hαH i) (t6 P (C:=C*C₁) λx=>(lQ i).trans ((hαS x).trans (yV (by rw[lZ,mul_assoc]))));refine⟨λi=>⟨α i,(p7 P _).2 (hαE i)⟩,λi=>⟨b i,(p7 P _).2 (hbE i)⟩,
  λi=>?_,λp hpm hpb=>?_⟩
 ·have h2:=(hb1 i).2.trans_lt nZ;rw[hρ]at h2;simpa only[aD1]using h2
 obtain⟨T,hT⟩:∃T:ℕ->expAlgebra (G:=G) (n:=n),T=λm=>1-∑i∈pK m,
  (⟨α i,(p7 P _).2 (hαE i)⟩:expAlgebra (G:=G) (n:=n))*
    ⟨b i,(p7 P _).2 (hbE i)⟩:=⟨_,rfl⟩;have hTx:∀m x,(T m:G->ℂ) x=1-∑i∈pK m,α i x*b i x:=by
  intro m x;rw[hT];simp[pQ]
 have hT0:∀x,Tendsto (λm=>(T m:G->ℂ) x) atTop (𝓝 0):=by
  intro x;have h2:=((hα2 x).2.tendsto_sum_nat).const_sub 1;rw[aG3]at h2;simpa only[hTx]using h2
 have hTb:∀m,a7 P.w (2*k) (uT (C*C₁*A:ℝ≥0)) (T m:G->ℂ):=by
  intro m;refine t6 P λx=>?_;have h2:HasSum (λi=>α (i+m) x*b (i+m) x) ((T m:G->ℂ) x):=by
   rw[hTx];exact(hasSum_nat_add_iff' (f:=λi=>α i x*b i x) m).2 (hα2 x).2
  refine(k5 _ _ _ h2).trans ?_;have h3:∑'i,‖α (i+m) x‖ₑ^2<=C*(C₁*lB (P.w x)^k):=
   (oA (add_left_injective m) (λi=>‖α i x‖ₑ^2)).trans (hαS x);have h4:∑'i,‖b (i+m) x‖ₑ^2<=A*lB (P.w x)^k:=
   (oA (add_left_injective m) (λi=>‖b i x‖ₑ^2)).trans (hbS x);refine(aD0 h3 h4).trans (yV ?_);push_cast;ring
 obtain⟨q,hq,hqp⟩:=p8 P p hpm hpb;obtain⟨D,hD,hDq⟩:=hq.bdd (2*k+1);have hTH:∀m,a0 n (T m:G->ℂ):=λm=>((p7 P _).1 (T m).2).1;obtain⟨m,hm⟩:=t7 P hTH (C:=uT (C*C₁*A:ℝ≥0)+1)
  (by positivity) (λm x=>(hTb m x).trans (wS (by linarith) (aC6 (by linarith[P.one_le x]) _))) hT0 (ε:=1/(2*D)) (by positivity);refine⟨m,?_⟩;have h2:=hDq _ _ (by positivity) (hTH m) hm;rw[hqp,hT]at h2;refine h2.trans (yV ?_);field_simp
theorem u7(P:PW G μ)(hM:b7 n μ)(hH:b8 n G μ)(hS:b9 n G μ)(crd:c0 n G):envelopeSeminorms (G:=G) (n:=n):=by
 intro p hpm hpb;have hw:∀x,0<=P.w x:=λx=>by linarith[P.one_le x]
 choose k c hc using λj=>m4 P (crd.exp j);obtain⟨k₁,hk₁,⟨gen⟩⟩:=k8 P hM (o1 P hM hH crd) (∑j,k j);have hg:∀j,∃c:ℝ,a7 P.w k₁ c (crd.g j):=λj=>by
  refine⟨|c j|,λx=>(hc j x).trans ?_⟩;refine yR (le_abs_self _) (yH (P.one_le x) ?_) (aC6 (hw x) _) (aC3 _);exact(oV (f:=k) (λ_ _=>tT _) (oX j)).trans hk₁
 obtain⟨h,hh,h1,N,hI⟩:=o0 hM hH crd;obtain⟨α,b,hb,H⟩:=u6 P hM crd gen hg hh h1 hI;obtain⟨m,hm⟩:=H p hpm hpb;choose K hK hKn C hC hKC using λi=>s5 P hM hH hS crd gen p hpm hpb (b i) (hb i);have hK':IsCompact ({1}∪⋃i∈pK m,K i):=yF.union ((pK m).isCompact_biUnion λi _=>hK i);have hS0:0<=∑i∈pK m,p (α i)*C i:=pH λi _=>yS (apply_nonneg p _) (hC i).le;refine⟨_,hK',⟨1,tW rfl⟩,2*(∑i∈pK m,p (α i)*C i)+1,by linarith,
  λf=>?_⟩;have hf:Continuous (f:G->ℂ):=((p7 P _).1 f.2).1.continuous;obtain⟨x,hx,hmax⟩:=hK'.exists_isMaxOn ⟨1,tW rfl⟩ hf.norm.continuousOn;refine⟨x,hx,?_⟩;have h2:∀i∈pK m,p (α i*b i*f)<=p (α i)*C i*‖(f:G->ℂ) x‖:=by
  intro i hi;rw[mul_assoc,mul_assoc];refine(hpm _ _).trans (yZ ?_ (apply_nonneg p _));refine hKC i f _ (wT _) λy hy=>hmax ?_;exact tX (yC.2 ⟨i,hi,hy⟩)
 have h3:f=(1-∑i∈pK m,α i*b i)*f+∑i∈pK m,α i*b i*f:=by
  rw[←pP];ring
 have h4:p f<=1/2*p f+(∑i∈pK m,p (α i)*C i)*‖(f:G->ℂ) x‖:=by
  calc
   p f<=p ((1-∑i∈pK m,α i*b i)*f)+
    p (∑i∈pK m,α i*b i*f):=by
    conv_lhs=>rw[h3]
    exact map_add_le_add p _ _
   _<=_:=by
    refine add_le_add ((hpm _ _).trans (wS hm (apply_nonneg p _))) ?_;rw[pP];exact(Finset.le_sum_of_subadditive p (zN p).le (map_add_le_add p) _ _).trans (pG h2)
 linarith[wT ((f:G->ℂ) x)]
end
section
universe u
theorem u8(H:∀(n:ℕ)(G:Type u)[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][ChartedSpace (V n) G][LieGroup 𝓘(ℂ,V n) ω G][MeasurableSpace G][BorelSpace G](μ:Measure G)[μ.IsHaarMeasure],stein n G->(∃K:Set G,IsCompact K/\vU K=⊤)->separatesIdentity (G:=G) (n:=n)->b8 n G μ/\b9 n G μ):type_of% @OMA.S_arxiv_2002_03617.main.{u}:=by
 intro n G _ _ _ _ _ _ _ hst hG;constructor
 ·intro hsep;have hLC:LocallyCompactSpace G:=iC (V n) G;let _:MeasurableSpace G:=borel G;have:BorelSpace G:=⟨rfl⟩;obtain⟨hH,hS⟩:=H n G sM hst hG hsep;obtain⟨P⟩:=e0 (n:=n) (μ:=(sM:Measure G)) hG;obtain⟨crd⟩:=g9 (n:=n) (G:=G) hsep;have hM:b7 n (sM:Measure G):=d6;obtain⟨k₁,-,⟨gen⟩⟩:=k8 P hM (o1 P hM hH crd) 0;exact⟨o7 P hM hH crd gen,u7 P hM hH hS crd⟩
 ·rintro⟨hd,-⟩ x hx;obtain⟨f,hf,hfx⟩:=hst.2 x 1 hx;have h0:0< ‖f x-f 1‖:=norm_pos_iff.2 (sub_ne_zero.2 hfx);obtain⟨h,hh,hfh⟩:=hd f hf {x,1} ((finite_singleton _).insert _).isCompact (‖f x-f 1‖/2) (xU h0);refine⟨h,hh,λhe=>?_⟩;have h1:=hfh x (tW rfl);have h2:=hfh 1 (tX rfl);have h3:‖f x-f 1‖<=‖f x-h x‖+‖f 1-h 1‖:=by
   calc
    ‖f x-f 1‖=‖(f x-h x)-(f 1-h 1)‖:=by rw[he];congr 1;ring
    _<=_:=norm_sub_le _ _
  linarith
end
section
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][ChartedSpace (V n) G][LieGroup 𝓘(ℂ,V n) ω G][MeasurableSpace G][BorelSpace G]{μ:Measure G}[μ.IsHaarMeasure]
noncomputable def Sm(a:ℕ->G->ℂ)(m:ℕ)(x:G):ENNReal:=∑i∈pK m,‖a i x‖ₑ^2
lemma u9(hM:b7 n μ){f:ℕ->G->ℂ}(hf:∀i,a0 n (f i))(hfi:∀K:Set G,IsCompact K->∑'i,∫⁻x in K,‖f i x‖ₑ^2∂μ≠⊤){K:Set G}(hK:IsCompact K){ε:ENNReal}(hε:ε≠0):∃M:ℕ,∀m≥M,∀x∈K,∑'i,‖f (i+m) x‖ₑ^2<=ε:=by
 obtain⟨W,-,hW,-,c,hc⟩:=hM univ aD8;have h1:=ENNReal.tendsto_sum_nat_add _ (hfi (K*W) (hK.mul hW));have h2:=ENNReal.Tendsto.const_mul (a:=(c:ENNReal)) h1 (tX lM);rw[aA5]at h2;obtain⟨M,hM'⟩:=eventually_atTop.1 (h2.eventually_le_const (pos_iff_ne_zero.2 hε));refine⟨M,λm hm x hx=>yU ?_ (hM' m hm)⟩;rw[←mP];refine lS λi=>(hc _ (hf (i+m)) x).trans ?_;refine aD0 le_rfl (xV ?_);rintro _ ⟨z,hz,rfl⟩;exact vP hx hz
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][MeasurableSpace G][BorelSpace G][Group G][ChartedSpace (V n) G] in
lemma v1{s:G->ENNReal}(hs:a8 s){K:Set G}(hK:IsCompact K):∃C:ℝ≥0,∀x∈K,s x<=C:=by
 choose U hU hx C hC using hs;obtain⟨t,-,ht⟩:=hK.elim_nhds_subcover U (λx _=>(hU x).mem_nhds (hx x));refine⟨∑x∈t,C x,λy hy=>?_⟩;obtain⟨x,hxt,hyx⟩:=yC.1 (ht hy);refine(hC x y hyx).trans (oB.2 ?_);exact oV (f:=C) (λ_ _=>zero_le) hxt
lemma v2(f:ℕ->G->ℂ)(m:ℕ)(x:G):Sq f x=Sm f m x+∑'i,‖f (i+m) x‖ₑ^2:=(oC.sum_add_tsum_nat_add' (f:=λi=>‖f i x‖ₑ^2) (k:=m)).symm
lemma v3{a:ℕ->G->ℂ}(hs:a8 (Sq a)){J:ℕ}{t:Fin J->G->ℂ}(ht:∀j,a0 n (t j))(k:ℕ):a8 (λx=>Sq a x^k*Th t x):=by
 intro x;obtain⟨U,hU,hxU,C,hC⟩:=hs x;have h2:Continuous (Th t):=wX.add (aE3 _ λj _=>
  (lK 2).comp (ht j).continuous.enorm);have h3:Th t x≠⊤:=nU.2 ⟨nV,nW.2 λj _=>nE aF1⟩;refine⟨U∩Th t⁻¹' Iio (Th t x+1),hU.inter (isOpen_Iio.preimage h2),⟨hxU,nN h3 wL⟩,C ^k*(Th t x+1).toNNReal,λy hy=>?_⟩;rw[lZ,lX,lF (nU.2 ⟨h3,nV⟩)];exact aD0 (aD6 (hC y hy.1) k) (aE8 hy.2)
lemma v4(hM:b7 n μ){a g:ℕ->G->ℂ}(ha:∀i,a0 n (a i))(hs:a8 (Sq a))(hg:∀i,a0 n (g i))(hgi:∀K:Set G,IsCompact K->∑'i,∫⁻x in K,‖g i x‖ₑ^2∂μ≠⊤){F:G->ℂ}(hF:a0 n F){U:Set G}(hU:Dense U)(h:∀x∈U,HasSum (λi=>a i x*g i x) (F x))(x:G):HasSum (λi=>a i x*g i x) (F x):=by
 have hLC:LocallyCompactSpace G:=iC (V n) G;obtain⟨K,hK,hKx⟩:=exists_compact_mem_nhds x;obtain⟨C,hC⟩:=v1 hs hK;have hxK:=yA hKx;have hshift:∀(f:ℕ->G->ℂ)(m:ℕ)(y:G),∑'i,‖f (i+m) y‖ₑ^2<=Sq f y:=
  λf m y=>by rw[v2 f m y];exact aD7
 have key:∀ε:ENNReal,ε≠0->∃M:ℕ,∀m≥M,‖F x-∑i∈pK m,a i x*g i x‖ₑ^2<=C*ε:=by
  intro ε hε;obtain⟨M,hM'⟩:=u9 hM hg hgi hK hε;refine⟨M,λm hm=>?_⟩;have hcl:IsClosed {y| ‖F y-∑i∈pK m,a i y*g i y‖ₑ^2<=C*ε}:=by
   refine aE5 ((lK 2).comp (hF.continuous.sub (aE3 _ λi _=>(ha i).continuous.mul (hg i).continuous)).enorm) wX
  have h1:x∈closure (interior K∩U):=hU.open_subset_closure_inter yJ (yB.2 hKx);refine aA1 ?_ hcl h1;rintro y ⟨hyK,hyU⟩;have hyK':=yM hyK;have h2:HasSum (λi=>a (i+m) y*g (i+m) y) (F y-∑i∈pK m,a i y*g i y):=(hasSum_nat_add_iff' (f:=λi=>a i y*g i y) m).2 (h y hyU);exact(k5 _ _ _ h2).trans (aD0 ((hshift a m y).trans (hC y hyK')) (hM' m hm y hyK'))
 have hfin:Sq g x≠⊤:=by
  obtain⟨M,hM'⟩:=u9 hM hg hgi hK (wL (α:=ENNReal));rw[v2 g M x];refine nU.2 ⟨nW.2 λi _=>nE aF1,?_⟩;exact((hM' M le_rfl x hxK).trans_lt nZ).ne
 have hsum:Summable (λi=>a i x*g i x):=by
  refine Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_);refine aB6 (nU.2 ⟨((hC x hxK).trans_lt nK).ne,hfin⟩) ?_;rw[Sq,Sq,←oD];refine lS λi=>?_;rw[←aG4,aF0];exact s7 _ _
 rw[hsum.hasSum_iff_tendsto_nat];have h8:Tendsto (λm=>‖F x-∑i∈pK m,a i x*g i x‖ₑ^2) atTop (𝓝 0):=by
  rw[ENNReal.tendsto_nhds_zero];intro ε hε;have hC1:(C:ENNReal)+1≠⊤:=nU.2 ⟨lM,nV⟩;obtain⟨M,hM'⟩:=key (ε/(C+1)) (oE.2 ⟨hε.ne',hC1⟩);filter_upwards[aG5 M]with m hm;refine(hM' m hm).trans ((aD0 aD5 le_rfl).trans ENNReal.mul_div_le)
 have h10:=(uX.tendsto _).comp ((oF oG).comp h8);rw[oH,uY]at h10;rw[tendsto_iff_norm_sub_tendsto_zero];refine h10.congr λm=>?_;simp only[qG];rw[oI,toReal_enorm,uW (wT _),norm_sub_rev]
end
section
variable {G:Type*}[TopologicalSpace G][Group G]
noncomputable def WD{n:ℕ}(j:Fin n)(u:V n->ℂ)(p:V n):ℂ:=(fderiv ℝ u p (tY j 1)-iI*fderiv ℝ u p (tY j iI))/2
noncomputable def v5{n:ℕ}(j:Fin n)(u:V n->ℂ)(p:V n):ℂ:=(fderiv ℝ u p (tY j 1)+iI*fderiv ℝ u p (tY j iI))/2
structure v6(n:ℕ)(G:Type*)[TopologicalSpace G][Group G][ChartedSpace (V n) G]
 [MeasurableSpace G](μ:Measure G)where
 g:G->V n
 J:G->ℂ
 U:Set G
 isOpen:IsOpen U
 null:μ Uᶜ=0
 holg:∀j,a0 n (λx=>g x j)
 holJ:a0 n J
 J_ne:∀x∈U,J x≠0
 loc:∀x∈U,∃e:OpenPartialHomeomorph G (V n),x∈e.source/\e.source⊆U/\
  (∀y∈e.source,e y=g y)/\
  (∀f:G->ℂ,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f e.source↔
    DifferentiableOn ℂ (f∘e.symm) e.target)/\
  (∀s⊆e.source,MeasurableSet s->∀q:G->ENNReal,Measurable q->
    ∫⁻y in s,q y*‖J y‖ₑ^2∂μ=∫⁻p in e '' s,q (e.symm p)∂volume)
 removable:∀f:G->ℂ,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f U->
  (∀K:Set G,IsCompact K->∫⁻x in K,‖f x‖ₑ^2∂μ<⊤)->
  ∃F:G->ℂ,a0 n F/\∀x∈U,F x=f x
 s:ℕ->G->ℂ
 hols:∀i,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (s i) U
 bdds:∀x∈U,∃W:Set G,IsOpen W/\x∈W/\∃C:ℝ≥0,∀y∈W,Sq s y<=C
 exh:∀R:ℝ≥0,∃K:Set G,IsCompact K/\K⊆U/\{x∈U| Sq s x<=R}⊆K
variable[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LocallyCompactSpace G][MeasurableSpace G][BorelSpace G]{μ:Measure G}[μ.IsHaarMeasure]
lemma v7{lam:Measure G}[SFinite lam]{W A:Set G}(hW:MeasurableSet W)(hAW:A⊆W)(hAc:IsCompact A)(hA1:A∈𝓝 (1:G))(hA0:lam A≠0)(hAt:lam A≠⊤)
 (hinv:∀z:G,∀F:G->ENNReal,Measurable F->∫⁻x,W.indicator 1 (z⁻¹*x)*F x∂lam=∫⁻x,W.indicator 1 (z*x)*F (z*x)∂lam):
 ∃c:ENNReal,c≠0/\c≠⊤/\∀F:G->ENNReal,Measurable F->(∀x∉W,F x=0)->∫⁻x,F x∂μ=c*∫⁻x,F x∂lam:=by
 have hAm:MeasurableSet A:=hAc.measurableSet;obtain⟨h,hh⟩:∃h:G->ENNReal,h=A.indicator 1:=⟨_,rfl⟩;have hhm:Measurable h:=by rw[hh];exact aG6.indicator hAm
 obtain⟨H,hH⟩:∃H,H=∫⁻z,h z⁻¹∂μ:=⟨_,rfl⟩;have hHA:H=μ A⁻¹:=by
  rw[hH,hh,←aG7 hAm.inv];rfl
 have hH0:H≠0:=by
  rw[hHA];exact(sC μ (inv_mem_nhds_one G hA1)).ne'
 have hHt:H≠⊤:=by rw[hHA];exact hAc.inv.measure_lt_top.ne
 obtain⟨C,hC⟩:∃C,C=∫⁻x,h x*(sG x:ENNReal)∂lam:=⟨_,rfl⟩;have hI:∀ν:Measure G,∫⁻x,h x∂ν=ν A:=λν=>by rw[hh,aG7 hAm]
 have hμ0:μ A≠0:=(sC μ hA1).ne';have hμt:μ A≠⊤:=hAc.measure_lt_top.ne;have hmod:Measurable (λx:G=>(sG x:ENNReal)):=by
  have h1:(λx:G=>(sG x:ENNReal))=
   λx=>(∫⁻z,h (z*x)∂μ)/μ A:=by
   funext x;rw[←xM hhm (measurable_mul_const x),sF μ x,xN,hI,lJ,xG,oJ hμ0 hμt]
  rw[h1];have h2:Measurable (λa:G×G=>h (a.2*a.1)):=hhm.comp (aG8.mul aG0);exact(rY (ν:=μ) h2).div_const _
 have key:∀F:G->ENNReal,Measurable F->(∀x∉W,F x=0)->H*∫⁻x,F x∂lam=C*∫⁻x,F x∂μ:=by
  intro F hF hFW;have hin:∀x,∫⁻z,h (z⁻¹*x)∂μ=H:=by
   intro x;rw[←aG2 (λz=>h (z⁻¹*x)) x,hH];refine xE λz=>?_;simp
  have hm1:Measurable (λa:G×G=>F a.1*h (a.2⁻¹*a.1)):=(hF.comp aG0).mul (hhm.comp (aG8.inv.mul aG0));have hm2:Measurable (λa:G×G=>F (a.1*a.2)*h a.2):=(hF.comp (aG0.mul aG8)).mul (hhm.comp aG8)
  calc
   H*∫⁻x,F x∂lam=∫⁻x,∫⁻z,F x*h (z⁻¹*x)∂μ∂lam:=by
    rw[←aG1 _ hF];refine xE λx=>?_;rw[aG1 _ (show Measurable (λz=>h (z⁻¹*x)) from
     hhm.comp (measurable_id.inv.mul_const x)),hin,mul_comm]
   _=∫⁻z,∫⁻x,F x*h (z⁻¹*x)∂lam∂μ:=lintegral_lintegral_swap hm1.aemeasurable
   _=∫⁻z,∫⁻x,F (z*x)*h x∂lam∂μ:=by
    refine xE λz=>?_;have h1:=hinv z (λx=>F x*h (z⁻¹*x)) (hF.mul (hhm.comp (measurable_const_mul z⁻¹)))
    calc
     _=_:=by
      refine xE λx=>?_;by_cases hx:z⁻¹*x∈W
      ·rw[xK hx];simp
      ·have:h (z⁻¹*x)=0:=by rw[hh];exact xL (λh'=>hx (hAW h')) _
       rw[this];simp
     _=_:=h1
     _=_:=by
      refine xE λx=>?_;by_cases hx:z*x∈W
      ·rw[xK hx];simp
      ·rw[hFW _ hx];simp
   _=∫⁻x,∫⁻z,F (z*x)*h x∂μ∂lam:=lintegral_lintegral_swap hm2.aemeasurable
   _=C*∫⁻x,F x∂μ:=by
    rw[hC,←aF9]
    ·refine xE λx=>?_;rw[aF9 _ (show Measurable (λz=>F (z*x)) from
      hF.comp (measurable_mul_const x)),
      ←xM hF (measurable_mul_const x),
      sF μ x,xN,
      lJ,xG];ring
    ·exact hhm.mul hmod
 have hkA:=key h hhm (λx hx=>by rw[hh];exact xL (λh'=>hx (hAW h')) _);rw[hI,hI]at hkA;have hC0:C≠0:=by
  rintro rfl;rw[aG9]at hkA;exact xY hH0 hA0 hkA
 have hCt:C≠⊤:=by
  rintro rfl;rw[ENNReal.top_mul hμ0]at hkA;exact lL hHt hAt hkA
 refine⟨H/C,oE.2 ⟨hH0,hCt⟩,lG hHt hC0,λF hF hFW=>?_⟩;have:=key F hF hFW;rw[ENNReal.div_eq_inv_mul,mul_assoc,this,←mul_assoc,mA hC0 hCt,one_mul]
end
section
lemma v8{g:ℂ->ℂ}{p:ℂ}{r:ℝ}(hr:0<= r)(hg:DifferentiableOn ℂ g (sQ p r)):volume (sQ (0:ℂ) r)*‖g p‖ₑ<=∫⁻y in sQ p r,‖g y‖ₑ:=by
 have hpre:∀c:ℂ,(MeasurableEquiv.funUnique (Fin 1) ℂ)⁻¹' sQ c r=sQ (λ_=>c:V 1) r:=by
  intro c;ext v;rw[closedBall_pi _ hr];simp[MeasurableEquiv.funUnique]
 have hmp:=volume_preserving_funUnique (Fin 1) ℂ;have h1:=c8 (n:=1) (f:=λv=>g (v 0)) (p:=λ_=>p) (r:=r)
  (hg.comp (differentiable_apply (0:Fin 1)).differentiableOn (λv hv=>by
    rw[closedBall_pi _ hr]at hv;exact hv 0 (zB _)));have h2:=hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (λy=>‖g y‖ₑ) (sQ p r);have h3:=hmp.measure_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (sQ 0 r);rw[hpre]at h2 h3;rw[←h2,←h3];exact h1
lemma v9{f:ℂ->ℂ}{O D:Set ℂ}{c:ℂ}(hO:IsOpen O)(hc:c∈O)(hD:D∈𝓝 c)(hf:DifferentiableOn ℂ f (O\{c}))(hI:∫⁻z in D,‖f z‖ₑ^2≠⊤):(λz=>f z-f c)=o[𝓝[≠]c] λz=>(z-c)⁻¹:=by
 have hlim:Tendsto (λz:ℂ=>‖z-c‖) (𝓝[≠]c) (𝓝 0):=by
  have:Tendsto (λz:ℂ=>‖z-c‖) (𝓝 c) (𝓝 ‖c-c‖):=((aB7.sub wX).norm).tendsto c;rw[aG3,zU]at this;exact this.mono_left nhdsWithin_le_nhds
 have hsmall:Tendsto (λz:ℂ=>∫⁻y in sQ c (3/2*‖z-c‖),‖f y‖ₑ^2∂(volume.restrict D)) (𝓝[≠]c) (𝓝 0):=by
  refine tendsto_setLIntegral_zero hI ?_;have h1:Tendsto (λz:ℂ=>lB (3/2*‖z-c‖)^2*tL) (𝓝[≠]c) (𝓝 0):=by
   have h2:Tendsto (λz:ℂ=>lB (3/2*‖z-c‖)) (𝓝[≠]c) (𝓝 0):=by
    have:=oK (hlim.const_mul (3/2));simpa using this
   have h3:=ENNReal.Tendsto.mul_const (b:=(tL:ENNReal)) (ENNReal.Tendsto.pow (n:=2) h2) (tX lM);simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le aH0 h1 (λ_=>bot_le) ?_;intro z;refine(Measure.restrict_apply_le _ _).trans ?_;rw[iJ]
 have hbig:(λz=>f z)=o[𝓝[≠]c] λz=>(z-c)⁻¹:=by
  rw[Asymptotics.isLittleO_iff];intro ε hε;obtain⟨ρ,hρ,hρs⟩:=sS.mem_iff.1 (zJ (hO.mem_nhds hc) hD);have hη:(0:ENNReal)<lB (ε^2*uK/4):=by rw[mO];positivity
  filter_upwards[hsmall.eventually (gt_mem_nhds hη),aH1,hlim.eventually (gt_mem_nhds (show 0<ρ/2 by linarith))]with z hz hzc hzρ;have hzc:0< ‖z-c‖:=norm_pos_iff.2 (sub_ne_zero.2 hzc);have hball:sQ z (‖z-c‖/2)⊆sQ c (3/2*‖z-c‖):=by
   intro y hy;rw[mem_closedBall_iff_norm]at hy⊢;have:=zC (y-z) (z-c);rw[sub_add_sub_cancel]at this;linarith
  have hballρ:sQ z (‖z-c‖/2)⊆sQ c ρ:=hball.trans (tB (by linarith));have hsub:sQ z (‖z-c‖/2)⊆O\{c}:=by
   intro y hy;refine⟨(hρs (hballρ hy)).1,λhyc=>?_⟩;rw[mem_singleton_iff]at hyc;rw[hyc,mem_closedBall_iff_norm,norm_sub_rev]at hy;linarith
  have h1:=v8 (g:=λy=>f y^2) (p:=z) (r:=‖z-c‖/2) (by positivity) ((hf.mono hsub).pow 2);have h2:∫⁻y in sQ z (‖z-c‖/2),‖f y^2‖ₑ<lB (ε^2*uK/4):=by
   refine yP ?_ hz;rw[Measure.restrict_restrict tC.measurableSet]
   calc
    _<=∫⁻y in sQ c (3/2*‖z-c‖)∩D,‖f y^2‖ₑ:=
     xV (subset_inter hball (λy hy=>(hρs (hballρ hy)).2))
    _=_:=by simp_rw[enorm_pow]
  have h3:=h1.trans_lt h2;have h4:volume (sQ (0:ℂ) (‖z-c‖/2))*‖f z^2‖ₑ=lB ((‖z-c‖/2)^2*uK*‖f z‖^2):=by
   rw[iJ,←ofReal_norm,norm_pow,lO (by positivity),lO (by positivity),lR (by positivity)];congr 2
   ·exact(lR (by positivity) 2).symm
   ·exact(mH (p:=tL)).symm
  rw[h4,ENNReal.ofReal_lt_ofReal_iff (by positivity)]at h3;have h5:(‖z-c‖*‖f z‖)^2<ε^2:=by
   have hpi:=Real.pi_pos;by_contra hcon
   push Not at hcon
   nlinarith[yZ hcon hpi.le]
  have h6:‖z-c‖*‖f z‖<ε:=aB3 2 hε.le h5;rw[aC8,←aD1,zR hzc];linarith
 have hcst:(λ_:ℂ=>f c)=o[𝓝[≠]c] λz=>(z-c)⁻¹:=by
  refine(Asymptotics.isLittleO_const_left).2 (tX ?_);have:Tendsto (λz:ℂ=>‖z-c‖⁻¹) (𝓝[≠]c) atTop:=by
   refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hlim,?_⟩);filter_upwards[aH1]with z hz;exact norm_pos_iff.2 (sub_ne_zero.2 hz)
  refine this.congr λz=>?_;simp
 exact hbig.sub hcst
lemma w0{O D S:Set ℂ}(hO:IsOpen O)(hD:IsOpen D)(hDO:D⊆O)(hS:S.Finite):S⊆D->∀f:ℂ->ℂ,DifferentiableOn ℂ f (O\S)->∫⁻z in D,‖f z‖ₑ^2≠⊤->∃F:ℂ->ℂ,DifferentiableOn ℂ F O/\∀z∈O,z∉S->F z=f z:=by
 induction S,hS using Set.Finite.induction_on with
 | empty=>exact λ_ f hf _=>⟨f,by simpa using hf,λ_ _ _=>rfl⟩
 | @insert c S hcS hS ih=>
   intro hSD f hf hI;have hcD:c∈D:=hSD (mem_insert _ _);have hO1:IsOpen (O\S):=hO.sdiff hS.isClosed;have hc1:c∈O\S:=⟨hDO hcD,hcS⟩;have hf1:DifferentiableOn ℂ f ((O\S)\{c}):=hf.mono (by
    rintro z ⟨⟨h1,h2⟩,h3⟩;exact⟨h1,λh=>h.elim h3 h2⟩);have h1:=Complex.differentiableOn_update_limUnder_of_isLittleO (hO1.mem_nhds hc1) hf1 (v9 hO1 hc1 (hD.mem_nhds hcD) hf1 hI);obtain⟨F,hF,hFe⟩:=ih ((subset_insert _ _).trans hSD) _ h1 (by
    refine ne_of_eq_of_ne (aH2 ?_) hI;have h2:∀ᵐz:ℂ∂(volume.restrict D),z≠c:=by
     refine aH3 ?_;exact aH4.1 (measure_singleton c)
    filter_upwards[h2]with z hz;rw[qH hz]);refine⟨F,hF,λz hz hzS=>?_⟩;rw[hFe z hz (λh=>hzS (mem_insert_of_mem _ h)),qH (λh=>hzS (by rw[h];exact mem_insert _ _))]
lemma w1{f:ℂ->ℂ}{O S:Set ℂ}{r:ℝ}(hr:0< r)(hO:IsOpen O)(hrO:sQ 0 r⊆O)(hS:S.Finite)(hSr:S⊆sR 0 r)(h0:(0:ℂ)∉S)(hf:DifferentiableOn ℂ f (O\S))(hI:∫⁻z in sR (0:ℂ) r,‖f z‖ₑ^2≠⊤):(2*uK)⁻¹•∫θ in Ioc 0 (2*uK),f (circleMap 0 r θ)=f 0:=by
 obtain⟨F,hF,hFe⟩:=w0 hO sT (sY.trans hrO) hS hSr f hf hI;have h1:DiffContOnCl ℂ F (sR 0 |r|):=by
  rw[abs_of_pos hr];exact kX (by rw[wK _ hr.ne'];exact hF.mono hrO)
 have h2:=h1.circleAverage;rw[uM,intervalIntegral.integral_of_le uN.le]at h2;rw[←hFe 0 (hrO (tD hr.le)) h0,←h2];congr 1;refine aC1 (aC2 _ λθ=>?_);have h3:circleMap 0 r θ∈tE (0:ℂ) r:=aH5 _ hr.le _;refine(hFe _ (hrO (sX h3)) λh4=>?_).symm;have h5:=hSr h4;rw[mem_ball_zero_iff]at h5;rw[mem_sphere_zero_iff_norm]at h3;linarith
lemma w2{n:ℕ}{f:V n->ℂ}{B:Set (V n)}(hf:DifferentiableOn ℂ f B)(w v:V n):DifferentiableOn ℂ (λζ:ℂ=>f (w+ζ•v)) {ζ| w+ζ•v∈B}:=by
 have hd:Differentiable ℂ (λζ:ℂ=>w+ζ•v):=(wU.smul_const v).const_add w;exact hf.comp hd.differentiableOn (λζ hζ=>hζ)
lemma w3{n:ℕ}(w v:V n):Continuous (λζ:ℂ=>w+ζ•v):=wX.add (aB7.smul wX)
lemma w4{n:ℕ}{f:V n->ℂ}{p:V n}{R M:ℝ}(hR:0<R)(hf:DifferentiableOn ℂ f (sR p R))(hM:∀q∈sR p R,‖f q‖<=M):‖fderiv ℂ f p‖<=M/(R/2):=by
 have hM0:0<=M:=(wT _).trans (hM p (sU hR));refine jU _ (by positivity) λv=>?_;by_cases hv:v=0
 ·simp[hv]
 have hv0:0< ‖v‖:=norm_pos_iff.2 hv;have hr:0<R/2/‖v‖:=by positivity
 have hmem:∀ζ∈sQ (0:ℂ) (R/2/‖v‖),p+ζ•v∈sR p R:=by
  intro ζ hζ;rw[mem_closedBall_zero_iff,zR hv0]at hζ;rw[mem_ball_iff_norm,wR,wQ];linarith
 have hd:=(w2 hf p v).mono hmem;have h1:=iE hr (kX (by rwa[wK _ hr.ne'])) (λζ hζ=>hM _ (hmem ζ (sX hζ)));have h2:HasDerivAt (λζ:ℂ=>p+ζ•v) v 0:=by simpa using((zS (0:ℂ)).smul_const v).const_add p
 have h3:HasFDerivAt f (fderiv ℂ f p) (p+(0:ℂ)•v):=by
  rw[zX,zV];exact(hf.differentiableAt (sW p hR)).hasFDerivAt
 have h4:=(h3.comp_hasDerivAt (0:ℂ) h2).deriv;have h5:deriv (λζ:ℂ=>f (p+ζ•v)) 0=fderiv ℂ f p v:=h4;rw[h5]at h1
 calc
  _<=_:=h1
  _=_:=by field_simp
lemma w5{n:ℕ}{H:V n->ℝ->ℂ}{B:Set (V n)}(hB:IsOpen B)(hc:ContinuousOn (λa:V n×ℝ=>H a.1 a.2) (B×ˢ univ))(hd:∀θ,DifferentiableOn ℂ (λp=>H p θ) B):DifferentiableOn ℂ (λp=>∫θ in Ioc 0 (2*uK),H p θ) B:=by
 intro p₀ hp₀;obtain⟨R,hR,hRB⟩:=sS.mem_iff.1 (hB.mem_nhds hp₀);have hKc:IsCompact (sQ p₀ R×ˢ Icc (0:ℝ) (2*uK)):=(xT p₀ R).prod isCompact_Icc;obtain⟨M,hM⟩:=hKc.exists_bound_of_continuousOn (hc.mono (prod_mono hRB (subset_univ _)));have hcθ:∀p∈B,Continuous (λθ=>H p θ):=λp hp=>
  continuousOn_univ.1 (hc.comp (wX.prodMk aB7).continuousOn (λθ _=>⟨hp,zB _⟩));have hR2:0<R/2:=xU hR;have hsub:∀p∈sR p₀ (R/2),sR p (R/2)⊆sQ p₀ R:=by
  intro p hp q hq;rw[tA]at hp hq;rw[sZ];linarith[aH6 q p p₀]
 have hder:Continuous (λθ=>fderiv ℂ (λp=>H p θ) p₀):=by
  rw[aH7];intro θ₀;rw[Metric.continuousAt_iff'];intro ε hε;have hev:∀ᶠθ in 𝓝 θ₀,∀q∈sQ p₀ R,‖H q θ-H q θ₀‖<ε*(R/2)/4:=by
   refine(xT p₀ R).eventually_forall_of_forall_eventually λq hq=>?_;have h1:ContinuousAt (λa:V n×ℝ=>H a.1 a.2) (q,θ₀):=hc.continuousAt ((hB.prod isOpen_univ).mem_nhds ⟨hRB hq,zB _⟩);have h2:ContinuousAt (λa:ℝ×V n=>H a.2 a.1) (θ₀,q):=jP (g:=λa:V n×ℝ=>H a.1 a.2) (f:=λa:ℝ×V n=>(a.2,a.1)) (x:=(θ₀,q)) h1 (wZ.prodMk xA).continuousAt;have h3:ContinuousAt (λa:ℝ×V n=>H a.2 θ₀) (θ₀,q):=jP (g:=λa:V n×ℝ=>H a.1 a.2) (f:=λa:ℝ×V n=>(a.2,θ₀)) (x:=(θ₀,q)) h1 (wZ.prodMk wX).continuousAt;have h4:=(h2.sub h3).norm;have h5:‖H q θ₀-H q θ₀‖<ε*(R/2)/4:=by rw[aG3,zU];positivity
   exact h4.eventually (gt_mem_nhds h5)
  filter_upwards[hev]with θ hθ;have hp₀b:=sU (x:=p₀) hR2;have h6:∀t,DifferentiableAt ℂ (λp=>H p t) p₀:=λt=>
   (hd t).differentiableAt (hB.mem_nhds hp₀);rw[zQ,←fderiv_fun_sub (h6 θ) (h6 θ₀)];have h7:=w4 (f:=λp=>H p θ-H p θ₀) hR2 ((((hd θ).sub (hd θ₀))).mono ((hsub p₀ hp₀b).trans hRB)) (λq hq=>(hθ q (hsub p₀ hp₀b hq)).le);refine h7.trans_lt ?_;rw[aB2 (by positivity)];nlinarith
 have hmain:=aF8 (μ:=volume.restrict (Ioc 0 (2*uK))) (F:=H) (x₀:=p₀) (F':=λp θ=>fderiv ℂ (λp=>H p θ) p) (s:=sR p₀ (R/2)) (bound:=λ_=>M/(R/2/2)) (sW p₀ hR2)
  (by
    filter_upwards[hB.mem_nhds hp₀]with p hp;exact(hcθ p hp).aestronglyMeasurable)
  ((hcθ p₀ hp₀).integrableOn_Ioc)
  hder.aestronglyMeasurable
  (by
    refine(ae_restrict_iff' wW).2 (aC2 _ λθ hθ p hp=>?_);exact w4 hR2 ((hd θ).mono ((hsub p hp).trans hRB)) (λq hq=>hM (q,θ) ⟨hsub p hp hq,Ioc_subset_Icc_self hθ⟩))
  (integrableOn_const measure_Ioc_lt_top.ne)
  (aC2 _ λθ p hp=>((hd θ).differentiableAt (hB.mem_nhds
    (hRB ((sY.trans (tB (by linarith))) hp)))).hasFDerivAt);exact hmain.differentiableAt.differentiableWithinAt
lemma w6{n:ℕ}{f:V n->ℂ}{B:Set (V n)}(hB:IsOpen B)(hBc:Convex ℝ B)(hf:DifferentiableOn ℂ f B){w:V n}(hw:w∈B)(h0:∀v:V n,∀ᶠζ in 𝓝 (0:ℂ),f (w+ζ•v)=0):∀p∈B,f p=0:=by
 intro p hp;have hO:IsOpen {ζ:ℂ| w+ζ•(p-w)∈B}:=hB.preimage (w3 w (p-w));have hcv:Convex ℝ {ζ:ℂ| w+ζ•(p-w)∈B}:=by
  intro a ha b hb s t hs ht hst;have h1:=hBc ha hb hs ht hst;have h2:s•(w+a•(p-w))+t•(w+b•(p-w))=w+(s•a+t•b)•(p-w):=by
   have hst':(s:ℂ)+(t:ℂ)=1:=by exact_mod_cast hst
   ext i;simp only[uA,uB,uC,xG,iK];linear_combination (w i)*hst'
  rw[h2]at h1;exact h1
 have hA:=((w2 hf w (p-w)).analyticOnNhd hO);have h1:=hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hcv.isPreconnected (z₀:=0) (by simpa using hw) (h0 (p-w));have h2:=h1 (show(1:ℂ)∈{ζ:ℂ| w+ζ•(p-w)∈B} by simpa using hp);simpa using h2
lemma w7{n:ℕ}{J:V n->ℂ}{O:Set (V n)}(hO:IsOpen O)(hJ:DifferentiableOn ℂ J O){x₀:V n}(hx₀:x₀∈O){v:V n}(hv:¬∀ᶠζ in 𝓝 (0:ℂ),J (x₀+ζ•v)=0):∃r:ℝ,0< r/\∃δ:ℝ,0<δ/\(∀p∈sR x₀ δ,∀ζ∈sQ (0:ℂ) r,p+ζ•v∈O)/\(∀p∈sR x₀ δ,∀ζ∈tE (0:ℂ) r,J (p+ζ•v)≠0)/\(∀p∈sR x₀ δ,{ζ∈sR (0:ℂ) r| J (p+ζ•v)=0}.Finite):=by
 have hcont:Continuous (λa:V n× ℂ=>a.1+a.2•v):=xA.add (wZ.smul wX);have hOl:∀p:V n,IsOpen {ζ:ℂ| p+ζ•v∈O}:=λp=>hO.preimage (w3 p v);have h0:(0:ℂ)∈{ζ:ℂ| x₀+ζ•v∈O}:=by simpa using hx₀
 have hA:=(w2 hJ x₀ v).analyticOnNhd (hOl x₀);have h1:=((hA 0 h0).eventually_eq_zero_or_eventually_ne_zero).resolve_left hv;rw[aH8]at h1;obtain⟨r,hr,hrs⟩:=sS.mem_iff.1 (h1.and ((hOl x₀).mem_nhds h0));have e1:∀ᶠp in 𝓝 x₀,∀ζ∈sQ (0:ℂ) r,p+ζ•v∈O:=by
  refine(xT (0:ℂ) r).eventually_forall_of_forall_eventually λζ hζ=>?_;exact hcont.continuousAt.eventually (hO.mem_nhds (hrs hζ).2)
 have e2:∀ᶠp in 𝓝 x₀,∀ζ∈tE (0:ℂ) r,J (p+ζ•v)≠0:=by
  refine(isCompact_sphere (0:ℂ) r).eventually_forall_of_forall_eventually λζ hζ=>?_;have h2:=hrs (sX hζ);have h3:J (x₀+ζ•v)≠0:=h2.1 (by
   intro h;rw[mem_singleton_iff]at h;rw[h,mem_sphere_zero_iff_norm,zU]at hζ;exact hr.ne hζ);have h4:ContinuousAt (λa:V n× ℂ=>J (a.1+a.2•v)) (x₀,ζ):=jP (f:=λa:V n× ℂ=>a.1+a.2•v) (hJ.continuousOn.continuousAt (hO.mem_nhds h2.2)) hcont.continuousAt;exact h4.eventually_ne h3
 obtain⟨δ,hδ,hδs⟩:=tF.mem_iff.1 (e1.and e2);refine⟨r,hr,δ,hδ,λp hp=>(hδs hp).1,λp hp=>(hδs hp).2,λp hp=>?_⟩;by_contra hinf;have hinf:{ζ∈sR (0:ℂ) r| J (p+ζ•v)=0}.Infinite:=hinf;obtain⟨z,hz,hacc⟩:=hinf.exists_accPt_of_subset_isCompact (xT (0:ℂ) r) (λζ hζ=>sY hζ.1);have hAp:=((w2 hJ p v).analyticOnNhd (hOl p)).mono (hδs hp).1;have hfr:∃ᶠζ in 𝓝[≠]z,J (p+ζ•v)=0:=by
  rw[accPt_iff_frequently_nhdsNE]at hacc;exact hacc.mono λζ hζ=>hζ.2
 have h5:=hAp.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_closedBall (0:ℂ) r).isPreconnected hz hfr;have h6:(r:ℂ)∈tE (0:ℂ) r:=by rw[mem_sphere_zero_iff_norm,iF,uZ hr.le]
 exact(hδs hp).2 _ h6 (h5 (sX h6))
lemma w8{n:ℕ}{J:V n->ℂ}{O:Set (V n)}(hO:IsOpen O)(hJ:DifferentiableOn ℂ J O){x₀:V n}(hx₀:x₀∈O){v:V n}(hv:¬∀ᶠζ in 𝓝 (0:ℂ),J (x₀+ζ•v)=0):∃δ:ℝ,0<δ/\sR x₀ δ⊆O/\volume (sR x₀ δ∩{p| J p=0})=0:=by
 obtain⟨r,hr,δ,hδ,h1,h2,h3⟩:=w7 hO hJ hx₀ hv;have hsub:sR x₀ δ⊆O:=λp hp=>by simpa using h1 p hp 0 (tD hr.le)
 refine⟨δ,hδ,hsub,?_⟩;obtain⟨A,hA⟩:∃A,A=sR x₀ δ∩{p| J p=0}:=⟨_,rfl⟩;have hAm:MeasurableSet A:=by
  have h4:A=sR x₀ δ\(sR x₀ δ∩J⁻¹' {0}ᶜ):=by rw[hA];ext p;simp
  rw[h4];exact sT.measurableSet.diff
   ((hJ.continuousOn.mono hsub).isOpen_inter_preimage sT
     aH9).measurableSet
 rw[←hA];have hcont:Continuous (λa:ℂ×V n=>a.2+a.1•v):=wZ.add (xA.smul wX);have hm:Measurable (λa:ℂ×V n=>A.indicator (1:V n->ENNReal) (a.2+a.1•v)):=(aG6.indicator hAm).comp hcont.measurable;have hswap:=lintegral_lintegral_swap (μ:=volume.restrict (sR (0:ℂ) (r/2))) (ν:=(volume:Measure (V n))) (f:=λζ p=>A.indicator (1:V n->ENNReal) (p+ζ•v)) hm.aemeasurable;have hL:∀ζ:ℂ,∫⁻p:V n,A.indicator (1:V n->ENNReal) (p+ζ•v)=volume A:=by
  intro ζ;rw[lintegral_add_right_eq_self (λp=>A.indicator (1:V n->ENNReal) p) (ζ•v),aG7 hAm]
 have hRz:∀p:V n,∫⁻ζ in sR (0:ℂ) (r/2),A.indicator (1:V n->ENNReal) (p+ζ•v)=0:=by
  intro p;have hfin:{ζ∈sR (0:ℂ) (r/2)| p+ζ•v∈A}.Finite:=by
   rcases Set.eq_empty_or_nonempty {ζ∈sR (0:ℂ) (r/2)| p+ζ•v∈A} with h| h
   ·rw[h];exact finite_empty
   ·obtain⟨ζ₀,hζ₀,hζ₀A⟩:=h;rw[hA]at hζ₀A;refine((h3 _ hζ₀A.1).image (λζ=>ζ+ζ₀)).subset ?_;rintro ζ ⟨hζ,hζA⟩;refine⟨ζ-ζ₀,⟨?_,?_⟩,by simp⟩
    ·rw[mem_ball_zero_iff]at hζ hζ₀⊢;linarith[norm_sub_le ζ ζ₀]
    ·rw[hA]at hζA;have h5:p+ζ₀•v+(ζ-ζ₀)•v=p+ζ•v:=by rw[sub_smul];abel
     rw[h5];exact hζA.2
  rw[aI0 (g:=λ_=>0) sT.measurableSet ?_]
  ·simp
  ·have h6:∀ᵐζ:ℂ,ζ∉{ζ∈sR (0:ℂ) (r/2)| p+ζ•v∈A}:=aH4.1 (hfin.measure_zero _);filter_upwards[h6]with ζ hζ hζb;exact xL (λh=>hζ ⟨hζb,h⟩) _
 simp_rw[hL,hRz,lintegral_zero,xC]at hswap;refine(aI1.1 hswap).resolve_right ?_;exact(Metric.measure_ball_pos volume (0:ℂ) (xU hr)).ne'
lemma w9{n:ℕ}{J f:V n->ℂ}{O:Set (V n)}(hO:IsOpen O)(hJ:DifferentiableOn ℂ J O){x₀:V n}(hx₀:x₀∈O){v:V n}(hv:¬∀ᶠζ in 𝓝 (0:ℂ),J (x₀+ζ•v)=0)(hf:DifferentiableOn ℂ f (O∩J⁻¹' {0}ᶜ))(hI:∫⁻p in O∩J⁻¹' {0}ᶜ,‖f p‖ₑ^2≠⊤):∃δ:ℝ,0<δ/\sR x₀ δ⊆O/\∃F:V n->ℂ,DifferentiableOn ℂ F (sR x₀ δ)/\∀p∈sR x₀ δ,J p≠0->F p=f p:=by
 obtain⟨r,hr,δ,hδ,h1,h2,h3⟩:=w7 hO hJ hx₀ hv;have hsub:sR x₀ δ⊆O:=λp hp=>by simpa using h1 p hp 0 (tD hr.le)
 obtain⟨O',hO'⟩:∃O',O'=O∩J⁻¹' {0}ᶜ:=⟨_,rfl⟩;have hO'o:IsOpen O':=by rw[hO'];exact hJ.continuousOn.isOpen_inter_preimage hO aH9
 rw[←hO']at hf hI;have hcirc:∀p∈sR x₀ δ,∀θ:ℝ,p+circleMap 0 r θ•v∈O':=by
  intro p hp θ;have h4:circleMap 0 r θ∈tE (0:ℂ) r:=aH5 _ hr.le _;rw[hO'];exact⟨h1 p hp _ (sX h4),h2 p hp _ h4⟩
 have hFd:DifferentiableOn ℂ (λp=>(2*uK)⁻¹•∫θ in Ioc 0 (2*uK),f (p+circleMap 0 r θ•v)) (sR x₀ δ):=by
  refine kY (R:=ℝ) (w5 (H:=λp θ=>f (p+circleMap 0 r θ•v)) sT ?_ λθ=>?_) (2*uK)⁻¹
  ·have hc:Continuous (λa:V n×ℝ=>a.1+circleMap 0 r a.2•v):=xA.add (((wY 0 r).comp wZ).smul wX);exact hf.continuousOn.comp hc.continuousOn (λa ha=>hcirc a.1 ha.1 a.2)
  ·exact hf.comp ((wU.add_const _).differentiableOn) (λp hp=>hcirc p hp θ)
 refine⟨δ,hδ,hsub,_,hFd,?_⟩;obtain⟨q,hq⟩:∃q:V n->ENNReal,q=O'.indicator (λp=>‖f p‖ₑ^2):=⟨_,rfl⟩;have hqm:Measurable q:=by
  classical
  have h4:ContinuousOn (λp=>‖f p‖ₑ^2) O':=
   (lK 2).comp_continuousOn (xB.comp_continuousOn hf.continuousOn);have h5:=h4.measurable_piecewise (g:=λ_=>(0:ENNReal)) aI2 hO'o.measurableSet;rw[hq];have h6:O'.indicator (λp=>‖f p‖ₑ^2)=O'.piecewise (λp=>‖f p‖ₑ^2) (λ_=>(0:ENNReal)):=by
   funext p;by_cases hp:p∈O'<;>simp[hp]
  rw[h6];exact h5
 have hqI:∫⁻p,q p≠⊤:=by rw[hq,xI hO'o.measurableSet];exact hI
 have hcont:Continuous (λa:V n× ℂ=>a.1+a.2•v):=xA.add (wZ.smul wX);have hm:Measurable (λa:V n× ℂ=>q (a.1+a.2•v)):=hqm.comp hcont.measurable;have hfub:∫⁻p in sR x₀ δ,∫⁻ζ in sR (0:ℂ) r,q (p+ζ•v)≠⊤:=by
  rw[lintegral_lintegral_swap (f:=λp ζ=>q (p+ζ•v)) hm.aemeasurable];have h4:∀ζ:ℂ,∫⁻p in sR x₀ δ,q (p+ζ•v)<=∫⁻p,q p:=λζ=>
   (aF6 _ _).trans (lintegral_add_right_eq_self q (ζ•v)).le;refine aB6 ?_ (xJ λζ=>h4 ζ);rw[xC];exact lL hqI aI3.ne
 have hae:=ae_lt_top (rY (ν:=volume.restrict (sR (0:ℂ) r)) hm) hfub;have hbo:IsOpen (sR x₀ δ∩J⁻¹' {0}ᶜ):=(hJ.continuousOn.mono hsub).isOpen_inter_preimage sT aH9;have hbO':sR x₀ δ∩J⁻¹' {0}ᶜ⊆O':=by rw[hO'];exact inter_subset_inter_left _ hsub
 have heq:=sO (μ:=(volume:Measure (V n))) (f:=λp=>(2*uK)⁻¹•∫θ in Ioc 0 (2*uK),f (p+circleMap 0 r θ•v)) (g:=f) (U:=sR x₀ δ∩J⁻¹' {0}ᶜ) ?_ hbo (hFd.continuousOn.mono aE7) (hf.continuousOn.mono hbO')
 ·exact λp hp hJp=>heq ⟨hp,hJp⟩
 have hae2:=ae_restrict_of_ae_restrict_of_subset (aE7 (t:=J⁻¹' {0}ᶜ)) hae;filter_upwards[hae2,aI4 hbo.measurableSet]with p hp hpb;have hS:=h3 p hpb.1;have hOl:IsOpen (({ζ:ℂ| p+ζ•v∈O}∩sR 0 r)∪{ζ:ℂ| p+ζ•v∈O'}):=
  ((hO.preimage (w3 p v)).inter sT).union
    (hO'o.preimage (w3 p v));have hO'mem:∀ζ:ℂ,p+ζ•v∈O->J (p+ζ•v)≠0->p+ζ•v∈O':=by intro ζ h4 h5;rw[hO'];exact⟨h4,h5⟩
 have hres:=w1 (f:=λζ=>f (p+ζ•v)) hr hOl ?_ hS (λζ hζ=>hζ.1) ?_ ?_ ?_
 ·simpa using hres
 ·intro ζ hζ;by_cases h4:ζ∈sR (0:ℂ) r
  ·exact tW ⟨h1 p hpb.1 ζ hζ,h4⟩
  ·refine tX (hO'mem ζ (h1 p hpb.1 ζ hζ) (h2 p hpb.1 ζ ?_));rw[mem_closedBall_zero_iff]at hζ;rw[mem_ball_zero_iff,not_lt]at h4;exact mem_sphere_zero_iff_norm.2 (le_antisymm hζ h4)
 ·intro h4;exact hpb.2 (by simpa using h4.2)
 ·refine(w2 hf p v).mono ?_;rintro ζ ⟨h4| h4,h5⟩
  ·exact hO'mem ζ h4.1 (λh6=>h5 ⟨h4.2,h6⟩)
  ·exact h4
 ·refine ne_of_eq_of_ne ?_ hp.ne;refine aI0 sT.measurableSet ?_;filter_upwards[aH4.1 (hS.measure_zero volume)]with ζ hζ hζb;have h4:p+ζ•v∈O':=hO'mem ζ (h1 p hpb.1 ζ (sY hζb)) (λh6=>hζ ⟨hζb,h6⟩);simp only[hq,xK h4]
lemma x0{n:ℕ}(L:V n→L[ℂ] V n):lB |(L.restrictScalars ℝ).det|=‖L.det‖ₑ^2:=by
 have h1:(L.restrictScalars ℝ).det=Complex.normSq L.det:=by
  rw[←Algebra.norm_complex_apply];exact qX (R:=ℝ) (S:=ℂ) (f:=(L:V n→ₗ[ℂ]V n))
 rw[h1,iL,abs_of_nonneg (by positivity),lR (wT _),ofReal_norm]
lemma x1{n:ℕ}{Ψ:V n->V n}{s:Set (V n)}(hs:MeasurableSet s)(hd:∀p∈s,DifferentiableAt ℂ Ψ p)(hinj:InjOn Ψ s)(q:V n->ENNReal):∫⁻y in Ψ '' s,q y=∫⁻p in s,‖(fderiv ℂ Ψ p).det‖ₑ^2*q (Ψ p):=by
 rw[lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs (f':=λp=>(fderiv ℂ Ψ p).restrictScalars ℝ) (λp hp=>((hd p hp).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj];simp_rw[x0]
lemma x2{α:Type*}[MeasurableSpace α]{ν:Measure α}{P S:Set α}(hP:MeasurableSet P)(hS:MeasurableSet S)(hSP:S⊆P){k g:α->ENNReal}(h1:∀p∈S,k p=g p)(h2:∀p∈P,p∉S->k p=0):∫⁻p in P,k p∂ν=∫⁻p in S,g p∂ν:=by
 conv_rhs=>rw[←inter_eq_left.2 hSP,←setLIntegral_indicator hS]
 refine aI5 hP λp hp=>?_;by_cases h:p∈S
 ·simp only[xK h,h1 p h]
 ·simp only[xL h,h2 p hp h]
variable {G:Type*}[TopologicalSpace G][Group G]{n:ℕ}[ChartedSpace (V n) G]
lemma x3{e:OpenPartialHomeomorph G (V n)}(heM:e.MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n)){f:G->ℂ}{S:Set G}(hS:S⊆e.source):MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f S↔DifferentiableOn ℂ (λp=>f (e.symm p)) (e '' S):=by
 rw[←xQ];constructor
 ·intro hf;refine MDifferentiableOn.comp (g:=f) (f:=e.symm) hf (heM.2.mono ?_) ?_
  ·rintro _ ⟨x,hx,rfl⟩;exact e.map_source (hS hx)
  ·rintro _ ⟨x,hx,rfl⟩;change e.symm (e x)∈S;rwa[e.left_inv (hS hx)]
 ·intro hf;have h1:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) ((λp=>f (e.symm p))∘e) S:=MDifferentiableOn.comp hf (heM.1.mono hS) (λx hx=>xX _ hx);refine h1.congr λx hx=>?_;change f x=f (e.symm (e x));rw[e.left_inv (hS hx)]
variable[LieGroup 𝓘(ℂ,V n) ω G]
lemma x4{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)):e.MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n):=by
 have:IsManifold 𝓘(ℂ,V n) 1 G:=IsManifold.of_le (n:=ω) le_top;rw[he];exact zY (I:=𝓘(ℂ,V n)) (1:G)
lemma x5{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G))(z:G){p:V n}(hp:p∈e.target)(hzp:z*e.symm p∈e.source):DifferentiableAt ℂ (λq=>e (z*e.symm q)) p:=by
 have heM:=x4 he;have hm:MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λx:G=>z*x):=(xP (I:=𝓘(ℂ,V n)) (n:=ω) (a:=z)).mdifferentiable (by simp);have h1:MDifferentiableAt 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λq=>z*e.symm q) p:=rU (g:=λx:G=>z*x) (f:=e.symm) p (hm _) (heM.mdifferentiableAt_symm hp);exact(rU (g:=e) (f:=λq=>z*e.symm q) p (heM.mdifferentiableAt hzp) h1).differentiableAt
noncomputable def x6(e:OpenPartialHomeomorph G (V n))(p:V n):ℂ:=(fderiv ℂ (λq=>e (e.symm p*e.symm q)) (e 1)).det
variable[IsTopologicalGroup G]
lemma x7{e:OpenPartialHomeomorph G (V n)}(h1s:(1:G)∈e.source){x:G}{S:Set G}(hS:IsOpen S)(hx:x∈S):∀ᶠq in 𝓝 (e 1),x*e.symm q∈S:=by
 have h1:ContinuousAt (λq=>x*e.symm q) (e 1):=zH.mul (e.continuousAt_symm (e.map_source h1s));refine h1.eventually (hS.mem_nhds ?_);change x*e.symm (e 1)∈S;rwa[e.left_inv h1s,mul_one]
lemma x8{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)):ContinuousOn (x6 e) e.target:=by
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;have hΦ:∀p∈e.target,ContDiffAt ℂ ω (λa:V n×V n=>e (e.symm a.1*e.symm a.2)) (p,e 1):=λp hp=>
  f6 he hp h1t (by rw[e.left_inv h1s,mul_one];exact e.map_target hp);intro p hp;refine jQ ?_;have h2:ContinuousAt (fderiv ℂ (λa:V n×V n=>e (e.symm a.1*e.symm a.2))) (p,e 1):=((hΦ p hp).fderiv_right (m:=0) (by simp)).continuousAt;have h3:ContinuousAt (λp':V n=>((fderiv ℂ
  (λa:V n×V n=>e (e.symm a.1*e.symm a.2)) (p',e 1)).comp (kB ℂ (V n) (V n))).det) p:=by
  refine kC.continuousAt.comp ?_;refine jR ?_ zH;exact jP (f:=λp':V n=>(p',e 1)) (x:=p) h2 (aB7.prodMk wX).continuousAt
 refine h3.congr ?_;filter_upwards[e.open_target.mem_nhds hp]with p' hp';have h4:HasFDerivAt (λq:V n=>(p',q)) (kB ℂ (V n) (V n)) (e 1):=hasFDerivAt_prodMk_right p' (e 1);have h5:=((hΦ p' hp').differentiableAt (by simp)).hasFDerivAt.comp (e 1) h4;unfold x6;exact congrArg kD h5.fderiv.symm
lemma x9{e:OpenPartialHomeomorph G (V n)}(h1s:(1:G)∈e.source):x6 e (e 1)=1:=by
 have h1:(λq=>e (e.symm (e 1)*e.symm q))=ᶠ[𝓝 (e 1)]id:=by
  filter_upwards[e.open_target.mem_nhds (e.map_source h1s)]with q hq;rw[e.left_inv h1s,one_mul,e.right_inv hq,id]
 unfold x6;rw[h1.fderiv_eq,fderiv_id];exact qY
lemma y0{F:V n->V n}{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)){p:V n}(hp:p∈e.target)(hF:DifferentiableAt ℂ F p):
 (fderiv ℂ (λq=>F (e (e.symm p*e.symm q))) (e 1)).det=(fderiv ℂ F p).det*x6 e p:=by
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;have h1:DifferentiableAt ℂ (λq=>e (e.symm p*e.symm q)) (e 1):=x5 he (e.symm p) h1t (by rw[e.left_inv h1s,mul_one];exact e.map_target hp);have h2:e (e.symm p*e.symm (e 1))=p:=by rw[e.left_inv h1s,mul_one,e.right_inv hp]
 have hF':HasFDerivAt F (fderiv ℂ F p) (e (e.symm p*e.symm (e 1))):=by rw[h2];exact hF.hasFDerivAt
 have h3:=(hF'.comp (e 1) h1.hasFDerivAt).fderiv;have h4:fderiv ℂ (λq=>F (e (e.symm p*e.symm q))) (e 1)=(fderiv ℂ F p).comp (fderiv ℂ (λq=>e (e.symm p*e.symm q)) (e 1)):=h3;rw[h4];exact qZ _ _
lemma y4{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G))(z:G){p:V n}(hp:p∈e.target)(hzp:z*e.symm p∈e.source):x6 e (e (z*e.symm p))=(fderiv ℂ (λq=>e (z*e.symm q)) p).det*x6 e p:=by
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 rw[←y0 he hp (x5 he z hp hzp)];unfold x6;congr 1;refine Filter.EventuallyEq.fderiv_eq ?_;filter_upwards[x7 h1s e.open_source (e.map_target hp)]with q hq;rw[e.left_inv hzp,e.left_inv hq,mul_assoc]
variable[T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G]
lemma y5(μ:Measure G)[μ.IsHaarMeasure]{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)):∃P:Set (V n),IsOpen P/\e 1∈P/\P⊆e.target/\(∀p∈P,x6 e p≠0)/\∃c:ENNReal,c≠0/\c≠⊤/\∀F:G->ENNReal,Measurable F->(∀x∉e.symm '' P,F x=0)->∫⁻x,F x∂μ=c*∫⁻p in P,(‖x6 e p‖ₑ^2)⁻¹*F (e.symm p):=by
 have:LocallyCompactSpace G:=iC (V n) G;have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;have hβc:=x8 he;obtain⟨P,hP⟩:∃P,P=e.target∩x6 e⁻¹' {0}ᶜ:=⟨_,rfl⟩;have hPo:IsOpen P:=by rw[hP];exact hβc.isOpen_inter_preimage e.open_target aH9
 have hPt:P⊆e.target:=by rw[hP];exact aE7
 have hPβ:∀p∈P,x6 e p≠0:=by rw[hP];exact λp hp=>hp.2
 have h1P:e 1∈P:=by
  rw[hP];refine⟨h1t,?_⟩;change x6 e (e 1)≠0;rw[x9 h1s];exact wL
 refine⟨P,hPo,h1P,hPt,hPβ,?_⟩;obtain⟨W,hW⟩:∃W,W=e.symm '' P:=⟨_,rfl⟩;have hWo:IsOpen W:=by rw[hW];exact e.symm.isOpen_image_of_subset_source hPo hPt
 have hWmem:∀p∈P,e.symm p∈W:=λp hp=>by rw[hW];exact xX _ hp
 have hWs:∀x∈W,x∈e.source/\e x∈P:=by
  rw[hW];rintro _ ⟨p,hp,rfl⟩;exact⟨e.map_target (hPt hp),by rwa[e.right_inv (hPt hp)]⟩
 obtain⟨b,hb⟩:∃b:V n->ENNReal,b=λp=>(‖x6 e p‖ₑ^2)⁻¹:=⟨_,rfl⟩;have hbm:AEMeasurable b (volume.restrict P):=by
  rw[hb];have h2:ContinuousOn (λp=>(‖x6 e p‖ₑ^2)⁻¹) P:=continuous_inv.comp_continuousOn ((lK 2).comp_continuousOn (xB.comp_continuousOn (hβc.mono hPt)));exact h2.aemeasurable hPo.measurableSet
 have hem:AEMeasurable e.symm (volume.restrict P):=(e.continuousOn_symm.mono hPt).aemeasurable hPo.measurableSet;obtain⟨lam,hlam⟩:∃lam:Measure G,lam=sH e.symm ((volume.restrict P).withDensity b):=⟨_,rfl⟩;have hsf:SFinite lam:=by rw[hlam];infer_instance
 have hint:∀F:G->ENNReal,Measurable F->∫⁻x,F x∂lam=∫⁻p in P,b p*F (e.symm p):=by
  intro F hF;rw[hlam,lintegral_map' hF.aemeasurable (hem.mono_ac (aI6 _ _)),lintegral_withDensity_eq_lintegral_mul₀ hbm (g:=λp=>F (e.symm p)) (hF.comp_aemeasurable hem)];rfl
 have h1W:(1:G)∈W:=by
  have:=hWmem _ h1P;rwa[e.left_inv h1s]at this
 obtain⟨A,hA1,hAW,hAc⟩:=xR (hWo.mem_nhds h1W);have hAs:A⊆e.source:=λx hx=>(hWs x (hAW hx)).1;obtain⟨B,hB⟩:∃B,B=e '' A:=⟨_,rfl⟩;have hBc:IsCompact B:=by rw[hB];exact hAc.image_of_continuousOn (e.continuousOn.mono hAs)
 have hBP:B⊆P:=by rw[hB];rintro _ ⟨x,hx,rfl⟩;exact(hWs x (hAW hx)).2
 have hB1:B∈𝓝 (e 1):=by rw[hB];exact e.image_mem_nhds h1s hA1
 have hbc:ContinuousOn b P:=by
  rw[hb];exact continuous_inv.comp_continuousOn ((lK 2).comp_continuousOn (xB.comp_continuousOn (hβc.mono hPt)))
 have hb0:∀p,b p≠0:=λp=>by rw[hb];exact nX.2 (nE aF1)
 have hbt:∀p∈P,b p≠⊤:=λp hp=>by rw[hb];exact mC.2 (aD2 2 (enorm_ne_zero.2 (hPβ p hp)))
 have hlamA:lam A=∫⁻p in B,b p:=by
  rw[←aG7 hAc.measurableSet,hint _ (aG6.indicator hAc.measurableSet)];refine x2 hPo.measurableSet hBc.measurableSet hBP (λp hp=>?_) (λp hp hpB=>?_)
  ·have h2:e.symm p∈A:=by
    rw[hB]at hp;obtain⟨x,hx,rfl⟩:=hp;rwa[e.left_inv (hAs hx)]
   rw[xK h2];simp
  ·have h2:e.symm p∉A:=λh=>hpB (by rw[hB];exact⟨_,h,e.right_inv (hPt hp)⟩);rw[xL h2,aA5]
 have hBne:B.Nonempty:=⟨e 1,yA hB1⟩;have hA0:lam A≠0:=by
  obtain⟨p₁,hp₁,hmin⟩:=hBc.exists_isMinOn hBne (hbc.mono hBP);have h2:b p₁*volume B<=lam A:=by
   rw[hlamA,←xC];exact xD hBc.measurableSet λp hp=>hmin hp
  intro h3;rw[h3,nonpos_iff_eq_zero,aI1]at h2;exact h2.elim (hb0 _) (sC volume hB1).ne'
 have hAt:lam A≠⊤:=by
  obtain⟨p₁,hp₁,hmax⟩:=hBc.exists_isMaxOn hBne (hbc.mono hBP);have h2:lam A<=b p₁*volume B:=by
   rw[hlamA,←xC];exact xD hBc.measurableSet λp hp=>hmax hp
  exact aB6 (lL (hbt _ (hBP hp₁)) hBc.measure_lt_top.ne) h2
 have hinv:∀z:G,∀F:G->ENNReal,Measurable F->∫⁻x,W.indicator 1 (z⁻¹*x)*F x∂lam=∫⁻x,W.indicator 1 (z*x)*F (z*x)∂lam:=by
  intro z F hF;have hWm:∀z:G,Measurable (λx=>W.indicator (1:G->ENNReal) (z*x)):=λz=>
   (aG6.indicator hWo.measurableSet).comp (measurable_const_mul z);have hTo:∀z:G,IsOpen (P∩(λp=>z*e.symm p)⁻¹' W):=λz=>
   kR (aI2.mul (e.continuousOn_symm.mono hPt)) hPo hWo;rw[hint (λx=>W.indicator 1 (z⁻¹*x)*F x) ((hWm z⁻¹).mul hF),hint (λx=>W.indicator 1 (z*x)*F (z*x)) ((hWm z).mul (hF.comp (measurable_const_mul z)))];rw[x2 (S:=P∩(λp=>z⁻¹*e.symm p)⁻¹' W) (g:=λp=>b p*F (e.symm p)) hPo.measurableSet (hTo z⁻¹).measurableSet aE7 (λp hp=>by rw[xK (show z⁻¹*e.symm p∈W from hp.2)];simp) (λp hp hpS=>by rw[xL (show z⁻¹*e.symm p∉W from λh=>hpS ⟨hp,h⟩)];simp),x2 (S:=P∩(λp=>z*e.symm p)⁻¹' W) (g:=λp=>b p*F (z*e.symm p)) hPo.measurableSet (hTo z).measurableSet aE7 (λp hp=>by rw[xK (show z*e.symm p∈W from hp.2)];simp) (λp hp hpS=>by rw[xL (show z*e.symm p∉W from λh=>hpS ⟨hp,h⟩)];simp)];have himg:P∩(λp=>z⁻¹*e.symm p)⁻¹' W=(λp=>e (z*e.symm p)) '' (P∩(λp=>z*e.symm p)⁻¹' W):=by
   ext p;constructor
   ·rintro⟨hp,hpW⟩;have hpW:z⁻¹*e.symm p∈W:=hpW;have h2:=hWs _ hpW;refine⟨e (z⁻¹*e.symm p),⟨h2.2,?_⟩,?_⟩
    ·change z*e.symm (e (z⁻¹*e.symm p))∈W;rw[e.left_inv h2.1,yN];exact hWmem p hp
    ·change e (z*e.symm (e (z⁻¹*e.symm p)))=p;rw[e.left_inv h2.1,yN,e.right_inv (hPt hp)]
   ·rintro⟨p,⟨hp,hpW⟩,rfl⟩;have h2:=hWs _ hpW;refine⟨h2.2,?_⟩;change z⁻¹*e.symm (e (z*e.symm p))∈W;rw[e.left_inv h2.1,aI7];exact hWmem p hp
  rw[himg,x1 (hTo z).measurableSet (λp hp=>x5 he z (hPt hp.1) (hWs _ hp.2).1)]
  ·refine aI5 (hTo z).measurableSet λp hp=>?_;have h2:=hWs _ hp.2;have h3:=y4 he z (hPt hp.1) h2.1;have h4:(fderiv ℂ (λq=>e (z*e.symm q)) p).det≠0:=by
    intro h5;rw[h5,aG9]at h3;exact hPβ _ h2.2 h3
   simp only[hb];rw[h3,e.left_inv h2.1,←mul_assoc,aF0,mul_pow,nI (tX (nE aF1)) (tW (nE aF1)),←mul_assoc,nJ (aD2 2 (enorm_ne_zero.2 h4)) (nE aF1),one_mul]
  ·intro p hp p' hp' h2;have h3:=congrArg e.symm h2;simp only[]at h3;rw[e.left_inv (hWs _ hp.2).1,e.left_inv (hWs _ hp'.2).1]at h3;exact e.symm.injOn (hPt hp.1) (hPt hp'.1) (mul_left_cancel h3)
 obtain⟨c,hc0,hct,hc⟩:=v7 (μ:=μ) hWo.measurableSet hAW hAc hA1 hA0 hAt hinv;refine⟨c,hc0,hct,λF hF hFW=>?_⟩;rw[hc F hF (by rw[hW];exact hFW),hint F hF,hb]
end
section
variable {G:Type*}[TopologicalSpace G][Group G]{n:ℕ}[ChartedSpace (V n) G]
def y6(a b:ℕ->G->ℂ)(k:ℕ):G->ℂ:=if k % 2=0 then a (k/2) else b (k/2)
omit[TopologicalSpace G][Group G] in
lemma y7(a b:ℕ->G->ℂ)(x:G):Sq (y6 a b) x=Sq a x+Sq b x:=by
 unfold Sq;rw[←tsum_even_add_odd oC oC];congr 1
 ·refine tsum_congr λk=>?_;have h1:2*k % 2=0:=by omega
  have h2:2*k/2=k:=by omega
  simp only[y6,h1,h2,if_true]
 ·refine tsum_congr λk=>?_;have h1:(2*k+1) % 2≠0:=by omega
  have h2:(2*k+1)/2=k:=by omega
  simp only[y6,h1,h2,if_false]
omit[TopologicalSpace G][Group G] in
lemma y8{P:(G->ℂ)->Prop}{a b:ℕ->G->ℂ}(ha:∀i,P (a i))(hb:∀i,P (b i))(i:ℕ):P (y6 a b i):=by
 unfold y6
 split_ifs
 ·exact ha _
 ·exact hb _
def y9(g:G->ℂ)(k:ℕ):G->ℂ:=if k=0 then g else λ_=>0
omit[TopologicalSpace G][Group G] in
lemma z3(g:G->ℂ)(x:G):Sq (y9 g) x=‖g x‖ₑ^2:=by
 unfold Sq;rw[tsum_eq_single 0]
 ·simp[y9]
 ·intro k hk;simp[y9,hk]
lemma z4{K:Set G}(hK:IsCompact K){x:G}(hx:x∉holHull (n:=n) K):∃f:G->ℂ,a0 n f/\∃a:ℝ,0<=a/\a< ‖f x‖/\∀y∈K,‖f y‖<=a:=by
 rcases K.eq_empty_or_nonempty with rfl| hne
 ·exact⟨λ_=>1,mdifferentiable_const,0,le_rfl,by simp,by simp⟩
 simp only[holHull,aI8,not_forall,not_exists,not_and,not_le]at hx;obtain⟨f,hf,h1⟩:=hx;obtain⟨y,hy,hym⟩:=hK.exists_isMaxOn hne (hf.continuous.norm.continuousOn);exact⟨f,hf,‖f y‖,wT _,h1 y hy,λz hz=>hym hz⟩
omit[TopologicalSpace G][Group G][ChartedSpace (V n) G] in
lemma z5{z:ℂ}{r:ℝ≥0}(h:‖z‖^2<= r):‖z‖ₑ^2<= r:=by
 rw[aG4,←lX,oB,←tM];simpa using h
omit[TopologicalSpace G][Group G][ChartedSpace (V n) G] in
lemma z6{z:ℂ}{r:ℝ≥0}(h:(r:ℝ)<=‖z‖^2):(r:ENNReal)<=‖z‖ₑ^2:=by
 rw[aG4,←lX,oB,←tM];simpa using h
lemma z7{K C:Set G}(hK:IsCompact K)(hC:IsCompact C)(hd:∀x∈C,x∉holHull (n:=n) K)(R:ℝ≥0):∀ε:ℝ≥0,0<ε->∃b:ℕ->G->ℂ,(∀i,a0 n (b i))/\(∀x∈K,Sq b x<=ε)/\(∀x∈C,(R:ENNReal)<=Sq b x)/\∀L:Set G,IsCompact L->∃M:ℝ≥0,∀x∈L,Sq b x<=M:=by
 have h0:a0 n (λ_:G=>(0:ℂ)):=mdifferentiable_const;have hone:∀{g:G->ℂ},a0 n g->∀i,a0 n (y9 g i):=by
  intro g hg i;unfold y9
  split_ifs
  ·exact hg
  ·exact h0
 refine hC.induction_on (p:=λC=>∀ε:ℝ≥0,0<ε->∃b:ℕ->G->ℂ,(∀i,a0 n (b i))/\(∀x∈K,Sq b x<=ε)/\(∀x∈C,(R:ENNReal)<=Sq b x)/\∀L:Set G,IsCompact L->∃M:ℝ≥0,∀x∈L,Sq b x<=M) ?_ ?_ ?_ ?_
 ·intro ε hε;refine⟨y9 λ_=>0,hone h0,λx _=>?_,by simp,λL _=>⟨0,λx _=>?_⟩⟩
  ·rw[z3];simp
  ·rw[z3];simp
 ·intro s t hst ht ε hε;obtain⟨b,h1,h2,h3,h4⟩:=ht ε hε;exact⟨b,h1,h2,λx hx=>h3 x (hst hx),h4⟩
 ·intro s t hs ht ε hε;obtain⟨b,h1,h2,h3,h4⟩:=hs (ε/2) (by positivity);obtain⟨b',h1',h2',h3',h4'⟩:=ht (ε/2) (by positivity);refine⟨y6 b b',y8 h1 h1',λx hx=>?_,λx hx=>?_,λL hL=>?_⟩
  ·rw[y7]
   calc
    _<=((ε/2:ℝ≥0):ENNReal)+((ε/2:ℝ≥0):ENNReal):=add_le_add (h2 x hx) (h2' x hx)
    _=_:=by rw[←nB,add_halves]
  ·rw[y7];rcases hx with hx| hx
   ·exact(h3 x hx).trans aD5
   ·exact(h3' x hx).trans aD7
  ·obtain⟨M,hM⟩:=h4 L hL;obtain⟨M',hM'⟩:=h4' L hL;refine⟨M+M',λx hx=>?_⟩;rw[y7,nB];exact add_le_add (hM x hx) (hM' x hx)
 ·intro x hx;obtain⟨f,hf,a,ha0,hax,haK⟩:=z4 hK (hd x hx);obtain⟨c,hac,hcx⟩:=aI9 hax;obtain⟨c',hcc',hcx'⟩:=aI9 hcx;have hc:0<c:=ha0.trans_lt hac;refine⟨{y| c'< ‖f y‖},xZ ((isOpen_lt wX hf.continuous.norm).mem_nhds hcx'),λε hε=>?_⟩;have h1:1<(c'/c)^2:=one_lt_pow₀ ((one_lt_div hc).2 hcc') aB5;have h2:(a/c)^2<1:=pow_lt_one₀ (div_nonneg ha0 hc.le) ((div_lt_one hc).2 hac) aB5;have e1:=(tendsto_pow_atTop_atTop_of_one_lt h1).eventually_ge_atTop (R:ℝ);have e2:=(aF7 (by positivity) h2).eventually (gt_mem_nhds (show(0:ℝ)<ε from hε));obtain⟨N,hN1,hN2⟩:=(e1.and e2).exists;have hnorm:∀y,‖((c:ℂ)⁻¹*f y)^N‖^2=((‖f y‖/c)^2)^N:=by
   intro y;rw[norm_pow,zE,aC8,iF,uZ hc.le,
    ←pow_mul,←pow_mul,mul_comm N 2,div_eq_inv_mul]
  have hg:a0 n (λy=>((c:ℂ)⁻¹*f y)^N):=rS (rP (c:ℂ)⁻¹ hf) N;refine⟨y9 λy=>((c:ℂ)⁻¹*f y)^N,hone hg,λy hy=>?_,λy hy=>?_,
   λL hL=>?_⟩
  ·rw[z3];refine z5 ?_;rw[hnorm];refine yU ?_ hN2.le;have:=haK y hy;gcongr
  ·rw[z3];refine z6 ?_;rw[hnorm];refine hN1.trans ?_;have h3:c'< ‖f y‖:=hy;have h4:0<c':=hc.trans hcc';gcongr
  ·obtain⟨M,hM⟩:=hL.exists_bound_of_continuousOn hg.continuous.continuousOn;refine⟨(M^2).toNNReal,λy hy=>?_⟩;rw[z3];refine z5 ?_;rw[Real.coe_toNNReal _ (aA8 _)];have:=hM y hy;gcongr
lemma z8[T2Space G][LocallyCompactSpace G][SigmaCompactSpace G](hst:∀K:Set G,IsCompact K->IsCompact (holHull (n:=n) K)):∃s:ℕ->G->ℂ,(∀i,a0 n (s i))/\(∀L:Set G,IsCompact L->∃M:ℝ≥0,∀x∈L,Sq s x<=M)/\∀R:ℝ≥0,∃K:Set G,IsCompact K/\{x| Sq s x<=R}⊆K:=by
 have hstep:∀(m:ℕ)(K:{K:Set G//IsCompact K}),∃K':{K:Set G//IsCompact K},K.1∪holHull (n:=n) K.1∪compactCovering G m⊆interior K'.1:=by
  rintro m ⟨K,hK⟩;obtain⟨K',h1,h2⟩:=exists_compact_superset ((hK.union (hst K hK)).union (isCompact_compactCovering G m));exact⟨⟨K',h1⟩,h2⟩
 choose st hst' using hstep;obtain⟨κ,hκ⟩:∃κ:ℕ->{K:Set G//IsCompact K},∀m,κ (m+1)=st m (κ m):=⟨λm=>Nat.rec ⟨∅,aJ0⟩ (λm K=>st m K) m,λm=>rfl⟩;have hsub:∀m,(κ m).1∪holHull (n:=n) (κ m).1∪compactCovering G m⊆interior (κ (m+1)).1:=λm=>by rw[hκ];exact hst' m (κ m)
 have hmono:Monotone (λm=>(κ m).1):=monotone_nat_of_le_succ λm x hx=>
  yM (hsub m (tW (tW hx)));have hcov:∀x:G,∃m,x∈interior (κ m).1:=λx=>by
  obtain⟨m,hm⟩:=exists_mem_compactCovering x;exact⟨m+1,hsub m (tX hm)⟩
 choose b hb1 hb2 hb3 hb4 using λm:ℕ=>z7 (n:=n) (κ m).2 ((κ (m+2)).2.diff (yJ (s:=(κ (m+1)).1))) (λx hx h=>hx.2 (hsub m (tW (tX h)))) (m:ℝ≥0) ((1/2:ℝ≥0)^m) (by positivity);have hSq:∀x,Sq (λk=>b (tU k).1 (tU k).2) x=∑'m,Sq (b m) x:=by
  intro x;unfold Sq;rw[←ENNReal.tsum_prod (f:=λm i=>‖b m i x‖ₑ^2),
   ←Nat.pairEquiv.symm.tsum_eq (λp:ℕ×ℕ=>‖b p.1 p.2 x‖ₑ^2)];rfl
 refine⟨λk=>b (tU k).1 (tU k).2,λk=>hb1 _ _,λL hL=>?_,
  λR=>?_⟩
 ·obtain⟨M,hM⟩:∃M,L⊆(κ M).1:=by
   obtain⟨M,hM⟩:=hL.elim_directed_cover (λm=>interior (κ m).1) (λm=>yJ) (λx _=>aC4.2 (hcov x)) (Monotone.directed_le λi j hij=>interior_mono (hmono hij));exact⟨M,hM.trans yM⟩
  choose B hB using λm=>hb4 m L hL;refine⟨∑m∈pK M,B m+2,λx hx=>?_⟩;rw[hSq]
  calc
   ∑'m,Sq (b m) x<=∑'m,((if m∈pK M then(B m:ENNReal) else 0)+
    ((1/2:ℝ≥0)^m:ℝ≥0)):=by
    refine lS λm=>?_;by_cases hm:m∈pK M
    ·rw[if_pos hm];exact(hB m x hx).trans aD5
    ·rw[if_neg hm,zI];rw[pR,not_lt]at hm;exact hb2 m x (hmono hm (hM hx))
   _=_:=by
    rw[oD,tsum_eq_sum (s:=pK M) (λm hm=>if_neg hm),pF rfl (λm hm=>if_pos hm)];push_cast;congr 1;have h1:∀m:ℕ,((1/2:ENNReal))^m=2⁻¹^m:=λm=>by rw[one_div]
    have h2:∑'m:ℕ,(2⁻¹:ENNReal)^m=2:=by rw[lU,ENNReal.one_sub_inv_two,inv_inv]
    simpa using h2
 ·obtain⟨m₀,hm₀⟩:=exists_nat_gt R;refine⟨(κ (m₀+1)).1,(κ (m₀+1)).2,λx hx=>?_⟩;by_contra hxn
  classical
  have hex:∃j,x∈(κ j).1:=by
   obtain⟨m,hm⟩:=hcov x;exact⟨m,yM hm⟩
  have h1:=tQ hex;have h2:m₀+1<tP hex:=by
   by_contra h;exact hxn (hmono (not_lt.1 h) h1)
  obtain⟨m,hm⟩:∃m,tP hex=m+2:=⟨tP hex-2,by omega⟩;have h3:x∉(κ (m+1)).1:=Nat.find_min hex (by omega);rw[hm]at h1;have h4:=hb3 m x ⟨h1,λh=>h3 (yM h)⟩;have h5:(m:ENNReal)<=R:=by
   have h6:Sq (b m) x<=∑'m,Sq (b m) x:=lQ m;rw[←hSq x]at h6;have h7:=(h4.trans h6).trans hx;simpa using h7
  have h8:(m:ℝ≥0)<=R:=by exact_mod_cast h5
  have h9:(m₀:ℝ≥0)<= m:=by exact_mod_cast(by omega:m₀<= m)
  exact absurd (hm₀.trans_le (h9.trans h8)) (lt_irrefl _)
variable[LieGroup 𝓘(ℂ,V n) ω G]
lemma z9{f:G->ℂ}(h:∀x:G,DifferentiableOn ℂ (λp=>f ((chartAt (V n) x).symm p)) (chartAt (V n) x).target):a0 n f:=by
 have:IsManifold 𝓘(ℂ,V n) 1 G:=IsManifold.of_le (n:=ω) le_top;intro x;have h1:=(x3 (zY (I:=𝓘(ℂ,V n)) x) (f:=f) Subset.rfl).2 (by rw[OpenPartialHomeomorph.image_source_eq_target];exact h x);exact h1.mdifferentiableAt ((chartAt (V n) x).open_source.mem_nhds (xS _ x))
lemma A0{f:G->ℂ}(hf:a0 n f)(e:OpenPartialHomeomorph G (V n))(he:e=chartAt (V n) (1:G))(x:G):DifferentiableOn ℂ (λp=>f (x*e.symm p)) e.target:=by
 have h1:=d5 (n:=n) (f:=λy=>f (x*y))
  (rM hf ((xP (I:=𝓘(ℂ,V n)) (n:=ω) (a:=x)).mdifferentiable (by simp))) (1:G);rw[he];exact h1
lemma A3[IsTopologicalGroup G]{f:G->ℂ}(hf:a0 n f){y:ℝ->G}(hy:Continuous y){w:ℝ->ℂ}(hw:Continuous w):a0 n (λx=>∫θ in Ioc 0 (2*uK),w θ*f (x*y θ)):=by
 refine z9 λx=>?_;refine w5 (H:=λp θ=>w θ*f ((chartAt (V n) x).symm p*y θ)) (chartAt (V n) x).open_target ?_ λθ=>?_
 ·refine(hw.comp wZ).continuousOn.mul (hf.continuous.comp_continuousOn ?_);refine kS ?_ (hy.comp wZ).continuousOn;exact(chartAt (V n) x).continuousOn_symm.comp xA.continuousOn (λa ha=>ha.1)
 ·have h1:a0 n (λx=>f (x*y θ)):=rM hf ((aF2 (I:=𝓘(ℂ,V n)) (n:=ω) (a:=y θ)).mdifferentiable (by simp));exact(d5 h1 x).const_mul (w θ)
noncomputable def A4(e:OpenPartialHomeomorph G (V n))(g:Fin n->G->ℂ)(x:G):ℂ:=(fderiv ℂ (λq j=>g j (x*e.symm q)) (e 1)).det
lemma A5{ι:Type*}{E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]{S:Set E}(u:Finset ι){A:ι->E->ℂ}(h:∀i,DifferentiableOn ℂ (A i) S):DifferentiableOn ℂ (λp=>∏i∈u,A i p) S:=by
 classical
 induction u using oZ with
 | empty=>simpa using differentiableOn_const (1:ℂ)
 | insert i u hi ih=>
   simp only[Finset.prod_insert hi];exact(h i).mul ih
lemma A6[IsTopologicalGroup G]{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)){g:Fin n->G->ℂ}(hg:∀j,a0 n (g j)):a0 n (A4 e g):=by
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;have hd:∀x j,DifferentiableAt ℂ (λq=>g j (x*e.symm q)) (e 1):=λx j=>
  (A0 (hg j) e he x).differentiableAt (e.open_target.mem_nhds h1t);have hent:∀(v:V n)(j:Fin n),a0 n (λx=>fderiv ℂ (λq=>g j (x*e.symm q)) (e 1) v):=by
  intro v j;have hO:IsOpen {ζ:ℂ| e 1+ζ•v∈e.target}:=e.open_target.preimage (w3 _ v);obtain⟨r,hr,hrs⟩:=sS.mem_iff.1 (hO.mem_nhds (show(0:ℂ)∈{ζ:ℂ| e 1+ζ•v∈e.target} by simpa using h1t));have hy:Continuous (λθ:ℝ=>e.symm (e 1+circleMap 0 r θ•v)):=by
   rw[←continuousOn_univ];exact e.continuousOn_symm.comp (wX.add ((wY 0 r).smul wX)).continuousOn (λθ _=>hrs (sX (aH5 _ hr.le θ)))
  have hw:Continuous (λθ:ℝ=>(2*uK*iI:ℂ)⁻¹*(circleMap 0 r θ*iI*((circleMap 0 r θ-0)^2)⁻¹)):=by
   refine wX.mul (((wY 0 r).mul wX).mul (Continuous.inv₀ (((wY 0 r).sub wX).pow 2) λθ=>?_));rw[xF];exact aD2 2 (circleMap_ne_center hr.ne')
  have h1:=A3 (hg j) hy hw
  suffices heq:(λx=>fderiv ℂ (λq=>g j (x*e.symm q)) (e 1) v)=
   λx=>∫θ in Ioc 0 (2*uK),(2*uK*iI:ℂ)⁻¹*
    (circleMap 0 r θ*iI*((circleMap 0 r θ-0)^2)⁻¹)*g j (x*e.symm (e 1+circleMap 0 r θ•v)) by rw[heq];exact h1
  funext x;have h2:=w2 (A0 (hg j) e he x) (e 1) v;have h3:=Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hO hrs h2 (sU hr);have h4:HasDerivAt (λζ:ℂ=>e 1+ζ•v) v 0:=by simpa using((zS (0:ℂ)).smul_const v).const_add (e 1)
  have h5:HasFDerivAt (λq=>g j (x*e.symm q)) (fderiv ℂ (λq=>g j (x*e.symm q)) (e 1)) (e 1+(0:ℂ)•v):=by rw[zX,zV];exact(hd x j).hasFDerivAt
  have h7:=(h5.comp_hasDerivAt (0:ℂ) h4).deriv;have h6:deriv (λζ:ℂ=>g j (x*e.symm (e 1+ζ•v))) 0=fderiv ℂ (λq=>g j (x*e.symm q)) (e 1) v:=h7;rw[h6]at h3;rw[←h3,circleIntegral,intervalIntegral.integral_of_le uN.le,xG,
   ←aJ1];refine aC1 (aC2 _ λθ=>?_);simp only[deriv_circleMap,xG];ring
 refine z9 λx=>?_;have h1:∀y,A4 e g y=∑σ:Equiv.Perm (Fin n),((Equiv.Perm.sign σ:ℤ):ℂ)*∏i,fderiv ℂ (λq=>g (σ i) (y*e.symm q)) (e 1) (tY i 1):=by
  intro y;have h2:A4 e g y=rA ((fderiv ℂ (λq j=>g j (y*e.symm q)) (e 1):V n→L[ℂ] V n):V n→ₗ[ℂ]V n):=rfl;rw[h2,←rB,Matrix.det_apply'];refine pF rfl λσ _=>?_;congr 1;refine Finset.prod_congr rfl λi _=>?_;rw[rC];have h3:fderiv ℂ (λq j=>g j (y*e.symm q)) (e 1)=_:=zZ (hd y);rw[h3];rfl
 simp only[h1];refine kZ λσ _=>lA ?_ _;exact A5 _ λi=>d5 (hent (tY i 1) (σ i)) x
lemma A7[IsTopologicalGroup G]{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)){g:Fin n->G->ℂ}(hg:∀j,a0 n (g j))(x:G){p:V n}(hp:p∈e.target):A4 e g (x*e.symm p)=(fderiv ℂ (λq j=>g j (x*e.symm q)) p).det*x6 e p:=by
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have hd:DifferentiableAt ℂ (λq j=>g j (x*e.symm q)) p:=differentiableAt_pi.2 λj=>
  (A0 (hg j) e he x).differentiableAt (e.open_target.mem_nhds hp);rw[←y0 he hp hd];unfold A4;congr 1;refine Filter.EventuallyEq.fderiv_eq ?_;filter_upwards[x7 h1s e.open_source (e.map_target hp)]with q hq;funext j;rw[e.left_inv hq,mul_assoc]
lemma A8{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)){g:Fin n->G->ℂ}(hg:∀j,a0 n (g j))(himm:a9 n g 1):A4 e g 1≠0:=by
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;have heM:=x4 he;intro h0;obtain⟨L,hL⟩:∃L,L=fderiv ℂ (λq j=>g j (1*e.symm q)) (e 1):=⟨_,rfl⟩;have h0:rA (L:V n→ₗ[ℂ]V n)=0:=by rw[hL];exact h0
 obtain⟨u,hu,hu0⟩:=(wC _).1 ((rD h0).ne');have hLu:L u=0:=hu;have hd:∀j,DifferentiableAt ℂ (λq=>g j (1*e.symm q)) (e 1):=λj=>
  (A0 (hg j) e he 1).differentiableAt (e.open_target.mem_nhds h1t);obtain⟨v,hv⟩:∃v,v=mfderiv 𝓘(ℂ,V n) 𝓘(ℂ,V n) e.symm (e 1) u:=⟨_,rfl⟩;have hinj:=heM.symm.mfderiv_injective (x:=e 1) h1t;have hv0:v=0:=by
  have hs1:e.symm (e 1)=1:=e.left_inv h1s;have key:∀j,mfderiv 𝓘(ℂ,V n) 𝓘(ℂ) (g j) (e.symm (e 1)) v=0:=by
   intro j;have h2:=mfderiv_comp (e 1) (hg j (e.symm (e 1))) (heM.symm.mdifferentiableAt h1t);have h3:(g j∘e.symm)=λq=>g j (1*e.symm q):=by funext q;simp
   have h4:mfderiv 𝓘(ℂ,V n) 𝓘(ℂ) (g j∘e.symm) (e 1) u=0:=by
    rw[h3,mfderiv_eq_fderiv];have h5:=congrFun hLu j;rw[hL,zZ hd]at h5;exact h5
   rw[h2]at h4;rw[hv];exact h4
  have key2:∀y:G,y=1->∀v:TangentSpace 𝓘(ℂ,V n) y,(∀j,mfderiv 𝓘(ℂ,V n) 𝓘(ℂ) (g j) y v=0)->v=0:=by rintro y rfl;exact himm
  exact key2 _ hs1 v key
 exact hu0 (hinj ((hv.symm.trans hv0).trans (kE _).symm))
variable[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G]
lemma A9(μ:Measure G)[μ.IsHaarMeasure]{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)){P:Set (V n)}(hPo:IsOpen P)(h1P:e 1∈P)(hPt:P⊆e.target)(hPβ:∀p∈P,x6 e p≠0){c:ENNReal}
 (hc:∀F:G->ENNReal,Measurable F->(∀x∉e.symm '' P,F x=0)->∫⁻x,F x∂μ=c*∫⁻p in P,(‖x6 e p‖ₑ^2)⁻¹*F (e.symm p))
 {κ:ℂ}(hκ:c*‖κ‖ₑ^2=1){g0:Fin n->G->ℂ}(hg0:∀j,a0 n (g0 j))
 {g':G->V n}{J':G->ℂ}(hJ':Continuous J'){U:Set G}(hU:IsOpen U)
 (hUJ:∀y∈U,J' y≠0){x a:G}{N:Set G}(hN:IsOpen N)(hxN:x∈N)(hxU:x∈U)
 (hgN:∀y∈N,∀j,g' y j=g0 j (a*y))
 (hJN:∀y∈N,J' y=κ*A4 e g0 (a*y)):
 ∃E:OpenPartialHomeomorph G (V n),x∈E.source/\E.source⊆U/\(∀y∈E.source,E y=g' y)/\
  (∀f:G->ℂ,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f E.source↔DifferentiableOn ℂ (f∘E.symm) E.target)/\
  (∀s⊆E.source,MeasurableSet s->∀q:G->ENNReal,Measurable q->∫⁻y in s,q y*‖J' y‖ₑ^2∂μ=∫⁻p in E '' s,q (E.symm p)∂volume):=by
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;have hs1:e.symm (e 1)=1:=e.left_inv h1s;have heM:=x4 he;obtain⟨ψ,hψ⟩:∃ψ:V n->V n,ψ=λp j=>g0 j (a*x*e.symm p):=⟨_,rfl⟩;have hψd:DifferentiableOn ℂ ψ e.target:=by rw[hψ];exact aA0.2 λj=>A0 (hg0 j) e he (a*x)
 have hψa:∀p∈e.target,DifferentiableAt ℂ ψ p:=λp hp=>
  hψd.differentiableAt (e.open_target.mem_nhds hp);have hJψ:∀p∈e.target,x*e.symm p∈N->J' (x*e.symm p)=κ*((fderiv ℂ ψ p).det*x6 e p):=by
  intro p hp hpN;rw[hJN _ hpN,←mul_assoc,A7 he hg0 (a*x) hp,hψ]
 have hdet:∀p∈e.target,x*e.symm p∈N->x*e.symm p∈U->(fderiv ℂ ψ p).det≠0:=by
  intro p hp hpN hpU h0;refine hUJ _ hpU ?_;rw[hJψ p hp hpN,h0,aG9,aA5]
 have hdet1:(fderiv ℂ ψ (e 1)).det≠0:=hdet _ h1t (by rwa[hs1,mul_one]) (by rwa[hs1,mul_one]);have hstrict:HasStrictFDerivAt ψ (((fderiv ℂ ψ (e 1)).toContinuousLinearEquivOfDetNeZero hdet1:V n≃L[ℂ] V n):V n→L[ℂ] V n) (e 1):=by
  rw[kF];refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (f':=fderiv ℂ ψ) ?_ (f9 e.open_target hψd h1t);filter_upwards[e.open_target.mem_nhds h1t]with p hp;exact(hψa p hp).hasFDerivAt
 obtain⟨Θ,hΘ,hΘ1⟩:∃Θ:OpenPartialHomeomorph (V n) (V n),(Θ:V n->V n)=ψ/\e 1∈Θ.source:=⟨hstrict.toOpenPartialHomeomorph ψ,rfl,hstrict.mem_toOpenPartialHomeomorph_source⟩;obtain⟨S,hS⟩:∃S:Set G,S=N∩U∩(λy=>x⁻¹*y)⁻¹' (e.symm '' P):=⟨_,rfl⟩;have hSo:IsOpen S:=by
  rw[hS];exact(hN.inter hU).inter ((e.symm.isOpen_image_of_subset_source hPo hPt).preimage (yK x⁻¹))
 obtain⟨E,hE⟩:∃E:OpenPartialHomeomorph G (V n),E=((Homeomorph.mulLeft x⁻¹).toOpenPartialHomeomorph.trans (e.trans Θ)).restrOpen S hSo:=⟨_,rfl⟩;have hEc:∀y,E y=ψ (e (x⁻¹*y)):=λy=>by rw[←hΘ,hE];rfl
 have hEi:∀p,E.symm p=x*e.symm (Θ.symm p):=λp=>by
  rw[hE];change x⁻¹⁻¹*e.symm (Θ.symm p)=_;rw[inv_inv]
 have hEs:∀y,y∈E.source↔(x⁻¹*y∈e.source/\e (x⁻¹*y)∈Θ.source)/\y∈S:=by
  intro y;rw[hE];simp
 have hSP:∀y∈S,e (x⁻¹*y)∈P/\x*e.symm (e (x⁻¹*y))=y/\y∈N/\y∈U:=by
  intro y hy;rw[hS]at hy;obtain⟨⟨h1,h2⟩,p,hp,hpy⟩:=hy;have hpy:e.symm p=x⁻¹*y:=hpy;rw[←hpy,e.right_inv (hPt hp),hpy,yN];exact⟨hp,rfl,h1,h2⟩
 have hxE:x∈E.source:=by
  rw[hEs,yL,hS];refine⟨⟨h1s,hΘ1⟩,⟨hxN,hxU⟩,?_⟩;change x⁻¹*x∈e.symm '' P;rw[yL];exact⟨e 1,h1P,hs1⟩
 have hEU:E.source⊆U:=λy hy=>(hSP y ((hEs y).1 hy).2).2.2.2;have hEM:E.MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n):=by
  constructor
  ·intro y hy;refine rV ?_;have h2:=(hEs y).1 hy;have hm:MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λz:G=>x⁻¹*z):=(xP (I:=𝓘(ℂ,V n)) (n:=ω) (a:=x⁻¹)).mdifferentiable (by simp);have h3:MDifferentiableAt 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λz=>e (x⁻¹*z)) y:=rU (g:=e) (f:=λz=>x⁻¹*z) y (heM.mdifferentiableAt h2.1.1) (hm y);have h4:MDifferentiableAt 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λz=>ψ (e (x⁻¹*z))) y:=rU (g:=ψ) (f:=λz=>e (x⁻¹*z)) y (hψa _ (e.map_source h2.1.1)).mdifferentiableAt h3;have h5:(E:G->V n)=λz=>ψ (e (x⁻¹*z)):=funext hEc;rw[h5];exact h4
  ·intro p hp;refine rV ?_;have hy:=E.map_target hp;have hpy:=E.right_inv hp;obtain⟨y,hyd⟩:∃y,y=E.symm p:=⟨_,rfl⟩;rw[←hyd]at hy hpy;have h2:=(hEs y).1 hy;have h3:=hSP y h2.2;have h4:p=Θ (e (x⁻¹*y)):=by rw[hΘ,←hEc,hpy]
   have h5:Θ.symm p=e (x⁻¹*y):=by rw[h4,Θ.left_inv h2.1.2]
   have h6:p∈Θ.target:=by rw[h4];exact Θ.map_source h2.1.2
   have h7:(fderiv ℂ ψ (Θ.symm p)).det≠0:=by
    rw[h5];exact hdet _ (hPt h3.1) (by rw[h3.2.1];exact h3.2.2.1) (by rw[h3.2.1];exact h3.2.2.2)
   have h8:HasFDerivAt Θ (((fderiv ℂ ψ (Θ.symm p)).toContinuousLinearEquivOfDetNeZero h7:V n≃L[ℂ] V n):V n→L[ℂ] V n) (Θ.symm p):=by
    rw[kF,hΘ];exact(hψa _ (by rw[h5];exact hPt h3.1)).hasFDerivAt
   have h9:=(Θ.hasFDerivAt_symm h6 h8).differentiableAt;have hm:MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λz:G=>x*z):=(xP (I:=𝓘(ℂ,V n)) (n:=ω) (a:=x)).mdifferentiable (by simp);have h10:MDifferentiableAt 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λq=>e.symm (Θ.symm q)) p:=rU (g:=e.symm) (f:=Θ.symm) p (heM.mdifferentiableAt_symm (by rw[h5];exact hPt h3.1)) h9.mdifferentiableAt;have h11:MDifferentiableAt 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λq=>x*e.symm (Θ.symm q)) p:=rU (g:=λz:G=>x*z) (f:=λq=>e.symm (Θ.symm q)) p (hm _) h10;have h12:(E.symm:V n->G)=λq=>x*e.symm (Θ.symm q):=funext hEi;rw[h12];exact h11
 refine⟨E,hxE,hEU,λy hy=>?_,λf=>?_,λs hsE hs q hq=>?_⟩
 ·have h2:=hSP y ((hEs y).1 hy).2;funext j;rw[hEc,hψ];change g0 j (a*x*e.symm (e (x⁻¹*y)))=g' y j;rw[hgN y h2.2.2.1 j,mul_assoc,h2.2.1]
 ·have h2:=x3 hEM (f:=f) (S:=E.source) Subset.rfl;rw[E.image_source_eq_target]at h2;exact h2
 ·classical
  obtain⟨T,hT⟩:∃T:Set (V n),T=P∩(λp=>x*e.symm p)⁻¹' s:=⟨_,rfl⟩;have hTm:MeasurableSet T:=by
   have h2:=(e.continuousOn_symm.mono hPt).measurable_piecewise (g:=λ_=>(1:G)) aI2 hPo.measurableSet;have h3:T=P∩(P.piecewise e.symm (λ_=>(1:G)))⁻¹' ((λy=>x*y)⁻¹' s):=by
    rw[hT];ext p;constructor
    ·rintro⟨hp,hps⟩;refine⟨hp,?_⟩;simp only[wP,vT _ _ _ hp];exact hps
    ·rintro⟨hp,hps⟩;refine⟨hp,?_⟩;simp only[wP,vT _ _ _ hp]at hps;exact hps
   rw[h3];exact hPo.measurableSet.inter (h2 (measurable_const_mul x hs))
  have hTs:∀p∈T,p∈P/\x*e.symm p∈s/\x*e.symm p∈E.source/\e (x⁻¹*(x*e.symm p))=p:=by
   rw[hT];rintro p ⟨hp,hps⟩;exact⟨hp,hps,hsE hps,by rw[aI7,e.right_inv (hPt hp)]⟩
  have himg:E '' s=ψ '' T:=by
   ext z;constructor
   ·rintro⟨y,hy,rfl⟩;have h2:=hSP y ((hEs y).1 (hsE hy)).2;refine⟨e (x⁻¹*y),?_,(hEc y).symm⟩;rw[hT];refine⟨h2.1,?_⟩;change x*e.symm (e (x⁻¹*y))∈s;rw[h2.2.1];exact hy
   ·rintro⟨p,hp,rfl⟩;have h2:=hTs p hp;exact⟨_,h2.2.1,by rw[hEc,h2.2.2.2]⟩
  have hTΘ:∀p∈T,p∈Θ.source:=λp hp=>by
   have h2:=hTs p hp;have h3:=((hEs _).1 h2.2.2.1).1.2;rwa[h2.2.2.2]at h3
  rw[himg,x1 hTm (λp hp=>hψa p (hPt (hTs p hp).1)) (by rw[←hΘ];exact Θ.injOn.mono hTΘ)];obtain⟨F,hF⟩:∃F:G->ENNReal,F=s.indicator (λy=>q y*‖J' y‖ₑ^2):=⟨_,rfl⟩;have hFm:Measurable F:=by
   rw[hF];exact(hq.mul ((lK 2).comp (xB.comp hJ')).measurable).indicator hs
  rw[←xI hs,←hF,←aG2 F x,hc (λy=>F (x*y)) (hFm.comp (measurable_const_mul x)) (λy hy=>?_)]
  ·rw[x2 (S:=T) (g:=λp=>‖κ‖ₑ^2*(‖(fderiv ℂ ψ p).det‖ₑ^2*q (E.symm (ψ p)))) hPo.measurableSet hTm (λp hp=>(hTs p hp).1) (λp hp=>?_) (λp hp hpT=>?_),aB9 _ _ (nE aF1),←mul_assoc,hκ,one_mul]
   ·have h2:=hTs p hp;have h3:=hSP _ ((hEs _).1 h2.2.2.1).2;have h4:E.symm (ψ p)=x*e.symm p:=by rw[hEi,←hΘ,Θ.left_inv (hTΘ p hp)]
    have h5:=enorm_ne_zero.2 (hPβ p h2.1);rw[hF,xK h2.2.1,hJψ p (hPt h2.1) h3.2.2.1,h4,aF0,aF0,mul_pow,mul_pow]
    calc
     _=((‖x6 e p‖ₑ^2)⁻¹*‖x6 e p‖ₑ^2)*(‖κ‖ₑ^2*
      (‖(fderiv ℂ ψ p).det‖ₑ^2*q (x*e.symm p))):=by ring
     _=_:=by
      rw[mA (aD2 2 h5) (nE aF1),one_mul]
   ·rw[hF,xL (λh=>hpT (by rw[hT];exact⟨hp,h⟩)),aA5]
  ·rw[hF];refine xL (λh=>hy ?_) _;have h2:=hSP _ ((hEs _).1 (hsE h)).2;have h3:=h2.1;have h4:=((hEs _).1 (hsE h)).1.1;rw[aI7]at h3 h4;exact⟨_,h3,e.left_inv h4⟩
end
section
variable {G:Type*}[TopologicalSpace G][Group G]{n:ℕ}[ChartedSpace (V n) G][IsTopologicalGroup G]
lemma B0(n:ℕ)[ChartedSpace (V n) G]:∃π:G->G,(∀x,∃(a:G)(N:Set G),IsOpen N/\x∈N/\∀y∈N,π y=a*y)/\∀x,π x∈connectedComponent (1:G):=by
 have:LocallyConnectedSpace G:=iD (V n) G;have hmem:∀x:G,x∈vX G↔x∈connectedComponent (1:G):=
  λx=>Iff.rfl;refine⟨λx=>(Quotient.out (uH x:G⧸vX G))⁻¹*x,λx=>?_,λx=>?_⟩
 ·refine⟨(Quotient.out (uH x:G⧸vX G))⁻¹,(λy=>x⁻¹*y)⁻¹' connectedComponent (1:G),isOpen_connectedComponent.preimage (yK x⁻¹),?_,λy hy=>?_⟩
  ·change x⁻¹*x∈connectedComponent (1:G);rw[yL];exact aJ2
  ·have h1:(uH x:G⧸vX G)=uH y:=uI.2 hy;change(Quotient.out (uH y:G⧸vX G))⁻¹*y=_;rw[←h1]
 ·exact(hmem _).1 (uI.1 (uJ (uH x:G⧸vX G)))
variable[LieGroup 𝓘(ℂ,V n) ω G]
lemma B3{e:OpenPartialHomeomorph G (V n)}(h1s:(1:G)∈e.source)(x:G){B:Set (V n)}(hB:B∈𝓝 (e 1)):∀ᶠy in 𝓝 x,x⁻¹*y∈e.source/\e (x⁻¹*y)∈B:=by
 have h1:ContinuousAt (λy=>x⁻¹*y) x:=(yK x⁻¹).continuousAt;have h2:(λy=>x⁻¹*y) x=1:=yL x;have h3:∀ᶠz in 𝓝 (1:G),z∈e.source/\e z∈B:=(e.open_source.eventually_mem h1s).and ((e.continuousAt h1s).eventually hB);rw[←h2]at h3;exact h1.eventually h3
lemma B4{J:G->ℂ}(hJ:a0 n J)(h1:J 1≠0){z:G}(hz:z∈connectedComponent (1:G)):¬∀ᶠy in 𝓝 z,J y=0:=by
 intro h0;have hop:IsOpen {z:G| ∀ᶠy in 𝓝 z,J y=0}:=isOpen_setOf_eventually_nhds;have hcl:IsClosed {z:G| ∀ᶠy in 𝓝 z,J y=0}:=by
  refine isClosed_of_closure_subset λx hx=>?_;obtain⟨ex,hex⟩:∃ex,ex=chartAt (V n) x:=⟨_,rfl⟩;have hxs:x∈ex.source:=by rw[hex];exact xS _ _
  obtain⟨ρ,hρ,hρt⟩:=tF.mem_iff.1 (ex.open_target.mem_nhds (ex.map_source hxs));have hnb:∀ᶠy in 𝓝 x,y∈ex.source/\ex y∈sR (ex x) ρ:=
   (ex.open_source.eventually_mem hxs).and ((ex.continuousAt hxs).eventually (sW _ hρ));obtain⟨w,hw,hwS⟩:=mem_closure_iff_nhds.1 hx _ hnb;have hd:DifferentiableOn ℂ (λp=>J (ex.symm p)) (sR (ex x) ρ):=by
   rw[hex]at hρt⊢;exact(d5 hJ x).mono hρt
  have h2:=w6 sT (zK _ _) hd hw.2 (λv=>by
   have h3:Tendsto (λζ:ℂ=>ex.symm (ex w+ζ•v)) (𝓝 0) (𝓝 w):=by
    have h4:ContinuousAt ex.symm (ex w+(0:ℂ)•v):=by rw[zX,zV];exact ex.continuousAt_symm (ex.map_source hw.1)
    have h5:=jP (f:=λζ:ℂ=>ex w+ζ•v) h4 (w3 (ex w) v).continuousAt;have h6:ex.symm (ex w+(0:ℂ)•v)=w:=by rw[zX,zV,ex.left_inv hw.1]
    have h7:=h5.tendsto;simp only[qG]at h7;rw[h6]at h7;exact h7
   exact h3.eventually hwS);filter_upwards[hnb]with y hy;have h3:=h2 _ hy.2;change J (ex.symm (ex y))=0 at h3;rwa[ex.left_inv hy.1]at h3
 have h2:=(show IsClopen {z:G| ∀ᶠy in 𝓝 z,J y=0} from⟨hcl,hop⟩).connectedComponent_subset h0;rw[←connectedComponent_eq hz]at h2;exact h1 (h2 aJ2).self_of_nhds
lemma B5{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)){J:G->ℂ}(hJ:a0 n J){x:G}(hx:¬∀ᶠy in 𝓝 x,J y=0):∃v:V n,¬∀ᶠζ in 𝓝 (0:ℂ),J (x*e.symm (e 1+ζ•v))=0:=by
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;by_contra hcon
 push Not at hcon
 obtain⟨ρ,hρ,hρt⟩:=tF.mem_iff.1 (e.open_target.mem_nhds h1t);have h2:=w6 sT (zK _ _) ((A0 hJ e he x).mono hρt) (sU hρ) hcon;refine hx ?_;filter_upwards[B3 h1s x (sW _ hρ)]with y hy;have h3:=h2 _ hy.2;change J (x*e.symm (e (x⁻¹*y)))=0 at h3;rwa[e.left_inv hy.1,yN]at h3
variable[T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G]
lemma B6(μ:Measure G)[μ.IsHaarMeasure]{J:G->ℂ}(hJ:a0 n J)(hJ0:∀x,¬∀ᶠy in 𝓝 x,J y=0):μ {x| J x=0}=0:=by
 obtain⟨e,he⟩:∃e:OpenPartialHomeomorph G (V n),e=chartAt (V n) (1:G):=⟨_,rfl⟩;have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;obtain⟨P,hPo,h1P,hPt,hPβ,c,hc0,hct,hc⟩:=y5 μ he;refine measure_null_of_locally_null _ λx _=>?_;obtain⟨v,hv⟩:=B5 he hJ (hJ0 x);obtain⟨δ,hδ,hδt,hδ0⟩:=w8 e.open_target (A0 hJ e he x) h1t hv;obtain⟨N,hNs,hNo,hxN⟩:=aJ3.1 (B3 h1s x (zJ (hPo.mem_nhds h1P) (sW (e 1) hδ)));refine⟨N∩{x| J x=0},zJ (xZ (hNo.mem_nhds hxN)) aH1,?_⟩;have hZ:MeasurableSet (N∩{x| J x=0}):=hNo.measurableSet.inter (isClosed_eq hJ.continuous wX).measurableSet;obtain⟨F,hF⟩:∃F:G->ENNReal,F=(N∩{x| J x=0}).indicator 1:=⟨_,rfl⟩;have hFm:Measurable F:=by rw[hF];exact aG6.indicator hZ
 rw[←aG7 hZ,←hF,←aG2 F x,hc (λy=>F (x*y)) (hFm.comp (measurable_const_mul x)) (λy hy=>?_)]
 ·rw[aI0 (g:=λ_=>0) hPo.measurableSet ?_]
  ·simp
  ·filter_upwards[aH4.1 hδ0]with p hp hpP;have h2:x*e.symm p∉N∩{x| J x=0}:=by
    rintro⟨h3,h4⟩;have h5:=(hNs h3).2.2;rw[aI7,e.right_inv (hPt hpP)]at h5;exact hp ⟨h5,h4⟩
   simp only[hF,xL h2,aA5]
 ·rw[hF];refine xL (λh=>hy ?_) _;have h3:=hNs h.1;rw[aI8,aI7]at h3;exact⟨e y,h3.2.1,e.left_inv h3.1⟩
end
section
variable {n:ℕ}
lemma B7(j:Fin n){u v:V n->ℂ}{p:V n}(hu:DifferentiableAt ℝ u p)(hv:DifferentiableAt ℝ v p):WD j (λq=>u q*v q) p=WD j u p*v p+u p*WD j v p:=by
 unfold WD;rw[fderiv_fun_mul hu hv];simp only[aJ4,aJ5,xG];ring
lemma B8(j:Fin n){u v:V n->ℂ}{p:V n}(hu:DifferentiableAt ℝ u p)(hv:DifferentiableAt ℝ v p):v5 j (λq=>u q*v q) p=v5 j u p*v p+u p*v5 j v p:=by
 unfold v5;rw[fderiv_fun_mul hu hv];simp only[aJ4,aJ5,xG];ring
lemma B9(j:Fin n){u v:V n->ℂ}{p:V n}(hu:DifferentiableAt ℝ u p)(hv:DifferentiableAt ℝ v p):v5 j (λq=>u q-v q) p=v5 j u p-v5 j v p:=by
 unfold v5;rw[fderiv_fun_sub hu hv];simp only[sub_apply];ring
lemma C4{u:V n->ℂ}{p:V n}(hu:DifferentiableAt ℝ u p)(v:V n):fderiv ℝ (λq=>conj (u q)) p v=conj (fderiv ℝ u p v):=by
 have h:HasFDerivAt (λq=>conj (u q)) ((iM:ℂ→L[ℝ] ℂ).comp (fderiv ℝ u p)) p:=(iM:ℂ→L[ℝ] ℂ).hasFDerivAt.comp p hu.hasFDerivAt;rw[h.fderiv];rfl
lemma C5(j:Fin n){u:V n->ℂ}{p:V n}(hu:DifferentiableAt ℝ u p):WD j (λq=>conj (u q)) p=conj (v5 j u p):=by
 unfold WD v5;rw[C4 hu,C4 hu];have h2:conj (2:ℂ)=2:=by exact_mod_cast iN 2
 simp[sub_eq_add_neg,h2]
lemma C6(j:Fin n){u:V n->ℂ}{p:V n}(hu:DifferentiableAt ℝ u p):v5 j (λq=>conj (u q)) p=conj (WD j u p):=by
 unfold WD v5;rw[C4 hu,C4 hu];have h2:conj (2:ℂ)=2:=by exact_mod_cast iN 2
 simp[sub_eq_add_neg,h2]
lemma C7{φ:V n->ℝ}{p:V n}(hφ:DifferentiableAt ℝ φ p)(v:V n):fderiv ℝ (λq=>((vA (-φ q):ℝ):ℂ)) p v=
 -(fderiv ℝ (λq=>((φ q:ℝ):ℂ)) p v)*((vA (-φ p):ℝ):ℂ):=by
 have h1:HasFDerivAt (λq=>((φ q:ℝ):ℂ)) ((iO:ℝ→L[ℝ] ℂ).comp (fderiv ℝ φ p)) p:=(iO:ℝ→L[ℝ] ℂ).hasFDerivAt.comp p hφ.hasFDerivAt;have h2:HasFDerivAt (λq=>((vA (-φ q):ℝ):ℂ)) ((iO:ℝ→L[ℝ] ℂ).comp (vA (-φ p)•(-fderiv ℝ φ p))) p:=(iO:ℝ→L[ℝ] ℂ).hasFDerivAt.comp p hφ.hasFDerivAt.neg.exp;rw[h1.fderiv,h2.fderiv];simp only[kG,aJ5,neg_apply,xG,iP];push_cast;ring
lemma C8(j:Fin n){φ:V n->ℝ}{p:V n}(hφ:DifferentiableAt ℝ φ p):WD j (λq=>((vA (-φ q):ℝ):ℂ)) p=
 -(WD j (λq=>((φ q:ℝ):ℂ)) p)*((vA (-φ p):ℝ):ℂ):=by
 unfold WD;rw[C7 hφ,C7 hφ];ring
lemma C9(j:Fin n){φ:V n->ℝ}{p:V n}(hφ:DifferentiableAt ℝ φ p):v5 j (λq=>((vA (-φ q):ℝ):ℂ)) p=
 -(v5 j (λq=>((φ q:ℝ):ℂ)) p)*((vA (-φ p):ℝ):ℂ):=by
 unfold v5;rw[C7 hφ,C7 hφ];ring
lemma D0(j:Fin n){u v:V n->ℂ}{p:V n}(h:u=ᶠ[𝓝 p]v):WD j u p=WD j v p:=by
 unfold WD;rw[h.fderiv_eq]
lemma D1(j:Fin n){u v:V n->ℂ}{p:V n}(h:u=ᶠ[𝓝 p]v):v5 j u p=v5 j v p:=by
 unfold v5;rw[h.fderiv_eq]
lemma D2{u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p):DifferentiableAt ℝ (fderiv ℝ u) p:=(hu.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
lemma D3{u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p)(v:V n):HasFDerivAt (λq=>fderiv ℝ u q v) ((kH ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) p)) p:=(kH ℝ ℂ v).hasFDerivAt.comp p (D2 hu).hasFDerivAt
lemma D4{u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p)(v w:V n):fderiv ℝ (fderiv ℝ u) p v w=fderiv ℝ (fderiv ℝ u) p w v:=(hu.isSymmSndFDerivAt (by simp)).eq v w
lemma D5(j:Fin n){u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p):DifferentiableAt ℝ (WD j u) p:=by
 unfold WD;have h:DifferentiableAt ℝ (λq=>fderiv ℝ u q (tY j 1)
  -iI*fderiv ℝ u q (tY j iI)) p:=((D3 hu _).differentiableAt).fun_sub ((D3 hu _).differentiableAt.const_mul _);simpa only[aD1]using h.mul_const (2⁻¹:ℂ)
lemma D6(j:Fin n){u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p):DifferentiableAt ℝ (v5 j u) p:=by
 unfold v5;have h:DifferentiableAt ℝ (λq=>fderiv ℝ u q (tY j 1)+iI*fderiv ℝ u q (tY j iI)) p:=((D3 hu _).differentiableAt).fun_add ((D3 hu _).differentiableAt.const_mul _);simpa only[aD1]using h.mul_const (2⁻¹:ℂ)
lemma D7(j:Fin n){u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p)(w:V n):fderiv ℝ (WD j u) p w=(fderiv ℝ (fderiv ℝ u) p w (tY j 1)
 -iI*fderiv ℝ (fderiv ℝ u) p w (tY j iI))/2:=by
 have h:=(((D3 hu (tY j 1))).sub ((D3 hu (tY j iI)).const_mul iI)).mul_const (2⁻¹:ℂ);have e:WD j u=λq=>(fderiv ℝ u q (tY j 1)
  -iI*fderiv ℝ u q (tY j iI))*2⁻¹:=by funext q;simp[WD,aD1]
 rw[e];refine(congrArg (λL=>L w) h.fderiv).trans ?_;simp;ring
lemma D8(j:Fin n){u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p)(w:V n):fderiv ℝ (v5 j u) p w=(fderiv ℝ (fderiv ℝ u) p w (tY j 1)+iI*fderiv ℝ (fderiv ℝ u) p w (tY j iI))/2:=by
 have h:=(((D3 hu (tY j 1))).add ((D3 hu (tY j iI)).const_mul iI)).mul_const (2⁻¹:ℂ);have e:v5 j u=λq=>(fderiv ℝ u q (tY j 1)+iI*fderiv ℝ u q (tY j iI))*2⁻¹:=by funext q;simp[v5,aD1]
 rw[e];refine(congrArg (λL=>L w) h.fderiv).trans ?_;simp;ring
lemma D9(j k:Fin n){u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p):WD k (v5 j u) p=v5 j (WD k u) p:=by
 have e1:WD k (v5 j u) p=(fderiv ℝ (v5 j u) p (tY k 1)
  -iI*fderiv ℝ (v5 j u) p (tY k iI))/2:=rfl;have e2:v5 j (WD k u) p=(fderiv ℝ (WD k u) p (tY j 1)+iI*fderiv ℝ (WD k u) p (tY j iI))/2:=rfl;rw[e1,e2,D8 j hu,D8 j hu,D7 k hu,D7 k hu,D4 hu (tY k 1) (tY j 1),D4 hu (tY k 1) (tY j iI),D4 hu (tY k iI) (tY j 1),D4 hu (tY k iI) (tY j iI)];ring
noncomputable def E0(φ:V n->ℝ)(j:Fin n)(u:V n->ℂ)(p:V n):ℂ:=WD j u p-WD j (λq=>((φ q:ℝ):ℂ)) p*u p
theorem E2(φ:V n->ℝ)(j k:Fin n){A B:V n->ℂ}{p:V n}(hφ:ContDiffAt ℝ 2 φ p)(hA:ContDiffAt ℝ 2 A p)(hB:ContDiffAt ℝ 2 B p):WD j (λq=>A q*((vA (-φ q):ℝ):ℂ)*conj (E0 φ k B q)) p
 -v5 k (λq=>A q*((vA (-φ q):ℝ):ℂ)*conj (v5 j B q)) p=
 (E0 φ j A p*conj (E0 φ k B p)-v5 k A p*conj (v5 j B p)
   -WD j (v5 k (λq=>((φ q:ℝ):ℂ))) p*A p*conj (B p))*((vA (-φ p):ℝ):ℂ):=by
 have hΦ:ContDiffAt ℝ 2 (λq=>((φ q:ℝ):ℂ)) p:=iO.contDiff.contDiffAt.comp p hφ;have dφ:DifferentiableAt ℝ φ p:=hφ.differentiableAt (by norm_num);have dA:DifferentiableAt ℝ A p:=hA.differentiableAt (by norm_num);have dB:DifferentiableAt ℝ B p:=hB.differentiableAt (by norm_num);have dE:DifferentiableAt ℝ (λq=>((vA (-φ q):ℝ):ℂ)) p:=iO.differentiableAt.comp p dφ.neg.exp;have dAE:=dA.fun_mul dE;have dm:DifferentiableAt ℝ (λq=>WD k (λq=>((φ q:ℝ):ℂ)) q*B q) p:=(D5 k hΦ).fun_mul dB;have dC:DifferentiableAt ℝ (E0 φ k B) p:=by
  unfold E0;exact(D5 k hB).fun_sub dm
 have dD:=D6 j hB;have cj:∀{f:V n->ℂ},DifferentiableAt ℝ f p->DifferentiableAt ℝ (λq=>conj (f q)) p:=
  λhf=>(iM:ℂ→L[ℝ] ℂ).differentiableAt.comp p hf;have eC:v5 j (E0 φ k B) p=v5 j (WD k B) p
  -(v5 j (WD k (λq=>((φ q:ℝ):ℂ))) p*B p+WD k (λq=>((φ q:ℝ):ℂ)) p*v5 j B p):=by
  rw[←B8 j (D5 k hΦ) dB];exact B9 j (D5 k hB) dm
 have ek:(λq=>conj (WD k (λq=>((φ q:ℝ):ℂ)) q))=ᶠ[𝓝 p]v5 k (λq=>((φ q:ℝ):ℂ)):=by
  have:∀ᶠq in 𝓝 p,ContDiffAt ℝ 2 φ q:=hφ.eventually (by simp);filter_upwards[this]with q hq;have d:DifferentiableAt ℝ (λq=>((φ q:ℝ):ℂ)) q:=iO.differentiableAt.comp q (hq.differentiableAt (by norm_num));rw[←C6 k d];simp
 have eL:conj (v5 j (WD k (λq=>((φ q:ℝ):ℂ))) p)=WD j (v5 k (λq=>((φ q:ℝ):ℂ))) p:=by exact(C5 j (D5 k hΦ)).symm.trans (D0 j ek)
 have eb:v5 k (λq=>((φ q:ℝ):ℂ)) p=conj (WD k (λq=>((φ q:ℝ):ℂ)) p):=ek.eq_of_nhds.symm;rw[B7 j dAE (cj dC),B8 k dAE (cj dD),B7 j dA dE,B8 k dA dE,C5 j dC,C6 k dD,C8 j dφ,C9 k dφ,eC,D9 j k hB,eb];simp only[map_sub,map_add,map_mul,eL];unfold E0;simp only[map_sub,map_mul];ring
lemma E4(u:V n->ℂ)(hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)(v:V n):Integrable (λp=>fderiv ℝ u p v)/\∫p,fderiv ℝ u p v=0:=by
 have c1:Continuous (λp=>fderiv ℝ u p v):=(hu.continuous_fderiv (by norm_num)).clm_apply wX;have i1:Integrable (λp=>fderiv ℝ u p v):=by
  refine c1.integrable_of_hasCompactSupport ?_;exact(hc.fderiv ℝ).comp_left (g:=λL:V n→L[ℝ] ℂ=>L v) (by simp)
 refine⟨i1,?_⟩;have h:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=(volume:Measure (V n))) (f:=λ_:V n=>(1:ℂ)) (g:=u) (v:=v) (by simp) (by simpa using i1) (by simpa using hu.continuous.integrable_of_hasCompactSupport hc) (λx _=>zG _) (λx _=>hu.differentiable (by norm_num) x);simpa using h
theorem E5(j:Fin n)(u:V n->ℂ)(hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u):Integrable (WD j u)/\∫p,WD j u p=0:=by
 obtain⟨a1,a2⟩:=E4 u hu hc (tY j 1);obtain⟨b1,b2⟩:=E4 u hu hc (tY j iI);refine⟨(a1.sub (b1.const_mul _)).div_const _,?_⟩;unfold WD;rw[aJ6,aJ7 a1 (b1.const_mul _),aJ1,a2,b2];simp
theorem E6(j:Fin n)(u:V n->ℂ)(hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u):Integrable (v5 j u)/\∫p,v5 j u p=0:=by
 obtain⟨a1,a2⟩:=E4 u hu hc (tY j 1);obtain⟨b1,b2⟩:=E4 u hu hc (tY j iI);refine⟨(a1.add (b1.const_mul _)).div_const _,?_⟩;unfold v5;rw[aJ6,aJ8 a1 (b1.const_mul _),aJ1,a2,b2];simp
lemma E7(d:Fin n->ℂ)(D L:Fin n->Fin n->ℂ)(a:Fin n->ℂ):∑j,∑k,(d j*conj (d k)-D k j*conj (D j k)-L j k*a j*conj (a k))=
 ((‖∑j,d j‖^2+(1/2:ℝ)*∑j,∑k,‖D j k-D k j‖^2
   -∑j,∑k,‖D k j‖^2:ℝ):ℂ)-∑j,∑k,L j k*a j*conj (a k):=by
 have e1:∑j,∑k,d j*conj (d k)=((‖∑j,d j‖^2:ℝ):ℂ):=by
  push_cast;rw[←iQ,map_sum,pS]
 have e2:∑j,∑k,D k j*conj (D j k)=∑j,∑k,D j k*conj (D k j):=pT;have e3:∑j,∑k,D k j*conj (D k j)=∑j,∑k,D j k*conj (D j k):=pT;simp only[pC];rw[e1];push_cast;simp only[←iQ,map_sub];have e4:∑j,∑k,(D j k-D k j)*(conj (D j k)-conj (D k j))=2*∑j,∑k,D k j*conj (D k j)-2*∑j,∑k,D k j*conj (D j k):=by
  have:∀j k,(D j k-D k j)*(conj (D j k)-conj (D k j))=D j k*conj (D j k)+D k j*conj (D k j)-D j k*conj (D k j)
   -D k j*conj (D j k):=λj k=>by ring
  simp only[this,pC,pU];rw[e2,e3];ring
 rw[e4];ring
lemma E8{ι:Type*}(s:Finset ι)(j:Fin n){u:ι->V n->ℂ}{p:V n}(hu:∀i∈s,DifferentiableAt ℝ (u i) p):WD j (λq=>∑i∈s,u i q) p=∑i∈s,WD j (u i) p:=by
 unfold WD;rw[fderiv_fun_sum hu];simp only[sum_apply];rw[pO,←pC,pV]
lemma E9{ι:Type*}(s:Finset ι)(j:Fin n){u:ι->V n->ℂ}{p:V n}(hu:∀i∈s,DifferentiableAt ℝ (u i) p):v5 j (λq=>∑i∈s,u i q) p=∑i∈s,v5 j (u i) p:=by
 unfold v5;rw[fderiv_fun_sum hu];simp only[sum_apply];rw[pO,←pU,pV]
lemma F0(k:Fin n){S:V n->ℝ}{q:V n}(hS:DifferentiableAt ℝ S q){f:ℝ->ℝ}{f':ℝ}(hf:HasDerivAt f f' (S q)):v5 k (λq=>((f (S q):ℝ):ℂ)) q=v5 k (λq=>((S q:ℝ):ℂ)) q*(f':ℂ)/\WD k (λq=>((f (S q):ℝ):ℂ)) q=WD k (λq=>((S q:ℝ):ℂ)) q*(f':ℂ):=by
 have h1:HasFDerivAt (λq=>((S q:ℝ):ℂ)) ((iO:ℝ→L[ℝ] ℂ).comp (fderiv ℝ S q)) q:=(iO:ℝ→L[ℝ] ℂ).hasFDerivAt.comp q hS.hasFDerivAt;have h2:HasFDerivAt (λq=>((f (S q):ℝ):ℂ)) ((iO:ℝ→L[ℝ] ℂ).comp (f'•fderiv ℝ S q)) q:=(iO:ℝ→L[ℝ] ℂ).hasFDerivAt.comp q (hf.comp_hasFDerivAt q hS.hasFDerivAt);unfold v5 WD;rw[h1.fderiv,h2.fderiv];simp only[kG,aJ5,xG,iP];push_cast;constructor<;>ring
lemma F4(X:Fin n->Fin n->ℂ)(Y Z v w:Fin n->ℂ)(s t:ℂ):∑j,∑k,(X j k*s-Y k*Z j*t)*v j*w k=(∑j,∑k,X j k*v j*w k)*s-(∑j,Z j*v j)*(∑k,Y k*w k)*t:=by
 rw[pS];simp only[pP,←pC];refine pF rfl λj _=>pF rfl λk _=>?_;ring
theorem F5{m:ℕ}(c:ℝ)(hc:0<c)(a:Fin m->V n->ℂ)(p:V n)(ha:∀i,∀ᶠq in 𝓝 p,ContDiffAt ℝ 2 (a i) q)(hh:∀i k,v5 k (a i)=ᶠ[𝓝 p]λ_=>0)(v:Fin n->ℂ):∑j,∑k,WD j (v5 k (λq=>((vB (c+∑i,‖a i q‖^2):ℝ):ℂ))) p*v j*conj (v k)=
 (((∑i,‖∑j,WD j (a i) p*v j‖^2)/(c+∑i,‖a i p‖^2)
   -‖∑i,(∑j,WD j (a i) p*v j)*conj (a i p)‖^2/(c+∑i,‖a i p‖^2)^2:ℝ):ℂ):=by
 let S:V n->ℝ:=λq=>c+∑i,‖a i q‖^2;have Spos:∀q,0<S q:=λq=>by positivity
 have cj:∀{f:V n->ℂ}{q},DifferentiableAt ℝ f q->DifferentiableAt ℝ (λq=>conj (f q)) q:=
  λhf=>(iM:ℂ→L[ℝ] ℂ).differentiableAt.comp _ hf;have Sc:∀q,((S q:ℝ):ℂ)=(c:ℂ)+∑i,a i q*conj (a i q):=by
  intro q;simp only[S,iQ];push_cast;rfl
 have Sd:∀q,(∀i,ContDiffAt ℝ 2 (a i) q)->DifferentiableAt ℝ S q:=by
  intro q hq;exact(zG c).add (kW λi _=>
   ((hq i).differentiableAt (by norm_num)).norm_sq ℝ)
 have WcD:∀j q,WD j (λ_:V n=>(c:ℂ)) q=0:=λj q=>by simp[WD]
 have WcDb:∀j q,v5 j (λ_:V n=>(c:ℂ)) q=0:=λj q=>by simp[v5]
 have addD:∀j{u:V n->ℂ}{q},DifferentiableAt ℝ u q->WD j (λq=>(c:ℂ)+u q) q=WD j u q:=by
  intro j u q hu;unfold WD;rw[aJ9]
 have addDb:∀j{u:V n->ℂ}{q},DifferentiableAt ℝ u q->v5 j (λq=>(c:ℂ)+u q) q=v5 j u q:=by
  intro j u q hu;unfold v5;rw[aJ9]
 have hall:∀ᶠq in 𝓝 p,(∀i,ContDiffAt ℝ 2 (a i) q)/\∀i k,v5 k (a i) q=0:=(aK0.2 ha).and (aK0.2 λi=>aK0.2 λk=>hh i k);have SWDb:∀q,(∀i,ContDiffAt ℝ 2 (a i) q)->(∀i k,v5 k (a i) q=0)->∀k,v5 k (λq=>((S q:ℝ):ℂ)) q=∑i,a i q*conj (WD k (a i) q):=by
  intro q h1 h2 k;have d:=λi=>(h1 i).differentiableAt (by norm_num);simp only[Sc];rw[addDb k (kW λi _=>(d i).fun_mul (cj (d i))),E9 _ _ λi _=>(d i).fun_mul (cj (d i))];refine pF rfl λi _=>?_;rw[B8 k (d i) (cj (d i)),h2 i k,C6 k (d i),aG9,zI]
 have SWD:∀j,WD j (λq=>((S q:ℝ):ℂ)) p=∑i,WD j (a i) p*conj (a i p):=by
  intro j;obtain⟨h1,h2⟩:=hall.self_of_nhds;have d:=λi=>(h1 i).differentiableAt (by norm_num);simp only[Sc];rw[addD j (kW λi _=>(d i).fun_mul (cj (d i))),E8 _ _ λi _=>(d i).fun_mul (cj (d i))];refine pF rfl λi _=>?_;rw[B7 j (d i) (cj (d i)),C5 j (d i),h2 i j,zN,aA5,zV]
 have L1:∀k,v5 k (λq=>((vB (S q):ℝ):ℂ))=ᶠ[𝓝 p]
  λq=>(∑i,a i q*conj (WD k (a i) q))*(((S q)⁻¹:ℝ):ℂ):=by
  intro k;filter_upwards[hall]with q hq;rw[(F0 k (Sd q hq.1) (vC (Spos q).ne')).1,SWDb q hq.1 hq.2 k]
 obtain⟨h1,h2⟩:=hall.self_of_nhds;have d:=λi=>(h1 i).differentiableAt (by norm_num);have L2:∀j k,WD j (v5 k (λq=>((vB (S q):ℝ):ℂ))) p=(∑i,WD j (a i) p*conj (WD k (a i) p))*(((S p)⁻¹:ℝ):ℂ)
  -(∑i,a i p*conj (WD k (a i) p))*(∑i,WD j (a i) p*conj (a i p))*(((S p^2)⁻¹:ℝ):ℂ):=by
  intro j k;have dt:∀i,DifferentiableAt ℝ (λq=>a i q*conj (WD k (a i) q)) p:=λi=>
   (d i).fun_mul (cj (D5 k (h1 i)));have di:DifferentiableAt ℝ (λq=>(((S q)⁻¹:ℝ):ℂ)) p:=iO.differentiableAt.comp p ((Sd p h1).fun_inv (Spos p).ne');rw[D0 j (L1 k),B7 j (kW λi _=>dt i) di,E8 _ _ λi _=>dt i,(F0 j (Sd p h1) (hasDerivAt_inv (Spos p).ne')).2,SWD j];have:∀i,WD j (λq=>a i q*conj (WD k (a i) q)) p=WD j (a i) p*conj (WD k (a i) p):=by
   intro i;rw[B7 j (d i) (cj (D5 k (h1 i))),C5 j (D5 k (h1 i)),
    ←D9 j k (h1 i),D0 k (hh i j)];simp[WD]
  simp only[this];push_cast;ring
 have L3:∀j k,WD j (v5 k (λq=>((vB (c+∑i,‖a i q‖^2):ℝ):ℂ))) p=(∑i,WD j (a i) p*conj (WD k (a i) p))*(((S p)⁻¹:ℝ):ℂ)
  -(∑i,a i p*conj (WD k (a i) p))*(∑i,WD j (a i) p*conj (a i p))*(((S p^2)⁻¹:ℝ):ℂ):=L2;simp only[L3];let A:Fin m->ℂ:=λi=>∑j,WD j (a i) p*v j;have T1:∑i,A i*conj (A i)=∑j,∑k,(∑i,WD j (a i) p*conj (WD k (a i) p))*v j*conj (v k):=by
  simp only[A,map_sum,map_mul,pS];simp only[pP];rw[pT];refine pF rfl λj _=>?_;rw[pT];refine pF rfl λk _=>pF rfl λi _=>?_;ring
 have T2:(∑i,A i*conj (a i p))=∑j,(∑i,WD j (a i) p*conj (a i p))*v j:=by
  simp only[A,pP];rw[pT];refine pF rfl λj _=>pF rfl λi _=>?_;ring
 have T3:conj (∑i,A i*conj (a i p))=∑k,(∑i,a i p*conj (WD k (a i) p))*conj (v k):=by
  rw[T2,map_sum];refine pF rfl λk _=>?_;rw[map_mul,map_sum];congr 1;refine pF rfl λi _=>?_;rw[map_mul,iR,mul_comm]
 have goal:((((∑i,‖A i‖^2)/S p-‖∑i,A i*conj (a i p)‖^2/S p^2:ℝ)):ℂ)=(∑i,A i*conj (A i))*(((S p)⁻¹:ℝ):ℂ)
  -(∑i,A i*conj (a i p))*conj (∑i,A i*conj (a i p))*(((S p^2)⁻¹:ℝ):ℂ):=by
  simp only[iQ];push_cast;ring
 refine Eq.trans ?_ goal.symm;rw[T1,T3,T2];exact F4 _ _ _ _ _ _ _
theorem F6{m:ℕ}(c:ℝ)(hc:0<c)(a:Fin m->V n->ℂ)(p:V n)(ha:∀i,∀ᶠq in 𝓝 p,ContDiffAt ℝ 2 (a i) q)(hh:∀i k,v5 k (a i)=ᶠ[𝓝 p]λ_=>0)(v:Fin n->ℂ):c*(∑i,‖∑j,WD j (a i) p*v j‖^2)/(c+∑i,‖a i p‖^2)^2<=
 (∑j,∑k,WD j (v5 k (λq=>((vB (c+∑i,‖a i q‖^2):ℝ):ℂ))) p*v j*conj (v k)).re:=by
 rw[F5 c hc a p ha hh v,iS];have hS:0<c+∑i,‖a i p‖^2:=by positivity
 have cs:‖∑i,(∑j,WD j (a i) p*v j)*conj (a i p)‖^2<=(∑i,‖∑j,WD j (a i) p*v j‖^2)*∑i,‖a i p‖^2:=by
  have h1:‖∑i,(∑j,WD j (a i) p*v j)*conj (a i p)‖<=∑i,‖∑j,WD j (a i) p*v j‖*‖a i p‖:=by
   refine(aC9 _ _).trans (yV ?_);refine pF rfl λi _=>?_;rw[zE,RCLike.norm_conj]
  exact(aB0 (wT _) h1 2).trans (pI _ _ _)
 rw[div_sub_div _ _ hS.ne' (pow_pos hS 2).ne',aK1 (pow_pos hS 2) (by positivity)];have:=yZ cs (pow_pos hS 3).le;nlinarith[this]
end
section
open Classical in
noncomputable def F7{n:ℕ}{G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)(x:G):OpenPartialHomeomorph G (V n):=
 if h:x∈fl.U then(fl.loc x h).choose else chartAt (V n) x
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma F8{x:G}(hx:x∈fl.U):x∈(F7 fl x).source/\(F7 fl x).source⊆fl.U/\(∀y∈(F7 fl x).source,(F7 fl x) y=fl.g y)/\
 (∀f:G->ℂ,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f (F7 fl x).source↔DifferentiableOn ℂ (f∘(F7 fl x).symm) (F7 fl x).target)/\
 (∀s⊆(F7 fl x).source,MeasurableSet s->∀q:G->ENNReal,Measurable q->∫⁻y in s,q y*‖fl.J y‖ₑ^2∂μ=∫⁻p in(F7 fl x) '' s,q ((F7 fl x).symm p)∂volume):=by
 have e:F7 fl x=(fl.loc x hx).choose:=by simp[F7,hx]
 rw[e];exact(fl.loc x hx).choose_spec
omit[Group G][ChartedSpace (V n) G][MeasurableSpace G] in
lemma F9{g:G->V n}{e e':OpenPartialHomeomorph G (V n)}(he:∀y∈e.source,e y=g y)(he':∀y∈e'.source,e' y=g y){y:G}(hy:y∈e.source)(hy':y∈e'.source):e.symm=ᶠ[𝓝 (g y)]e'.symm:=by
 have h1:g y∈e.target:=by rw[←he y hy];exact e.map_source hy
 have h2:e.symm (g y)=y:=by rw[←he y hy];exact e.left_inv hy
 have h3:∀ᶠq in 𝓝 (g y),e.symm q∈e'.source:=by
  refine(e.continuousAt_symm h1).eventually ?_;rw[h2];exact e'.open_source.mem_nhds hy'
 filter_upwards[h3,e.open_target.mem_nhds h1]with q hq hq';have h4:e' (e.symm q)=q:=by rw[he' _ hq,←he _ (e.map_target hq'),e.right_inv hq']
 rw[←h4,e'.left_inv hq,h4]
noncomputable def G0(j:Fin n)(u:G->ℂ):G->ℂ:=fl.U.indicator λx=>WD j (u∘(F7 fl x).symm) (fl.g x)
noncomputable def G1(j:Fin n)(u:G->ℂ):G->ℂ:=fl.U.indicator λx=>v5 j (u∘(F7 fl x).symm) (fl.g x)
def G2(m:WithTop ℕ∞)(u:G->ℂ):Prop:=∀x∈fl.U,ContDiffAt ℝ m (u∘(F7 fl x).symm) (fl.g x)
noncomputable def G3:Measure G:=μ.withDensity λx=>‖fl.J x‖ₑ^2
lemma G4(u:G->ℂ){x y:G}(hx:x∈fl.U)(hy:y∈(F7 fl x).source):(u∘(F7 fl y).symm)=ᶠ[𝓝 (fl.g y)](u∘(F7 fl x).symm):=by
 have s1:=F8 fl hx;have s2:=F8 fl (s1.2.1 hy);filter_upwards[F9 s2.2.2.1 s1.2.2.1 s2.1 hy]with q hq;simp[hq]
lemma G5(j:Fin n)(u:G->ℂ){x y:G}(hx:x∈fl.U)(hy:y∈(F7 fl x).source):G0 fl j u y=WD j (u∘(F7 fl x).symm) (fl.g y):=by
 have hyU:=(F8 fl hx).2.1 hy;rw[G0,xK hyU];exact D0 j (G4 fl u hx hy)
lemma G6(j:Fin n)(u:G->ℂ){x y:G}(hx:x∈fl.U)(hy:y∈(F7 fl x).source):G1 fl j u y=v5 j (u∘(F7 fl x).symm) (fl.g y):=by
 have hyU:=(F8 fl hx).2.1 hy;rw[G1,xK hyU];exact D1 j (G4 fl u hx hy)
lemma G7{x q}(hx:x∈fl.U)(hq:q∈(F7 fl x).target):fl.g ((F7 fl x).symm q)=q:=by rw[←(F8 fl hx).2.2.1 _ ((F7 fl x).map_target hq),(F7 fl x).right_inv hq]
lemma G8{x y}(hx:x∈fl.U)(hy:y∈(F7 fl x).source):fl.g y∈(F7 fl x).target:=by rw[←(F8 fl hx).2.2.1 _ hy];exact(F7 fl x).map_source hy
lemma G9{x y}(hx:x∈fl.U)(hy:y∈(F7 fl x).source):(F7 fl x).symm (fl.g y)=y:=by rw[←(F8 fl hx).2.2.1 _ hy];exact(F7 fl x).left_inv hy
lemma H0(j:Fin n)(u:G->ℂ){x:G}(hx:x∈fl.U):∀q∈(F7 fl x).target,(G0 fl j u∘(F7 fl x).symm) q=WD j (u∘(F7 fl x).symm) q:=by
 intro q hq;have h:=G5 fl j u hx ((F7 fl x).map_target hq);rw[G7 fl hx hq]at h;exact h
lemma H3(j:Fin n)(u:G->ℂ){x:G}(hx:x∈fl.U):∀q∈(F7 fl x).target,(G1 fl j u∘(F7 fl x).symm) q=v5 j (u∘(F7 fl x).symm) q:=by
 intro q hq;have h:=G6 fl j u hx ((F7 fl x).map_target hq);rw[G7 fl hx hq]at h;exact h
lemma H5{m:WithTop ℕ∞}{u:G->ℂ}(hu:G2 fl m u){x:G}(hx:x∈fl.U):∀q∈(F7 fl x).target,ContDiffAt ℝ m (u∘(F7 fl x).symm) q:=by
 intro q hq;have hy:=(F7 fl x).map_target hq;have h:=hu _ ((F8 fl hx).2.1 hy);have h2:=h.congr_of_eventuallyEq (G4 fl u hx hy).symm;rwa[G7 fl hx hq]at h2
lemma H8:Continuous fl.g:=aK2 λj=>(fl.holg j).continuous
lemma H9[OpensMeasurableSpace G]{x:G}(hx:x∈fl.U):((G3 fl).restrict (F7 fl x).source).map fl.g=volume.restrict (F7 fl x).target:=by
 have s:=F8 fl hx;have mg:Measurable fl.g:=(H8 fl).measurable;have ms:MeasurableSet (F7 fl x).source:=(F7 fl x).open_source.measurableSet;ext t ht;rw[sJ mg ht,sP (mg ht),sP ht,G3,aK3 _ ((mg ht).inter ms)];have h:=s.2.2.2.2 (fl.g⁻¹' t∩(F7 fl x).source) aK4 ((mg ht).inter ms) (λ_=>1) yX;simp only[one_mul]at h;rw[h,setLIntegral_one];congr 1;ext q;constructor
 ·rintro⟨y,⟨hy1,hy2⟩,rfl⟩;refine⟨?_,(F7 fl x).map_source hy2⟩;rw[s.2.2.1 y hy2];exact hy1
 ·rintro⟨hq1,hq2⟩;refine⟨(F7 fl x).symm q,⟨?_,(F7 fl x).map_target hq2⟩,(F7 fl x).right_inv hq2⟩;show fl.g _∈t;rwa[G7 fl hx hq2]
structure I0(P:(V n->ℂ)->V n->ℂ):Prop where
 congr:∀(u v:V n->ℂ)(p:V n),u=ᶠ[𝓝 p]v->P u p=P v p
 zero:∀p,P (λ_=>0) p=0
 add:∀(u v:V n->ℂ)(p:V n),DifferentiableAt ℝ u p->DifferentiableAt ℝ v p->
  P (λq=>u q+v q) p=P u p+P v p
 ibp:∀u:V n->ℂ,ContDiff ℝ 1 u->HasCompactSupport u->Integrable (P u)/\∫p,P u p=0
lemma I3(j:Fin n):I0 (WD j) where
 congr _ _ _ h:=D0 j h
 zero p:=by simp[WD]
 add u v p hu hv:=by
  unfold WD;rw[zL hu hv];simp only[aJ4];ring
 ibp:=E5 j
lemma I4(j:Fin n):I0 (v5 j) where
 congr _ _ _ h:=D1 j h
 zero p:=by simp[v5]
 add u v p hu hv:=by
  unfold v5;rw[zL hu hv];simp only[aJ4];ring
 ibp:=E6 j
noncomputable def I5(P:(V n->ℂ)->V n->ℂ)(u:G->ℂ):G->ℂ:=fl.U.indicator λx=>P (u∘(F7 fl x).symm) (fl.g x)
lemma I6{x:G}(hx:x∈fl.U):(F7 fl x).symm (fl.g x)=x:=G9 fl hx (F8 fl hx).1
lemma I7{x:G}(hx:x∈fl.U):Tendsto (F7 fl x).symm (𝓝 (fl.g x)) (𝓝 x):=by
 have h:=(F7 fl x).continuousAt_symm (G8 fl hx (F8 fl hx).1);have h2:=h.tendsto;rwa[I6 fl hx]at h2
lemma I8{u:G->ℂ}{x:G}(hx:x∈fl.U)(h:x∉tsupport u):(u∘(F7 fl x).symm)=ᶠ[𝓝 (fl.g x)]λ_=>0:=(I7 fl hx).eventually (notMem_tsupport_iff_eventuallyEq.1 h)
lemma I9{P:(V n->ℂ)->V n->ℂ}(hP:I0 P){u:G->ℂ}{x:G}(h:x∉tsupport u):I5 fl P u x=0:=by
 by_cases hx:x∈fl.U
 ·rw[I5,xK hx,hP.congr _ _ _ (I8 fl hx h),hP.zero]
 ·rw[I5,xL hx]
lemma J2[T2Space G]{x:G}(hx:x∈fl.U):∃(b:G->ℂ)(W:Set G),IsOpen W/\x∈W/\(∀y∈W,b y=1)/\G2 fl ∞ b/\IsCompact (tsupport b)/\tsupport b⊆(F7 fl x).source:=by
 have s:=F8 fl hx;obtain⟨r,hr,hrs⟩:=sS.mem_iff.1 ((F7 fl x).open_target.mem_nhds (G8 fl hx s.1));let f:ContDiffBump (fl.g x):=⟨r/2,r,by positivity,by linarith⟩;let b:G->ℂ:=(F7 fl x).source.indicator λy=>((f (fl.g y):ℝ):ℂ);have hK:IsCompact ((F7 fl x).symm '' sQ (fl.g x) r):=(xT _ _).image_of_continuousOn ((F7 fl x).continuousOn_symm.mono hrs);have hsup:tsupport b⊆(F7 fl x).symm '' sQ (fl.g x) r:=by
  refine aA1 ?_ hK.isClosed;intro y hy;have hy1:y∈(F7 fl x).source:=by
   by_contra h;exact hy (xL h _)
  have hy2:f (fl.g y)≠0:=by
   intro h;apply hy;simp only[b];rw[xK hy1,h,iT]
  refine⟨fl.g y,?_,G9 fl hx hy1⟩;by_contra h;apply hy2;exact f.zero_of_le_dist (aE8 (by simpa[f]using h))
 have hsup2:tsupport b⊆(F7 fl x).source:=by
  refine hsup.trans ?_;rintro _ ⟨q,hq,rfl⟩;exact(F7 fl x).map_target (hrs hq)
 refine⟨b,(F7 fl x).source∩fl.g⁻¹' sR (fl.g x) (r/2),(F7 fl x).open_source.inter (sT.preimage (H8 fl)),
  ⟨s.1,sU (by positivity)⟩,?_,?_,hK.of_isClosed_subset (isClosed_tsupport _) hsup,hsup2⟩
 ·rintro y ⟨hy1,hy2⟩;simp only[b];rw[xK hy1,f.one_of_mem_closedBall (sY hy2),iU]
 ·intro y hy;by_cases hy1:y∈(F7 fl x).source
  ·have h1:ContDiffAt ℝ ∞ (λq=>((f q:ℝ):ℂ)) (fl.g y):=iO.contDiff.contDiffAt.comp _ f.contDiff.contDiffAt;refine h1.congr_of_eventuallyEq ((G4 fl b hx hy1).trans ?_);filter_upwards[(F7 fl x).open_target.mem_nhds (G8 fl hx hy1)]with q hq;simp only[qI,b];rw[xK ((F7 fl x).map_target hq),G7 fl hx hq]
  ·exact zF.congr_of_eventuallyEq (I8 fl hy λh=>hy1 (hsup2 h))
lemma J3[T2Space G][OpensMeasurableSpace G]{P:(V n->ℂ)->V n->ℂ}(hP:I0 P){x:G}(hx:x∈fl.U)(u:G->ℂ)(hu:G2 fl 1 u)(hc:HasCompactSupport u)(hs:tsupport u⊆(F7 fl x).source):Integrable (I5 fl P u) (G3 fl)/\∫y,I5 fl P u y∂(G3 fl)=0:=by
 have s:=F8 fl hx;have mg:Measurable fl.g:=(H8 fl).measurable;have ms:MeasurableSet (F7 fl x).source:=(F7 fl x).open_source.measurableSet;have mt:MeasurableSet (F7 fl x).target:=(F7 fl x).open_target.measurableSet;let v:V n->ℂ:=(F7 fl x).target.indicator (u∘(F7 fl x).symm);have hK:IsCompact (fl.g '' tsupport u):=hc.isCompact.image (H8 fl);have hKt:fl.g '' tsupport u⊆(F7 fl x).target:=by
  rintro _ ⟨y,hy,rfl⟩;exact G8 fl hx (hs hy)
 have hvK:∀p,p∉fl.g '' tsupport u->v p=0:=by
  intro p hp;by_cases hpt:p∈(F7 fl x).target
  ·simp only[v];rw[xK hpt];by_contra h;exact hp ⟨(F7 fl x).symm p,subset_tsupport _ h,G7 fl hx hpt⟩
  ·exact xL hpt _
 have hv0:∀p,p∉(F7 fl x).target->v=ᶠ[𝓝 p]λ_=>0:=by
  intro p hp;filter_upwards[hK.isClosed.isOpen_compl.mem_nhds λh=>hp (hKt h)]with q hq;exact hvK q hq
 have hv1:∀p∈(F7 fl x).target,v=ᶠ[𝓝 p](u∘(F7 fl x).symm):=by
  intro p hp;filter_upwards[(F7 fl x).open_target.mem_nhds hp]with q hq;exact xK hq _
 have hvC:ContDiff ℝ 1 v:=by
  rw[contDiff_iff_contDiffAt];intro p;by_cases hp:p∈(F7 fl x).target
  ·exact(H5 fl hu hx p hp).congr_of_eventuallyEq (hv1 p hp)
  ·exact zF.congr_of_eventuallyEq (hv0 p hp)
 obtain⟨I1,I2⟩:=hP.ibp v hvC (HasCompactSupport.intro hK hvK);have key:∀y∈(F7 fl x).source,I5 fl P u y=P v (fl.g y):=by
  intro y hy;rw[I5,xK (s.2.1 hy)];exact hP.congr _ _ _ ((G4 fl u hx hy).trans (hv1 _ (G8 fl hx hy)).symm)
 have off:∀y,y∉(F7 fl x).source->I5 fl P u y=0:=λy hy=>
  I9 fl hP λh=>hy (hs h);have hm:=H9 fl hx;have J1:Integrable (P v) (((G3 fl).restrict (F7 fl x).source).map fl.g):=by rw[hm];exact I1.integrableOn
 constructor
 ·rw[←aK5 (s:=(F7 fl x).source) (λy hy=>by_contra λh=>hy (off y h))];have h1:=(integrable_map_measure J1.aestronglyMeasurable mg.aemeasurable).1 J1;exact h1.congr ((aI4 ms).mono λy hy=>(key y hy).symm)
 ·rw[←aK6 off,aK7 ms key,
   ←integral_map mg.aemeasurable J1.aestronglyMeasurable,hm,
   aK6,I2];intro p hp;rw[hP.congr _ _ _ (hv0 p hp),hP.zero]
theorem J4[T2Space G][OpensMeasurableSpace G]{P:(V n->ℂ)->V n->ℂ}(hP:I0 P)(u:G->ℂ)(hu:G2 fl 1 u)(hc:HasCompactSupport u)(hs:tsupport u⊆fl.U):Integrable (I5 fl P u) (G3 fl)/\∫y,I5 fl P u y∂(G3 fl)=0:=by
 have hb:∀x:G,∃(b:G->ℂ)(W:Set G),x∈fl.U->IsOpen W/\x∈W/\(∀y∈W,b y=1)/\G2 fl ∞ b/\IsCompact (tsupport b)/\tsupport b⊆(F7 fl x).source:=by
  intro x;by_cases hx:x∈fl.U
  ·obtain⟨b,W,h⟩:=J2 fl hx;exact⟨b,W,λ_=>h⟩
  ·exact⟨λ_=>0,∅,λh=>absurd h hx⟩
 choose b W hbW using hb;have main:∀t:Finset G,(∀x∈t,x∈fl.U)->∀u:G->ℂ,G2 fl 1 u->HasCompactSupport u->tsupport u⊆⋃x∈t,W x->Integrable (I5 fl P u) (G3 fl)/\∫y,I5 fl P u y∂(G3 fl)=0:=by
  classical
  intro t
  induction t using oZ with
  | empty=>
    intro _ u _ _ h;have h0:I5 fl P u=λ_=>0:=by
     funext y;exact I9 fl hP λhy=>by simpa using h hy
    rw[h0];simp
  | insert x t _ ih=>
    intro ht u hu hc h;obtain⟨oW,-,b1,bS,bK,bs⟩:=hbW x (ht x (pW x t));have hx:=ht x (pW x t);have bS1:G2 fl 1 (b x):=λy hy=>(bS y hy).of_le (by exact_mod_cast le_top);have S1:G2 fl 1 (λy=>b x y*u y):=λy hy=>(bS1 y hy).mul (hu y hy);have S2:G2 fl 1 (λy=>(1-b x y)*u y):=λy hy=>
     (zF.sub (bS1 y hy)).mul (hu y hy);have c1:HasCompactSupport (λy=>b x y*u y):=hc.mul_left;have c2:HasCompactSupport (λy=>(1-b x y)*u y):=hc.mul_left;obtain⟨i1,j1⟩:=J3 fl hP hx _ S1 c1 ((tsupport_mul_subset_left (f:=b x) (g:=u)).trans bs);have t2:tsupport (λy=>(1-b x y)*u y)⊆⋃z∈t,W z:=by
     intro y hy;have y1:y∈tsupport u:=(aK8 (f:=λy=>1-b x y) (g:=u)) hy;have y2:y∉W x:=by
      have:tsupport (λy=>(1-b x y)*u y)⊆(W x)ᶜ:=by
       refine aA1 ?_ oW.isClosed_compl;intro z hz hzW;apply hz;simp[b1 z hzW]
      exact this hy
     have y3:=h y1;simp only[pX,aC4,exists_prop]at y3⊢;obtain⟨z,rfl| hz,hzW⟩:=y3
     ·exact absurd hzW y2
     ·exact⟨z,hz,hzW⟩
    obtain⟨i2,j2⟩:=ih (λz hz=>ht z (pY hz)) _ S2 c2 t2;have e:I5 fl P u=λy=>I5 fl P (λy=>b x y*u y) y+I5 fl P (λy=>(1-b x y)*u y) y:=by
     funext y;by_cases hy:y∈fl.U
     ·simp only[I5];rw[xK hy,xK hy,xK hy];refine Eq.trans ?_ (hP.add _ _ _ ((S1 y hy).differentiableAt (by norm_num)) ((S2 y hy).differentiableAt (by norm_num)));refine hP.congr _ _ _ (oT λq=>?_);simp only[qI];ring
     ·simp only[I5];rw[xL hy,xL hy,xL hy,zV]
    rw[e];exact⟨i1.add i2,by rw[aJ8 i1 i2,j1,j2,zV]⟩
 obtain⟨t,ht1,ht2⟩:=hc.isCompact.elim_nhds_subcover W (λx hx=>(hbW x (hs hx)).1.mem_nhds (hbW x (hs hx)).2.1);exact main t (λx hx=>hs (ht1 x hx)) u hu hc ht2
lemma J5(j:Fin n){u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p):ContDiffAt ℝ 1 (WD j u) p:=by
 have h:∀v,ContDiffAt ℝ 1 (λp=>fderiv ℝ u p v) p:=λv=>
  (hu.fderiv_right (m:=1) (by norm_num)).clm_apply zF;unfold WD;exact((h _).sub (zF.mul (h _))).div_const 2
lemma J6(j:Fin n){u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p):ContDiffAt ℝ 1 (v5 j u) p:=by
 have h:∀v,ContDiffAt ℝ 1 (λp=>fderiv ℝ u p v) p:=λv=>
  (hu.fderiv_right (m:=1) (by norm_num)).clm_apply zF;unfold v5;exact((h _).add (zF.mul (h _))).div_const 2
lemma J7{x:G}(hx:x∈fl.U):∀ᶠq in 𝓝 (fl.g x),q∈(F7 fl x).target:=(F7 fl x).open_target.mem_nhds (G8 fl hx (F8 fl hx).1)
lemma J8(j:Fin n)(u:G->ℂ){x:G}(hx:x∈fl.U):(G0 fl j u∘(F7 fl x).symm)=ᶠ[𝓝 (fl.g x)]WD j (u∘(F7 fl x).symm):=(J7 fl hx).mono λq hq=>H0 fl j u hx q hq
lemma J9(j:Fin n)(u:G->ℂ){x:G}(hx:x∈fl.U):(G1 fl j u∘(F7 fl x).symm)=ᶠ[𝓝 (fl.g x)]v5 j (u∘(F7 fl x).symm):=(J7 fl hx).mono λq hq=>H3 fl j u hx q hq
lemma K3(j:Fin n){u:G->ℂ}(hu:G2 fl 2 u):G2 fl 1 (G0 fl j u):=λ_ hx=>
 (J5 j (hu _ hx)).congr_of_eventuallyEq (J8 fl j u hx)
lemma K4(j:Fin n){u:G->ℂ}(hu:G2 fl 2 u):G2 fl 1 (G1 fl j u):=λ_ hx=>
 (J6 j (hu _ hx)).congr_of_eventuallyEq (J9 fl j u hx)
noncomputable def K5(φ:G->ℝ)(j:Fin n)(u:G->ℂ)(x:G):ℂ:=G0 fl j u x-G0 fl j (λy=>((φ y:ℝ):ℂ)) x*u x
lemma K6(j:Fin n)(u:G->ℂ){x:G}(hx:x∈fl.U):G0 fl j u x=WD j (u∘(F7 fl x).symm) (fl.g x):=xK hx _
lemma K7(j:Fin n)(u:G->ℂ){x:G}(hx:x∈fl.U):G1 fl j u x=v5 j (u∘(F7 fl x).symm) (fl.g x):=xK hx _
lemma K8(φ:G->ℝ)(hφ:G2 fl 2 λy=>((φ y:ℝ):ℂ))(j k:Fin n){A B:G->ℂ}(hA:G2 fl 2 A)(hB:G2 fl 2 B){x:G}(hx:x∈fl.U):G0 fl j (λq=>A q*((vA (-φ q):ℝ):ℂ)*conj (K5 fl φ k B q)) x
 -G1 fl k (λq=>A q*((vA (-φ q):ℝ):ℂ)*conj (G1 fl j B q)) x=
 (K5 fl φ j A x*conj (K5 fl φ k B x)-G1 fl k A x*conj (G1 fl j B x)
   -G0 fl j (G1 fl k (λq=>((φ q:ℝ):ℂ))) x*A x*conj (B x))*((vA (-φ x):ℝ):ℂ):=by
 have hφ':ContDiffAt ℝ 2 (φ∘(F7 fl x).symm) (fl.g x):=iV.contDiff.contDiffAt.comp _ (hφ x hx);have h:=E2 (φ∘(F7 fl x).symm) j k hφ' (hA x hx) (hB x hx);have sx:=I6 fl hx;have e1:∀i(C:G->ℂ),K5 fl φ i C x=E0 (φ∘(F7 fl x).symm) i (C∘(F7 fl x).symm) (fl.g x):=by
  intro i C;simp only[K5,E0,K6 fl _ _ hx,qI,sx];rfl
 have e2:(K5 fl φ k B)∘(F7 fl x).symm=ᶠ[𝓝 (fl.g x)]E0 (φ∘(F7 fl x).symm) k (B∘(F7 fl x).symm):=by
  filter_upwards[J8 fl k B hx,J8 fl k (λy=>((φ y:ℝ):ℂ)) hx]with q h1 h2;simp only[qI]at h1 h2;simp only[qI,K5,E0,h1,h2];rfl
 rw[e1,e1,K6 fl j _ hx,K7 fl k _ hx,K7 fl k A hx,K7 fl j B hx,K6 fl j _ hx,D0 j (J9 fl k (λq=>((φ q:ℝ):ℂ)) hx)];have f1:((λq=>A q*((vA (-φ q):ℝ):ℂ)*conj (K5 fl φ k B q))∘
  (F7 fl x).symm)=ᶠ[𝓝 (fl.g x)]λq=>(A∘(F7 fl x).symm) q*
    ((vA (-(φ∘(F7 fl x).symm) q):ℝ):ℂ)*
      conj (E0 (φ∘(F7 fl x).symm) k (B∘(F7 fl x).symm) q):=by
  filter_upwards[e2]with q hq;rw[←hq];rfl
 have f2:((λq=>A q*((vA (-φ q):ℝ):ℂ)*conj (G1 fl j B q))∘
  (F7 fl x).symm)=ᶠ[𝓝 (fl.g x)]λq=>(A∘(F7 fl x).symm) q*
    ((vA (-(φ∘(F7 fl x).symm) q):ℝ):ℂ)*
      conj (v5 j (B∘(F7 fl x).symm) q):=by
  filter_upwards[J9 fl j B hx]with q hq;rw[←hq];rfl
 rw[D0 j f1,D1 k f2,h];simp only[qI,sx];rfl
theorem K9[T2Space G][OpensMeasurableSpace G](φ:G->ℝ)(hφ:G2 fl 2 λy=>((φ y:ℝ):ℂ))(α:Fin n->G->ℂ)(hα:∀j,G2 fl 2 (α j))(hc:∀j,HasCompactSupport (α j))(hs:∀j,tsupport (α j)⊆fl.U):Integrable (λx=>(((‖∑j,K5 fl φ j (α j) x‖^2+(1/2:ℝ)*∑j,∑k,‖G1 fl j (α k) x-G1 fl k (α j) x‖^2
 -∑j,∑k,‖G1 fl k (α j) x‖^2:ℝ):ℂ)
 -∑j,∑k,G0 fl j (G1 fl k (λq=>((φ q:ℝ):ℂ))) x*α j x*conj (α k x))*((vA (-φ x):ℝ):ℂ)) (G3 fl)/\∫x,(((‖∑j,K5 fl φ j (α j) x‖^2+(1/2:ℝ)*∑j,∑k,‖G1 fl j (α k) x-G1 fl k (α j) x‖^2
 -∑j,∑k,‖G1 fl k (α j) x‖^2:ℝ):ℂ)
 -∑j,∑k,G0 fl j (G1 fl k (λq=>((φ q:ℝ):ℂ))) x*α j x*conj (α k x))*((vA (-φ x):ℝ):ℂ)∂(G3 fl)=0:=by
 have hφ1:G2 fl 1 λy=>((φ y:ℝ):ℂ):=λx hx=>(hφ x hx).of_le (by norm_num);have hE:G2 fl 1 (λq=>((vA (-φ q):ℝ):ℂ)):=by
  intro x hx;have h1:ContDiffAt ℝ 1 (φ∘(F7 fl x).symm) (fl.g x):=iV.contDiff.contDiffAt.comp _ (hφ1 x hx);exact iO.contDiff.contDiffAt.comp _ (vD.contDiffAt.comp _ h1.neg)
 have hα1:∀j,G2 fl 1 (α j):=λj x hx=>(hα j x hx).of_le (by norm_num);have cj:∀{f:G->ℂ},G2 fl 1 f->G2 fl 1 (λq=>conj (f q)):=
  λhf x hx=>(iM:ℂ→L[ℝ] ℂ).contDiff.contDiffAt.comp _ (hf x hx);have hdel:∀k,G2 fl 1 (K5 fl φ k (α k)):=λk x hx=>
  (K3 fl k (hα k) x hx).sub ((K3 fl k hφ x hx).mul (hα1 k x hx));have hX:∀j k,G2 fl 1 (λq=>α j q*((vA (-φ q):ℝ):ℂ)*conj (K5 fl φ k (α k) q)):=
  λj k x hx=>((hα1 j x hx).mul (hE x hx)).mul (cj (hdel k) x hx);have hY:∀j k,G2 fl 1 (λq=>α j q*((vA (-φ q):ℝ):ℂ)*conj (G1 fl j (α k) q)):=
  λj k x hx=>((hα1 j x hx).mul (hE x hx)).mul (cj (K4 fl j (hα k)) x hx);have sup:∀j(f:G->ℂ),tsupport (λq=>α j q*((vA (-φ q):ℝ):ℂ)*f q)⊆tsupport (α j):=by
  intro j f;refine aE6 λq hq=>?_;intro h;exact hq (by simp only[h,aG9])
 have cs:∀j(f:G->ℂ),HasCompactSupport (λq=>α j q*((vA (-φ q):ℝ):ℂ)*f q):=λj f=>
  (hc j).of_isClosed_subset (isClosed_tsupport _) (sup j f);have iX:=λj k=>J4 fl (I3 j) _ (hX j k) (cs j _) ((sup j _).trans (hs j));have iY:=λj k=>J4 fl (I4 k) _ (hY j k) (cs j _) ((sup j _).trans (hs j));have iZ:∀j k,Integrable (λx=>
  G0 fl j (λq=>α j q*((vA (-φ q):ℝ):ℂ)*conj (K5 fl φ k (α k) q)) x
  -G1 fl k (λq=>α j q*((vA (-φ q):ℝ):ℂ)*conj (G1 fl j (α k) q)) x)
  (G3 fl):=λj k=>(iX j k).1.sub (iY j k).1
 have e:∀x,(((‖∑j,K5 fl φ j (α j) x‖^2+(1/2:ℝ)*∑j,∑k,‖G1 fl j (α k) x-G1 fl k (α j) x‖^2
       -∑j,∑k,‖G1 fl k (α j) x‖^2:ℝ):ℂ)
       -∑j,∑k,G0 fl j (G1 fl k (λq=>((φ q:ℝ):ℂ))) x*α j x*conj (α k x))*((vA (-φ x):ℝ):ℂ)=∑j,∑k,(G0 fl j (λq=>α j q*((vA (-φ q):ℝ):ℂ)*conj (K5 fl φ k (α k) q)) x
  -G1 fl k (λq=>α j q*((vA (-φ q):ℝ):ℂ)*conj (G1 fl j (α k) q)) x):=by
  intro x;rw[←E7 (λj=>K5 fl φ j (α j) x) (λj k=>G1 fl j (α k) x) (λj k=>G0 fl j (G1 fl k (λq=>((φ q:ℝ):ℂ))) x) (λj=>α j x)];simp only[pP];refine pF rfl λj _=>pF rfl λk _=>?_;by_cases hx:x∈fl.U
  ·exact(K8 fl φ hφ j k (hα j) (hα k) hx).symm
  ·have z:∀i,α i x=0:=λi=>image_eq_zero_of_notMem_tsupport λh=>hx (hs i h);have zD:∀i u,G0 fl i u x=0:=λi u=>xL hx _;have zDb:∀i u,G1 fl i u x=0:=λi u=>xL hx _;simp[K5,z,zD,zDb]
 simp only[e];refine⟨aK9 _ λj _=>aK9 _ λk _=>iZ j k,?_⟩;rw[aL0 _ λj _=>aK9 _ λk _=>iZ j k];refine pA λj _=>?_;rw[aL0 _ λk _=>iZ j k];refine pA λk _=>?_;exact(aJ7 (iX j k).1 (iY j k).1).trans ((congrArg₂ (·-·) (iX j k).2 (iY j k).2).trans (xF 0))
end
section
open scoped InnerProductSpace
theorem L0{H E:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H][AddCommGroup E][Module ℂ E](A:E→ₗ[ℂ]H)(l:E→ₗ[ℂ]ℂ)(C:ℝ)(hC:0<=C)(h:∀e,‖l e‖<=C*‖A e‖):∃u:H,‖u‖<=C/\∀e,⟪u,A e⟫_ℂ=l e:=by
 have hk:rE A<= rE l:=by
  intro e he;have h1:=h e;rw[rF.1 he,zU,aA5]at h1;exact rF.2 (norm_le_zero_iff.1 h1)
 let f:qU A→ₗ[ℂ]ℂ:=((rE A).liftQ l hk).comp A.quotKerEquivRange.symm.toLinearMap;have hf:∀e,f ⟨A e,rG A e⟩=l e:=by
  intro e;have:A.quotKerEquivRange.symm ⟨A e,rG A e⟩=(rE A).mkQ e:=by
   rw[LinearEquiv.symm_apply_eq];rfl
  simp only[f,rH,LinearEquiv.coe_coe];rw[this];simp
 let F:StrongDual ℂ (qU A):=f.mkContinuous C (by
  rintro⟨_,e,rfl⟩;rw[hf];exact h e);obtain⟨g,hg,hn⟩:=exists_extension_norm_eq (qU A) F;refine⟨(qQ ℂ H).symm g,?_,λe=>?_⟩
 ·rw[LinearIsometryEquiv.norm_map,hn];exact rI _ hC _
 ·rw[qR];exact(hg ⟨A e,rG A e⟩).trans (hf e)
end
section
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma L4{m:WithTop ℕ∞}{u:G->ℂ}(hu:G2 fl m u){x:G}(hx:x∈fl.U):ContinuousAt u x:=by
 have h1:ContinuousAt ((u∘(F7 fl x).symm)∘fl.g) x:=jP (hu x hx).continuousAt (H8 fl).continuousAt;refine h1.congr ?_;filter_upwards[(F7 fl x).open_source.mem_nhds (F8 fl hx).1]with y hy;simp only[qI];rw[G9 fl hx hy]
lemma L5[OpensMeasurableSpace G][T2Space G][IsFiniteMeasureOnCompacts μ]:IsFiniteMeasureOnCompacts (G3 fl):=⟨by
 intro K hK;rw[G3,aK3 _ hK.measurableSet];have cJ:Continuous fl.J:=fl.holJ.continuous;have h:=aD9 (μ:=μ) hK.measure_lt_top.ne hK (f:=λx=>‖fl.J x‖₊^2) (cJ.nnnorm.pow 2);simpa[aG4]using h⟩
lemma L6[OpensMeasurableSpace G][T2Space G][IsFiniteMeasureOnCompacts μ](w:G->ℝ)(K:Set G)(hK:IsCompact K)(hw:∀x∈K,ContinuousAt w x)(h0:∀x,x∉K->w x=0):Integrable w (G3 fl):=by
 have:=L5 fl;have h1:IntegrableOn w K (G3 fl):=kT hK λx hx=>(hw x hx).continuousWithinAt;exact(aK5 (λx hx=>by_contra λh=>hx (h0 x h))).1 h1
end
section
variable {n:ℕ}
lemma L7{α:Type*}[MeasurableSpace α](μ:Measure α)(f:α->ℂ):eLpNorm f 2 μ^2=∫⁻x,‖f x‖ₑ^2∂μ:=by
 have h:=aB4 (f:=f) (μ:=μ) (p:=2) aB5;simpa only[ENNReal.coe_ofNat,NNReal.coe_ofNat,oL]using h
lemma L8(f:V n->ℂ)(hf:MemLp f 2 volume):Tendsto (λy=>∫⁻x,‖f (x-y)-f x‖ₑ^2) (𝓝 0) (𝓝 0):=by
 have mp:∀y:V n,MeasurePreserving (λx:V n=>x-y) volume volume:=λy=>
  measurePreserving_sub_right volume y;let g:C(V n,C(V n,V n)):=ContinuousMap.curry ⟨λp:V n×V n=>p.2-p.1,by fun_prop⟩;have mg:∀y:V n,MeasurePreserving (g y) volume volume:=mp;have hg:Tendsto g (𝓝 0) (𝓝 (g 0)):=g.continuous.tendsto 0;have h:=Filter.Tendsto.compMeasurePreservingLp (p:=2) (ν:=(volume:Measure (V n))) (aH0 (x:=hf.toLp f)) hg mg (mg 0) (by norm_num);have h2:=(tendsto_iff_edist_tendsto_0.1 h);have e:∀y,edist (Lp.compMeasurePreserving (g y) (mg y) (hf.toLp f)) (Lp.compMeasurePreserving (g 0) (mg 0) (hf.toLp f))=eLpNorm (λx=>f (x-y)-f x) 2 volume:=by
  intro y;rw[Lp.toLp_compMeasurePreserving hf (mg y),Lp.toLp_compMeasurePreserving hf (mg 0),Lp.edist_toLp_toLp];refine eLpNorm_congr_ae (oT λx=>?_);show f (x-y)-f (x-0)=_;rw[xF]
 simp only[e]at h2;have h3:=(lK 2).tendsto 0 |>.comp h2;simp only[qJ,L7]at h3;simpa using h3
lemma L9{α:Type*}[MeasurableSpace α](P:Measure α)[IsProbabilityMeasure P](g:α->ENNReal)(hg:AEMeasurable g P):(∫⁻x,g x∂P)^2<=∫⁻x,g x^2∂P:=by
 have h:=oM P Real.HolderConjugate.two_two hg (aemeasurable_const (b:=(1:ENNReal)));simp only[tZ,mul_one,one_pow,ENNReal.one_rpow,lintegral_const,measure_univ,oL]at h
 calc
  (∫⁻x,g x∂P)^2<=((∫⁻x,g x^2∂P)^(1/(2:ℝ)))^2:=aD6 h 2
  _=_:=by
   rw[←lY,←oN];norm_num
noncomputable def M1(ρ f:V n->ℂ)(x:V n):ℂ:=∫y,ρ y*f (x-y)
lemma M2(ρ f:V n->ℂ)(hρ:Continuous ρ)(hc:HasCompactSupport ρ)(hf:LocallyIntegrable f volume)(x:V n):Integrable λy=>ρ y*f (x-y):=hc.convolutionExists_left (kI ℝ ℂ) hρ hf x
lemma M3(f:V n->ℂ)(hfm:Measurable f)(hf:MemLp f 2 volume)(ρ:V n->ℝ)(hρ:Continuous ρ)(hc:HasCompactSupport ρ)(h0:∀y,0<=ρ y)(h1:∫y,ρ y=1)(δ:ENNReal)(hδ:∀y,ρ y≠0->∫⁻x,‖f (x-y)-f x‖ₑ^2<=δ):∫⁻x,‖M1 (λy=>(ρ y:ℂ)) f x-f x‖ₑ^2<=δ:=by
 have mρ:Measurable λy=>lB (ρ y):=hρ.measurable.ennreal_ofReal;let P:Measure (V n):=volume.withDensity λy=>lB (ρ y);have iρ:Integrable ρ:=hρ.integrable_of_hasCompactSupport hc;have hP:IsProbabilityMeasure P:=⟨by
  rw[aK3 _ MeasurableSet.univ,sL,
   ←aL1 iρ (oT h0),h1,mN]⟩;have hcR:HasCompactSupport λy=>(ρ y:ℂ):=hc.comp_left (g:=λr:ℝ=>(r:ℂ)) rfl;have cR:Continuous λy=>(ρ y:ℂ):=iW.comp hρ;have m2:∀x,Measurable λy=>‖f (x-y)-f x‖ₑ:=λx=>
  ((hfm.comp (yX.sub measurable_id)).sub yX).enorm;have st:∀x,‖M1 (λy=>(ρ y:ℂ)) f x-f x‖ₑ^2<=∫⁻y,‖f (x-y)-f x‖ₑ^2∂P:=by
  intro x;refine yU ?_ (L9 P _ (m2 x).aemeasurable);refine aD6 ?_ 2;have i1:=M2 (λy=>(ρ y:ℂ)) f cR hcR (hf.locallyIntegrable (by norm_num)) x;have i2:Integrable λy=>(ρ y:ℂ)*f x:=iρ.ofReal.mul_const _;have e:M1 (λy=>(ρ y:ℂ)) f x-f x=∫y,(ρ y:ℂ)*(f (x-y)-f x):=by
   simp only[mul_sub];have e1:∫y,(ρ y:ℂ)=((∫y,ρ y:ℝ):ℂ):=aL2;rw[aJ7 i1 i2,integral_mul_const,e1,h1];simp[M1]
  rw[e,aC0 _ mρ (m2 x)];refine(wN _).trans (yV (xE λy=>?_));rw[aF0,tZ,←ofReal_norm (ρ y:ℂ),iF,uZ (h0 y)]
 refine(xJ st).trans ?_;rw[lintegral_lintegral_swap]
 ·calc
   ∫⁻y,(∫⁻x,‖f (x-y)-f x‖ₑ^2)∂P<=∫⁻_,δ∂P:=by
    refine aL3 ((ae_withDensity_iff mρ).2 (oT λy hy=>?_));exact hδ y λh=>hy (by rw[h,ENNReal.ofReal_zero])
   _=δ:=by simp
 ·refine rZ ?_;exact(((hfm.comp (aG0.sub aG8)).sub (hfm.comp aG0)).enorm).pow_const 2
theorem M4(f:V n->ℂ)(hfm:Measurable f)(hf:MemLp f 2 volume)(η:ENNReal)
 (hη:0<η):∃ε:ℝ,0<ε/\∀ρ:V n->ℝ,Continuous ρ->HasCompactSupport ρ->(∀y,0<=ρ y)->∫y,ρ y=1->(∀y,ρ y≠0->‖y‖<ε)->∫⁻x,‖M1 (λy=>(ρ y:ℂ)) f x-f x‖ₑ^2<=η:=by
 obtain⟨ε,hε,h⟩:=Metric.eventually_nhds_iff_ball.1 ((L8 f hf).eventually (Iic_mem_nhds hη));exact⟨ε,hε,λρ h1 h2 h3 h4 h5=>M3 f hfm hf ρ h1 h2 h3 h4 η λy hy=>
  h y (by simpa using h5 y hy)⟩
lemma M5(ρ f:V n->ℂ)(hρ:ContDiff ℝ 1 ρ)(hc:HasCompactSupport ρ)(hf:LocallyIntegrable f volume)(x v:V n):Integrable (λy=>fderiv ℝ ρ y v*f (x-y))/\fderiv ℝ (M1 ρ f) x v=∫y,fderiv ℝ ρ y v*f (x-y):=by
 have h:=hc.hasFDerivAt_convolution_left (kI ℝ ℂ) hρ hf x;have i1:=(hc.fderiv ℝ).convolutionExists_left ((kI ℝ ℂ).precompL (V n)) (hρ.continuous_fderiv (by norm_num)) hf x;have i2:Integrable (λy=>fderiv ℝ ρ y v*f (x-y)):=(kH ℝ ℂ v).integrable_comp i1;refine⟨i2,?_⟩;have e:M1 ρ f=convolution ρ f (kI ℝ ℂ) volume:=rfl;rw[e,h.fderiv];exact kJ i1 v
lemma M6(ρ f:V n->ℂ)(hρ:ContDiff ℝ ∞ ρ)(hc:HasCompactSupport ρ)(hf:LocallyIntegrable f volume):ContDiff ℝ ∞ (M1 ρ f):=hc.contDiff_convolution_left (kI ℝ ℂ) hρ hf
lemma M7(ρ:V n->ℂ)(hρ:ContDiff ℝ 1 ρ)(x y v:V n):fderiv ℝ (λy=>ρ (x-y)) y v=-fderiv ℝ ρ (x-y) v:=by
 have h1:HasFDerivAt (λy:V n=>x-y) (-jV ℝ (V n)) y:=(hasFDerivAt_id y).const_sub x;have h2:=((hρ.differentiable (by norm_num)) (x-y)).hasFDerivAt.comp y h1;have h3:fderiv ℝ (λy=>ρ (x-y)) y=(fderiv ℝ ρ (x-y)).comp (-jV ℝ (V n)):=h2.fderiv;rw[h3];simp
theorem M8(j:Fin n)(ρ f:V n->ℂ)(hρ:ContDiff ℝ 1 ρ)(hc:HasCompactSupport ρ)(hf:LocallyIntegrable f volume)(x:V n):WD j (M1 ρ f) x=-∫y,f y*WD j (λy=>ρ (x-y)) y:=by
 obtain⟨a1,a2⟩:=M5 ρ f hρ hc hf x (tY j 1);obtain⟨b1,b2⟩:=M5 ρ f hρ hc hf x (tY j iI);have e:WD j (M1 ρ f) x=∫y,WD j ρ y*f (x-y):=by
  unfold WD;rw[a2,b2,←aJ1,←aJ7 a1 (b1.const_mul _),←aJ6];congr 1;funext y;ring
 rw[e,←integral_sub_left_eq_self _ volume x,←aL4];congr 1;funext y;unfold WD;rw[M7 ρ hρ,M7 ρ hρ,aL5];ring
theorem M9(j:Fin n)(ρ f:V n->ℂ)(hρ:ContDiff ℝ 1 ρ)(hc:HasCompactSupport ρ)(hf:LocallyIntegrable f volume)(x:V n):v5 j (M1 ρ f) x=-∫y,f y*v5 j (λy=>ρ (x-y)) y:=by
 obtain⟨a1,a2⟩:=M5 ρ f hρ hc hf x (tY j 1);obtain⟨b1,b2⟩:=M5 ρ f hρ hc hf x (tY j iI);have e:v5 j (M1 ρ f) x=∫y,v5 j ρ y*f (x-y):=by
  unfold v5;rw[a2,b2,←aJ1,←aJ8 a1 (b1.const_mul _),←aJ6];congr 1;funext y;ring
 rw[e,←integral_sub_left_eq_self _ volume x,←aL4];congr 1;funext y;unfold v5;rw[M7 ρ hρ,M7 ρ hρ,aL5];ring
lemma N0(u:V n->ℂ)(x:V n)(hu:DifferentiableAt ℝ u x)(h:∀j,v5 j u x=0):DifferentiableAt ℂ u x:=by
 rw[differentiableAt_iff_restrictScalars ℝ hu];refine⟨∑j,(fderiv ℝ u x (tY j 1))•(jT j:V n→L[ℂ] ℂ),?_⟩;ext v;have hv:v=∑j,((v j).re•(tY j 1:V n)+(v j).im•(tY j iI:V n)):=by
  ext i;rw[pQ,oY i]
  ·simp[jA]
  ·intro j _ hj;simp[Pi.single_eq_of_ne' hj]
  ·simp
 have hI:∀j,fderiv ℝ u x (tY j iI)=iI*fderiv ℝ u x (tY j 1):=by
  intro j;have h1:=h j;unfold v5 at h1;have h2:fderiv ℝ u x (tY j 1)+iI*fderiv ℝ u x (tY j iI)=0:=by
   rcases div_eq_zero_iff.1 h1 with h| h
   ·exact h
   ·norm_num at h
  linear_combination (-iI)*h2+fderiv ℝ u x (tY j iI)*jB
 have hr:fderiv ℝ u x v=∑j,fderiv ℝ u x (tY j 1)*v j:=by
  conv_lhs=>rw[hv]
  rw[map_sum];refine pF rfl λj _=>?_;rw[map_add,aA9,aA9,hI,iK,iK]
  conv_rhs=>rw[←jA (v j)]
  ring
 rw[hr];simp
lemma N1(n:ℕ)(ε:ℝ)(hε:0<ε):∃ρ:V n->ℝ,ContDiff ℝ ∞ ρ/\HasCompactSupport ρ/\(∀y,0<=ρ y)/\∫y,ρ y=1/\(∀y,ρ y≠0->‖y‖<ε)/\∀(c:ℂ)(y:V n),‖c‖=1->ρ (c•y)=ρ y:=by
 let b:V n->ℝ:=λy=>vE (1-(∑i,‖y i‖^2)/(ε/2)^2);have h2:0<(ε/2)^2:=by positivity
 have bC:ContDiff ℝ ∞ b:=by
  refine vE.contDiff.comp (aL6.sub (ContDiff.div_const ?_ _));refine ContDiff.sum λi _=>?_;exact((contDiff_apply ℝ ℂ i).norm_sq ℝ)
 have b0:∀y,0<=b y:=λy=>vE.nonneg _;have bs:∀y,b y≠0->‖y‖<=ε/2:=by
  intro y hy;have h1:(∑i,‖y i‖^2)<(ε/2)^2:=by
   by_contra h;apply hy;apply vE.zero_of_nonpos;rw[sub_nonpos,zR h2,one_mul];exact not_lt.1 h
  rw[pi_norm_le_iff_of_nonneg (by positivity)];intro i;have h3:‖y i‖^2<=∑i,‖y i‖^2:=oV (f:=λi=>‖y i‖^2) (λ_ _=>by positivity) (oX i);exact(aD4 (wT _) (by positivity) aB5).1 (h3.trans h1.le)
 have bc:HasCompactSupport b:=by
  refine HasCompactSupport.intro (xT (0:V n) (ε/2)) λy hy=>?_;by_contra h;exact hy (by simpa using bs y h)
 have bz:b 0≠0:=by simp[b]
 have bI:0<∫y,b y:=bC.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero bc b0 bz;refine⟨λy=>b y/∫y,b y,bC.div_const _,?_,λy=>div_nonneg (b0 y) bI.le,?_,?_,?_⟩
 ·exact bc.comp_left (g:=λr=>r/∫y,b y) (zero_div _)
 ·rw[aJ6,div_self bI.ne']
 ·intro y hy;have:b y≠0:=λh=>hy (by simp[h]);linarith[bs y this]
 ·intro c y hc;simp[b,hc]
lemma N2(ρ σ f:V n->ℂ)(hρ:Continuous ρ)(hcρ:HasCompactSupport ρ)(hσ:Continuous σ)(hcσ:HasCompactSupport σ)(hf:LocallyIntegrable f volume)(x:V n):M1 ρ (M1 σ f) x=M1 σ (M1 ρ f) x:=by
 have hn:LocallyIntegrable (λy=>‖f y‖) volume:=λy=>by
  obtain⟨s,hs,hi⟩:=hf y;exact⟨s,hs,Integrable.norm hi⟩
 have key:∀ρ σ:V n->ℂ,Continuous ρ->HasCompactSupport ρ->Continuous σ->HasCompactSupport σ->M1 ρ (M1 σ f) x=convolution (convolution ρ σ (kI ℝ ℂ) volume) f (kI ℝ ℂ) volume x:=by
  intro ρ σ hρ hcρ hσ hcσ
  symm
  refine convolution_assoc (kI ℝ ℂ) (kI ℝ ℂ) (kI ℝ ℂ) (kI ℝ ℂ) (λa b c=>mul_assoc a b c) hρ.aestronglyMeasurable hσ.aestronglyMeasurable hf.aestronglyMeasurable ?_ ?_ ?_
  ·exact oT λy=>hcρ.convolutionExists_left _ hρ hσ.locallyIntegrable y
  ·exact oT λy=>hcσ.norm.convolutionExists_left _ hσ.norm hn y
  ·refine hcρ.norm.convolutionExists_left _ hρ.norm (Continuous.locallyIntegrable ?_) x;exact hcσ.norm.continuous_convolution_left _ hσ.norm hn
 rw[key ρ σ hρ hcρ hσ hcσ,key σ ρ hσ hcσ hρ hcρ];have hfl:(kI ℝ ℂ).flip=kI ℝ ℂ:=jZ λa=>jZ λb=>mul_comm b a;have h:=convolution_flip (L:=kI ℝ ℂ) (f:=ρ) (g:=σ) (μ:=(volume:Measure (V n)));rw[hfl]at h;rw[h]
lemma N3(ρ:V n->ℂ)(hρ:Continuous ρ)(hc:HasCompactSupport ρ)(h1:∫y,ρ y=1)(hrot:∀(c:ℂ)(y:V n),‖c‖=1->ρ (c•y)=ρ y)(R:ℝ)(hR:∀y,ρ y≠0->‖y‖<R)(v:V n->ℂ)(hv:Continuous v)(x:V n)(hd:DifferentiableOn ℂ v (sR x R)):M1 ρ v x=v x:=by
 have hu:∀θ,‖circleMap 0 1 θ‖=1:=λθ=>by simp
 have mp:∀θ:ℝ,MeasurePreserving (λz:V n=>circleMap 0 1 θ•z) volume volume:=by
  intro θ;have h2:MeasurePreserving (λz:ℂ=>circleMap 0 1 θ*z) volume volume:=by
   have h3:=(rotation (Circle.exp θ)).measurePreserving;have h4:(λz:ℂ=>circleMap 0 1 θ*z)=rotation (Circle.exp θ):=by
    funext z;simp[circleMap]
   rw[h4];exact h3
  exact wO (λ_:Fin n=>h2)
 have rot:∀θ:ℝ,∫y,ρ y*v (x-circleMap 0 1 θ•y)=M1 ρ v x:=by
  intro θ;have hu0:circleMap 0 1 θ≠0:=norm_ne_zero_iff.1 (by rw[hu];exact wL);have h:=(mp θ).integral_comp (Homeomorph.smulOfNeZero (circleMap 0 1 θ) hu0).measurableEmbedding (λy=>ρ y*v (x-y));simp only[hrot _ _ (hu θ)]at h;exact h
 have circ:∀y:V n,‖y‖<R->∫θ in Ioc 0 (2*uK),v (x-circleMap 0 1 θ•y)=(2*uK:ℝ)•v x:=by
  intro y hy;have h1:DiffContOnCl ℂ (λz:ℂ=>v (x-z•y)) (sR 0 |1|):=by
   rw[abs_one];refine kX ?_;rw[wK _ wL];refine hd.comp (Differentiable.differentiableOn (by fun_prop)) ?_;intro z hz;rw[mem_closedBall_zero_iff]at hz;rw[tA,zQ,sub_sub_cancel_left,aL7,wQ];exact(aF5 (wT _) hz).trans_lt hy
  have h2:=h1.circleAverage;rw[uM]at h2;simp only[zX,xF]at h2;rw[←h2,smul_smul,wM uN.ne',one_smul,intervalIntegral.integral_of_le uN.le]
 have hF:Continuous (qD λ(θ:ℝ)(y:V n)=>
  ρ y*v (x-circleMap 0 1 θ•y)):=
  (hρ.comp wZ).mul (hv.comp (wX.sub (((wY 0 1).comp xA).smul wZ)));have hInt:Integrable (qD λ(θ:ℝ)(y:V n)=>
  ρ y*v (x-circleMap 0 1 θ•y))
  ((volume.restrict (Ioc 0 (2*uK))).prod volume):=by
  have i1:=hF.continuousOn.integrableOn_compact (μ:=(volume:Measure ℝ).prod volume) ((isCompact_Icc (a:=(0:ℝ)) (b:=2*uK)).prod hc.isCompact);have i2:=i1.mono_set (prod_mono_left (t:=tsupport ρ) (Ioc_subset_Icc_self (a:=(0:ℝ)) (b:=2*uK)));have i3:IntegrableOn (qD λ(θ:ℝ)(y:V n)=>
   ρ y*v (x-circleMap 0 1 θ•y)) (Ioc 0 (2*uK)×ˢ univ)
   ((volume:Measure ℝ).prod volume):=by
   refine i2.of_forall_sdiff_eq_zero (wW.prod MeasurableSet.univ) ?_;rintro⟨θ,y⟩ ⟨⟨h3,-⟩,h4⟩;have h5:y∉tsupport ρ:=λh=>h4 ⟨h3,h⟩;simp[qD,image_eq_zero_of_notMem_tsupport h5]
  rw[IntegrableOn,←sB,sL]at i3;exact i3
 have sw:=integral_integral_swap hInt;simp only[rot]at sw;have e2:∀y,∫θ in Ioc 0 (2*uK),ρ y*v (x-circleMap 0 1 θ•y)=ρ y*((2*uK:ℝ)•v x):=by
  intro y;rw[aJ1];by_cases h:ρ y=0
  ·rw[h,aG9,aG9]
  ·rw[circ y (hR y h)]
 simp only[e2]at sw;rw[integral_mul_const,h1,one_mul,setIntegral_const,Real.volume_real_Ioc_of_le uN.le,xF]at sw;exact smul_right_injective ℂ uN.ne' sw
theorem N4(u:V n->ℂ)(hum:Measurable u)(hu:MemLp u 2 volume)(p:V n)(r:ℝ)(hr:0< r)
 (h:∀(j:Fin n)(θ:V n->ℂ),ContDiff ℝ ∞ θ->HasCompactSupport θ->tsupport θ⊆sR p (3*r)->∫y,u y*v5 j θ y=0):
 ∃F:V n->ℂ,DifferentiableOn ℂ F (sR p (2*r))/\Continuous F/\∀ᵐx,x∈sR p r->u x=F x:=by
 have hl:LocallyIntegrable u volume:=hu.locallyIntegrable (by norm_num);have hol:∀σ:V n->ℂ,ContDiff ℝ ∞ σ->HasCompactSupport σ->(∀y,σ y≠0->‖y‖< r/2)->DifferentiableOn ℂ (M1 σ u) (sR p (2*r)):=by
  intro σ h1 h2 h3 x hx;have C1:ContDiff ℝ 1 σ:=h1.of_le (by exact_mod_cast le_top);refine(N0 _ x ((M6 σ u h1 h2 hl).differentiable (by simp) x)
   λj=>?_).differentiableWithinAt;rw[M9 j σ u C1 h2 hl x,neg_eq_zero];refine h j _ (h1.comp (aL6.sub aL8)) (h2.comp_homeomorph (Homeomorph.subLeft x)) ?_;have s1:tsupport (λy=>σ (x-y))⊆sQ x (r/2):=by
   refine aA1 (λy hy=>?_) tC;rw[sZ,dist_comm,zQ];exact(h3 _ hy).le
  refine s1.trans λy hy=>?_;rw[tA]at hx⊢;rw[sZ]at hy;linarith[aH6 y x p]
 obtain⟨ρ,a1,a2,a3,a4,a5,a6⟩:=N1 n (r/2) (by positivity);have cC:∀{f:V n->ℝ},ContDiff ℝ ∞ f->ContDiff ℝ ∞ (λy=>(f y:ℂ)):=λhf=>
  iO.contDiff.comp hf;have cS:∀{f:V n->ℝ},HasCompactSupport f->HasCompactSupport (λy=>(f y:ℂ)):=
  λhf=>hf.comp_left (g:=λr:ℝ=>(r:ℂ)) rfl;have cI:∀{f:V n->ℝ},∫y,f y=1->∫y,(f y:ℂ)=1:=by
  intro f hf;have e1:∫y,(f y:ℂ)=((∫y,f y:ℝ):ℂ):=aL2;rw[e1,hf,iU]
 have cc:∀{f:V n->ℂ},ContDiff ℝ ∞ f->HasCompactSupport f->Continuous (M1 f u):=
  λh1 h2=>(M6 _ u h1 h2 hl).continuous;refine⟨M1 (λy=>(ρ y:ℂ)) u,hol _ (cC a1) (cS a2) λy hy=>a5 y (by simpa using hy),cc (cC a1) (cS a2),?_⟩;have small:∀η:ENNReal,0<η->∫⁻x in sR p r,‖M1 (λy=>(ρ y:ℂ)) u x-u x‖ₑ^2<=η:=by
  intro η hη;obtain⟨ε,hε,hm⟩:=M4 u hum hu η hη;obtain⟨σ,b1,b2,b3,b4,b5,b6⟩:=N1 n (min ε (r/2)) (lt_min hε (by positivity));have eq:∀x∈sR p r,M1 (λy=>(ρ y:ℂ)) u x=M1 (λy=>(σ y:ℂ)) u x:=by
   intro x hx;have sub:sR x (r/2)⊆sR p (2*r):=by
    intro y hy;rw[tA]at hx hy⊢;linarith[aH6 y x p]
   have m1:=N3 (λy=>(σ y:ℂ)) (cC b1).continuous (cS b2) (cI b4) (λc y hc=>by rw[b6 c y hc]) (r/2) (λy hy=>(b5 y (by simpa using hy)).trans_le (zP _ _)) (M1 (λy=>(ρ y:ℂ)) u) (cc (cC a1) (cS a2)) x ((hol _ (cC a1) (cS a2) λy hy=>a5 y (by simpa using hy)).mono sub);have m2:=N3 (λy=>(ρ y:ℂ)) (cC a1).continuous (cS a2) (cI a4) (λc y hc=>by rw[a6 c y hc]) (r/2) (λy hy=>a5 y (by simpa using hy)) (M1 (λy=>(σ y:ℂ)) u) (cc (cC b1) (cS b2)) x
    ((hol _ (cC b1) (cS b2) λy hy=>
      (b5 y (by simpa using hy)).trans_le (zP _ _)).mono sub);rw[←m1,←m2];exact N2 _ _ u (cC b1).continuous (cS b2) (cC a1).continuous (cS a2) hl x
  calc
   ∫⁻x in sR p r,‖M1 (λy=>(ρ y:ℂ)) u x-u x‖ₑ^2
   =∫⁻x in sR p r,‖M1 (λy=>(σ y:ℂ)) u x-u x‖ₑ^2:=aI5 measurableSet_ball λx hx=>by simp only[eq x hx]
   _<=∫⁻x,‖M1 (λy=>(σ y:ℂ)) u x-u x‖ₑ^2:=aF6 _ _
   _<=η:=hm σ b1.continuous b2 b3 b4 λy hy=>(b5 y hy).trans_le (zO _ _)
 have z:∫⁻x in sR p r,‖M1 (λy=>(ρ y:ℂ)) u x-u x‖ₑ^2=0:=by
  by_contra hne;have hpos:=pos_iff_ne_zero.2 hne;obtain⟨η,h1,h2⟩:=aI9 hpos;exact absurd (small η h1) (not_le.2 h2)
 have mm:Measurable λx=>‖M1 (λy=>(ρ y:ℂ)) u x-u x‖ₑ^2:=(((cc (cC a1) (cS a2)).measurable.sub hum).enorm).pow_const 2;rw[lintegral_eq_zero_iff mm]at z;filter_upwards[(ae_restrict_iff' measurableSet_ball).1 z]with x hx hxb;have h1:=hx hxb;simp only[uD]at h1;have h2:‖M1 (λy=>(ρ y:ℂ)) u x-u x‖ₑ=0:=pow_eq_zero_iff aB5 |>.1 h1;exact(aL9.1 (enorm_eq_zero.1 h2)).symm
theorem N5(v:V n->ℂ)(Ω:Set (V n))(hΩ:IsOpen Ω)(hv:DifferentiableOn ℂ v Ω)(x:V n)(hx:x∈Ω):ContDiffAt ℝ ∞ v x:=by
 obtain⟨S,hS,hSΩ⟩:=sS.mem_iff.1 (hΩ.mem_nhds hx);let f:ContDiffBump x:=⟨2*(S/3),S,by positivity,by linarith⟩;let w:V n->ℂ:=λy=>((f y:ℝ):ℂ)*v y;have hw:Continuous w:=by
  rw[aH7];intro p;by_cases hp:p∈Ω
  ·exact(iW.comp f.continuous).continuousAt.mul (hv.differentiableAt (hΩ.mem_nhds hp)).continuousAt
  ·have h1:p∉tsupport f:=by
    rw[f.tsupport_eq];exact λh=>hp (hSΩ h)
   have h2:w=ᶠ[𝓝 p]λ_=>0:=by
    filter_upwards[notMem_tsupport_iff_eventuallyEq.1 h1]with y hy;simp only[w,hy,uD,iT,aG9]
   exact zH.congr h2.symm
 have wv:∀y∈sR x (2*(S/3)),w y=v y:=by
  intro y hy;simp only[w];rw[f.one_of_mem_closedBall (sY hy),iU,one_mul]
 have hwd:DifferentiableOn ℂ w (sR x (2*(S/3))):=by
  refine(hv.mono λy hy=>hSΩ ?_).congr wv;rw[tA]at hy;rw[sZ];linarith
 obtain⟨ρ,a1,a2,a3,a4,a5,a6⟩:=N1 n (S/3) (by positivity);have b1:ContDiff ℝ ∞ (λy=>(ρ y:ℂ)):=iO.contDiff.comp a1;have b2:HasCompactSupport (λy=>(ρ y:ℂ)):=a2.comp_left (g:=λr:ℝ=>(r:ℂ)) rfl;have b3:∫y,(ρ y:ℂ)=1:=by
  have e1:∫y,(ρ y:ℂ)=((∫y,ρ y:ℝ):ℂ):=aL2;rw[e1,a4,iU]
 refine((M6 _ w b1 b2 hw.locallyIntegrable).contDiffAt).congr_of_eventuallyEq ?_;filter_upwards[sW x (show 0<S/3 by positivity)]with z hz;rw[tA]at hz;rw[←wv z (by rw[tA];linarith)];refine(N3 _ b1.continuous b2 b3 (λc y hc=>by rw[a6 c y hc]) (S/3) (λy hy=>a5 y (by simpa using hy)) w hw z (hwd.mono λy hy=>?_)).symm;rw[tA]at hy⊢;linarith[aH6 y z x]
lemma N6(k:Fin n)(v:V n->ℂ)(x:V n)(hv:DifferentiableAt ℂ v x):v5 k v x=0:=by
 have e:(tY k iI:V n)=iI•tY k 1:=by
  ext i;by_cases h:i=k
  ·subst h;simp
  ·simp[h]
 unfold v5;rw[hv.fderiv_restrictScalars ℝ];simp only[kK];rw[e,aA9,xG,←mul_assoc,jB];ring
variable {G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma N7{f:G->ℂ}(hf:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f fl.U){x:G}(hx:x∈fl.U):DifferentiableOn ℂ (f∘(F7 fl x).symm) (F7 fl x).target:=((F8 fl hx).2.2.2.1 f).1 (hf.mono (F8 fl hx).2.1)
lemma N8{f:G->ℂ}(hf:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f fl.U):G2 fl ∞ f:=
 λx hx=>N5 _ _ (F7 fl x).open_target (N7 fl hf hx) _ (G8 fl hx (F8 fl hx).1)
theorem N9{m:ℕ}(c:ℝ)(hc:0<c)(a:Fin m->G->ℂ)(ha:∀i,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (a i) fl.U){x:G}(hx:x∈fl.U)(v:Fin n->ℂ):c*(∑i,‖∑j,G0 fl j (a i) x*v j‖^2)/(c+∑i,‖a i x‖^2)^2<=
 (∑j,∑k,G0 fl j (G1 fl k (λq=>((vB (c+∑i,‖a i q‖^2):ℝ):ℂ))) x*v j*conj (v k)).re:=by
 have hn:=J7 fl hx;have h:=F6 c hc (λi=>a i∘(F7 fl x).symm) (fl.g x)
  (λi=>hn.mono λq hq=>(aM0.1 (N5 _ _ (F7 fl x).open_target (N7 fl (ha i) hx) q hq) 2))
  (λi k=>hn.mono λq hq=>N6 k _ q ((N7 fl (ha i) hx).differentiableAt ((F7 fl x).open_target.mem_nhds hq))) v;have e1:∀j k,G0 fl j (G1 fl k (λq=>((vB (c+∑i,‖a i q‖^2):ℝ):ℂ))) x=WD j (v5 k (λq=>((vB (c+∑i,‖(a i∘(F7 fl x).symm) q‖^2):ℝ):ℂ))) (fl.g x):=by
  intro j k;rw[K6 fl j _ hx,D0 j (J9 fl k _ hx)];rfl
 have e2:∀i,(a i∘(F7 fl x).symm) (fl.g x)=a i x:=λi=>by simp only[qI,I6 fl hx]
 simp only[e1,K6 fl _ _ hx,←e2];exact h
lemma O0{m:ℕ}(c:ℝ)(hc:0<c)(a:Fin m->G->ℂ)(ha:∀i,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (a i) fl.U):G2 fl ∞ (λq=>((vB (c+∑i,‖a i q‖^2):ℝ):ℂ)):=by
 intro x hx;have h1:ContDiffAt ℝ ∞ (λq=>c+∑i,‖(a i∘(F7 fl x).symm) q‖^2) (fl.g x):=zF.add (ContDiffAt.sum λi _=>(N8 fl (ha i) x hx).norm_sq ℝ);have h2:c+∑i,‖(a i∘(F7 fl x).symm) (fl.g x)‖^2≠0:=by positivity
 exact iO.contDiff.contDiffAt.comp _ (h1.log h2)
noncomputable def O1(x:G)(θ:V n->ℂ):G->ℂ:=(F7 fl x).source.indicator λy=>θ (fl.g y)
lemma O2[T2Space G]{x:G}(hx:x∈fl.U)(θ:V n->ℂ)(hc:HasCompactSupport θ)(hs:tsupport θ⊆(F7 fl x).target):HasCompactSupport (O1 fl x θ)/\tsupport (O1 fl x θ)⊆(F7 fl x).source:=by
 have hK:IsCompact ((F7 fl x).symm '' tsupport θ):=hc.isCompact.image_of_continuousOn ((F7 fl x).continuousOn_symm.mono hs);have hsup:tsupport (O1 fl x θ)⊆(F7 fl x).symm '' tsupport θ:=by
  refine aA1 ?_ hK.isClosed;intro y hy;have hy1:y∈(F7 fl x).source:=by
   by_contra h;exact hy (xL h _)
  refine⟨fl.g y,subset_tsupport _ λh=>hy ?_,G9 fl hx hy1⟩;rw[O1,xK hy1,h]
 refine⟨hK.of_isClosed_subset (isClosed_tsupport _) hsup,hsup.trans ?_⟩;rintro _ ⟨q,hq,rfl⟩;exact(F7 fl x).map_target (hs hq)
lemma O3{x y:G}(hx:x∈fl.U)(θ:V n->ℂ)(hy:y∈(F7 fl x).source):(O1 fl x θ∘(F7 fl y).symm)=ᶠ[𝓝 (fl.g y)]θ:=by
 refine(G4 fl _ hx hy).trans ?_;filter_upwards[(F7 fl x).open_target.mem_nhds (G8 fl hx hy)]with q hq;simp only[qI,O1];rw[xK ((F7 fl x).map_target hq),G7 fl hx hq]
lemma O4[T2Space G]{x:G}(hx:x∈fl.U){m:WithTop ℕ∞}(θ:V n->ℂ)(hθ:ContDiff ℝ m θ)(hc:HasCompactSupport θ)(hs:tsupport θ⊆(F7 fl x).target):G2 fl m (O1 fl x θ):=by
 intro y hy;by_cases hy1:y∈(F7 fl x).source
 ·exact hθ.contDiffAt.congr_of_eventuallyEq (O3 fl hx θ hy1)
 ·exact zF.congr_of_eventuallyEq (I8 fl hy λh=>hy1 ((O2 fl hx θ hc hs).2 h))
lemma O5{P:(V n->ℂ)->V n->ℂ}(hP:I0 P){x y:G}(hx:x∈fl.U)(θ:V n->ℂ)(hy:y∈(F7 fl x).source):I5 fl P (O1 fl x θ) y=P θ (fl.g y):=by
 rw[I5,xK ((F8 fl hx).2.1 hy)];exact hP.congr _ _ _ (O3 fl hx θ hy)
lemma O6[OpensMeasurableSpace G]{x:G}(hx:x∈fl.U)(w:G->ℂ)(W:V n->ℂ)(hW:AEStronglyMeasurable W (volume.restrict (F7 fl x).target))(h0:∀y,y∉(F7 fl x).source->w y=0)(h1:∀y∈(F7 fl x).source,w y=W (fl.g y)):∫y,w y∂(G3 fl)=∫p in(F7 fl x).target,W p:=by
 have mg:Measurable fl.g:=(H8 fl).measurable;have ms:MeasurableSet (F7 fl x).source:=(F7 fl x).open_source.measurableSet;rw[←aK6 h0,aK7 ms h1,
  ←H9 fl hx,integral_map mg.aemeasurable (by rw[H9 fl hx];exact hW)]
lemma O7[OpensMeasurableSpace G]{x:G}(hx:x∈fl.U)(W:V n->ENNReal)(hW:Measurable W):∫⁻y in(F7 fl x).source,W (fl.g y)∂(G3 fl)=∫⁻p in(F7 fl x).target,W p:=by rw[←H9 fl hx,xM hW (H8 fl).measurable]
theorem O8[T2Space G][BorelSpace G](u:G->ℂ)(hum:Measurable u)(hL2:∀K:Set G,IsCompact K->K⊆fl.U->∫⁻x in K,‖u x‖ₑ^2∂(G3 fl)<⊤)
 (h:∀(j:Fin n)(θ:G->ℂ),G2 fl ∞ θ->HasCompactSupport θ->tsupport θ⊆fl.U->∫x,u x*G1 fl j θ x∂(G3 fl)=0)(x:G)(hx:x∈fl.U):
 ∃(F:G->ℂ)(W:Set G),IsOpen W/\x∈W/\W⊆fl.U/\MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) F W/\∀ᵐy∂(G3 fl),y∈W->u y=F y:=by
 have s:=F8 fl hx;have mg:Measurable fl.g:=(H8 fl).measurable;have ms:MeasurableSet (F7 fl x).source:=(F7 fl x).open_source.measurableSet;have mt:MeasurableSet (F7 fl x).target:=(F7 fl x).open_target.measurableSet;obtain⟨S,hS,hSt⟩:=sS.mem_iff.1 ((F7 fl x).open_target.mem_nhds (G8 fl hx s.1));let B:Set (V n):=sQ (fl.g x) S;have mB:MeasurableSet B:=tC.measurableSet;let v:V n->ℂ:=B.indicator (u∘(F7 fl x).symm);have hvm:Measurable v:=by
  refine aM1 mB ?_ ?_
  ·have h1:B.domRestrict v=u∘(B.domRestrict (F7 fl x).symm):=by
    funext q;show v q=u ((F7 fl x).symm q);simp only[v];rw[xK q.2];rfl
   rw[h1];exact hum.comp (aM2.1 ((F7 fl x).continuousOn_symm.mono hSt)).measurable
  ·have h1:Bᶜ.domRestrict v=λ_=>0:=by
    funext q;show v q=0;exact xL q.2 _
   rw[h1];exact yX
 have hv2:MemLp v 2 volume:=by
  refine⟨hvm.aestronglyMeasurable,?_⟩;have hKc:IsCompact ((F7 fl x).symm '' B):=(xT _ _).image_of_continuousOn ((F7 fl x).continuousOn_symm.mono hSt);have hKs:(F7 fl x).symm '' B⊆(F7 fl x).source:=by
   rintro _ ⟨q,hq,rfl⟩;exact(F7 fl x).map_target (hSt hq)
  have e1:∫⁻p,‖v p‖ₑ^2=∫⁻y in(F7 fl x).source,‖v (fl.g y)‖ₑ^2∂(G3 fl):=by
   have m2:Measurable λp=>‖v p‖ₑ^2:=hvm.enorm.pow_const 2;have h2:=xM (μ:=(G3 fl).restrict (F7 fl x).source) m2 mg;rw[H9 fl hx]at h2;rw[←h2,←xI mt];refine xE λp=>?_;by_cases hp:p∈(F7 fl x).target
   ·rw[xK hp]
   ·have h4:v p=0:=xL (λh4=>hp (hSt h4)) _;rw[xL hp,h4];simp
  have e2:∫⁻y in(F7 fl x).source,‖v (fl.g y)‖ₑ^2∂(G3 fl)<=∫⁻y in(F7 fl x).symm '' B,‖u y‖ₑ^2∂(G3 fl):=by
   rw[←xI ms,←xI hKc.measurableSet];refine xJ λy=>?_;by_cases hy:y∈(F7 fl x).source
   ·rw[xK hy];by_cases hyB:fl.g y∈B
    ·rw[xK (show y∈(F7 fl x).symm '' B from
      ⟨fl.g y,hyB,G9 fl hx hy⟩)];simp only[v];rw[xK hyB,qI,G9 fl hx hy]
    ·simp only[v];rw[xL hyB];simp
   ·rw[xL hy];exact bot_le
  have h3:eLpNorm v 2 volume^2<⊤:=by
   rw[L7,e1];exact e2.trans_lt (hL2 _ hKc (hKs.trans s.2.1))
  exact(oO.1 h3).resolve_right aB5
 have hw:∀(j:Fin n)(θ:V n->ℂ),ContDiff ℝ ∞ θ->HasCompactSupport θ->tsupport θ⊆sR (fl.g x) (3*(S/3))->∫y,v y*v5 j θ y=0:=by
  intro j θ h1 h2 h3;have h3':tsupport θ⊆B:=h3.trans (by
   have h6:3*(S/3)=S:=by ring
   rw[h6];exact sY);have h4:=h3'.trans hSt;obtain⟨p1,p2⟩:=O2 fl hx θ h2 h4;have h5:=h j (O1 fl x θ) (O4 fl hx θ h1 h2 h4) p1 (p2.trans s.2.1);have C1:ContDiff ℝ 1 θ:=h1.of_le (by exact_mod_cast le_top);have zW:∀p,p∉tsupport θ->v5 j θ p=0:=by
   intro p hp;rw[D1 j (notMem_tsupport_iff_eventuallyEq.1 hp)];exact(I4 j).zero p
  have mW:Measurable (v5 j θ):=by
   have h6:∀w,Continuous (λp=>fderiv ℝ θ p w):=λw=>
    (C1.continuous_fderiv (by norm_num)).clm_apply wX;unfold v5;exact(((h6 _).add (wX.mul (h6 _))).div_const 2).measurable
  rw[O6 fl hx (λy=>u y*G1 fl j (O1 fl x θ) y) (λp=>v p*v5 j θ p) (hvm.mul mW).aestronglyMeasurable]at h5
  ·rw[←h5];refine(aK6 λp hp=>?_).symm;rw[zW p λh6=>hp (h4 h6),aA5]
  ·intro y hy;have h6:G1 fl j (O1 fl x θ) y=0:=I9 fl (I4 j) λh7=>hy (p2 h7);rw[h6,aA5]
  ·intro y hy;have h6:G1 fl j (O1 fl x θ) y=v5 j θ (fl.g y):=O5 fl (I4 j) hx θ hy;rw[h6];by_cases h7:fl.g y∈tsupport θ
   ·simp only[v];rw[xK (h3' h7),qI,G9 fl hx hy]
   ·rw[zW _ h7,aA5,aA5]
 obtain⟨F,F1,F2,F3⟩:=N4 v hvm hv2 (fl.g x) (S/3) (by positivity) hw;have hS3:S/3<=S:=by linarith
 refine⟨λy=>F (fl.g y),(F7 fl x).source∩fl.g⁻¹' sR (fl.g x) (S/3),(F7 fl x).open_source.inter (sT.preimage (H8 fl)),⟨s.1,sU (by positivity)⟩,aE7.trans s.2.1,?_,?_⟩
 ·rintro y ⟨-,hy⟩;have h1:DifferentiableAt ℂ F (fl.g y):=F1.differentiableAt (sT.mem_nhds (tG (by linarith) hy));have h2:MDifferentiableAt 𝓘(ℂ,V n) 𝓘(ℂ,V n) fl.g y:=
   (mdifferentiableAt_iff _ _).2 ⟨(H8 fl).continuousAt,differentiableWithinAt_pi.2 λj=>((mdifferentiableAt_iff _ _).1 (fl.holg j y)).2⟩;exact(h1.comp_mdifferentiableAt h2).mdifferentiableWithinAt
 ·have h1:∀ᵐp∂(((G3 fl).restrict (F7 fl x).source).map fl.g),p∈sR (fl.g x) (S/3)->v p=F p:=by
   rw[H9 fl hx];exact aH3 F3
  filter_upwards[(ae_restrict_iff' ms).1 (ae_of_ae_map mg.aemeasurable h1)]with y hy hyW;have h2:=hy hyW.1 hyW.2;rw[←h2];simp only[v];rw[xK (sY (tG hS3 hyW.2)),qI,G9 fl hx hyW.1]
lemma O9[OpensMeasurableSpace G]{p:G->Prop}(h:∀ᵐx∂(G3 fl),p x):∀ᵐx∂μ,p x:=by
 have mJ:Measurable λx=>‖fl.J x‖ₑ^2:=(fl.holJ.continuous.measurable.enorm).pow_const 2;have h1:=(ae_withDensity_iff mJ).1 h;have h2:∀ᵐx∂μ,x∈fl.U:=by
  rw[ae_iff];exact fl.null
 filter_upwards[h1,h2]with x hx hxU;exact hx (aD2 2 (enorm_ne_zero.2 (fl.J_ne x hxU)))
theorem P0[T2Space G][BorelSpace G][SecondCountableTopology G][μ.IsOpenPosMeasure](u:G->ℂ)(hum:Measurable u)(hL2:∀K:Set G,IsCompact K->K⊆fl.U->∫⁻x in K,‖u x‖ₑ^2∂(G3 fl)<⊤)
 (h:∀(j:Fin n)(θ:G->ℂ),G2 fl ∞ θ->HasCompactSupport θ->tsupport θ⊆fl.U->∫x,u x*G1 fl j θ x∂(G3 fl)=0):
 ∃F:G->ℂ,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) F fl.U/\∀ᵐx∂μ,u x=F x:=by
 have loc:∀x:G,∃(F:G->ℂ)(W:Set G),x∈fl.U->IsOpen W/\x∈W/\W⊆fl.U/\MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) F W/\∀ᵐy∂μ,y∈W->u y=F y:=by
  intro x;by_cases hx:x∈fl.U
  ·obtain⟨F,W,a,b,c,d,e⟩:=O8 fl u hum hL2 h x hx;exact⟨F,W,λ_=>⟨a,b,c,d,O9 fl e⟩⟩
  ·exact⟨u,∅,λh=>absurd h hx⟩
 choose F W hFW using loc;have agree:∀x∈fl.U,∀y∈fl.U,∀z∈W x∩W y,F x z=F y z:=by
  intro x hx y hy;obtain⟨a1,-,-,d1,e1⟩:=hFW x hx;obtain⟨a2,-,-,d2,e2⟩:=hFW y hy;have h1:F x=ᵐ[μ.restrict (W x∩W y)]F y:=by
   refine(ae_restrict_iff' (a1.inter a2).measurableSet).2 ?_;filter_upwards[e1,e2]with z h1 h2 hz;rw[←h1 hz.1,←h2 hz.2]
  exact sO h1 (a1.inter a2) (d1.continuousOn.mono aE7) (d2.continuousOn.mono aK4)
 have near:∀x∈fl.U,∀y∈W x,F y y=F x y:=by
  intro x hx y hy;have hyU:=(hFW x hx).2.2.1 hy;exact agree y hyU x hx y ⟨(hFW y hyU).2.1,hy⟩
 refine⟨λx=>F x x,?_,?_⟩
 ·intro x hx;obtain⟨a,b,-,d,-⟩:=hFW x hx;have h1:MDifferentiableAt 𝓘(ℂ,V n) 𝓘(ℂ) (F x) x:=d.mdifferentiableAt (a.mem_nhds b);refine(h1.congr_of_eventuallyEq ?_).mdifferentiableWithinAt;filter_upwards[a.mem_nhds b]with y hy;exact near x hx y hy
 ·obtain⟨t,ht,htU⟩:=TopologicalSpace.isOpen_iUnion_countable (λx:fl.U=>W x) (λx=>(hFW x x.2).1);have h2:∀ᵐx∂μ,x∈fl.U:=by
   rw[ae_iff];exact fl.null
  have h3:∀ᵐy∂μ,∀x∈t,y∈W x->u y=F x y:=(ae_ball_iff ht).2 λx _=>(hFW x x.2).2.2.2.2;filter_upwards[h2,h3]with y hy h4;have h5:y∈⋃x:fl.U,W x:=aC4.2 ⟨⟨y,hy⟩,(hFW y hy).2.1⟩;rw[←htU]at h5;simp only[aC4,exists_prop]at h5;obtain⟨x,hx,hyx⟩:=h5;rw[h4 x hx hyx,near x x.2 y hyx]
theorem P1[T2Space G][BorelSpace G][SecondCountableTopology G][μ.IsOpenPosMeasure](u:G->ℂ)(hum:Measurable u)(hL2:∀K:Set G,IsCompact K->∫⁻x in K,‖fl.J x*u x‖ₑ^2∂μ<⊤)
 (h:∀(j:Fin n)(θ:G->ℂ),G2 fl ∞ θ->HasCompactSupport θ->tsupport θ⊆fl.U->∫x,u x*G1 fl j θ x∂(G3 fl)=0):
 ∃H:G->ℂ,a0 n H/\∀ᵐx∂μ,fl.J x*u x=H x:=by
 have mJ:Measurable λx=>‖fl.J x‖ₑ^2:=(fl.holJ.continuous.measurable.enorm).pow_const 2;obtain⟨F,F1,F2⟩:=P0 fl u hum (λK hK _=>by
  have e:∫⁻x in K,‖u x‖ₑ^2∂(G3 fl)=∫⁻x in K,‖fl.J x*u x‖ₑ^2∂μ:=by
   rw[G3,restrict_withDensity hK.measurableSet,aC0 _ mJ (hum.enorm.pow_const 2)];refine xE λx=>?_;rw[tZ,aF0,mul_pow]
  rw[e];exact hL2 K hK) h;have m1:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (λx=>fl.J x*F x) fl.U:=λx hx=>
  (fl.holJ x).mdifferentiableWithinAt.mul (F1 x hx);obtain⟨H,H1,H2⟩:=fl.removable _ m1 λK hK=>by
  refine lt_of_eq_of_lt (aH2 ?_) (hL2 K hK);refine aH3 ?_;filter_upwards[F2]with x hx;rw[hx]
 refine⟨H,H1,?_⟩;have h2:∀ᵐx∂μ,x∈fl.U:=by
  rw[ae_iff];exact fl.null
 filter_upwards[F2,h2]with x hx hxU;rw[H2 x hxU,hx]
def P2(θ:G->ℂ):Prop:=G2 fl ∞ θ/\HasCompactSupport θ/\tsupport θ⊆fl.U
def P3(φ:G->ℝ):Prop:=G2 fl ∞ (λq=>((φ q:ℝ):ℂ))
noncomputable def Lv(φ:G->ℝ)(x:G)(v:Fin n->ℂ):ℝ:=(∑j,∑k,G0 fl j (G1 fl k (λq=>((φ q:ℝ):ℂ))) x*v j*conj (v k)).re
def Qf(M:Fin n->Fin n->ℂ)(v:Fin n->ℂ):ℝ:=(∑j,∑k,M j k*v j*conj (v k)).re
noncomputable def P4(u:G->ℂ)(φ:G->ℝ):ENNReal:=∫⁻x,‖u x‖ₑ^2*lB (vA (-φ x))∂(G3 fl)
structure P5(K:Set G)where
 ψ:G->ℝ
 sm:P3 fl ψ
 nn:∀x,0<=ψ x
 zero:∀x∈K,ψ x=0
 levi:∀x∈fl.U,∀v,0<=Lv fl ψ x v
 χ:ℕ->G->ℝ
 χsm:∀ν,P3 fl (χ ν)
 χ0:∀ν x,0<=χ ν x
 χ1:∀ν x,χ ν x<=1
 χc:∀ν,HasCompactSupport (χ ν)
 χU:∀ν,tsupport (χ ν)⊆fl.U
 χe:∀x∈fl.U,∀ᶠν in atTop,χ ν=ᶠ[𝓝 x]λ_=>1
 χd:∀ν x,∑j,‖G1 fl j (λq=>((χ ν q:ℝ):ℂ)) x‖^2<=vA (ψ x)
def W1(φ ψ:G->ℝ)(A:ℝ)(x:G):ℝ:=φ x+A*ψ x^2
def W2(φ ψ:G->ℝ)(A:ℝ)(x:G):ℝ:=φ x+ψ x+A*ψ x^2
def W3(φ ψ:G->ℝ)(A:ℝ)(x:G):ℝ:=φ x+2*ψ x+A*ψ x^2
noncomputable def Ts(φ ψ:G->ℝ)(A:ℝ)(α:Fin n->G->ℂ)(x:G):ℂ:=
 -((vA (-ψ x):ℝ):ℂ)*∑j,K5 fl (W2 φ ψ A) j (α j) x
def P6(φ ψ:G->ℝ)(A:ℝ)(α:Fin n->G->ℂ)(w:G->ℂ):Prop:=∀θ,P2 fl θ->∑j,∫x,G1 fl j θ x*conj (α j x)*((vA (-W2 φ ψ A x):ℝ):ℂ)∂(G3 fl)=∫x,θ x*conj (w x)*((vA (-W1 φ ψ A x):ℝ):ℂ)∂(G3 fl)
def P7(α:Fin n->G->ℂ):Prop:=∀θ,P2 fl θ->∀j k,∫x,α k x*G1 fl j θ x∂(G3 fl)=∫x,α j x*G1 fl k θ x∂(G3 fl)
structure P8(φ:G->ℝ)(M:G->Fin n->Fin n->ℂ):Prop where
 sm:P3 fl φ
 meas:∀j k,Measurable λx=>M x j k
 nn:∀x∈fl.U,∀v,0<=Qf (M x) v
 le:∀x∈fl.U,∀v,Qf (M x) v<=Lv fl φ x v
def P9:Prop:=∀(K:Set G)(c:P5 fl K)(φ:G->ℝ)(M:G->Fin n->Fin n->ℂ)(A:ℝ),P8 fl φ M->1<=A->∀(α:Fin n->G->ℂ)(w:G->ℂ),(∀j,Measurable (α j))->Measurable w->(∀j,P4 fl (α j) (W2 φ c.ψ A)<⊤)->P4 fl w (W1 φ c.ψ A)<⊤->P6 fl φ c.ψ A α w->P7 fl α->∫⁻x,lB (Qf (M x) λj=>α j x)*lB (vA (-W3 φ c.ψ A x))∂(G3 fl)<=lB (1+1/A)*P4 fl w (W1 φ c.ψ A)
def Q0(M:G->Fin n->Fin n->ℂ){r:ℕ}(u₀:Fin r->G->ℂ)(b:G->ENNReal):Prop:=∀x∈fl.U,∀v:Fin r->Fin n->ℂ,‖∑i,∑j,G1 fl j (u₀ i) x*conj (v i j)‖ₑ^2<=b x*lB (∑i,Qf (M x) (v i))
def Q1:Prop:=∀(K:Set G)(c:P5 fl K)(φ:G->ℝ)(M:G->Fin n->Fin n->ℂ)(A:ℝ),P8 fl φ M->1<=A->∀(r:ℕ)(u₀:Fin r->G->ℂ)(b:G->ENNReal)(B:ENNReal),(∀i,G2 fl ∞ (u₀ i))->(∀i,Measurable (u₀ i))->(∀i,P4 fl (u₀ i) (W1 φ c.ψ A)<⊤)->Measurable b->Q0 fl M u₀ b->∫⁻x,b x*lB (vA (-W1 φ c.ψ A x))∂(G3 fl)<=B->∀v:Fin r->Fin n->G->ℂ,(∀i j,P2 fl (v i j))->‖∑i,∫x,u₀ i x*conj (Ts fl φ c.ψ A (v i) x)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)∂(G3 fl)‖ₑ^2<=B*lB (1+1/A)*∑i,P4 fl (Ts fl φ c.ψ A (v i)) (W1 φ c.ψ A)
def Q2:Prop:=∀K:Set G,IsCompact K->K⊆fl.U->Nonempty (P5 fl K)
noncomputable def Q3(s:ℕ->G->ℂ)(x:G):ℝ:=(Sq s x).toReal
structure Q4(s:ℕ->G->ℂ):Prop where
 hol:∀i,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (s i) fl.U
 bdd:∀x∈fl.U,∃W:Set G,IsOpen W/\x∈W/\∃C:ℝ≥0,∀y∈W,Sq s y<=C
structure Q5:Prop where
 sm:∀s,Q4 fl s->P3 fl (Q3 s)
 sq:∀s,Q4 fl s->∀x∈fl.U,Summable (λi=>‖s i x‖^2)/\
  Q3 s x=∑'i,‖s i x‖^2/\∀j,Summable λi=>‖G0 fl j (s i) x‖^2
 d1:∀s,Q4 fl s->∀x∈fl.U,∀j,G0 fl j (λq=>((Q3 s q:ℝ):ℂ)) x=
  ∑'i,G0 fl j (s i) x*conj (s i x)
 d2:∀s,Q4 fl s->∀x∈fl.U,∀j k,
  G0 fl j (G1 fl k (λq=>((Q3 s q:ℝ):ℂ))) x=
   ∑'i,G0 fl j (s i) x*conj (G0 fl k (s i) x)
 logsm:∀s,Q4 fl s->∀e:ℝ,0<=e->(∀x∈fl.U,0<e+Q3 s x)->
  P3 fl (λx=>vB (e+Q3 s x))
 loglv:∀s,Q4 fl s->∀e:ℝ,0<=e->(∀x∈fl.U,0<e+Q3 s x)->∀x∈fl.U,∀v,
  Lv fl (λx=>vB (e+Q3 s x)) x v=
   (∑'i,‖∑j,G0 fl j (s i) x*v j‖^2)/(e+Q3 s x)-
     ‖∑'i,(∑j,G0 fl j (s i) x*v j)*conj (s i x)‖^2/(e+Q3 s x)^2
 lognn:∀s,Q4 fl s->∀e:ℝ,0<=e->(∀x∈fl.U,0<e+Q3 s x)->∀x∈fl.U,∀v,
  0<=Lv fl (λx=>vB (e+Q3 s x)) x v
def Q6:Prop:=∀(J:ℕ)(t:Fin J->G->ℂ),(∀j,a0 n (t j))->∀K O:Set G,IsCompact K->IsOpen O->K⊆O->IsCompact (closure O)->(∀x∈closure O\interior K,a9 n t x)->∃(C:ℝ≥0)(χ:G->ℝ),Continuous χ/\(∀x,0<=χ x/\χ x<=1)/\P3 fl χ/\(∀x∈K,χ x=1)/\(∀x,x∉O->χ x=0)/\(∀x∈fl.U,x∉O\K->∀j,G1 fl j (λq=>((χ q:ℝ):ℂ)) x=0)/\∀x∈fl.U,∀v:Fin n->ℂ,‖∑j,G1 fl j (λq=>((χ q:ℝ):ℂ)) x*conj (v j)‖^2<=C*∑i,‖∑j,G0 fl j (t i) x*v j‖^2
def Q7:Prop:=∀a:ℕ->G->ℂ,Q4 fl a->(∀x∈fl.U,Sq a x≠0)->∀(r:ℕ),(∀i,G2 fl ∞ (λx=>conj (a i x)/((Q3 a x:ℝ):ℂ)))/\∀x∈fl.U,∀v:Fin r->Fin n->ℂ,Q3 a x*‖∑i:Fin r,∑j,G1 fl j (λy=>conj (a i y)/((Q3 a y:ℝ):ℂ)) x*conj (v i j)‖^2<=n*∑i,Lv fl (λy=>vB (Q3 a y)) x (v i)
noncomputable def Dv(η:Fin n->G->ℂ)(x:G):ℂ:=∑j,G1 fl j (η j) x
def Q8:Prop:=∀(φ:G->ℝ)(M:G->Fin n->Fin n->ℂ),P8 fl φ M->∀(r:ℕ)(u₀:Fin r->G->ℂ)(b:G->ENNReal)(B:ENNReal),(∀i,G2 fl ∞ (u₀ i))->(∀i,Measurable (u₀ i))->(∀i,P4 fl (u₀ i) φ<⊤)->Measurable b->Q0 fl M u₀ b->∫⁻x,b x*lB (vA (-φ x))∂(G3 fl)<=B->∀η:Fin r->Fin n->G->ℂ,(∀i j,P2 fl (η i j))->‖∑i,∫x,u₀ i x*Dv fl (η i) x∂(G3 fl)‖ₑ^2<=B*∑i,∫⁻x,‖Dv fl (η i) x‖ₑ^2*lB (vA (φ x))∂(G3 fl)
end
section
variable {G:Type*}[TopologicalSpace G][Group G]{n:ℕ}[ChartedSpace (V n) G][LieGroup 𝓘(ℂ,V n) ω G]
lemma Q9(a:G):MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n) (λy:G=>a*y):=(xP (I:=𝓘(ℂ,V n)) (n:=ω) (a:=a)).mdifferentiable (by simp)
lemma R0{f:G->ℂ}(hf:a0 n f){π:G->G}(hπ:∀x,∃(a:G)(N:Set G),IsOpen N/\x∈N/\∀y∈N,π y=a*y):a0 n (λx=>f (π x)):=by
 intro x;obtain⟨a,N,hN,hxN,h⟩:=hπ x;have h1:MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ) (λy=>f (a*y)):=rM hf (Q9 (n:=n) a);refine(h1 x).congr_of_eventuallyEq ?_;filter_upwards[hN.mem_nhds hxN]with y hy;simp only[h y hy]
lemma R4{f:G->ℂ}(hf:a0 n f)(κ:ℂ):a0 n (λx=>κ*f x):=z9 λx=>(d5 hf x).const_mul κ
variable[IsTopologicalGroup G]
lemma R5{J0:G->ℂ}(hJ:a0 n J0)(h1:J0 1≠0){π:G->G}(hπ:∀x,∃(a:G)(N:Set G),IsOpen N/\x∈N/\∀y∈N,π y=a*y)(hπ1:∀x,π x∈connectedComponent (1:G)){κ:ℂ}(hκ:κ≠0)(x:G):¬∀ᶠy in 𝓝 x,κ*J0 (π y)=0:=by
 intro h0;obtain⟨a,N,hN,hxN,h⟩:=hπ x;refine B4 hJ h1 (hπ1 x) ?_;rw[h x hxN];have h2:∀ᶠy in 𝓝 x,J0 (a*y)=0:=by
  filter_upwards[h0,hN.mem_nhds hxN]with y hy hyN;rw[h y hyN]at hy;exact(aI1.1 hy).resolve_left hκ
 have h3:Tendsto (λz:G=>a⁻¹*z) (𝓝 (a*x)) (𝓝 x):=by
  have h4:ContinuousAt (λz:G=>a⁻¹*z) (a*x):=(wX.mul aB7).continuousAt;have h5:=h4.tendsto;simp only[aI7]at h5;exact h5
 filter_upwards[h3.eventually h2]with z hz;rwa[yN]at hz
variable[T2Space G][SecondCountableTopology G][MeasurableSpace G][BorelSpace G]
lemma R6(μ:Measure G)[μ.IsHaarMeasure]{e:OpenPartialHomeomorph G (V n)}(he:e=chartAt (V n) (1:G)):∃ρ:ℝ,0<ρ/\sR (e 1) ρ⊆e.target/\∀(x:G)(f:G->ℂ)(W:Set G),IsOpen W->ContinuousOn f W->(∀K:Set G,IsCompact K->∫⁻y in K,‖f y‖ₑ^2∂μ<⊤)->∫⁻p in sR (e 1) ρ∩{p| x*e.symm p∈W},‖f (x*e.symm p)‖ₑ^2≠⊤:=by
 classical
 have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have h1t:e 1∈e.target:=e.map_source h1s;obtain⟨P,hPo,h1P,hPt,hPβ,c,hc0,hct,hc⟩:=y5 μ he;have hβ:∀ᶠp in 𝓝 (e 1),‖x6 e p‖ₑ<2:=by
  have h2:ContinuousAt (λp=>‖x6 e p‖ₑ) (e 1):=xB.continuousAt.comp ((x8 he).continuousAt (e.open_target.mem_nhds h1t));refine h2.eventually_lt zH ?_;simp only[x9 h1s,enorm_one];exact ENNReal.one_lt_two
 obtain⟨ρ,hρ,hρP⟩:=sS.mem_iff.1 (zJ (hPo.mem_nhds h1P) hβ);have hρt:sQ (e 1) ρ⊆e.target:=λp hp=>hPt (hρP hp).1;refine⟨ρ,hρ,sY.trans hρt,λx f W hW hf hI=>?_⟩;obtain⟨K,hKd⟩:∃K,K=(λy=>x*y) '' (e.symm '' sQ (e 1) ρ):=⟨_,rfl⟩;have hK:IsCompact K:=by
  rw[hKd];exact((xT _ _).image_of_continuousOn (e.continuousOn_symm.mono hρt)).image (wX.mul aB7)
 obtain⟨F,hFd⟩:∃F:G->ENNReal,F=(K∩W).indicator (λz=>‖f z‖ₑ^2):=⟨_,rfl⟩;have hFm:Measurable F:=by
  have h2:Measurable (W.indicator f):=by
   refine aM1 hW.measurableSet ?_ ?_
   ·have h3:W.domRestrict (W.indicator f)=W.domRestrict f:=
     funext λz=>xK z.2 f;rw[h3];exact(aM2.1 hf).measurable
   ·have h3:Wᶜ.domRestrict (W.indicator f)=λ_=>0:=
     funext λz=>xL z.2 f;rw[h3];exact yX
  have h3:F=K.indicator (λz=>‖W.indicator f z‖ₑ^2):=by
   rw[hFd];ext z;by_cases h4:z∈K<;>by_cases h5:z∈W<;>simp[h4,h5]
  rw[h3];exact(h2.enorm.pow_const 2).indicator hK.isClosed.measurableSet
 have h4:∫⁻y,F (x*y)∂μ<⊤:=by
  rw[aG2 F x,hFd,xI (hK.isClosed.measurableSet.inter hW.measurableSet)];exact(xV aE7).trans_lt (hI K hK)
 rw[hc (λy=>F (x*y)) (hFm.comp (measurable_const_mul x)) (λy hy=>?_)]at h4
 ·have h5:∫⁻p in P,(‖x6 e p‖ₑ^2)⁻¹*F (x*e.symm p)<⊤:=ENNReal.lt_top_of_mul_ne_top_right h4.ne hc0;have h6:∫⁻p in sR (e 1) ρ∩{p| x*e.symm p∈W},‖f (x*e.symm p)‖ₑ^2<=∫⁻p in P,4*((‖x6 e p‖ₑ^2)⁻¹*F (x*e.symm p)):=by
   have h7:IsOpen (sR (e 1) ρ∩{p| x*e.symm p∈W}):=by
    refine kR (f:=λp=>x*e.symm p) ?_ sT hW;exact aI2.mul (e.continuousOn_symm.mono (sY.trans hρt))
   have h12:sR (e 1) ρ∩{p| x*e.symm p∈W}⊆P:=λp hp=>
    (hρP (sY hp.1)).1;refine(xD h7.measurableSet (g:=λp=>4*((‖x6 e p‖ₑ^2)⁻¹*F (x*e.symm p))) λp hp=>?_).trans (xV h12);have h8:F (x*e.symm p)=‖f (x*e.symm p)‖ₑ^2:=by
    have h13:x*e.symm p∈K:=by
     rw[hKd];exact⟨_,⟨p,sY hp.1,rfl⟩,rfl⟩
    rw[hFd,xK (show x*e.symm p∈K∩W from⟨h13,hp.2⟩)]
   have h9:‖x6 e p‖ₑ^2<=4:=by
    have h10:‖x6 e p‖ₑ<=2:=(hρP (sY hp.1)).2.le
    calc
     ‖x6 e p‖ₑ^2<=2^2:=by gcongr
     _=4:=by norm_num
   have h11:(1:ENNReal)<=4*(‖x6 e p‖ₑ^2)⁻¹:=by
    calc
     (1:ENNReal)=4*4⁻¹:=(nJ (by norm_num) (by norm_num)).symm
     _<=_:=by gcongr
   rw[h8,←mul_assoc];exact le_mul_of_one_le_left' h11
  refine(h6.trans_lt ?_).ne;rw[aB9 _ _ (by norm_num)];exact lV (by norm_num) h5
 ·rw[hFd];refine xL (λh=>hy ?_) _;have h2:=h.1;rw[hKd]at h2;obtain⟨_,⟨p,hp,rfl⟩,h3⟩:=h2;exact⟨p,(hρP hp).1,mul_left_cancel h3⟩
lemma R7(μ:Measure G)[μ.IsHaarMeasure]{J:G->ℂ}(hJ:a0 n J)(hJ0:∀x,¬∀ᶠy in 𝓝 x,J y=0){f:G->ℂ}(hf:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f {x| J x≠0})(hI:∀K:Set G,IsCompact K->∫⁻x in K,‖f x‖ₑ^2∂μ<⊤)(x:G):∃(N:Set G)(F:G->ℂ),IsOpen N/\x∈N/\MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) F N/\∀y∈N,J y≠0->F y=f y:=by
 obtain⟨e,he⟩:∃e:OpenPartialHomeomorph G (V n),e=chartAt (V n) (1:G):=⟨_,rfl⟩;have h1s:(1:G)∈e.source:=by rw[he];exact xS _ _
 have hW:IsOpen {x| J x≠0}:=isOpen_ne_fun hJ.continuous wX;obtain⟨ρ,hρ,hρt,hL⟩:=R6 μ he;obtain⟨v,hv⟩:=B5 he hJ (hJ0 x);have hd:DifferentiableOn ℂ (λp=>f (x*e.symm p)) (sR (e 1) ρ∩(λp=>J (x*e.symm p))⁻¹' {0}ᶜ):=by
  have h2:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (λy=>f (x*y)) (e.source∩{y| J (x*y)≠0}):=MDifferentiableOn.comp (u:={x| J x≠0}) hf (Q9 (n:=n) x).mdifferentiableOn
   λy hy=>hy.2;refine((x3 (x4 he) aE7).1 h2).mono λp hp=>?_;have h3:=hρt hp.1;exact⟨e.symm p,⟨e.map_target h3,hp.2⟩,e.right_inv h3⟩
 obtain⟨δ,hδ,hδt,F,hF,hFf⟩:=w9 sT ((A0 hJ e he x).mono hρt) (sU hρ) hv hd (hL x f _ hW hf.continuousOn hI);obtain⟨N,hNs,hNo,hxN⟩:=aJ3.1 (B3 h1s x (sW (e 1) hδ));refine⟨N,λy=>F (e (x⁻¹*y)),hNo,hxN,?_,λy hy hJy=>?_⟩
 ·have h2:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (λz=>F (e z)) (e.source∩e⁻¹' sR (e 1) δ):=by
   refine(x3 (x4 he) aE7).2 ?_;have h3:e '' (e.source∩e⁻¹' sR (e 1) δ)⊆sR (e 1) δ:=by
    rintro _ ⟨z,hz,rfl⟩;exact hz.2
   refine(hF.mono h3).congr λp hp=>?_;simp only[e.right_inv (hρt (hδt (h3 hp)))]
  have h4:=MDifferentiableOn.comp (s:=N) h2 (Q9 (n:=n) x⁻¹).mdifferentiableOn λy hy=>hNs hy;exact h4
 ·have h2:=hNs hy;have h3:=hFf _ h2.2;simp only[e.left_inv h2.1,yN]at h3;exact h3 hJy
lemma R8(μ:Measure G)[μ.IsHaarMeasure]{J:G->ℂ}(hJ:a0 n J)(hJ0:∀x,¬∀ᶠy in 𝓝 x,J y=0){f:G->ℂ}(hf:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f {x| J x≠0})(hI:∀K:Set G,IsCompact K->∫⁻x in K,‖f x‖ₑ^2∂μ<⊤):∃F:G->ℂ,a0 n F/\∀x,J x≠0->F x=f x:=by
 choose N F hN hxN hF hFf using R7 μ hJ hJ0 hf hI;have h1:∀x,∀z∈N x,F z z=F x z:=by
  intro x z hz;by_contra hne;refine hJ0 z ?_;have h2:ContinuousAt (F z) z:=(hF z).continuousOn.continuousAt ((hN z).mem_nhds (hxN z));have h3:ContinuousAt (F x) z:=(hF x).continuousOn.continuousAt ((hN x).mem_nhds hz);filter_upwards[(h2.sub h3).eventually_ne (sub_ne_zero.2 hne),(hN z).mem_nhds (hxN z),(hN x).mem_nhds hz]with y hy hyz hyx;by_contra hJy;exact hy (aL9.2 ((hFf z y hyz hJy).trans (hFf x y hyx hJy).symm))
 refine⟨λx=>F x x,λx=>?_,λx hx=>hFf x x (hxN x) hx⟩;refine((hF x).mdifferentiableAt ((hN x).mem_nhds (hxN x))).congr_of_eventuallyEq ?_;filter_upwards[(hN x).mem_nhds (hxN x)]with z hz using h1 x z hz
lemma R9[LocallyCompactSpace G](hst:stein n G){J:G->ℂ}(hJ:a0 n J):∃s:ℕ->G->ℂ,(∀i,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (s i) {x| J x≠0})/\(∀x∈{x| J x≠0},∃W:Set G,IsOpen W/\x∈W/\∃C:ℝ≥0,∀y∈W,Sq s y<=C)/\∀R:ℝ≥0,∃K:Set G,IsCompact K/\K⊆{x| J x≠0}/\{x∈{x| J x≠0}| Sq s x<=R}⊆K:=by
 obtain⟨s,hs,hsb,hsK⟩:=z8 (n:=n) hst.1;refine⟨y6 s (y9 λx=>(J x)⁻¹),y8 (P:=λf=>MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f {x| J x≠0}) (λi=>(hs i).mdifferentiableOn) ?_,
  λx hx=>?_,λR=>?_⟩
 ·intro i;unfold y9
  split_ifs
  ·intro x hx;have h1:MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (λz:ℂ=>z⁻¹) (J x):=(aM3 hx).mdifferentiableAt;exact(h1.comp x (hJ x)).mdifferentiableWithinAt
  ·exact mdifferentiable_const.mdifferentiableOn
 ·obtain⟨L,hL,hxL⟩:=exists_compact_mem_nhds x;obtain⟨M,hM⟩:=hsb L hL;have h1:ContinuousAt (λy=>‖(J y)⁻¹‖₊) x:=(hJ.continuous.continuousAt.inv₀ hx).nnnorm;have h2:∀ᶠy in 𝓝 x,‖(J y)⁻¹‖₊< ‖(J x)⁻¹‖₊+1:=h1.eventually_lt zH (lt_add_one _);obtain⟨W,hW,hWo,hxW⟩:=aJ3.1 (zJ hxL h2);refine⟨W,hWo,hxW,M+(‖(J x)⁻¹‖₊+1)^2,λy hy=>?_⟩;rw[y7,z3];push_cast;refine add_le_add (hM y (hW hy).1) ?_;have h3:‖(J y)⁻¹‖₊<=‖(J x)⁻¹‖₊+1:=(hW hy).2.le;have h4:‖(J y)⁻¹‖ₑ<=((‖(J x)⁻¹‖₊+1:ℝ≥0):ENNReal):=oB.2 h3;push_cast at h4;gcongr
 ·obtain⟨K,hK,hKs⟩:=hsK R;refine⟨K∩{x| 1<=R*‖J x‖₊^2},hK.inter_right (aE5 wX (wX.mul (hJ.continuous.nnnorm.pow 2))),λx hx h0=>?_,λx hx=>?_⟩
  ·have h1:=hx.2;simp only[aI8,h0,nnnorm_zero]at h1;norm_num at h1
  ·have h1:=hx.2;rw[y7,z3]at h1;refine⟨hKs (aD5.trans h1),?_⟩;have h2:‖(J x)⁻¹‖ₑ^2<=(R:ENNReal):=aD7.trans h1;have h3:‖(J x)⁻¹‖₊^2<=R:=by
    rw[aG4]at h2;exact_mod_cast h2
   have h4:‖J x‖₊≠0:=nnnorm_ne_zero_iff.2 hx.1
   calc
    (1:ℝ≥0)=‖(J x)⁻¹‖₊^2*‖J x‖₊^2:=by
     rw[nnnorm_inv,←mul_pow,aE9 h4,one_pow]
    _<=R*‖J x‖₊^2:=by gcongr
lemma S5{c:ENNReal}(hc0:c≠0)(hct:c≠⊤):∃κ:ℂ,κ≠0/\c*‖κ‖ₑ^2=1:=by
 lift c to ℝ≥0 using hct
 have h0:c≠0:=by exact_mod_cast hc0
 have h1:‖(((tN c⁻¹:ℝ≥0):ℝ):ℂ)‖₊=tN c⁻¹:=by
  ext;simp
 have h2:c*‖(((tN c⁻¹:ℝ≥0):ℝ):ℂ)‖₊^2=1:=by rw[h1,NNReal.sq_sqrt,wM h0]
 refine⟨(((tN c⁻¹:ℝ≥0):ℝ):ℂ),λh=>?_,?_⟩
 ·rw[h]at h2;simp at h2
 ·rw[aG4];exact_mod_cast h2
theorem S6(hst:stein n G)(H:c0 n G)(μ:Measure G)[μ.IsHaarMeasure]:Nonempty (v6 n G μ):=by
 have:LocallyCompactSpace G:=iC (V n) G;obtain⟨e,he⟩:∃e:OpenPartialHomeomorph G (V n),e=chartAt (V n) (1:G):=⟨_,rfl⟩;obtain⟨P,hPo,h1P,hPt,hPβ,c,hc0,hct,hc⟩:=y5 μ he;obtain⟨κ,hκ0,hκ⟩:=S5 hc0 hct;obtain⟨π,hπ,hπ1⟩:=B0 (G:=G) n;have hg:∀j,a0 n (H.g j):=λj=>(H.exp j).1;have hJ':a0 n (A4 e H.g):=A6 he hg;have hJ:a0 n (λx=>κ*A4 e H.g (π x)):=R4 (R0 hJ' hπ) κ;have hJ0:∀x,¬∀ᶠy in 𝓝 x,κ*A4 e H.g (π y)=0:=R5 hJ' (A8 he hg (H.imm 1 (aE2 H.one_mem))) hπ hπ1 hκ0;have hU:IsOpen {x| κ*A4 e H.g (π x)≠0}:=isOpen_ne_fun hJ.continuous wX;obtain⟨s,hs1,hs2,hs3⟩:=R9 hst hJ;refine⟨{
  g:=λx j=>H.g j (π x)
  J:=λx=>κ*A4 e H.g (π x)
  U:={x| κ*A4 e H.g (π x)≠0}
  isOpen:=hU
  null:=?_
  holg:=λj=>R0 (hg j) hπ
  holJ:=hJ
  J_ne:=λx hx=>hx
  loc:=λx hx=>?_
  removable:=λf hf hI=>R8 μ hJ hJ0 hf hI
  s:=s
  hols:=hs1
  bdds:=hs2
  exh:=hs3}⟩
 ·have h1:=B6 μ hJ hJ0;have h2:{x| κ*A4 e H.g (π x)≠0}ᶜ={x| κ*A4 e H.g (π x)=0}:=by ext x;simp only[mem_compl_iff,aI8,not_not]
  rw[h2];exact h1
 ·obtain⟨a,N,hN,hxN,h⟩:=hπ x;exact A9 (g':=λx j=>H.g j (π x)) μ he hPo h1P hPt hPβ hc hκ hg hJ.continuous hU (λy hy=>hy) hN hxN hx (λy hy j=>congrArg (H.g j) (h y hy)) (λy hy=>congrArg (λz=>κ*A4 e H.g z) (h y hy))
end
section
variable {n:ℕ}
lemma S7(L:V n→L[ℝ] ℂ)(v:V n):L v=∑j,(((v j).re:ℂ)*L (tY j 1)+((v j).im:ℂ)*L (tY j iI)):=by
 have h1:v=∑j,((v j).re•(tY j (1:ℂ):V n)+(v j).im•(tY j iI:V n)):=by
  have h2:∀j,(v j).re•(tY j (1:ℂ):V n)+(v j).im•(tY j iI:V n)=tY j (v j):=by
   intro j;rw[←uE,←uE,←Pi.single_add];congr 1;apply jC<;>simp
  simp only[h2];exact(Finset.univ_sum_single v).symm
 conv_lhs=>rw[h1]
 simp only[map_sum,map_add,aA9,iK]
lemma S8(u:V n->ℂ)(p v:V n):∑j,v5 j u p*conj (v j)=(fderiv ℝ u p v+iI*fderiv ℝ u p (iI•v))/2:=by
 rw[S7 (fderiv ℝ u p) v,S7 (fderiv ℝ u p) (iI•v),pO,
  ←pU,pV];refine pF rfl λj _=>?_;have h1:conj (v j)=((v j).re:ℂ)-((v j).im:ℂ)*iI:=by apply jC<;>simp
 have h2:((iI•v) j).re=-(v j).im:=by simp
 have h3:((iI•v) j).im=(v j).re:=by simp
 rw[h1,h2,h3];unfold v5;push_cast;linear_combination (-(((v j).im:ℂ)*fderiv ℝ u p (tY j iI))/2)*jD
lemma S9{u:V n->ℂ}{p:V n}(hu:DifferentiableAt ℂ u p)(v:V n):∑j,WD j u p*v j=fderiv ℝ u p v:=by
 rw[S7 (fderiv ℝ u p) v];refine pF rfl λj _=>?_;have e:(tY j iI:V n)=iI•tY j 1:=by rw[←uE,xG,mul_one]
 have h1:fderiv ℝ u p (tY j iI)=iI*fderiv ℝ u p (tY j 1):=by
  rw[hu.fderiv_restrictScalars ℝ];simp only[kK];rw[e,aA9,xG]
 unfold WD;rw[h1]
 conv_lhs=>rw[←jA (v j)]
 linear_combination (-(fderiv ℝ u p (tY j 1))*(((v j).re:ℂ)+((v j).im:ℂ)*iI)/2)*jD
lemma T0{J:ℕ}(w:Fin J->ℂ):‖w‖^2<=∑i,‖w i‖^2:=by
 have h0:0<=∑i,‖w i‖^2:=pH λi _=>by positivity
 have h1:‖w‖<=uT (∑i,‖w i‖^2):=by
  refine(pi_norm_le_iff_of_nonneg (uQ _)).2 λi=>vF ?_;exact oV (f:=λi=>‖w i‖^2) (λi _=>by positivity) (oX i)
 calc
  ‖w‖^2<=uT (∑i,‖w i‖^2)^2:=by gcongr
  _=_:=uR h0
lemma T5{J:ℕ}{T:Fin J->V n->ℂ}{p:V n}(hT:∀i,DifferentiableAt ℂ (T i) p){β:(Fin J->ℂ)->ℝ}(hβ:ContDiff ℝ ∞ β){M:ℝ}(hM:∀q,‖fderiv ℝ β q‖<=M){u:V n->ℂ}(hu:u=ᶠ[𝓝 p]λq=>((β λi=>T i q:ℝ):ℂ))(v:V n):‖∑j,v5 j u p*conj (v j)‖^2<=M^2*∑i,‖∑j,WD j (T i) p*v j‖^2:=by
 have hM0:0<=M:=(wT _).trans (hM 0);obtain⟨w,hw⟩:∃w:Fin J->ℂ,w=λi=>∑j,WD j (T i) p*v j:=⟨_,rfl⟩;have hd:∀i,DifferentiableAt ℝ (T i) p:=λi=>(hT i).restrictScalars ℝ;have h1:HasFDerivAt (λq i=>T i q) (kL λi=>fderiv ℝ (T i) p) p:=hasFDerivAt_pi.2 λi=>(hd i).hasFDerivAt;have h2:HasFDerivAt β (fderiv ℝ β λi=>T i p) (λi=>T i p):=(hβ.differentiable (by simp)).differentiableAt.hasFDerivAt;have h3:=(iO.hasFDerivAt (x:=β λi=>T i p)).comp p (h2.comp p h1);have h4:∀z,fderiv ℝ u p z=((fderiv ℝ β (λi=>T i p) (λi=>fderiv ℝ (T i) p z):ℝ):ℂ):=by
  intro z;rw[hu.fderiv_eq];exact congrArg (λL=>L z) h3.fderiv
 have h5:(λi=>fderiv ℝ (T i) p v)=w:=by rw[hw];funext i;exact(S9 (hT i) v).symm
 have h6:(λi=>fderiv ℝ (T i) p (iI•v))=iI•w:=by
  rw[hw];funext i;rw[←S9 (hT i),uB,xG,pO];refine pF rfl λj _=>?_;rw[uB,xG];ring
 rw[S8,h4,h4,h5,h6];obtain⟨L,hL⟩:∃L,L=fderiv ℝ β λi=>T i p:=⟨_,rfl⟩;have hLM:‖L‖<=M:=by rw[hL];exact hM _
 rw[←hL];have h7:‖((L w:ℝ):ℂ)‖<=M*‖w‖:=by
  rw[iF];exact(L.le_opNorm w).trans (by gcongr)
 have h8:‖iI*((L (iI•w):ℝ):ℂ)‖<=M*‖w‖:=by
  rw[zE,jE,one_mul,iF];refine(L.le_opNorm _).trans ?_;rw[wQ,jE,one_mul];gcongr
 have h9:‖(((L w:ℝ):ℂ)+iI*((L (iI•w):ℝ):ℂ))/2‖<=M*‖w‖:=by
  rw[aM4];have h10:=(zC (((L w:ℝ):ℂ)) (iI*((L (iI•w):ℝ):ℂ)));have h11:‖(2:ℂ)‖=2:=by simp
  rw[h11];linarith
 calc
  _<=(M*‖w‖)^2:=by gcongr
  _=M^2*‖w‖^2:=by ring
  _<=M^2*∑i,‖w i‖^2:=by gcongr;exact T0 w
  _=_:=by rw[hw]
variable {G:Type*}[TopologicalSpace G]{J:ℕ}
def T6(t:Fin J->G->ℂ)(M:ℝ)(b:G->ℝ):Prop:=∀x,∃β:(Fin J->ℂ)->ℝ,ContDiff ℝ ∞ β/\(∀p,‖fderiv ℝ β p‖<=M)/\(∀p,0<=β p/\β p<=1)/\b=ᶠ[𝓝 x]λz=>β λj=>t j z
lemma T7{t:Fin J->G->ℂ}{M:ℝ}{b:G->ℝ}(h:T6 t M b)(x:G):0<=b x/\b x<=1:=by
 obtain⟨β,_,_,h3,h4⟩:=h x;rw[h4.self_of_nhds];exact h3 _
lemma T8(t:Fin J->G->ℂ){M:ℝ}(hM:0<=M){c:ℝ}(h0:0<=c)(h1:c<=1):T6 t M (λ_=>c):=λx=>
 ⟨λ_=>c,aL6,λp=>by simpa using hM,λ_=>⟨h0,h1⟩,oT
   λ_=>rfl⟩
lemma T9{t:Fin J->G->ℂ}{M M':ℝ}{b b':G->ℝ}(h:T6 t M b)(h':T6 t M' b'):T6 t (M+M') (λx=>b x+b' x-b x*b' x):=by
 intro x;obtain⟨β,h1,h2,h3,h4⟩:=h x;obtain⟨β',h1',h2',h3',h4'⟩:=h' x;refine⟨λp=>β p+β' p-β p*β' p,(h1.add h1').sub (h1.mul h1'),λp=>?_,
  λp=>?_,?_⟩
 ·have d1:=(h1.differentiable (by simp) p).hasFDerivAt;have d2:=(h1'.differentiable (by simp) p).hasFDerivAt;have d3:=((d1.add d2).sub (d1.mul d2)).fderiv;have d4:fderiv ℝ (λp=>β p+β' p-β p*β' p) p=(1-β' p)•fderiv ℝ β p+(1-β p)•fderiv ℝ β' p:=by
   refine Eq.trans d3 ?_;ext z;simp;ring
  rw[d4];refine(zC _ _).trans (add_le_add ?_ ?_)
  ·rw[wQ,uZ (by linarith[(h3' p).2])];exact(aF5 (wT _) (by linarith[(h3' p).1])).trans (h2 p)
  ·rw[wQ,uZ (by linarith[(h3 p).2])];exact(aF5 (wT _) (by linarith[(h3 p).1])).trans (h2' p)
 ·constructor
  ·nlinarith[h3 p,h3' p,yS (h3 p).1 (aM5.2 (h3' p).2)]
  ·nlinarith[h3 p,h3' p,yS (aM5.2 (h3 p).2) (aM5.2 (h3' p).2)]
 ·filter_upwards[h4,h4']with z hz hz';rw[hz,hz']
lemma U0[T2Space G][LocallyCompactSpace G]{t:Fin J->G->ℂ}(ht:∀j,Continuous (t j)){y:G}{O:Set G}(hO:IsOpen O)(hy:y∈O)(hs:∀ᶠz in 𝓝 y,z≠y->(λj=>t j z)≠λj=>t j y):∃(M:ℝ)(b:G->ℝ),0<=M/\T6 t M b/\b=ᶠ[𝓝 y](λ_=>1)/\∀x∉O,b=ᶠ[𝓝 x]λ_=>0:=by
 classical
 obtain⟨T,hT⟩:∃T:G->Fin J->ℂ,T=λz j=>t j z:=⟨_,rfl⟩;have hTc:Continuous T:=by rw[hT];exact aK2 ht
 obtain⟨L,hL,hLs,hLc⟩:=xR (zJ (hO.mem_nhds hy) hs);obtain⟨N,hNd⟩:∃N,N=interior L:=⟨_,rfl⟩;have hNo:IsOpen N:=by rw[hNd];exact yJ
 have hyN:y∈N:=by rw[hNd];exact yB.2 hL
 have hcl:closure N⊆L:=by rw[hNd];exact aA1 yM hLc.isClosed
 have hfr:IsCompact (frontier N):=hLc.of_isClosed_subset isClosed_frontier (aM6.trans hcl);have hε:∃ε:ℝ,0<ε/\∀z∈frontier N,ε<=dist (T z) (T y):=by
  rcases(frontier N).eq_empty_or_nonempty with h0| h0
  ·exact⟨1,one_pos,λz hz=>by rw[h0]at hz;exact hz.elim⟩
  ·obtain⟨z0,hz0,hm⟩:=hfr.exists_isMinOn h0 (hTc.dist wX).continuousOn;refine⟨dist (T z0) (T y),dist_pos.2 ?_,λz hz=>hm hz⟩;rw[hT];refine(hLs (hcl (aM6 hz0))).2 λh=>?_;rw[h,hNo.frontier_eq]at hz0;exact hz0.2 hyN
 obtain⟨ε,hε,hεf⟩:=hε;let f:ContDiffBump (T y):=⟨ε/3,ε/2,by positivity,by linarith⟩;have hfs:ContDiff ℝ ∞ f:=f.contDiff;obtain⟨M,hM⟩:=(hfs.continuous_fderiv (by simp)).bounded_above_of_compact_support (f.hasCompactSupport.fderiv ℝ);have hM0:0<=M:=(wT _).trans (hM 0);have hin:∀x∈N,N.indicator (λz=>f (T z))=ᶠ[𝓝 x]λz=>f (T z):=λx hx=>by filter_upwards[hNo.mem_nhds hx]with z hz using xK hz _
 have hout:∀x∉N,N.indicator (λz=>f (T z))=ᶠ[𝓝 x]λ_=>0:=by
  intro x hx;by_cases hxc:x∈closure N
  ·have h1:ε<=dist (T x) (T y):=hεf x (by rw[hNo.frontier_eq];exact⟨hxc,hx⟩);have h2:∀ᶠz in 𝓝 x,ε/2<dist (T z) (T y):=zH.eventually_lt (hTc.dist wX).continuousAt (by linarith);filter_upwards[h2]with z hz;by_cases h3:z∈N
   ·rw[xK h3];exact f.zero_of_le_dist hz.le
   ·exact xL h3 _
  ·filter_upwards[aA2.isOpen_compl.mem_nhds hxc]with z hz;exact xL (λh=>hz (aE2 h)) _
 refine⟨M,N.indicator λz=>f (T z),hM0,λx=>?_,?_,λx hx=>hout x λh=>?_⟩
 ·by_cases hx:x∈N
  ·refine⟨f,hfs,hM,λp=>⟨f.nonneg,f.le_one⟩,?_⟩;exact(hin x hx).trans (oT λz=>
    congrArg (λp=>f p) (congrFun hT z))
  ·exact⟨λ_=>0,aL6,λp=>by simpa using hM0,λ_=>⟨le_rfl,yQ⟩,
    hout x hx⟩
 ·refine(hin y hyN).trans ?_;have h2:∀ᶠz in 𝓝 y,dist (T z) (T y)<ε/3:=
   (hTc.dist wX).continuousAt.eventually_lt zH (by rw[dist_self];positivity);filter_upwards[h2]with z hz;exact f.one_of_mem_closedBall (sZ.2 hz.le)
 ·exact hx (hLs (hcl (aE2 h))).1
lemma U1[T2Space G][LocallyCompactSpace G]{t:Fin J->G->ℂ}(ht:∀j,Continuous (t j)){K O:Set G}(hK:IsCompact K)(hO:IsOpen O)(hKO:K⊆O)(hs:∀y∈frontier K,∀ᶠz in 𝓝 y,z≠y->(λj=>t j z)≠λj=>t j y):∃(M:ℝ)(χ:G->ℝ),T6 t M χ/\(∀x∈K,χ=ᶠ[𝓝 x]λ_=>1)/\∀x∉O,χ=ᶠ[𝓝 x]λ_=>0:=by
 classical
 have hfr:IsCompact (frontier K):=hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset;obtain⟨M,b,hM,hb,hb1,hb0⟩:∃(M:ℝ)(b:G->ℝ),0<=M/\T6 t M b/\(∀x∈frontier K,b=ᶠ[𝓝 x]λ_=>1)/\∀x∉O,b=ᶠ[𝓝 x]λ_=>0:=by
  refine hfr.induction_on (p:=λS=>∃(M:ℝ)(b:G->ℝ),0<=M/\T6 t M b/\(∀x∈S,b=ᶠ[𝓝 x]λ_=>1)/\∀x∉O,b=ᶠ[𝓝 x]λ_=>0) ?_ ?_ ?_ ?_
  ·exact⟨0,λ_=>0,le_rfl,T8 t le_rfl le_rfl yQ,λx hx=>hx.elim,
    λx _=>EventuallyEq.rfl⟩
  ·rintro S S' hSS ⟨M,b,h1,h2,h3,h4⟩;exact⟨M,b,h1,h2,λx hx=>h3 x (hSS hx),h4⟩
  ·rintro S S' ⟨M,b,h1,h2,h3,h4⟩ ⟨M',b',h1',h2',h3',h4'⟩;refine⟨M+M',_,add_nonneg h1 h1',T9 h2 h2',?_,λx hx=>?_⟩
   ·rintro x (hx| hx)
    ·filter_upwards[h3 x hx]with z hz;rw[hz];ring
    ·filter_upwards[h3' x hx]with z hz;rw[hz];ring
   ·filter_upwards[h4 x hx,h4' x hx]with z hz hz';rw[hz,hz'];ring
  ·intro y hy;obtain⟨M,b,h1,h2,h3,h4⟩:=U0 ht hO (hKO (hK.isClosed.frontier_subset hy)) (hs y hy);exact⟨_,xZ h3.eventually_nhds,M,b,h1,h2,λx hx=>hx,h4⟩
 have hK1:∀x∈K,(λx=>if x∈K then 1 else b x)=ᶠ[𝓝 x]λ_=>(1:ℝ):=by
  intro x hx;by_cases hxi:x∈interior K
  ·filter_upwards[yB.1 hxi]with z hz using if_pos hz
  ·filter_upwards[hb1 x (by rw[hK.isClosed.frontier_eq];exact⟨hx,hxi⟩)]with z hz;by_cases h:z∈K
   ·exact if_pos h
   ·rw[if_neg h];exact hz
 have hK0:∀x∉K,(λx=>if x∈K then 1 else b x)=ᶠ[𝓝 x]b:=by
  intro x hx;filter_upwards[hK.isClosed.isOpen_compl.mem_nhds hx]with z hz using if_neg hz
 refine⟨M,λx=>if x∈K then 1 else b x,λx=>?_,hK1,λx hx=>
  (hK0 x λh=>hx (hKO h)).trans (hb0 x hx)⟩;by_cases hx:x∈K
 ·obtain⟨β,h1,h2,h3,h4⟩:=T8 t hM yQ le_rfl x;exact⟨β,h1,h2,h3,(hK1 x hx).trans h4⟩
 ·obtain⟨β,h1,h2,h3,h4⟩:=hb x;exact⟨β,h1,h2,h3,(hK0 x hx).trans h4⟩
variable[Group G][ChartedSpace (V n) G]
lemma U2{t:Fin J->G->ℂ}(ht:∀j,a0 n (t j)){y:G}(hy:a9 n t y):∀ᶠz in 𝓝 y,z≠y->(λj=>t j z)≠λj=>t j y:=by
 obtain⟨c,hc⟩:∃c:OpenPartialHomeomorph G (V n),c=chartAt (V n) y:=⟨_,rfl⟩;have hys:y∈c.source:=by rw[hc];exact xS _ _
 obtain⟨L,hL⟩:∃L:Fin J->V n→L[ℂ] ℂ,∀j,L j=mfderiv 𝓘(ℂ,V n) 𝓘(ℂ) (t j) y:=⟨λj=>mfderiv 𝓘(ℂ,V n) 𝓘(ℂ) (t j) y,λj=>rfl⟩;have h1:∀j,HasFDerivAt (λp=>t j (c.symm p)) (L j) (c y):=by
  intro j;have h2:=(ht j y).hasMFDerivAt.2;rw[←hL j]at h2;simp only[mfld_simps]at h2;rw[hc];exact hasFDerivWithinAt_univ.1 h2
 have h2:HasFDerivAt (λp j=>t j (c.symm p)) (kL L) (c y):=hasFDerivAt_pi.2 h1;have h3:rE (kL L:V n→ₗ[ℂ](Fin J->ℂ))=⊥:=by
  rw[rJ];intro v hv;refine hy v λj=>?_;rw[←hL j];exact congrFun hv j
 obtain⟨C,_,hC⟩:=rK _ h3;have h4:=h2.eventually_ne (c:=λj=>t j y) ⟨C,hC⟩;rw[aH8]at h4;filter_upwards[(c.continuousAt hys).eventually h4,c.open_source.mem_nhds hys]with z hz hzs hzy;have h5:=hz λh=>hzy (c.injOn hzs hys h);rwa[c.left_inv hzs]at h5
end
section
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][T2Space G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
theorem U3:Q6 fl:=by
 intro J t ht K O hK hO hKO hOc himm;have:LocallyCompactSpace G:=iC (V n) G;have htc:∀j,Continuous (t j):=λj=>(ht j).continuous;obtain⟨M,χ,hQ,h1,h0⟩:=U1 htc hK hO hKO λy hy=>U2 ht (himm y
  ⟨aE2 (hKO (hK.isClosed.frontier_subset hy)),by rw[hK.isClosed.frontier_eq]at hy;exact hy.2⟩);have hT:∀x∈fl.U,∀i,DifferentiableAt ℂ (t i∘(F7 fl x).symm) (fl.g x):=λx hx i=>
  (N7 fl (ht i).mdifferentiableOn hx).differentiableAt ((F7 fl x).open_target.mem_nhds (G8 fl hx (F8 fl hx).1));have hzero:∀x∈fl.U,∀c:ℝ,χ=ᶠ[𝓝 x](λ_=>c)->∀j,G1 fl j (λq=>((χ q:ℝ):ℂ)) x=0:=by
  intro x hx c hc j;rw[K7 fl j _ hx,D1 j (v:=λ_=>((c:ℝ):ℂ))]
  ·exact N6 j _ _ (zG _)
  ·filter_upwards[(I7 fl hx).eventually hc]with q hq;simp only[qI,hq]
 refine⟨⟨M^2,aA8 M⟩,χ,?_,T7 hQ,λx hx=>?_,λx hx=>(h1 x hx).self_of_nhds,
  λx hx=>(h0 x hx).self_of_nhds,λx hx hxO j=>?_,λx hx v=>?_⟩
 ·refine aH7.2 λx=>?_;obtain⟨β,b1,b2,b3,b4⟩:=hQ x;exact(b1.continuous.comp (aK2 htc)).continuousAt.congr b4.symm
 ·obtain⟨β,b1,b2,b3,b4⟩:=hQ x;have h2:ContDiffAt ℝ ∞ (λq i=>(t i∘(F7 fl x).symm) q) (fl.g x):=contDiffAt_pi.2 λi=>N8 fl (ht i).mdifferentiableOn x hx;have h3:ContDiffAt ℝ ∞ (λq=>((β λi=>(t i∘(F7 fl x).symm) q:ℝ):ℂ)) (fl.g x):=iO.contDiff.contDiffAt.comp _ (b1.contDiffAt.comp _ h2);refine h3.congr_of_eventuallyEq ?_;filter_upwards[(I7 fl hx).eventually b4]with q hq;simp only[qI,hq]
 ·by_cases hxK:x∈K
  ·exact hzero x hx 1 (h1 x hxK) j
  ·exact hzero x hx 0 (h0 x λh=>hxO ⟨h,hxK⟩) j
 ·obtain⟨β,b1,b2,b3,b4⟩:=hQ x;simp only[K7 fl _ _ hx,K6 fl _ _ hx];refine T5 (hT x hx) b1 b2 ?_ v;filter_upwards[(I7 fl hx).eventually b4]with q hq;simp only[qI,hq]
end
section
open scoped InnerProductSpace
lemma U4{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H](α W:H){S:ℝ}(hS:‖α‖^2=S)(hS0:0<S):‖W-(⟪α,W⟫_ℂ/(S:ℂ))•α‖^2=‖W‖^2-‖⟪α,W⟫_ℂ‖^2/S:=by
 rw[@norm_sub_sq ℂ,aA4,wQ,mul_pow,hS,aM4,iF,uZ hS0.le,←inner_conj_symm W α];have h1:RCLike.re (⟪α,W⟫_ℂ/(S:ℂ)*conj ⟪α,W⟫_ℂ)=‖⟪α,W⟫_ℂ‖^2/S:=by
  have h2:⟪α,W⟫_ℂ/(S:ℂ)*conj ⟪α,W⟫_ℂ=((‖⟪α,W⟫_ℂ‖^2/S:ℝ):ℂ):=by
   rw[div_mul_eq_mul_div,jF,iL];push_cast;ring
  rw[h2];exact iS _
 rw[h1];field_simp;ring
lemma U5{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H]{n r:ℕ}(c:Fin r->H→ₗ[ℂ]ℂ)(hc:∀x,∑i,‖c i x‖^2<=‖x‖^2)(z:Fin n->H)(v:Fin r->Fin n->ℂ):‖∑i,c i (∑j,v i j•z j)‖^2<=n*∑i,‖∑j,v i j•z j‖^2:=by
 obtain⟨Y,hY⟩:∃Y:Fin r->H,∀i,Y i=∑j,v i j•z j:=⟨_,λi=>rfl⟩;simp only[←hY];obtain⟨E,hE⟩:∃E:Submodule ℂ H,E=vZ ℂ (Set.range z):=⟨_,rfl⟩;have hfin:FiniteDimensional ℂ E:=by rw[hE];exact FiniteDimensional.span_of_finite ℂ (Set.finite_range z)
 have hdim:Module.finrank ℂ E<=n:=by
  have h1:=finrank_range_le_card (R:=ℂ) z;rw[Fintype.card_fin]at h1;rw[hE];exact h1
 have hYE:∀i,Y i∈E:=λi=>by
  rw[hY,hE];exact wD _ λj _=>wE _ _ (wA ⟨j,rfl⟩)
 obtain⟨b,-⟩:∃b:OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,b=b:=⟨stdOrthonormalBasis ℂ E,rfl⟩;have hbo:Orthonormal ℂ (λk=>(b k:H)):=b.orthonormal.comp_linearIsometry E.subtypeₗᵢ;have hbn:∀k,‖(b k:H)‖=1:=λk=>hbo.1 k;have h1:∀i,Y i=∑k,⟪(b k:H),Y i⟫_ℂ•(b k:H):=by
  intro i;have h2:=congrArg (λy:E=>(y:H)) (b.sum_repr ⟨Y i,hYE i⟩);simp only[wF,wG,b.repr_apply_apply]at h2;exact h2.symm
 have h2:∑i,c i (Y i)=∑x:Fin r×Fin (Module.finrank ℂ E),⟪(b x.2:H),Y x.1⟫_ℂ*c x.1 (b x.2):=by
  rw[Fintype.sum_prod_type];refine pF rfl λi _=>?_
  conv_lhs=>rw[h1 i]
  simp only[map_sum,aA9,xG]
 have h3:∑x:Fin r×Fin (Module.finrank ℂ E),‖⟪(b x.2:H),Y x.1⟫_ℂ‖^2<=∑i,‖Y i‖^2:=by
  rw[Fintype.sum_prod_type];exact pG λi _=>hbo.sum_inner_products_le (Y i)
 have h4:∑x:Fin r×Fin (Module.finrank ℂ E),‖c x.1 (b x.2)‖^2<=n:=by
  rw[Fintype.sum_prod_type_right]
  calc
   _<=∑k:Fin (Module.finrank ℂ E),(1:ℝ):=pG λk _=>by
    have h5:=hc (b k);rwa[hbn,one_pow]at h5
   _=Module.finrank ℂ E:=by simp
   _<=n:=by exact_mod_cast hdim
 rw[h2]
 calc
  _<=(∑x:Fin r×Fin (Module.finrank ℂ E),
   ‖⟪(b x.2:H),Y x.1⟫_ℂ‖*‖c x.1 (b x.2)‖)^2:=by
   gcongr;refine(aC9 _ _).trans (yV ?_);exact pF rfl λx _=>zE _ _
  _<=(∑x:Fin r×Fin (Module.finrank ℂ E),‖⟪(b x.2:H),Y x.1⟫_ℂ‖^2)*∑x:Fin r×Fin (Module.finrank ℂ E),‖c x.1 (b x.2)‖^2:=pI _ _ _
  _<=(∑i,‖Y i‖^2)*n:=by gcongr
  _=_:=mul_comm _ _
lemma U6(A:ℕ->ℂ)(hA:Summable λi=>‖A i‖^2):∃x:lp (λ_:ℕ=>ℂ) 2,∀i,x i=A i:=⟨⟨A,aM7 (by simpa using hA)⟩,λ_=>rfl⟩
lemma U7(x:lp (λ_:ℕ=>ℂ) 2):‖x‖^2=∑'i,‖x i‖^2:=by
 have h:=lp.norm_rpow_eq_tsum (p:=2) (by norm_num) x;simpa using h
lemma U8(x y:lp (λ_:ℕ=>ℂ) 2):⟪x,y⟫_ℂ=∑'i,y i*conj (x i):=by
 rw[lp.inner_eq_tsum];refine tsum_congr λi=>?_;rw[RCLike.inner_apply]
lemma U9{r:ℕ}(x:lp (λ_:ℕ=>ℂ) 2):∑i:Fin r,‖x i‖^2<=‖x‖^2:=by
 have h:=lp.sum_rpow_le_norm_rpow (p:=2) (by norm_num) x (pK r);rw[Fin.sum_univ_eq_sum_range (λi=>‖x i‖^2) r];simpa using h
noncomputable def V1(i:ℕ):lp (λ_:ℕ=>ℂ) 2→ₗ[ℂ]ℂ where
 toFun x:=x i
 map_add' x y:=by simp
 map_smul' c x:=by simp
lemma V2{n r:ℕ}(α:lp (λ_:ℕ=>ℂ) 2)(w:Fin n->lp (λ_:ℕ=>ℂ) 2){S:ℝ}(hS:‖α‖^2=S)(hS0:0<S)(v:Fin r->Fin n->ℂ):‖∑i:Fin r,∑j,v i j*(w j i-⟪α,w j⟫_ℂ/(S:ℂ)*α i)‖^2<=n*∑i,(‖∑j,v i j•w j‖^2-‖⟪α,∑j,v i j•w j⟫_ℂ‖^2/S):=by
 have h1:∀i,∑j,v i j•(w j-(⟪α,w j⟫_ℂ/(S:ℂ))•α)=(∑j,v i j•w j)-(⟪α,∑j,v i j•w j⟫_ℂ/(S:ℂ))•α:=by
  intro i;simp only[smul_sub,pC,aA6,aA4,pV,Finset.sum_smul,smul_smul,aB1]
 have h2:=U5 (n:=n) (r:=r) (λi=>V1 i) (λx=>U9 x) (λj=>w j-(⟪α,w j⟫_ℂ/(S:ℂ))•α) v;simp only[h1,U4 α _ hS hS0]at h2;refine yU (yV ?_) h2;congr 2;refine pF rfl λi _=>?_;rw[←h1,map_sum];refine pF rfl λj _=>?_;rw[aA9,xG];congr 1
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][T2Space G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma V3{a S:G->ℂ}{x:G}(hx:x∈fl.U)(ha:G2 fl ∞ a)(hS:G2 fl ∞ S)(hSr:∀y,conj (S y)=S y)(h0:S x≠0)(j:Fin n):G1 fl j (λy=>conj (a y)/S y) x=conj ((G0 fl j a x*S x-a x*G0 fl j S x)/S x^2):=by
 have hse:(F7 fl x).symm (fl.g x)=x:=I6 fl hx;have da:DifferentiableAt ℝ (a∘(F7 fl x).symm) (fl.g x):=(ha x hx).differentiableAt (by simp);have dS:DifferentiableAt ℝ (S∘(F7 fl x).symm) (fl.g x):=(hS x hx).differentiableAt (by simp);have dca:DifferentiableAt ℝ (λq=>conj ((a∘(F7 fl x).symm) q)) (fl.g x):=iM.differentiable.differentiableAt.comp _ da;have h0':(S∘(F7 fl x).symm) (fl.g x)≠0:=by simp only[qI,hse];exact h0
 have dSi:DifferentiableAt ℝ (λq=>((S∘(F7 fl x).symm) q)⁻¹) (fl.g x):=dS.inv h0';have du:DifferentiableAt ℝ (λq=>conj ((a∘(F7 fl x).symm) q)*((S∘(F7 fl x).symm) q)⁻¹) (fl.g x):=dca.mul dSi;have e1:(λq=>(conj ((a∘(F7 fl x).symm) q)*((S∘(F7 fl x).symm) q)⁻¹)*(S∘(F7 fl x).symm) q)=ᶠ[𝓝 (fl.g x)]λq=>conj ((a∘(F7 fl x).symm) q):=by
  filter_upwards[dS.continuousAt.eventually_ne h0']with q hq;rw[mul_assoc,aE9 hq,mul_one]
 have e2:=D1 j e1;rw[B8 j du dS,C6 j da]at e2;have e3:v5 j (S∘(F7 fl x).symm) (fl.g x)=conj (WD j (S∘(F7 fl x).symm) (fl.g x)):=by
  rw[←C6 j dS];congr 1;funext q;exact(hSr _).symm
 rw[e3]at e2;rw[K7 fl j _ hx,K6 fl j _ hx,K6 fl j _ hx];have e4:((λy=>conj (a y)/S y)∘(F7 fl x).symm)=
  λq=>conj ((a∘(F7 fl x).symm) q)*((S∘(F7 fl x).symm) q)⁻¹:=by funext q;simp only[qI,aD1]
 rw[e4];simp only[qI,hse]at e2 h0'⊢;simp only[map_div₀,map_sub,map_mul,map_pow,hSr];rw[eq_div_iff (aD2 2 h0)];have e5:(S x)⁻¹*S x=1:=aE9 h0;linear_combination (S x)*e2-conj (a x)*conj (WD j (S∘(F7 fl x).symm) (fl.g x))*e5
theorem V4(hI:Q5 fl):Q7 fl:=by
 intro a ha hne r;have hpos:∀x∈fl.U,0<Q3 a x:=by
  intro x hx;obtain⟨W,_,hxW,C,hC⟩:=ha.bdd x hx;exact oP (hne x hx) ((hC x hxW).trans_lt nK).ne
 have hSr:∀y,conj (((Q3 a y:ℝ):ℂ))=((Q3 a y:ℝ):ℂ):=λy=>iN _;have hSm:G2 fl ∞ (λq=>((Q3 a q:ℝ):ℂ)):=hI.sm a ha;have hne':∀x∈fl.U,((Q3 a x:ℝ):ℂ)≠0:=λx hx=>
  iH.2 (hpos x hx).ne';refine⟨λi x hx=>?_,λx hx v=>?_⟩
 ·have h1:ContDiffAt ℝ ∞ (λq=>conj ((a i∘(F7 fl x).symm) q)) (fl.g x):=iM.contDiff.contDiffAt.comp _ (N8 fl (ha.hol i) x hx);have h2:=(hSm x hx).inv (by simp only[qI,I6 fl hx];exact hne' x hx);refine(h1.mul h2).congr_of_eventuallyEq (oT λq=>?_);simp only[qI,aD1,Pi.inv_apply]
 ·obtain⟨sA,hSe,_⟩:=hI.sq a ha x hx;have sD:∀j,Summable λi=>‖G0 fl j (a i) x‖^2:=(hI.sq a ha x hx).2.2;obtain⟨α,hα⟩:=U6 (λi=>a i x) sA;choose w hw using λj=>U6 (λi=>G0 fl j (a i) x) (sD j);obtain⟨S,hS⟩:∃S,S=Q3 a x:=⟨_,rfl⟩;have hS0:0<S:=by rw[hS];exact hpos x hx
  have hαS:‖α‖^2=S:=by rw[U7,hS,hSe];simp only[hα]
  have hin:∀j,G0 fl j (λq=>((Q3 a q:ℝ):ℂ)) x=⟪α,w j⟫_ℂ:=by
   intro j;rw[hI.d1 a ha x hx j,U8];simp only[hα,hw]
  have hWi:∀(u:Fin n->ℂ)(i:ℕ),(∑j,u j•w j) i=∑j,G0 fl j (a i) x*u j:=by
   intro u i;have h1:(∑j,u j•w j) i=V1 i (∑j,u j•w j):=rfl;rw[h1,map_sum];refine pF rfl λj _=>?_;rw[aA9,xG,mul_comm];exact congrArg (λt=>t*u j) (hw j i)
  have hLv:∀u:Fin n->ℂ,Lv fl (λy=>vB (Q3 a y)) x u=(‖∑j,u j•w j‖^2-‖⟪α,∑j,u j•w j⟫_ℂ‖^2/S)/S:=by
   intro u;have h1:=hI.loglv a ha 0 le_rfl (λy hy=>by rw[zI];exact hpos y hy) x hx u;simp only[zI]at h1;rw[h1,U7,U8,←hS];simp only[hWi,hα];field_simp
  have hT:∑i:Fin r,∑j,G1 fl j (λy=>conj (a i y)/((Q3 a y:ℝ):ℂ)) x*conj (v i j)=conj ((∑i:Fin r,∑j,v i j*(w j i-⟪α,w j⟫_ℂ/(S:ℂ)*α i))/(S:ℂ)):=by
   rw[pV,map_sum];refine pF rfl λi _=>?_;rw[pV,map_sum];refine pF rfl λj _=>?_;rw[V3 fl hx (N8 fl (ha.hol i)) hSm hSr (hne' x hx) j,←map_mul,hin,←hS];congr 1;have hS1:(S:ℂ)≠0:=iH.2 hS0.ne';rw[hw,hα];field_simp
  rw[hT,←hS];simp only[hLv,RCLike.norm_conj,aM4,iF,uZ hS0.le];have h3:=V2 α w hαS hS0 v;rw[←pV,div_pow,←aB1,←aB1,aK1 (by positivity) hS0]
  calc
   _=‖∑i:Fin r,∑j,v i j*(w j i-⟪α,w j⟫_ℂ/(S:ℂ)*α i)‖^2*S^2:=by ring
   _<=_:=by gcongr
end
section
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][ChartedSpace (V n) G][LieGroup 𝓘(ℂ,V n) ω G][MeasurableSpace G][BorelSpace G]{μ:Measure G}[μ.IsHaarMeasure](fl:v6 n G μ)
def V5(u:G->ℂ):Prop:=∀K:Set G,IsCompact K->K⊆fl.U->∫⁻x in K,‖u x‖ₑ^2∂(G3 fl)<⊤
structure V6(a:Fin n->G->ℂ)(d:G->ℂ)(f:Fin n->Fin n->G->ℂ):Prop where
 ma:∀j,Measurable (a j)
 md:Measurable d
 mf:∀j k,Measurable (f j k)
 la:∀j,V5 fl (a j)
 ld:V5 fl d
 lf:∀j k,V5 fl (f j k)
 wd:∀η,P2 fl η->∑j,∫x,a j x*G0 fl j η x∂(G3 fl)=-∫x,d x*η x∂(G3 fl)
 wf:∀η,P2 fl η->∀j k,∫x,a k x*G1 fl j η x∂(G3 fl)-
  ∫x,a j x*G1 fl k η x∂(G3 fl)=-∫x,f j k x*η x∂(G3 fl)
def V7(a:Fin n->G->ℂ)(d:G->ℂ)(f:Fin n->Fin n->G->ℂ):Prop:=∃K':Set G,IsCompact K'/\K'⊆fl.U/\(∀x,x∉K'->(∀j,a j x=0)/\d x=0/\∀j k,f j k x=0)/\∀ε:ENNReal,0<ε->∃β:Fin n->G->ℂ,(∀j,P2 fl (β j))/\(∀x,x∉K'->∀j,x∉tsupport (β j))/\(∀j,∫⁻x,‖β j x-a j x‖ₑ^2∂(G3 fl)<=ε)/\(∫⁻x,‖∑j,G0 fl j (β j) x-d x‖ₑ^2∂(G3 fl)<=ε)/\∀j k,∫⁻x,‖G1 fl j (β k) x-G1 fl k (β j) x-f j k x‖ₑ^2∂(G3 fl)<=ε
noncomputable def V8(φ ψ:G->ℝ)(A:ℝ)(a:Fin n->G->ℂ)(d:G->ℂ)(x:G):ℂ:=
 -((vA (-ψ x):ℝ):ℂ)*
   (d x-∑j,G0 fl j (λq=>((W2 φ ψ A q:ℝ):ℂ)) x*a j x)
omit[IsTopologicalGroup G][T2Space G][SecondCountableTopology G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma V9:∀ᵐx∂(G3 fl),x∈fl.U:=by
 have h1:(G3 fl) fl.Uᶜ=0:=aI6 μ _ fl.null;exact ae_iff.2 h1
lemma W0{m:WithTop ℕ∞}{θ:G->ℂ}(h:G2 fl m θ)(hs:tsupport θ⊆fl.U):Continuous θ:=by
 rw[aH7];intro x;by_cases hx:x∈fl.U
 ·exact L4 fl h hx
 ·have h1:=notMem_tsupport_iff_eventuallyEq.1 λh=>hx (hs h);exact zH.congr h1.symm
lemma W4{E:Type*}[TopologicalSpace E][Zero E][MeasurableSpace E][BorelSpace E]{g:G->E}(hg:∀x∈fl.U,ContinuousAt g x)(h0:∀x,x∉fl.U->g x=0):Measurable g:=by
 classical
 have h1:g=fl.U.piecewise g (λ_=>0):=by
  funext x;by_cases hx:x∈fl.U
  ·rw[piecewise_eq_of_mem _ _ _ hx]
  ·rw[piecewise_eq_of_notMem _ _ _ hx,h0 x hx]
 rw[h1];exact kU (λx hx=>(hg x hx).continuousWithinAt) aI2 fl.isOpen.measurableSet
lemma W5{u:G->ℂ}(h:G2 fl ∞ u):G2 fl 2 u:=λy hy=>
 (h y hy).of_le (by first| exact WithTop.coe_le_coe.2 le_top| norm_num | simp)
lemma W6(j:Fin n){b:G->ℂ}(h:G2 fl ∞ b):Measurable (G0 fl j b):=W4 fl (λ_ hx=>L4 fl (K3 fl j (W5 fl h)) hx)
 λ_ hx=>xL hx _
lemma W7(j:Fin n){b:G->ℂ}(h:G2 fl ∞ b):Measurable (G1 fl j b):=W4 fl (λ_ hx=>L4 fl (K4 fl j (W5 fl h)) hx)
 λ_ hx=>xL hx _
lemma W8(j:Fin n){η:G->ℂ}(h:P2 fl η):Continuous (G0 fl j η)/\HasCompactSupport (G0 fl j η)/\tsupport (G0 fl j η)⊆fl.U:=by
 have h1:tsupport (G0 fl j η)⊆tsupport η:=by
  refine aA1 (λx hx=>?_) (isClosed_tsupport _);by_contra h2;exact hx (I9 fl (I3 j) h2)
 exact⟨W0 fl (K3 fl j (W5 fl h.1)) (h1.trans h.2.2),h.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) h1,h1.trans h.2.2⟩
lemma W9(j:Fin n){η:G->ℂ}(h:P2 fl η):Continuous (G1 fl j η)/\HasCompactSupport (G1 fl j η)/\tsupport (G1 fl j η)⊆fl.U:=by
 have h1:tsupport (G1 fl j η)⊆tsupport η:=by
  refine aA1 (λx hx=>?_) (isClosed_tsupport _);by_contra h2;exact hx (I9 fl (I4 j) h2)
 exact⟨W0 fl (K4 fl j (W5 fl h.1)) (h1.trans h.2.2),h.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) h1,h1.trans h.2.2⟩
lemma X0{u θ:G->ℂ}(hu:Measurable u)(hl:V5 fl u)(hθ:Continuous θ)(hc:HasCompactSupport θ)(hs:tsupport θ⊆fl.U):Integrable (λx=>u x*θ x) (G3 fl):=by
 have:=L5 fl;have h1:MemLp u 2 ((G3 fl).restrict (tsupport θ)):=by
  refine⟨hu.aestronglyMeasurable,?_⟩;have h3:eLpNorm u 2 ((G3 fl).restrict (tsupport θ))^2<⊤:=by
   rw[L7];exact hl _ hc.isCompact hs
  exact(oO.1 h3).resolve_right aB5
 have h2:MemLp θ 2 ((G3 fl).restrict (tsupport θ)):=(hθ.memLp_of_hasCompactSupport hc).restrict _;have h3:IntegrableOn (λx=>u x*θ x) (tsupport θ) (G3 fl):=h1.integrable_mul h2;refine(aK5 λx hx=>?_).1 h3;by_contra h;exact hx (by simp[image_eq_zero_of_notMem_tsupport h])
lemma X1(j:Fin n){b η:G->ℂ}(hb:G2 fl ∞ b)(hη:G2 fl ∞ η)(x:G):G0 fl j (λy=>b y*η y) x=G0 fl j b x*η x+b x*G0 fl j η x:=by
 by_cases hx:x∈fl.U
 ·rw[K6 fl j _ hx,K6 fl j _ hx,K6 fl j _ hx];have h:=B7 j ((hb x hx).differentiableAt (by simp)) ((hη x hx).differentiableAt (by simp));simp only[qI,I6 fl hx]at h⊢;exact h
 ·have h:∀u,G0 fl j u x=0:=λu=>xL hx _;simp[h]
lemma X4(j:Fin n){b η:G->ℂ}(hb:G2 fl ∞ b)(hη:G2 fl ∞ η)(x:G):G1 fl j (λy=>b y*η y) x=G1 fl j b x*η x+b x*G1 fl j η x:=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl j _ hx,K7 fl j _ hx,K7 fl j _ hx];have h:=B8 j ((hb x hx).differentiableAt (by simp)) ((hη x hx).differentiableAt (by simp));simp only[qI,I6 fl hx]at h⊢;exact h
 ·have h:∀u,G1 fl j u x=0:=λu=>xL hx _;simp[h]
lemma X5{b u:G->ℂ}(hb:∀x∈fl.U,ContinuousAt b x)(hu:V5 fl u):V5 fl (λx=>b x*u x):=by
 intro K hK hKU;have h1:ContinuousOn (λx=>‖b x‖) K:=λx hx=>
  (hb x (hKU hx)).norm.continuousWithinAt;obtain⟨C,hC⟩:=hK.exists_bound_of_continuousOn h1;have h2:∫⁻x in K,‖b x*u x‖ₑ^2∂(G3 fl)<=∫⁻x in K,lB C ^2*‖u x‖ₑ^2∂(G3 fl):=by
  refine xD hK.measurableSet λx hx=>?_;rw[aF0,mul_pow];gcongr;rw[←ofReal_norm];exact lP (by simpa using hC x hx)
 refine h2.trans_lt ?_;rw[aB9 _ _ (by simp)];exact lV (by simp) (hu K hK hKU)
lemma X6(u v:ℂ){s:ℝ}(hs:0< s):‖u+v‖ₑ^2<=lB (1+s)*‖u‖ₑ^2+lB (1+1/s)*‖v‖ₑ^2:=by
 have e:∀z:ℂ,‖z‖ₑ^2=lB (‖z‖^2):=λz=>by rw[←ofReal_norm,lR (wT _)]
 rw[e,e,e,←lO (by positivity),←lO (by positivity),
  ←nP (by positivity) (by positivity)];refine lP ?_;have h1:‖u+v‖^2<=(‖u‖+‖v‖)^2:=by gcongr;exact zC _ _
 have h2:(1+s)*‖u‖^2+(1+1/s)*‖v‖^2-(‖u‖+‖v‖)^2=(s*‖u‖-‖v‖)^2/s:=by
  field_simp;ring
 have h3:0<=(s*‖u‖-‖v‖)^2/s:=by positivity
 linarith
lemma X7{u v:G->ℂ}(mu:Measurable u)(hu:V5 fl u)(hv:V5 fl v):V5 fl (λx=>u x+v x):=by
 intro K hK hKU;have h2:∫⁻x in K,‖u x+v x‖ₑ^2∂(G3 fl)<=∫⁻x in K,(2*‖u x‖ₑ^2+2*‖v x‖ₑ^2)∂(G3 fl):=by
  refine xJ λx=>?_;have:=X6 (u x) (v x) one_pos;norm_num at this;exact this
 refine h2.trans_lt ?_;rw[aF4 ((mu.enorm.pow_const 2).const_mul 2),aB9 _ _ (by simp),aB9 _ _ (by simp)];exact nG.2 ⟨lV (by simp) (hu K hK hKU),lV (by simp) (hv K hK hKU)⟩
lemma X8{ι:Type*}(s:Finset ι){u:ι->G->ℂ}(mu:∀i,Measurable (u i))(hu:∀i,V5 fl (u i)):V5 fl (λx=>∑i∈s,u i x):=by
 classical
 induction s using oZ with
 | empty=>intro K _ _;simp
 | insert i s hi ih=>
   simp only[pB hi];exact X7 fl (mu i) (hu i) ih
lemma X9{a:Fin n->G->ℂ}{d:G->ℂ}{f:Fin n->Fin n->G->ℂ}(h:V6 fl a d f){b:G->ℂ}(hb:G2 fl ∞ b)(mb:Measurable b):V6 fl (λj x=>b x*a j x) (λx=>b x*d x+∑j,G0 fl j b x*a j x) (λj k x=>b x*f j k x+(G1 fl j b x*a k x+-1*(G1 fl k b x*a j x))):=by
 have cb:∀x∈fl.U,ContinuousAt b x:=λx hx=>L4 fl hb hx;have cD:∀j,∀x∈fl.U,ContinuousAt (G0 fl j b) x:=λj x hx=>
  L4 fl (K3 fl j (W5 fl hb)) hx;have cDb:∀j,∀x∈fl.U,ContinuousAt (G1 fl j b) x:=λj x hx=>
  L4 fl (K4 fl j (W5 fl hb)) hx;have T:∀η,P2 fl η->P2 fl (λy=>b y*η y):=λη hη=>
  ⟨λy hy=>(hb y hy).mul (hη.1 y hy),hη.2.1.mul_left,(aK8 (f:=b) (g:=η)).trans hη.2.2⟩;have cη:∀η,P2 fl η->Continuous η:=λη hη=>W0 fl hη.1 hη.2.2;have mD:=λj=>W6 fl j hb;have mDb:=λj=>W7 fl j hb;have lD:∀j k,V5 fl (λx=>G0 fl j b x*a k x):=λj k=>X5 fl (cD j) (h.la k);have lDb:∀j k,V5 fl (λx=>G1 fl j b x*a k x):=λj k=>
  X5 fl (cDb j) (h.la k);refine⟨λj=>mb.mul (h.ma j),(mb.mul h.md).add (pZ _ λj _=>(mD j).mul (h.ma j)),λj k=>(mb.mul (h.mf j k)).add (((mDb j).mul (h.ma k)).add (((mDb k).mul (h.ma j)).const_mul _)),
  λj=>X5 fl cb (h.la j),X7 fl (mb.mul h.md) (X5 fl cb h.ld) (X8 fl _ (λj=>(mD j).mul (h.ma j)) λj=>lD j j),λj k=>
   X7 fl (mb.mul (h.mf j k)) (X5 fl cb (h.lf j k)) (X7 fl ((mDb j).mul (h.ma k)) (lDb j k) (X5 fl (λ_ _=>zH) (lDb k j))),?_,?_⟩
 ·intro η hη;have h1:=h.wd _ (T η hη);obtain⟨s1,s2,s3⟩:=T η hη;have i1:∀j,Integrable (λx=>a j x*G0 fl j (λy=>b y*η y) x) (G3 fl):=
   λj=>X0 fl (h.ma j) (h.la j) (W8 fl j (T η hη)).1 (W8 fl j (T η hη)).2.1 (W8 fl j (T η hη)).2.2;have i2:∀j,Integrable (λx=>(G0 fl j b x*a j x)*η x) (G3 fl):=
   λj=>X0 fl ((mD j).mul (h.ma j)) (lD j j) (cη η hη) hη.2.1 hη.2.2;have i3:Integrable (λx=>(b x*d x)*η x) (G3 fl):=X0 fl (mb.mul h.md) (X5 fl cb h.ld) (cη η hη) hη.2.1 hη.2.2;have e1:∀j,∫x,b x*a j x*G0 fl j η x∂(G3 fl)=∫x,a j x*G0 fl j (λy=>b y*η y) x∂(G3 fl)-∫x,(G0 fl j b x*a j x)*η x∂(G3 fl):=by
   intro j;rw[←aJ7 (i1 j) (i2 j)];refine aC1 (oT λx=>?_);simp only[X1 fl j hb hη.1 x];ring
  have e2:∫x,(b x*d x+∑j,G0 fl j b x*a j x)*η x∂(G3 fl)=∫x,(b x*d x)*η x∂(G3 fl)+∑j,∫x,(G0 fl j b x*a j x)*η x∂(G3 fl):=by
   rw[←aL0 _ λj _=>i2 j,
    ←aJ8 i3 (aK9 _ λj _=>i2 j)];refine aC1 (oT λx=>?_);simp only[add_mul,pP]
  have e3:∫x,(b x*d x)*η x∂(G3 fl)=∫x,d x*(b x*η x)∂(G3 fl):=aC1 (oT λx=>by simp only[];ring);rw[e2,e3];simp only[e1,pC];rw[h1];ring
 ·intro η hη j k;have h1:=h.wf _ (T η hη) j k;have i1:∀j k,Integrable (λx=>a k x*G1 fl j (λy=>b y*η y) x) (G3 fl):=
   λj k=>X0 fl (h.ma k) (h.la k) (W9 fl j (T η hη)).1 (W9 fl j (T η hη)).2.1 (W9 fl j (T η hη)).2.2;have i2:∀j k,Integrable (λx=>(G1 fl j b x*a k x)*η x) (G3 fl):=
   λj k=>X0 fl ((mDb j).mul (h.ma k)) (lDb j k) (cη η hη) hη.2.1 hη.2.2;have i3:Integrable (λx=>(b x*f j k x)*η x) (G3 fl):=X0 fl (mb.mul (h.mf j k)) (X5 fl cb (h.lf j k)) (cη η hη) hη.2.1 hη.2.2;have e1:∀j k,∫x,b x*a k x*G1 fl j η x∂(G3 fl)=∫x,a k x*G1 fl j (λy=>b y*η y) x∂(G3 fl)-∫x,(G1 fl j b x*a k x)*η x∂(G3 fl):=by
   intro j k;rw[←aJ7 (i1 j k) (i2 j k)];refine aC1 (oT λx=>?_);simp only[X4 fl j hb hη.1 x];ring
  have e2:∫x,(b x*f j k x+(G1 fl j b x*a k x+-1*(G1 fl k b x*a j x)))*η x
   ∂(G3 fl)=∫x,(b x*f j k x)*η x∂(G3 fl)+
     (∫x,(G1 fl j b x*a k x)*η x∂(G3 fl)-∫x,(G1 fl k b x*a j x)*η x∂(G3 fl)):=by
   have i4:Integrable (λx=>(G1 fl j b x*a k x)*η x-(G1 fl k b x*a j x)*η x) (G3 fl):=(i2 j k).sub (i2 k j);rw[←aJ7 (i2 j k) (i2 k j),←aJ8 i3 i4];refine aC1 (oT λx=>?_);simp only[];ring
  have e3:∫x,(b x*f j k x)*η x∂(G3 fl)=∫x,f j k x*(b x*η x)∂(G3 fl):=aC1 (oT λx=>by simp only[];ring);rw[e1,e1,e2,e3];linear_combination h1
lemma Y0{u:V n->ℂ}{S:Set (V n)}(h0:∀p,p∉S->u p=0){ρ:V n->ℝ}{r:ℝ}(hr:∀y,ρ y≠0->‖y‖< r){x:V n}(hx:x∉tH r S):M1 (λy=>(ρ y:ℂ)) u x=0:=by
 rw[M1];refine integral_eq_zero_of_ae (oT λy=>?_);by_cases hy:ρ y=0
 ·simp[hy]
 ·have h1:x-y∉S:=by
   intro h;refine hx (tI x (x-y) r S h ?_);rw[zQ,aL5];exact(hr y hy).le
  simp[h0 _ h1]
lemma Y3(a:Fin n->V n->ℂ)(d:V n->ℂ)(f:Fin n->Fin n->V n->ℂ)(ma:∀j,Measurable (a j))(md:Measurable d)(mf:∀j k,Measurable (f j k))(la:∀j,MemLp (a j) 2 volume)(ld:MemLp d 2 volume)(lf:∀j k,MemLp (f j k) 2 volume)(S T:Set (V n))(hS:IsCompact S)(hT:IsOpen T)(hST:S⊆T)(h0:∀p,p∉S->(∀j,a j p=0)/\d p=0/\∀j k,f j k p=0)
 (wd:∀η:V n->ℂ,ContDiff ℝ ∞ η->HasCompactSupport η->tsupport η⊆T->∑j,∫x,a j x*WD j η x=-∫x,d x*η x)
 (wf:∀η:V n->ℂ,ContDiff ℝ ∞ η->HasCompactSupport η->tsupport η⊆T->∀j k,(∫x,a k x*v5 j η x)-∫x,a j x*v5 k η x=-∫x,f j k x*η x):
 ∃S':Set (V n),IsCompact S'/\S'⊆T/\S⊆S'/\∀ε:ENNReal,0<ε->∃β:Fin n->V n->ℂ,(∀j,ContDiff ℝ ∞ (β j))/\(∀j,tsupport (β j)⊆S')/\(∀j,∫⁻x,‖β j x-a j x‖ₑ^2<=ε)/\(∫⁻x,‖∑j,WD j (β j) x-d x‖ₑ^2<=ε)/\∀j k,∫⁻x,‖v5 j (β k) x-v5 k (β j) x-f j k x‖ₑ^2<=ε:=by
 obtain⟨δ,hδ,hδT⟩:=hS.exists_cthickening_subset_open hT hST;refine⟨tH δ S,hS.cthickening,hδT,Metric.self_subset_cthickening _,
  λε hε=>?_⟩;let P:(V n->ℂ)->ℝ->Prop:=λu r=>∀ρ:V n->ℝ,Continuous ρ->HasCompactSupport ρ->(∀y,0<=ρ y)->∫y,ρ y=1->(∀y,ρ y≠0->‖y‖< r)->∫⁻x,‖M1 (λy=>(ρ y:ℂ)) u x-u x‖ₑ^2<=ε;have hP:∀u,Measurable u->MemLp u 2 volume->∀ᶠr in 𝓝[>](0:ℝ),P u r:=by
  intro u mu lu;obtain⟨r0,h1,h2⟩:=M4 u mu lu ε hε;filter_upwards[Ioo_mem_nhdsGT h1]with r hr ρ g1 g2 g3 g4 g5;exact h2 ρ g1 g2 g3 g4 λy hy=>(g5 y hy).trans hr.2
 obtain⟨r,⟨⟨h1,h2⟩,h3⟩,hr⟩:=(((aK0.2 λj=>hP _ (ma j) (la j)).and (hP d md ld)).and (aK0.2 λj=>aK0.2 λk=>hP _ (mf j k) (lf j k)) |>.and (Ioo_mem_nhdsGT (show(0:ℝ)<δ/2 by positivity))).exists;obtain⟨ρ,ρ1,ρ2,ρ3,ρ4,ρ5,-⟩:=N1 n r hr.1;let R:V n->ℂ:=λy=>(ρ y:ℂ);have R1:ContDiff ℝ ∞ R:=iO.contDiff.comp ρ1;have R2:HasCompactSupport R:=ρ2.comp_left (g:=λt:ℝ=>(t:ℂ)) (by simp);have R3:ContDiff ℝ 1 R:=R1.of_le (by exact_mod_cast le_top);have ll:∀u:V n->ℂ,MemLp u 2 volume->LocallyIntegrable u volume:=λu hu=>
  hu.locallyIntegrable (by norm_num);have sup:∀j,tsupport (M1 R (a j))⊆tH r S:=λj=>by
  refine aA1 (λx hx=>?_) Metric.isClosed_cthickening;by_contra h;exact hx (Y0 (λp hp=>(h0 p hp).1 j) ρ5 h)
 have rδ:tH r S⊆tH δ S:=tJ (by linarith[hr.2]) _;have τ1:∀x,ContDiff ℝ ∞ λy=>R (x-y):=λx=>
  R1.comp (aL6.sub aL8);have τs:∀x,tsupport (λy=>R (x-y))⊆sQ x r:=λx=>by
  refine aA1 (λy hy=>?_) tC;have h4:ρ (x-y)≠0:=λh=>hy (by simp[R,h]);rw[sZ,dist_comm,zQ];exact(ρ5 _ h4).le
 have τ2:∀x,HasCompactSupport λy=>R (x-y):=λx=>
  (xT x r).of_isClosed_subset (isClosed_tsupport _) (τs x);have τ3:∀x∈tH r S,tsupport (λy=>R (x-y))⊆T:=by
  intro x hx;refine(τs x).trans (subset_trans ?_ hδT);have h5:sQ x r⊆tH r (tH r S):=
   λy hy=>tI y x r _ hx hy;refine h5.trans ((Metric.cthickening_cthickening_subset hr.1.le hr.1.le S).trans ?_);exact tJ (by linarith[hr.2]) _
 have refl:∀(u:V n->ℂ)(x:V n),∫y,u y*R (x-y)=M1 R u x:=by
  intro u x;rw[M1,←integral_sub_left_eq_self (λy=>R y*u (x-y)) volume x];refine aC1 (oT λy=>?_);simp only[aL5];ring
 have zero:∀{P:(V n->ℂ)->V n->ℂ},I0 P->∀j x,x∉tH r S->P (M1 R (a j)) x=0:=by
  intro P hP j x hx;rw[hP.congr _ _ _ (notMem_tsupport_iff_eventuallyEq.1 λh=>hx (sup j h))];exact hP.zero x
 have ed:∀x,∑j,WD j (M1 R (a j)) x=M1 R d x:=by
  intro x;by_cases hx:x∈tH r S
  ·have h6:=wd _ (τ1 x) (τ2 x) (τ3 x hx);rw[refl]at h6;simp only[λj=>M8 j R (a j) R3 R2 (ll _ (la j)) x,qA];rw[h6,neg_neg]
  ·rw[Y0 (λp hp=>(h0 p hp).2.1) ρ5 hx];exact pA λj _=>zero (I3 j) j x hx
 have ef:∀j k x,v5 j (M1 R (a k)) x-v5 k (M1 R (a j)) x=M1 R (f j k) x:=by
  intro j k x;by_cases hx:x∈tH r S
  ·have h6:=wf _ (τ1 x) (τ2 x) (τ3 x hx) j k;rw[refl]at h6;rw[M9 j R (a k) R3 R2 (ll _ (la k)) x,M9 k R (a j) R3 R2 (ll _ (la j)) x];exact(by intro A B C h;linear_combination -h:∀A B C:ℂ,A-B=-C->-A- -B=C) _ _ _ h6
  ·rw[Y0 (λp hp=>(h0 p hp).2.2 j k) ρ5 hx,zero (I4 j) k x hx,zero (I4 k) j x hx,xF]
 refine⟨λj=>M1 R (a j),λj=>M6 R (a j) R1 R2 (ll _ (la j)),
  λj=>(sup j).trans rδ,λj=>h1 j ρ ρ1.continuous ρ2 ρ3 ρ4 ρ5,?_,λj k=>?_⟩
 ·simp only[ed];exact h2 ρ ρ1.continuous ρ2 ρ3 ρ4 ρ5
 ·simp only[ef];exact h3 j k ρ ρ1.continuous ρ2 ρ3 ρ4 ρ5
lemma Y4{x:G}(hx:x∈fl.U){K:Set G}(hK:IsCompact K)(hKs:K⊆(F7 fl x).source)(u:G->ℂ)(mu:Measurable u)(h0:∀y,y∉K->u y=0):∃v:V n->ℂ,Measurable v/\(∀p,p∉fl.g '' K->v p=0)/\(∀y∈(F7 fl x).source,v (fl.g y)=u y):=by
 have s:=F8 fl hx;have hKc:IsCompact (fl.g '' K):=hK.image (H8 fl);have hSt:fl.g '' K⊆(F7 fl x).target:=by
  rintro _ ⟨y,hy,rfl⟩;exact G8 fl hx (hKs hy)
 have mB:MeasurableSet (fl.g '' K):=hKc.measurableSet;refine⟨(fl.g '' K).indicator (u∘(F7 fl x).symm),?_,λp hp=>xL hp _,
  λy hy=>?_⟩
 ·refine aM1 mB ?_ ?_
  ·have h1:(fl.g '' K).domRestrict ((fl.g '' K).indicator (u∘(F7 fl x).symm))=u∘((fl.g '' K).domRestrict (F7 fl x).symm):=by
    funext q;show(fl.g '' K).indicator (u∘(F7 fl x).symm) q=u ((F7 fl x).symm q);rw[xK q.2];rfl
   rw[h1];exact mu.comp (aM2.1 ((F7 fl x).continuousOn_symm.mono hSt)).measurable
  ·have h1:(fl.g '' K)ᶜ.domRestrict ((fl.g '' K).indicator (u∘(F7 fl x).symm))=
    λ_=>0:=by
    funext q;exact xL q.2 _
   rw[h1];exact yX
 ·by_cases hy1:fl.g y∈fl.g '' K
  ·rw[xK hy1,qI,G9 fl hx hy]
  ·rw[xL hy1,h0 y λh=>hy1 ⟨y,h,rfl⟩]
lemma Y5{x:G}(hx:x∈fl.U)(w:G->ENNReal)(W:V n->ENNReal)(mW:Measurable W)(h0:∀y,y∉(F7 fl x).source->w y=0)(h1:∀p,p∉(F7 fl x).target->W p=0)(h:∀y∈(F7 fl x).source,w y=W (fl.g y)):∫⁻y,w y∂(G3 fl)=∫⁻p,W p:=by
 have ms:MeasurableSet (F7 fl x).source:=(F7 fl x).open_source.measurableSet;have mt:MeasurableSet (F7 fl x).target:=(F7 fl x).open_target.measurableSet;have h2:=O7 fl hx W mW;rw[←xI ms,←xI mt]at h2
 calc
  _=∫⁻y,(F7 fl x).source.indicator (λy=>W (fl.g y)) y∂(G3 fl):=by
   refine xE λy=>?_;by_cases hy:y∈(F7 fl x).source
   ·rw[xK hy,h y hy]
   ·rw[xL hy,h0 y hy]
  _=_:=h2
  _=_:=by
   refine xE λy=>?_;by_cases hy:y∈(F7 fl x).target
   ·rw[xK hy]
   ·rw[xL hy,h1 y hy]
lemma Y6{P:(V n->ℂ)->V n->ℂ}(j:Fin n)(hP:P=WD j\/P=v5 j){θ:V n->ℂ}(h:ContDiff ℝ ∞ θ):Measurable (P θ):=by
 have C1:ContDiff ℝ 1 θ:=h.of_le (by exact_mod_cast le_top);have h6:∀w,Continuous (λp=>fderiv ℝ θ p w):=λw=>
  (C1.continuous_fderiv (by norm_num)).clm_apply wX;rcases hP with rfl| rfl
 ·unfold WD;exact(((h6 _).sub (wX.mul (h6 _))).div_const 2).measurable
 ·unfold v5;exact(((h6 _).add (wX.mul (h6 _))).div_const 2).measurable
lemma Y7{x:G}(hx:x∈fl.U){K:Set G}(hKs:K⊆(F7 fl x).source){u θ:G->ℂ}{v Θ:V n->ℂ}(mv:Measurable v)(mΘ:Measurable Θ)(h0:∀y,y∉K->u y=0)(h1:∀p,p∉fl.g '' K->v p=0)(hv:∀y∈(F7 fl x).source,v (fl.g y)=u y)(hΘ:∀y∈(F7 fl x).source,θ y=Θ (fl.g y)):∫y,u y*θ y∂(G3 fl)=∫p,v p*Θ p:=by
 rw[O6 fl hx (λy=>u y*θ y) (λp=>v p*Θ p) (mv.mul mΘ).aestronglyMeasurable (λy hy=>by rw[h0 y λh=>hy (hKs h),aG9])
  λy hy=>by rw[hv y hy,hΘ y hy]];refine aK6 λp hp=>?_;rw[h1 p,aG9];rintro⟨y,hy,rfl⟩;exact hp (G8 fl hx (hKs hy))
lemma Y8{a:Fin n->G->ℂ}{d:G->ℂ}{f:Fin n->Fin n->G->ℂ}(h:V6 fl a d f){x:G}(hx:x∈fl.U){K:Set G}(hK:IsCompact K)(hKs:K⊆(F7 fl x).source)(h0:∀y,y∉K->(∀j,a j y=0)/\d y=0/\∀j k,f j k y=0):V7 fl a d f:=by
 have s:=F8 fl hx;have hKU:=hKs.trans s.2.1;have hSt:fl.g '' K⊆(F7 fl x).target:=by
  rintro _ ⟨y,hy,rfl⟩;exact G8 fl hx (hKs hy)
 have hKc:IsCompact (fl.g '' K):=hK.image (H8 fl);choose a' a1 a2 a3 using λj=>Y4 fl hx hK hKs (a j) (h.ma j) λy hy=>(h0 y hy).1 j;obtain⟨d',d1,d2,d3⟩:=Y4 fl hx hK hKs d h.md λy hy=>(h0 y hy).2.1;choose f' f1 f2 f3 using λj k=>
  Y4 fl hx hK hKs (f j k) (h.mf j k) λy hy=>(h0 y hy).2.2 j k;have L:∀(u:G->ℂ)(v:V n->ℂ),V5 fl u->(∀y,y∉K->u y=0)->Measurable v->(∀p,p∉fl.g '' K->v p=0)->(∀y∈(F7 fl x).source,v (fl.g y)=u y)->MemLp v 2 volume:=by
  intro u v lu u0 mv v0 e;refine⟨mv.aestronglyMeasurable,?_⟩;have h3:eLpNorm v 2 volume^2<⊤:=by
   rw[L7,←Y5 fl hx (λy=>‖u y‖ₑ^2) _ (mv.enorm.pow_const 2) (λy hy=>by simp[u0 y λh=>hy (hKs h)]) (λp hp=>by simp[v0 p λh=>hp (hSt h)]) (λy hy=>by rw[e y hy]),
    ←setLIntegral_eq_of_support_subset (s:=K)]
   ·exact lu K hK hKU
   ·intro y hy;by_contra h;exact hy (by simp[u0 y h])
  exact(oO.1 h3).resolve_right aB5
 have psh:∀η:V n->ℂ,ContDiff ℝ ∞ η->HasCompactSupport η->tsupport η⊆(F7 fl x).target->P2 fl (O1 fl x η):=λη e1 e2 e3=>
  ⟨O4 fl hx η e1 e2 e3,(O2 fl hx η e2 e3).1,(O2 fl hx η e2 e3).2.trans s.2.1⟩;have pD:∀(η:V n->ℂ)j,∀y∈(F7 fl x).source,G0 fl j (O1 fl x η) y=WD j η (fl.g y):=λη j y hy=>
  O5 fl (I3 j) hx η hy;have pDb:∀(η:V n->ℂ)j,∀y∈(F7 fl x).source,G1 fl j (O1 fl x η) y=v5 j η (fl.g y):=λη j y hy=>
  O5 fl (I4 j) hx η hy;have p0:∀(η:V n->ℂ),∀y∈(F7 fl x).source,O1 fl x η y=η (fl.g y):=
  λη y hy=>xK hy _;obtain⟨S',S1,S2,S3,S4⟩:=Y3 a' d' f' a1 d1 f1 (λj=>L _ _ (h.la j) (λy hy=>(h0 y hy).1 j) (a1 j) (a2 j) (a3 j)) (L _ _ h.ld (λy hy=>(h0 y hy).2.1) d1 d2 d3) (λj k=>L _ _ (h.lf j k) (λy hy=>(h0 y hy).2.2 j k) (f1 j k) (f2 j k) (f3 j k)) (fl.g '' K) (F7 fl x).target hKc (F7 fl x).open_target hSt (λp hp=>⟨λj=>a2 j p hp,d2 p hp,λj k=>f2 j k p hp⟩)
  (by
    intro η e1 e2 e3;have h1:=h.wd _ (psh η e1 e2 e3);rw[Y7 fl hx hKs d1 e1.continuous.measurable (λy hy=>(h0 y hy).2.1) d2 d3 (p0 η)]at h1;rw[←h1];refine pF rfl λj _=>?_;exact(Y7 fl hx hKs (a1 j) (Y6 j (tW rfl) e1) (λy hy=>(h0 y hy).1 j) (a2 j) (a3 j) (pD η j)).symm)
  (by
    intro η e1 e2 e3 j k;have h1:=h.wf _ (psh η e1 e2 e3) j k;rw[Y7 fl hx hKs (f1 j k) e1.continuous.measurable (λy hy=>(h0 y hy).2.2 j k) (f2 j k) (f3 j k) (p0 η),Y7 fl hx hKs (a1 k) (Y6 j (tX rfl) e1) (λy hy=>(h0 y hy).1 k) (a2 k) (a3 k) (pDb η j),Y7 fl hx hKs (a1 j) (Y6 k (tX rfl) e1) (λy hy=>(h0 y hy).1 j) (a2 j) (a3 j) (pDb η k)]at h1;exact h1);have hK':(F7 fl x).symm '' S'⊆(F7 fl x).source:=by
  rintro _ ⟨q,hq,rfl⟩;exact(F7 fl x).map_target (S2 hq)
 have hKK:K⊆(F7 fl x).symm '' S':=λy hy=>
  ⟨fl.g y,S3 ⟨y,hy,rfl⟩,G9 fl hx (hKs hy)⟩;have cK':IsCompact ((F7 fl x).symm '' S'):=S1.image_of_continuousOn ((F7 fl x).continuousOn_symm.mono S2);refine⟨(F7 fl x).symm '' S',cK',hK'.trans s.2.1,λy hy=>h0 y λh=>hy (hKK h),
  λε hε=>?_⟩;obtain⟨β,β1,β2,β3,β4,β5⟩:=S4 ε hε;have βc:∀j,HasCompactSupport (β j):=λj=>
  S1.of_isClosed_subset (isClosed_tsupport _) (β2 j);have βs:∀j,tsupport (O1 fl x (β j))⊆(F7 fl x).symm '' S':=λj=>by
  refine aA1 (λy hy=>?_) cK'.isClosed;have hy1:y∈(F7 fl x).source:=by
   by_contra h;exact hy (xL h _)
  refine⟨fl.g y,β2 j (subset_tsupport _ λh=>hy ?_),G9 fl hx hy1⟩;rw[p0 _ y hy1,h]
 have z1:∀{P:(V n->ℂ)->V n->ℂ},I0 P->∀j p,p∉(F7 fl x).target->P (β j) p=0:=by
  intro P hP j p hp;rw[hP.congr _ _ _ (notMem_tsupport_iff_eventuallyEq.1 λh=>hp (S2 (β2 j h)))];exact hP.zero p
 have z2:∀{P:(V n->ℂ)->V n->ℂ},I0 P->∀j y,y∉(F7 fl x).source->I5 fl P (O1 fl x (β j)) y=0:=λhP j y hy=>
  I9 fl hP λh=>hy (hK' (βs j h));refine⟨λj=>O1 fl x (β j),λj=>psh _ (β1 j) (βc j) ((β2 j).trans S2),
  λy hy j h=>hy (βs j h),λj=>?_,?_,λj k=>?_⟩
 ·rw[Y5 fl hx _ (λp=>‖β j p-a' j p‖ₑ^2) (((β1 j).continuous.measurable.sub (a1 j)).enorm.pow_const 2)]
  ·exact β3 j
  ·intro y hy;rw[(h0 y λh=>hy (hKs h)).1 j];simp[O1,xL hy]
  ·intro p hp;rw[a2 j p λh=>hp (hSt h),image_eq_zero_of_notMem_tsupport λh=>hp (S2 (β2 j h))];simp
  ·intro y hy;show‖O1 fl x (β j) y-a j y‖ₑ^2=_;rw[p0 _ y hy,a3 j y hy]
 ·rw[Y5 fl hx _ (λp=>‖∑j,WD j (β j) p-d' p‖ₑ^2)
   (((pZ _ λj _=>Y6 j (tW rfl) (β1 j)).sub
     d1).enorm.pow_const 2)]
  ·exact β4
  ·intro y hy;have h1:∀j,G0 fl j (O1 fl x (β j)) y=0:=λj=>z2 (I3 j) j y hy;rw[(h0 y λh=>hy (hKs h)).2.1];simp[h1]
  ·intro p hp;have h1:∀j,WD j (β j) p=0:=λj=>z1 (I3 j) j p hp;rw[d2 p λh=>hp (hSt h)];simp[h1]
  ·intro y hy;simp only[pD _ _ y hy,d3 y hy]
 ·rw[Y5 fl hx _ (λp=>‖v5 j (β k) p-v5 k (β j) p-f' j k p‖ₑ^2)
   ((((Y6 j (tX rfl) (β1 k)).sub (Y6 k (tX rfl) (β1 j))).sub
     (f1 j k)).enorm.pow_const 2)]
  ·exact β5 j k
  ·intro y hy;have h1:∀i j,G1 fl i (O1 fl x (β j)) y=0:=λi j=>z2 (I4 i) j y hy;rw[(h0 y λh=>hy (hKs h)).2.2 j k];simp[h1]
  ·intro p hp;have h1:∀i j,v5 i (β j) p=0:=λi j=>z1 (I4 i) j p hp;rw[f2 j k p λh=>hp (hSt h)];simp[h1]
  ·intro y hy;simp only[pDb _ _ y hy,f3 j k y hy]
lemma Y9(j:Fin n){b η:G->ℂ}(hb:G2 fl 1 b)(hη:G2 fl 1 η)(x:G):G0 fl j (λy=>b y*η y) x=G0 fl j b x*η x+b x*G0 fl j η x:=by
 by_cases hx:x∈fl.U
 ·rw[K6 fl j _ hx,K6 fl j _ hx,K6 fl j _ hx];have h:=B7 j ((hb x hx).differentiableAt (by simp)) ((hη x hx).differentiableAt (by simp));simp only[qI,I6 fl hx]at h⊢;exact h
 ·have h:∀u,G0 fl j u x=0:=λu=>xL hx _;simp[h]
lemma Z0(j:Fin n){b η:G->ℂ}(hb:G2 fl 1 b)(hη:G2 fl 1 η)(x:G):G1 fl j (λy=>b y*η y) x=G1 fl j b x*η x+b x*G1 fl j η x:=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl j _ hx,K7 fl j _ hx,K7 fl j _ hx];have h:=B8 j ((hb x hx).differentiableAt (by simp)) ((hη x hx).differentiableAt (by simp));simp only[qI,I6 fl hx]at h⊢;exact h
 ·have h:∀u,G1 fl j u x=0:=λu=>xL hx _;simp[h]
lemma Z1{P:(V n->ℂ)->V n->ℂ}(hP:I0 P){b η:G->ℂ}(hb:G2 fl 1 b)(hη:G2 fl 1 η)(x:G):I5 fl P (λy=>b y+η y) x=I5 fl P b x+I5 fl P η x:=by
 by_cases hx:x∈fl.U
 ·simp only[I5];rw[xK hx,xK hx,xK hx];exact hP.add _ _ _ ((hb x hx).differentiableAt (by simp)) ((hη x hx).differentiableAt (by simp))
 ·simp only[I5];rw[xL hx,xL hx,xL hx,zV]
lemma Z2(j:Fin n){b η:G->ℂ}(hb:G2 fl 1 b)(hη:G2 fl 1 η)(x:G):G0 fl j (λy=>b y+η y) x=G0 fl j b x+G0 fl j η x:=Z1 fl (I3 j) hb hη x
lemma Z3(j:Fin n){b η:G->ℂ}(hb:G2 fl 1 b)(hη:G2 fl 1 η)(x:G):G1 fl j (λy=>b y+η y) x=G1 fl j b x+G1 fl j η x:=Z1 fl (I4 j) hb hη x
lemma Z4(j:Fin n)(c:ℂ)(x:G):G0 fl j (λ_=>c) x=0:=by
 by_cases hx:x∈fl.U
 ·rw[K6 fl j _ hx];have h:((λ_=>c)∘(F7 fl x).symm:V n->ℂ)=λ_=>c:=rfl;rw[h,WD];simp
 ·exact xL hx _
lemma Z5(j:Fin n)(c:ℂ)(x:G):G1 fl j (λ_=>c) x=0:=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl j _ hx];have h:((λ_=>c)∘(F7 fl x).symm:V n->ℂ)=λ_=>c:=rfl;rw[h,v5];simp
 ·exact xL hx _
lemma Z6(j:Fin n){ψ:G->ℝ}(hψ:P3 fl ψ)(x:G):G1 fl j (λq=>((ψ q:ℝ):ℂ)) x=conj (G0 fl j (λq=>((ψ q:ℝ):ℂ)) x):=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl j _ hx,K6 fl j _ hx];have h:=C6 j ((hψ x hx).differentiableAt (by simp));rw[←h];congr 1;funext q;simp[qI]
 ·have h:∀u,G1 fl j u x=0:=λu=>xL hx _;have h':∀u,G0 fl j u x=0:=λu=>xL hx _;simp[h,h']
lemma Z7(c:ℂ){m:WithTop ℕ∞}:G2 fl m (λ_=>c):=λ_ _=>zF
lemma Z8{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ):P3 fl (W2 φ ψ A):=by
 have h:(λq=>((W2 φ ψ A q:ℝ):ℂ))=
  λq=>((φ q:ℝ):ℂ)+((ψ q:ℝ):ℂ)+(A:ℂ)*((ψ q:ℝ):ℂ)^2:=by funext q;simp[W2]
 rw[P3,h];exact λx hx=>((hφ x hx).add (hψ x hx)).add (zF.mul ((hψ x hx).pow 2))
lemma Z9{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ):P3 fl (W1 φ ψ A):=by
 have h:(λq=>((W1 φ ψ A q:ℝ):ℂ))=
  λq=>((φ q:ℝ):ℂ)+(A:ℂ)*((ψ q:ℝ):ℂ)^2:=by funext q;simp[W1]
 rw[P3,h];exact λx hx=>(hφ x hx).add (zF.mul ((hψ x hx).pow 2))
lemma aA{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ):P3 fl (W3 φ ψ A):=by
 have h:(λq=>((W3 φ ψ A q:ℝ):ℂ))=
  λq=>((φ q:ℝ):ℂ)+2*((ψ q:ℝ):ℂ)+(A:ℂ)*((ψ q:ℝ):ℂ)^2:=by funext q;simp[W3]
 rw[P3,h];exact λx hx=>((hφ x hx).add (zF.mul (hψ x hx))).add (zF.mul ((hψ x hx).pow 2))
lemma aB(P Q:Fin n->Fin n->ℂ)(X Y v w:Fin n->ℂ)(s t:ℂ):∑j,∑k,(P j k+(s*Q j k+t*(X j*Y k)))*v j*w k=
 (∑j,∑k,P j k*v j*w k)+s*(∑j,∑k,Q j k*v j*w k)+t*((∑j,X j*v j)*∑k,Y k*w k):=by
 rw[pS];simp only[pO,←pU];exact pF rfl λj _=>pF rfl λk _=>by ring
lemma aC{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ)(x:G)(v:Fin n->ℂ):Lv fl (W3 φ ψ A) x v=Lv fl φ x v+(2+2*A*ψ x)*Lv fl ψ x v+2*A*‖∑j,G0 fl j (λq=>((ψ q:ℝ):ℂ)) x*v j‖^2:=by
 have to1:∀{u},G2 fl ∞ u->G2 fl 1 u:=λh y hy=>
  (h y hy).of_le (by exact_mod_cast le_top);have to2:∀{u},G2 fl ∞ u->G2 fl 2 u:=λh y hy=>
  (h y hy).of_le (by first| exact WithTop.coe_le_coe.2 le_top| norm_num | simp);have pf:=to1 hφ;have pp:=to1 hψ;have e1:∀k,G1 fl k (λq=>((W3 φ ψ A q:ℝ):ℂ))=λy=>
  G1 fl k (λq=>((φ q:ℝ):ℂ)) y+(2+(2*A:ℂ)*((ψ y:ℝ):ℂ))*G1 fl k (λq=>((ψ q:ℝ):ℂ)) y:=by
  intro k;have h:(λq=>((W3 φ ψ A q:ℝ):ℂ))=λq=>((φ q:ℝ):ℂ)+(2+(A:ℂ)*((ψ q:ℝ):ℂ))*((ψ q:ℝ):ℂ):=by funext q;simp[W3];ring
  have s1:G2 fl 1 λq=>(A:ℂ)*((ψ q:ℝ):ℂ):=λy hy=>
   zF.mul (pp y hy);have s2:G2 fl 1 λq=>2+(A:ℂ)*((ψ q:ℝ):ℂ):=λy hy=>
   zF.add (s1 y hy);funext y;rw[h,Z3 fl k pf (η:=λq=>(2+(A:ℂ)*((ψ q:ℝ):ℂ))*((ψ q:ℝ):ℂ)) (λy hy=>(s2 y hy).mul (pp y hy)),Z0 fl k s2 pp,Z3 fl k (Z7 fl 2) s1,Z0 fl k (Z7 fl _) pp,Z5,Z5];ring
 have e2:∀j k,G0 fl j (G1 fl k (λq=>((W3 φ ψ A q:ℝ):ℂ))) x=G0 fl j (G1 fl k (λq=>((φ q:ℝ):ℂ))) x+
  ((2+(2*A:ℂ)*((ψ x:ℝ):ℂ))*G0 fl j (G1 fl k (λq=>((ψ q:ℝ):ℂ))) x+
    (2*A:ℂ)*(G0 fl j (λq=>((ψ q:ℝ):ℂ)) x*G1 fl k (λq=>((ψ q:ℝ):ℂ)) x)):=by
  intro j k;have s1:G2 fl 1 λq=>(2*A:ℂ)*((ψ q:ℝ):ℂ):=λy hy=>
   zF.mul (pp y hy);have s2:G2 fl 1 λq=>2+(2*A:ℂ)*((ψ q:ℝ):ℂ):=λy hy=>
   zF.add (s1 y hy);have s3:=K4 fl k (to2 hψ);rw[e1,Z2 fl j (K4 fl k (to2 hφ)) (η:=λq=>(2+(2*A:ℂ)*((ψ q:ℝ):ℂ))*G1 fl k (λq=>((ψ q:ℝ):ℂ)) q) (λy hy=>(s2 y hy).mul (s3 y hy)),Y9 fl j s2 s3,Z2 fl j (Z7 fl 2) s1,Y9 fl j (Z7 fl _) pp,Z4,Z4];ring
 rw[Lv,Lv,Lv];simp only[e2];rw[aB];have e3:∑k,G1 fl k (λq=>((ψ q:ℝ):ℂ)) x*conj (v k)=conj (∑j,G0 fl j (λq=>((ψ q:ℝ):ℂ)) x*v j):=by
  rw[map_sum];exact pF rfl λk _=>by rw[Z6 fl k hψ,map_mul]
 rw[e3,jF,iL];have e4:(2+(2*A:ℂ)*((ψ x:ℝ):ℂ))=((2+2*A*ψ x:ℝ):ℂ):=by push_cast;ring
 have e5:(2*A:ℂ)=((2*A:ℝ):ℂ):=by push_cast;ring
 rw[e4,e5,jG,jG,jH,jH,iS]
lemma aD{φ:G->ℝ}(h:P3 fl φ){x:G}(hx:x∈fl.U):ContinuousAt φ x:=jI.continuousAt.comp (L4 fl h hx)
lemma aE{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ)(α:Fin n->G->ℂ)(x:G):∑j,K5 fl (W3 φ ψ A) j (α j) x=-((vA (ψ x):ℝ):ℂ)*Ts fl φ ψ A α x+
 -∑j,G0 fl j (λq=>((ψ q:ℝ):ℂ)) x*α j x:=by
 have to1:∀{u},G2 fl ∞ u->G2 fl 1 u:=λh y hy=>
  (h y hy).of_le (by exact_mod_cast le_top);have h:(λq=>((W3 φ ψ A q:ℝ):ℂ))=λq=>((W2 φ ψ A q:ℝ):ℂ)+((ψ q:ℝ):ℂ):=by funext q;simp[W3,W2];ring
 have e1:((vA (ψ x):ℝ):ℂ)*((vA (-ψ x):ℝ):ℂ)=1:=by rw[←jJ,←vG];simp
 rw[Ts,show∀S:ℂ,-((vA (ψ x):ℝ):ℂ)*(-((vA (-ψ x):ℝ):ℂ)*S)=(((vA (ψ x):ℝ):ℂ)*((vA (-ψ x):ℝ):ℂ))*S from λS=>by ring,e1,one_mul,
  ←sub_eq_add_neg,←pC];refine pF rfl λj _=>?_;rw[K5,K5,h,Z2 fl j (to1 (Z8 fl hφ hψ A)) (to1 hψ)];ring
lemma aF(p q T:ℂ)(e A:ℝ)(hA:1<=A)(he:0<e)(h:p=-(e:ℂ)*T+-q):‖p‖^2<=(1+1/A)*(e^2*‖T‖^2)+(1+A)*‖q‖^2:=by
 have h1:‖p‖<=e*‖T‖+‖q‖:=by
  rw[h];refine(zC _ _).trans ?_;rw[zE,aL7,aL7,iF,uZ he.le]
 have h2:‖p‖^2<=(e*‖T‖+‖q‖)^2:=by gcongr
 have hA0:0<A:=by linarith
 have h3:(1+1/A)*(e^2*‖T‖^2)+(1+A)*‖q‖^2-(e*‖T‖+‖q‖)^2=(e*‖T‖-A*‖q‖)^2/A:=by
  field_simp;ring
 have h4:0<=(e*‖T‖-A*‖q‖)^2/A:=by positivity
 linarith
lemma aG{α:Type*}[MeasurableSpace α]{ν:Measure α}{u v w:α->ℂ}(mu:Measurable u){ε:ENNReal}(h1:∫⁻x,‖u x‖ₑ^2∂ν<=ε/4)(h2:∫⁻x,‖v x‖ₑ^2∂ν<=ε/4)(h:∀x,w x=u x+v x):∫⁻x,‖w x‖ₑ^2∂ν<=ε:=by
 have h3:∀x,‖w x‖ₑ^2<=2*‖u x‖ₑ^2+2*‖v x‖ₑ^2:=λx=>by
  rw[h x];have:=X6 (u x) (v x) one_pos;norm_num at this;exact this
 calc
  _<=∫⁻x,(2*‖u x‖ₑ^2+2*‖v x‖ₑ^2)∂ν:=xJ h3
  _=2*∫⁻x,‖u x‖ₑ^2∂ν+2*∫⁻x,‖v x‖ₑ^2∂ν:=by
   rw[aF4 ((mu.enorm.pow_const 2).const_mul 2),aB9 _ _ (by simp),aB9 _ _ (by simp)]
  _<=2*(ε/4)+2*(ε/4):=by gcongr
  _=4*(ε/4):=by ring
  _=ε:=mY (by norm_num) (by norm_num)
lemma aH{a a₁ a₂:Fin n->G->ℂ}{d d₁ d₂:G->ℂ}{f f₁ f₂:Fin n->Fin n->G->ℂ}(h1:V7 fl a₁ d₁ f₁)(h2:V7 fl a₂ d₂ f₂)(ma:∀j,Measurable (a₁ j))(md:Measurable d₁)(mf:∀j k,Measurable (f₁ j k))(ea:∀j x,a j x=a₁ j x+a₂ j x)(ed:∀x,d x=d₁ x+d₂ x)(ef:∀j k x,f j k x=f₁ j k x+f₂ j k x):V7 fl a d f:=by
 obtain⟨K1,c1,s1,z1,g1⟩:=h1;obtain⟨K2,c2,s2,z2,g2⟩:=h2;refine⟨K1∪K2,c1.union c2,aM8 s1 s2,λx hx=>?_,λε hε=>?_⟩
 ·obtain⟨p1,p2,p3⟩:=z1 x λh=>hx (tW h);obtain⟨q1,q2,q3⟩:=z2 x λh=>hx (tX h);exact⟨λj=>by rw[ea,p1,q1,zV],by rw[ed,p2,q2,zV],
   λj k=>by rw[ef,p3,q3,zV]⟩
 ·have hε4:0<ε/4:=ENNReal.div_pos hε.ne' (by norm_num);obtain⟨β,b1,b2,b3,b4,b5⟩:=g1 _ hε4;obtain⟨γ,r1,r2,r3,r4,r5⟩:=g2 _ hε4;have to1:∀{u},G2 fl ∞ u->G2 fl 1 u:=λh y hy=>
   (h y hy).of_le (by exact_mod_cast le_top);have mβ:∀j,Measurable (β j):=λj=>(W0 fl (b1 j).1 (b1 j).2.2).measurable;refine⟨λj x=>β j x+γ j x,λj=>⟨λy hy=>((b1 j).1 y hy).add ((r1 j).1 y hy),
   (b1 j).2.1.add (r1 j).2.1,(tsupport_add _ _).trans (aM8 (b1 j).2.2 (r1 j).2.2)⟩,λx hx j h=>?_,λj=>?_,?_,λj k=>?_⟩
  ·rcases tsupport_add _ _ h with h| h
   ·exact b2 x (λh=>hx (tW h)) j h
   ·exact r2 x (λh=>hx (tX h)) j h
  ·refine aG ((mβ j).sub (ma j)) (b3 j) (r3 j) λx=>?_;simp only[uC];rw[ea];ring
  ·refine aG ((pZ _ λj _=>W6 fl j (b1 j).1).sub md) b4 r4
    λx=>?_;simp only[uC];rw[ed];simp only[λj=>Z1 fl (I3 j) (to1 (b1 j).1) (to1 (r1 j).1) x,
    show∀j u,G0 fl j u=I5 fl (WD j) u from λ_ _=>rfl,pU];ring
  ·refine aG (((W7 fl j (b1 k).1).sub (W7 fl k (b1 j).1)).sub (mf j k)) (b5 j k) (r5 j k) λx=>?_;simp only[uC];rw[ef];simp only[λj k=>Z1 fl (I4 j) (to1 (b1 k).1) (to1 (r1 k).1) x,
    show∀j u,G1 fl j u=I5 fl (v5 j) u from λ_ _=>rfl];ring
lemma aI(b:G->G->ℂ)(W:G->Set G)(hbW:∀x∈fl.U,IsOpen (W x)/\x∈W x/\(∀y∈W x,b x y=1)/\G2 fl ∞ (b x)/\IsCompact (tsupport (b x))/\tsupport (b x)⊆(F7 fl x).source):∀t:Finset G,(∀x∈t,x∈fl.U)->∀(a:Fin n->G->ℂ)(d:G->ℂ)(f:Fin n->Fin n->G->ℂ),V6 fl a d f->∀K:Set G,IsCompact K->K⊆fl.U->(∀y,y∉K->(∀j,a j y=0)/\d y=0/\∀j k,f j k y=0)->K⊆⋃x∈t,W x->V7 fl a d f:=by
 classical
 have to1:∀{u},G2 fl ∞ u->G2 fl 1 u:=λh y hy=>
  (h y hy).of_le (by exact_mod_cast le_top);intro t
 induction t using oZ with
 | empty=>
   intro _ a d f _ K _ _ h0 hK;have hK0:∀y,y∉K:=λy hy=>by simpa using hK hy
   have z1:∀j x,G0 fl j (λ_=>(0:ℂ)) x=0:=λj x=>Z4 fl j 0 x;have z2:∀j x,G1 fl j (λ_=>(0:ℂ)) x=0:=λj x=>Z5 fl j 0 x;have t0:tsupport (λ_:G=>(0:ℂ))=∅:=by rw[tsupport_eq_empty_iff];rfl
   refine⟨∅,aJ0,aM9 _,λx _=>h0 x (hK0 x),λε _=>
    ⟨λ_ _=>0,λj=>⟨Z7 fl 0,?_,?_⟩,λx _ j h=>?_,λj=>?_,?_,
      λj k=>?_⟩⟩
   ·rw[HasCompactSupport,t0];exact aJ0
   ·rw[t0];exact aM9 _
   ·rw[t0]at h;exact h
   ·simp[(h0 _ (hK0 _)).1]
   ·simp[z1,(h0 _ (hK0 _)).2.1]
   ·simp[z2,(h0 _ (hK0 _)).2.2]
 | insert x t _ ih=>
   intro ht a d f h K hK hKU h0 hKt;have hx:=ht x (pW x t);obtain⟨oW,-,b1,bS,bK,bs⟩:=hbW x hx;have mb:Measurable (b x):=(W0 fl bS (bs.trans (F8 fl hx).2.1)).measurable;have sN:G2 fl ∞ (λy=>-1*b x y):=λy hy=>zF.mul (bS y hy);have bS':G2 fl ∞ (λy=>1+-1*b x y):=λy hy=>
    zF.add (sN y hy);have mb':Measurable (λy=>1+-1*b x y):=yX.add (mb.const_mul _);have H1:=X9 fl h bS mb;have H2:=X9 fl h bS' mb';have z:∀β:G->ℂ,∀y,(y∉K\/y∉tsupport β)->(∀j,β y*a j y=0)/\(β y*d y+∑j,G0 fl j β y*a j y)=0/\∀j k,(β y*f j k y+(G1 fl j β y*a k y+-1*(G1 fl k β y*a j y)))=0:=by
    rintro β y (hy| hy)
    ·obtain⟨p1,p2,p3⟩:=h0 y hy;simp[p1,p2,p3]
    ·have q1:β y=0:=image_eq_zero_of_notMem_tsupport hy;have q2:∀j,G0 fl j β y=0:=λj=>I9 fl (I3 j) hy;have q3:∀j,G1 fl j β y=0:=λj=>I9 fl (I4 j) hy;simp[q1,q2,q3]
   have A1:=Y8 fl H1 hx (hK.inter_right (isClosed_tsupport (b x)))
    (aK4.trans bs) λy hy=>z (b x) y (by by_contra h;push Not at h;exact hy h);have ts:tsupport (λy=>1+-1*b x y)⊆(W x)ᶜ:=by
    refine aA1 ?_ oW.isClosed_compl;intro y hy hyW;apply hy;simp[b1 y hyW]
   have A2:=ih (λz hz=>ht z (pY hz)) _ _ _ H2 (K\W x)
    (hK.diff oW) (diff_subset.trans hKU) (λy hy=>z _ y (by
      by_contra h;push Not at h;exact hy ⟨h.1,ts h.2⟩)) (by
      intro y hy;have y3:=hKt hy.1;simp only[pX,aC4,exists_prop]at y3⊢;obtain⟨z,rfl| hz,hzW⟩:=y3
      ·exact absurd hzW hy.2
      ·exact⟨z,hz,hzW⟩);have e1:∀j y,G0 fl j (λy=>1+-1*b x y) y=-G0 fl j (b x) y:=λj y=>by
    rw[Z2 fl j (Z7 fl 1) (to1 sN),Y9 fl j (Z7 fl _) (to1 bS),Z4,Z4];ring
   have e2:∀j y,G1 fl j (λy=>1+-1*b x y) y=-G1 fl j (b x) y:=λj y=>by
    rw[Z3 fl j (Z7 fl 1) (to1 sN),Z0 fl j (Z7 fl _) (to1 bS),Z5,Z5];ring
   refine aH fl A1 A2 H1.ma H1.md H1.mf (λj y=>?_) (λy=>?_) λj k y=>?_
   ·ring
   ·simp only[e1];simp only[neg_mul,qA];ring
   ·simp only[e2];ring
lemma aJ{a:Fin n->G->ℂ}{d:G->ℂ}{f:Fin n->Fin n->G->ℂ}(h:V6 fl a d f){K:Set G}(hK:IsCompact K)(hKU:K⊆fl.U)(h0:∀y,y∉K->(∀j,a j y=0)/\d y=0/\∀j k,f j k y=0):V7 fl a d f:=by
 have hb:∀x:G,∃(b:G->ℂ)(W:Set G),x∈fl.U->IsOpen W/\x∈W/\(∀y∈W,b y=1)/\G2 fl ∞ b/\IsCompact (tsupport b)/\tsupport b⊆(F7 fl x).source:=by
  intro x;by_cases hx:x∈fl.U
  ·obtain⟨b,W,h⟩:=J2 fl hx;exact⟨b,W,λ_=>h⟩
  ·exact⟨λ_=>0,∅,λh=>absurd h hx⟩
 choose b W hbW using hb;obtain⟨t,ht1,ht2⟩:=hK.elim_nhds_subcover W (λx hx=>(hbW x (hKU hx)).1.mem_nhds (hbW x (hKU hx)).2.1);exact aI fl b W hbW t (λx hx=>hKU (ht1 x hx)) a d f h K hK hKU h0 ht2
lemma aK{K:Set G}(c:P5 fl K){φ:G->ℝ}{M:G->Fin n->Fin n->ℂ}{A:ℝ}(hC:P8 fl φ M)(hA:1<=A)(α:Fin n->G->ℂ)(hα:∀j,P2 fl (α j)):∫⁻x,lB (Qf (M x) λj=>α j x)*lB (vA (-W3 φ c.ψ A x))∂(G3 fl)<=lB (1+1/A)*P4 fl (Ts fl φ c.ψ A α) (W1 φ c.ψ A)+∑j,∑k,P4 fl (λx=>G1 fl j (α k) x-G1 fl k (α j) x) (W3 φ c.ψ A):=by
 have hA0:0<A:=by linarith
 have to2:∀{u},G2 fl ∞ u->G2 fl 2 u:=λh y hy=>
  (h y hy).of_le (by first| exact WithTop.coe_le_coe.2 le_top| norm_num | simp);have s3:=aA fl hC.sm c.sm A;have s2:=Z8 fl hC.sm c.sm A;have s1:=Z9 fl hC.sm c.sm A;have hα2:=λj=>to2 (hα j).1;obtain⟨B1,B2⟩:=K9 fl (W3 φ c.ψ A) (to2 s3) α hα2 (λj=>(hα j).2.1)
  λj=>(hα j).2.2;have hK:IsCompact (⋃j,tsupport (α j)):=aN0 λj=>(hα j).2.1.isCompact;have hKU:(⋃j,tsupport (α j))⊆fl.U:=aN1 λj=>(hα j).2.2;have zα:∀x,x∉(⋃j,tsupport (α j))->∀j,x∉tsupport (α j):=λx hx j h=>
  hx (aC4.2 ⟨j,h⟩);have zα':∀x,x∉(⋃j,tsupport (α j))->∀j,α j x=0:=λx hx j=>
  image_eq_zero_of_notMem_tsupport (zα x hx j);have zD:∀w x,x∉(⋃j,tsupport (α j))->∀j,K5 fl w j (α j) x=0:=by
  intro w x hx j;have h1:G0 fl j (α j) x=0:=I9 fl (I3 j) (zα x hx j);rw[K5,h1,zα' x hx j,aA5,xF]
 have zDb:∀x,x∉(⋃j,tsupport (α j))->∀j k,G1 fl k (α j) x=0:=λx hx j k=>
  I9 fl (I4 k) (zα x hx j);have zT:∀x,x∉(⋃j,tsupport (α j))->Ts fl φ c.ψ A α x=0:=λx hx=>by simp[Ts,zD _ x hx]
 have cW:∀{w:G->ℝ},P3 fl w->∀x∈fl.U,ContinuousAt (λx=>vA (-w x)) x:=
  λh x hx=>vI.continuousAt.comp (aD fl h hx).neg;have cT:∀x∈fl.U,ContinuousAt (Ts fl φ c.ψ A α) x:=by
  intro x hx;have c1:∀j,ContinuousAt (K5 fl (W2 φ c.ψ A) j (α j)) x:=λj=>
   (L4 fl (K3 fl j (hα2 j)) hx).sub ((L4 fl (K3 fl j (to2 s2)) hx).mul (L4 fl (hα2 j) hx));have c4:ContinuousAt (λx=>∑j,K5 fl (W2 φ c.ψ A) j (α j) x) x:=tendsto_finsetSum _ λj _=>c1 j;exact(iW.continuousAt.comp (cW c.sm x hx)).neg.mul c4
 have c2:∀j k,∀x∈fl.U,ContinuousAt (G1 fl j (α k)) x:=λj k x hx=>
  L4 fl (K4 fl j (hα2 k)) hx;let Y1:G->ℝ:=λx=>(1+1/A)*(‖Ts fl φ c.ψ A α x‖^2*vA (-W1 φ c.ψ A x));let Y2:Fin n->Fin n->G->ℝ:=λj k x=>
  ‖G1 fl j (α k) x-G1 fl k (α j) x‖^2*vA (-W3 φ c.ψ A x);have i1:Integrable Y1 (G3 fl):=by
  refine L6 fl Y1 _ hK (λx hx=>?_) λx hx=>?_
  ·exact zH.mul (((cT x (hKU hx)).norm.pow 2).mul (cW s1 x (hKU hx)))
  ·simp[Y1,zT x hx]
 have i2:∀j k,Integrable (Y2 j k) (G3 fl):=λj k=>by
  refine L6 fl (Y2 j k) _ hK (λx hx=>?_) λx hx=>?_
  ·exact(((c2 j k x (hKU hx)).sub (c2 k j x (hKU hx))).norm.pow 2).mul (cW s3 x (hKU hx))
  ·simp[Y2,zDb x hx]
 have i2':Integrable (λx=>∑j,∑k,Y2 j k x) (G3 fl):=aK9 _ λj _=>aK9 _ λk _=>i2 j k;have n1:∀x,0<=Y1 x:=λx=>by simp only[Y1];positivity
 have n2:∀j k x,0<=Y2 j k x:=λj k x=>by simp only[Y2];positivity
 have n2':∀x,0<=∑j,∑k,Y2 j k x:=λx=>
  pH λj _=>pH λk _=>n2 j k x;let B:G->ℝ:=λx=>((((‖∑j,K5 fl (W3 φ c.ψ A) j (α j) x‖^2+(1/2:ℝ)*∑j,∑k,‖G1 fl j (α k) x-G1 fl k (α j) x‖^2
  -∑j,∑k,‖G1 fl k (α j) x‖^2:ℝ):ℂ)
  -∑j,∑k,G0 fl j (G1 fl k (λq=>((W3 φ c.ψ A q:ℝ):ℂ))) x*α j x*conj (α k x))*((vA (-W3 φ c.ψ A x):ℝ):ℂ)).re;have iB:Integrable B (G3 fl):=B1.re;have eB:∫x,B x∂(G3 fl)=0:=by
  have h1:=integral_re B1;rw[B2]at h1;exact h1.trans (by simp)
 have key:∀x,Qf (M x) (λj=>α j x)*vA (-W3 φ c.ψ A x)<=Y1 x+∑j,∑k,Y2 j k x-B x/\0<=Y1 x+∑j,∑k,Y2 j k x-B x:=by
  intro x;by_cases hx:x∈⋃j,tsupport (α j)
  ·have hU:=hKU hx;have h1:B x=(‖∑j,K5 fl (W3 φ c.ψ A) j (α j) x‖^2+(1/2:ℝ)*∑j,∑k,‖G1 fl j (α k) x-G1 fl k (α j) x‖^2
    -∑j,∑k,‖G1 fl k (α j) x‖^2-Lv fl (W3 φ c.ψ A) x λj=>α j x)*vA (-W3 φ c.ψ A x):=by
    simp only[B,Lv];rw[jK,jL,iS]
   have h2:=aF _ _ _ _ A hA (vJ (c.ψ x)) (aE fl hC.sm c.sm A α x);have h3:=aC fl hC.sm c.sm A x λj=>α j x;have h4:=hC.le x hU λj=>α j x;have h5:=c.levi x hU λj=>α j x;have h6:=hC.nn x hU λj=>α j x;have h7:=c.nn x;have h8:0<=(2+2*A*c.ψ x)*Lv fl c.ψ x λj=>α j x:=by positivity
   have h9:0<=∑j,∑k,‖G1 fl k (α j) x‖^2:=by positivity
   have h10:0<=∑j,∑k,‖G1 fl j (α k) x-G1 fl k (α j) x‖^2:=by positivity
   have h11:(1+A)*‖∑j,G0 fl j (λq=>((c.ψ q:ℝ):ℂ)) x*α j x‖^2<=2*A*‖∑j,G0 fl j (λq=>((c.ψ q:ℝ):ℂ)) x*α j x‖^2:=by
    gcongr;linarith
   have h12:vA (-W1 φ c.ψ A x)=vA (c.ψ x)^2*vA (-W3 φ c.ψ A x):=by
    rw[←vK,←vG];congr 1;simp only[W1,W3];push_cast;ring
   have h13:Y1 x+∑j,∑k,Y2 j k x=((1+1/A)*(vA (c.ψ x)^2*‖Ts fl φ c.ψ A α x‖^2)+∑j,∑k,‖G1 fl j (α k) x-G1 fl k (α j) x‖^2)*vA (-W3 φ c.ψ A x):=by
    simp only[Y1,Y2,h12,←pP];ring
   have h14:Qf (M x) (λj=>α j x)*vA (-W3 φ c.ψ A x)<=Y1 x+∑j,∑k,Y2 j k x-B x:=by
    rw[h13,h1,←sub_mul];refine wS ?_ (vJ _).le;linarith
   exact⟨h14,yU (yS h6 (vJ _).le) h14⟩
  ·have h1:B x=0:=by simp[B,zD _ x hx,zDb x hx,zα' x hx]
   have h2:Qf (M x) (λj=>α j x)=0:=by simp[Qf,zα' x hx]
   rw[h1,h2,aG9,xF];exact⟨add_nonneg (n1 x) (n2' x),add_nonneg (n1 x) (n2' x)⟩
 have iY:Integrable (λx=>Y1 x+∑j,∑k,Y2 j k x) (G3 fl):=i1.add i2';have e2:∀u:G->ℂ,∀w:G->ℝ,∀x,lB (‖u x‖^2*vA (-w x))=‖u x‖ₑ^2*lB (vA (-w x)):=λu w x=>by rw[lO (by positivity),lR (wT _),ofReal_norm]
 calc
  _<=∫⁻x,lB (Y1 x+∑j,∑k,Y2 j k x-B x)∂(G3 fl):=
   xJ λx=>by
    rw[←ENNReal.ofReal_mul' (vJ _).le];exact lP (key x).1
  _=lB (∫x,(Y1 x+∑j,∑k,Y2 j k x-B x)∂(G3 fl)):=
   (aL1 (iY.sub iB) (oT λx=>(key x).2)).symm
  _=lB (∫x,(Y1 x+∑j,∑k,Y2 j k x)∂(G3 fl)):=by rw[aJ7 iY iB,eB,xF]
  _=∫⁻x,lB (Y1 x+∑j,∑k,Y2 j k x)∂(G3 fl):=aL1 iY (oT λx=>add_nonneg (n1 x) (n2' x))
  _=∫⁻x,(lB (Y1 x)+∑j,∑k,lB (Y2 j k x))∂(G3 fl):=by
   refine xE λx=>?_;rw[nP (n1 x) (n2' x),mL λj _=>
    pH λk _=>n2 j k x];congr 1;exact pF rfl λj _=>mL λk _=>n2 j k x
  _=_:=by
   have m2:∀j k,AEMeasurable (λx=>lB (Y2 j k x)) (G3 fl):=
    λj k=>(i2 j k).aestronglyMeasurable.aemeasurable.ennreal_ofReal;rw[aN2 i1.aestronglyMeasurable.aemeasurable.ennreal_ofReal,aN3 _ λj _=>Finset.aemeasurable_fun_sum _ λk _=>m2 j k];congr 1
   ·rw[P4,←aB9 _ _ lE];refine xE λx=>?_;simp only[Y1];rw[lO (by positivity),e2 (Ts fl φ c.ψ A α) (W1 φ c.ψ A)]
   ·refine pF rfl λj _=>?_;rw[aN3 _ λk _=>m2 j k];refine pF rfl λk _=>?_;exact xE λx=>
     e2 (λx=>G1 fl j (α k) x-G1 fl k (α j) x) (W3 φ c.ψ A) x
lemma aL{L R:ENNReal}{D:ℝ->ENNReal}(hD:∀s,D s≠⊤){e:ℕ->ENNReal}(he:Tendsto e atTop (𝓝 0)){u:ℕ->ENNReal}(hL:L<=liminf u atTop)(h:∀s,0< s->∀m,u m<=lB (1+s)*R+D s*e m):L<=R:=by
 have t1:Tendsto (λs:ℝ=>lB (1+s)) (𝓝[>]0) (𝓝 1):=by
  have h1:Continuous λs:ℝ=>lB (1+s):=oQ.comp (by fun_prop);have h2:=h1.tendsto 0;simp only[zV,mN]at h2;exact h2.mono_left nhdsWithin_le_nhds
 have t2:Tendsto (λs:ℝ=>lB (1+s)*R) (𝓝[>]0) (𝓝 (1*R)):=ENNReal.Tendsto.mul_const t1 (tW wL);rw[one_mul]at t2;refine ge_of_tendsto t2 (eventually_mem_nhdsWithin.mono λs hs=>?_);have t3:Tendsto (λm=>lB (1+s)*R+D s*e m) atTop (𝓝 (lB (1+s)*R+D s*0)):=aH0.add (ENNReal.Tendsto.const_mul he (tX (hD s)));rw[aA5,zV]at t3
 calc
  L<=liminf u atTop:=hL
  _<=liminf (λm=>lB (1+s)*R+D s*e m) atTop:=liminf_le_liminf (oT (h s hs))
  _=_:=t3.liminf_eq
lemma aM{w:G->ℝ}(hw:P3 fl w):AEMeasurable (λx=>lB (vA (-w x))) (G3 fl):=by
 have h1:ContinuousOn (λx=>lB (vA (-w x))) fl.U:=λx hx=>
  (oQ.continuousAt.comp (vI.continuousAt.comp (aD fl hw hx).neg)).continuousWithinAt;have h2:AEMeasurable (λx=>lB (vA (-w x))) ((G3 fl).restrict fl.U):=h1.aemeasurable fl.isOpen.measurableSet;rwa[Measure.restrict_eq_self_of_ae_mem (V9 fl)]at h2
lemma aN(u:G->ℂ){v:G->ℂ}(mv:Measurable v){w:G->ℝ}(hw:P3 fl w){s:ℝ}
 (hs:0< s):P4 fl u w<=lB (1+s)*P4 fl v w+lB (1+1/s)*P4 fl (λx=>u x-v x) w:=by
 have m1:AEMeasurable (λx=>lB (1+s)*(‖v x‖ₑ^2*lB (vA (-w x)))) (G3 fl):=((mv.enorm.pow_const 2).aemeasurable.mul (aM fl hw)).const_mul _;rw[P4,P4,P4,←aB9 _ _ lE,
  ←aB9 _ _ lE,←aN2 m1];refine xJ λx=>?_;have h:=X6 (v x) (u x-v x) hs;rw[add_sub_cancel]at h
 calc
  _<=(lB (1+s)*‖v x‖ₑ^2+lB (1+1/s)*
   ‖u x-v x‖ₑ^2)*lB (vA (-w x)):=by gcongr
  _=_:=by ring
lemma aO{g:G->ℝ}(hg:∀x∈fl.U,ContinuousAt g x){K:Set G}(hK:IsCompact K)(hKU:K⊆fl.U):∃C:ℝ,0<=C/\∀x∈K,g x<=C:=by
 obtain⟨C,hC⟩:=hK.exists_bound_of_continuousOn (λx hx=>(hg x (hKU hx)).continuousWithinAt);exact⟨max C 0,le_max_right _ _,λx hx=>(le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))⟩
lemma aP{D y:Fin n->ℂ}(z:ℂ)(e:ℝ):‖-(e:ℂ)*(z-∑j,D j*y j)‖^2<=2*e^2*(1+∑j,‖D j‖^2)*(‖z‖^2+∑j,‖y j‖^2):=by
 have h1:‖∑j,D j*y j‖^2<=(∑j,‖D j‖^2)*∑j,‖y j‖^2:=by
  calc
   _<=(∑j,‖D j‖*‖y j‖)^2:=by
    gcongr;refine(aC9 _ _).trans (yV ?_);exact pF rfl λj _=>zE _ _
   _<=_:=pI _ _ _
 have h2:‖z-∑j,D j*y j‖^2<=2*‖z‖^2+2*‖∑j,D j*y j‖^2:=by
  have h3:‖z-∑j,D j*y j‖^2<=(‖z‖+‖∑j,D j*y j‖)^2:=by gcongr;exact norm_sub_le _ _
  nlinarith[aA8 (‖z‖-‖∑j,D j*y j‖)]
 have h4:0<=∑j,‖D j‖^2:=by positivity
 have h5:0<=∑j,‖y j‖^2:=by positivity
 rw[zE,aL7,iF,mul_pow,uP,sq_abs];have h6:‖z-∑j,D j*y j‖^2<=2*(1+∑j,‖D j‖^2)*(‖z‖^2+∑j,‖y j‖^2):=by nlinarith[yS h4 (aA8 ‖z‖)]
 calc
  _<=e^2*(2*(1+∑j,‖D j‖^2)*(‖z‖^2+∑j,‖y j‖^2)):=by gcongr
  _=_:=by ring
lemma aQ(N:Fin n->Fin n->ℂ):Continuous λv:Fin n->ℂ=>Qf N v:=by
 unfold Qf;refine jI.comp (aE3 _ λj _=>
  aE3 _ λk _=>(wX.mul (continuous_apply j)).mul (iG.comp (continuous_apply k)))
lemma aR{M:G->Fin n->Fin n->ℂ}(hM:∀j k,Measurable λx=>M x j k){a:Fin n->G->ℂ}(ma:∀j,Measurable (a j)):Measurable λx=>lB (Qf (M x) λj=>a j x):=by
 unfold Qf;exact(jM.comp (pZ _ λj _=>
  pZ _ λk _=>((hM j k).mul (ma j)).mul (iG.measurable.comp (ma k)))).ennreal_ofReal
lemma aS{z:ℕ->ℂ}{b:ℂ}(h:Tendsto (λm=>‖z m-b‖ₑ^2) atTop (𝓝 0)):Tendsto z atTop (𝓝 b):=by
 rw[tendsto_iff_norm_sub_tendsto_zero];have h1:=(oF oG).comp h;have h2:=(uX.tendsto _).comp h1;simp only[oH,uY]at h2;refine h2.congr λm=>?_;simp[oI]
lemma aT{K:Set G}(c:P5 fl K){φ:G->ℝ}{M:G->Fin n->Fin n->ℂ}{A:ℝ}(hC:P8 fl φ M)(hA:1<=A){a:Fin n->G->ℂ}{d:G->ℂ}{f:Fin n->Fin n->G->ℂ}(ma:∀j,Measurable (a j))(md:Measurable d)(mf:∀j k,Measurable (f j k))(mT:Measurable (V8 fl φ c.ψ A a d))(h:V7 fl a d f):∫⁻x,lB (Qf (M x) λj=>a j x)*lB (vA (-W3 φ c.ψ A x))∂(G3 fl)<=lB (1+1/A)*P4 fl (V8 fl φ c.ψ A a d) (W1 φ c.ψ A)+∑j,∑k,P4 fl (f j k) (W3 φ c.ψ A):=by
 obtain⟨K',cK,hKU,z,app⟩:=h;have s3:=aA fl hC.sm c.sm A;have s2:=Z8 fl hC.sm c.sm A;have s1:=Z9 fl hC.sm c.sm A;have cW:∀{w:G->ℝ},P3 fl w->∀x∈fl.U,ContinuousAt (λx=>vA (-w x)) x:=
  λh x hx=>vI.continuousAt.comp (aD fl h hx).neg;obtain⟨C1,C10,hC1⟩:=aO fl (g:=λx=>2*vA (-c.ψ x)^2*
  (1+∑j,‖G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x‖^2)*vA (-W1 φ c.ψ A x)) (λx hx=>by
  have h1:ContinuousAt (λx=>
   ∑j,‖G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x‖^2) x:=tendsto_finsetSum _ λj _=>
   ((L4 fl (K3 fl j (W5 fl s2)) hx).norm.pow 2);exact((zH.mul ((cW c.sm x hx).pow 2)).mul (zH.add h1)).mul (cW s1 x hx)) cK hKU;obtain⟨C3,C30,hC3⟩:=aO fl (cW s3) cK hKU;have E1:∀(β:Fin n->G->ℂ)(ε:ENNReal),(∀j,Measurable (β j))->(∀x,x∉K'->∀j,x∉tsupport (β j))->Measurable (λx=>∑j,G0 fl j (β j) x)->(∀j,∫⁻x,‖β j x-a j x‖ₑ^2∂(G3 fl)<=ε)->(∫⁻x,‖∑j,G0 fl j (β j) x-d x‖ₑ^2∂(G3 fl)<=ε)->P4 fl (λx=>Ts fl φ c.ψ A β x-V8 fl φ c.ψ A a d x) (W1 φ c.ψ A)<=lB C1*((n+1)*ε):=by
  intro β ε mβ zβ mD h1 h2;have e1:∀x,Ts fl φ c.ψ A β x-V8 fl φ c.ψ A a d x=-((vA (-c.ψ x):ℝ):ℂ)*
   ((∑j,G0 fl j (β j) x-d x)-∑j,G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x*
     (β j x-a j x)):=by
   intro x;simp only[Ts,V8,K5,mul_sub,pC];ring
  have e2:∀x,‖Ts fl φ c.ψ A β x-V8 fl φ c.ψ A a d x‖ₑ^2*lB (vA (-W1 φ c.ψ A x))<=lB C1*(‖∑j,G0 fl j (β j) x-d x‖ₑ^2+∑j,‖β j x-a j x‖ₑ^2):=by
   intro x;by_cases hx:x∈K'
   ·have en:∀z:ℂ,‖z‖ₑ^2=lB (‖z‖^2):=λz=>by rw[←ofReal_norm,lR (wT _)]
    simp only[en];rw[←mL λj _=>by positivity,
     ←nP (by positivity) (by positivity),←lO (by positivity),
     ←lO C10];refine lP ?_;rw[e1]
    calc
     _<=(2*vA (-c.ψ x)^2*
      (1+∑j,‖G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x‖^2)*
      (‖∑j,G0 fl j (β j) x-d x‖^2+∑j,‖β j x-a j x‖^2))*vA (-W1 φ c.ψ A x):=by
      gcongr;exact aP _ _
     _=(2*vA (-c.ψ x)^2*
      (1+∑j,‖G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x‖^2)*vA (-W1 φ c.ψ A x))*
      (‖∑j,G0 fl j (β j) x-d x‖^2+∑j,‖β j x-a j x‖^2):=by ring
     _<=_:=by
      gcongr;exact hC1 x hx
   ·obtain⟨p1,p2,-⟩:=z x hx;have q1:∀j,β j x=0:=λj=>image_eq_zero_of_notMem_tsupport (zβ x hx j);have q2:∀j,G0 fl j (β j) x=0:=λj=>
     I9 fl (I3 j) (zβ x hx j);rw[e1];simp[p1,p2,q1,q2]
  calc
   _<=∫⁻x,lB C1*
    (‖∑j,G0 fl j (β j) x-d x‖ₑ^2+∑j,‖β j x-a j x‖ₑ^2)∂(G3 fl):=
    xJ e2
   _=lB C1*(∫⁻x,‖∑j,G0 fl j (β j) x-d x‖ₑ^2∂(G3 fl)+∑j,∫⁻x,‖β j x-a j x‖ₑ^2∂(G3 fl)):=by
    have m1:Measurable λx=>‖∑j,G0 fl j (β j) x-d x‖ₑ^2:=(mD.sub md).enorm.pow_const 2;have m2:∀j,Measurable λx=>‖β j x-a j x‖ₑ^2:=λj=>
     ((mβ j).sub (ma j)).enorm.pow_const 2;rw[aB9 _ _ lE,aF4 m1,lintegral_finsetSum _ λj _=>m2 j]
   _<=lB C1*(ε+∑_j:Fin n,ε):=by
    gcongr with j _;exact h1 j
   _=_:=by
    rw[oU,pM,Fintype.card_fin,yD];ring
 have E3:∀(u v:G->ℂ)(ε:ENNReal),(∀x,x∉K'->u x-v x=0)->∫⁻x,‖u x-v x‖ₑ^2∂(G3 fl)<=ε->P4 fl (λx=>u x-v x) (W3 φ c.ψ A)<=lB C3*ε:=by
  intro u v ε h0 h1
  calc
   _<=∫⁻x,lB C3*‖u x-v x‖ₑ^2∂(G3 fl):=by
    refine xJ λx=>?_;by_cases hx:x∈K'
    ·simp only[];rw[mul_comm];gcongr;exact hC3 x hx
    ·simp[h0 x hx]
   _=_:=aB9 _ _ lE
   _<=_:=by gcongr
 let e:ℕ->ENNReal:=λm=>2⁻¹^m;have he0:∀m,0<e m:=λm=>ENNReal.pow_pos (by simp) m;have hes:∑'m,e m≠⊤:=by
  simp only[e,lU];simp
 have he:Tendsto e atTop (𝓝 0):=oR hes;choose β b1 b2 b3 b4 b5 using λm=>app (e m) (he0 m);have mβ:∀m j,Measurable (β m j):=λm j=>
  (W0 fl (b1 m j).1 (b1 m j).2.2).measurable;have ae1:∀ᵐx∂(G3 fl),∀j,Tendsto (λm=>β m j x) atTop (𝓝 (a j x)):=by
  rw[ae_all_iff];intro j;have h1:∫⁻x,∑'m,‖β m j x-a j x‖ₑ^2∂(G3 fl)≠⊤:=by
   have m2:∀m,Measurable λx=>‖β m j x-a j x‖ₑ^2:=λm=>
    ((mβ m j).sub (ma j)).enorm.pow_const 2;rw[yW λm=>(m2 m).aemeasurable];exact aB6 hes (lS λm=>b3 m j)
  have h2:=ae_lt_top (rW
   λm=>((mβ m j).sub (ma j)).enorm.pow_const 2) h1;filter_upwards[h2]with x hx;exact aS (oR hx.ne)
 let u:ℕ->ENNReal:=λm=>∫⁻x,lB (Qf (M x) λj=>β m j x)*lB (vA (-W3 φ c.ψ A x))∂(G3 fl);let D:ℝ->ENNReal:=λs=>lB (1+1/A)*(lB (1+1/s)*
  (lB C1*(n+1)))+∑_j:Fin n,∑_k:Fin n,lB (1+1/s)*lB C3;refine aL (D:=D) (e:=e) (u:=u) (λs=>?_) he ?_ λs hs m=>?_
 ·refine nU.2 ⟨lL lE (lL lE (lL lE (by simp))),?_⟩;refine nW.2 λj _=>nW.2 λk _=>?_;exact lL lE lE
 ·calc
   _=∫⁻x,liminf (λm=>lB (Qf (M x) λj=>β m j x)*
    lB (vA (-W3 φ c.ψ A x))) atTop∂(G3 fl):=by
    refine aH2 ?_;filter_upwards[ae1]with x hx;have h1:Tendsto (λm=>Qf (M x) λj=>β m j x) atTop (𝓝 (Qf (M x) λj=>a j x)):=((aQ (M x)).tendsto _).comp (tendsto_pi_nhds.2 hx);exact(ENNReal.Tendsto.mul_const (oK h1) (tX lE)).liminf_eq.symm
   _<=_:=aN4 λm=>
    (aR hC.meas (mβ m)).aemeasurable.mul (aM fl s3)
 ·have t1:=aK fl c hC hA (β m) (b1 m);have t2:=aN fl (Ts fl φ c.ψ A (β m)) mT s1 hs;have t3:=E1 (β m) (e m) (mβ m) (b2 m) (pZ _ λj _=>W6 fl j (b1 m j).1) (b3 m) (b4 m);have t4:=λj k=>aN fl (λx=>G1 fl j (β m k) x-G1 fl k (β m j) x) (mf j k) s3 hs;have t5:=λj k=>E3 (λx=>G1 fl j (β m k) x-G1 fl k (β m j) x) (f j k) (e m)
   (λx hx=>by
     rw[(z x hx).2.2 j k,show G1 fl j (β m k) x=0 from
      I9 fl (I4 j) (b2 m x hx k),show G1 fl k (β m j) x=0 from
      I9 fl (I4 k) (b2 m x hx j)];simp) (b5 m j k)
  calc
   u m<=_:=t1
   _<=lB (1+1/A)*(lB (1+s)*P4 fl (V8 fl φ c.ψ A a d) (W1 φ c.ψ A)+lB (1+1/s)*(lB C1*((n+1)*e m)))+∑j,∑k,(lB (1+s)*P4 fl (f j k) (W3 φ c.ψ A)+lB (1+1/s)*(lB C3*e m)):=by
    gcongr with j _ k _
    ·exact t2.trans (by gcongr)
    ·exact(t4 j k).trans (by gcongr;exact t5 j k)
   _=_:=by
    simp only[D,pU,←pO,add_mul,mul_add,pP];simp only[oU,yD];ring
lemma aV{u:G->ℂ}{w:G->ℝ}(hw:P3 fl w)(h:P4 fl u w<⊤):V5 fl u:=by
 intro K hK hKU;obtain⟨C,C0,hC⟩:=aO fl (g:=λx=>vA (w x)) (λx hx=>
  vI.continuousAt.comp (aD fl hw hx)) hK hKU
 calc
  _<=∫⁻x in K,lB C*(‖u x‖ₑ^2*lB (vA (-w x)))
   ∂(G3 fl):=by
   refine xD hK.measurableSet λx hx=>?_;have h1:(1:ENNReal)<=lB C*lB (vA (-w x)):=by
    rw[←lO C0,←mN];refine lP ?_
    calc
     (1:ℝ)=vA (w x)*vA (-w x):=by rw[←vG];simp
     _<=_:=by gcongr;exact hC x hx
   calc
    _=1*‖u x‖ₑ^2:=(one_mul _).symm
    _<=(lB C*lB (vA (-w x)))*‖u x‖ₑ^2:=by gcongr
    _=_:=by ring
  _=lB C*∫⁻x in K,(‖u x‖ₑ^2*lB (vA (-w x)))∂(G3 fl):=aB9 _ _ lE
  _<=lB C*P4 fl u w:=by gcongr;exact aF6 _ _
  _<⊤:=lV mG h
lemma aW{g:G->ℂ}(hg:∀x∈fl.U,ContinuousAt g x):Measurable (fl.U.indicator g):=by
 refine W4 fl (λx hx=>?_) λx hx=>xL hx _;refine(hg x hx).congr ?_;filter_upwards[fl.isOpen.mem_nhds hx]with y hy;rw[xK hy]
lemma aX{w:G->ℝ}(hw:P3 fl w){η:G->ℂ}(hη:P2 fl η):P2 fl (λx=>conj (η x)*((vA (w x):ℝ):ℂ))/\∀j x,G1 fl j (λx=>conj (η x)*((vA (w x):ℝ):ℂ)) x=
 (conj (G0 fl j η x)+conj (η x)*G1 fl j (λq=>((w q:ℝ):ℂ)) x)*((vA (w x):ℝ):ℂ):=by
 have s1:G2 fl ∞ λx=>conj (η x):=λx hx=>
  iM.contDiff.contDiffAt.comp _ (hη.1 x hx);have s0:∀x∈fl.U,ContDiffAt ℝ ∞ (w∘(F7 fl x).symm) (fl.g x):=λx hx=>
  iV.contDiff.contDiffAt.comp _ (hw x hx);have s2:G2 fl ∞ λx=>((vA (w x):ℝ):ℂ):=λx hx=>
  iO.contDiff.contDiffAt.comp _ (vD.contDiffAt.comp _ (s0 x hx));have t1:tsupport (λx=>conj (η x)*((vA (w x):ℝ):ℂ))⊆tsupport η:=by
  refine aE6 λx hx h=>hx ?_;simp[h]
 refine⟨⟨λx hx=>(s1 x hx).mul (s2 x hx),hη.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) t1,t1.trans hη.2.2⟩,λj x=>?_⟩;rw[X4 fl j s1 s2];by_cases hx:x∈fl.U
 ·have e1:G1 fl j (λx=>conj (η x)) x=conj (G0 fl j η x):=by
   rw[K7 fl j _ hx,K6 fl j _ hx];exact C6 j ((hη.1 x hx).differentiableAt (by simp))
  have e2:G1 fl j (λx=>((vA (w x):ℝ):ℂ)) x=G1 fl j (λq=>((w q:ℝ):ℂ)) x*((vA (w x):ℝ):ℂ):=by
   rw[K7 fl j _ hx,K7 fl j _ hx];have h:=(F0 j ((s0 x hx).differentiableAt (by simp)) (vL ((w∘(F7 fl x).symm) (fl.g x)))).1;simp only[qI,I6 fl hx]at h;exact h
  rw[e1,e2];ring
 ·have h:∀u,G1 fl j u x=0:=λu=>xL hx _;have h':∀u,G0 fl j u x=0:=λu=>xL hx _;simp[h,h']
noncomputable def aY(φ ψ:G->ℝ)(A:ℝ)(α:Fin n->G->ℂ)(w:G->ℂ)(x:G):ℂ:=fl.U.indicator (λx=>-((vA (ψ x):ℝ):ℂ)) x*w x+∑j,G0 fl j (λq=>((W2 φ ψ A q:ℝ):ℂ)) x*α j x
lemma aZ{K:Set G}(c:P5 fl K){φ:G->ℝ}(hφ:P3 fl φ){A:ℝ}{α:Fin n->G->ℂ}{w:G->ℂ}(mα:∀j,Measurable (α j))(mw:Measurable w)(lα:∀j,P4 fl (α j) (W2 φ c.ψ A)<⊤)(lw:P4 fl w (W1 φ c.ψ A)<⊤)(hT:P6 fl φ c.ψ A α w)(hS:P7 fl α):V6 fl α (aY fl φ c.ψ A α w) (λ_ _ _=>0):=by
 have s2:=Z8 fl hφ c.sm A;have s1:=Z9 fl hφ c.sm A;have cE:∀x∈fl.U,ContinuousAt (λx=>-((vA (c.ψ x):ℝ):ℂ)) x:=λx hx=>
  (iW.continuousAt.comp (vI.continuousAt.comp (aD fl c.sm hx))).neg;have cE':∀x∈fl.U,ContinuousAt (fl.U.indicator (λx=>-((vA (c.ψ x):ℝ):ℂ))) x:=λx hx=>by
  refine(cE x hx).congr ?_;filter_upwards[fl.isOpen.mem_nhds hx]with y hy;rw[xK hy]
 have mE:=aW fl cE;have mD:=λj=>W6 fl j s2;have cD:∀j,∀x∈fl.U,ContinuousAt (G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ))) x:=
  λj x hx=>L4 fl (K3 fl j (W5 fl s2)) hx;have Lα:=λj=>aV fl s2 (lα j);have Lw:=aV fl s1 lw;have L1:=X5 fl cE' Lw;have L2:=λj=>X5 fl (cD j) (Lα j);refine⟨mα,(mE.mul mw).add (pZ _ λj _=>(mD j).mul (mα j)),
  λ_ _=>yX,Lα,X7 fl (mE.mul mw) L1 (X8 fl _ (λj=>(mD j).mul (mα j)) L2),λ_ _ K _ _=>by simp,?_,?_⟩
 ·intro η hη;have cη:=W0 fl hη.1 hη.2.2;obtain⟨θ1,θ2⟩:=aX fl s2 hη;have h:=congrArg conj (hT _ θ1);rw[map_sum]at h;have i1:∀j,Integrable (λx=>α j x*G0 fl j η x) (G3 fl):=λj=>
   X0 fl (mα j) (Lα j) (W8 fl j hη).1 (W8 fl j hη).2.1 (W8 fl j hη).2.2;have i2:∀j,Integrable (λx=>(G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x*α j x)*η x) (G3 fl):=λj=>
   X0 fl ((mD j).mul (mα j)) (L2 j) cη hη.2.1 hη.2.2;have i3:Integrable (λx=>(fl.U.indicator (λx=>-((vA (c.ψ x):ℝ):ℂ)) x*w x)*η x) (G3 fl):=X0 fl (mE.mul mw) L1 cη hη.2.1 hη.2.2;have ee:∀t:ℝ,((vA t:ℝ):ℂ)*((vA (-t):ℝ):ℂ)=1:=λt=>by rw[←jJ,←vG];simp
  have e1:∀j,conj (∫x,G1 fl j (λx=>conj (η x)*
   ((vA (W2 φ c.ψ A x):ℝ):ℂ)) x*conj (α j x)*
     ((vA (-W2 φ c.ψ A x):ℝ):ℂ)∂(G3 fl))=
   ∫x,α j x*G0 fl j η x∂(G3 fl)+∫x,(G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x*α j x)*η x∂(G3 fl):=by
   intro j;rw[←aN5,←aJ8 (i1 j) (i2 j)];refine aC1 (oT λx=>?_);simp only[θ2,Z6 fl j s2,map_mul,map_add,iR,iN];linear_combination ((G0 fl j η x+η x*G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x)*α j x)*ee (W2 φ c.ψ A x)
  have e2:conj (∫x,conj (η x)*((vA (W2 φ c.ψ A x):ℝ):ℂ)*conj (w x)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)∂(G3 fl))=
   -∫x,(fl.U.indicator (λx=>-((vA (c.ψ x):ℝ):ℂ)) x*w x)*η x∂(G3 fl):=by
   rw[←aN5,←aL4];refine aC1 ?_;filter_upwards[V9 fl]with x hx;rw[xK hx];simp only[map_mul,iR,iN];have e3:((vA (W2 φ c.ψ A x):ℝ):ℂ)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)=((vA (c.ψ x):ℝ):ℂ):=by
    rw[←jJ,←vG];congr 2;simp only[W1,W2];ring
   linear_combination (η x*w x)*e3
  have e4:∫x,aY fl φ c.ψ A α w x*η x∂(G3 fl)=∫x,(fl.U.indicator (λx=>-((vA (c.ψ x):ℝ):ℂ)) x*w x)*η x∂(G3 fl)+∑j,∫x,(G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x*α j x)*η x∂(G3 fl):=by
   rw[←aL0 _ λj _=>i2 j,
    ←aJ8 i3 (aK9 _ λj _=>i2 j)];refine aC1 (oT λx=>?_);simp only[aY,add_mul,pP]
  rw[e2]at h;simp only[e1,pU]at h;rw[e4];linear_combination h
 ·intro η hη j k;rw[hS η hη j k];simp
lemma bA{K:Set G}(c:P5 fl K)(ν:ℕ):Measurable (λq=>((c.χ ν q:ℝ):ℂ))/\∀x,x∉tsupport (c.χ ν)->x∉tsupport (λq=>((c.χ ν q:ℝ):ℂ)):=by
 have h1:tsupport (λq=>((c.χ ν q:ℝ):ℂ))⊆tsupport (c.χ ν):=by
  refine aE6 λx hx h=>hx ?_;simp[h]
 exact⟨(W0 fl (c.χsm ν) (h1.trans (c.χU ν))).measurable,λx hx h=>hx (h1 h)⟩
lemma bB{u:ℕ->G->ℂ}{v:G->ℂ}{w:G->ℝ}(hw:P3 fl w)(mu:∀m,Measurable (u m))(B:G->ENNReal)(hB:∫⁻x,B x∂(G3 fl)≠⊤)(h1:∀m,∀x∈fl.U,‖u m x‖ₑ^2*lB (vA (-w x))<=B x)(h2:∀x∈fl.U,∀ᶠm in atTop,u m x=v x):Tendsto (λm=>P4 fl (u m) w) atTop (𝓝 (P4 fl v w)):=by
 refine aN6 B (λm=>((mu m).enorm.pow_const 2).aemeasurable.mul (aM fl hw)) (λm=>?_) hB ?_
 ·filter_upwards[V9 fl]with x hx using h1 m x hx
 ·filter_upwards[V9 fl]with x hx;refine aH0.congr' ?_;filter_upwards[h2 x hx]with m hm;rw[hm]
lemma bD(z:ℂ)(r:ℝ):‖z‖ₑ^2*lB (vA r)=lB (‖z‖^2*vA r):=by rw[lO (by positivity),lR (wT _),ofReal_norm]
lemma bE(D y:Fin n->ℂ)(w:ℂ)(t e E:ℝ)(t0:0<=t)(t1:t<=1)
 (hD:∑j,‖D j‖^2<=E):‖(t:ℂ)*w-(e:ℂ)*∑j,D j*y j‖^2<=2*‖w‖^2+2*(e^2*E*∑j,‖y j‖^2):=by
 have h1:‖∑j,D j*y j‖^2<=E*∑j,‖y j‖^2:=by
  calc
   _<=(∑j,‖D j‖*‖y j‖)^2:=by
    gcongr;refine(aC9 _ _).trans (yV ?_);exact pF rfl λj _=>zE _ _
   _<=(∑j,‖D j‖^2)*∑j,‖y j‖^2:=pI _ _ _
   _<=_:=by gcongr
 have h2:‖(t:ℂ)*w‖^2<=‖w‖^2:=by
  rw[zE,iF,uZ t0];gcongr;exact aF5 (wT _) t1
 have h3:‖(e:ℂ)*∑j,D j*y j‖^2<=e^2*E*∑j,‖y j‖^2:=by
  rw[zE,mul_pow,iF,uP,sq_abs,mul_assoc];gcongr
 have h4:‖(t:ℂ)*w-(e:ℂ)*∑j,D j*y j‖^2<=(‖(t:ℂ)*w‖+‖(e:ℂ)*∑j,D j*y j‖)^2:=by gcongr;exact norm_sub_le _ _
 nlinarith[aA8 (‖(t:ℂ)*w‖-‖(e:ℂ)*∑j,D j*y j‖)]
lemma bF(p q y z t:ℂ)(E:ℝ)(hp:‖p‖^2<=E)(hq:‖q‖^2<=E):‖t*0+(p*y+-1*(q*z))‖^2<=E*(2*(‖y‖^2+‖z‖^2)):=by
 have e:t*0+(p*y+-1*(q*z))=p*y-q*z:=by ring
 rw[e];have h4:‖p*y-q*z‖^2<=(‖p*y‖+‖q*z‖)^2:=by gcongr;exact norm_sub_le _ _
 have h5:‖p*y‖^2<=E*‖y‖^2:=by rw[zE,mul_pow];gcongr
 have h6:‖q*z‖^2<=E*‖z‖^2:=by rw[zE,mul_pow];gcongr
 nlinarith[aA8 (‖p*y‖-‖q*z‖)]
theorem bG:P9 fl:=by
 intro K c φ M A hC hA α w mα mw lα lw hT hS;have s3:=aA fl hC.sm c.sm A;have s2:=Z8 fl hC.sm c.sm A;have s1:=Z9 fl hC.sm c.sm A;have h0:=aZ fl c hC.sm mα mw lα lw hT hS;let X:ℕ->G->ℂ:=λν q=>((c.χ ν q:ℝ):ℂ);let a:ℕ->Fin n->G->ℂ:=λν j x=>X ν x*α j x;let d:ℕ->G->ℂ:=λν x=>X ν x*aY fl φ c.ψ A α w x+∑j,G0 fl j (X ν) x*α j x;let f:ℕ->Fin n->Fin n->G->ℂ:=λν j k x=>
  X ν x*0+(G1 fl j (X ν) x*α k x+-1*(G1 fl k (X ν) x*α j x));have H:∀ν,V6 fl (a ν) (d ν) (f ν):=λν=>
  X9 fl h0 (c.χsm ν) (bA fl c ν).1;have z:∀ν y,y∉tsupport (c.χ ν)->(∀j,a ν j y=0)/\d ν y=0/\∀j k,f ν j k y=0:=by
  intro ν y hy;have hy':=(bA fl c ν).2 y hy;have q1:X ν y=0:=image_eq_zero_of_notMem_tsupport hy';have q2:∀j,G0 fl j (X ν) y=0:=λj=>I9 fl (I3 j) hy';have q3:∀j,G1 fl j (X ν) y=0:=λj=>I9 fl (I4 j) hy';simp[a,d,f,q1,q2,q3]
 have ap:=λν=>aJ fl (H ν) (c.χc ν).isCompact (c.χU ν) (z ν);have mT:∀ν,Measurable (V8 fl φ c.ψ A (a ν) (d ν)):=by
  intro ν;have cE:∀x∈fl.U,ContinuousAt (λx=>-((vA (-c.ψ x):ℝ):ℂ)) x:=λx hx=>
   (iW.continuousAt.comp (vI.continuousAt.comp (aD fl c.sm hx).neg)).neg;have e1:V8 fl φ c.ψ A (a ν) (d ν)=λx=>
   fl.U.indicator (λx=>-((vA (-c.ψ x):ℝ):ℂ)) x*(d ν x-∑j,G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x*a ν j x):=by
   funext x;by_cases hx:x∈fl.U
   ·rw[xK hx,V8]
   ·obtain⟨p1,p2,-⟩:=z ν x λh=>hx (c.χU ν h);rw[V8];simp[p1,p2]
  rw[e1];exact(aW fl cE).mul ((H ν).md.sub (pZ _ λj _=>(W6 fl j s2).mul ((H ν).ma j)))
 have I:=λν=>aT fl c hC hA (H ν).ma (H ν).md (H ν).mf (mT ν) (ap ν);have T:∀ν,∀x∈fl.U,V8 fl φ c.ψ A (a ν) (d ν) x=((c.χ ν x:ℝ):ℂ)*w x-((vA (-c.ψ x):ℝ):ℂ)*∑j,G0 fl j (X ν) x*α j x:=by
  intro ν x hx;have ee:((vA (-c.ψ x):ℝ):ℂ)*((vA (c.ψ x):ℝ):ℂ)=1:=by rw[←jJ,←vG];simp
  have e2:∑j,G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x*a ν j x=X ν x*∑j,G0 fl j (λq=>((W2 φ c.ψ A q:ℝ):ℂ)) x*α j x:=by
   rw[pO];exact pF rfl λj _=>by simp only[a];ring
  rw[V8,e2];simp only[d,aY];rw[xK hx];linear_combination (X ν x*w x)*ee
 have nD:∀ν j x,‖G0 fl j (X ν) x‖=‖G1 fl j (X ν) x‖:=λν j x=>by
  rw[show G1 fl j (X ν) x=conj (G0 fl j (X ν) x) from Z6 fl j (c.χsm ν) x,Complex.norm_conj]
 have ev:∀x∈fl.U,∀ᶠν in atTop,X ν x=1/\(∀j,G0 fl j (X ν) x=0)/\∀j,G1 fl j (X ν) x=0:=by
  intro x hx;filter_upwards[c.χe x hx]with ν hν;have h1:(X ν∘(F7 fl x).symm)=ᶠ[𝓝 (fl.g x)]λ_=>(1:ℂ):=by
   filter_upwards[(I7 fl hx).eventually hν]with q hq;simp[X,hq]
  have h2:∀j,G0 fl j (X ν) x=0:=λj=>by
   rw[K6 fl j _ hx,D0 j h1,WD];simp
  refine⟨by simp[X,hν.self_of_nhds],h2,λj=>?_⟩;rw[←norm_eq_zero,←nD,h2,zU]
 have g2:∀j,AEMeasurable (λx=>‖α j x‖ₑ^2*lB (vA (-W2 φ c.ψ A x))) (G3 fl):=λj=>
  ((mα j).enorm.pow_const 2).aemeasurable.mul (aM fl s2);have t2:(2:ENNReal)=lB 2:=by simp
 have L1:Tendsto (λν=>P4 fl (V8 fl φ c.ψ A (a ν) (d ν)) (W1 φ c.ψ A)) atTop (𝓝 (P4 fl w (W1 φ c.ψ A))):=by
  refine bB fl s1 mT (λx=>2*(‖w x‖ₑ^2*lB (vA (-W1 φ c.ψ A x)))+2*∑j,‖α j x‖ₑ^2*lB (vA (-W2 φ c.ψ A x))) ?_ (λν x hx=>?_)
   λx hx=>?_
  ·have m1:AEMeasurable (λx=>2*(‖w x‖ₑ^2*lB (vA (-W1 φ c.ψ A x)))) (G3 fl):=((mw.enorm.pow_const 2).aemeasurable.mul (aM fl s1)).const_mul _;rw[aN2 m1,aB9 _ _ (by simp),aB9 _ _ (by simp),aN3 _ λj _=>g2 j];refine nU.2 ⟨lL (by simp) lw.ne,lL (by simp) (nW.2 λj _=>(lα j).ne)⟩
  ·simp only[bD];rw[←mL λj _=>by positivity,t2,
    ←lO (by norm_num),←lO (by norm_num),
    ←nP (by positivity) (by positivity)];refine lP ?_;have h1:=bE (λj=>G0 fl j (X ν) x) (λj=>α j x) (w x) (c.χ ν x) (vA (-c.ψ x)) (vA (c.ψ x)) (c.χ0 ν x) (c.χ1 ν x) (by simp only[nD];exact c.χd ν x);have h2:vA (-c.ψ x)^2*vA (c.ψ x)*vA (-W1 φ c.ψ A x)=vA (-W2 φ c.ψ A x):=by
    rw[←vK,←vG,←vG];congr 1;simp only[W1,W2];push_cast;ring
   rw[T ν x hx,←pP]
   calc
    _<=(2*‖w x‖^2+2*(vA (-c.ψ x)^2*vA (c.ψ x)*
     ∑j,‖α j x‖^2))*vA (-W1 φ c.ψ A x):=by gcongr
    _=2*(‖w x‖^2*vA (-W1 φ c.ψ A x))+2*((∑j,‖α j x‖^2)*(vA (-c.ψ x)^2*vA (c.ψ x)*vA (-W1 φ c.ψ A x))):=by ring
    _=_:=by rw[h2]
  ·filter_upwards[ev x hx]with ν hν;have h3:((c.χ ν x:ℝ):ℂ)=1:=hν.1;rw[T ν x hx,h3];simp[hν.2.1]
 have L2:∀j k,Tendsto (λν=>P4 fl (f ν j k) (W3 φ c.ψ A)) atTop (𝓝 0):=by
  intro j k;have h:=bB fl (v:=λ_=>0) s3 (λν=>(H ν).mf j k) (λx=>
   2*(‖α k x‖ₑ^2*lB (vA (-W2 φ c.ψ A x))+‖α j x‖ₑ^2*lB (vA (-W2 φ c.ψ A x)))) ?_ (λν x hx=>?_)
   λx hx=>?_
  ·simpa[P4]using h
  ·rw[aB9 _ _ (by simp),aN2 (g2 k)];exact lL (by simp) (nU.2 ⟨(lα k).ne,(lα j).ne⟩)
  ·simp only[bD];rw[t2,←nP (by positivity) (by positivity),
    ←lO (by norm_num)];refine lP ?_;have b0:∀i,‖G1 fl i (X ν) x‖^2<=vA (c.ψ x):=λi=>
    (oV (f:=λi=>‖G1 fl i (X ν) x‖^2) (λi _=>by positivity) (oX i)).trans (c.χd ν x);have h1:=bF (G1 fl j (X ν) x) (G1 fl k (X ν) x) (α k x) (α j x) (X ν x) _ (b0 j) (b0 k);have h2:vA (c.ψ x)*vA (-W3 φ c.ψ A x)=vA (-W2 φ c.ψ A x):=by
    rw[←vG];congr 1;simp only[W3,W2];ring
   calc
    _<=(vA (c.ψ x)*(2*(‖α k x‖^2+‖α j x‖^2)))*
     vA (-W3 φ c.ψ A x):=by gcongr
    _=(2*(‖α k x‖^2+‖α j x‖^2))*(vA (c.ψ x)*vA (-W3 φ c.ψ A x)):=by ring
    _=_:=by rw[h2];ring
  ·filter_upwards[ev x hx]with ν hν;simp[f,hν.2.2]
 have R:Tendsto (λν=>lB (1+1/A)*P4 fl (V8 fl φ c.ψ A (a ν) (d ν)) (W1 φ c.ψ A)+∑j,∑k,P4 fl (f ν j k) (W3 φ c.ψ A)) atTop (𝓝 (lB (1+1/A)*P4 fl w (W1 φ c.ψ A)+∑_j:Fin n,∑_k:Fin n,0)):=
  (ENNReal.Tendsto.const_mul L1 (tX lE)).add (tendsto_finsetSum _ λj _=>tendsto_finsetSum _ λk _=>L2 j k);simp only[pE,zV]at R
 calc
  _=∫⁻x,liminf (λν=>lB (Qf (M x) λj=>a ν j x)*
   lB (vA (-W3 φ c.ψ A x))) atTop∂(G3 fl):=by
   refine aH2 ?_;filter_upwards[V9 fl]with x hx;have h1:Tendsto (λν=>lB (Qf (M x) λj=>a ν j x)*lB (vA (-W3 φ c.ψ A x))) atTop
    (𝓝 (lB (Qf (M x) λj=>α j x)*lB (vA (-W3 φ c.ψ A x)))):=by
    refine aH0.congr' ?_;filter_upwards[ev x hx]with ν hν;simp only[a,hν.1,one_mul]
   exact h1.liminf_eq.symm
  _<=liminf (λν=>∫⁻x,lB (Qf (M x) λj=>a ν j x)*lB (vA (-W3 φ c.ψ A x))∂(G3 fl)) atTop:=aN4 λν=>
   (aR hC.meas (H ν).ma).aemeasurable.mul (aM fl s3)
  _<=liminf (λν=>lB (1+1/A)*P4 fl (V8 fl φ c.ψ A (a ν) (d ν)) (W1 φ c.ψ A)+∑j,∑k,P4 fl (f ν j k) (W3 φ c.ψ A)) atTop:=liminf_le_liminf (oT I)
  _=_:=R.liminf_eq
end
section
open scoped InnerProductSpace
variable {n:ℕ}
lemma bH{x:ℕ->ℂ}(h:∑'i,‖x i‖ₑ^2≠⊤):Summable (λi=>‖x i‖^2)/\(∑'i,‖x i‖ₑ^2).toReal=∑'i,‖x i‖^2:=by
 have e:∀i,(‖x i‖ₑ^2).toReal=‖x i‖^2:=λi=>by simp[oI]
 have h1:=mU h;have h2:=nQ λi=>mR h i;simp only[e]at h1 h2;exact⟨h1,h2⟩
lemma bJ{x:ℕ->ℂ}(h:∑'i,‖x i‖ₑ^2≠⊤):Memℓp x 2:=by
 refine aM7 ?_;simpa using(bH h).1
lemma bL(f:lp (λ_:ℕ=>ℂ) 2):‖f‖^2=∑'i,‖f i‖^2:=by
 have h:=lp.norm_rpow_eq_tsum (p:=2) (by norm_num) f;simpa using h
lemma bM(u:ℕ->V n->ℂ)(Ω:Set (V n))(hΩ:IsOpen Ω)(p:V n)(hp:p∈Ω)(hu:∀i,DifferentiableOn ℂ (u i) Ω)(C:ℝ≥0)(hC:∀q∈Ω,∑'i,‖u i q‖ₑ^2<=C):∃(r:ℝ)(Φ:V n->lp (λ_:ℕ=>ℂ) 2),0< r/\ContDiff ℝ ∞ Φ/\∀q∈sR p r,q∈Ω/\∀i,Φ q i=u i q:=by
 obtain⟨S,hS,hSΩ⟩:=sS.mem_iff.1 (hΩ.mem_nhds hp);let r:ℝ:=S/3;have hr:0< r:=by positivity
 let b:ContDiffBump p:=⟨2*r,S,by positivity,by simp only[r];linarith⟩;let f:ℕ->V n->ℂ:=λi q=>((b q:ℝ):ℂ)*u i q;have b0:∀q,q∉Ω->b q=0:=λq hq=>b.zero_of_le_dist (by
  by_contra h;exact hq (hSΩ (sZ.2 (not_le.1 h).le)));have fc:∀i,Continuous (f i):=by
  intro i;rw[aH7];intro q;by_cases hq:q∈Ω
  ·exact(iW.continuousAt.comp b.continuous.continuousAt).mul ((hu i).differentiableAt (hΩ.mem_nhds hq)).continuousAt
  ·have h1:q∈(sQ p S)ᶜ:=λh=>hq (hSΩ h);refine(zH (y:=(0:ℂ))).congr ?_;filter_upwards[tC.isOpen_compl.mem_nhds h1]with y hy;have h2:b y=0:=b.zero_of_le_dist (by
    by_contra h;exact hy (sZ.2 (not_le.1 h).le));simp[f,h2]
 have fs:∀q,∑'i,‖f i q‖ₑ^2<=C:=by
  intro q;by_cases hq:q∈Ω
  ·refine yU (lS λi=>?_) (hC q hq);have h1:‖f i q‖<=‖u i q‖:=by
    simp only[f];rw[zE,iF,uZ b.nonneg];exact aF5 (wT _) b.le_one
   have h2:‖f i q‖ₑ<=‖u i q‖ₑ:=by
    rw[←ofReal_norm,←ofReal_norm];exact lP h1
   gcongr
  ·simp[f,b0 q hq]
 have fs':∀q,∑'i,‖f i q‖ₑ^2≠⊤:=λq=>
  aB6 lM (fs q);let F:V n->lp (λ_:ℕ=>ℂ) 2:=λq=>⟨λi=>f i q,bJ (fs' q)⟩;have FC:∀q,‖F q‖<=uT C:=by
  intro q;refine vF ?_;rw[bL];have h1:=(bH (fs' q)).2;have h2:(∑'i,‖f i q‖ₑ^2).toReal<=C:=ENNReal.toReal_le_coe_of_le_coe (fs q);rw[h1]at h2;exact h2
 have Fm:StronglyMeasurable F:=by
  refine stronglyMeasurable_of_tendsto (f:=λN q=>∑i∈pK N,lp.single (E:=λ_:ℕ=>ℂ) 2 i (f i q)) atTop (λN=>?_) ?_
  ·refine Continuous.stronglyMeasurable (aE3 _ λi _=>?_);exact(lp.isometry_single (E:=λ_:ℕ=>ℂ) (p:=2) i).continuous.comp (fc i)
  ·rw[tendsto_pi_nhds];intro q;exact(lp.hasSum_single (by norm_num) (F q)).tendsto_sum_nat
 have Fl:LocallyIntegrable F volume:=by
  intro q;exact⟨sR q 1,sW q one_pos,Measure.integrableOn_of_bounded aI3.ne Fm.aestronglyMeasurable (oT FC)⟩
 obtain⟨ρ,ρ1,ρ2,-,ρ4,ρ5,ρ6⟩:=N1 n r hr;let L:=kM ℝ ℝ (E:=lp (λ_:ℕ=>ℂ) 2);refine⟨r,MeasureTheory.convolution ρ F L volume,hr,ρ2.contDiff_convolution_left L ρ1 Fl,λq hq=>?_⟩;have hqS:sR q r⊆sQ p (2*r):=by
  intro y hy;rw[sZ];have h1:=aH6 y q p;have h2:=tA.1 hy;have h3:=tA.1 hq;linarith
 have hS2:sQ p (2*r)⊆Ω:=(tB (by simp only[r];linarith)).trans hSΩ;have hqΩ:q∈Ω:=hS2 (hqS (sU hr));refine⟨hqΩ,λi=>?_⟩;have h1:Integrable (λt=>L (ρ t) (F (q-t))) volume:=ρ2.convolutionExists_left L ρ1.continuous Fl q;have h2:=(lp.evalCLM ℝ (λ_:ℕ=>ℂ) 2 i).integral_comp_comm h1;have h3:M1 (λy=>(ρ y:ℂ)) (f i) q=f i q:=by
  refine N3 _ (iW.comp ρ1.continuous) (ρ2.comp_left (g:=λt:ℝ=>(t:ℂ)) (by simp)) ?_ (λc y hc=>by simp[ρ6 c y hc]) r (λy hy=>ρ5 y λh=>hy (by simp[h])) (f i) (fc i) q ?_
  ·show∫y,((ρ y:ℝ):ℂ)=1;rw[integral_complex_ofReal,ρ4];simp
  ·refine((hu i).mono (hqS.trans hS2)).congr λy hy=>?_;have h4:b y=1:=b.one_of_mem_closedBall (hqS hy);simp[f,h4]
 have h5:f i q=u i q:=by
  have h4:b q=1:=b.one_of_mem_closedBall (hqS (sU hr));simp[f,h4]
 rw[←h5,←h3]
 calc
  _=lp.evalCLM ℝ (λ_:ℕ=>ℂ) 2 i (∫t,L (ρ t) (F (q-t))):=rfl
  _=_:=h2.symm
  _=_:=by
   rw[M1];refine aC1 (oT λt=>?_);show(ρ t•F (q-t):lp (λ_:ℕ=>ℂ) 2) i=_;rw[lp.coeFn_smul,uB,iK]
def bN{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H](Y:V n->H)(p:V n):Prop:=DifferentiableAt ℝ Y p/\∀j:Fin n,fderiv ℝ Y p (tY j iI)=iI•fderiv ℝ Y p (tY j 1)
lemma bO{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H]{Y Z:V n->H}{p:V n}(hY:bN Y p)(hZ:bN Z p)(j:Fin n):WD j (λq=>⟪Y q,Z q⟫_ℂ) p=⟪Y p,fderiv ℝ Z p (tY j 1)⟫_ℂ/\v5 j (λq=>⟪Y q,Z q⟫_ℂ) p=⟪fderiv ℝ Y p (tY j 1),Z p⟫_ℂ:=by
 have h:=fderiv_inner_apply ℂ hY.1 hZ.1;rw[WD,v5,h,h,hY.2,hZ.2,aA3,aA4,Complex.conj_I];constructor
 ·linear_combination (-(⟪Y p,fderiv ℝ Z p (tY j 1)⟫_ℂ)+⟪fderiv ℝ Y p (tY j 1),Z p⟫_ℂ)/2*jD
 ·linear_combination ((⟪Y p,fderiv ℝ Z p (tY j 1)⟫_ℂ)-⟪fderiv ℝ Y p (tY j 1),Z p⟫_ℂ)/2*jD
lemma bP{Φ:V n->lp (λ_:ℕ=>ℂ) 2}{p:V n}(h:DifferentiableAt ℝ Φ p)(v:V n)(i:ℕ):(fderiv ℝ Φ p v) i=fderiv ℝ (λq=>Φ q i) p v:=by
 have h1:=((lp.evalCLM ℝ (λ_:ℕ=>ℂ) 2 i).hasFDerivAt.comp p h.hasFDerivAt).fderiv;have h2:(⇑(lp.evalCLM ℝ (λ_:ℕ=>ℂ) 2 i)∘Φ)=λq=>Φ q i:=rfl;rw[h2]at h1;rw[h1];rfl
lemma bQ(u:ℕ->V n->ℂ)(Ω:Set (V n))(hΩ:IsOpen Ω)(p:V n)(hp:p∈Ω)(hu:∀i,DifferentiableOn ℂ (u i) Ω)(C:ℝ≥0)(hC:∀q∈Ω,∑'i,‖u i q‖ₑ^2<=C):∃(Φ:V n->lp (λ_:ℕ=>ℂ) 2)(D:Fin n->V n->lp (λ_:ℕ=>ℂ) 2),ContDiff ℝ ∞ Φ/\(∀j,ContDiff ℝ ∞ (D j))/\∀ᶠq in 𝓝 p,(∀i,Φ q i=u i q)/\(∀j i,D j q i=WD j (u i) q)/\bN Φ q/\(∀j,bN (D j) q)/\∀j,fderiv ℝ Φ q (tY j 1)=D j q:=by
 obtain⟨r,Φ,hr,hΦ,h⟩:=bM u Ω hΩ p hp hu C hC;have cd:∀v,ContDiff ℝ ∞ λq=>fderiv ℝ Φ q v:=λv=>
  (hΦ.fderiv_right (by simp)).clm_apply aL6;have dΦ:∀q,DifferentiableAt ℝ Φ q:=λq=>hΦ.differentiable (by simp) q;have key:∀q∈sR p r,∀(v:V n)i,(fderiv ℝ Φ q v) i=fderiv ℝ (u i) q v:=by
  intro q hq v i;rw[bP (dΦ q)];congr 1;refine Filter.EventuallyEq.fderiv_eq ?_;filter_upwards[sT.mem_nhds hq]with y hy;exact(h y hy).2 i
 have cl:∀q∈sR p r,∀i(v:V n),fderiv ℝ (u i) q (iI•v)=iI*fderiv ℝ (u i) q v:=by
  intro q hq i v;have h1:=(hu i).differentiableAt (hΩ.mem_nhds (h q hq).1);rw[h1.fderiv_restrictScalars ℝ];simp
 have sI:∀j:Fin n,(tY j iI:V n)=iI•tY j 1:=λj=>by rw[←uE];simp
 have lin:∀q∈sR p r,∀j:Fin n,fderiv ℝ Φ q (tY j iI)=iI•fderiv ℝ Φ q (tY j 1):=by
  intro q hq j;ext i;rw[lp.coeFn_smul,uB,key q hq,key q hq,sI,cl q hq,xG]
 refine⟨Φ,λj q=>fderiv ℝ Φ q (tY j 1),hΦ,λj=>cd _,?_⟩;filter_upwards[sT.mem_nhds (sU hr)]with q hq;refine⟨(h q hq).2,λj i=>?_,⟨dΦ q,lin q hq⟩,λk=>⟨(cd _).differentiable (by simp) q,
  λj=>?_⟩,λ_=>rfl⟩
 ·rw[key q hq,WD,sI,cl q hq];linear_combination (fderiv ℝ (u i) q (tY j 1)/2)*jD
 ·have c2:ContDiffAt ℝ 2 Φ q:=(hΦ.of_le (by
   first| exact WithTop.coe_le_coe.2 le_top| norm_num | simp)).contDiffAt;have sw:∀v w:V n,fderiv ℝ (λq=>fderiv ℝ Φ q v) q w=fderiv ℝ (λq=>fderiv ℝ Φ q w) q v:=by
   intro v w;have d2:DifferentiableAt ℝ (fderiv ℝ Φ) q:=(hΦ.fderiv_right (m:=∞) (by simp)).differentiable (by simp) q;have e:∀v w:V n,fderiv ℝ (λq=>fderiv ℝ Φ q v) q w=fderiv ℝ (fderiv ℝ Φ) q w v:=by
    intro v w;rw[fderiv_clm_apply d2 (zG v)];simp
   rw[e,e];exact(c2.isSymmSndFDerivAt (by simp)) w v
  refine(sw (tY k 1) (tY j iI)).trans (Eq.trans ?_ (congrArg (λz=>iI•z) (sw (tY k 1) (tY j 1)).symm));have h3:(λq=>fderiv ℝ Φ q (tY j iI))=ᶠ[𝓝 q]
   λq=>iI•fderiv ℝ Φ q (tY j 1):=by filter_upwards[sT.mem_nhds hq]with y hy using lin y hy j
  rw[h3.fderiv_eq,fderiv_fun_const_smul ((cd _).differentiable (by simp) q)];rfl
lemma bR(u:ℕ->V n->ℂ)(Ω:Set (V n))(hΩ:IsOpen Ω)(p:V n)(hp:p∈Ω)(hu:∀i,DifferentiableOn ℂ (u i) Ω)(C:ℝ≥0)(hC:∀q∈Ω,∑'i,‖u i q‖ₑ^2<=C)(S:V n->ℝ)(hS:∀q,S q=(∑'i,‖u i q‖ₑ^2).toReal):∃(Φ:V n->lp (λ_:ℕ=>ℂ) 2)(D:Fin n->V n->lp (λ_:ℕ=>ℂ) 2),
 (∀ᶠq in 𝓝 p,(∀i,Φ q i=u i q)/\(∀j i,D j q i=WD j (u i) q)/\S q=‖Φ q‖^2/\ContDiffAt ℝ ∞ S q/\(∀k,v5 k (λq=>((S q:ℝ):ℂ)) q=⟪D k q,Φ q⟫_ℂ)/\(∀k,WD k (λq=>((S q:ℝ):ℂ)) q=⟪Φ q,D k q⟫_ℂ)/\(∀k,DifferentiableAt ℝ (λq=>⟪D k q,Φ q⟫_ℂ) q)/\∀j k,WD j (λq=>⟪D k q,Φ q⟫_ℂ) q=⟪D k q,D j q⟫_ℂ):=by
 obtain⟨Φ,D,hΦ,hD,h⟩:=bQ u Ω hΩ p hp hu C hC;refine⟨Φ,D,?_⟩;have h0:∀ᶠq in 𝓝 p,S q=‖Φ q‖^2:=by
  filter_upwards[h,hΩ.mem_nhds hp]with q hq hqΩ;rw[hS,bL,(bH (aB6 lM (hC q hqΩ))).2];exact tsum_congr λi=>by rw[hq.1]
 filter_upwards[h,h0.eventually_nhds]with q hq h1;have h2:(λq=>((S q:ℝ):ℂ))=ᶠ[𝓝 q]λq=>⟪Φ q,Φ q⟫_ℂ:=by
  filter_upwards[h1]with y hy;rw[hy,aA7];push_cast;rfl
 obtain⟨q1,q2,q3,q4,q5⟩:=hq;have h3:ContDiffAt ℝ ∞ S q:=by
  have h4:ContDiff ℝ ∞ λq=>(⟪Φ q,Φ q⟫_ℂ).re:=iV.contDiff.comp (hΦ.inner ℂ hΦ);refine h4.contDiffAt.congr_of_eventuallyEq ?_;filter_upwards[h2]with y hy;rw[←hy,iS]
 refine⟨q1,q2,h1.self_of_nhds,h3,λk=>?_,λk=>?_,λk=>
  ((hD k).inner ℂ hΦ).differentiable (by simp) q,λj k=>?_⟩
 ·rw[D1 k h2];exact(bO q3 q3 k).2.trans (congrArg (λz=>⟪z,Φ q⟫_ℂ) (q5 k))
 ·rw[D0 k h2];exact(bO q3 q3 k).1.trans (congrArg (λz=>⟪Φ q,z⟫_ℂ) (q5 k))
 ·exact(bO (q4 k) q3 j).1.trans (congrArg (λz=>⟪D k q,z⟫_ℂ) (q5 j))
lemma bT(u:ℕ->V n->ℂ)(Ω:Set (V n))(hΩ:IsOpen Ω)(p:V n)(hp:p∈Ω)(hu:∀i,DifferentiableOn ℂ (u i) Ω)(C:ℝ≥0)(hC:∀q∈Ω,∑'i,‖u i q‖ₑ^2<=C)(S:V n->ℝ)(hS:∀q,S q=(∑'i,‖u i q‖ₑ^2).toReal)(e:ℝ)(hT:0<e+S p)(v:Fin n->ℂ):∃P W:lp (λ_:ℕ=>ℂ) 2,(∀i,P i=u i p)/\(∀i,W i=∑j,WD j (u i) p*v j)/\S p=‖P‖^2/\∑j,∑k,WD j (v5 k (λq=>((vB (e+S q):ℝ):ℂ))) p*v j*conj (v k)=((‖W‖^2/(e+S p)-‖⟪P,W⟫_ℂ‖^2/(e+S p)^2:ℝ):ℂ):=by
 obtain⟨Φ,D,h⟩:=bR u Ω hΩ p hp hu C hC S hS;obtain⟨h1,h2,h3,h4,h5,h6,h7,h8⟩:=h.self_of_nhds;let W:lp (λ_:ℕ=>ℂ) 2:=∑j,v j•D j p;have hW:∀i,W i=∑j,WD j (u i) p*v j:=by
  intro i;have e1:W i=∑j,(v j•D j p:lp (λ_:ℕ=>ℂ) 2) i:=map_sum (lp.evalCLM ℂ (λ_:ℕ=>ℂ) 2 i) _ _;rw[e1];refine pF rfl λj _=>?_;rw[lp.coeFn_smul,uB,h2,xG,mul_comm]
 refine⟨Φ p,W,h1,hW,h3,?_⟩;have pos:∀ᶠq in 𝓝 p,0<e+S q:=(zH.add h4.continuousAt).eventually_const_lt hT;have dT:∀{q},ContDiffAt ℝ ∞ S q->DifferentiableAt ℝ (λq=>e+S q) q:=λhq=>
  (zG e).add (hq.differentiableAt (by simp));have cT:(λq=>((e+S q:ℝ):ℂ))=λq=>(e:ℂ)+((S q:ℝ):ℂ):=by funext q;push_cast;rfl
 have addD:∀j q,WD j (λq=>((e+S q:ℝ):ℂ)) q=WD j (λq=>((S q:ℝ):ℂ)) q:=by
  intro j q;rw[cT];unfold WD;rw[aJ9]
 have addDb:∀j q,v5 j (λq=>((e+S q:ℝ):ℂ)) q=v5 j (λq=>((S q:ℝ):ℂ)) q:=by
  intro j q;rw[cT];unfold v5;rw[aJ9]
 have L1:∀k,v5 k (λq=>((vB (e+S q):ℝ):ℂ))=ᶠ[𝓝 p]
  λq=>⟪D k q,Φ q⟫_ℂ*(((e+S q)⁻¹:ℝ):ℂ):=by
  intro k;filter_upwards[h,pos]with q hq hq0;obtain⟨-,-,-,g4,g5,-⟩:=hq;rw[(F0 k (dT g4) (vC hq0.ne')).1,addDb,g5]
 have L2:∀j k,WD j (v5 k (λq=>((vB (e+S q):ℝ):ℂ))) p=⟪D k p,D j p⟫_ℂ*(((e+S p)⁻¹:ℝ):ℂ)
  -⟪D k p,Φ p⟫_ℂ*⟪Φ p,D j p⟫_ℂ*((((e+S p)^2)⁻¹:ℝ):ℂ):=by
  intro j k;have di:DifferentiableAt ℝ (λq=>(((e+S q)⁻¹:ℝ):ℂ)) p:=iO.differentiableAt.comp p ((dT h4).fun_inv hT.ne');rw[D0 j (L1 k),B7 j (h7 k) di,h8,(F0 j (dT h4) (hasDerivAt_inv hT.ne')).2,addD,h6];push_cast;ring
 simp only[L2];rw[F4 (λj k=>⟪D k p,D j p⟫_ℂ) (λk=>⟪D k p,Φ p⟫_ℂ) (λj=>⟪Φ p,D j p⟫_ℂ) v (λk=>conj (v k))];have T1:⟪W,W⟫_ℂ=∑j,∑k,⟪D k p,D j p⟫_ℂ*v j*conj (v k):=by
  simp only[W,aA6,sum_inner,aA3,aA4];refine pF rfl λj _=>?_;rw[pO];exact pF rfl λk _=>by ring
 have T2:⟪Φ p,W⟫_ℂ=∑j,⟪Φ p,D j p⟫_ℂ*v j:=by
  simp only[W,aA6,aA4];exact pF rfl λj _=>by ring
 have T3:conj ⟪Φ p,W⟫_ℂ=∑k,⟪D k p,Φ p⟫_ℂ*conj (v k):=by
  rw[T2,map_sum];exact pF rfl λj _=>by rw[map_mul,inner_conj_symm]
 rw[←T1,←T2,←T3,aA7];have T4:⟪Φ p,W⟫_ℂ*conj ⟪Φ p,W⟫_ℂ=((‖⟪Φ p,W⟫_ℂ‖^2:ℝ):ℂ):=by rw[iQ];push_cast;rfl
 rw[T4];push_cast;simp only[Complex.coe_algebraMap];ring
variable {G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma bU{s:ℕ->G->ℂ}(hs:Q4 fl s){x:G}(hx:x∈fl.U):∃(Ω:Set (V n))(C:ℝ≥0),IsOpen Ω/\fl.g x∈Ω/\(∀i,DifferentiableOn ℂ (s i∘(F7 fl x).symm) Ω)/\∀q∈Ω,∑'i,‖(s i∘(F7 fl x).symm) q‖ₑ^2<=C:=by
 obtain⟨W,oW,xW,C,hC⟩:=hs.bdd x hx;refine⟨(F7 fl x).target∩(F7 fl x).symm⁻¹' W,C,(F7 fl x).isOpen_inter_preimage_symm oW,
  ⟨G8 fl hx (F8 fl hx).1,?_⟩,λi=>
    (N7 fl (hs.hol i) hx).mono aE7,λq hq=>hC _ hq.2⟩;show(F7 fl x).symm (fl.g x)∈W;rwa[I6 fl hx]
lemma bV(f g:lp (λ_:ℕ=>ℂ) 2):⟪f,g⟫_ℂ=∑'i,g i*conj (f i):=by
 rw[lp.inner_eq_tsum];exact tsum_congr λi=>RCLike.inner_apply _ _
lemma bW(f:lp (λ_:ℕ=>ℂ) 2):Summable λi=>‖f i‖^2:=by
 have h:=(lp.memℓp f).summable (by norm_num);simpa using h
lemma bX(j k:Fin n)(F:G->ℂ){x:G}(hx:x∈fl.U):G0 fl j (G1 fl k F) x=WD j (v5 k (F∘(F7 fl x).symm)) (fl.g x):=by rw[K6 fl j _ hx,D0 j (J9 fl k F hx)]
theorem bY:Q5 fl:=by
 have LL:∀s,Q4 fl s->∀e:ℝ,∀x∈fl.U,0<e+Q3 s x->∀v,∃P W:lp (λ_:ℕ=>ℂ) 2,(∀i,P i=s i x)/\(∀i,W i=∑j,G0 fl j (s i) x*v j)/\Q3 s x=‖P‖^2/\Lv fl (λx=>vB (e+Q3 s x)) x v=‖W‖^2/(e+Q3 s x)-‖⟪P,W⟫_ℂ‖^2/(e+Q3 s x)^2:=by
  intro s hs e x hx hT v;obtain⟨Ω,C,h1,h2,h3,h4⟩:=bU fl hs hx;have hx':=I6 fl hx;obtain⟨P,W,g1,g2,g3,g4⟩:=bT _ Ω h1 _ h2 h3 C h4 (Q3 s∘(F7 fl x).symm) (λq=>rfl) e (by simpa[hx']using hT) v;simp only[qI,hx']at g1 g3;refine⟨P,W,g1,λi=>?_,g3,?_⟩
  ·rw[g2];exact pF rfl λj _=>by rw[K6 fl j _ hx]
  ·rw[Lv];simp only[λj k=>bX fl j k (λq=>((vB (e+Q3 s q):ℝ):ℂ)) hx];have g5:=congrArg Complex.re g4;rw[iS]at g5;simp only[qI,hx']at g5;exact g5
 have SS:∀s,Q4 fl s->∀x∈fl.U,∃(Φ:V n->lp (λ_:ℕ=>ℂ) 2)(D:Fin n->V n->lp (λ_:ℕ=>ℂ) 2),(∀i,Φ (fl.g x) i=s i x)/\(∀j i,D j (fl.g x) i=G0 fl j (s i) x)/\Q3 s x=‖Φ (fl.g x)‖^2/\ContDiffAt ℝ ∞ (Q3 s∘(F7 fl x).symm) (fl.g x)/\(∀j,G0 fl j (λq=>((Q3 s q:ℝ):ℂ)) x=⟪Φ (fl.g x),D j (fl.g x)⟫_ℂ)/\∀j k,G0 fl j (G1 fl k (λq=>((Q3 s q:ℝ):ℂ))) x=⟪D k (fl.g x),D j (fl.g x)⟫_ℂ:=by
  intro s hs x hx;obtain⟨Ω,C,h1,h2,h3,h4⟩:=bU fl hs hx;have hx':=I6 fl hx;obtain⟨Φ,D,h⟩:=bR _ Ω h1 _ h2 h3 C h4 (Q3 s∘(F7 fl x).symm) (λq=>rfl);obtain⟨g1,g2,g3,g4,-,g6,-,g8⟩:=h.self_of_nhds;refine⟨Φ,D,λi=>?_,λj i=>?_,?_,g4,λj=>?_,λj k=>?_⟩
  ·rw[g1,qI,hx']
  ·rw[g2,K6 fl j _ hx]
  ·rw[←g3,qI,hx']
  ·rw[K6 fl j _ hx,←g6];rfl
  ·rw[bX fl j k _ hx,←g8];refine D0 j ?_;filter_upwards[h]with q hq using hq.2.2.2.2.1 k
 refine⟨λs hs x hx=>?_,λs hs x hx=>?_,λs hs x hx j=>?_,λs hs x hx j k=>?_,
  λs hs e he hT x hx=>?_,λs hs e he hT x hx v=>?_,λs hs e he hT x hx v=>?_⟩
 ·obtain⟨Φ,D,-,-,-,g4,-⟩:=SS s hs x hx;exact iO.contDiff.contDiffAt.comp _ g4
 ·obtain⟨Φ,D,g1,g2,g3,-⟩:=SS s hs x hx;refine⟨?_,?_,λj=>?_⟩
  ·simpa only[g1]using bW (Φ (fl.g x))
  ·rw[g3,bL];simp only[g1]
  ·simpa only[g2]using bW (D j (fl.g x))
 ·obtain⟨Φ,D,g1,g2,-,-,g5,-⟩:=SS s hs x hx;rw[g5,bV];simp only[g1,g2]
 ·obtain⟨Φ,D,g1,g2,-,-,-,g6⟩:=SS s hs x hx;rw[g6,bV];simp only[g2]
 ·obtain⟨Φ,D,-,-,-,g4,-⟩:=SS s hs x hx;have h1:ContDiffAt ℝ ∞ (λq=>vB (e+(Q3 s∘(F7 fl x).symm) q)) (fl.g x):=
   (zF.add g4).log (by
     simp only[qI,I6 fl hx];exact(hT x hx).ne');exact iO.contDiff.contDiffAt.comp _ h1
 ·obtain⟨P,W,g1,g2,-,g4⟩:=LL s hs e x hx (hT x hx) v;rw[g4,bL,bV];simp only[g1,g2]
 ·obtain⟨P,W,-,-,g3,g4⟩:=LL s hs e x hx (hT x hx) v;have hp:=hT x hx;rw[g4,aM5,aK1 (by positivity) hp];have h1:‖⟪P,W⟫_ℂ‖^2<=‖P‖^2*‖W‖^2:=by
   rw[←mul_pow];gcongr;exact norm_inner_le_norm _ _
  have h2:‖P‖^2<=e+Q3 s x:=by rw[g3];linarith
  have h3:‖⟪P,W⟫_ℂ‖^2<=(e+Q3 s x)*‖W‖^2:=h1.trans (by gcongr)
  calc
   _<=((e+Q3 s x)*‖W‖^2)*(e+Q3 s x):=by gcongr
   _=_:=by ring
end
section
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma bZ{u:G->ℂ}(hu:G2 fl ∞ u):G2 fl 1 u:=λx hx=>
 (aM0.1 (hu x hx) 1)
lemma cA{u:G->ℂ}(hu:G2 fl ∞ u):G2 fl 2 u:=λx hx=>
 (aM0.1 (hu x hx) 2)
lemma cB{u:G->ℂ}(hu:G2 fl 1 u){x:G}(hx:x∈fl.U):DifferentiableAt ℝ (u∘(F7 fl x).symm) (fl.g x):=(hu x hx).differentiableAt (by norm_num)
lemma cG{m:WithTop ℕ∞}{u v:G->ℂ}(hu:G2 fl m u)(hv:G2 fl m v):G2 fl m (λx=>u x*v x):=λx hx=>(hu x hx).mul (hv x hx)
lemma cH{m:WithTop ℕ∞}{u:G->ℂ}(hu:G2 fl m u):G2 fl m (λx=>conj (u x)):=λx hx=>
 (iM.contDiff (n:=m)).contDiffAt.comp _ (hu x hx)
lemma cL{φ:G->ℝ}(hφ:P3 fl φ){x:G}(hx:x∈fl.U):ContDiffAt ℝ ∞ (φ∘(F7 fl x).symm) (fl.g x):=iV.contDiff.contDiffAt.comp _ (hφ x hx)
lemma cM{φ:G->ℝ}(h:∀x∈fl.U,ContDiffAt ℝ ∞ (φ∘(F7 fl x).symm) (fl.g x)):P3 fl φ:=λx hx=>iO.contDiff.contDiffAt.comp _ (h x hx)
lemma cN{φ:G->ℝ}(hφ:P3 fl φ){f:ℝ->ℝ}(hf:ContDiff ℝ ∞ f):P3 fl (λx=>f (φ x)):=cM fl λ_ hx=>hf.contDiffAt.comp _ (cL fl hφ hx)
lemma cO{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ):P3 fl (W1 φ ψ A):=cM fl λ_ hx=>(cL fl hφ hx).add (zF.mul ((cL fl hψ hx).pow 2))
lemma cP{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ):P3 fl (W2 φ ψ A):=cM fl λ_ hx=>((cL fl hφ hx).add (cL fl hψ hx)).add (zF.mul ((cL fl hψ hx).pow 2))
lemma cQ{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ):P3 fl (W3 φ ψ A):=cM fl λ_ hx=>((cL fl hφ hx).add (zF.mul (cL fl hψ hx))).add (zF.mul ((cL fl hψ hx).pow 2))
lemma cU{φ:G->ℝ}(hφ:P3 fl φ):G2 fl ∞ (λx=>((vA (-φ x):ℝ):ℂ)):=cN fl hφ (f:=λt=>vA (-t)) (vD.comp contDiff_neg)
lemma cV{m:WithTop ℕ∞}{u:G->ℂ}(hu:G2 fl m u):ContinuousOn u fl.U:=
 λ_ hx=>(L4 fl hu hx).continuousWithinAt
lemma cX{φ:G->ℝ}(hφ:P3 fl φ):ContinuousOn φ fl.U:=jI.comp_continuousOn (cV fl hφ)
lemma cY{u:G->ℂ}{x:G}(hx:x∉fl.U)(j:Fin n):G1 fl j u x=0:=xL hx _
lemma cZ{u:G->ℂ}{x:G}(hx:x∉fl.U)(j:Fin n):G0 fl j u x=0:=xL hx _
lemma dF{φ:G->ℝ}(hφ:P3 fl φ){f:ℝ->ℝ}{f':ℝ}{x:G}(hx:x∈fl.U)(hf:HasDerivAt f f' (φ x))(j:Fin n):G1 fl j (λq=>((f (φ q):ℝ):ℂ)) x=G1 fl j (λq=>((φ q:ℝ):ℂ)) x*(f':ℂ)/\G0 fl j (λq=>((f (φ q):ℝ):ℂ)) x=G0 fl j (λq=>((φ q:ℝ):ℂ)) x*(f':ℂ):=by
 rw[K7 fl j _ hx,K7 fl j _ hx,K6 fl j _ hx,K6 fl j _ hx];have h1:DifferentiableAt ℝ (φ∘(F7 fl x).symm) (fl.g x):=(cL fl hφ hx).differentiableAt (by simp);have h2:HasDerivAt f f' ((φ∘(F7 fl x).symm) (fl.g x)):=by simpa only[qI,I6 fl hx]using hf
 exact F0 j h1 h2
lemma dG(j:Fin n){u v:G->ℂ}(hu:G2 fl 1 u)(hv:G2 fl 1 v)(x:G):G1 fl j (λq=>u q*v q) x=G1 fl j u x*v x+u x*G1 fl j v x:=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl j _ hx,K7 fl j _ hx,K7 fl j _ hx];have h:=B8 j (cB fl hu hx) (cB fl hv hx);simp only[qI,I6 fl hx]at h;exact h
 ·simp[cY fl hx]
lemma dH(j:Fin n){u v:G->ℂ}(hu:G2 fl 1 u)(hv:G2 fl 1 v)(x:G):G0 fl j (λq=>u q*v q) x=G0 fl j u x*v x+u x*G0 fl j v x:=by
 by_cases hx:x∈fl.U
 ·rw[K6 fl j _ hx,K6 fl j _ hx,K6 fl j _ hx];have h:=B7 j (cB fl hu hx) (cB fl hv hx);simp only[qI,I6 fl hx]at h;exact h
 ·simp[cZ fl hx]
lemma dI(j:Fin n){u:G->ℂ}(hu:G2 fl 1 u)(x:G):G1 fl j (λq=>conj (u q)) x=conj (G0 fl j u x):=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl j _ hx,K6 fl j _ hx];exact C6 j (cB fl hu hx)
 ·simp[cY fl hx,cZ fl hx]
lemma dJ(j:Fin n){u:G->ℂ}(hu:G2 fl 1 u)(x:G):G0 fl j (λq=>conj (u q)) x=conj (G1 fl j u x):=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl j _ hx,K6 fl j _ hx];exact C5 j (cB fl hu hx)
 ·simp[cY fl hx,cZ fl hx]
lemma dK(j:Fin n){u v:G->ℂ}(hu:G2 fl 1 u)(hv:G2 fl 1 v)(x:G):G0 fl j (λq=>u q+v q) x=G0 fl j u x+G0 fl j v x:=by
 by_cases hx:x∈fl.U
 ·rw[K6 fl j _ hx,K6 fl j _ hx,K6 fl j _ hx];exact(I3 j).add _ _ _ (cB fl hu hx) (cB fl hv hx)
 ·simp[cZ fl hx]
lemma dL(c:ℂ){m:WithTop ℕ∞}:G2 fl m (λ_:G=>c):=λ_ _=>zF
lemma dM(j:Fin n)(c:ℂ)(x:G):G0 fl j (λ_=>c) x=0:=by
 by_cases hx:x∈fl.U
 ·rw[K6 fl j _ hx];have:((λ_:G=>c)∘(F7 fl x).symm)=λ_=>c:=rfl;rw[this,WD];simp
 ·simp[cZ fl hx]
lemma dN(j:Fin n)(c:ℂ)(x:G):G1 fl j (λ_=>c) x=0:=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl j _ hx];have:((λ_:G=>c)∘(F7 fl x).symm)=λ_=>c:=rfl;rw[this,v5];simp
 ·simp[cY fl hx]
lemma dO(j:Fin n){u v:G->ℂ}{x:G}(h:u=ᶠ[𝓝 x]v):G1 fl j u x=G1 fl j v x:=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl j _ hx,K7 fl j _ hx];exact D1 j ((I7 fl hx).eventually h)
 ·simp[cY fl hx]
lemma dP(j:Fin n){φ:G->ℝ}(hφ:P3 fl φ)(x:G):conj (G0 fl j (λq=>((φ q:ℝ):ℂ)) x)=G1 fl j (λq=>((φ q:ℝ):ℂ)) x:=by
 rw[←dI fl j (bZ fl hφ)];simp only[iN]
lemma dQ(j k:Fin n){u:V n->ℂ}{p:V n}(hu:ContDiffAt ℝ 2 u p):v5 k (v5 j u) p=v5 j (v5 k u) p:=by
 have e1:v5 k (v5 j u) p=(fderiv ℝ (v5 j u) p (tY k 1)+iI*fderiv ℝ (v5 j u) p (tY k iI))/2:=rfl;have e2:v5 j (v5 k u) p=(fderiv ℝ (v5 k u) p (tY j 1)+iI*fderiv ℝ (v5 k u) p (tY j iI))/2:=rfl;rw[e1,e2,D8 j hu,D8 j hu,D8 k hu,D8 k hu,D4 hu (tY k 1) (tY j 1),D4 hu (tY k 1) (tY j iI),D4 hu (tY k iI) (tY j 1),D4 hu (tY k iI) (tY j iI)];ring
lemma dR(j k:Fin n){u:G->ℂ}(hu:G2 fl 2 u)(x:G):G1 fl k (G1 fl j u) x=G1 fl j (G1 fl k u) x:=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl k _ hx,D1 k (J9 fl j u hx),K7 fl j _ hx,D1 j (J9 fl k u hx)];exact dQ j k (hu x hx)
 ·simp[cY fl hx]
lemma dU(j:Fin n){u:G->ℂ}{x:G}(h:x∉tsupport u):G1 fl j u x=0:=I9 fl (I4 j) h
lemma dV(j:Fin n){u:G->ℂ}{x:G}(h:x∉tsupport u):G0 fl j u x=0:=I9 fl (I3 j) h
lemma dW:∀ᵐx∂(G3 fl),x∈fl.U:=by
 rw[ae_iff];exact aI6 _ _ fl.null
section
variable[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ]
omit[T2Space G][IsFiniteMeasureOnCompacts μ] in
open Classical in
lemma dX{f:G->ℂ}(hf:ContinuousOn f fl.U)(h0:∀x,x∉fl.U->f x=0):Measurable f:=by
 have:f=fl.U.piecewise f (λ_=>0):=by
  ext x;by_cases hx:x∈fl.U
  ·simp[hx]
  ·simp[hx,h0 x hx]
 rw[this];exact hf.measurable_piecewise aI2 fl.isOpen.measurableSet
omit[T2Space G][IsFiniteMeasureOnCompacts μ] in
lemma dY{f:G->ℂ}(hf:ContinuousOn f fl.U):Measurable (fl.U.indicator f):=dX fl (hf.congr λ_ hx=>xK hx _) λ_ hx=>xL hx _
omit[T2Space G][IsFiniteMeasureOnCompacts μ] in
lemma dZ{f:G->ℂ}(hf:ContinuousOn f fl.U):AEStronglyMeasurable f (G3 fl):=
 (dY fl hf).aestronglyMeasurable.congr ((dW fl).mono λ_ hx=>xK hx _)
lemma eA{f:G->ℂ}(K:Set G)(hK:IsCompact K)(hKU:K⊆fl.U)(hf:ContinuousOn f fl.U)(h0:∀x,x∉K->f x=0):Integrable f (G3 fl):=by
 have:=L5 fl;have h1:IntegrableOn f K (G3 fl):=kT hK (hf.mono hKU);exact(aK5 (λx hx=>by_contra λh=>hx (h0 x h))).1 h1
lemma eD{f:G->ℂ}(K:Set G)(hK:IsCompact K)(hKU:K⊆fl.U)(hf:ContinuousOn f fl.U)(h0:∀x,x∉K->f x=0):MemLp f 2 (G3 fl):=by
 refine(memLp_two_iff_integrable_sq_norm (dZ fl hf)).2 ?_;refine L6 fl _ K hK (λx hx=>?_) (λx hx=>by simp[h0 x hx]);exact((hf.continuousAt (fl.isOpen.mem_nhds (hKU hx))).norm.pow 2)
lemma eE{W:G->ℝ}(hW:P3 fl W)(j:Fin n){θ v:G->ℂ}(hθ:G2 fl ∞ θ)(hv:P2 fl v):Integrable (λx=>G1 fl j θ x*conj (v x)*((vA (-W x):ℝ):ℂ)) (G3 fl)/\Integrable (λx=>θ x*conj (K5 fl W j v x)*((vA (-W x):ℝ):ℂ)) (G3 fl)/\∫x,G1 fl j θ x*conj (v x)*((vA (-W x):ℝ):ℂ)∂(G3 fl)=
 -∫x,θ x*conj (K5 fl W j v x)*((vA (-W x):ℝ):ℂ)∂(G3 fl):=by
 obtain⟨hv,hc,hs⟩:=hv;have cE:=cV fl (cU fl hW);have cv:=iG.comp_continuousOn (cV fl hv);have i1:Integrable (λx=>G1 fl j θ x*conj (v x)*((vA (-W x):ℝ):ℂ)) (G3 fl):=by
  refine eA fl _ hc.isCompact hs (((cV fl (K4 fl j (cA fl hθ))).mul cv).mul cE) λx hx=>?_;simp[image_eq_zero_of_notMem_tsupport hx]
 have i2:Integrable (λx=>θ x*conj (K5 fl W j v x)*((vA (-W x):ℝ):ℂ)) (G3 fl):=by
  refine eA fl _ hc.isCompact hs (((cV fl hθ).mul
   (iG.comp_continuousOn ((cV fl (K3 fl j (cA fl hv))).sub ((cV fl (K3 fl j (cA fl hW))).mul (cV fl hv))))).mul cE) λx hx=>?_;simp[K5,image_eq_zero_of_notMem_tsupport hx,dV fl j hx]
 refine⟨i1,i2,?_⟩;have sE:=bZ fl (cU fl hW);have sv:=bZ fl (cH fl hv);have h:=(J4 fl (I4 j) (λx=>θ x*(conj (v x)*((vA (-W x):ℝ):ℂ))) (cG fl (bZ fl hθ) (cG fl sv sE))
  (hc.mono' (λx hx=>by
    by_contra hn;simp[image_eq_zero_of_notMem_tsupport hn]at hx))
  ((aA1 (λx hx=>by
    by_contra hn;simp[image_eq_zero_of_notMem_tsupport hn]at hx) (isClosed_tsupport v)).trans hs)).2;have e:∀ᵐx∂(G3 fl),I5 fl (v5 j) (λx=>θ x*(conj (v x)*((vA (-W x):ℝ):ℂ))) x=G1 fl j θ x*conj (v x)*((vA (-W x):ℝ):ℂ)+θ x*conj (K5 fl W j v x)*((vA (-W x):ℝ):ℂ):=by
  filter_upwards[dW fl]with x hx;change G1 fl j _ x=_;rw[dG fl j (bZ fl hθ) (cG fl sv sE),dG fl j sv sE,dI fl j (bZ fl hv),(dF fl hW hx (f:=λt=>vA (-t)) ((hasDerivAt_neg _).exp) j).1,K5,map_sub,map_mul,dP fl j hW];push_cast;ring
 rw[aC1 e,aJ8 i1 i2]at h;exact eq_neg_of_add_eq_zero_left h
omit[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ] in
lemma eF{φ ψ:G->ℝ}(A:ℝ){v:Fin n->G->ℂ}{x:G}(hx:x∉⋃j,tsupport (v j)):Ts fl φ ψ A v x=0:=by
 have h:∀j,K5 fl (W2 φ ψ A) j (v j) x=0:=λj=>by
  have hj:x∉tsupport (v j):=λh=>hx (aC4.2 ⟨j,h⟩);simp[K5,image_eq_zero_of_notMem_tsupport hj,dV fl j hj]
 simp[Ts,h]
omit[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ] in
lemma eG{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ){v:Fin n->G->ℂ}(hv:∀j,P2 fl (v j)):ContinuousOn (Ts fl φ ψ A v) fl.U:=by
 refine((cV fl (cU fl hψ)).neg).mul (continuousOn_finsetSum _ λj _=>?_);exact(cV fl (K3 fl j (cA fl (hv j).1))).sub ((cV fl (K3 fl j (cA fl (cP fl hφ hψ A)))).mul (cV fl (hv j).1))
omit[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ] in
lemma eH{v:Fin n->G->ℂ}(hv:∀j,P2 fl (v j)):IsCompact (⋃j,tsupport (v j))/\(⋃j,tsupport (v j))⊆fl.U:=⟨aN0 λj=>(hv j).2.1.isCompact,aN1 λj=>(hv j).2.2⟩
lemma eI{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ){v:Fin n->G->ℂ}(hv:∀j,P2 fl (v j)){θ:G->ℂ}(hθ:G2 fl ∞ θ):∑j,∫x,G1 fl j θ x*conj (v j x)*((vA (-W2 φ ψ A x):ℝ):ℂ)∂(G3 fl)=∫x,θ x*conj (Ts fl φ ψ A v x)*((vA (-W1 φ ψ A x):ℝ):ℂ)∂(G3 fl):=by
 have h:=λj=>eE fl (cP fl hφ hψ A) j hθ (hv j);rw[pF rfl λj _=>(h j).2.2,qA,
  ←aL0 _ λj _=>(h j).2.1,←aL4];refine aC1 (oT λx=>?_);have e:vA (-W2 φ ψ A x)=vA (-ψ x)*vA (-W1 φ ψ A x):=by
  rw[←vG];congr 1;simp only[W1,W2];ring
 simp only[Ts,e,map_mul,map_neg,iN,map_sum];rw[←pP,←pO];push_cast;ring
omit[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ] in
lemma eJ(u:G->ℂ)(φ:G->ℝ):P4 fl u φ=∫⁻x,‖u x*((vA (-φ x/2):ℝ):ℂ)‖ₑ^2∂(G3 fl):=by
 refine xE λx=>?_;rw[aF0,mul_pow];congr 1;rw[←ofReal_norm,iF,uZ (vJ _).le,
  ←lR (vJ _).le,←vK];congr 2;push_cast;ring
omit[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ] in
lemma eK(f:Lp ℂ 2 (G3 fl)):∫⁻x,‖f x‖ₑ^2∂(G3 fl)=‖f‖ₑ^2:=by rw[←L7,Lp.enorm_def]
end
end
section
open scoped InnerProductSpace
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma eM{W:G->ℝ}(hW:P3 fl W):G2 fl ∞ (λx=>((vA (-W x/2):ℝ):ℂ)):=cN fl hW (f:=λt=>vA (-t/2)) (vD.comp (contDiff_neg.div_const 2))
lemma eN{W:G->ℝ}(hW:P3 fl W):G2 fl ∞ (λx=>((vA (W x/2):ℝ):ℂ)):=cN fl hW (f:=λt=>vA (t/2)) (vD.comp (aL8.div_const 2))
lemma eO(f g:Lp ℂ 2 (G3 fl)):⟪f,g⟫_ℂ=∫x,g x*conj (f x)∂(G3 fl):=rfl
lemma eP{f g:Lp ℂ 2 (G3 fl)}{f' g':G->ℂ}(hf:f=ᵐ[G3 fl]f')(hg:g=ᵐ[G3 fl]g'):⟪f,g⟫_ℂ=∫x,g' x*conj (f' x)∂(G3 fl):=by
 rw[eO];refine aC1 ?_;filter_upwards[hf,hg]with x h1 h2;rw[h1,h2]
lemma eQ{f:G->ℂ}(hf:AEStronglyMeasurable f (G3 fl))(h:∫⁻x,‖f x‖ₑ^2∂(G3 fl)<⊤):MemLp f 2 (G3 fl):=by
 refine⟨hf,?_⟩;rw[←L7]at h;by_contra hn;rw[not_lt,top_le_iff]at hn;simp[hn]at h
lemma eR{u v:G->ℂ}(hv:HasCompactSupport v/\tsupport v⊆fl.U)(h:∀x,v x=0->u x=0):HasCompactSupport u/\tsupport u⊆fl.U:=by
 have h1:qK u⊆tsupport v:=λx hx=>
  subset_tsupport v λh2=>hx (h x h2);exact⟨hv.1.mono' h1,(aA1 h1 (isClosed_tsupport v)).trans hv.2⟩
lemma eS{u v:G->ℂ}(hu:G2 fl ∞ u)(hv:P2 fl v):P2 fl (λx=>u x*v x):=⟨cG fl hu hv.1,eR fl hv.2 λx h=>by simp[h]⟩
lemma eT{v:G->ℂ}(hv:P2 fl v):P2 fl (λx=>conj (v x)):=⟨cH fl hv.1,eR fl hv.2 λx h=>by simp[h]⟩
lemma eU:P2 fl (λ_=>0):=by
 have h1:tsupport (λ_:G=>(0:ℂ))=∅:=by
  rw[tsupport_eq_empty_iff];rfl
 exact⟨dL fl 0,by rw[HasCompactSupport,h1];exact aJ0,
  by rw[h1];exact aM9 _⟩
lemma eV{u v:G->ℂ}(hu:P2 fl u)(hv:P2 fl v):P2 fl (λx=>u x+v x):=by
 have h1:tsupport (λx=>u x+v x)⊆tsupport u∪tsupport v:=by
  refine aA1 (λx hx=>?_) ((isClosed_tsupport u).union (isClosed_tsupport v));by_contra hn;rw[mem_union,not_or]at hn;exact hx (by simp[image_eq_zero_of_notMem_tsupport hn.1,image_eq_zero_of_notMem_tsupport hn.2])
 exact⟨λx hx=>(hu.1 x hx).add (hv.1 x hx),(hu.2.1.isCompact.union hv.2.1.isCompact).of_isClosed_subset (isClosed_tsupport _) h1,h1.trans (aM8 hu.2.2 hv.2.2)⟩
lemma eW{φ ψ:G->ℝ}(A:ℝ){u v:Fin n->G->ℂ}(hu:∀j,P2 fl (u j))(hv:∀j,P2 fl (v j))(x:G):Ts fl φ ψ A (u+v) x=Ts fl φ ψ A u x+Ts fl φ ψ A v x:=by
 have h:∀j,K5 fl (W2 φ ψ A) j ((u+v) j) x=K5 fl (W2 φ ψ A) j (u j) x+K5 fl (W2 φ ψ A) j (v j) x:=λj=>by
  have h1:G0 fl j ((u+v) j) x=G0 fl j (u j) x+G0 fl j (v j) x:=dK fl j (bZ fl (hu j).1) (bZ fl (hv j).1) x;rw[K5,K5,K5,h1,uA,uA];ring
 simp only[Ts,h,pU];ring
lemma eX{φ ψ:G->ℝ}(A:ℝ)(c:ℂ){v:Fin n->G->ℂ}(hv:∀j,P2 fl (v j))(x:G):Ts fl φ ψ A (c•v) x=c*Ts fl φ ψ A v x:=by
 have h:∀j,K5 fl (W2 φ ψ A) j ((c•v) j) x=c*K5 fl (W2 φ ψ A) j (v j) x:=λj=>by
  have h1:G0 fl j ((c•v) j) x=G0 fl j (λ_=>c) x*v j x+c*G0 fl j (v j) x:=dH fl j (dL fl c) (bZ fl (hv j).1) x;rw[K5,K5,h1,dM,uB,uB,xG];ring
 simp only[Ts,h,←pO];ring
lemma eY:G3 fl ≪ μ:=aI6 _ _
variable[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ]
lemma eZ{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ){v:Fin n->G->ℂ}(hv:∀j,P2 fl (v j)):MemLp (λx=>Ts fl φ ψ A v x*((vA (-W1 φ ψ A x/2):ℝ):ℂ)) 2 (G3 fl):=eD fl _ (eH fl hv).1 (eH fl hv).2 ((eG fl hφ hψ A hv).mul (cV fl (eM fl (cO fl hφ hψ A))))
 λx hx=>by rw[eF fl A hx,aG9]
lemma fA{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ):∃(E:Submodule ℂ (Fin n->G->ℂ))(T:E→ₗ[ℂ]Lp ℂ 2 (G3 fl)),
 (∀v,v∈E↔∀j,P2 fl (v j))/\∀v:E,(T v:G->ℂ)=ᵐ[G3 fl]
   λx=>Ts fl φ ψ A v.1 x*((vA (-W1 φ ψ A x/2):ℝ):ℂ):=by
 let E:Submodule ℂ (Fin n->G->ℂ):=
  {carrier:={v| ∀j,P2 fl (v j)}
   add_mem':=λhu hv j=>eV fl (hu j) (hv j)
   zero_mem':=λ_=>eU fl
   smul_mem':=λc v hv j=>eS fl (dL fl c) (hv j)};refine⟨E,{toFun:=λv=>(eZ fl hφ hψ A v.2).toLp,map_add':=?_,map_smul':=?_},
  λv=>Iff.rfl,λv=>(eZ fl hφ hψ A v.2).coeFn_toLp⟩
 ·intro u v;rw[←MemLp.toLp_add];refine MemLp.toLp_congr _ _ (oT λx=>?_);have:=eW fl (φ:=φ) (ψ:=ψ) A u.2 v.2 x;simp only[wH,this,uA];ring
 ·intro c v;rw[RingHom.id_apply,←MemLp.toLp_const_smul];refine MemLp.toLp_congr _ _ (oT λx=>?_);have:=eX fl (φ:=φ) (ψ:=ψ) A c v.2 x;simp only[wG,this,uB,xG];ring
end
section
open scoped InnerProductSpace
lemma fB{α:Type*}[MeasurableSpace α](m:Measure α){g F1 F2:α->ENNReal}(h1:AEMeasurable F1 m)(h2:AEMeasurable F2 m)(h:∀ᵐx∂m,g x^2<=F1 x*F2 x):(∫⁻x,g x∂m)^2<=(∫⁻x,F1 x∂m)*∫⁻x,F2 x∂m:=by
 have hr:∀y:ENNReal,(y^(1/2:ℝ))^(2:ℝ)=y:=λy=>by
  rw[←oN];norm_num
 have hr2:∀y:ENNReal,(y^2)^(1/2:ℝ)=y:=λy=>by
  rw[←lY,←oN];norm_num
 have s1:∫⁻x,g x∂m<=∫⁻x,((λx=>F1 x^(1/2:ℝ))*λx=>F2 x^(1/2:ℝ)) x∂m:=by
  refine aL3 ?_;filter_upwards[h]with x hx;rw[←hr2 (g x),tZ,←ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)];exact ENNReal.rpow_le_rpow hx (by norm_num)
 have s2:=oM m Real.HolderConjugate.two_two (h1.pow_const (1/2:ℝ)) (h2.pow_const (1/2:ℝ));simp only[hr]at s2
 calc
  (∫⁻x,g x∂m)^2
  <=((∫⁻x,F1 x∂m)^(1/2:ℝ)*(∫⁻x,F2 x∂m)^(1/2:ℝ))^2:=aD6 (s1.trans s2) 2
  _=(∫⁻x,F1 x∂m)*∫⁻x,F2 x∂m:=by
   have hr3:∀y:ENNReal,(y^(1/2:ℝ))^2=y:=λy=>by
    rw[←lY];exact hr y
   rw[mul_pow,hr3,hr3]
lemma fC{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H](S:Submodule ℂ H)(v:H):∃a∈Sᗮ,∃b∈Sᗮᗮ,v=a+b:=Sᗮ.exists_add_mem_mem_orthogonal v
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma fD(k:Fin n)(X:Lp ℂ 2 (G3 fl))(a:PiLp 2 λ_:Fin n=>Lp ℂ 2 (G3 fl)):
 ⟪(WithLp.toLp 2 (tY k X):PiLp 2 λ_:Fin n=>Lp ℂ 2 (G3 fl)),a⟫_ℂ=
   ⟪X,a k⟫_ℂ:=by
 rw[PiLp.inner_apply,oY k]
 ·simp
 ·intro i _ hi;simp[uF hi]
 ·simp
lemma fE{W:G->ℝ}(x:G):((vA (-W x):ℝ):ℂ)=((vA (-W x/2):ℝ):ℂ)*((vA (-W x/2):ℝ):ℂ):=by
 rw[←jJ,←vG];congr 2;ring
lemma fF{W:G->ℝ}(x:G):((vA (W x/2):ℝ):ℂ)*((vA (-W x/2):ℝ):ℂ)=1:=by
 rw[←jJ,←vG];simp[neg_div]
lemma fG{χ:G->ℝ}(h:P3 fl χ)(hc:HasCompactSupport χ)(hs:tsupport χ⊆fl.U):P2 fl (λx=>((χ x:ℝ):ℂ)):=by
 have h1:qK (λx=>((χ x:ℝ):ℂ))⊆tsupport χ:=λx hx=>
  subset_tsupport χ λh2=>hx (by simp[h2]);exact⟨h,hc.mono' h1,(aA1 h1 (isClosed_tsupport χ)).trans hs⟩
variable[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ]
lemma fH(j k:Fin n){θ θ':G->ℂ}(hθ:G2 fl ∞ θ)(hθ':P2 fl θ'):∫x,G1 fl j θ' x*G1 fl k θ x∂(G3 fl)=
 -∫x,θ' x*G1 fl j (G1 fl k θ) x∂(G3 fl):=by
 have sk:=K4 fl k (cA fl hθ);have hs:=eR fl (u:=λx=>θ' x*G1 fl k θ x) hθ'.2 λx h=>by simp[h]
 obtain⟨h1,h2⟩:=J4 fl (I4 j) (λx=>θ' x*G1 fl k θ x) (cG fl (bZ fl hθ'.1) sk) hs.1 hs.2;have i1:Integrable (λx=>G1 fl j θ' x*G1 fl k θ x) (G3 fl):=eA fl _ hθ'.2.1.isCompact hθ'.2.2 ((cV fl (K4 fl j (cA fl hθ'.1))).mul (cV fl sk))
  λx hx=>by rw[dU fl j hx,aG9]
 have h3:=aJ7 h1 i1;rw[h2,zero_sub]at h3;rw[←neg_eq_iff_eq_neg,←h3];refine aC1 (oT λx=>?_);have h4:I5 fl (v5 j) (λx=>θ' x*G1 fl k θ x) x=G1 fl j θ' x*G1 fl k θ x+θ' x*G1 fl j (G1 fl k θ) x:=dG fl j (bZ fl hθ'.1) sk x;simp only[h4];ring
lemma fI(j k:Fin n){θ θ':G->ℂ}(hθ:G2 fl ∞ θ)(hθ':P2 fl θ'):∫x,G1 fl j θ' x*G1 fl k θ x∂(G3 fl)=∫x,G1 fl k θ' x*G1 fl j θ x∂(G3 fl):=by
 rw[fH fl j k hθ hθ',fH fl k j hθ hθ'];simp only[dR fl j k (cA fl hθ)]
lemma fJ{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ){v:Fin n->G->ℂ}(hv:∀j,P2 fl (v j)):∃a:Fin n->Lp ℂ 2 (G3 fl),
 (∀θ,P2 fl θ->∀j k,∫x,a k x*(((vA (W2 φ ψ A x/2):ℝ):ℂ)*G1 fl j θ x)∂(G3 fl)=∫x,a j x*(((vA (W2 φ ψ A x/2):ℝ):ℂ)*G1 fl k θ x)∂(G3 fl))/\
 ∀θ,P2 fl θ->∑j,∫x,G1 fl j θ x*((vA (-W2 φ ψ A x/2):ℝ):ℂ)*conj (a j x)∂(G3 fl)=∫x,θ x*conj (Ts fl φ ψ A v x)*((vA (-W1 φ ψ A x):ℝ):ℂ)∂(G3 fl):=by
 have hW:=cP fl hφ hψ A;have mf:∀θ,P2 fl θ->∀j,MemLp (λx=>G1 fl j θ x*((vA (-W2 φ ψ A x/2):ℝ):ℂ)) 2 (G3 fl):=
  λθ hθ j=>eD fl _ hθ.2.1.isCompact hθ.2.2 ((cV fl (K4 fl j (cA fl hθ.1))).mul (cV fl (eM fl hW)))
   λx hx=>by rw[dU fl j hx,aG9]
 have mg:∀θ,P2 fl θ->∀j,MemLp (λx=>conj (((vA (W2 φ ψ A x/2):ℝ):ℂ)*G1 fl j θ x)) 2 (G3 fl):=
  λθ hθ j=>eD fl _ hθ.2.1.isCompact hθ.2.2
   (iG.comp_continuousOn ((cV fl (eN fl hW)).mul (cV fl (K4 fl j (cA fl hθ.1)))))
   λx hx=>by rw[dU fl j hx,aA5,zN]
 have mv:∀j,MemLp (λx=>v j x*((vA (-W2 φ ψ A x/2):ℝ):ℂ)) 2 (G3 fl):=
  λj=>eD fl _ (hv j).2.1.isCompact (hv j).2.2 ((cV fl (hv j).1).mul (cV fl (eM fl hW)))
   λx hx=>by rw[image_eq_zero_of_notMem_tsupport hx,aG9]
 let H:=PiLp 2 λ_:Fin n=>Lp ℂ 2 (G3 fl);let Q:Set H:={y| ∃θ,∃j k,P2 fl θ/\∀a:H,⟪y,a⟫_ℂ=∫x,a k x*(((vA (W2 φ ψ A x/2):ℝ):ℂ)*G1 fl j θ x)∂(G3 fl)-∫x,a j x*(((vA (W2 φ ψ A x/2):ℝ):ℂ)*G1 fl k θ x)∂(G3 fl)};have hQ:∀θ,P2 fl θ->∀j k,∃y∈Q,∀a:H,⟪y,a⟫_ℂ=∫x,a k x*(((vA (W2 φ ψ A x/2):ℝ):ℂ)*G1 fl j θ x)∂(G3 fl)-∫x,a j x*(((vA (W2 φ ψ A x/2):ℝ):ℂ)*G1 fl k θ x)∂(G3 fl):=by
  intro θ hθ j k;have key:∀a:H,⟪(WithLp.toLp 2 (tY k ((mg θ hθ j).toLp)):H)-WithLp.toLp 2 (tY j ((mg θ hθ k).toLp)),a⟫_ℂ=∫x,a k x*(((vA (W2 φ ψ A x/2):ℝ):ℂ)*G1 fl j θ x)∂(G3 fl)-∫x,a j x*(((vA (W2 φ ψ A x/2):ℝ):ℂ)*G1 fl k θ x)∂(G3 fl):=by
   intro a;rw[inner_sub_left,fD,fD,eP fl (MemLp.coeFn_toLp _) (EventuallyEq.refl _ _),eP fl (MemLp.coeFn_toLp _) (EventuallyEq.refl _ _)];simp only[iR]
  exact⟨_,⟨θ,j,k,hθ,key⟩,key⟩
 let Z:Submodule ℂ H:=(vZ ℂ Q)ᗮ;let vH:H:=WithLp.toLp 2 λj=>(mv j).toLp;let d:∀θ,P2 fl θ->H:=λθ hθ=>WithLp.toLp 2 λj=>(mf θ hθ j).toLp;have hdj:∀θ hθ j,(d θ hθ j:G->ℂ)=ᵐ[G3 fl]λx=>
  G1 fl j θ x*((vA (-W2 φ ψ A x/2):ℝ):ℂ):=λθ hθ j=>(mf θ hθ j).coeFn_toLp;have hvj:∀j,(vH j:G->ℂ)=ᵐ[G3 fl]λx=>
  v j x*((vA (-W2 φ ψ A x/2):ℝ):ℂ):=λj=>(mv j).coeFn_toLp;have hdZ:∀θ hθ,d θ hθ∈Z:=by
  intro θ hθ;refine(wI _ _).2 λu hu=>?_
  induction hu using wJ with
  | mem y hy=>
    obtain⟨θ',j,k,hθ',hy⟩:=hy;have e:∀i i',∫x,d θ hθ i x*(((vA (W2 φ ψ A x/2):ℝ):ℂ)*G1 fl i' θ' x)∂(G3 fl)=∫x,G1 fl i' θ' x*G1 fl i θ x∂(G3 fl):=by
     intro i i';refine aC1 ?_;filter_upwards[hdj θ hθ i]with x hx;rw[hx];linear_combination (G1 fl i' θ' x*G1 fl i θ x)*fF (W:=W2 φ ψ A) x
    rw[hy,e,e,fI fl j k hθ.1 hθ',aG3]
  | zero=>exact inner_zero_left _
  | add x y _ _ hx hy=>rw[inner_add_left,hx,hy,zV]
  | smul c x _ hx=>rw[aA3,hx,aA5]
 obtain⟨a,ha,b,hb,hab⟩:=fC (vZ ℂ Q) vH;refine⟨λj=>a j,λθ hθ j k=>?_,λθ hθ=>?_⟩
 ·obtain⟨y,hy,hy2⟩:=hQ θ hθ j k;have h1:=(wI _ _).1 ha y (wA hy);rw[hy2]at h1;exact aL9.1 h1
 ·have h1:⟪b,d θ hθ⟫_ℂ=0:=inner_eq_zero_symm.1 ((wI _ _).1 hb _ (hdZ θ hθ));have h2:⟪vH,d θ hθ⟫_ℂ=⟪a,d θ hθ⟫_ℂ:=by rw[hab,inner_add_left,h1,zV]
  rw[PiLp.inner_apply,PiLp.inner_apply]at h2;rw[←eI fl hφ hψ A hv hθ.1];have e1:∀j,⟪a j,d θ hθ j⟫_ℂ=∫x,G1 fl j θ x*((vA (-W2 φ ψ A x/2):ℝ):ℂ)*conj (a j x)∂(G3 fl):=λj=>
   eP fl (EventuallyEq.refl _ _) (hdj θ hθ j);have e2:∀j,⟪vH j,d θ hθ j⟫_ℂ=∫x,G1 fl j θ x*conj (v j x)*((vA (-W2 φ ψ A x):ℝ):ℂ)∂(G3 fl):=λj=>by
   rw[eP fl (hvj j) (hdj θ hθ j)];refine aC1 (oT λx=>?_);simp only[map_mul,iN,fE];ring
  simp only[e1,e2]at h2;exact h2.symm
end
section
open scoped InnerProductSpace
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma fK[BorelSpace G]{φ ψ:G->ℝ}{A:ℝ}(hW1:P3 fl (W1 φ ψ A))(hW3:P3 fl (W3 φ ψ A)){M:G->Fin n->Fin n->ℂ}(hC:P8 fl φ M){r:ℕ}{u₀:Fin r->G->ℂ}{b:G->ENNReal}(hbm:Measurable b)(hPt:Q0 fl M u₀ b){α:Fin r->Fin n->G->ℂ}(hα:∀i j,Measurable (α i j)){χ:G->ℝ}(h0:∀x,0<=χ x)(h1:∀x,χ x<=1):‖∫x,((χ x:ℝ):ℂ)*((∑i,∑j,G1 fl j (u₀ i) x*conj (α i j x))*((vA (-W2 φ ψ A x):ℝ):ℂ))∂(G3 fl)‖ₑ^2<=
 (∫⁻x,b x*lB (vA (-W1 φ ψ A x))∂(G3 fl))*∑i,∫⁻x,lB (Qf (M x) λj=>α i j x)*lB (vA (-W3 φ ψ A x))∂(G3 fl):=by
 have m1:∀W,P3 fl W->AEMeasurable (λx=>lB (vA (-W x))) (G3 fl):=by
  intro W hW;have h:=jM.comp_aemeasurable (dZ fl (cV fl (cU fl hW))).aemeasurable;exact ENNReal.measurable_ofReal.comp_aemeasurable h
 have mQ:∀i,Measurable λx=>Qf (M x) λj=>α i j x:=by
  intro i;unfold Qf;refine jM.comp (pZ _ λj _=>
   pZ _ λk _=>?_);exact((hC.meas j k).mul (hα i j)).mul (iG.measurable.comp (hα i k))
 have e3:∑i,∫⁻x,lB (Qf (M x) λj=>α i j x)*lB (vA (-W3 φ ψ A x))∂(G3 fl)=∫⁻x,lB (∑i,Qf (M x) λj=>α i j x)*lB (vA (-W3 φ ψ A x))∂(G3 fl):=by
  refine(aN3 (μ:=G3 fl) pJ
   (f:=λi x=>lB (Qf (M x) λj=>α i j x)*lB (vA (-W3 φ ψ A x)))
   λi _=>(mQ i).ennreal_ofReal.aemeasurable.mul (m1 _ hW3)).symm.trans ?_;refine aH2 ?_;filter_upwards[dW fl]with x hx;rw[mL λi _=>hC.nn x hx _,pP]
 rw[e3];refine(aD6 (wN _) 2).trans ?_;refine fB _ (hbm.aemeasurable.mul (m1 _ hW1)) ((pZ _ λi _=>mQ i).ennreal_ofReal.aemeasurable.mul (m1 _ hW3)) ?_;filter_upwards[dW fl]with x hx;have h2:=hPt x hx λi j=>α i j x;have h3:‖((χ x:ℝ):ℂ)‖ₑ<=1:=by
  rw[←ofReal_norm,iF,uZ (h0 x)];exact oS.2 (h1 x)
 have h4:‖((vA (-W2 φ ψ A x):ℝ):ℂ)‖ₑ^2=lB (vA (-W1 φ ψ A x))*lB (vA (-W3 φ ψ A x)):=by
  rw[←ofReal_norm,iF,uZ (vJ _).le,
   ←lR (vJ _).le,←lO (vJ _).le,
   ←vG,←vK];congr 2;simp only[W1,W2,W3];push_cast;ring
 rw[aF0,aF0,mul_pow,mul_pow,h4]
 calc
  ‖((χ x:ℝ):ℂ)‖ₑ^2*(‖∑i,∑j,G1 fl j (u₀ i) x*conj (α i j x)‖ₑ^2*
   (lB (vA (-W1 φ ψ A x))*lB (vA (-W3 φ ψ A x))))<=1^2*((b x*lB (∑i,Qf (M x) λj=>α i j x))*(lB (vA (-W1 φ ψ A x))*lB (vA (-W3 φ ψ A x)))):=by gcongr
  _=_:=by ring
theorem fL[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ](hCo:P9 fl):Q1 fl:=by
 intro K c φ M A hC hA r u₀ b B hu hum hL hbm hPt hB v hv;have hφ:=hC.sm;have hψ:=c.sm;have hW1:=cO fl hφ hψ A;have hW2:=cP fl hφ hψ A;have hW3:=cQ fl hφ hψ A;choose a ha1 ha2 using λi=>fJ fl hφ hψ A (hv i);let P:G->ℂ:=fl.U.indicator λx=>((vA (W2 φ c.ψ A x/2):ℝ):ℂ);have hPx:∀x∈fl.U,P x=((vA (W2 φ c.ψ A x/2):ℝ):ℂ):=λx hx=>
  xK hx _;have hPm:Measurable P:=dY fl (cV fl (eN fl hW2));let α:Fin r->Fin n->G->ℂ:=λi j x=>a i j x*P x;have hα:∀i j,Measurable (α i j):=λi j=>
  (Lp.stronglyMeasurable (a i j)).measurable.mul hPm;have hαe:∀i j,∀x∈fl.U,α i j x*((vA (-W2 φ c.ψ A x/2):ℝ):ℂ)=a i j x:=by
  intro i j x hx;simp only[α];rw[hPx x hx,mul_assoc,fF,mul_one]
 have hα2:∀i j,∀x∈fl.U,conj (α i j x)*((vA (-W2 φ c.ψ A x):ℝ):ℂ)=((vA (-W2 φ c.ψ A x/2):ℝ):ℂ)*conj (a i j x):=by
  intro i j x hx;have h:=hαe i j x hx
  generalize α i j x=z at h⊢
  rw[←h,map_mul,iN,fE];ring
 have hTc:=λi=>eG fl hφ hψ A (hv i);have hKi:=λi=>eH fl (hv i);have hTm:∀i,Measurable (Ts fl φ c.ψ A (v i)):=λi=>
  dX fl (hTc i) λx hx=>eF fl A λh=>hx ((hKi i).2 h);have hTL:∀i,P4 fl (Ts fl φ c.ψ A (v i)) (W1 φ c.ψ A)<⊤:=λi=>by
  rw[eJ,←L7];exact nM (eZ fl hφ hψ A (hv i)).2
 have core:∀i,∫⁻x,lB (Qf (M x) λj=>α i j x)*lB (vA (-W3 φ c.ψ A x))∂(G3 fl)<=lB (1+1/A)*P4 fl (Ts fl φ c.ψ A (v i)) (W1 φ c.ψ A):=by
  intro i;refine hCo K c φ M A hC hA (α i) (Ts fl φ c.ψ A (v i)) (hα i) (hTm i) (λj=>?_) (hTL i) (λθ hθ=>?_) (λθ hθ j k=>?_)
  ·have:P4 fl (α i j) (W2 φ c.ψ A)=‖a i j‖ₑ^2:=by
    rw[eJ,←eK];refine aH2 ?_;filter_upwards[dW fl]with x hx;rw[hαe i j x hx]
   rw[this];exact nM aE4
  ·rw[←ha2 i θ hθ];refine pF rfl λj _=>aC1 ?_;filter_upwards[dW fl]with x hx;rw[mul_assoc,hα2 i j x hx,mul_assoc]
  ·have e:∀j k,∫x,α i k x*G1 fl j θ x∂(G3 fl)=∫x,a i k x*(((vA (W2 φ c.ψ A x/2):ℝ):ℂ)*G1 fl j θ x)∂(G3 fl):=by
    intro j k;refine aC1 ?_;filter_upwards[dW fl]with x hx;simp only[α];rw[hPx x hx,mul_assoc]
   rw[e,e];exact ha1 i θ hθ j k
 have hχ:∀ν,P2 fl (λx=>((c.χ ν x:ℝ):ℂ)):=λν=>
  fG fl (c.χsm ν) (c.χc ν) (c.χU ν);have hθ:∀ν i,P2 fl (λx=>u₀ i x*((c.χ ν x:ℝ):ℂ)):=λν i=>
  eS fl (hu i) (hχ ν);let p:ℕ->Fin r->Fin n->G->ℂ:=λν i j x=>((c.χ ν x:ℝ):ℂ)*G1 fl j (u₀ i) x*((vA (-W2 φ c.ψ A x/2):ℝ):ℂ)*conj (a i j x);let q:ℕ->Fin r->Fin n->G->ℂ:=λν i j x=>u₀ i x*G1 fl j (λx=>((c.χ ν x:ℝ):ℂ)) x*((vA (-W2 φ c.ψ A x/2):ℝ):ℂ)*conj (a i j x);have ma:∀i j,MemLp (λx=>conj (a i j x)) 2 (G3 fl):=λi j=>
  MemLp.of_le (Lp.memLp (a i j)) (iG.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (a i j))) (oT λx=>(RCLike.norm_conj _).le);have ip:∀ν i j,Integrable (p ν i j) (G3 fl):=by
  intro ν i j;have h1:MemLp (λx=>((c.χ ν x:ℝ):ℂ)*G1 fl j (u₀ i) x*((vA (-W2 φ c.ψ A x/2):ℝ):ℂ)) 2 (G3 fl):=eD fl _ (hχ ν).2.1.isCompact (hχ ν).2.2
   (((cV fl (hχ ν).1).mul (cV fl (K4 fl j (cA fl (hu i))))).mul
     (cV fl (eM fl hW2)))
   λx hx=>by
    have:=image_eq_zero_of_notMem_tsupport hx;rw[this,aG9,aG9]
  exact h1.integrable_mul (ma i j)
 let g:Fin r->Fin n->G->ℝ:=λi j x=>
  ‖u₀ i x*((vA (-W1 φ c.ψ A x/2):ℝ):ℂ)‖*‖conj (a i j x)‖;have ig:∀i j,Integrable (g i j) (G3 fl):=by
  intro i j;have h1:MemLp (λx=>u₀ i x*((vA (-W1 φ c.ψ A x/2):ℝ):ℂ)) 2 (G3 fl):=by
   refine eQ fl (dZ fl ((cV fl (hu i)).mul (cV fl (eM fl hW1)))) ?_;rw[←eJ];exact hL i
  exact h1.norm.integrable_mul (ma i j).norm
 have qg:∀ν i j x,‖q ν i j x‖<=g i j x:=by
  intro ν i j x;have h1:‖G1 fl j (λx=>((c.χ ν x:ℝ):ℂ)) x‖<=vA (c.ψ x/2):=by
   refine(aD4 (wT _) (vJ _).le aB5).1 ?_;have h2:vA (c.ψ x/2)^2=vA (c.ψ x):=by
    rw[←vK];congr 1;push_cast;ring
   rw[h2];exact(oV (f:=λj=>‖G1 fl j (λx=>((c.χ ν x:ℝ):ℂ)) x‖^2) (λi _=>by positivity) (oX j)).trans (c.χd ν x)
  have h3:vA (-W1 φ c.ψ A x/2)=vA (c.ψ x/2)*vA (-W2 φ c.ψ A x/2):=by
   rw[←vG];congr 1;simp only[W1,W2];ring
  simp only[q,g];rw[zE,zE,zE,zE (u₀ i x),iF,iF,uZ (vJ _).le,uZ (vJ _).le,h3,
   ←mul_assoc];gcongr
 have aq:∀ν i j,AEStronglyMeasurable (q ν i j) (G3 fl):=λν i j=>
  (dZ fl (((cV fl (hu i)).mul (cV fl (K4 fl j (cA fl (hχ ν).1)))).mul (cV fl (eM fl hW2)))).mul (ma i j).1;have iq:∀ν i j,Integrable (q ν i j) (G3 fl):=λν i j=>
  (ig i j).mono' (aq ν i j) (oT (qg ν i j));have lq:Tendsto (λν=>∑i,∑j,∫x,q ν i j x∂(G3 fl)) atTop (𝓝 0):=by
  have h1:∀i j,Tendsto (λν=>∫x,q ν i j x∂(G3 fl)) atTop (𝓝 0):=by
   intro i j;have h2:=aN7 (F:=λν=>q ν i j) (f:=λ_=>(0:ℂ)) (g i j) (λν=>aq ν i j) (ig i j)
    (λν=>oT (qg ν i j)) (by
      filter_upwards[dW fl]with x hx;refine aH0.congr' ?_;filter_upwards[c.χe x hx]with ν hν;have h3:(λx=>((c.χ ν x:ℝ):ℂ))=ᶠ[𝓝 x]λ_=>1:=by
       filter_upwards[hν]with y hy;simp[hy]
      simp only[q];rw[dO fl j h3,dN,aA5,aG9,aG9]);simpa using h2
  have h4:=tendsto_finsetSum (pJ:Finset (Fin r)) λi _=>
   tendsto_finsetSum (pJ:Finset (Fin n)) λj _=>h1 i j;simpa using h4
 have split:∀ν,∑i,∫x,u₀ i x*((c.χ ν x:ℝ):ℂ)*conj (Ts fl φ c.ψ A (v i) x)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)∂(G3 fl)=∑i,∑j,∫x,p ν i j x∂(G3 fl)+∑i,∑j,∫x,q ν i j x∂(G3 fl):=by
  intro ν;rw[←pU];refine pF rfl λi _=>?_;rw[←ha2 i _ (hθ ν i),←pU];refine pF rfl λj _=>?_;rw[←aJ8 (ip ν i j) (iq ν i j)];refine aC1 (oT λx=>?_);simp only[p,q];rw[dG fl j (bZ fl (hu i)) (bZ fl (hχ ν).1)];ring
 have lI:Tendsto (λν=>∑i,∫x,u₀ i x*((c.χ ν x:ℝ):ℂ)*conj (Ts fl φ c.ψ A (v i) x)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)∂(G3 fl)) atTop
  (𝓝 (∑i,∫x,u₀ i x*conj (Ts fl φ c.ψ A (v i) x)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)∂(G3 fl))):=by
  refine tendsto_finsetSum _ λi _=>?_;have cT:=iG.comp_continuousOn (hTc i);have i0:Integrable (λx=>u₀ i x*conj (Ts fl φ c.ψ A (v i) x)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)) (G3 fl):=eA fl _ (hKi i).1 (hKi i).2 (((cV fl (hu i)).mul cT).mul (cV fl (cU fl hW1)))
   λx hx=>by rw[eF fl A hx,zN,aA5,aG9]
  refine aN7 _ (λν=>dZ fl ((((cV fl (hu i)).mul (cV fl (hχ ν).1)).mul cT).mul (cV fl (cU fl hW1)))) i0.norm (λν=>oT λx=>?_) ?_
  ·have h1:‖((c.χ ν x:ℝ):ℂ)‖<=1:=by
    rw[iF,uZ (c.χ0 ν x)];exact c.χ1 ν x
   have h2:u₀ i x*((c.χ ν x:ℝ):ℂ)*conj (Ts fl φ c.ψ A (v i) x)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)=((c.χ ν x:ℝ):ℂ)*(u₀ i x*conj (Ts fl φ c.ψ A (v i) x)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)):=by ring
   rw[h2,zE];exact aF5 (wT _) h1
  ·filter_upwards[dW fl]with x hx;refine aH0.congr' ?_;filter_upwards[c.χe x hx]with ν hν;have h3:c.χ ν x=1:=hν.self_of_nhds;rw[h3,iU,mul_one]
 have lp:Tendsto (λν=>∑i,∑j,∫x,p ν i j x∂(G3 fl)) atTop
  (𝓝 (∑i,∫x,u₀ i x*conj (Ts fl φ c.ψ A (v i) x)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)∂(G3 fl))):=by
  have h1:=lI.sub lq;rw[xF]at h1;refine h1.congr λν=>?_;rw[split ν,add_sub_cancel_right]
 have hfin:∀ν,‖∑i,∑j,∫x,p ν i j x∂(G3 fl)‖ₑ^2<=B*lB (1+1/A)*∑i,P4 fl (Ts fl φ c.ψ A (v i)) (W1 φ c.ψ A):=by
  intro ν;have e:∑i,∑j,∫x,p ν i j x∂(G3 fl)=∫x,((c.χ ν x:ℝ):ℂ)*((∑i,∑j,G1 fl j (u₀ i) x*conj (α i j x))*((vA (-W2 φ c.ψ A x):ℝ):ℂ))∂(G3 fl):=by
   rw[pF rfl λi _=>(aL0 _ λj _=>ip ν i j).symm,
    ←aL0 _ λi _=>aK9 _ λj _=>ip ν i j];refine aC1 ?_;filter_upwards[dW fl]with x hx;rw[pP,pO];refine pF rfl λi _=>?_;rw[pP,pO];refine pF rfl λj _=>?_;rw[mul_assoc (G1 fl j (u₀ i) x),hα2 i j x hx];simp only[p];ring
  rw[e];refine(fK fl hW1 hW3 hC hbm hPt hα (c.χ0 ν) (c.χ1 ν)).trans ?_;refine(aD0 hB (pG λi _=>core i)).trans (yV ?_);rw[←pO,mul_assoc]
 exact le_of_tendsto' (((lK 2).comp xB).continuousAt.tendsto.comp lp) hfin
end
section
lemma fM{h:ℝ->ℝ}(hc:Continuous h)(h0:∀t,0<=h t){c a b t m:ℝ}(hca:c<=a)(hab:a<=b)(hbt:b<=t)(hm:∀s∈Icc a b,m<=h s):(b-a)*m<=∫s in c..t,h s:=by
 have i:∀x y,IntervalIntegrable h volume x y:=λx y=>hc.intervalIntegrable x y;have e1:=intervalIntegral.integral_add_adjacent_intervals (i c a) (i a b);have e2:=intervalIntegral.integral_add_adjacent_intervals (i c b) (i b t);have p1:0<=∫s in c..a,h s:=intervalIntegral.integral_nonneg hca λs _=>h0 s;have p2:0<=∫s in b..t,h s:=intervalIntegral.integral_nonneg hbt λs _=>h0 s;have p3:∫_ in a..b,m<=∫s in a..b,h s:=intervalIntegral.integral_mono_on hab (by simp) (i a b) hm;rw[intervalIntegral.integral_const,xG]at p3;linarith
lemma fN{h:ℝ->ℝ}(hs:ContDiff ℝ ∞ h)(c:ℝ):ContDiff ℝ ∞ (λt=>∫s in c..t,h s)/\∀t,HasDerivAt (λt=>∫s in c..t,h s) (h t) t:=by
 have d:∀t,HasDerivAt (λt=>∫s in c..t,h s) (h t) t:=λt=>
  (hs.continuous.integral_hasStrictDerivAt c t).hasDerivAt;refine⟨contDiff_infty_iff_deriv.2 ⟨λt=>(d t).differentiableAt,?_⟩,d⟩;have:deriv (λt=>∫s in c..t,h s)=h:=funext λt=>(d t).deriv;rw[this];exact hs
lemma fO(f:ℕ->ℝ)(c:ℝ):∃p p1 p2:ℝ->ℝ,ContDiff ℝ ∞ p/\ContDiff ℝ ∞ p1/\(∀t,HasDerivAt p (p1 t) t)/\(∀t,HasDerivAt p1 (p2 t) t)/\(∀t,0<=p t)/\(∀t,0<=p1 t)/\(∀t,0<=p2 t)/\(∀t,t<=c->p t=0)/\∀(k:ℕ)t,c+1+k<=t->f k<=p t:=by
 let T:ℝ->Set ℝ:=λy=>{z| 0<=z/\(y<=c->z=0)/\∀k:ℕ,c+1/4+k<=y->8*|f k|<=z};have hT:∀y,Convex ℝ (T y):=by
  intro y z hz w hw a b ha hb hab;refine⟨?_,λh=>?_,λk hk=>?_⟩
  ·have:=yS ha hz.1;have:=yS hb hw.1;simp only[xG];linarith
  ·simp[hz.2.1 h,hw.2.1 h]
  ·have h1:=yZ (hz.2.2 k hk) ha;have h2:=yZ (hw.2.2 k hk) hb;have h3:8*|f k|=a*(8*|f k|)+b*(8*|f k|):=by rw[←add_mul,hab,one_mul]
   simp only[xG];linarith
 have hloc:∀x:ℝ,∃z:ℝ,∀ᶠy in 𝓝 x,z∈T y:=by
  intro x;rcases le_or_gt x c with hx| hx
  ·refine⟨0,?_⟩;filter_upwards[eventually_lt_nhds (show x<c+1/4 by linarith)]with y hy;refine⟨le_rfl,λ_=>rfl,λk hk=>?_⟩;have:(0:ℝ)<=k:=k.cast_nonneg;linarith
  ·refine⟨∑i∈pK ⌈x+1-c⌉₊,8*|f i|,?_⟩;filter_upwards[eventually_gt_nhds hx,eventually_lt_nhds (show x<x+1 by linarith)]
    with y hy hy';refine⟨pH λi _=>by positivity,λh=>absurd h (not_le.2 hy),
    λk hk=>?_⟩;have h1:(k:ℝ)< ⌈x+1-c⌉₊:=lt_of_lt_of_le (by linarith) (Nat.le_ceil _);exact oV (f:=λi=>8*|f i|) (λi _=>by positivity) (pR.2 (by exact_mod_cast h1))
 obtain⟨g,hg⟩:=exists_contMDiffMap_forall_mem_convex_of_local_const (n:=(⊤:ℕ∞)) 𝓘(ℝ,ℝ) hT hloc;have gs:ContDiff ℝ ∞ (g:ℝ->ℝ):=g.contMDiff.contDiff;have g0:∀t,0<=g t:=λt=>(hg t).1;obtain⟨s1,d1⟩:=fN gs c;let q:ℝ->ℝ:=λt=>∫s in c..t,g s;have qz:∀t,t<=c->q t=0:=by
  intro t ht;have:EqOn (g:ℝ->ℝ) (λ_=>0) (uIcc c t):=λs hs=>by
   rw[uIcc_of_ge ht]at hs;exact(hg s).2.1 hs.2
  simp only[q];rw[intervalIntegral.integral_congr this];simp
 have q0:∀t,0<=q t:=by
  intro t;rcases le_or_gt t c with h| h
  ·rw[qz t h]
  ·exact intervalIntegral.integral_nonneg h.le λs _=>g0 s
 obtain⟨s2,d2⟩:=fN s1 c;have pz:∀t,t<=c->∫s in c..t,q s=0:=by
  intro t ht;have:EqOn q (λ_=>0) (uIcc c t):=λs hs=>by
   rw[uIcc_of_ge ht]at hs;exact qz s hs.2
  rw[intervalIntegral.integral_congr this];simp
 refine⟨λt=>∫s in c..t,q s,q,g,s2,s1,d2,d1,λt=>?_,q0,g0,pz,
  λk t ht=>?_⟩
 ·rcases le_or_gt t c with h| h
  ·exact(pz t h).ge
  ·exact intervalIntegral.integral_nonneg h.le λs _=>q0 s
 ·have hk:(0:ℝ)<=k:=k.cast_nonneg;have h1:∀s∈Icc (c+1/2+k) (c+1+k),2*|f k|<=q s:=by
   intro s hs;have:=fM gs.continuous g0 (c:=c) (a:=c+1/4+k) (b:=c+1/2+k) (t:=s) (m:=8*|f k|) (by linarith) (by linarith) hs.1 λr hr=>(hg r).2.2 k hr.1;simp only[q];linarith
  have:=fM s1.continuous q0 (c:=c) (a:=c+1/2+k) (b:=c+1+k) (t:=t) (m:=2*|f k|) (by linarith) (by linarith) ht h1;have h3:=le_abs_self (f k);simp only[q]at this⊢;linarith
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma fP{φ:G->ℝ}(hφ:P3 fl φ){p p1 p2:ℝ->ℝ}(h1:∀t,HasDerivAt p (p1 t) t)(h2:∀t,HasDerivAt p1 (p2 t) t)(hp1:∀t,0<=p1 t)(hp2:∀t,0<=p2 t)(s1:ContDiff ℝ ∞ p1){x:G}(hx:x∈fl.U)(v:Fin n->ℂ)(hL:0<=Lv fl φ x v):0<=Lv fl (λq=>p (φ q)) x v:=by
 have a:∀k,G1 fl k (λq=>((p (φ q):ℝ):ℂ))=
  λq=>G1 fl k (λq=>((φ q:ℝ):ℂ)) q*((p1 (φ q):ℝ):ℂ):=by
  intro k;funext q;by_cases hq:q∈fl.U
  ·exact(dF fl hφ hq (h1 _) k).1
  ·simp[cY fl hq]
 have e:∀j k,G0 fl j (G1 fl k (λq=>((p (φ q):ℝ):ℂ))) x=G0 fl j (G1 fl k (λq=>((φ q:ℝ):ℂ))) x*((p1 (φ x):ℝ):ℂ)-G1 fl k (λq=>((φ q:ℝ):ℂ)) x*G0 fl j (λq=>((φ q:ℝ):ℂ)) x*(-((p2 (φ x):ℝ):ℂ)):=by
  intro j k;rw[a k,dH fl j (K4 fl k (cA fl hφ)) (bZ fl (cN fl hφ s1)),(dF fl hφ hx (h2 _) j).2];ring
 have w:∑k,G1 fl k (λq=>((φ q:ℝ):ℂ)) x*conj (v k)=conj (∑k,G0 fl k (λq=>((φ q:ℝ):ℂ)) x*v k):=by
  rw[map_sum];refine pF rfl λk _=>?_;rw[map_mul,dP fl k hφ]
 unfold Lv at hL⊢;simp only[e];rw[F4,w,jF,jL,jK,←Complex.ofReal_neg,
  ←jJ,iS];have h3:=yS hL (hp1 (φ x));have h4:=yS (Complex.normSq_nonneg (∑k,G0 fl k (λq=>((φ q:ℝ):ℂ)) x*v k)) (hp2 (φ x));linarith
theorem fQ[T2Space G](hI:Q5 fl):Q2 fl:=by
 intro K hK hKU;have hs:Q4 fl fl.s:=⟨fl.hols,fl.bdds⟩;have S0:∀x,0<=Q3 fl.s x:=λx=>mS;have S1:∀x,0<1+Q3 fl.s x:=λx=>by linarith[S0 x]
 obtain⟨L,hLd⟩:∃L:G->ℝ,L=λx=>vB (1+Q3 fl.s x):=⟨_,rfl⟩;have Ls:P3 fl L:=hLd▸hI.logsm fl.s hs 1 yQ λx _=>S1 x;have Ll:∀x∈fl.U,∀v,0<=Lv fl L x v:=hLd▸hI.lognn fl.s hs 1 yQ λx _=>S1 x;have Lc:=cX fl Ls;have hex:∀R:ℝ,∃C,IsCompact C/\C⊆fl.U/\∀x∈fl.U,L x<=R->x∈C:=by
  intro R;obtain⟨C,hC,hCU,h⟩:=fl.exh (uO (vA R));refine⟨C,hC,hCU,λx hx hL=>h ⟨hx,?_⟩⟩;obtain⟨W,-,hxW,c,hc⟩:=fl.bdds x hx;have ne:Sq fl.s x≠⊤:=aB6 lM (hc x hxW);have h1:1+Q3 fl.s x<=vA R:=(Real.log_le_iff_le_exp (S1 x)).1 (by simpa only[hLd]using hL);change Sq fl.s x<=lB (vA R);rw[←nF ne];refine lP ?_;have:Q3 fl.s x=(Sq fl.s x).toReal:=rfl;linarith
 obtain⟨c,hc⟩:∃c,∀x∈K,L x<=c:=by
  obtain⟨c,hc⟩:=(hK.image_of_continuousOn (Lc.mono hKU)).bddAbove;exact⟨c,λx hx=>hc (xX _ hx)⟩
 choose C hC hCU hCL using hex;obtain⟨χ,hχ⟩:∃χ:ℕ->G->ℝ,χ=λ(ν:ℕ)=>
  fl.U.indicator λx=>vE (c+2+ν-L x):=⟨_,rfl⟩;have χU:∀ν,∀x∈fl.U,χ ν x=vE (c+2+ν-L x):=λν x hx=>by
  rw[hχ];exact xK hx _
 have χz:∀ν,∀x,x∉fl.U->χ ν x=0:=λν x hx=>by
  rw[hχ];exact xL hx _
 have χs:∀ν,P3 fl (χ ν):=by
  intro ν;refine cM fl λx hx=>?_;have h1:=cL fl (cN fl Ls (f:=λt=>vE (c+2+ν-t)) ((vE.contDiff (n:=⊤)).comp (aL6.sub aL8))) hx;refine h1.congr_of_eventuallyEq ?_;filter_upwards[(I7 fl hx).eventually (fl.isOpen.mem_nhds hx)]with q hq;exact χU ν _ hq
 have sup:∀ν:ℕ,tsupport (χ ν)⊆C (c+2+ν):=λν=>
  aA1 (λx hx=>by
   by_cases hxU:x∈fl.U
   ·refine hCL _ x hxU ?_;by_contra h;refine hx ?_;rw[χU ν x hxU];exact vE.zero_of_nonpos (by linarith[not_le.1 h])
   ·exact absurd (χz ν x hxU) hx) (hC _).isClosed;have supc:∀ν:ℕ,tsupport (λq=>((χ ν q:ℝ):ℂ))⊆C (c+2+ν):=λν=>
  aA1 (λx hx=>sup ν (subset_tsupport _ λh=>hx (by simp[h]))) (hC _).isClosed;have one:∀(ν:ℕ)x,x∈fl.U->L x<c+1+ν->χ ν=ᶠ[𝓝 x]λ_=>1:=by
  intro ν x hx h;filter_upwards[(Lc.continuousAt (fl.isOpen.mem_nhds hx)).eventually (eventually_lt_nhds h),fl.isOpen.mem_nhds hx]with y hy hyU;rw[χU ν y hyU];exact vE.one_of_one_le (by linarith)
 have Φb:∀ν:ℕ,∃F,∀x∈C (c+2+ν),∑j,‖G1 fl j (λq=>((χ ν q:ℝ):ℂ)) x‖^2<=F:=by
  intro ν;have:ContinuousOn (λx=>∑j,‖G1 fl j (λq=>((χ ν q:ℝ):ℂ)) x‖^2) fl.U:=continuousOn_finsetSum _ λj _=>((cV fl (K4 fl j (cA fl (χs ν)))).norm.pow 2);obtain⟨F,hF⟩:=((hC (c+2+ν)).image_of_continuousOn (this.mono (hCU _))).bddAbove;exact⟨F,λx hx=>hF (xX _ hx)⟩
 choose F hF using Φb;obtain⟨p,p1,p2,ps,ps1,d1,d2,p0,q0,r0,pz,pg⟩:=fO F c;exact⟨{
  ψ:=λx=>p (L x)
  sm:=cN fl Ls ps
  nn:=λx=>p0 _
  zero:=λx hx=>pz _ (hc x hx)
  levi:=λx hx v=>fP fl Ls d1 d2 q0 r0 ps1 hx v (Ll x hx v)
  χ:=χ
  χsm:=χs
  χ0:=λν x=>by
   by_cases hx:x∈fl.U
   ·rw[χU ν x hx];exact vE.nonneg _
   ·rw[χz ν x hx]
  χ1:=λν x=>by
   by_cases hx:x∈fl.U
   ·rw[χU ν x hx];exact vE.le_one _
   ·rw[χz ν x hx];exact yQ
  χc:=λν=>(hC _).of_isClosed_subset (isClosed_tsupport _) (sup ν)
  χU:=λν=>(sup ν).trans (hCU _)
  χe:=λx hx=>by
   obtain⟨N,hN⟩:=exists_nat_gt (L x-c-1);filter_upwards[aG5 N]with ν hν;have:(N:ℝ)<=ν:=by exact_mod_cast hν
   exact one ν x hx (by linarith)
  χd:=λν x=>by
   have ex:=(vJ (p (L x))).le;by_cases hx:x∈fl.U
   ·rcases lt_or_ge (L x) (c+1+ν)with h| h
    ·have h1:(λq=>((χ ν q:ℝ):ℂ))=ᶠ[𝓝 x]λ_=>1:=by
      filter_upwards[one ν x hx h]with y hy;simp[hy]
     have h2:∀j,G1 fl j (λq=>((χ ν q:ℝ):ℂ)) x=0:=λj=>by rw[dO fl j h1,dN]
     simpa[h2]using ex
    ·by_cases hC':x∈C (c+2+ν)
     ·have h1:=hF ν x hC';have h2:=pg ν (L x) h;have h3:=Real.add_one_le_exp (p (L x));linarith
     ·have h2:∀j,G1 fl j (λq=>((χ ν q:ℝ):ℂ)) x=0:=λj=>
       dU fl j λh=>hC' (supc ν h);simpa[h2]using ex
   ·simpa[cY fl hx]using ex}⟩
lemma fR{φ ψ:G->ℝ}(hφ:P3 fl φ)(hψ:P3 fl ψ)(A:ℝ){K:Set G}(h0:∀x∈K,ψ x=0)(hKU:K⊆fl.U){η:Fin n->G->ℂ}(hη:∀j,P2 fl (η j))(hK:∀j,tsupport (η j)⊆interior K)(x:G):Ts fl φ ψ A (λj x=>((vA (φ x):ℝ):ℂ)*conj (η j x)) x=
 -(((vA (φ x):ℝ):ℂ)*conj (Dv fl η x))/\(Dv fl η x≠0->W1 φ ψ A x=φ x):=by
 by_cases hx:x∈interior K
 ·have h1:ψ x=0:=h0 x (yM hx);refine⟨?_,λ_=>by simp[W1,h1]⟩;have hev:(λq=>((W2 φ ψ A q:ℝ):ℂ))=ᶠ[𝓝 x]λq=>((φ q:ℝ):ℂ):=by
   filter_upwards[yJ.mem_nhds hx]with y hy;simp[W2,h0 y (yM hy)]
  have hD:∀j,G0 fl j (λq=>((W2 φ ψ A q:ℝ):ℂ)) x=G0 fl j (λq=>((φ q:ℝ):ℂ)) x:=λj=>by
   apply(starRingEnd ℂ).injective;rw[dP fl j (cP fl hφ hψ A),dP fl j hφ,dO fl j hev]
  have hj:∀j,K5 fl (W2 φ ψ A) j (λx=>((vA (φ x):ℝ):ℂ)*conj (η j x)) x=((vA (φ x):ℝ):ℂ)*conj (G1 fl j (η j) x):=λj=>by
   rw[K5,hD,dH fl j (bZ fl (cN fl hφ vD)) (bZ fl (cH fl (hη j).1)),dJ fl j (bZ fl (hη j).1),(dF fl hφ (hKU (yM hx)) (vL _) j).2];ring
  simp only[Ts,hj,h1,Dv,map_sum,←pO];simp
 ·have hz:∀j,x∉tsupport (η j):=λj h=>hx (hK j h);have hD:Dv fl η x=0:=pA λj _=>dU fl j (hz j);refine⟨?_,λh=>absurd hD h⟩;have h2:x∉⋃j,tsupport (λx=>((vA (φ x):ℝ):ℂ)*conj (η j x)):=by
   simp only[aC4,not_exists];intro j h;have h3:qK (λx=>((vA (φ x):ℝ):ℂ)*conj (η j x))⊆qK (η j):=λy hy h2=>hy (by simp[show η j y=0 from h2]);exact hz j (aE6 h3 h)
  rw[hD,eF fl A h2];simp
theorem fS[T2Space G](hP:Q1 fl)(hE:Q2 fl):Q8 fl:=by
 intro φ M hC r u₀ b B hu hum hL hbm hPt hB η hη;have:LocallyCompactSpace G:=iC (V n) G;have cS:IsCompact (⋃i,⋃j,tsupport (η i j)):=aN0 λi=>aN0 λj=>(hη i j).2.1.isCompact;obtain⟨K,hK,hSK,hKU⟩:=exists_compact_between cS fl.isOpen (aN1 λi=>aN1 λj=>(hη i j).2.2);have hS:∀i j,tsupport (η i j)⊆interior K:=λi j=>
  (subset_iUnion_of_subset i (subset_iUnion (λj=>tsupport (η i j)) j)).trans hSK;obtain⟨c⟩:=hE K hK hKU;have key:∀A:ℝ,1<=A->‖∑i,∫x,u₀ i x*Dv fl (η i) x∂(G3 fl)‖ₑ^2<=B*(∑i,∫⁻x,‖Dv fl (η i) x‖ₑ^2*lB (vA (φ x))∂(G3 fl))*lB (1+1/A):=by
  intro A hA;have hE1:∀x,lB (vA (-W1 φ c.ψ A x))<=lB (vA (-φ x)):=λx=>by
   have:0<=A*c.ψ x^2:=yS (by linarith) (aA8 _);refine lP (vM.2 ?_);simp only[W1];linarith
  have hT:=λi=>fR fl hC.sm c.sm A c.zero hKU (hη i) (hS i);have h1:=hP K c φ M A hC hA r u₀ b B hu hum (λi=>(xJ λx=>aB8 (hE1 x) _).trans_lt (hL i)) hbm hPt ((xJ λx=>aB8 (hE1 x) _).trans hB) (λi j x=>((vA (φ x):ℝ):ℂ)*conj (η i j x)) (λi j=>eS fl (cN fl hC.sm vD) (eT fl (hη i j)));have h2:∀i,∫x,u₀ i x*conj (Ts fl φ c.ψ A (λj x=>((vA (φ x):ℝ):ℂ)*conj (η i j x)) x)*((vA (-W1 φ c.ψ A x):ℝ):ℂ)∂(G3 fl)=
   -∫x,u₀ i x*Dv fl (η i) x∂(G3 fl):=λi=>by
   rw[←aL4];refine aC1 (oT λx=>?_);simp only[(hT i x).1];by_cases h:Dv fl (η i) x=0
   ·simp[h]
   ·rw[(hT i x).2 h];have:((vA (φ x):ℝ):ℂ)*((vA (-φ x):ℝ):ℂ)=1:=by
     rw[←jJ,←vG];simp
    simp only[map_neg,map_mul,iN,iR];linear_combination (-(u₀ i x*Dv fl (η i) x))*this
  have h3:∀i,P4 fl (Ts fl φ c.ψ A (λj x=>((vA (φ x):ℝ):ℂ)*conj (η i j x))) (W1 φ c.ψ A)=∫⁻x,‖Dv fl (η i) x‖ₑ^2*lB (vA (φ x))∂(G3 fl):=λi=>by
   refine xE λx=>?_;rw[(hT i x).1];by_cases h:Dv fl (η i) x=0
   ·simp[h]
   ·have e1:‖((vA (φ x):ℝ):ℂ)‖ₑ=lB (vA (φ x)):=by rw[←ofReal_norm,iF,uZ (vJ _).le]
    rw[(hT i x).2 h,enorm_neg,aF0,mul_pow,RCLike.enorm_conj,e1];have:lB (vA (φ x))*lB (vA (-φ x))=1:=by
     rw[←lO (vJ _).le,←vG];simp
    calc
     _=‖Dv fl (η i) x‖ₑ^2*lB (vA (φ x))*
      (lB (vA (φ x))*lB (vA (-φ x))):=by ring
     _=_:=by rw[this,mul_one]
  simp only[h2,h3,qA,enorm_neg]at h1;rwa[aN8]at h1
 have h4:Tendsto (λm:ℕ=>B*(∑i,∫⁻x,‖Dv fl (η i) x‖ₑ^2*lB (vA (φ x))∂(G3 fl))*lB (1+1/((m:ℝ)+1))) atTop (𝓝 (B*(∑i,∫⁻x,‖Dv fl (η i) x‖ₑ^2*lB (vA (φ x))∂(G3 fl))*lB (1+0))):=ENNReal.Tendsto.const_mul (oK (aN9.const_add 1)) (tW (by simp));have h5:=ge_of_tendsto h4 (oT λm:ℕ=>key ((m:ℝ)+1)
  (by have:(0:ℝ)<= m:=tV m;linarith));simpa using h5
open scoped InnerProductSpace
lemma fT(z:ℂ):‖z‖ₑ^2=lB (‖z‖^2):=by rw[←ofReal_norm,lR (wT _)]
lemma fU{φ1 φ2:G->ℝ}(h1:P3 fl φ1)(h2:P3 fl φ2)(N:ℝ):P3 fl (λx=>N*φ1 x+φ2 x)/\∀x∈fl.U,∀v,Lv fl (λx=>N*φ1 x+φ2 x) x v=N*Lv fl φ1 x v+Lv fl φ2 x v:=by
 have h3:G2 fl ∞ λq=>((φ1 q:ℝ):ℂ)*(N:ℂ):=cG fl h1 (dL fl _);have h4:P3 fl (λx=>N*φ1 x+φ2 x):=cM fl λx hx=>(zF.mul (cL fl h1 hx)).add (cL fl h2 hx);refine⟨h4,λx hx v=>?_⟩;have e1:∀k,G1 fl k (λq=>((N*φ1 q+φ2 q:ℝ):ℂ))=λq=>
  G1 fl k (λq=>((φ1 q:ℝ):ℂ)) q*(N:ℂ)+G1 fl k (λq=>((φ2 q:ℝ):ℂ)) q:=by
  intro k;funext y;have e2:(λq=>((N*φ1 q+φ2 q:ℝ):ℂ))=
   λq=>((φ1 q:ℝ):ℂ)*(N:ℂ)+((φ2 q:ℝ):ℂ):=by
   funext q;push_cast;ring
  rw[←dP fl k h4,e2,dK fl k (bZ fl h3) (bZ fl h2),dH fl k (bZ fl h1) (dL fl _),dM,map_add,map_add,map_mul,dP fl k h1,dP fl k h2];simp
 have e3:∀j k,G0 fl j (G1 fl k (λq=>((N*φ1 q+φ2 q:ℝ):ℂ))) x=G0 fl j (G1 fl k (λq=>((φ1 q:ℝ):ℂ))) x*(N:ℂ)+G0 fl j (G1 fl k (λq=>((φ2 q:ℝ):ℂ))) x:=by
  intro j k;have s1:=K4 fl k (cA fl h1);have s2:=K4 fl k (cA fl h2);rw[e1,dK fl j (cG fl s1 (dL fl _)) s2,dH fl j s1 (dL fl _),dM,aA5,zV]
 have e4:∑j,∑k,G0 fl j (G1 fl k (λq=>((N*φ1 q+φ2 q:ℝ):ℂ))) x*v j*conj (v k)=(N:ℂ)*(∑j,∑k,G0 fl j (G1 fl k (λq=>((φ1 q:ℝ):ℂ))) x*v j*conj (v k))+∑j,∑k,G0 fl j (G1 fl k (λq=>((φ2 q:ℝ):ℂ))) x*v j*conj (v k):=by
  simp only[e3,pO,←pU];refine pF rfl λj _=>pF rfl λk _=>?_;ring
 rw[Lv,e4,jG,jH];rfl
noncomputable def fV{J:ℕ}(t:Fin J->G->ℂ)(x:G)(j k:Fin n):ℂ:=(∑i,G0 fl j (t i) x*conj (G0 fl k (t i) x))*(((1+∑i,‖t i x‖^2)^2:ℝ):ℂ)⁻¹
lemma fW{J:ℕ}(t:Fin J->G->ℂ)(x:G)(v:Fin n->ℂ):Qf (fV fl t x) v=(∑i,‖∑j,G0 fl j (t i) x*v j‖^2)/(1+∑i,‖t i x‖^2)^2:=by
 have h:∑j,∑k,fV fl t x j k*v j*conj (v k)=(((∑i,‖∑j,G0 fl j (t i) x*v j‖^2)/(1+∑i,‖t i x‖^2)^2:ℝ):ℂ):=by
  have h1:∀i,((‖∑j,G0 fl j (t i) x*v j‖^2:ℝ):ℂ)=∑j,∑k,G0 fl j (t i) x*v j*(conj (G0 fl k (t i) x)*conj (v k)):=by
   intro i;rw[Complex.ofReal_pow,←iQ,map_sum,pS];simp only[map_mul]
  rw[aD1,jJ,Complex.ofReal_sum,jN];simp only[h1,fV,pP];rw[pT]
  conv_rhs=>rw[pT]
  rw[pT];refine pF rfl λj _=>?_;rw[pT];refine pF rfl λi _=>pF rfl λk _=>?_;ring
 rw[Qf,h,iS]
lemma fX[BorelSpace G](hI:Q5 fl){a:ℕ->G->ℂ}(ha:Q4 fl a){J:ℕ}{t:Fin J->G->ℂ}(ht:∀j,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (t j) fl.U)(N:ℕ){ε:ℝ}
 (hε:0<ε):P8 fl (λx=>(N:ℝ)*vB (ε+Q3 a x)+vB (1+∑i,‖t i x‖^2)) (fV fl t):=by
 have p:∀x∈fl.U,0<ε+Q3 a x:=λx _=>
  aO0 hε mS;have h1:=hI.logsm a ha ε hε.le p;have h2:P3 fl (λx=>vB (1+∑i,‖t i x‖^2)):=O0 fl 1 one_pos t ht;obtain⟨h3,h4⟩:=fU fl h1 h2 N;have cD:∀i j,Measurable (G0 fl j (t i)):=λi j=>
  dX fl (cV fl (K3 fl j (cA fl (N8 fl (ht i))))) λx hx=>cZ fl hx j;have ct:ContinuousOn (λx=>(((1+∑i,‖t i x‖^2)^2:ℝ):ℂ)) fl.U:=iW.comp_continuousOn ((aI2.add (continuousOn_finsetSum _ λi _=>((cV fl (N8 fl (ht i))).norm.pow 2))).pow 2);refine⟨h3,λj k=>?_,λx _ v=>?_,λx hx v=>?_⟩
 ·have e:(λx=>fV fl t x j k)=λx=>
   (∑i,G0 fl j (t i) x*conj (G0 fl k (t i) x))*(fl.U.indicator (λx=>(((1+∑i,‖t i x‖^2)^2:ℝ):ℂ)) x)⁻¹:=by
   funext x;by_cases hx:x∈fl.U
   ·rw[xK hx,fV]
   ·simp[fV,cZ fl hx]
  rw[e];exact(Finset.measurable_sum _ λi _=>(cD i j).mul (iG.measurable.comp (cD i k))).mul (dY fl ct).inv
 ·rw[fW];positivity
 ·rw[h4 x hx v,fW];have h5:=hI.lognn a ha ε hε.le p x hx v;have h6:=N9 fl 1 one_pos t ht hx v;rw[one_mul]at h6;exact h6.trans (le_add_of_nonneg_left (yS (tV N) h5))
lemma fY{F J:G->ℂ}(hF:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) F fl.U)(hJ:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) J fl.U)(h0:∀x∈fl.U,J x≠0):G2 fl ∞ (λx=>F x/J x)/\∀x∈fl.U,∀j,G1 fl j (λx=>F x/J x) x=0:=by
 have h1:∀x∈fl.U,(J∘(F7 fl x).symm) (fl.g x)≠0:=λx hx=>by
  rw[qG,I6 fl hx];exact h0 x hx
 refine⟨λx hx=>((N8 fl hF x hx).mul ((N8 fl hJ x hx).inv (h1 x hx))).congr_of_eventuallyEq (oT λq=>aD1 _ _),
  λx hx j=>?_⟩;have h2:∀{f:G->ℂ},MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) f fl.U->DifferentiableAt ℂ (f∘(F7 fl x).symm) (fl.g x):=λhf=>
  (N7 fl hf hx).differentiableAt (J7 fl hx);have e:(λx=>F x/J x)∘(F7 fl x).symm=(F∘(F7 fl x).symm)*(J∘(F7 fl x).symm)⁻¹:=funext λq=>aD1 _ _;rw[K7 fl j _ hx,e];exact N6 j _ _ ((h2 hF).mul ((h2 hJ).inv (h1 x hx)))
lemma fZ{J:ℕ}{t:Fin J->G->ℂ}{χ:G->ℝ}(hχ:P3 fl χ){f:G->ℂ}(hf:G2 fl ∞ f)(hf0:∀x∈fl.U,∀j,G1 fl j f x=0){C T:ℝ≥0}{S:Set G}(hS:∀x∈S,1+∑i,‖t i x‖^2<=T)(h0:∀x∈fl.U,x∉S->∀j,G1 fl j (λq=>((χ q:ℝ):ℂ)) x=0)
 (h1:∀x∈fl.U,∀v:Fin n->ℂ,‖∑j,G1 fl j (λq=>((χ q:ℝ):ℂ)) x*conj (v j)‖^2<=C*∑i,‖∑j,G0 fl j (t i) x*v j‖^2):
 Q0 fl (fV fl t) (λ_:Fin 1=>λx=>((χ x:ℝ):ℂ)*f x) (S.indicator λx=>((C*T^2:ℝ≥0):ENNReal)*‖f x‖ₑ^2):=by
 intro x hx v;have e:∀j,G1 fl j (λx=>((χ x:ℝ):ℂ)*f x) x=G1 fl j (λq=>((χ q:ℝ):ℂ)) x*f x:=λj=>by rw[dG fl j (bZ fl hχ) (bZ fl hf),hf0 x hx,aA5,zV]
 simp only[qB,qC,e];by_cases hxS:x∈S
 ·rw[xK hxS];have e2:∑j,G1 fl j (λq=>((χ q:ℝ):ℂ)) x*f x*conj (v default j)=f x*∑j,G1 fl j (λq=>((χ q:ℝ):ℂ)) x*conj (v default j):=by
   rw[pO];exact pF rfl λj _=>by ring
  rw[e2,aF0,mul_pow,mul_comm,aN8];gcongr;rw[fT,fW,←mH,←lO (tK _)];refine lP ((h1 x hx _).trans ?_);have h2:=hS x hxS;have h3:(1:ℝ)<=1+∑i,‖t i x‖^2:=le_add_of_nonneg_right (by positivity);rw[mul_div_assoc',zR (by positivity)];push_cast;have h4:(1+∑i,‖t i x‖^2)^2<=(T:ℝ)^2:=by gcongr
  calc
   _<=(C:ℝ)*(∑i,‖∑j,G0 fl j (t i) x*v default j‖^2)*(T:ℝ)^2:=by gcongr
   _=_:=by ring
 ·simp[h0 x hx hxS]
lemma gA{η:Fin n->G->ℂ}(hη:∀j,P2 fl (η j)):ContinuousOn (Dv fl η) fl.U/\∀x∉⋃j,tsupport (η j),Dv fl η x=0:=
 ⟨continuousOn_finsetSum _ λj _=>cV fl (K4 fl j (cA fl (hη j).1)),
   λ_ hx=>pA λj _=>dU fl j λh=>hx (aC4.2 ⟨j,h⟩)⟩
lemma gB(z:ℂ){r:ℝ}(hr:0<= r):‖z*((uT r:ℝ):ℂ)‖ₑ^2=‖z‖ₑ^2*lB r:=by
 rw[aF0,mul_pow,fT ((uT r:ℝ):ℂ),iF,uZ (uQ _),uR hr]
lemma gC(a b:ℂ):‖a-b‖ₑ^2<=2*‖a‖ₑ^2+2*‖b‖ₑ^2:=by
 have h2:(2:ENNReal)=lB 2:=by simp
 rw[fT,fT,fT,h2,←lO (by norm_num),
  ←lO (by norm_num),←nP (by positivity) (by positivity)];refine lP ?_;have h3:=norm_sub_le a b;nlinarith[wT (a-b),aA8 (‖a‖-‖b‖)]
lemma gD[BorelSpace G](g:G->ENNReal):∫⁻x,g x∂(G3 fl)<=∫⁻x,‖fl.J x‖ₑ^2*g x∂μ/\(Measurable g->∫⁻x,g x∂(G3 fl)=∫⁻x,‖fl.J x‖ₑ^2*g x∂μ):=by
 have hJ:Measurable (λx=>‖fl.J x‖ₑ^2):=(rO fl.holJ).measurable.enorm.pow_const 2;exact⟨lintegral_withDensity_le_lintegral_mul μ hJ g,
  λhg=>aC0 μ hJ hg⟩
omit[Group G][ChartedSpace (V n) G] in
lemma gE[BorelSpace G][IsFiniteMeasureOnCompacts μ]{g:G->ℂ}(hg:Continuous g){K:Set G}(hK:IsCompact K):∫⁻x in K,‖g x‖ₑ^2∂μ<⊤:=by
 have h:=aD9 (μ:=μ) hK.measure_lt_top.ne hK (hg.nnnorm.pow 2);simpa[enorm]using h
lemma gF[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ]{η:Fin n->G->ℂ}(hη:∀j,P2 fl (η j)){φ:ℕ->G->ℝ}(hφ:∀m,P3 fl (φ m))
 (hm:∀m x,φ m x<=φ 0 x){w:G->ENNReal}(ht:∀x∈fl.U,Tendsto (λm=>lB (vA (φ m x))) atTop (𝓝 (w x))){X D:ENNReal}
 (hD:D≠⊤)(hX:∀m,X<=D*∫⁻x,‖Dv fl η x‖ₑ^2*lB (vA (φ m x))∂(G3 fl)):
 X<=D*∫⁻x,‖Dv fl η x‖ₑ^2*w x∂(G3 fl):=by
 obtain⟨h1,h2⟩:=gA fl hη;obtain⟨h3,h4⟩:=eH fl hη;have e:∀m,(λx=>‖Dv fl η x‖ₑ^2*lB (vA (φ m x)))=
  λx=>‖Dv fl η x*((vA (φ m x/2):ℝ):ℂ)‖ₑ^2:=λm=>by
  funext x;rw[Real.exp_half,gB _ (vJ _).le]
 have c:=λm=>h1.mul (cV fl (eN fl (hφ m)));have h5:=eD fl _ h3 h4 (c 0) λx hx=>by rw[tZ,h2 x hx,aG9]
 refine ge_of_tendsto (ENNReal.Tendsto.const_mul (aN6 (λx=>‖Dv fl η x‖ₑ^2*lB (vA (φ 0 x))) (λm=>?_) (λm=>oT λx=>?_) ?_ ?_) (tX hD)) (oT hX)
 ·rw[e];exact(dZ fl (c m)).enorm.pow_const 2
 ·exact aB8 (lP (vM.2 (hm m x))) _
 ·rw[e,←L7];exact nE h5.2.ne
 ·filter_upwards[dW fl]with x hx;exact ENNReal.Tendsto.const_mul (ht x hx) (tX (by simp))
lemma gG{η:Fin n->G->ℂ}(hη:∀j,P2 fl (η j))(x:G):Ts fl (λ_=>0) (λ_=>0) 0 (λj x=>conj (η j x)) x=-conj (Dv fl η x):=by
 have h:∀j,K5 fl (W2 (λ_:G=>(0:ℝ)) (λ_=>0) 0) j (λx=>conj (η j x)) x=conj (G1 fl j (η j) x):=λj=>by
  have h1:(λy=>((W2 (λ_:G=>(0:ℝ)) (λ_=>0) 0 y:ℝ):ℂ))=λ_=>0:=by
   funext y;simp[W2]
  rw[K5,h1,dM,dJ fl j (bZ fl (hη j).1)];ring
 simp[Ts,h,Dv]
theorem gH[T2Space G][SecondCountableTopology G][BorelSpace G][IsFiniteMeasureOnCompacts μ][μ.IsOpenPosMeasure]{w:G->ENNReal}(hwm:Measurable w)(hwt:∀x,w x≠⊤)(hwl:a8 w)(hwc:ContinuousOn (λx=>(w x).toReal) fl.U){u₀:G->ℂ}(hum:Measurable u₀)(huc:ContinuousOn u₀ fl.U)(hul:∀K:Set G,IsCompact K->∫⁻x in K,‖fl.J x*u₀ x‖ₑ^2∂μ<⊤){D:ENNReal}
 (hD:D≠⊤)(est:∀η:Fin n->G->ℂ,(∀j,P2 fl (η j))->‖∫x,u₀ x*Dv fl η x∂(G3 fl)‖ₑ^2<=D*∫⁻x,‖Dv fl η x‖ₑ^2*w x∂(G3 fl)):
 ∃h:G->ℂ,a0 n h/\∫⁻x,‖fl.J x*u₀ x-h x‖ₑ^2/w x∂μ<=D:=by
 have hz:P3 fl (λ_=>0):=dL fl _;obtain⟨E,-,hE,-⟩:=fA fl hz hz 0;let Q:(Fin n->G->ℂ)->G->ℂ:=Ts fl (λ_=>0) (λ_=>0) 0;let ρ:G->ℂ:=λx=>((uT (w x).toReal:ℝ):ℂ);have hρ:∀(y:ℂ)x,‖y*ρ x‖ₑ^2=‖y‖ₑ^2*w x:=λy x=>by rw[gB _ mS,nF (hwt x)]
 have hρm:Measurable ρ:=jO.comp hwm.ennreal_toReal.sqrt;have cρ:ContinuousOn ρ fl.U:=iW.comp_continuousOn hwc.sqrt;have hm:∀v:E,MemLp (λx=>Q v.1 x*ρ x) 2 (G3 fl):=λv=>by
  obtain⟨h1,h2⟩:=eH fl ((hE v.1).1 v.2);exact eD fl _ h1 h2 ((eG fl hz hz 0 ((hE v.1).1 v.2)).mul cρ) λx hx=>by
   simp only[Q];rw[eF fl 0 hx,aG9]
 have hi:∀v:E,Integrable (λx=>Q v.1 x*conj (u₀ x)) (G3 fl):=λv=>by
  obtain⟨h1,h2⟩:=eH fl ((hE v.1).1 v.2);exact eA fl _ h1 h2 ((eG fl hz hz 0 ((hE v.1).1 v.2)).mul (iG.comp_continuousOn huc)) λx hx=>by
   simp only[Q];rw[eF fl 0 hx,aG9]
 have qa:∀(u v:E)x,Q (u+v:E).1 x=Q u.1 x+Q v.1 x:=λu v x=>
  eW fl 0 ((hE u.1).1 u.2) ((hE v.1).1 v.2) x;have qs:∀(c:ℂ)(v:E)x,Q (c•v:E).1 x=c*Q v.1 x:=λc v x=>
  eX fl 0 c ((hE v.1).1 v.2) x;let A:E→ₗ[ℂ]Lp ℂ 2 (G3 fl):=
  {toFun:=λv=>(hm v).toLp
   map_add':=λu v=>by
    rw[←MemLp.toLp_add];refine MemLp.toLp_congr _ _ (oT λx=>?_);simp only[qa,uA];ring
   map_smul':=λc v=>by
    rw[RingHom.id_apply,←MemLp.toLp_const_smul];refine MemLp.toLp_congr _ _ (oT λx=>?_);simp only[qs,uB,xG];ring};let l:E→ₗ[ℂ]ℂ:=
  {toFun:=λv=>∫x,Q v.1 x*conj (u₀ x)∂(G3 fl)
   map_add':=λu v=>by
    rw[←aJ8 (hi u) (hi v)];simp only[qa,add_mul]
   map_smul':=λc v=>by
    rw[RingHom.id_apply,xG,←aJ1];simp only[qs,mul_assoc]};have hA:∀e,(A e:G->ℂ)=ᵐ[G3 fl]λx=>Q e.1 x*ρ x:=λe=>(hm e).coeFn_toLp;have b1:∀e,‖l e‖ₑ^2<=D*‖A e‖ₑ^2:=by
  intro e;have hη:∀j,P2 fl (λx=>conj (e.1 j x)):=λj=>eT fl ((hE e.1).1 e.2 j);have h1:∀x,Q e.1 x=-conj (Dv fl (λj x=>conj (e.1 j x)) x):=λx=>by
   have:=gG fl hη x;simpa only[iR]using this
  have h2:l e=-conj (∫x,u₀ x*Dv fl (λj x=>conj (e.1 j x)) x∂(G3 fl)):=by
   rw[←aN5,←aL4];refine aC1 (oT λx=>?_);simp only[h1,map_mul];ring
  have h3:‖A e‖ₑ^2=∫⁻x,‖Dv fl (λj x=>conj (e.1 j x)) x‖ₑ^2*w x∂(G3 fl):=by
   rw[←eK];refine aH2 ?_;filter_upwards[hA e]with x hx;rw[hx,hρ,h1,enorm_neg,RCLike.enorm_conj]
  rw[h2,h3,enorm_neg,RCLike.enorm_conj];exact est _ hη
 have b2:∀e,‖l e‖<=uT D.toReal*‖A e‖:=by
  intro e;have h1:=nR (lL hD (by simp)) (b1 e);rw[mV,oI,oI,toReal_enorm,toReal_enorm]
   at h1;refine(aD4 (wT _) (by positivity) aB5).1 ?_;rwa[mul_pow,uR mS]
 obtain⟨u,hu1,hu2⟩:=L0 A l _ (uQ _) b2;have um:Measurable u:=(Lp.stronglyMeasurable u).measurable;have uL:∫⁻x,‖fl.J x‖ₑ^2*‖u x‖ₑ^2∂μ<=D:=by
  rw[←(gD fl _).2 (um.enorm.pow_const 2),eK];have h6:‖u‖ₑ<=lB (uT D.toReal):=by
   rw[←ofReal_norm];exact lP hu1
  calc
   ‖u‖ₑ^2<=lB (uT D.toReal)^2:=by gcongr
   _=D:=by
    rw[←lR (uQ _),uR mS,nF hD]
 have hJu:∀x,‖fl.J x*(ρ x*u x)‖ₑ^2=‖fl.J x‖ₑ^2*‖u x‖ₑ^2*w x:=λx=>by rw[←mul_assoc,aN8,hρ,aF0,mul_pow]
 have weyl:∀(j:Fin n)(θ:G->ℂ),G2 fl ∞ θ->HasCompactSupport θ->tsupport θ⊆fl.U->∫x,(u₀ x-ρ x*u x)*G1 fl j θ x∂(G3 fl)=0:=by
  intro j θ h1 h2 h3;have hη:∀i,P2 fl ((tY j θ:Fin n->G->ℂ) i):=by
   intro i;by_cases h:i=j
   ·subst h;rw[uG];exact⟨h1,h2,h3⟩
   ·rw[uF h];exact eU fl
  have hDv:∀x,Dv fl (tY j θ) x=G1 fl j θ x:=λx=>by
   rw[Dv,oY j,uG]
   ·intro i _ hi;rw[uF hi];exact dN fl i 0 x
   ·simp
  let e:E:=⟨λi x=>conj ((tY j θ:Fin n->G->ℂ) i x),(hE _).2 λi=>eT fl (hη i)⟩;have h5:∀x,Q e.1 x=-conj (G1 fl j θ x):=λx=>by
   rw[←hDv];exact gG fl hη x
  have h4:∫x,Q e.1 x*ρ x*conj (u x)∂(G3 fl)=∫x,Q e.1 x*conj (u₀ x)∂(G3 fl):=(eP fl (EventuallyEq.refl _ _) (hA e)).symm.trans (hu2 e);have i2:Integrable (λx=>Q e.1 x*ρ x*conj (u x)) (G3 fl):=by
   refine(L2.integrable_inner (𝕜:=ℂ) u (A e)).congr ?_;filter_upwards[hA e]with x hx;rw[hx,RCLike.inner_apply]
  have h6:∫x,(u₀ x-ρ x*u x)*G1 fl j θ x∂(G3 fl)=
   -conj (∫x,(Q e.1 x*conj (u₀ x)-Q e.1 x*ρ x*conj (u x))∂(G3 fl)):=by
   rw[←aN5,←aL4];refine aC1 (oT λx=>?_);simp only[h5,ρ,map_sub,map_mul,map_neg,iR,iN];ring
  rw[h6,aJ7 (hi e) i2,h4,aG3,zN,neg_zero]
 have hL2:∀K:Set G,IsCompact K->∫⁻x in K,‖fl.J x*(u₀ x-ρ x*u x)‖ₑ^2∂μ<⊤:=by
  intro K hK;obtain⟨C,hC⟩:=v1 hwl hK;have mJ:Measurable fl.J:=(rO fl.holJ).measurable
  calc
   ∫⁻x in K,‖fl.J x*(u₀ x-ρ x*u x)‖ₑ^2∂μ
   <=∫⁻x in K,(2*‖fl.J x*u₀ x‖ₑ^2+2*C*(‖fl.J x‖ₑ^2*‖u x‖ₑ^2))∂μ:=by
    refine xD hK.measurableSet λx hx=>?_;rw[mul_sub];refine(gC _ _).trans ?_;rw[hJu,mul_assoc 2 (C:ENNReal),mul_comm (C:ENNReal)];gcongr;exact hC x hx
   _=2*∫⁻x in K,‖fl.J x*u₀ x‖ₑ^2∂μ+2*C*∫⁻x in K,‖fl.J x‖ₑ^2*‖u x‖ₑ^2∂μ:=by
    rw[aF4 (f:=λx=>2*‖fl.J x*u₀ x‖ₑ^2) (((mJ.mul hum).enorm.pow_const 2).const_mul 2),aB9 _ _ (by simp),aB9 _ _ (lL (by simp) (by simp))]
   _<⊤:=nG.2 ⟨lV (by simp) (hul K hK),lV (lV (by simp) (by simp)) (((aF6 _ _).trans uL).trans_lt hD.lt_top)⟩
 obtain⟨h,hh,hae⟩:=P1 fl (λx=>u₀ x-ρ x*u x) (hum.sub (hρm.mul um)) hL2 weyl;refine⟨h,hh,yU (aL3 ?_) uL⟩;filter_upwards[hae]with x hx;rw[←hx,show fl.J x*u₀ x-fl.J x*(u₀ x-ρ x*u x)=fl.J x*(ρ x*u x) by ring,hJu];exact ENNReal.div_le_of_le_mul le_rfl
end
section
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][ChartedSpace (V n) G][LieGroup 𝓘(ℂ,V n) ω G][MeasurableSpace G][BorelSpace G]{μ:Measure G}[μ.IsHaarMeasure](fl:v6 n G μ)
omit[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][ChartedSpace (V n) G][LieGroup 𝓘(ℂ,V n) ω G][BorelSpace G][μ.IsHaarMeasure] in
lemma gI{K O:Set G}(hK:MeasurableSet K)(hO:MeasurableSet O){χ:G->ℝ}(h1:∀x∈K,χ x=1)(h0:∀x,x∉O->χ x=0)(h01:∀x,0<=χ x/\χ x<=1){F h:G->ℂ}{w:G->ENNReal}(hw:Measurable w)(hF:Measurable F){X:ENNReal}(hX:∫⁻x,‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/w x∂μ<=X):
 (∫⁻x in K,‖h x-F x‖ₑ^2/w x∂μ)+(∫⁻x in Kᶜ,‖h x‖ₑ^2/w x∂μ)<=2*X+2*∫⁻x in O\K,‖F x‖ₑ^2/w x∂μ:=by
 have e1:∫⁻x in K,‖h x-F x‖ₑ^2/w x∂μ=∫⁻x in K,‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/w x∂μ:=aI5 hK λx hx=>by
  simp only[h1 x hx,iU,one_mul];rw[←enorm_neg,neg_sub]
 have mg:Measurable ((O\K).indicator λx=>‖F x‖ₑ^2/w x):=((hF.enorm.pow_const 2).div hw).indicator (hO.diff hK);have e2:∫⁻x in Kᶜ,‖h x‖ₑ^2/w x∂μ<=2*(∫⁻x in Kᶜ,‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/w x∂μ)+2*∫⁻x in O\K,‖F x‖ₑ^2/w x∂μ:=by
  calc
   ∫⁻x in Kᶜ,‖h x‖ₑ^2/w x∂μ
   <=∫⁻x in Kᶜ,(2*(‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/w x)+2*(O\K).indicator (λx=>‖F x‖ₑ^2/w x) x)∂μ:=by
    refine xD hK.compl λx hx=>?_;have h2:=gC (((χ x:ℝ):ℂ)*F x) (((χ x:ℝ):ℂ)*F x-h x);rw[aL5]at h2;have h3:‖((χ x:ℝ):ℂ)*F x‖ₑ^2/w x<=(O\K).indicator (λx=>‖F x‖ₑ^2/w x) x:=by
     by_cases hO':x∈O
     ·rw[xK (show x∈O\K from⟨hO',hx⟩)];gcongr;rw[←ofReal_norm,←ofReal_norm,zE,iF,uZ (h01 x).1];exact lP (aF5 (wT _) (h01 x).2)
     ·simp[h0 x hO']
    calc
     _<=(2*‖((χ x:ℝ):ℂ)*F x‖ₑ^2+
      2*‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2)/w x:=by gcongr
     _=2*(‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/w x)+2*(‖((χ x:ℝ):ℂ)*F x‖ₑ^2/w x):=by
      simp only[aD1];ring
     _<=_:=by gcongr
   _=2*(∫⁻x in Kᶜ,‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/w x∂μ)+2*∫⁻x in Kᶜ,(O\K).indicator (λx=>‖F x‖ₑ^2/w x) x∂μ:=by
    rw[lintegral_add_right _ (mg.const_mul 2),aB9 _ _ (by simp),aB9 _ _ (by simp)]
   _<=_:=by
    refine add_le_add le_rfl (aB8 ?_ 2);rw[←xI (hO.diff hK)];exact aF6 _ _
 rw[←aE0 _ hK]at hX;rw[e1]
 calc
  _<=2*(∫⁻x in K,‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/w x∂μ)+
   (2*(∫⁻x in Kᶜ,‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/w x∂μ)+
   2*∫⁻x in O\K,‖F x‖ₑ^2/w x∂μ):=by
   refine add_le_add ?_ e2;rw[two_mul];exact aD5
  _=2*((∫⁻x in K,‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/w x∂μ)+∫⁻x in Kᶜ,‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/w x∂μ)+2*∫⁻x in O\K,‖F x‖ₑ^2/w x∂μ:=by ring
  _<=_:=by gcongr
theorem gJ(hP:Q8 fl)(hI:Q5 fl)(hX:Q6 fl):b8 n G μ:=by
 intro J t ht K O hK hO hKO hOc himm;obtain⟨Cχ,χ,cχ,χ01,sχ,χK,χO,χD,χB⟩:=hX J t ht K O hK hO hKO hOc himm;have cτ:Continuous (λx=>1+∑i,‖t i x‖^2):=wX.add (aE3 _ λi _=>(rO (ht i)).norm.pow 2);obtain⟨T,hT⟩:=hOc.exists_bound_of_continuousOn cτ.continuousOn;have hT':∀x∈O\K,1+∑i,‖t i x‖^2<=(T.toNNReal:ℝ):=λx hx=>
  (le_abs_self _).trans ((hT x (aE2 hx.1)).trans (uS T));have τ1:∀x,1<=1+∑i,‖t i x‖^2:=λx=>le_add_of_nonneg_right (by positivity);have τ0:∀x,0<1+∑i,‖t i x‖^2:=λx=>one_pos.trans_le (τ1 x);refine⟨2*(Cχ*T.toNNReal^2)+2,by positivity,λa ha hab N F hF=>?_⟩;by_cases hIt:∫⁻x in O\K,‖F x‖ₑ^2/(Sq a x^N*Th t x)∂μ=⊤
 ·refine⟨λ_=>0,mdifferentiable_const,?_⟩;rw[hIt,ENNReal.mul_top (by simp)];exact le_top
 have hwm:Measurable (λx=>Sq a x^N*Th t x):=q9 ha ht N;have hS:∀x,Sq a x≠⊤:=λx=>by
  obtain⟨U,-,hx,C,hC⟩:=hab x;exact((hC x hx).trans_lt nK).ne
 have S0:∀x,0<=Q3 a x:=λx=>mS;have hw:∀x,Sq a x^N*Th t x=lB (Q3 a x^N*(1+∑i,‖t i x‖^2)):=λx=>by
  rw[lO (aC6 (S0 x) N),lR (S0 x),Q3,nF (hS x),nP yQ (by positivity),mL λi _=>by positivity,mN];simp only[Th,fT]
 have haU:Q4 fl a:=⟨λi=>rT (ha i),λx _=>hab x⟩;have htU:∀i,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (t i) fl.U:=λi=>
  rT (ht i);have cF:Continuous F:=rO hF;have cJ:Continuous fl.J:=rO fl.holJ;have cχF:Continuous λx=>((χ x:ℝ):ℂ)*F x:=(iW.comp cχ).mul cF;obtain⟨sf,f0⟩:=fY fl (rT hF) (rT fl.holJ) fl.J_ne;have su:G2 fl ∞ (λx=>((χ x:ℝ):ℂ)*(F x/fl.J x)):=cG fl sχ sf;have mfJ:Measurable (λx=>F x/fl.J x):=cF.measurable.div cJ.measurable;have mu:Measurable (λx=>((χ x:ℝ):ℂ)*(F x/fl.J x)):=(iW.comp cχ).measurable.mul mfJ;have hJF:∀(c:ℂ)x,‖fl.J x‖ₑ^2*‖c*(F x/fl.J x)‖ₑ^2<=‖c*F x‖ₑ^2:=by
  intro c x;rw[←mul_pow,←aF0];by_cases h:fl.J x=0
  ·simp[h]
  ·rw[show fl.J x*(c*(F x/fl.J x))=c*F x by field_simp]
 have est:∀η:Fin n->G->ℂ,(∀j,P2 fl (η j))->‖∫x,((χ x:ℝ):ℂ)*(F x/fl.J x)*Dv fl η x∂(G3 fl)‖ₑ^2<=
  ((Cχ*T.toNNReal^2:ℝ≥0):ENNReal)*
    (∫⁻x in O\K,‖F x‖ₑ^2/(Sq a x^N*Th t x)∂μ)*
    ∫⁻x,‖Dv fl η x‖ₑ^2*(Sq a x^N*Th t x)∂(G3 fl):=by
  intro η hη;have ε0:∀m:ℕ,0<1/((m:ℝ)+1):=λm=>by positivity
  have cv:=λm:ℕ=>fX fl hI haU htU N (ε0 m);have p:∀(m:ℕ)x,0<1/((m:ℝ)+1)+Q3 a x:=λm x=>
   aO0 (ε0 m) (S0 x);have hex:∀(m:ℕ)x,vA ((N:ℝ)*vB (1/((m:ℝ)+1)+Q3 a x)+vB (1+∑i,‖t i x‖^2))=(1/((m:ℝ)+1)+Q3 a x)^N*(1+∑i,‖t i x‖^2):=λm x=>by rw[vG,vK,vN (p m x),vN (τ0 x)]
  have hen:∀(m:ℕ)x,lB (vA (-((N:ℝ)*vB (1/((m:ℝ)+1)+Q3 a x)+vB (1+∑i,‖t i x‖^2))))=(lB ((1/((m:ℝ)+1)+Q3 a x)^N*(1+∑i,‖t i x‖^2)))⁻¹:=
   λm x=>by rw[vO,hex,nH (mul_pos (pow_pos (p m x) N) (τ0 x))]
  refine gF fl hη (λm=>(cv m).sm) (λm x=>?_) (λx _=>?_) (lL lM hIt) λm=>?_
  ·rw[←vM,hex,hex];have h1:1/((m:ℝ)+1)<=1/(((0:ℕ):ℝ)+1):=one_div_le_one_div_of_le (by simp) (by simp);have:=(p m x).le;have:=(τ0 x).le;gcongr
  ·simp only[hex,hw];have h1:=((aN9 (𝕜:=ℝ)).add_const (Q3 a x)).pow N;rw[zI]at h1;exact oK (h1.mul_const _)
  ·have h1:=hP _ _ (cv m) 1 (λ_=>λx=>((χ x:ℝ):ℂ)*(F x/fl.J x)) _
    (((Cχ*T.toNNReal^2:ℝ≥0):ENNReal)*
      ∫⁻x in O\K,‖F x‖ₑ^2/(Sq a x^N*Th t x)∂μ) (λ_=>su) (λ_=>mu)
    (λ_=>?_) (((mfJ.enorm.pow_const 2).const_mul _).indicator (hO.measurableSet.diff hK.measurableSet))
    (fZ fl sχ sf f0 hT' χD χB) ?_ (λ_=>η) (λ_=>hη)
   ·simpa only[qB,qC]using h1
   ·refine((gD fl _).1.trans (xJ (g:=(closure O).indicator λx=>
     ‖((χ x:ℝ):ℂ)*F x‖ₑ^2*(lB ((1/((m:ℝ)+1))^N))⁻¹)
     λx=>?_)).trans_lt ?_
    ·by_cases hx:x∈closure O
     ·simp only[xK hx];rw[←mul_assoc];refine aD0 (hJF _ x) ?_;rw[hen,nY];refine lP ?_
      calc
       (1/((m:ℝ)+1))^N<=(1/((m:ℝ)+1)+Q3 a x)^N:=by
        have:=(ε0 m).le;gcongr;exact le_add_of_nonneg_right (S0 x)
       _<=_:=aC5 (pow_pos (p m x) N).le (τ1 x)
     ·simp[χO x λh=>hx (aE2 h)]
    ·rw[xI aA2.measurableSet,lintegral_mul_const' _ _ (by
      simp only[ne_eq,ENNReal.inv_eq_top,lC,not_le];exact pow_pos (ε0 m) N)];refine lV (gE cχF hOc) ?_;rw[lW,mO];exact pow_pos (ε0 m) N
   ·refine(gD fl _).1.trans ?_;rw[←aB9 _ _ lM,
     ←xI (hO.measurableSet.diff hK.measurableSet)];refine xJ λx=>?_;by_cases hx:x∈O\K
    ·simp only[xK hx];have h2:=hJF 1 x;rw[one_mul,one_mul]at h2
     calc
      _=((Cχ*T.toNNReal^2:ℝ≥0):ENNReal)*((‖fl.J x‖ₑ^2*
       ‖F x/fl.J x‖ₑ^2)*lB (vA (-((N:ℝ)*
       vB (1/((m:ℝ)+1)+Q3 a x)+
       vB (1+∑i,‖t i x‖^2))))):=by ring
      _<=_:=by
       rw[aD1,hen,hw];refine aB8 (aD0 h2 (nY.2 (lP ?_))) _;have:=S0 x;have:=(τ0 x).le;have:=(ε0 m).le;gcongr;linarith
    ·simp[xL hx]
 have hwc:ContinuousOn (λx=>(Sq a x^N*Th t x).toReal) fl.U:=by
  have:(λx=>(Sq a x^N*Th t x).toReal)=
   λx=>Q3 a x^N*(1+∑i,‖t i x‖^2):=funext λx=>by rw[hw,mX (yS (aC6 (S0 x) N) (τ0 x).le)]
  rw[this];exact((cX fl (hI.sm a haU)).pow N).mul cτ.continuousOn
 have hul:∀K:Set G,IsCompact K->∫⁻x in K,‖fl.J x*(((χ x:ℝ):ℂ)*(F x/fl.J x))‖ₑ^2∂μ<⊤:=λK' hK'=>by
  refine(xJ λx=>?_).trans_lt (gE cχF hK');rw[aF0,mul_pow];exact hJF _ x
 obtain⟨h,hh,hle⟩:=gH fl hwm (λx=>by rw[hw];exact lE) (v3 hab ht N) hwc mu (cV fl su) hul (lL lM hIt) est;refine⟨h,hh,?_⟩;have aU:∀ᵐx∂μ,x∈fl.U:=fl.null;have hle':=(aH2 (μ:=μ) (f:=λx=>
  ‖((χ x:ℝ):ℂ)*F x-h x‖ₑ^2/(Sq a x^N*Th t x)) (by
    filter_upwards[aU]with x hx;have:=fl.J_ne x hx;rw[show fl.J x*(((χ x:ℝ):ℂ)*(F x/fl.J x))=((χ x:ℝ):ℂ)*F x by field_simp])).trans_le hle;refine(gI hK.measurableSet hO.measurableSet χK χO χ01 hwm cF.measurable hle').trans (yV ?_);push_cast;ring
end
section
open scoped InnerProductSpace
lemma gK{H:Type*}[NormedAddCommGroup H](f:lp (λ_:ℕ=>H) 2):HasSum (λi=>‖f i‖^2) (‖f‖^2):=by
 have h:=lp.hasSum_norm (p:=2) (by norm_num) f;simpa only[ENNReal.toReal_ofNat,Real.rpow_two]using h
lemma gL{H E:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H][AddCommGroup E][Module ℂ E](T:E→ₗ[ℂ]H)(P:H→ₗᵢ[ℂ]lp (λ_:ℕ=>H) 2)(E₁:Submodule ℂ H)(F₀:H)(n:ℕ)
 (h:∀w∈E₁,∀(r:ℕ)(η:Fin r->E),‖∑i:Fin r,⟪P w i,T (η i)⟫_ℂ‖^2<=(n:ℝ)/(n+1)*‖w‖^2*∑i,‖T (η i)‖^2):
 ∃f:lp (λ_:ℕ=>H) 2,‖f‖^2<=(n+1)*‖F₀‖^2/\(∀i v,⟪f i,T v⟫_ℂ=0)/\∀w∈E₁,⟪f,P w⟫_ℂ=⟪F₀,w⟫_ℂ:=by
 classical
 have hm:∀η:ℕ→₀ E,Memℓp (λi=>T (η i)) 2:=λη=>
  (memℓp_zero (η.support.finite_toSet.subset λi hi=>by
    simp only[Finset.mem_coe,Finsupp.mem_support_iff];rintro h0;exact hi (by simp[h0]))).of_exponent_ge zero_le;let Q:(ℕ→₀ E)→ₗ[ℂ]lp (λ_:ℕ=>H) 2:=
  {toFun:=λη=>⟨λi=>T (η i),hm η⟩
   map_add':=λu v=>by ext i;exact T.map_add _ _
   map_smul':=λc v=>by ext i;exact T.map_smul _ _};have hQ:∀η i,Q η i=T (η i):=λη i=>rfl;let A:E₁×(ℕ→₀ E)→ₗ[ℂ]lp (λ_:ℕ=>H) 2:=(P.toLinearMap∘ₗ E₁.subtype).coprod Q;have hA:∀e,A e=P e.1+Q e.2:=λe=>rfl;let l:E₁×(ℕ→₀ E)→ₗ[ℂ]ℂ:=(innerSL ℂ F₀).toLinearMap∘ₗ E₁.subtype∘ₗ rL ℂ E₁ (ℕ→₀ E);have hl:∀e,l e=⟪F₀,(e.1:H)⟫_ℂ:=λe=>rfl;have key:∀e,‖(e.1:H)‖^2<=(n+1)*‖A e‖^2:=by
  intro e;obtain⟨r,hr⟩:∃r:ℕ,∀i,i∉pK r->e.2 i=0:=by
   refine⟨e.2.support.sup id+1,λi hi=>?_⟩;by_contra h0;have:=Finset.le_sup (f:=id) (Finsupp.mem_support_iff.2 h0);simp only[pR,not_lt,id]at hi this
   omega
  have h1:⟪P e.1,Q e.2⟫_ℂ=∑i:Fin r,⟪P e.1 i,T (e.2 i)⟫_ℂ:=by
   rw[lp.inner_eq_tsum,tsum_eq_sum (s:=pK r) λi hi=>by rw[hQ,hr i hi,zN,aO1],pL];rfl
  have h2:‖Q e.2‖^2=∑i:Fin r,‖T (e.2 i)‖^2:=by
   rw[←(gK (Q e.2)).tsum_eq,tsum_eq_sum (s:=pK r) λi hi=>by rw[hQ,hr i hi,zN,zU,zero_pow aB5],pL];rfl
  have h3:=h e.1 e.1.2 r (λi=>e.2 i);rw[←h1,←h2]at h3;have h4:=norm_add_sq (𝕜:=ℂ) (P e.1) (Q e.2);rw[P.norm_map]at h4;rw[hA,h4];have h5:=(abs_le.1 (Complex.abs_re_le_norm ⟪P e.1,Q e.2⟫_ℂ)).1;have h5':-‖⟪P e.1,Q e.2⟫_ℂ‖<=RCLike.re ⟪P e.1,Q e.2⟫_ℂ:=h5;set z:=‖⟪P e.1,Q e.2⟫_ℂ‖;set x:=‖(e.1:H)‖^2;set y:=‖Q e.2‖^2;have hx:0<=x:=by positivity
  have hy:0<=y:=by positivity
  have hc:(0:ℝ)<=n/(n+1):=by positivity
  have h6:2*z<=n/(n+1)*x+y:=by
   refine(aD4 (by positivity) (by positivity) aB5).1 ?_;nlinarith[aA8 (n/(n+1)*x-y)]
  have h7:(n+1:ℝ)*(n/(n+1)*x)=n*x:=by field_simp
  nlinarith[yZ h6 (by positivity:(0:ℝ)<=n+1)]
 have key':∀e,‖l e‖<=uT (n+1)*‖F₀‖*‖A e‖:=by
  intro e;have h1:‖(e.1:H)‖<=uT (n+1)*‖A e‖:=by
   refine(aD4 (wT _) (by positivity) aB5).1 ?_;rw[mul_pow,uR (by positivity)];exact key e
  calc
   ‖l e‖<=‖F₀‖*‖(e.1:H)‖:=norm_inner_le_norm _ _
   _<=‖F₀‖*(uT (n+1)*‖A e‖):=by gcongr
   _=_:=by ring
 obtain⟨f,hf1,hf2⟩:=L0 A l _ (by positivity) key';refine⟨f,?_,λi v=>?_,λw hw=>?_⟩
 ·calc
   ‖f‖^2<=(uT (n+1)*‖F₀‖)^2:=by gcongr
   _=_:=by rw[mul_pow,uR (by positivity)]
 ·have h1:=hf2 (0,Finsupp.single i v);rw[hl,hA,ZeroMemClass.coe_zero,zN,zI,aO1,lp.inner_eq_tsum,tsum_eq_single i λj hj=>by rw[hQ,Finsupp.single_eq_of_ne (by tauto),zN,aO1],hQ,Finsupp.single_eq_same]at h1;exact h1
 ·have h1:=hf2 (⟨w,hw⟩,0);rwa[hl,hA,zN,zV]at h1
variable {α:Type*}[MeasurableSpace α]{ν:Measure α}
lemma gM(f:Lp ℂ 2 ν):∫⁻x,‖f x‖ₑ^2∂ν=‖f‖ₑ^2:=by rw[←L7,Lp.enorm_def]
lemma gN{H:Type*}[NormedAddCommGroup H](f:lp (λ_:ℕ=>H) 2):∑'i,‖f i‖ₑ^2=‖f‖ₑ^2:=by
 have h:=gK f;have h1:∀{E:Type _}[NormedAddCommGroup E](x:E),‖x‖ₑ^2=lB (‖x‖^2):=
  λx=>by rw[←ofReal_norm,lR (wT _)]
 rw[h1,←h.tsum_eq,nO (λ_=>by positivity) h.summable];exact tsum_congr λi=>h1 _
lemma gO(c:ℕ->α->ℂ)(hc:∀i,Measurable (c i))(h1:∀ᵐx∂ν,∑'i,‖c i x‖ₑ^2=1):(∀i(w:Lp ℂ 2 ν),MemLp (λx=>c i x*w x) 2 ν)/\∃P:Lp ℂ 2 ν→ₗᵢ[ℂ]lp (λ_:ℕ=>Lp ℂ 2 ν) 2,∀w i,(P w i:α->ℂ)=ᵐ[ν]λx=>c i x*w x:=by
 have hb:∀i,∀ᵐx∂ν,‖c i x‖<=1:=by
  intro i;filter_upwards[h1]with x hx;have h2:‖c i x‖ₑ^2<=1:=hx▸lQ i;have h3:‖c i x‖ₑ<=1:=by
   by_contra h;exact absurd h2 (not_le.2 (one_lt_pow₀ (not_le.1 h) aB5))
  rwa[←ofReal_norm,oS]at h3
 have hm:∀i(w:Lp ℂ 2 ν),MemLp (λx=>c i x*w x) 2 ν:=λi w=>
  (Lp.memLp w).of_le ((hc i).aestronglyMeasurable.mul (Lp.aestronglyMeasurable w)) (by
    filter_upwards[hb i]with x hx;rw[zE];exact aF5 (wT _) hx);refine⟨hm,?_⟩;let m:Lp ℂ 2 ν->ℕ->Lp ℂ 2 ν:=λw i=>(hm i w).toLp;have hmm:∀w i,m w i=ᵐ[ν]λx=>c i x*w x:=λw i=>(hm i w).coeFn_toLp;have hn:∀w,∑'i,‖m w i‖ₑ^2=‖w‖ₑ^2:=by
  intro w;have h2:∀i,‖m w i‖ₑ^2=∫⁻x,‖c i x‖ₑ^2*‖w x‖ₑ^2∂ν:=λi=>by
   rw[←gM];refine aH2 ?_;filter_upwards[hmm w i]with x hx;rw[hx,aF0,mul_pow]
  rw[tsum_congr h2,←yW (f:=λi x=>‖c i x‖ₑ^2*‖w x‖ₑ^2) λi=>
   ((hc i).enorm.pow_const 2).aemeasurable.mul
     ((Lp.aestronglyMeasurable w).enorm.pow_const 2),←gM];refine aH2 ?_;filter_upwards[h1]with x hx;rw[lT,hx,one_mul]
 have hM:∀w,Memℓp (m w) 2:=λw=>by
  refine aM7 ?_;have h2:=mU (f:=λi=>‖m w i‖ₑ^2) (by rw[hn];simp);simpa using h2
 let P:Lp ℂ 2 ν→ₗ[ℂ]lp (λ_:ℕ=>Lp ℂ 2 ν) 2:=
  {toFun:=λw=>⟨m w,hM w⟩
   map_add':=λu v=>by
    ext1
    funext i;refine Lp.ext ?_;change(m (u+v) i:α->ℂ)=ᵐ[ν](m u i+m v i:Lp ℂ 2 ν);filter_upwards[hmm (u+v) i,hmm u i,hmm v i,Lp.coeFn_add u v,Lp.coeFn_add (m u i) (m v i)]with x h1 h2 h3 h4 h5;rw[h1,h5,uA,h2,h3,h4,uA,mul_add]
   map_smul':=λa v=>by
    ext1
    funext i;refine Lp.ext ?_;change(m (a•v) i:α->ℂ)=ᵐ[ν](a•m v i:Lp ℂ 2 ν);filter_upwards[hmm (a•v) i,hmm v i,Lp.coeFn_smul a v,Lp.coeFn_smul a (m v i)]with x h1 h2 h3 h4;rw[h1,h4,uB,h2,h3,uB,xG,xG];ring};refine⟨⟨P,λw=>?_⟩,λw i=>hmm w i⟩;have h2:‖P w‖ₑ^2=‖w‖ₑ^2:=by
  rw[←gN,←hn];rfl
 have h3:=congrArg ENNReal.toReal h2;simp only[oI,toReal_enorm]at h3;exact(pow_left_inj₀ (wT _) (wT _) aB5).1 h3
lemma gP(c:ℕ->α->ℂ)(hc:∀i,Measurable (c i))(h1:∀ᵐx∂ν,∑'i,‖c i x‖ₑ^2=1)(P:Lp ℂ 2 ν→ₗᵢ[ℂ]lp (λ_:ℕ=>Lp ℂ 2 ν) 2)(hP:∀w i,(P w i:α->ℂ)=ᵐ[ν]λx=>c i x*w x)(f:lp (λ_:ℕ=>Lp ℂ 2 ν) 2):∀ᵐx∂ν,HasSum (λi=>conj (c i x)*f i x) ((kN P.toContinuousLinearMap f:Lp ℂ 2 ν) x):=by
 classical
 let R:=kN P.toContinuousLinearMap;obtain⟨hm,-⟩:=gO (ν:=ν) (λi x=>conj (c i x))
  (λi=>iG.measurable.comp (hc i)) (by
    filter_upwards[h1]with x hx;rw[←hx];exact tsum_congr λi=>by rw[←ofReal_norm,←ofReal_norm,RCLike.norm_conj]);have hR:∀i(v:Lp ℂ 2 ν),R (lp.single 2 i v)=ᵐ[ν]λx=>conj (c i x)*v x:=by
  intro i v;have h2:R (lp.single 2 i v)=(hm i v).toLp:=by
   refine ext_inner_right ℂ λw=>?_;rw[kO];change⟪lp.single 2 i v,P w⟫_ℂ=_;rw[lp.inner_single_left,L2.inner_def,L2.inner_def];refine aC1 ?_;filter_upwards[hP w i,(hm i v).coeFn_toLp]with x h3 h4;rw[h3,h4];simp only[RCLike.inner_apply,map_mul,iR];ring
  rw[h2];exact(hm i v).coeFn_toLp
 have h2:=((lp.hasSum_single (p:=2) (by simp) f).mapL R).tendsto_sum_nat;obtain⟨ns,hns,h3⟩:=(tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae;have h4:∀N,(∑i∈pK N,R (lp.single 2 i (f i)):Lp ℂ 2 ν)=ᵐ[ν]
  λx=>∑i∈pK N,conj (c i x)*f i x:=by
  intro N
  induction N with
  | zero=>exact Lp.coeFn_zero ℂ 2 ν
  | succ N ih=>
    rw[pN];filter_upwards[ih,hR N (f N),Lp.coeFn_add (∑i∈pK N,R (lp.single 2 i (f i))) (R (lp.single 2 N (f N)))]with x h6 h7 h8;rw[h8,uA,h6,h7,pN]
 have h5:∀ᵐx∂ν,∑'i,‖f i x‖ₑ^2<⊤:=by
  refine ae_lt_top' (AEMeasurable.tsum λi=>
   ((Lp.aestronglyMeasurable (f i)).enorm.pow_const 2)) ?_;rw[yW λi=>((Lp.aestronglyMeasurable (f i)).enorm.pow_const 2),tsum_congr λi=>gM (f i),gN];simp
 filter_upwards[h1,h3,ae_all_iff.2 h4,h5]with x g1 g2 g3 g4;have s1:=mU (f:=λi=>‖c i x‖ₑ^2) (by rw[g1];simp);have s2:=mU g4.ne;have s3:Summable λi=>conj (c i x)*f i x:=by
  refine Summable.of_norm_bounded (s1.add s2) λi=>?_;simp only[oI,toReal_enorm,zE,RCLike.norm_conj];nlinarith[aA8 (‖c i x‖-‖f i x‖),wT (c i x),wT (f i x)]
 have g5:Tendsto (λk=>∑i∈pK (ns k),conj (c i x)*f i x) atTop (𝓝 ((R f:Lp ℂ 2 ν) x)):=by
  refine g2.congr λk=>?_;exact g3 (ns k)
 have g6:=tendsto_nhds_unique g5 (s3.hasSum.tendsto_sum_nat.comp hns.tendsto_atTop);change HasSum _ ((R f:Lp ℂ 2 ν) x);rw[g6];exact s3.hasSum
end
section
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][ChartedSpace (V n) G][MeasurableSpace G]{μ:Measure G}(fl:v6 n G μ)
lemma gQ{u:G->ℂ}(hu:G2 fl ∞ u)(j:Fin n):G2 fl ∞ (G1 fl j u):=by
 intro x hx;have h1:ContDiffAt ℝ ∞ (v5 j (u∘(F7 fl x).symm)) (fl.g x):=by
  have h2:=(hu x hx).fderiv_right (m:=∞) le_rfl;unfold v5
  fun_prop
 refine h1.congr_of_eventuallyEq ?_;filter_upwards[J7 fl hx]with q hq;exact H3 fl j u hx q hq
lemma gR{u:G->ℂ}(hu:G2 fl ∞ u)(j:Fin n):G2 fl ∞ (G0 fl j u):=by
 have h:=cH fl (gQ fl (cH fl hu) j);have h2:(λx=>conj (G1 fl j (λx=>conj (u x)) x))=G0 fl j u:=by
  funext x;rw[dI fl j (bZ fl hu),iR]
 rwa[h2]at h
lemma gS(j:Fin n)(c:ℂ){u v:G->ℂ}(hu:G2 fl ∞ u)(hv:G2 fl ∞ v)(x:G):G0 fl j (λq=>c*u q+v q) x=c*G0 fl j u x+G0 fl j v x:=by
 rw[dK fl j (u:=λq=>c*u q) (cG fl (dL fl c) (bZ fl hu)) (bZ fl hv),dH fl j (u:=λ_=>c) (dL fl c) (bZ fl hu),dM];ring
lemma gT(j:Fin n)(c:ℂ){u v:G->ℂ}(hu:G2 fl ∞ u)(hv:G2 fl ∞ v)(x:G):G1 fl j (λq=>c*u q+v q) x=c*G1 fl j u x+G1 fl j v x:=by
 have h1:=gS fl j (conj c) (cH fl hu) (cH fl hv) x;have h2:=dJ fl j (u:=λq=>c*u q+v q) (bZ fl λx hx=>((cG fl (dL fl c) hu) x hx).add (hv x hx)) x;simp only[map_add,map_mul]at h2;rw[h1,dJ fl j (bZ fl hu),dJ fl j (bZ fl hv)]at h2;apply(starRingEnd ℂ).injective;rw[←h2];simp
lemma gU[BorelSpace G](hI:Q5 fl){a:ℕ->G->ℂ}(ha:Q4 fl a)(h0:∀x,0<Q3 a x){J:ℕ}{t:Fin J->G->ℂ}(ht:∀j,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (t j) fl.U)(N:ℕ):∃M,P8 fl (λx=>((n+1+N:ℕ):ℝ)*vB (Q3 a x)+vB (1+∑i,‖t i x‖^2)) M/\∀x∈fl.U,∀v,(n+1)*Lv fl (λy=>vB (Q3 a y)) x v<=Qf (M x) v:=by
 have s1:P3 fl (λx=>vB (Q3 a x)):=by simpa only[zI]using hI.logsm a ha 0 le_rfl λx _=>by simpa using h0 x
 have s2:P3 fl (λx=>vB (1+∑i,‖t i x‖^2)):=O0 fl 1 one_pos t ht;have n1:∀x∈fl.U,∀v,0<=Lv fl (λx=>vB (Q3 a x)) x v:=by simpa only[zI]using hI.lognn a ha 0 le_rfl λx _=>by simpa using h0 x
 have n2:∀x∈fl.U,∀v,0<=Lv fl (λx=>vB (1+∑i,‖t i x‖^2)) x v:=
  λx hx v=>yU (by positivity) (N9 fl 1 one_pos t ht hx v);set p:ℝ:=((n+1+N:ℕ):ℝ);have hp:(n:ℝ)+1<=p:=by simp[p]
 have q1:∀x v,Qf (λj k=>(p:ℂ)*G0 fl j (G1 fl k (λq=>((vB (Q3 a q):ℝ):ℂ))) x) v=p*Lv fl (λx=>vB (Q3 a x)) x v:=by
  intro x v;simp only[Qf,Lv,mul_assoc,←pO,jH]
 refine⟨λx j k=>(p:ℂ)*G0 fl j (G1 fl k (λq=>((vB (Q3 a q):ℝ):ℂ))) x,⟨?_,λj k=>?_,λx hx v=>?_,λx hx v=>?_⟩,λx hx v=>?_⟩
 ·intro x hx;refine(((cG fl (dL fl (p:ℂ)) s1) x hx).add (s2 x hx)).congr_of_eventuallyEq (oT λq=>?_);simp
 ·exact(dX fl (cV fl (gR fl (gQ fl s1 k) j)) λx hx=>
   cZ fl hx j).const_mul _
 ·rw[q1];exact yS (by positivity) (n1 x hx v)
 ·rw[q1];have h1:∀j k,G0 fl j (G1 fl k (λq=>((p*vB (Q3 a q)+vB (1+∑i,‖t i q‖^2):ℝ):ℂ))) x=
   (p:ℂ)*G0 fl j (G1 fl k (λq=>((vB (Q3 a q):ℝ):ℂ))) x+G0 fl j (G1 fl k (λq=>((vB (1+∑i,‖t i q‖^2):ℝ):ℂ))) x:=by
   intro j k;have h2:G1 fl k (λq=>((p*vB (Q3 a q)+vB (1+∑i,‖t i q‖^2):ℝ):ℂ))=λq=>
    (p:ℂ)*G1 fl k (λq=>((vB (Q3 a q):ℝ):ℂ)) q+G1 fl k (λq=>((vB (1+∑i,‖t i q‖^2):ℝ):ℂ)) q:=by
    funext q;rw[←gT fl k _ s1 s2];congr 1;funext y;push_cast;ring
   rw[h2,gS fl j _ (gQ fl s1 k) (gQ fl s2 k)]
  have h3:Lv fl (λx=>p*vB (Q3 a x)+vB (1+∑i,‖t i x‖^2)) x v=p*Lv fl (λx=>vB (Q3 a x)) x v+Lv fl (λx=>vB (1+∑i,‖t i x‖^2)) x v:=by
   rw[←q1];simp only[Qf,Lv,h1,add_mul,pU,jG]
  rw[h3];linarith[n2 x hx v]
 ·rw[q1];exact wS hp (n1 x hx v)
lemma gV[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ]{φ:G->ℝ}(hφ:P3 fl φ):∃(E:Submodule ℂ (Fin n->G->ℂ))(T:E→ₗ[ℂ]Lp ℂ 2 (G3 fl)),
 (∀v,v∈E↔∀j,P2 fl (v j))/\∀v:E,(T v:G->ℂ)=ᵐ[G3 fl]
   λx=>(∑j,G0 fl j (v.1 j) x)*((vA (φ x/2):ℝ):ℂ):=by
 let E:Submodule ℂ (Fin n->G->ℂ):=
  {carrier:={v| ∀j,P2 fl (v j)}
   add_mem':=λhu hv j=>eV fl (hu j) (hv j)
   zero_mem':=λ_=>eU fl
   smul_mem':=λc v hv j=>eS fl (dL fl c) (hv j)};have hm:∀v:E,MemLp (λx=>(∑j,G0 fl j (v.1 j) x)*((vA (φ x/2):ℝ):ℂ)) 2 (G3 fl):=λv=>by
  refine eD fl _ (eH fl v.2).1 (eH fl v.2).2 ((continuousOn_finsetSum _ λj _=>
   cV fl (gR fl (v.2 j).1 j)).mul (cV fl (eN fl hφ))) λx hx=>?_;rw[pA λj _=>dV fl j λh=>hx (aC4.2 ⟨j,h⟩),aG9]
 refine⟨E,{toFun:=λv=>(hm v).toLp,map_add':=?_,map_smul':=?_},
  λv=>Iff.rfl,λv=>(hm v).coeFn_toLp⟩
 ·intro u v;rw[←MemLp.toLp_add];refine MemLp.toLp_congr _ _ (oT λx=>?_);have h1:∀j,G0 fl j ((u+v).1 j) x=G0 fl j (u.1 j) x+G0 fl j (v.1 j) x:=λj=>by
   have:=dK fl j (bZ fl (u.2 j).1) (bZ fl (v.2 j).1) x;rw[←this];rfl
  simp only[h1,uA,pU];ring
 ·intro c v;rw[RingHom.id_apply,←MemLp.toLp_const_smul];refine MemLp.toLp_congr _ _ (oT λx=>?_);have h1:∀j,G0 fl j ((c•v).1 j) x=c*G0 fl j (v.1 j) x:=λj=>by
   have:=dH fl j (u:=λ_=>c) (dL fl c) (bZ fl (v.2 j).1) x;rw[dM,aG9,zI]at this;rw[←this];rfl
  simp only[h1,uB,xG,←pO];ring
lemma gW{h:G->ℂ}(hh:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) h fl.U)(j:Fin n)(x:G):G1 fl j h x=0:=by
 by_cases hx:x∈fl.U
 ·rw[K7 fl j h hx];exact N6 j _ _ ((N7 fl hh hx).differentiableAt (J7 fl hx))
 ·exact cY fl hx j
lemma gX[T2Space G][BorelSpace G][IsFiniteMeasureOnCompacts μ](hP:Q8 fl)(hA:Q7 fl){a:ℕ->G->ℂ}(ha:Q4 fl a)(h0:∀x,0<Q3 a x)(hle:∀i x,‖a i x‖^2<=Q3 a x)(hSm:Measurable (Q3 a))(ham:∀i,Measurable (a i)){φ:G->ℝ}{M:G->Fin n->Fin n->ℂ}(hC:P8 fl φ M)(hM:∀x∈fl.U,∀v,(n+1)*Lv fl (λy=>vB (Q3 a y)) x v<=Qf (M x) v){h:G->ℂ}(hh:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) h fl.U)(hhm:Measurable h){I:ENNReal}(hI:∫⁻x,‖h x‖ₑ^2*lB ((Q3 a x)⁻¹*vA (-φ x))∂(G3 fl)=I)(hIt:I<⊤)(r:ℕ)(η:Fin r->Fin n->G->ℂ)(hη:∀i j,P2 fl (η i j)):‖∑i:Fin r,∫x,a i x*conj (h x)*(((Q3 a x)⁻¹:ℝ):ℂ)*∑j,G0 fl j (η i j) x∂(G3 fl)‖ₑ^2<=lB ((n:ℝ)/(n+1))*I*∑i,∫⁻x,‖∑j,G0 fl j (η i j) x‖ₑ^2*lB (vA (φ x))∂(G3 fl):=by
 let q:ℕ->G->ℂ:=λi x=>conj (a i x)/((Q3 a x:ℝ):ℂ);have hq:=hA a ha (λx _ h=>(h0 x).ne' (by simp[Q3,h])) r;have q1:∀i x,‖q i x‖ₑ^2<=lB (Q3 a x)⁻¹:=λi x=>by
  rw[←ofReal_norm,←lR (wT _)];refine lP ?_;simp only[q,aM4,RCLike.norm_conj,iF,uZ (h0 x).le];rw[div_pow,aE1 (pow_pos (h0 x) 2)];have:=(h0 x).ne'
  calc
   _<=_:=hle i x
   _=_:=by field_simp
 have qm:∀i,Measurable (q i):=λi=>
  (iG.measurable.comp (ham i)).div (jO.comp hSm);have key:=hP φ M hC r (λi x=>q i x*h x) (λx=>lB ((n:ℝ)/(n+1))*(‖h x‖ₑ^2*lB (Q3 a x)⁻¹)) (lB ((n:ℝ)/(n+1))*I) (λi=>cG fl (hq.1 i) (N8 fl hh)) (λi=>(qm i).mul hhm) (λi=>?_) (((hhm.enorm.pow_const 2).mul hSm.inv.ennreal_ofReal).const_mul _) ?_ ?_ (λi j x=>conj (η i j x)) (λi j=>eT fl (hη i j))
 ·have d1:∀i x,Dv fl (λj x=>conj (η i j x)) x=conj (∑j,G0 fl j (η i j) x):=by
   intro i x;rw[Dv,map_sum];exact pF rfl λj _=>dI fl j (bZ fl (hη i j).1) x
  have d2:∀z:ℂ,‖conj z‖ₑ=‖z‖ₑ:=λz=>by rw[←ofReal_norm,←ofReal_norm,RCLike.norm_conj]
  simp only[d1,d2]at key;convert key using 2;rw[←d2,map_sum];congr 1;refine pF rfl λi _=>?_;rw[←aN5];refine aC1 (oT λx=>?_);simp only[q,map_mul,iR,jN,map_inv₀,iN];ring
 ·refine yP ?_ hIt;rw[←hI];refine xJ λx=>?_;rw[aF0,mul_pow,lO (aD3.2 (h0 x).le),←mul_assoc,mul_comm (‖q i x‖ₑ^2)];gcongr;exact q1 i x
 ·intro x hx v;have e1:∀(i:Fin r)j,G1 fl j (λx=>q i x*h x) x=G1 fl j (q i) x*h x:=
   λi j=>by
    rw[dG fl j (bZ fl (hq.1 i)) (bZ fl (N8 fl hh)),gW fl hh,aA5,zV]
  have e2:∑i:Fin r,∑j,G1 fl j (λx=>q i x*h x) x*conj (v i j)=h x*∑i:Fin r,∑j,G1 fl j (q i) x*conj (v i j):=by
   simp only[e1,pO];exact pF rfl λi _=>pF rfl λj _=>by ring
  have e3:=hq.2 x hx v;have e4:=pG λi(_:i∈pJ)=>hM x hx (v i);rw[←pO]at e4;rw[e2,aF0,mul_pow]
  beta_reduce
  rw[mul_left_comm,mul_assoc];gcongr;rw[←ofReal_norm,←lR (wT _),←lO (by positivity),
   ←lO (yS (by positivity) (aD3.2 (h0 x).le))];refine lP ?_;have h1:=(h0 x).ne';have h2:=aD3.2 (h0 x).le
  calc
   _=(Q3 a x)⁻¹*(Q3 a x*_):=by rw[←mul_assoc,aE9 h1,one_mul]
   _<=(Q3 a x)⁻¹*_:=yZ e3 h2
   _=(n:ℝ)/(n+1)*(Q3 a x)⁻¹*((n+1)*∑i,Lv fl (λy=>vB (Q3 a y)) x (v i)):=by field_simp
   _<=_:=yZ e4 (by positivity)
 ·rw[←hI,←aB9 _ _ lE];refine xJ λx=>yV ?_;rw[lO (aD3.2 (h0 x).le)];ring
open scoped InnerProductSpace
lemma gY[T2Space G][BorelSpace G](g:Lp ℂ 2 (G3 fl)){p:G->ℂ}(hp:ContinuousOn p fl.U){K:Set G}(hK:IsCompact K)(hKU:K⊆fl.U):∫⁻x in K,‖g x*fl.U.indicator p x‖ₑ^2∂(G3 fl)<⊤:=by
 obtain⟨C0,hC0⟩:=hK.exists_bound_of_continuousOn (hp.mono hKU);have h1:∫⁻x in K,‖g x*fl.U.indicator p x‖ₑ^2∂(G3 fl)<=∫⁻x in K,lB C0^2*‖g x‖ₑ^2∂(G3 fl):=by
  refine xD hK.measurableSet λx hx=>?_;rw[aF0,mul_pow,mul_comm,xK (hKU hx)];gcongr;rw[←ofReal_norm];exact lP (hC0 x hx)
 refine h1.trans_lt ?_;rw[aB9 _ _ (by simp)];refine lV (by simp) ((aF6 _ _).trans_lt ?_);rw[gM];simp
theorem gZ[T2Space G][SecondCountableTopology G][BorelSpace G][IsFiniteMeasureOnCompacts μ][μ.IsOpenPosMeasure](hP:Q8 fl)(hI:Q5 fl)(hA:Q7 fl){a:ℕ->G->ℂ}(ha:Q4 fl a)(h0:∀x,0<Q3 a x)(hs:∀x,HasSum (λi=>‖a i x‖^2) (Q3 a x))(hSm:Measurable (Q3 a))(ham:∀i,Measurable (a i)){φ:G->ℝ}{M:G->Fin n->Fin n->ℂ}(hC:P8 fl φ M)(hM:∀x∈fl.U,∀v,(n+1)*Lv fl (λy=>vB (Q3 a y)) x v<=Qf (M x) v){F:G->ℂ}(hF:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) F fl.U)(hFm:Measurable F){I:ENNReal}(hFI:∫⁻x,‖F x‖ₑ^2*lB ((Q3 a x)⁻¹*vA (-φ x))∂(G3 fl)=I)(hIt:I<⊤):∃f:ℕ->Lp ℂ 2 (G3 fl),∑'i,∫⁻x,‖f i x‖ₑ^2∂(G3 fl)<=(1+n)*I/\
 (∀i j θ,P2 fl θ->∫x,f i x*((vA (φ x/2):ℝ):ℂ)*G1 fl j θ x∂(G3 fl)=0)/\
 ∀ᵐx∂(G3 fl),HasSum (λi=>a i x*(f i x*((vA (φ x/2):ℝ):ℂ))) (F x):=by
 have s1:P3 fl (λx=>vB (Q3 a x)):=by simpa only[zI]using hI.logsm a ha 0 le_rfl λx _=>by simpa using h0 x
 have hφ:=hC.sm;let W:G->ℝ:=λx=>φ x+vB (Q3 a x);have hW:P3 fl W:=λx hx=>((hφ x hx).add (s1 x hx)).congr_of_eventuallyEq (oT λq=>by simp[W]);let e:G->ℝ:=λx=>vA (-vB (Q3 a x)/2);have hle:∀i x,‖a i x‖^2<=Q3 a x:=λi x=>
  le_hasSum (hs x) i λj _=>by positivity
 have hS:∀x,(Q3 a x)⁻¹=vA (-vB (Q3 a x)):=λx=>by rw[vO,vN (h0 x)]
 have hee:∀x,e x^2=(Q3 a x)⁻¹:=λx=>by
  rw[hS,←vK];congr 1;push_cast;ring
 have ex2:∀x,((e x:ℝ):ℂ)*((vA (-W x/2):ℝ):ℂ)*((vA (φ x/2):ℝ):ℂ)=(((Q3 a x)⁻¹:ℝ):ℂ):=λx=>by
  rw[←jJ,←jJ,←vG,←vG,hS];congr 2;simp only[W];ring
 have ex3:∀x,((e x:ℝ):ℂ)*((vA (W x/2):ℝ):ℂ)=((vA (φ x/2):ℝ):ℂ):=λx=>by
  rw[←jJ,←vG];congr 2;simp only[W];ring
 have ex4:∀x,((vA (-W x/2):ℝ):ℂ)*((vA (W x/2):ℝ):ℂ)=1:=λx=>by
  rw[←jJ,←vG];simp[neg_div]
 have hEs:∀(h:ℂ)(y:ℝ),‖h*((vA (y/2):ℝ):ℂ)‖ₑ^2=‖h‖ₑ^2*lB (vA y):=λh y=>by
  rw[aF0,mul_pow,←ofReal_norm (((vA (y/2):ℝ):ℂ)),iF,uZ (vJ _).le,←lR (vJ _).le,
   ←vK];congr 3;push_cast;ring
 have hE:∀(h:ℂ)x,‖h*((vA (-W x/2):ℝ):ℂ)‖ₑ^2=‖h‖ₑ^2*lB ((Q3 a x)⁻¹*vA (-φ x)):=λh x=>by
  rw[hEs,hS,←vG];congr 3;simp only[W];ring
 have mF:MemLp (λx=>F x*((vA (-W x/2):ℝ):ℂ)) 2 (G3 fl):=by
  refine eQ fl (hFm.aestronglyMeasurable.mul (dZ fl (cV fl (eM fl hW)))) ?_;simp only[hE];rwa[hFI]
 let F₀:Lp ℂ 2 (G3 fl):=mF.toLp;have hF₀:F₀=ᵐ[G3 fl]_:=mF.coeFn_toLp;have hF₀n:‖F₀‖ₑ^2=I:=by
  rw[←gM,←hFI];refine aH2 ?_;filter_upwards[hF₀]with x hx;rw[hx,hE]
 let c:ℕ->G->ℂ:=λi x=>conj (a i x)*((e x:ℝ):ℂ);have hcm:∀i,Measurable (c i):=λi=>
  (iG.measurable.comp (ham i)).mul (jO.comp (((Real.measurable_log.comp hSm).neg.div_const 2).exp));have hc1:∀x,∑'i,‖c i x‖ₑ^2=1:=λx=>by
  have h1:∀i,‖c i x‖ₑ^2=lB (‖a i x‖^2*(Q3 a x)⁻¹):=λi=>by
   rw[←ofReal_norm,←lR (wT _),zE,mul_pow,RCLike.norm_conj,iF,uP,sq_abs,hee]
  have h2:=(hs x).mul_right (Q3 a x)⁻¹;rw[wM (h0 x).ne']at h2;rw[tsum_congr h1,←nO (λi=>yS (by positivity) (aD3.2 (h0 x).le)) h2.summable,h2.tsum_eq,mN]
 obtain⟨-,P,hPf⟩:=gO (ν:=G3 fl) c hcm (oT hc1);obtain⟨E,T,hTE,hT⟩:=gV fl hφ;let E₁:Submodule ℂ (Lp ℂ 2 (G3 fl)):=
  {carrier:={w| ∃h:G->ℂ,MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) h fl.U/\Measurable h/\w=ᵐ[G3 fl]λx=>h x*((vA (-W x/2):ℝ):ℂ)}
   add_mem':=by
    rintro u v ⟨h,h1,h2,h3⟩ ⟨h',h1',h2',h3'⟩;refine⟨λx=>h x+h' x,h1.add h1',h2.add h2',?_⟩;filter_upwards[h3,h3',Lp.coeFn_add u v]with x g1 g2 g3;rw[g3,uA,g1,g2,add_mul]
   zero_mem':=⟨λ_=>0,mdifferentiableOn_const,yX,by
    filter_upwards[Lp.coeFn_zero ℂ 2 (G3 fl)]with x hx;rw[hx,aG9,uD]⟩
   smul_mem':=by
    rintro z u ⟨h,h1,h2,h3⟩;refine⟨λx=>z*h x,h1.const_smul z,h2.const_mul z,?_⟩;filter_upwards[h3,Lp.coeFn_smul z u]with x g1 g3;rw[g3,uB,g1,xG,mul_assoc]};have hFE:F₀∈E₁:=⟨F,hF,hFm,hF₀⟩;have est:∀w∈E₁,∀(r:ℕ)(η:Fin r->E),‖∑i:Fin r,⟪P w i,T (η i)⟫_ℂ‖^2<=(n:ℝ)/(n+1)*‖w‖^2*∑i,‖T (η i)‖^2:=by
  rintro w ⟨h,hh,hhm,hw⟩ r η;have hi:∫⁻x,‖h x‖ₑ^2*lB ((Q3 a x)⁻¹*vA (-φ x))∂(G3 fl)=‖w‖ₑ^2:=by
   rw[←gM];refine aH2 ?_;filter_upwards[hw]with x hx;rw[hx,hE]
  have q:=gX fl hP hA ha h0 hle hSm ham hC hM hh hhm hi (by simp) r (λi=>(η i).1) (λi=>(hTE _).1 (η i).2);have q1:∀i:Fin r,∫x,a i x*conj (h x)*(((Q3 a x)⁻¹:ℝ):ℂ)*∑j,G0 fl j ((η i).1 j) x∂(G3 fl)=⟪P w i,T (η i)⟫_ℂ:=λi=>by
   rw[eP fl (EventuallyEq.refl _ _) (hT (η i))];refine aC1 ?_;filter_upwards[hPf w i,hw]with x g1 g2;rw[g1,g2,←ex2 x];simp only[c,map_mul,iR,iN];ring
  have q2:∀i:Fin r,∫⁻x,‖∑j,G0 fl j ((η i).1 j) x‖ₑ^2*lB (vA (φ x))∂(G3 fl)=‖T (η i)‖ₑ^2:=λi=>by
   rw[←gM];refine aH2 ?_;filter_upwards[hT (η i)]with x hx;rw[hx,hEs]
  rw[pF rfl λi _=>q1 i,pF rfl λi _=>q2 i]at q;have q3:=nR (by
   refine lL (lL lE (by simp)) ?_;exact nW.2 λi _=>by simp) q;rw[mV,mV,ENNReal.toReal_sum λi _=>by simp,
   mX (by positivity)]at q3;simpa only[oI,toReal_enorm]using q3
 obtain⟨f,hf1,hf2,hf3⟩:=gL T P E₁ F₀ n est;have hwf:∀i j θ,P2 fl θ->∫x,f i x*((vA (φ x/2):ℝ):ℂ)*G1 fl j θ x∂(G3 fl)=0:=by
  intro i j θ hθ;have hv:∀k,P2 fl ((tY j (λx=>conj (θ x)):Fin n->G->ℂ) k):=λk=>by
   by_cases h:k=j
   ·subst h;rw[uG];exact eT fl hθ
   ·rw[uF h];exact eU fl
  have h1:=hf2 i ⟨_,(hTE _).2 hv⟩;rw[eP fl (EventuallyEq.refl _ _) (hT _)]at h1;have h2:∀x,∑k,G0 fl k ((tY j (λx=>conj (θ x)):Fin n->G->ℂ) k) x=conj (G1 fl j θ x):=λx=>by
   rw[oY j (λk _ hk=>by
    rw[uF hk];exact dM fl k 0 x) (by simp),uG,
    dJ fl j (bZ fl hθ.1)]
  apply(starRingEnd ℂ).injective;rw[zN,←h1,←aN5];refine aC1 (oT λx=>?_);simp only[h2,map_mul,iN];ring
 set g:Lp ℂ 2 (G3 fl):=kN P.toContinuousLinearMap f with hgd;have hg:=gP (ν:=G3 fl) c hcm (oT hc1) P hPf f;rw[←hgd]at hg;have cW:=cV fl (eN fl hW);have weyl:∀(j:Fin n)(θ:G->ℂ),G2 fl ∞ θ->HasCompactSupport θ->tsupport θ⊆fl.U->∫x,g x*fl.U.indicator (λx=>((vA (W x/2):ℝ):ℂ)) x*G1 fl j θ x∂(G3 fl)=0:=by
  intro j θ h1 h2 h3;have mv:MemLp (λx=>conj (((vA (W x/2):ℝ):ℂ)*G1 fl j θ x)) 2 (G3 fl):=eD fl (tsupport θ) h2 h3 (iG.comp_continuousOn
   (cW.mul (cV fl (gQ fl h1 j)))) λx hx=>by rw[dU fl j hx,aA5,zN]
  have h4:⟪mv.toLp,g⟫_ℂ=0:=by
   rw[hgd,kP];change⟪P mv.toLp,f⟫_ℂ=0;rw[lp.inner_eq_tsum];refine(tsum_congr λi=>?_).trans tsum_zero;rw[eP fl (hPf _ i) (EventuallyEq.refl _ _),
    ←hwf i j _ (eS fl (N8 fl (ha.hol i)) ⟨h1,h2,h3⟩)];refine aC1 ?_;filter_upwards[mv.coeFn_toLp]with x hx;rw[hx,dG fl j (bZ fl (N8 fl (ha.hol i))) (bZ fl h1),gW fl (ha.hol i),←ex3 x];simp only[c,map_mul,iR,iN];ring
  rw[eP fl mv.coeFn_toLp (EventuallyEq.refl _ _)]at h4;rw[←h4];refine aC1 ?_;filter_upwards[dW fl]with x hx;rw[xK hx,iR];ring
 obtain⟨G₁,hG,hae⟩:=P0 fl _ ((Lp.stronglyMeasurable g).measurable.mul (dY fl cW)) (λK hK hKU=>gY fl g cW hK hKU) weyl;have hgE:g∈E₁:=by
  refine⟨fl.U.indicator G₁,hG.congr λx hx=>xK hx _,dY fl hG.continuousOn,?_⟩;filter_upwards[dW fl,(eY fl).ae_le hae]with x hx h1;simp only[tZ,xK hx]at h1;rw[xK hx,←h1,mul_assoc,mul_comm (((vA (W x/2):ℝ):ℂ)),ex4,mul_one]
 have hgF:g=F₀:=by
  have h1:=hf3 _ (E₁.sub_mem hgE hFE);have h2:⟪g,g-F₀⟫_ℂ=⟪f,P (g-F₀)⟫_ℂ:=kO _ _ _;rw[←h2,←aL9,←inner_sub_left,inner_self_eq_zero,aL9]at h1;exact h1
 refine⟨λi=>f i,?_,hwf,?_⟩
 ·rw[tsum_congr λi=>gM (f i),gN,←hF₀n];have h1:=lP hf1;rw[lO (by positivity),lR (wT _),lR (wT _),ofReal_norm,ofReal_norm,nP (by positivity) one_pos.le,lN,mN,add_comm]at h1;exact h1
 ·rw[hgF]at hg;filter_upwards[hg,hF₀]with x h1 h2;have h3:=h1.mul_right ((vA (W x/2):ℝ):ℂ);rw[h2,mul_assoc,ex4,mul_one]at h3;have h4:(λi=>a i x*(f i x*((vA (φ x/2):ℝ):ℂ)))=
   λi=>conj (c i x)*f i x*((vA (W x/2):ℝ):ℂ):=funext λi=>by
   rw[←ex3 x];simp only[c,map_mul,iR,iN];ring
  rw[h4];exact h3
end
section
variable {n:ℕ}{G:Type*}[TopologicalSpace G][Group G][IsTopologicalGroup G][T2Space G][SecondCountableTopology G][ChartedSpace (V n) G][LieGroup 𝓘(ℂ,V n) ω G][MeasurableSpace G][BorelSpace G]{μ:Measure G}[μ.IsHaarMeasure](fl:v6 n G μ)
theorem hV(hP:Q8 fl)(hI:Q5 fl)(hA:Q7 fl)(hM:b7 n μ):b9 n G μ:=by
 intro a ha hs h0 J t ht N F hF hfin;have ft:∀x,Sq a x≠⊤:=λx=>by
  obtain⟨_,_,hx,C,hC⟩:=hs x;exact((hC x hx).trans_lt nK).ne
 have hSp:∀x,0<Q3 a x:=λx=>oP (h0 x) (ft x);have hsum:∀x,HasSum (λi=>‖a i x‖^2) (Q3 a x):=λx=>by
  have:=ENNReal.hasSum_toReal (ft x);rw[Q3,Sq,nQ λi=>by simp];simpa only[oI,toReal_enorm]using this
 have hSq:∀x,lB (Q3 a x)=Sq a x:=λx=>nF (ft x);have ham:∀i,Measurable (a i):=λi=>(ha i).continuous.measurable;have hSm:Measurable (Q3 a):=(rX λi=>(ham i).enorm.pow_const 2:Measurable (Sq a)).ennreal_toReal;have haU:Q4 fl a:=⟨λi=>(ha i).mdifferentiableOn,λx _=>hs x⟩;obtain⟨M,hC,hCM⟩:=gU fl hI haU hSp (λj=>(ht j).mdifferentiableOn) N;set φ:G->ℝ:=λx=>((n+1+N:ℕ):ℝ)*vB (Q3 a x)+vB (1+∑i,‖t i x‖^2)with hφd;let D:G->ENNReal:=λx=>Sq a x^(n+1+N)*Th t x;have hD:∀x,lB (vA (φ x))=D x:=λx=>by
  have h1:(0:ℝ)<1+∑i,‖t i x‖^2:=by positivity
  simp only[hφd,D];rw[vG,vK,vN (hSp x),vN h1,lO (aC6 (hSp x).le _),lR (hSp x).le,hSq,nP one_pos.le (by positivity),mN,mL λi _=>by positivity];simp only[lR (wT _),ofReal_norm,Th]
 have hD0:∀x,D x≠0:=λx=>by
  rw[←hD];exact(mO.2 (vJ _)).ne'
 have hDt:∀x,D x≠⊤:=λx=>by
  rw[←hD];exact lE
 have hDm:Measurable D:=q9 ha ht (n+1+N);have aeU:∀ᵐx∂μ,x∈fl.U:=mem_ae_iff.2 fl.null;have hJm:Measurable fl.J:=fl.holJ.continuous.measurable;have hν:∀q:G->ENNReal,Measurable q->∫⁻x,q x∂(G3 fl)=∫⁻x,‖fl.J x‖ₑ^2*q x∂μ:=
  λq hq=>aC0 _ (hJm.enorm.pow_const 2) hq;let F':G->ℂ:=fl.U.indicator λx=>F x*(fl.J x)⁻¹;have hF0:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) (λx=>F x*(fl.J x)⁻¹) fl.U:=λx hx=>
  (hF x).mdifferentiableWithinAt.mul
    ((aM3 (fl.J_ne x hx)).comp_mdifferentiableWithinAt
      (fl.holJ x).mdifferentiableWithinAt);have hF1:MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ) F' fl.U:=hF0.congr λx hx=>xK hx _;have hF2:Measurable F':=dY fl hF0.continuousOn;have hFJ:∀x∈fl.U,fl.J x*F' x=F x:=λx hx=>by
  have:=fl.J_ne x hx;simp only[F',xK hx];field_simp
 have hFI:∫⁻x,‖F' x‖ₑ^2*lB ((Q3 a x)⁻¹*vA (-φ x))∂(G3 fl)=∫⁻x,‖F x‖ₑ^2/(Sq a x^(n+2+N)*Th t x)∂μ:=by
  have h1:∀x,lB ((Q3 a x)⁻¹*vA (-φ x))=(Sq a x*D x)⁻¹:=λx=>by
   rw[vO,←mul_inv,nH (mul_pos (hSp x) (vJ _)),lO (hSp x).le,hSq,hD]
  simp only[h1];rw[hν (λx=>‖F' x‖ₑ^2*(Sq a x*D x)⁻¹) ((hF2.enorm.pow_const 2).mul ((rX λi=>(ham i).enorm.pow_const 2:Measurable (Sq a)).mul hDm).inv)];refine aH2 ?_;filter_upwards[aeU]with x hx;rw[←mul_assoc,←mul_pow,←aF0,hFJ x hx,aD1];congr 2;simp only[D];ring
 obtain⟨f,f1,f2,f3⟩:=gZ fl hP hI hA haU hSp hsum hSm ham hC hCM hF1 hF2 hFI hfin;have hfm:∀i,Measurable (f i):=λi=>(Lp.stronglyMeasurable (f i)).measurable;let P:G->ℂ:=fl.U.indicator λx=>((vA (φ x/2):ℝ):ℂ);have hPm:Measurable P:=dY fl (cV fl (eN fl hC.sm));have hPU:∀x∈fl.U,P x=((vA (φ x/2):ℝ):ℂ):=λx hx=>xK hx _;have hPD:∀x∈fl.U,‖P x‖ₑ^2=D x:=λx hx=>by
  rw[hPU x hx,←hD,←ofReal_norm,iF,uZ (vJ _).le,
   ←lR (vJ _).le,←vK];congr 2;push_cast;ring
 have hN:∀i x,x∈fl.U->‖fl.J x*(f i x*P x)‖ₑ^2=‖fl.J x‖ₑ^2*‖f i x‖ₑ^2*D x:=λi x hx=>by rw[aF0,aF0,mul_pow,mul_pow,hPD x hx,mul_assoc]
 have hbd:=λK(hK:IsCompact K)=>v1 (v3 hs ht (n+1+N)) hK;have key:∀i,∃H:G->ℂ,a0 n H/\∀ᵐx∂μ,fl.J x*(f i x*P x)=H x:=by
  intro i;refine P1 fl (λx=>f i x*P x) ((hfm i).mul hPm) (λK hK=>?_)
   λj θ h1 h2 h3=>?_
  ·obtain⟨C,hCK⟩:=hbd K hK
   calc
    ∫⁻x in K,‖fl.J x*(f i x*P x)‖ₑ^2∂μ
    <=∫⁻x in K,C*(‖fl.J x‖ₑ^2*‖f i x‖ₑ^2)∂μ:=by
     refine aL3 ?_;filter_upwards[aH3 aeU,aI4 hK.measurableSet]with x hx hxK;rw[hN i x hx,mul_comm];gcongr;exact hCK x hxK
    _<=C*∫⁻x,‖fl.J x‖ₑ^2*‖f i x‖ₑ^2∂μ:=by
     rw[aB9 _ _ lM];gcongr;exact sK
    _<⊤:=by
     rw[←hν _ ((hfm i).enorm.pow_const 2),gM];exact lV nK (by simp)
  ·rw[←f2 i j θ ⟨h1,h2,h3⟩];refine aC1 ?_;filter_upwards[dW fl]with x hx;rw[hPU x hx]
 choose h hh1 hh2 using key;have hL:∀i,∫⁻x,‖h i x‖ₑ^2/D x∂μ=∫⁻x,‖f i x‖ₑ^2∂(G3 fl):=λi=>by
  rw[hν _ ((hfm i).enorm.pow_const 2)];refine aH2 ?_;filter_upwards[aeU,hh2 i]with x hx h1;rw[←h1,hN i x hx,oJ (hD0 x) (hDt x)]
 have hLs:∑'i,∫⁻x,‖h i x‖ₑ^2/D x∂μ<=(1+n)*∫⁻x,‖F x‖ₑ^2/(Sq a x^(n+2+N)*Th t x)∂μ:=by
  rw[tsum_congr hL];exact f1
 refine⟨h,hh1,λx=>?_,hLs⟩;have hgood:∀ᵐx∂μ,HasSum (λi=>a i x*h i x) (F x):=by
  filter_upwards[aeU,O9 fl f3,ae_all_iff.2 hh2]with x hx h1 h2;have h3:=h1.mul_left (fl.J x);rw[hFJ x hx]at h3;have h4:(λi=>a i x*h i x)=λi=>
   fl.J x*(a i x*(f i x*((vA (φ x/2):ℝ):ℂ))):=funext λi=>by
   rw[←h2 i,hPU x hx];ring
  rw[h4];exact h3
 refine v4 hM ha hs hh1 (λK hK=>?_) hF (Measure.dense_of_ae hgood) (λx hx=>hx) x;obtain⟨C,hCK⟩:=hbd K hK;refine aB6 (lL (lM (r:=C)) (aB6 (lL (by simp) hfin.ne) hLs)) ?_;rw[←mP];refine lS λi=>?_;rw[←aB9 _ _ lM];refine yU (xD hK.measurableSet λx hx=>?_) (aF6 _ _)
 calc
  ‖h i x‖ₑ^2=D x*(‖h i x‖ₑ^2/D x):=
   (mY (hD0 x) (hDt x)).symm
  _<=_:=by
   gcongr;exact hCK x hx
end
section
universe u
theorem iA:type_of% @OMA.S_arxiv_2002_03617.main.{u}:=u8 λn G _ _ _ _ _ _ _ _ _ μ _ hst hG hsep=>by
 obtain⟨H⟩:=g9 (n:=n) (G:=G) hsep;obtain⟨fl⟩:=S6 hst H μ;have hI:=bY fl;have hP:=fS fl (fL fl (bG fl)) (fQ fl hI);exact⟨gJ fl hP hI (U3 fl),hV fl hP hI (V4 fl hI) d6⟩
end
end OMA.S_arxiv_2002_03617

open OMA.S_arxiv_2002_03617
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03617.main := by
  exact OMA.S_arxiv_2002_03617.iA
