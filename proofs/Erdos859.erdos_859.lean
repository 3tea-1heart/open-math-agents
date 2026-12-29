import FormalConjectures.ErdosProblems.«859»
import Mathlib

/- Erdős 859。根据 Liam Kruer 和 Jensen Kohlmeyer 的反证移植。
   https://github.com/JENW1N/complete-math-solutions/blob/main/accepted/erdos859.lean
   改用调和平均上界与分离点集的负矩估计。
-/
/-
Prime reciprocal estimate adapted from the PNT+ project, Apache-2.0.
Upstream: AlexKontorovich/PrimeNumberTheoremAnd
Commit: a5154676af9aa3095150ee410cdda80555aa0642
File: PrimeNumberTheoremAnd/IEANTN/Mertens.lean
Upstream source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/
blob/a5154676af9aa3095150ee410cdda80555aa0642/PrimeNumberTheoremAnd/IEANTN/Mertens.lean
The upstream Apache-2.0 license is reproduced at the end of this file.

Changes: retained only the dependency closure of E₂p.abs_le; removed blueprint
metadata; used a larger bound in E₁p.bounded to omit unused sharp estimates;
put all declarations in an isolated namespace.  Further Lean-version fixes
are recorded in the checked source and port notes.
-/

noncomputable section
open scoped Classical
open _root_ renaming Real -> R,Nat -> N
abbrev D:=Finset N
abbrev zS:=Set R
open _root_ renaming AddCircle->zi,AddCircle.addOrderOf_period_div->jT,AddCircle.haarAddCircle->wk,ContinuousLinearMap.lsmul->wN,ContinuousLinearMap.lsmul_apply->jU,DecidableEq->zj,DecidablePred->zs,Disjoint->zm,ENNReal.ofReal->yL,ENNReal.ofReal_mul->w2,ENNReal.ofReal_ne_top->w4,ENNReal.ofReal_one->jS,ENNReal.toReal_mono->jK,ENNReal.toReal_mul->jX,ENNReal.toReal_ofReal->wA,Equiv.Perm->wf,Equiv.apply_symm_apply->jG,Equiv.piSplitAt->js,Equiv.piSplitAt_symm_apply->jE,Erdos859.DivisorSumSet->yV,False.elim->y3,Filter.Eventually.of_forall->yX,Filter.Tendsto->zg,Filter.atTop->zc,Filter.tendsto_atTop_mono->x2,Fin.addCases->wT,Fin.append->wq,Fin.ext->wo,Fin.snoc->y6,Fin.snoc_castSucc->wR,Fin.snoc_last->wS,Fin.sum_univ_eq_sum_range->wM,Finset->ze,Finset.card_image_of_injective->yc,Finset.card_le_card->xl,Finset.card_univ->xa,Finset.filter_subset->zV,Finset.induction_on->wK,Finset.inter_eq_left->yA,Finset.inter_eq_right->yB,Finset.inter_subset_left->z4,Finset.inter_union_distrib_left->yg,Finset.mem_biUnion->yp,Finset.mem_erase->yy,Finset.mem_filter->zH,Finset.mem_image->yq,Finset.mem_image_of_mem->xL,Finset.mem_insert->yt
open _root_ renaming Finset.mem_insert_of_mem->z3,Finset.mem_insert_self->zP,Finset.mem_inter->yo,Finset.mem_powerset->ym,Finset.mem_range->yn,Finset.mem_sdiff->ys,Finset.mem_union->yw,Finset.mem_univ->zq,Finset.prod_const->xu,Finset.prod_div_distrib->xe,Finset.prod_dvd_prod_of_subset->xW,Finset.prod_insert->xd,Finset.prod_le_prod->w6,Finset.prod_mul_distrib->zX,Finset.prod_ne_zero_iff->yz,Finset.range->zf,Finset.single_le_sum->xb,Finset.sum_coe_sort->xT,Finset.sum_comm->zE,Finset.sum_const->zL,Finset.sum_div->zD,Finset.sum_fiberwise_eq_sum_filter->yd,Finset.sum_filter_add_sum_filter_not->yj,Finset.sum_image->xk,Finset.sum_insert->xp,Finset.sum_le_sum_of_subset_of_nonneg->j1,Finset.sum_range_add->xP,Fintype->zd,Fintype.card->yO,Fintype.card_fin->wd,Fintype.piFinset->wt,Fintype.prod_sum->jD,Function.Injective->yM,Function.Periodic->wI,Function.Surjective->jP,Function.comp_def->y4,Function.extend->jz,IsCompact->zC,Measurable->zA,MeasureTheory.Integrable->zz,MeasureTheory.IsProbabilityMeasure->zZ,MeasureTheory.Measure->zY,MeasureTheory.Measure.isProbabilityMeasure_map->j3,MeasureTheory.Measure.map->yR,MeasureTheory.Measure.map_apply->wC,MeasureTheory.Measure.map_map->w1,MeasureTheory.Measure.restrict_apply->jw,MeasureTheory.Measure.restrict_apply_univ->j2
open _root_ renaming MeasureTheory.integrableOn_const->xC,MeasureTheory.integral_const_mul->xK,MeasureTheory.volume->zh,Monotone->zx,Nat.Coprime->yP,Nat.Coprime.prod_right->jO,Nat.IsPractical->y8,Nat.ModEq->yN,Nat.Prime->yQ,Nat.add_comm->jq,Nat.add_sub_cancel->jW,Nat.add_sub_of_le->jY,Nat.cast_add->yZ,Nat.cast_mul->yY,Nat.cast_nonneg->yK,Nat.cast_ofNat->yT,Nat.cast_one->yW,Nat.cast_pos->wg,Nat.cast_pow->wF,Nat.cast_prod->wm,Nat.cast_sub->wZ,Nat.cast_sum->wW,Nat.cast_zero->w0,Nat.ceil_lt_add_one->wn,Nat.coprime_primes->wL,Nat.dvd_factorial->jN,Nat.factorial_ne_zero->jB,Nat.factorial_pos->wv,Nat.factorial_succ->jJ,Nat.floor_le->ws,Nat.floor_lt->w9,Nat.floor_natCast->j0,Nat.le_add_right->jL,Nat.le_ceil->y1,Nat.le_floor->wO,Nat.le_floor_iff->y9,Nat.le_of_dvd->wx,Nat.lt_floor_add_one->w7,Nat.lt_succ_self->jr,Nat.mem_divisors->y7,Nat.mod_lt->wU,Nat.mul_comm->wJ,Nat.mul_le_mul_left->wP,Nat.mul_le_mul_right->wl,Nat.one_le_iff_ne_zero->jV,Nat.pos_of_mem_divisors->wE,Nat.pos_of_ne_zero->ww,Nat.pow_le_pow_right->wY
open _root_ renaming Nat.sub_add_cancel->jQ,Nat.sub_le->w3,Nat.succ_le_of_lt->jC,Nat.zero_le->wH,NeZero->zG,Or.inl->wh,Or.inr->wa,Pairwise->zt,Real.add_one_le_exp->xz,Real.exp->Q,Real.exp_le_exp->yk,Real.exp_le_one_iff->yI,Real.exp_neg->zM,Real.le_log_iff_exp_le->xw,Real.log->Z,Real.log_exp->zU,Real.log_lt_log_iff->xR,Real.log_natCast_nonneg->xG,Real.lt_log_iff_exp_lt->xx,Real.norm_eq_abs->wV,Real.one_le_exp_iff->yu,Real.pi->yS,Real.rpow_def_of_pos->xt,Real.rpow_le_rpow->xE,Real.rpow_le_rpow_of_exponent_le->xS,Real.rpow_pos_of_pos->jA,Real.sqrt->zr,Real.tendsto_log_atTop->xZ,Real.volume_Ioc->jv,Set.Icc->yJ,Set.Icc_subset_Icc->jR,Set.Iic->wu,Set.Ioc->yU,Set.Ioi->wi,Set.indicator_apply->wc,Set.indicator_of_mem->wr,Set.indicator_of_notMem->wy,Set.inter_subset_left->jF,Set.mem_Icc->wz,Set.mem_iUnion->y5,Set.mem_inter_iff->jI,Set.mem_ofPred_eq->wj,Set.mem_preimage->wB,Set.sdiff_subset->wG,Set.uIcc_of_le->w8,Subtype.ext->y2,Tuple.monotone_sort->ju,Tuple.sort->wp
open _root_ renaming UnitAddCircle.norm_eq->jH,ZMod.stdAddChar->we,ZMod.toAddCircle->jt,abs_le->yE,abs_of_nonneg->xF,add_nonneg->xc,add_pos_of_nonneg_of_pos->yb,add_sub_cancel_left->x8,add_zero->zO,congrArg->zy,dist_zero_right->x1,div_le_div₀->xX,div_mul_cancel₀->xO,div_mul_eq_mul_div->xo,dvd_trans->xn,geom_sum_Ico_le_of_lt_one->x5,half_pos->xf,if_false->xh,if_neg->zp,if_pos->zn,isCompact_Icc->xU,le_add_of_nonneg_left->ya,le_add_of_nonneg_right->xr,le_mul_of_one_le_left->x3,le_mul_of_one_le_right->xB,le_of_not_gt->xH,le_refl->z7,le_rfl->zo,lt_of_le_of_ne->x0,lt_of_lt_of_le->xm,lt_or_gt_of_ne->xV,max_eq_left->xJ,measurableSet_Iic->xN,measurableSet_le->xq,measurable_fst->xM,measurable_snd->xD,min_le_left->xy,min_le_right->xI,mul_ite->zI,mul_left_comm->xs,mul_lt_mul_of_pos_right->x7,mul_one->zk,mul_one_div->z2,mul_pow->z5,mul_zero->zl,one_div->zK,one_mul->zu,one_pow->z9
open _root_ renaming pow_add->zJ,pow_nonneg->zQ,pow_pos->zB,pow_succ->zw,smul_eq_mul->z1,squeeze_zero->xA,sub_le_sub_right->x6,sub_nonneg->yD,sub_pos->yC,sub_zero->z6,tendsto_const_div_atTop_nhds_zero_nat->xQ,tendsto_finsetSum->x4,tendsto_pow_atTop_atTop_of_one_lt->yh,tendsto_pow_atTop_nhds_zero_of_lt_one->yi,true_and->xj,zero_add->zT,zero_le_one->z8,zero_lt_one->yH,zero_mul->xg

open scoped Classical
section
open Filter Asymptotics Finset
open scoped Topology
namespace V859
alias ua:=mul_le_mul_of_nonneg_left
alias ub:=mul_le_mul_of_nonneg_right
alias uc:=div_le_div_of_nonneg_right
alias ud:=div_le_div_of_nonneg_left
alias ue:=mul_nonneg
alias uf:=one_div_le_one_div_of_le
alias ug:=div_le_iff₀
alias uh:=le_div_iff₀
alias ui:=div_lt_iff₀
alias uj:=add_le_add
alias uk:=sq_nonneg
alias ul:=pow_le_pow_left₀
alias um:=pow_le_pow_right₀
alias un:=div_nonneg
alias uo:=one_le_pow₀
alias up:=div_pos
alias uq:=mul_pos
alias ur:=le_trans
alias us:=mul_le_mul
alias ut:=mul_div_assoc
alias uu:=div_eq_mul_inv
alias uv:=mul_comm
alias uw:=mul_assoc
alias ux:=div_le_div_iff₀
alias uy:=nsmul_eq_mul
alias uz:=le_max_right
alias uA:=le_max_left
alias uB:=lt_of_not_ge
alias uC:=not_lt_of_ge
alias uD:=div_le_one
alias uE:=tendsto_natCast_atTop_atTop
alias uF:=measurableSet_Icc
alias uG:=measurable_const
alias uH:=Finset.sum_congr
alias uI:=Finset.sum_le_sum
alias uJ:=Finset.sum_le_sum_of_subset_of_nonneg
alias uK:=Finset.prod_congr
alias uL:=Finset.prod_le_prod
alias uM:=Finset.prod_nonneg
alias uN:=Finset.sum_nonneg
alias uO:=Finset.prod_pos
alias uP:=Finset.sum_add_distrib
alias uQ:=Finset.mul_sum
alias uR:=Finset.sum_filter
alias uS:=Finset.sum_sub_distrib
alias uT:=Real.log_le_sub_one_of_pos
alias uU:=Real.log_pos
alias uV:=Real.log_nonneg
alias uW:=Real.log_mul
alias uX:=Real.log_le_log
alias uY:=Real.log_div
alias uZ:=Real.log_pow
alias u0:=Real.log_le_iff_le_exp
alias u1:=Real.exp_pos
alias u2:=Real.rpow_pos_of_pos
alias u3:=Real.exp_log
alias u4:=Real.exp_add
alias u5:=Real.exp_nat_mul
alias u6:=Real.log_le_log_iff
alias u7:=Real.rpow_natCast
alias u8:=Filter.eventually_ge_atTop
alias u9:=Filter.eventually_gt_atTop
alias va:=MeasureTheory.measureReal_nonneg
alias vb:=MeasureTheory.measureReal_mono
alias vc:=MeasureTheory.measure_ne_top_of_subset
lemma UD{t n m:N}(U:n≠0)(T:m≠0)(Y:yN t.factorial n m):n∈yV t↔m∈yV t:=by
 have transfer {a b:N}(S:b≠0) (P:yN t.factorial a b) (O:a∈yV t):b∈yV t:=by
  obtain⟨s,M,X⟩:=O;refine⟨s,?_,X⟩;intro i W;have V:i∈a.divisors:=M W;have L:0< i:=wE V
  have K:i<=t:=by
   rw[X];exact xb (fun j _=>wH j) W
  exact y7.mpr ⟨(P.dvd_iff (jN L K)).mp (y7.mp V).1,S⟩
 exact⟨transfer T Y,transfer U Y.symm⟩
lemma g8{f:N->R}{m:N}(Y:wI f m)(q:N):∑i∈zf (q*m),f i=(q:R)*∑i∈zf m,f i:=by
 induction q with
 | zero=> simp
 | succ q ih=>
  rw[Nat.succ_mul,xP,ih]
  have X:(∑i∈zf m,f (q*m+i))=∑i∈zf m,f i:=by
   apply uH rfl;intro i _;simpa[add_comm] using Y.nat_mul q i
  rw[X,yZ,yW];ring
lemma g7{f:N->R}{m:N}(Y:wI f m)(n:N):∑i∈zf n,f i=(n/m:N)*(∑i∈zf m,f i)+∑i∈zf (n % m),f i:=by
 conv_lhs=> rw[←Nat.div_add_mod n m,wJ m (n/m)]
 rw[xP,g8 Y];congr 1;apply uH rfl;intro i _;simpa[add_comm] using Y.nat_mul (n/m) i
lemma Oy{f:N->R}{m:N}(Y:0< m)(P:wI f m)(V:∀i,0<=f i)(U:∀i,f i<=1):zg (fun n:N=>(∑i∈zf n,f i)/n) zc (𝓝 ((∑i∈zf m,f i)/m)):=by
 let s:=∑i∈zf m,f i;have T:(0:R)< m:=mod_cast Y;have O:0<=s:=uN (fun i _=>V i)
 have M:s<=m:=by
  calc
   s<=∑_i∈zf m,(1:R):=uI (fun i _=>U i)
   _=m:=by simp
 have L:0<=s/m:=un O T.le;have K:s/m<=1:=(uD T).mpr M
 have J:∀n:N,|(∑i∈zf n,f i)-(n:R)*(s/m)|<=m:=by
  intro n;have G:0<=∑i∈zf (n % m),f i:=uN (fun i _=>V i)
  have F:(∑i∈zf (n % m),f i)<=m:=by
   calc
    _<=∑_i∈zf (n % m),(1:R):=uI (fun i _=>U i)
    _=(n % m:N):=by simp
    _<=(m:R):=mod_cast (wU n Y).le
  have E:(0:R)<=(n % m:N)*(s/m):=ue (yK _) L
  have d9:(n % m:N)*(s/m)<=(m:R):=by
   calc
    _<=(n % m:N)*(1:R):=ua K (yK _)
    _<=(m:R):=by simpa using (show ((n % m:N):R)<=m by
     exact_mod_cast (wU n Y).le)
  have X:(n:R)=m*(n/m:N)+(n % m:N):=by
   exact_mod_cast (Nat.div_add_mod n m).symm
  rw[g7 P,X];change |(n/m:N)*s+(∑i∈zf (n % m),f i) -(m*(n/m:N)+(n % m:N))*(s/m)|<=m
  have W:(n/m:N)*s+(∑i∈zf (n % m),f i) -(m*(n/m:N)+(n % m:N))*(s/m)=(∑i∈zf (n % m),f i)-(n % m:N)*(s/m):=by
   field_simp;ring
  rw[W,yE];constructor<;> linarith
 have H:zg (fun n:N=>
   (∑i∈zf n,f i)/n-s/m) zc (𝓝 0):=by
  apply squeeze_zero_norm' _ (xQ (m:R));filter_upwards[u9 0] with n X
  have S:(0:R)<n:=mod_cast X
  have W:(∑i∈zf n,f i)/n-s/m=((∑i∈zf n,f i)-(n:R)*(s/m))/n:=by
   field_simp
  rw[wV,W,abs_div,abs_of_pos S];exact uc (J n) S.le
 exact tendsto_sub_nhds_zero_iff.mp H
lemma Fl(S:Set N)(n:N):S.partialDensity Set.univ n=(∑i∈zf n,S.indicator (fun _=>(1:R)) i)/n:=by
 have Y:S∩Set.Iio n=(((zf n).filter (·∈S):D):Set N):=by
  ext i;simp[and_comm]
 simp only[Set.partialDensity,Set.inter_univ,Set.univ_inter,Y,Set.ncard_coe_finset,Nat.ncard_Iio];congr 1;simp[Set.indicator]
lemma Hm{S:Set N}{f:N->R}{a:R}(Y:zg (fun n:N=>(∑i∈zf n,f i)/n) zc (𝓝 a))(X:∀ᶠ n in zc,S.indicator (fun _=>(1:R)) n=f n):S.HasDensity a:=by
 have W:zg (fun n=>S.indicator (fun _=>(1:R)) n-f n) zc (𝓝 0):=by
  apply tendsto_const_nhds.congr';filter_upwards[X] with n V
  simp[V]
 have U:=W.cesaro;have T:=U.add Y;change zg (fun n=>S.partialDensity Set.univ n) zc (𝓝 a);convert T using 1
 · funext n
   rw[Fl];simp only[uS,uu];ring
 · simp
lemma M8{S:Set N}{f:N->R}{m:N}(Y:0< m)(X:wI f m)(W:∀i,0<=f i)(V:∀i,f i<=1)(U:∀ᶠ n in zc,S.indicator (fun _=>(1:R)) n=f n):S.HasDensity ((∑i∈zf m,f i)/m):=Hm (Oy Y X W V) U
def DD(t n:N):R:=(yV t).indicator (fun _=>(1:R)) (n % t.factorial+t.factorial)
lemma L6(t n:N):0<=DD t n:=by
 unfold DD;by_cases h:n % t.factorial+t.factorial∈yV t
 · simp[h]
 · simp[h]
lemma Uj(t n:N):DD t n<=1:=by
 unfold DD;by_cases h:n % t.factorial+t.factorial∈yV t
 · simp[h]
 · simp[h]
lemma Uk(t:N):wI (DD t) t.factorial:=by
 intro n;simp[DD]
lemma Ui(t:N):∀ᶠ n in zc,(yV t).indicator (fun _=>(1:R)) n=DD t n:=by
 filter_upwards[u9 0] with n Y
 have X:n % t.factorial+t.factorial≠0:=ne_of_gt (xm (wv t) (Nat.le_add_left _ _))
 have W:yN t.factorial n (n % t.factorial+t.factorial):=by
  simp[yN]
 have V:=UD Y.ne' X W;simp only[DD,wc,V]
def AU(t:N):R:=(∑i∈zf t.factorial,DD t i)/t.factorial
lemma Ic(t:N):(yV t).HasDensity (AU t):=M8 (wv t) (Uk t) (L6 t) (Uj t) (Ui t)
lemma VH(t:N):t.factorial∈yV t:=by
 by_cases Y:t=0
 · subst t
   exact⟨∅,by simp,by simp⟩
 · refine⟨{t},?_,by simp⟩
   intro i X;have W:i=t:=by simpa using X
   subst i;exact y7.mpr ⟨jN (ww Y) zo,jB t⟩
lemma Ul(t:N):DD t 0=1:=by
 simp[DD,VH]
lemma G7(t:N):0<AU t:=by
 have Y:1<=∑i∈zf t.factorial,DD t i:=by
  rw[←Ul t];exact xb (fun i _=>L6 t i) (yn.mpr (wv t))
 exact up (xm yH Y) (by exact_mod_cast wv t)
lemma T5(t:N):AU t<=1:=(Ic t).mono (Set.subset_univ _) Set.HasDensity.univ
lemma IJ{d:N}(Y:0<d):zg (fun zN:N=>(∑n∈zf zN,if d∣n then (1:R) else 0)/zN) zc (𝓝 (1/(d:R))):=by
 have X:wI (fun n=>if d∣n then (1:R) else 0) d:=by
  intro n;simp only[←Nat.dvd_add_iff_left (dvd_refl d)]
 have W:∀n:N,(0:R)<=if d∣n then 1 else 0:=by
  intro n;split_ifs<;> norm_num
 have V:∀n:N,(if d∣n then (1:R) else 0)<=1:=by
  intro n;split_ifs<;> norm_num
 have U:(∑n∈zf d,if d∣n then (1:R) else 0)=1:=by
  rw[sum_eq_single 0]
  · simp
  · intro n T S
    have P:¬d∣n:=by
     intro O;have M:=wx (ww S) O;exact (not_le.mpr (yn.mp T)) M
    simp[P]
  · intro L
    exact y3 (L (yn.mpr Y))
 simpa only[U] using Oy Y X W V
lemma UE{b n d₁ d₂ e₁ e₂:N}(X:yP b n)(U:d₁∈n.divisors)(W:d₂∈n.divisors)(T:e₁∈b.divisors)(S:e₂∈b.divisors)(Y:d₁*e₁=d₂*e₂):d₁=d₂∧e₁=e₂:=by
 have P:yP d₁ e₂:=(X.symm.of_dvd_left (y7.mp U).1).of_dvd_right (y7.mp S).1;have O:yP d₂ e₁:=(X.symm.of_dvd_left (y7.mp W).1).of_dvd_right (y7.mp T).1;have M:d₁∣d₂:=P.dvd_of_dvd_mul_right (Y ▸ dvd_mul_right d₁ e₁);have L:d₂∣d₁:=O.dvd_of_dvd_mul_right (Y.symm ▸ dvd_mul_right d₂ e₂);have V:d₁=d₂:=Nat.dvd_antisymm M L;refine⟨V,?_⟩;rw[V] at Y;exact Nat.eq_of_mul_eq_mul_left (wE W) Y
lemma K3{b n:N}(S:y8 b)(P:b≠0)(O:n≠0)(M:yP b n)(c:N->N)(L:∀d∈n.divisors,c d<=b):b*n∈yV (∑d∈n.divisors,d*c d):=by
 have K:∀d:N,∃s:D,s⊆b.divisors∧(d∈n.divisors->c d=∑e∈s,e):=by
  intro d;by_cases X:d∈n.divisors
  · obtain⟨s,Y,W⟩:=S (c d) (L d X)
    exact⟨s,Y,fun _=>W⟩
  · exact⟨∅,by simp,fun h=>y3 (X h)⟩
 choose s Y J using K;let pairs:ze (Σ _d:N,N):=n.divisors.sigma s;let values:D:=pairs.image (fun p=>p.1*p.2)
 have H:∀p∈pairs,∀q∈pairs,p.1*p.2=q.1*q.2->p=q:=by
  intro p V q G W;obtain⟨U,T⟩:=mem_sigma.mp V;obtain⟨F,E⟩:=mem_sigma.mp G;obtain⟨d9,B⟩:=UE M U F (Y p.1 T) (Y q.1 E) W;exact Sigma.ext d9 (heq_of_eq B)
 refine⟨values,?_,?_⟩
 · intro z A
   obtain⟨p,V,rfl⟩:=yq.mp A;obtain⟨U,T⟩:=mem_sigma.mp V;apply y7.mpr;constructor
   · rw[uv b n]
     exact Nat.mul_dvd_mul (y7.mp U).1 (y7.mp (Y p.1 T)).1
   · exact Nat.mul_ne_zero P O
 · change (∑d∈n.divisors,d*c d)=∑z∈pairs.image (fun p=>p.1*p.2),z
   rw[xk H];change (∑d∈n.divisors,d*c d)=∑p∈n.divisors.sigma s,p.1*p.2;rw[sum_sigma];apply uH rfl;intro d X;rw[J d X,uQ]
lemma Hr{b p:N}(W:y8 b)(Y:yQ p)(V:yP b p)(O:p<=b+1):y8 (b*p):=by
 intro m U
 have T:b≠0:=by
  have:=Y.two_le;omega
 have M:m/p<=b:=by
  calc
   m/p<=(b*p)/p:=Nat.div_le_div_right U
   _=b:=Nat.mul_div_cancel b Y.pos
 have L:m % p<=b:=by
  have:=wU m Y.pos;omega
 let c:N->N:=fun d=>if d=1 then m % p else if d=p then m/p else 0
 have S:∀d∈p.divisors,c d<=b:=by
  intro d _;dsimp[c];split_ifs<;> omega
 have P:(∑d∈p.divisors,d*c d)=m:=by
  rw[Y.sum_divisors];simpa[c,Y.ne_one,add_comm] using Nat.mod_add_div m p
 have X:=K3 W T Y.ne_zero V c S;rw[P] at X;exact X
lemma cD:y8 1:=by
 intro m Y
 interval_cases m
 · exact⟨∅,by simp,by simp⟩
 · exact⟨{1},by simp,by simp⟩
lemma cC:y8 210:=by
 have Y:y8 2:=by
  simpa using Hr cD (show yQ 2 by norm_num)
   (by decide) (by norm_num)
 have X:y8 6:=by
  simpa using Hr Y (show yQ 3 by norm_num)
   (by decide) (by norm_num)
 have W:y8 30:=by
  simpa using Hr X (show yQ 5 by norm_num)
   (by decide) (by norm_num)
 simpa using Hr W (show yQ 7 by norm_num)
  (by decide) (by norm_num)
def Dx(Y x:R):Prop:=∃z:ℤ,|x-z|<=Y
lemma Dx.neg{Y x:R}(h:Dx Y x):Dx Y (-x):=by
 obtain⟨z,X⟩:=h;refine⟨-z,?_⟩;simpa only[Int.cast_neg,neg_sub_neg,abs_sub_comm] using X
lemma Dx.abs{Y x:R}(h:Dx Y x):Dx Y |x|:=by
 by_cases X:0<=x
 · simpa only[xF X] using h
 · simpa only[abs_of_neg (uB X)] using h.neg
lemma Om{Y x:R}(T:Y<1/2)(W:0<=x)(S:x<=1/2)(h:Dx Y x):x<=Y:=by
 obtain⟨z,X⟩:=h;have P:=yE.mp X;have V:(-1:R)<z:=by linarith
 have U:(z:R)<1:=by linarith
 have O:(-1:ℤ)<z:=mod_cast V;have M:z<1:=mod_cast U;have L:z=0:=by omega
 subst z;simpa only[Int.cast_zero,z6,xF W] using X
lemma ce{Y x u v:R}(M:2<Y)(X:0<=x)(W:0<=v)(V:x*u<=1/Y)(U:v<=Y/2*u)(T:Dx (1/Y) (x*v)):x*v<=1/Y:=by
 have S:0<Y:=by linarith
 have P:(1:R)/Y<1/2:=(ui S).mpr (by linarith)
 have O:x*v<=1/2:=by
  calc
   x*v<=x*(Y/2*u):=ua U X
   _=Y/2*(x*u):=by ring
   _<=Y/2*(1/Y):=ua V (by positivity)
   _=1/2:=by field_simp
 exact Om P (ue X W) O T
lemma Z9{ι:Type*}(s:ze ι){q:R}(V:1<=q)(w F L:ι->R)(Y:∀i,0<=w i)(X:∀i,0<=F i)(U:∀i,F i<=1)(W:∀i,0<=L i):(∑i∈s,w i*F i*L i)<=(∑i∈s,w i*F i)^(1-q⁻¹)*(∑i∈s,w i*L i^q)^q⁻¹:=by
 have h:=Real.inner_le_weight_mul_Lp_of_nonneg s V (fun i=>w i*F i) L (fun i=>ue (Y i) (X i)) W;refine h.trans (ua ?_ (Real.rpow_nonneg (uN (fun i _=>ue (Y i) (X i))) _));apply xE
 · exact uN (fun i _=>ue (ue (Y i) (X i)) (Real.rpow_nonneg (W i) q))
 · apply uI
   intro i _;have T:=ua (U i) (Y i);have S:=ub T (Real.rpow_nonneg (W i) q);simpa only[zk] using S
 · exact inv_nonneg.mpr (ur z8 V)
lemma bl{q E S M:R}(Y:1< q)(X:0<E)(U:0<S)(W:0<M)(T:S<=E^(1-q⁻¹)*M^q⁻¹):(q*Z S-Z M)/(q-1)<=Z E:=by
 have P:0< q:=lt_trans yH Y;have V:=Real.log_le_log U T;rw[Real.log_mul (jA X _).ne' (jA W _).ne',Real.log_rpow X,Real.log_rpow W] at V
 have O:q*Z S<=(q-1)*Z E+Z M:=by
  calc
   q*Z S<=q*((1-q⁻¹)*Z E+q⁻¹*Z M):=ua V P.le
   _=(q-1)*Z E+Z M:=by
    field_simp
 apply (ug (yC.mpr Y)).mpr;nlinarith
lemma ik{d b:N->R}{c p:R}(Y:zg b zc zc)(X:0<c)(P:d ~[zc](fun n=>c/b n^p)):zg (fun n=>-Z (d n)/Z (b n)) zc (𝓝 p):=by
 obtain⟨φ,W,O⟩:=P.exists_eq_mul;have M:zg (fun n=>Z (b n)) zc zc:=Real.tendsto_log_atTop.comp Y;have L:∀ᶠ n in zc,0<φ n:=W.eventually_const_lt yH;have K:∀ᶠ n in zc,1<b n:=Y.eventually_gt_atTop 1
 have J:zg (fun n=>Z (φ n)+Z c) zc (𝓝 (Z c)):=by
  simpa using (W.log one_ne_zero).add_const (Z c)
 have H:zg (fun n=>p-(Z (φ n)+Z c)/Z (b n)) zc (𝓝 p):=by
  simpa using tendsto_const_nhds.sub (J.div_atTop M)
 apply H.congr';filter_upwards[O,L,K] with n V G U
 have T:0<b n:=lt_trans yH U;have S:0<b n^p:=jA T p;change d n=φ n*(c/b n^p) at V;rw[V,Real.log_mul G.ne' (up X S).ne',Real.log_div X.ne' S.ne',Real.log_rpow T];field_simp[(Real.log_pos U).ne'];ring
lemma iD{d b:N->R}{c p:R}(X:zg b zc zc)(W:d ~[zc](fun n=>c/b n^p)):zg (fun n=>b n^p*d n) zc (𝓝 c):=by
 obtain⟨φ,V,U⟩:=W.exists_eq_mul
 have T:zg (fun n=>φ n*c) zc (𝓝 c):=by
  simpa using V.mul_const c
 apply T.congr';filter_upwards[U,X.eventually_gt_atTop 0] with n Y S
 change d n=φ n*(c/b n^p) at Y;rw[Y];field_simp[(jA S p).ne']
def Ax:R:=1-(1+Z (Z 2))/Z 2
lemma Fj:0<Z 2:=Real.log_pos (by norm_num)
lemma No:Z 2<1:=by
 have h:=Real.log_lt_sub_one_of_pos (show (0:R)<2 by norm_num) (by norm_num)
 linarith
lemma M7:(1:R)/2<Z 2:=by
 have h:=Real.log_lt_sub_one_of_pos (show (0:R)<(2:R)⁻¹ by norm_num)
  (show (2:R)⁻¹≠1 by norm_num)
 rw[Real.log_inv] at h;norm_num at h;linarith
def By:R:=1/Z 2
lemma Jw:0<By:=up yH Fj
lemma Nt:1<By:=(one_lt_div Fj).mpr No
lemma TJ:By<2:=(ui Fj).mpr (by linarith[M7])
def GV(I:R):R:=I*Z 2-1-Z (I*Z 2)
lemma OU:GV By=0:=by
 simp[GV,By,Fj.ne']
lemma Vc:By*Z By-By+1=Ax:=by
 dsimp[By,Ax];rw[Real.log_div one_ne_zero Fj.ne',Real.log_one];ring
def DR(I q:R):R:=(q*GV I/Z 2+I ^q-1-q*(I-1))/(q-1)
lemma iE:zg (DR By) (𝓝[>](1:R)) (𝓝 Ax):=by
 have X:=((HasDerivAt.const_rpow Jw (hasDerivAt_id (1:R))).sub_const 1).sub ((hasDerivAt_id (1:R)).mul_const (By-1))
 have W:Z By*By-(By-1)=Ax:=by
  rw[←Vc];ring
 have Y:=X.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (1:R));simp only[id_eq,Real.rpow_one,zk,zu,W] at Y;convert Y using 1;funext q;simp only[DR,OU,zl,zero_div,zT,slope_def_field,Pi.sub_apply,Real.rpow_one,zu];ring
lemma P5(q:R):ContinuousAt (fun I=>DR I q) By:=by
 have X:ContinuousAt (fun I:R=>I*Z 2) By:=continuousAt_id.mul_const _;have W:ContinuousAt GV By:=(X.sub_const 1).sub (X.log (uq Jw Fj).ne');have V:=Real.continuousAt_rpow_const By q (wh Jw.ne');exact ((((W.const_mul q).div_const (Z 2)).add V).sub_const 1 |>.sub ((continuousAt_id.sub_const 1).const_mul q)).div_const (q-1)
lemma VA{ε:R}(O:0<ε):∃I:R,By< I∧I<2∧∃q:R,1< q∧DR I q<Ax+ε:=by
 have X:∀ᶠ q:R in 𝓝[>](1:R),DR By q<Ax+ε/2:=iE.eventually_lt_const (by linarith)
 obtain⟨q,M,W⟩:=(X.and self_mem_nhdsWithin).exists;have V:∀ᶠ I:R in 𝓝[>] By,DR I q<Ax+ε:=((P5 q).tendsto.eventually_lt_const (by linarith)).filter_mono nhdsWithin_le_nhds
 have U:∀ᶠ I:R in 𝓝[>] By,I<2:=(eventually_lt_nhds TJ).filter_mono nhdsWithin_le_nhds;obtain⟨I,T,S,P⟩:=(V.and (U.and self_mem_nhdsWithin)).exists;exact⟨I,P,S,q,W,T⟩
end V859
end
section
namespace V859.PrimeMertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma IH{f:N->R}{x:N}(Y:1<=x)(X:f 1=0):∑n∈Ioc 1 x,f n=∑n∈Ioc 0 x,f n:=by
 rw[(by rfl:Ioc 0 x=Icc 1 x),←add_sum_Ioc_eq_sum_Icc Y]
 simpa
lemma g0{x:R}(X:1<=x):∑n∈Ioc 0 ⌊ x ⌋₊,Z n<=x*Z x:=by
 calc
 _<=∑n∈Ioc 0 ⌊ x ⌋₊,Z x:=by
  refine uI fun n Y=>?_;simp only[mem_Ioc] at Y;exact uX (by exact_mod_cast Y.1) (y9 (by linarith)|>.mp Y.2)
 _=⌊x⌋₊*Z x:=by simp
 _<=_:=by
  gcongr
  · exact uV X
  · exact ws (by linarith)
lemma aN{a b:R}(W:1<=a)(Y:a<=b):∫t in a..b,Z t<=Z b*(b-a):=by
 apply le_of_abs_le
 have:∀t∈Set.uIoc a b,‖Z t‖<=Z b:=by
  intro t X;rw[Set.uIoc_of_le Y,Set.mem_Ioc] at X;rw[norm_of_nonneg<| uV (by linarith)]
  gcongr<;> linarith
 grw [←norm_eq_abs,intervalIntegral.norm_integral_le_of_norm_le_const this,xF (by linarith)]
lemma gZ{x:R}(Y:1<=x):∑n∈Ioc 0 ⌊ x ⌋₊,Z n≥x*Z x-2*x:=by
 have one_le_floor:1<=⌊x⌋₊:=by simpa
 calc
 _=∑n∈Icc 1 ⌊ x ⌋₊,Z n:=by rfl
 _=∑n∈Ico (1+1) (⌊ x ⌋₊+1),Z n:=by
  rw[←add_sum_Ioc_eq_sum_Icc one_le_floor];simp;rfl
 _=∑n∈Ico 1 ⌊ x ⌋₊,Z ((n+1:N)):=by
  rw[←Finset.sum_Ico_add']
 _≥∫t in 1..⌊x⌋₊,Z t:=by
  convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
  · norm_cast
  · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y X=>(by simp_all;linarith))
 _=(∫t in 1..x,Z t) - ∫t in ⌊x⌋₊..x,Z t:=by
  nth_rw 3 [intervalIntegral.integral_symm]
  rw[sub_neg_eq_add,intervalIntegral.integral_add_adjacent_intervals]<;> exact intervalIntegral.intervalIntegrable_log'
 _≥(∫t in 1..x,Z t)-Z x:=by
  gcongr
  grw [aN (by simpa) (ws (by linarith))]
  nth_rw 2 [←zk (Z x)]
  gcongr
  · exact uV Y
  · linarith[w7 x]
 _≥x*Z x-x-Z x:=by simp only[integral_log,log_one,zl,z6,ge_iff_le,tsub_le_iff_right,sub_add_cancel,le_add_iff_nonneg_right,z8]
 _≥_:=by linarith[log_le_self (by linarith:0<=x)]
lemma Os{x:R}:∑n∈Ioc 0 ⌊x⌋₊,Z n=∑d∈Ioc 0 ⌊x⌋₊,Λ d*⌊x/d⌋₊:=by
 have:∀n:N,Z n=(Λ*zeta) n:=by simp[vonMangoldt_mul_zeta]
 simp_rw[this,sum_Ioc_mul_zeta_eq_sum,←Nat.floor_div_natCast]
noncomputable abbrev C8 (x:R):R:=∑d∈Ioc 0 ⌊ x ⌋₊,(Λ d)/d-Z x
lemma C8.ge{x:R}(Y:1<=x):C8 x≥-2:=by
 unfold C8
 suffices x*∑d∈Ioc 0 ⌊x⌋₊,Λ d/d≥x*(Z x-2) by
  linarith[le_of_mul_le_mul_left this (by linarith)]
 calc
 _=∑d∈Ioc 0 ⌊x⌋₊,Λ d*(x/d):=by
  rw[Finset.mul_sum];ring_nf
 _≥∑d∈Ioc 0 ⌊x⌋₊,Λ d*⌊x/d⌋₊:=by
  gcongr;exact ws<| un (by linarith) (by linarith)
 _≥x*Z x-2*x:=Os ▸ gZ Y
 _=_:=by ring
lemma C8.le{x:R}(Y:1<=x):C8 x<=Z 4+4:=by
 unfold C8
 suffices x*∑d∈Ioc 0 ⌊x⌋₊,Λ d/d<=x*(Z x+Z 4+4) by
  linarith[le_of_mul_le_mul_left this (by linarith)]
 calc
 _=∑d∈Ioc 0 ⌊x⌋₊,Λ d*(x/d):=by
  rw[Finset.mul_sum];ring_nf
 _<=∑d∈Ioc 0 ⌊x⌋₊,Λ d*(⌊x/d⌋₊+1):=by
  gcongr;exact w7 _|>.le
 _=(∑d∈Ioc 0 ⌊x⌋₊,Z d)+∑d∈Ioc 0 ⌊x⌋₊,Λ d:=by
  simp_rw[mul_add,zk];rw[Finset.sum_add_distrib,Os]
 _<=x*Z x+(Z 4+4)*x:=by
  gcongr
  · exact g0 Y
  · exact Chebyshev.psi_le_const_mul_self (by linarith)
 _=_:=by ring
noncomputable abbrev Ba (x:R):R:=∑p∈Ioc 0 ⌊ x ⌋₊ with p.Prime,(Z p)/p-Z x
lemma KI(x:R):∑p∈Ioc 0 ⌊ x ⌋₊ with p.Prime,(Z p)/p=Z x+Ba x:=by
  grind
lemma Ba.le_E₁Λ(x:R):Ba x<=C8 x:=by
  unfold Ba C8;rw[uR]
  gcongr with p _;split_ifs with Y
  · simp[vonMangoldt_apply_prime Y]
  have:0<=Λ p:=vonMangoldt_nonneg;positivity
lemma Ba.le{x:R}(Y:1<=x):Ba x<=Z 4+4:=by
  linarith[C8.le Y,Ba.le_E₁Λ x]
noncomputable abbrev BJ:R:=∑' p:N,if p.Prime then (Z p)/(p*(p-1)) else 0
lemma BJ.summand_nonneg(p:N):0<=if p.Prime then (Z p)/(p*(p-1)) else 0:=by
 split_ifs with h
 · refine un (xG _) (ue (yK _) ?_)
   suffices 1<=(p:R) by linarith
   exact_mod_cast h.one_le
 · rfl
lemma BJ.summable:Summable (fun p:N=>if p.Prime then (Z p)/(p*(p-1)) else 0):=by
 refine (Real.summable_one_div_nat_rpow.mpr (by norm_num:1<(3:R)/2)|>.const_div
  4).of_nonneg_of_le BJ.summand_nonneg fun n=>?_
 split_ifs with h
 · grw [Real.log_le_rpow_div (yK _) (by norm_num:0<(1:R)/2)]
   · have denom:(n:R)*((n:R)-1)≥n^2/2:=by
      rw[sq,ut];gcongr;suffices (n:R)≥2 by linarith
      exact_mod_cast h.two_le
     grw [denom]
     · apply le_of_eq
       rw[←Real.rpow_natCast];field_simp;rw[ut,←Real.rpow_sub (mod_cast h.pos)];norm_num;rw[Real.rpow_neg (yK _)]
       field
     · exact up (zB (mod_cast h.pos) _) (by norm_num)
   · apply ue (yK _)
     suffices 1<=(n:R) by linarith
     exact_mod_cast h.one_le
 · positivity
lemma BJ.nonneg:BJ≥0:=tsum_nonneg BJ.summand_nonneg
lemma C8.le_E₁p_add_E₁{x:R}(W:1<=x):C8 x<=Ba x+BJ:=by
 unfold C8 Ba;suffices ∑d∈Ioc 0 ⌊x⌋₊,Λ d/d<=∑p∈Ioc 0 ⌊x⌋₊ with yQ p,Z p/p+BJ by linarith
 simp_rw[vonMangoldt_apply,ite_div,zero_div,←uR,Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
 calc
 _=∑k∈Icc 1 ⌊Z x/Z 2⌋₊,∑p∈Ioc 0 ⌊x^(1/(k:R))⌋₊ with yQ p,Z p/(p^k:N):=by
  refine uH rfl fun k X=>uH rfl fun p Y=>?_;rw[Nat.Prime.pow_minFac (by simp_all) (by simp_all;linarith)]
 _<=∑k∈Icc 1 ⌊Z x/Z 2⌋₊,∑p∈Ioc 0 ⌊x⌋₊ with yQ p,Z p/(p^k:N):=by
  gcongr with k X;apply rpow_le_self_of_one_le W;simp only[mem_Icc] at X;exact div_le_one₀ (by norm_cast;linarith)|>.mpr (mod_cast X.1)
 _<=∑k∈Icc 1 (max 1 ⌊Z x/Z 2⌋₊),∑p∈Ioc 0 ⌊x⌋₊ with yQ p,Z p/(p^k:N):=by
  apply uJ
  · gcongr
    exact uz ..
  · exact fun _ _ _=>uN fun _ _=>(by positivity)
 _=∑p∈Ioc 0 ⌊x⌋₊ with yQ p,(Z p/p)+∑k∈Ioc 1 (max 1 ⌊Z x/Z 2⌋₊),∑p∈Ioc 0 ⌊x⌋₊ with yQ p,Z p/(p^k:N):=by
  rw[←add_sum_Ioc_eq_sum_Icc (uA ..)];simp
 _<=_:=by
  gcongr;rw[zE]
  conv=> lhs;arg 2;ext p;arg 2;ext k;rw[←z2,wF,←one_div_pow]
  simp_rw[←uQ]
  calc
  _<=∑p∈Ioc 0 ⌊x⌋₊ with yQ p,Z p/(p*(p-1)):=by
   gcongr with p Y;simp only[zH,mem_Ioc] at Y
   conv=> rhs;rw[←z2]
   gcongr;rw[(by rfl:Ioc 1 (max 1 ⌊Z x/Z 2⌋₊)=Ico 2 (max 1 ⌊Z x/Z 2⌋₊+1))]
   grw [x5 (by simp)]
   · apply le_of_eq
     have:(p:R)≠0:=mod_cast Y.1.1.ne.symm
     field
   · simpa using inv_lt_one_of_one_lt₀ (mod_cast Y.2.one_lt)
  _<=_:=by
   rw[uR];exact BJ.summable.sum_le_tsum _ fun p Y=>BJ.summand_nonneg p
lemma Ba.ge{x:R}(Y:1<=x):Ba x≥-2-BJ:=by
  linarith[C8.le_E₁p_add_E₁ Y,C8.ge Y]
lemma Ba.bounded:∃c>0,∀x≥1,|Ba x|<=c:=by
 refine⟨Z 4+6+BJ,?_,?_⟩
 · have:=BJ.nonneg
   have:0<=Z 4:=uV (by norm_num)
   linarith
 · intro x Y
   have:=Ba.le Y;have:=Ba.ge Y;have:=BJ.nonneg;have:0<=Z 4:=uV (by norm_num)
   exact yE.mpr ⟨by linarith,by linarith⟩
lemma KG{f:N->R}{x:N}(Y:1<=x)(X:f 1=0)(W:f 0=0):∑n∈Ioc 1 x,f n=∑n∈Icc 0 x,f n:=by
 rw[IH Y X,←add_sum_Ioc_eq_sum_Icc (by linarith)]
 simpa
private lemma gQ{x:R}(W:2<=x)(f:N->R):∑n∈Ioc 1 ⌊ x ⌋₊,f n/Z n=(∑n∈Ioc 1 ⌊ x ⌋₊,f n)/Z x+∫t in 2..x,(∑n∈Ioc 1 ⌊ t ⌋₊,f n)/(t*Z t^2):=by
 let g:N->R:=(fun n=>if n<2 then 0 else f n);trans ∑n∈Icc 0 ⌊ x ⌋₊,(Z n)⁻¹*g n
 · rw[←KG (wO (by grind)) (by simp) (by simp)]
   refine uH rfl fun n X=>?_;have:¬(n<=1):=by simp_all
   simp[g,this]
   field
 rw[sum_mul_eq_sub_integral_mul₁ g (f:=(fun n=>(Z n)⁻¹)) (by simp[g]) (by simp[g])]
 · rw[intervalIntegral.integral_of_le W,uv,←uu,←sub_neg_eq_add]
   simp_rw[deriv_inv_log];congr 1
   · rw[←KG (wO (by grind)) (by simp[g]) (by simp[g])]
     congr 1;refine uH rfl fun n X=>?_;simp only[mem_Ioc] at X;have:¬(n<=1):=by linarith
     simp[g,this]
   · rw[←MeasureTheory.integral_neg]
     refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t Y=>?_
     simp only[Set.mem_Ioc] at Y;rw[←KG (wO (by grind)) (by simp[g]) (by simp[g])]
     field_simp;congr 2;refine uH rfl fun n X=>?_;simp only[mem_Ioc] at X;have:¬(n<=1):=by linarith
     simp[g,this]
 · intro t Y
   simp only[wz] at Y;have:Z t≠0:=by simp;grind
   fun_prop (disch:=grind)
 · refine ContinuousOn.integrableOn_Icc fun t Y=>ContinuousAt.continuousWithinAt ?_
   simp only[wz] at Y
   conv=> arg 1;ext x;rw[deriv_inv_log]
   have:Z t^2≠0:=by simp;grind
   fun_prop (disch:=grind)
private lemma Im{x:R}(c:R)(X:2<=x):MeasureTheory.IntegrableOn (fun x=>c/(x*Z x^2)) (wi x) MeasureTheory.volume:=by
 conv=> arg 1;ext t;rw[←z2]
 apply MeasureTheory.Integrable.const_mul;refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
 · intro t Y
   simp only[Set.mem_Ici] at Y;have:Z t≠0:=by simp;grind
   have:DifferentiableAt R (fun t=>-(Z t)⁻¹) t:=by
    fun_prop (disch:=grind)
   convert! this.hasDerivAt using 1;simp[deriv_inv_log]
   field
 · intro t Y
   simp only[Set.mem_Ioi] at Y;exact one_div_nonneg.mpr<| ue (by linarith) (uk _)
private lemma Hn{x:R}(Y:2<=x):MeasureTheory.IntegrableOn (fun x=>Ba x/(x*Z x^2)) (wi x) MeasureTheory.volume:=by
 obtain⟨c,X,W⟩:=Ba.bounded;apply MeasureTheory.Integrable.mono (Im c Y)
 · exact Measurable.aestronglyMeasurable (by fun_prop)
 · filter_upwards[MeasureTheory.ae_restrict_mem (by measurability)] with t V
   simp only[Set.mem_Ioi] at V;simp only[norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos X];gcongr;exact W t (by linarith)
lemma LZ{x:R}(Y:1<x):deriv (fun t=>Z (Z t)) x=1/(x*Z x):=by
 rw[deriv.log (differentiableAt_log (by linarith)) (by simp;grind),deriv_log]
 field
lemma aO{x:R}(X:2<=x):∫t in 2..x,1/(t*Z t)=Z (Z x)-Z (Z 2):=by
 rw[←intervalIntegral.integral_deriv_eq_sub (f:=fun t=>Z (Z t))]
 · refine intervalIntegral.integral_congr fun t Y=>?_
   rw[LZ];rw[w8 X,wz] at Y;linarith
 · intro t Y
   rw[w8 X,wz] at Y;have:Z t≠0:=by simp;grind
   fun_prop (disch:=grind)
 · refine ContinuousOn.intervalIntegrable ?_
   apply ContinuousOn.congr (f:=(fun t=>1/(t*Z t)))
   · refine fun t Y=>ContinuousAt.continuousWithinAt ?_
     rw[w8 X,wz] at Y;have:Z t≠0:=by simp;grind
     fun_prop (disch:=grind)
   · intro t Y
     rw[w8 X,wz] at Y;exact LZ (by linarith)
lemma aR{x:R}(Y:2<=x):IntervalIntegrable (fun t=>1/(t*Z t)) MeasureTheory.volume 2 x:=by
 refine ContinuousOn.intervalIntegrable fun t X=>ContinuousAt.continuousWithinAt ?_;rw[w8 Y,wz] at X;have:Z t≠0:=by simp;grind
 fun_prop (disch:=grind)
private lemma Nf{x:R}(c:R)(Y:2<=x):∫t in wi x,c/(t*Z t^2)=c/Z x:=by
  convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m:=0) (f:=fun x=>- c/Z x) ?_ (Im c Y) ?_ using 1
  · grind
  · intro t X;simp at X
    convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
    · grind
    simp;grind
  convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1;simp
def M:R:=(∫t in wi 2,Ba t/(t*Z t^2))+1-Z (Z 2)
noncomputable abbrev CC (x:R):R:=∑p∈Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:R)/p-Z (Z x)-M
lemma CC.eq{x:R}(Y:2<=x):CC x=Ba x/Z x - ∫t in wi x,Ba t/(t*Z t^2):=by
 unfold CC;rw[uR,←IH (wO (by grind)) (by simp[Nat.not_prime_one])]
 have (n:N):(if yQ n then (1:R)/n else 0)=(if yQ n then Z n/n else 0)/Z n:=by
  split_ifs with h
  · have:Z n≠0:=by simp;grind [h.two_le]
    field
  · simp
 simp_rw[this];rw[gQ Y,IH (wO (by grind)) (by simp),←uR]
 rw[KI]
 have:∫t in 2..x,(∑n∈Ioc 1 ⌊t⌋₊,if yQ n then Z ↑n/↑n else 0)/(t*Z t^2)=∫t in 2..x,(1/(t*Z t)+Ba t/(t*Z t^2)):=by
  refine intervalIntegral.integral_congr fun t X=>?_;rw[w8 Y,wz] at X;rw[IH (wO (by grind)) (by simp),←uR,KI]
  field
 rw[this,intervalIntegral.integral_add]
 · rw[aO Y,add_div,div_self (by simp;grind)]
   unfold M
   calc
   _=Ba x/Z x+(∫(x:R) in 2..x,Ba x/(x*Z x^2)) -((∫(t:R) in wi 2,Ba t/(t*Z t^2))):=by ring
   _=_:=by
    rw[←intervalIntegral.integral_interval_add_Ioi (Hn (by rfl)) (Hn Y)]
    ring
 · exact aR Y
 · rw[intervalIntegrable_iff,Set.uIoc_of_le Y]
   exact Hn (x:=2) (by rfl)|>.mono (by grind) (by rfl)
lemma CC.abs_le{x:R}(Y:2<=x):|CC x|<=(Z 4+6+BJ)/Z x:=by
  have:0<Z x:=by apply uU;linarith
  rw[CC.eq Y,abs_le'];constructor
  · grw [Ba.le (by linarith)]
    have:∫t in wi x,Ba t/(t*Z t^2)≥(- 2-BJ)/Z x:=calc
     _≥∫t in wi x,(-2-BJ)/(t*Z t^2):=by
      apply MeasureTheory.setIntegral_mono_on (Im (-2-BJ) Y) (Hn Y) (by measurability)
      intro y X;simp at X
      have:1< y:=by linarith
      have:0<Z y:=uU this;gcongr;exact Ba.ge (by linarith)
     _=_:=Nf (-2-BJ) Y
    grw [this]
    grind
  grw [Ba.ge (by linarith)]
  have:∫t in wi x,Ba t/(t*Z t^2)<=(Z 4+4)/Z x:=calc
    _<=∫t in wi x,(Z 4+4)/(t*Z t^2):=by
     apply MeasureTheory.setIntegral_mono_on (Hn Y) (Im (Z 4+4) Y) (by measurability)
     intro y X;simp at X
     have:1< y:=by linarith
     have:0<Z y:=uU this;gcongr;exact Ba.le (by linarith)
    _=_:=Nf (Z 4+4) Y
  grw [this]
  grind
end V859.PrimeMertens
end
section
namespace V859
open Real Finset Filter
open scoped Topology
def Ao:R:=Z 4+6+PrimeMertens.BJ
lemma C2:0<Ao:=by
 have:=PrimeMertens.BJ.nonneg;have:0<=Z 4:=uV (by norm_num)
 unfold Ao;linarith
def B0(x:R):R:=∑p∈Ioc 0 ⌊x⌋₊ with p.Prime,1/(p:R)
lemma Hz{x:R}(Y:2<=x):|B0 x-Z (Z x)-PrimeMertens.M|<=Ao/Z x:=PrimeMertens.CC.abs_le Y
lemma d3{x y:R}(Y:x<=y):(∑p∈Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime,1/(p:R))=B0 y-B0 x:=by
 have h:=sum_Ioc_consecutive (fun p:N=>if p.Prime then 1/(p:R) else 0) (wH ⌊x⌋₊) (Nat.floor_mono Y);simp only[←uR] at h;unfold B0;linarith
lemma d1{x y:R}(Y:2<=x)(X:x<=y):|(∑p∈Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime,1/(p:R)) -Z (Z y/Z x)|<=Ao/Z x+Ao/Z y:=by
 have W:0<Z x:=uU (by linarith)
 have V:0<Z y:=uU (by linarith)
 rw[d3 X,uY V.ne' W.ne']
 have U:B0 y-B0 x -(Z (Z y)-Z (Z x))=PrimeMertens.CC y-PrimeMertens.CC x:=by
  unfold PrimeMertens.CC B0;ring
 rw[U]
 calc
  _<=|PrimeMertens.CC y|+|PrimeMertens.CC x|:=abs_sub _ _
  _<=_:=by
   have:=PrimeMertens.CC.abs_le Y;have:=PrimeMertens.CC.abs_le (Y.trans X);change |PrimeMertens.CC y|+|PrimeMertens.CC x|<=(Z 4+6+PrimeMertens.BJ)/Z x+(Z 4+6+PrimeMertens.BJ)/Z y;linarith
def A7(a b:R):R:=∑p∈Ioc ⌊Q a⌋₊ ⌊Q b⌋₊ with p.Prime,1/(p:R)
lemma FW{a b:R}(Y:Z 2<=a)(X:a<=b):|A7 a b-Z (b/a)|<=2*Ao/a:=by
 have W:0<a:=xm (uU (by norm_num)) Y
 have V:2<=Q a:=by
  rw[←u3 (by norm_num:(0:R)<2)]
  exact yk.mpr Y
 have h:=d1 V (yk.mpr X);simp only[zU] at h
 calc
  _<=Ao/a+Ao/b:=h
  _<=_:=by
   have U:Ao/b<=Ao/a:=ud C2.le W X
   calc
    _<=Ao/a+Ao/a:=uj zo U
    _=2*Ao/a:=by ring
end V859
end
section
open Filter Finset
open scoped Topology
namespace V859
lemma IE{P:D}(V:∀p∈P,p.Prime)(n:N):(∏p∈P,p)∣n↔∀p∈P,p∣n:=by
 induction P using wK with
 | empty=> simp
 | @insert p P U ih=>
  have T:p.Prime:=V p (zP p P);have W:∀q∈P,q.Prime:=fun q Y=>V q (z3 Y)
  have S:yP p (∏q∈P,q):=by
   apply jO;intro q Y;apply (wL T (W q Y)).mpr;intro O;exact U (O ▸ Y)
  rw[xd U];constructor
  · intro X q Y
    rcases mem_insert.mp Y with rfl | Y
    · exact xn (dvd_mul_right q _) X
    · exact (ih W).mp (xn (dvd_mul_left _ p) X) q Y
  · intro X
    exact S.mul_dvd_of_dvd_of_dvd (X p (zP p P)) ((ih W).mpr (fun q Y=>X q (z3 Y)))
lemma d0{P:D}(W:∀p∈P,p.Prime)(n:N):(∏p∈P,if p∣n then (1:R) else 0)=if (∏p∈P,p)∣n then 1 else 0:=by
 by_cases Y:∀p∈P,p∣n
 · rw[zn ((IE W n).mpr Y)]
   exact prod_eq_one (fun p X=>zn (Y p X))
 · rw[zp (mt (IE W n).mp Y)]
   push Not at Y;obtain⟨p,X,V⟩:=Y;exact prod_eq_zero X (zp V)
lemma iu{P:D}(W:∀p∈P,p.Prime)(a b:N->R):zg (fun zN:N=>
   (∑n∈zf zN,∏p∈P,(a p*(if p∣n then (1:R) else 0)+b p))/zN)
   zc (𝓝 (∏p∈P,(a p/(p:R)+b p))):=by
 have V (n:N):(∏p∈P,(a p*(if p∣n then (1:R) else 0)+b p))=∑S∈P.powerset,(∏p∈S,a p)*(∏p∈P \ S,b p)*(if (∏p∈S,p)∣n then 1 else 0):=by
  rw[prod_add];apply uH rfl;intro S Y;have U:∀p∈S,p.Prime:=fun p X=>W p (ym.mp Y X);rw[zX,d0 U];ring
 have T:∀S∈P.powerset,zg (fun zN:N=>(∏p∈S,a p)*(∏p∈P \ S,b p)*((∑n∈zf zN,if (∏p∈S,p)∣n then (1:R) else 0)/zN)) zc (𝓝 ((∏p∈S,a p)*(∏p∈P \ S,b p)*(1/(∏p∈S,p:N)))):=by
  intro S Y;apply Tendsto.const_mul;exact IJ (uO (fun p X=>(W p (ym.mp Y X)).pos))
 have O:=x4 P.powerset T;convert O using 1
 · funext zN
   simp only[V,zD,ut,uQ];rw[zE]
 · apply zy nhds
   rw[prod_add];apply uH rfl;intro S _;simp only[xe,wm];ring
lemma iq{P:D}(Y:∀p∈P,p.Prime)(u v:N->R):zg (fun zN:N=>
   (∑n∈zf zN,∏p∈P,if p∣n then u p else v p)/zN)
   zc (𝓝 (∏p∈P,(u p/(p:R)+v p*(1-1/(p:R))))):=by
 convert iu Y (fun p=>u p-v p) v using 1
 · funext zN
   congr 1;apply uH rfl;intro n _;apply uK rfl;intro p _;split_ifs<;> ring
 · apply zy nhds
   apply uK rfl;intro p _;ring
def EY(P T:D):Set N:={n | ∀p∈P,p∣n↔p∈T}
def Ak(P T:D):R:=∏p∈P,if p∈T then 1/(p:R) else 1-1/(p:R)
lemma dS{P:D}(X:∀p∈P,p.Prime)(T:D):(EY P T).HasDensity (Ak P T):=by
 have Y:=iq X (fun p=>if p∈T then (1:R) else 0) (fun p=>if p∈T then (0:R) else 1)
 have W:(∏p∈P,((if p∈T then (1:R) else 0)/p+(if p∈T then (0:R) else 1)*(1-1/p)))=Ak P T:=by
  apply uK rfl;intro p _;split_ifs<;> simp
 rw[W] at Y;apply Hm Y;apply yX;intro n;simp only[wc,EY,wj];rw[←Finset.prod_boole];apply uK rfl;intro p _;by_cases V:p∣n<;> by_cases U:p∈T<;> simp[V,U]
lemma NN{P T:D}(X:T⊆P)(n:N):n∈EY P T↔P.filter (fun p=>p∣n)=T:=by
 constructor
 · intro h
   apply Finset.ext;intro p;constructor
   · intro Y
     exact (h p (zH.mp Y).1).mp (zH.mp Y).2
   · intro Y
     exact zH.mpr ⟨X Y,(h p (X Y)).mpr Y⟩
 · intro h p Y
   constructor
   · intro V
     rw[←h];exact zH.mpr ⟨Y,V⟩
   · intro W
     rw[←h] at W;exact (zH.mp W).2
lemma dP{P T:D}(Y:T⊆P):Ak P T=(∏p∈T,1/(p:R))*∏p∈P \ T,(1-1/(p:R)):=by
 unfold Ak;rw[prod_ite]
 have X:P.filter (fun p=>p∈T)=T:=by
  ext p;simp only[zH];exact and_iff_right_of_imp (fun W=>Y W)
 have V:P.filter (fun p=>p∉T)=P \ T:=by
  ext p;simp
 rw[X,V]
lemma KK{P:D}(W:∀p∈P,p.Prime)(F:D->R):zg (fun zN:N=>
   (∑n∈zf zN,F (P.filter (fun p=>p∣n)))/zN)
   zc (𝓝 (∑T∈P.powerset,Ak P T*F T)):=by
 have V (n:N):F (P.filter (fun p=>p∣n))=∑T∈P.powerset,(EY P T).indicator (fun _=>(1:R)) n*F T:=by
  rw[sum_eq_single (P.filter (fun p=>p∣n))]
  · have Y:n∈EY P (P.filter (fun p=>p∣n)):=(NN (zV _ _) n).mpr rfl
    simp[Y]
  · intro T U S
    have Y:n∉EY P T:=by
     rw[NN (ym.mp U) n];exact fun O=>S O.symm
    simp[Y]
  · intro Y
    exact y3 (Y (ym.mpr (zV _ _)))
 have M:∀T∈P.powerset,zg (fun zN:N=>
    ((∑n∈zf zN,(EY P T).indicator (fun _=>(1:R)) n)/zN)*F T)
    zc (𝓝 (Ak P T*F T)):=by
  intro T _;have X:=dS W T;change zg (fun zN=>(EY P T).partialDensity Set.univ zN) zc (𝓝 (Ak P T)) at X;simp_rw[Fl] at X;exact X.mul_const (F T)
 convert x4 P.powerset M using 1;funext zN;simp only[V,zD,xo,sum_mul];rw[zE]
lemma CM{P:D}(Y:∀p∈P,p.Prime)(T:D):0<Ak P T:=by
 apply uO;intro p X;have W:(0:R)<p:=mod_cast (Y p X).pos;have V:(1:R)<p:=mod_cast (Y p X).one_lt;split_ifs
 · positivity
 · exact yC.mpr ((div_lt_one W).mpr V)
def AJ(P:D)(I:R):R:=∏p∈P,(1+(I-1)/(p:R))
lemma Hy(P:D)(I:R):∑T∈P.powerset,Ak P T*I ^T.card=AJ P I:=by
 unfold AJ;have X (p:N):1+(I-1)/(p:R)=I/(p:R)+(1-1/(p:R)):=by ring
 simp_rw[X];rw[prod_add];apply uH rfl;intro T W;rw[dP (ym.mp W)];simp only[xe,xu,z9];ring
lemma II(P:D):∑T∈P.powerset,Ak P T=1:=by
 simpa[AJ] using Hy P 1
lemma C6{P:D}(X:∀p∈P,p.Prime){I:R}(T:0< I):0<AJ P I:=by
 apply uO;intro p W;have V:(0:R)<p:=mod_cast (X p W).pos;have S:(1:R)<p:=mod_cast (X p W).one_lt
 have U:1+(I-1)/(p:R)=(I+p-1)/p:=by
  field_simp;ring
 rw[U];apply up _ V;linarith
def Ab(P:D)(I:R)(T:D):R:=Ak P T*I ^T.card/AJ P I
lemma Fp{P:D}(X:∀p∈P,p.Prime){I:R}(W:0< I):∑T∈P.powerset,Ab P I T=1:=by
 simp only[Ab,←zD,Hy];exact div_self (C6 X W).ne'
lemma Ma{t m n:N}(Y:m∣n)(X:n≠0)(W:m∈yV t):n∈yV t:=by
 obtain⟨S,V,U⟩:=W;refine⟨S,?_,U⟩;intro d T;exact y7.mpr ⟨xn (y7.mp (V T)).1 Y,X⟩
lemma ip{f g:N->R}{a:R}(Y:zg (fun zN:N=>(∑n∈zf zN,f n)/zN) zc (𝓝 a))(X:f=ᶠ[zc] g):zg (fun zN:N=>(∑n∈zf zN,g n)/zN) zc (𝓝 a):=by
 have W:zg (fun n=>g n-f n) zc (𝓝 0):=by
  apply tendsto_const_nhds.congr';filter_upwards[X] with n V
  simp[V]
 have h:=W.cesaro.add Y;convert h using 1
 · funext zN
   simp only[uS,uu];ring
 · simp
lemma fj{P:D}(V:∀p∈P,p.Prime)(t:N)(F:D->R)(S:∀T,F T<=1)(O:∀T∈P.powerset,0<F T->(∏p∈T,p)∈yV t):(∑T∈P.powerset,Ak P T*F T)<=AU t:=by
 let f:N->R:=fun n=>if n=0 then 0 else F (P.filter (fun p=>p∣n))
 have M:=ip (KK V F) (show (fun n=>F (P.filter (fun p=>p∣n)))=ᶠ[zc] f by
   filter_upwards[u9 0] with n Y
   simp[f,Y.ne'])
 have X:=Ic t;change zg (fun zN=>(yV t).partialDensity Set.univ zN) zc (𝓝 (AU t)) at X;simp_rw[Fl] at X;apply le_of_tendsto_of_tendsto' M X;intro zN;apply uc _ (yK zN);apply uI;intro n _;by_cases Y:n=0
 · simp only[f,zn Y,wc]
   split_ifs<;> norm_num
 · have L:f n=F (P.filter (fun p=>p∣n)):=by simp[f,Y]
   rw[L];by_cases U:0<F (P.filter (fun p=>p∣n))
   · have K:=O (P.filter (fun p=>p∣n)) (ym.mpr (zV _ _)) U
     have J:(∏p∈P.filter (fun p=>p∣n),p)∣n:=by
      apply (IE (fun p W=>V p (zH.mp W).1) n).mpr;exact fun p W=>(zH.mp W).2
     have H:=Ma J Y K;simp only[wr H];exact S _
   · have G:=xH U
     simp only[wc];split_ifs<;> linarith
def HA(P:D)(I:R)(T:D):R:=I ^T.card/AJ P I
lemma ep{P:D}(W:∀p∈P,p.Prime){I:R}(X:0< I)(q:R):(∑T∈P.powerset,Ak P T*HA P I T^q)=AJ P (I ^q)/AJ P I ^q:=by
 unfold HA;have V:=C6 W X
 have U (T:D):Ak P T*(I ^T.card/AJ P I)^q=(Ak P T*(I ^q)^T.card)/AJ P I ^q:=by
  rw[Real.div_rpow (zQ X.le _) V.le,←Real.rpow_pow_comm X.le];ring
 simp_rw[U];rw[←zD,Hy]
open Real
lemma ON{x:R}(W:0<=x):|Z (1+x)-x|<=x^2:=by
 have Y:0<1+x:=by linarith
 have V:=uT Y;have U:=one_sub_inv_le_log_of_pos Y
 have X:1-(1+x)⁻¹-(x-x^2)=x^3/(1+x):=by
  field_simp;ring
 have T:0<=1-(1+x)⁻¹-(x-x^2):=by
  rw[X];positivity
 exact yE.mpr ⟨by linarith,by nlinarith[uk x]⟩
def KD:R:=∑' n:N,1/(n:R)^2
lemma g9(P:D):(∑p∈P,1/(p:R)^2)<=KD:=(Real.summable_one_div_nat_pow.mpr (by norm_num:1<(2:N))).sum_le_tsum
  P (fun _ _=>by positivity)
lemma bq(P:D){I:R}(W:1<=I):|Z (AJ P I)-(I-1)*∑p∈P,1/(p:R)|<=(I-1)^2*KD:=by
 have X (p:N):0<=(I-1)/(p:R):=un (yD.mpr W) (yK p)
 have V (p:N) (_hp:p∈P):1+(I-1)/(p:R)≠0:=by
  have:=X p;linarith
 unfold AJ;rw[Real.log_prod V];simp only[uQ,z2];rw[←uS]
 calc
  _<=∑p∈P,|Z (1+(I-1)/(p:R))-(I-1)/p|:=abs_sum_le_sum_abs _ _
  _<=∑p∈P,((I-1)/(p:R))^2:=uI (fun p _=>ON (X p))
  _=(I-1)^2*∑p∈P,1/(p:R)^2:=by
   simp only[uQ,div_pow,z2]
  _<=_:=ua (g9 P) (uk _)
def Af(a b:R):D:=(Ioc ⌊Q a⌋₊ ⌊Q b⌋₊).filter yQ
lemma NE(a b:R):∀p∈Af a b,p.Prime:=fun _ Y=>(zH.mp Y).2
lemma ND{a b:R}(Y:Z 2<=a)(X:a<=b):A7 a b<=(b-a+2*Ao)/a:=by
 have W:0<a:=xm (uU (by norm_num)) Y
 have V:0<b:=W.trans_le X
 have U:Z (b/a)<=(b-a)/a:=by
  have h:=uT (up V W);convert h using 1;field_simp
 have h:=(yE.mp (FW Y X)).2
 calc
  _<=Z (b/a)+2*Ao/a:=by linarith
  _<=(b-a)/a+2*Ao/a:=uj U zo
  _=_:=by ring
def BY(p:N->N)(j:N):N:=210*∏i∈zf j,p i
lemma Kn(p:N->N)(j:N):BY p (j+1)=BY p j*p j:=by
 simp only[BY,prod_range_succ,uw]
lemma M6:(4:R)<=Z 210:=by
 apply (xw (by norm_num:(0:R)<210)).mpr
 have Y:Q (4:R)=Q 1^(4:N):=by
  simp only[←u5,yT,zk]
 rw[Y]
 calc
  _<=(3:R)^(4:N):=ul (u1 _).le exp_one_lt_three.le 4
  _<=210:=by norm_num
lemma Nn:Z (7:R)<3:=by
 apply (log_lt_iff_lt_exp (by norm_num:(0:R)<7)).mpr
 have Y:Q (3:R)=Q 1^(3:N):=by
  simp only[←u5,yT,zk]
 rw[Y]
 calc
  (7:R)<2^(3:N):=by norm_num
  _<=_:=ul (by norm_num) exp_one_gt_two.le 3
lemma Ld{p:N}(Y:p.Prime)(T:7<p):yP 210 p:=by
 have X:yP 2 p:=(wL (by norm_num) Y).mpr (by omega)
 have W:yP 3 p:=(wL (by norm_num) Y).mpr (by omega)
 have V:yP 5 p:=(wL (by norm_num) Y).mpr (by omega)
 have U:yP 7 p:=(wL (by norm_num) Y).mpr (by omega)
 exact (X.mul_left W).mul_left V |>.mul_left U
lemma N6{p:N->N}{zN:N}(W:∀j<zN,(p j).Prime)(V:∀j<zN,3*((3:R)/2)^j<=Z (p j))(U:∀j<zN,Z (p j)<=4*((3:R)/2)^j){i j:N}(X:i<j)(Y:j<zN):p i<p j:=by
 have T:(0:R)<p i:=mod_cast (W i (X.trans Y)).pos;have S:(0:R)<p j:=mod_cast (W j Y).pos;apply Nat.cast_lt.mp ((xR T S).mp ?_);have P:((3:R)/2)^(i+1)<=((3:R)/2)^j:=um (by norm_num) (jC X)
 rw[zw] at P;have O:0<((3:R)/2)^i:=by positivity
 have M:=U i (X.trans Y);have L:=V j Y;nlinarith
lemma cu{p:N->N}{zN:N}(X:∀j<zN,(p j).Prime)(W:∀j<zN,3*((3:R)/2)^j<=Z (p j))(U:∀j<zN,Z (p j)<=4*((3:R)/2)^j):∀j≤zN,y8 (BY p j)∧0<BY p j∧4*((3:R)/2)^j<=Z (BY p j):=by
 intro j;induction j with
 | zero=>
  intro _
  simpa[BY] using (show y8 210∧0<(210:N)∧(4:R)<=Z 210 from
    ⟨cC,by norm_num,M6⟩)
 | succ j ih=>
  intro K;have Y:j<zN:=by omega
  obtain⟨S,V,P⟩:=ih (by omega)
  have J:p j<=BY p j:=by
   apply Nat.cast_le.mp ((u6 (by exact_mod_cast (X j Y).pos)
    (by exact_mod_cast V)).mp ?_)
   exact (U j Y).trans P
  have O:7<p j:=by
   have H:(1:R)<=((3:R)/2)^j:=uo (by norm_num)
   have M:Z (7:R)<Z (p j):=by
    have:=W j Y;linarith[Nn]
   exact Nat.cast_lt.mp ((xR (by norm_num)
    (by exact_mod_cast (X j Y).pos)).mp M)
  have L:yP (BY p j) (p j):=by
   apply Nat.Coprime.mul_left (Ld (X j Y) O);apply Nat.Coprime.prod_left;intro i T;exact (wL (X i ((yn.mp T).trans Y)) (X j Y)).mpr (N6 X W U (yn.mp T) Y).ne
  rw[Kn];refine⟨Hr S (X j Y) L (by omega),Nat.mul_pos V (X j Y).pos,?_⟩
  rw[yY,uW (by exact_mod_cast V.ne')
   (by exact_mod_cast (X j Y).ne_zero),zw]
  have:=W j Y;have G:0<=((3:R)/2)^j:=by positivity
  nlinarith
lemma Vz{f:N->N}{z90 zN:N}(U:f 0<z90)(Y:z90<=f zN):∃j<zN,f j<z90∧z90<=f (j+1):=by
 induction zN with
 | zero=> omega
 | succ zN ih=>
  by_cases X:z90<=f zN
  · obtain⟨j,T,W,V⟩:=ih X
    exact⟨j,by omega,W,V⟩
  · exact⟨zN,by omega,by omega,Y⟩
lemma Vr{p:N->N}{zN z90:N}(W:∀j<zN,(p j).Prime)(T:∀j<zN,3*((3:R)/2)^j<=Z (p j))(V:∀j<zN,Z (p j)<=4*((3:R)/2)^j)(S:210<z90)(P:Z (z90:R)<=4*((3:R)/2)^zN):∃j<zN,y8 (BY p (j+1))∧z90<=BY p (j+1)∧BY p (j+1)<z90^2∧p j<z90:=by
 have X:=cu W T V;obtain⟨_,O,M⟩:=X zN zo
 have L:z90<=BY p zN:=by
  apply Nat.cast_le.mp ((u6 (by exact_mod_cast (by omega:0<z90))
   (by exact_mod_cast O)).mp (P.trans M))
 obtain⟨j,Y,K,J⟩:=Vz (show BY p 0<z90 by simpa [BY] using S) L
 obtain⟨_,H,G⟩:=X j Y.le
 have U:p j<=BY p j:=by
  apply Nat.cast_le.mp ((u6 (by exact_mod_cast (W j Y).pos)
   (by exact_mod_cast H)).mp ((V j Y).trans G))
 refine⟨j,Y,(X (j+1) (by omega)).1,J,?_,lt_of_le_of_lt U K⟩
 rw[Kn];have F:=wP (BY p j) U;nlinarith
lemma Vv(j:N):∃p:N,p.Prime∧3*((3:R)/2)^j<Z (p:R)∧Z (p:R)<=4*((3:R)/2)^j:=by
 let r:R:=((3:R)/2)^j;have S:1<=r:=uo (by norm_num)
 have W:0<=3*r:=by positivity
 have V:⌊Q (3*r)⌋₊≠0:=(Nat.floor_pos.mpr (yu.mpr W)).ne';obtain⟨p,Y,U,T⟩:=Nat.exists_prime_lt_and_le_two_mul _ V;have X:(0:R)<p:=mod_cast Y.pos
 have P:Z (2:R)<=1:=by
  have:=uT (by norm_num:(0:R)<2)
  linarith
 refine⟨p,Y,?_,?_⟩
 · apply (xx X).mpr
   exact (w9 (u1 _).le).mp U
 · apply (u0 X).mpr
   calc
    (p:R)<=2*(⌊Q (3*r)⌋₊:R):=mod_cast T
    _<=2*Q (3*r):=ua (ws (u1 _).le) (by norm_num)
    _=Q (Z 2+3*r):=by rw[u4,u3 (by norm_num)]
    _<=Q (4*r):=yk.mpr (by linarith)
lemma dL(P:D):Ak P ∅=∏p∈P,(1-1/(p:R)):=by
 simp[Ak]
lemma NK{P:D}(Y:∀p∈P,p.Prime):Ak P ∅<=Q (-(∑p∈P,1/(p:R))):=by
 rw[dL]
 calc
  _<=∏p∈P,Q (-(1/(p:R))):=by
   apply w6
   · intro p X
     have W:(1:R)<=p:=mod_cast (Y p X).one_le;have V:(0:R)<p:=mod_cast (Y p X).pos;exact yD.mpr ((uD V).mpr W)
   · intro p _
     have h:=xz (-(1/(p:R)));linarith
  _=_:=by rw[←exp_sum,sum_neg_distrib]
def C5(P:D):R:=∑T∈P.powerset with T.Nonempty,Ak P T
lemma cK(P:D):C5 P=1-Ak P ∅:=by
 have Y:P.powerset.filter (fun T=>T.Nonempty)=P.powerset.erase ∅:=by
  ext T;simp[Finset.nonempty_iff_ne_empty,and_comm]
 unfold C5;rw[Y];have h:=sum_erase_add P.powerset (Ak P) (ym.mpr (empty_subset P));rw[II] at h;linarith
lemma cL{P:D}(Y:∀p∈P,p.Prime){m:R}(X:m<=∑p∈P,1/(p:R)):1-Q (-m)<=C5 P:=by
 rw[cK];have h:=NK Y;have W:Q (-(∑p∈P,1/(p:R)))<=Q (-m):=yk.mpr (neg_le_neg X);linarith
open scoped FinsetFamily
lemma Kr(P S T:D):Ak P S*Ak P T=Ak P (S∩T)*Ak P (S∪T):=by
 unfold Ak;rw[←zX,←zX];apply uK rfl;intro p _;by_cases Y:p∈S<;> by_cases X:p∈T<;> simp[Y,X,uv]
lemma Km(P:D)(w f g:D->R)(Y:∀T,0<=w T)(X:∀T,0<=f T)(W:∀T,0<=g T)(V:zx f)(U:zx g)(O:∀S T,w S*w T<=w (S∩T)*w (S∪T))(M:∑T∈P.powerset,w T=1):(∑T∈P.powerset,w T*f T)*(∑T∈P.powerset,w T*g T)<=∑T∈P.powerset,w T*(f T*g T):=by
 have h:=P.four_functions_theorem (f₁:=fun T=>w T*f T) (f₂:=fun T=>w T*g T) (f₃:=w) (f₄:=fun T=>w T*(f T*g T)) (fun T=>ue (Y T) (X T)) (fun T=>ue (Y T) (W T)) Y (fun T=>ue (Y T) (ue (X T) (W T))) (fun {S} _ {T} _=>show (w S*f S)*(w T*g T)<=w (S∩T)*(w (S∪T)*(f (S∪T)*g (S∪T))) from ?_) (𝒜:=P.powerset) (ℬ:=P.powerset) subset_rfl subset_rfl
 · simpa only[powerset_infs_powerset_self,powerset_sups_powerset_self,M,zu] using h
 · calc
    _=(w S*w T)*(f S*g T):=by ring
    _<=(w (S∩T)*w (S∪T))*(f (S∪T)*g (S∪T)):=us (O S T) (us (V subset_union_left) (U subset_union_right) (W T) (X _)) (ue (X S) (W T)) (ue (Y _) (Y _))
    _=_:=by ring
lemma fm{P:D}(Y:∀p∈P,p.Prime)(f g:D->R)(X:∀T,0<=f T)(W:∀T,0<=g T)(V:zx f)(U:zx g):(∑T∈P.powerset,Ak P T*f T)*(∑T∈P.powerset,Ak P T*g T)<=∑T∈P.powerset,Ak P T*(f T*g T):=Km P (Ak P) f g (fun T=>(CM Y T).le) X W V U (fun S T=>(Kr P S T).le) (II P)
lemma eK(P S T:D)(I:R):Ab P I S*Ab P I T=Ab P I (S∩T)*Ab P I (S∪T):=by
 unfold Ab
 have X:S.card+T.card=(S∩T).card+(S∪T).card:=by
  have:=card_union_add_card_inter S T;omega
 calc
  _=(Ak P S*Ak P T)*I ^(S.card+T.card)/AJ P I ^2:=by rw[zJ];ring
  _=(Ak P (S∩T)*Ak P (S∪T))*I ^((S∩T).card+(S∪T).card)/AJ P I ^2:=by
    rw[Kr,X]
  _=_:=by rw[zJ];ring
lemma e4{P:D}(X:∀p∈P,p.Prime){I:R}(W:0< I)(f g:D->R)(V:∀T,0<=f T)(U:∀T,0<=g T)(O:zx f)(M:zx g):(∑T∈P.powerset,Ab P I T*f T)*(∑T∈P.powerset,Ab P I T*g T)<=∑T∈P.powerset,Ab P I T*(f T*g T):=by
 apply Km P (Ab P I) f g _ V U O M (fun S T=>(eK P S T I).le) (Fp X W);intro T;exact un (ue (CM X T).le (zQ W.le _)) (C6 X W).le
lemma NZ{P B:D}(X:∀p∈P,p.Prime)(W:B⊆P)(F:D->R):(∑T∈P.powerset,Ak P T*F (T∩B))=∑U∈B.powerset,Ak B U*F U:=by
 apply tendsto_nhds_unique (KK X (fun T=>F (T∩B)));convert KK (fun p Y=>X p (W Y)) F using 1;funext zN;congr 1;apply uH rfl;intro n _;congr 1;ext p;simp only[yo,zH];constructor
 · exact fun Y=>⟨Y.2,Y.1.2⟩
 · exact fun Y=>⟨⟨W Y.1,Y.2⟩,Y.1⟩
def EA(B T:D):R:=if (T∩B).Nonempty then 1 else 0
lemma cJ(B T:D):0<=EA B T:=by
 unfold EA;split_ifs<;> norm_num
lemma cH(B:D):zx (EA B):=by
 intro S T X;unfold EA;by_cases Y:(S∩B).Nonempty
 · have W:(T∩B).Nonempty:=Y.mono (inter_subset_inter X subset_rfl)
   simp[Y,W]
 · simp only[zp Y]
   split_ifs<;> norm_num
lemma cG{P B:D}(Y:∀p∈P,p.Prime)(X:B⊆P):(∑T∈P.powerset,Ak P T*EA B T)=C5 B:=by
 unfold EA;rw[NZ Y X (fun U=>if U.Nonempty then (1:R) else 0)];unfold C5;rw[uR];apply uH rfl;intro U _;split_ifs<;> simp
lemma cM{P:D}(Y:∀p∈P,p.Prime)(X:P.Nonempty):0<C5 P:=by
 unfold C5;apply sum_pos'
 · intro T _
   exact (CM Y T).le
 · obtain⟨p,W⟩:=X
   exact⟨{p},zH.mpr ⟨ym.mpr (singleton_subset_iff.mpr W),singleton_nonempty p⟩,CM Y {p}⟩
lemma cr(P ii9:D)(w:D->R)(F:N->D->R)(X:∀T,0<=w T)(Y:∀i T,0<=F i T)(W:∀i,zx (F i))(U:∀S T,w S*w T<=w (S∩T)*w (S∪T))(V:∑T∈P.powerset,w T=1):(∏i∈ii9,∑T∈P.powerset,w T*F i T)<=∑T∈P.powerset,w T*∏i∈ii9,F i T:=by
 induction ii9 using wK with
 | empty=> simp[V]
 | @insert i ii9 O ih=>
  simp_rw[xd O]
  calc
   _<=(∑T∈P.powerset,w T*F i T)*(∑T∈P.powerset,w T*∏j∈ii9,F j T):=ua ih (uN (fun T _=>ue (X T) (Y i T)))
   _<=_:=by
    apply Km P w (F i) (fun T=>∏j∈ii9,F j T) X (Y i) (fun T=>uM (fun j _=>Y j T)) (W i) _ U V;intro S T M;exact uL (fun j _=>Y j S) (fun j _=>W j M)
lemma fg{P:D}(Y:∀p∈P,p.Prime)(ii9:D)(B:N->D)(X:∀i∈ii9,B i⊆P):(∏i∈ii9,C5 (B i))<=∑T∈P.powerset,Ak P T*(if ∀i∈ii9,(T∩B i).Nonempty then (1:R) else 0):=by
 calc
  _=∏i∈ii9,∑T∈P.powerset,Ak P T*EA (B i) T:=by
   apply uK rfl;intro i W;exact (cG Y (X i W)).symm
  _<=∑T∈P.powerset,Ak P T*∏i∈ii9,EA (B i) T:=cr P ii9 (Ak P) (fun i=>EA (B i)) (fun T=>(CM Y T).le) (fun i=>cJ (B i)) (fun i=>cH (B i)) (fun S T=>(Kr P S T).le) (II P)
  _=_:=by simp only[EA,prod_boole]
lemma fh{P:D}(X:∀p∈P,p.Prime)(ii9:D)(B:N->D)(W:∀i∈ii9,B i⊆P){l:R}(V:0<=l)(U:∀i∈ii9,l<=C5 (B i)):l^ii9.card<=∑T∈P.powerset,Ak P T*(if ∀i∈ii9,(T∩B i).Nonempty then (1:R) else 0):=by
 calc
  _=∏_i∈ii9,l:=(xu l).symm
  _<=∏i∈ii9,C5 (B i):=uL (fun _ _=>V) U
  _<=_:=fg X ii9 B W
def DP(j:N):D:=Af (3*((3:R)/2)^j) (4*((3:R)/2)^j)
lemma GF{j p:N}:p∈DP j↔p.Prime∧3*((3:R)/2)^j<Z (p:R)∧Z (p:R)<=4*((3:R)/2)^j:=by
 simp only[DP,Af,zH,mem_Ioc];constructor
 · rintro ⟨⟨W,V⟩,Y⟩
   have X:(0:R)<p:=mod_cast Y.pos;exact⟨Y,(xx X).mpr ((w9 (u1 _).le).mp W),(u0 X).mpr ((y9 (u1 _).le).mp V)⟩
 · rintro ⟨Y,W,V⟩
   have X:(0:R)<p:=mod_cast Y.pos;exact⟨⟨(w9 (u1 _).le).mpr ((xx X).mp W),(y9 (u1 _).le).mpr ((u0 X).mp V)⟩,Y⟩
lemma Ko(j:N):∀p∈DP j,p.Prime:=fun _ Y=>(GF.mp Y).1
lemma cv(j:N):(DP j).Nonempty:=by
 obtain⟨p,Y,X,W⟩:=Vv j;exact⟨p,GF.mpr ⟨Y,X,W⟩⟩
lemma iy:zg (fun j:N=>∑p∈DP j,1/(p:R)) zc (𝓝 (Z ((4:R)/3))):=by
 have Y:zg (fun j:N=>((3:R)/2)^j) zc zc:=yh (by norm_num)
 have X:zg (fun j:N=>3*((3:R)/2)^j) zc zc:=Y.const_mul_atTop (by norm_num)
 have W:zg (fun j:N=>2*Ao/(3*((3:R)/2)^j)) zc (𝓝 0):=tendsto_const_nhds.div_atTop X;apply tendsto_sub_nhds_zero_iff.mp;apply squeeze_zero_norm' _ W;apply yX;intro j;have U:1<=((3:R)/2)^j:=uo (by norm_num)
 have T:Z (2:R)<=1:=by
  have:=uT (by norm_num:(0:R)<2)
  linarith
 have h:=FW (show Z 2<=3*((3:R)/2)^j by linarith)
  (show 3*((3:R)/2)^j<=4*((3:R)/2)^j by linarith)
 have V:4*((3:R)/2)^j/(3*((3:R)/2)^j)=(4:R)/3:=by
  field_simp
 rw[V] at h;simpa only[wV,DP,Af,A7] using h
lemma VB{f:N->R}{c:R}(V:∀n,0< f n)(U:0<c)(T:∀ᶠ n in zc,c<=f n):∃l>0,l<=c∧∀n,l<=f n:=by
 have S (zN:N):∃l>0,l<=c∧∀j<zN,l<=f j:=by
  induction zN with
  | zero=> exact⟨c,U,zo,by omega⟩
  | succ zN ih=>
   obtain⟨l,W,X,P⟩:=ih;refine⟨min l (f zN),lt_min W (V zN),(xy _ _).trans X,?_⟩;intro j K;by_cases J:j=zN
   · subst j
     exact xI _ _
   · exact (xy _ _).trans (P j (by omega))
 obtain⟨zN,O⟩:=Filter.eventually_atTop.mp T;obtain⟨l,W,X,M⟩:=S zN;refine⟨l,W,X,fun n=>?_⟩;by_cases L:n<zN
 · exact M n L
 · exact X.trans (O n (by omega))
lemma VC:∃l:R,0<l∧l<1∧∀j:N,l<=C5 (DP j):=by
 have O:0<Z ((4:R)/3):=uU (by norm_num)
 let c:R:=1-Q (-(Z ((4:R)/3)/2))
 have X:0<c:=by
  apply yC.mpr;exact exp_lt_one_iff.mpr (by linarith)
 have W:c<1:=by
  have:=u1 (-(Z ((4:R)/3)/2));dsimp[c];linarith
 have V:∀ᶠ j in zc,c<=C5 (DP j):=by
  filter_upwards[iy.eventually_const_lt (show Z ((4:R)/3)/2<Z ((4:R)/3) by linarith)] with j U
  exact cL (Ko j) U.le
 obtain⟨l,T,S,P⟩:=VB (fun j=>cM (Ko j) (cv j)) X V;exact⟨l,T,S.trans_lt W,P⟩
lemma cN(p:N):C5 {p}=1/(p:R):=by
 have Y:({p}:D).powerset.filter (fun T=>T.Nonempty)={{p}}:=by
  ext T;simp only[zH,ym,mem_singleton];constructor
  · exact fun h=>h.2.subset_singleton_iff.mp h.1
  · intro h
    subst T;simp
 rw[C5,Y];simp[Ak]
def ES:N->D
 | 0=>{2}
 | 1=>{3}
 | 2=>{5}
 | 3=>{7}
 | j+4=> DP j
lemma cw(j:N):∀p∈ES j,p.Prime:=by
 rcases lt_or_ge j 4 with Y | Y
 · interval_cases j<;> norm_num[ES]
 · obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le Y
   rw[jq 4 k];exact Ko k
lemma VD:∃l:R,0<l∧l<1∧∀j:N,l<=C5 (ES j):=by
 obtain⟨l,W,V,U⟩:=VC;refine⟨min l (1/7),lt_min W (by norm_num),(xy _ _).trans_lt V,?_⟩
 intro j;rcases lt_or_ge j 4 with X | X
 · have T:min l ((1:R)/7)<=1/7:=xI _ _
   interval_cases j<;>
    simp only[ES,cN,yT]<;>
    linarith
 · obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le X
   rw[jq 4 k];exact (xy _ _).trans (U k)
def C4(zN:N):D:=(zf (zN+4)).biUnion ES
lemma Iz(zN:N):∀p∈C4 zN,p.Prime:=by
 intro p Y;obtain⟨j,_hj,Y⟩:=yp.mp Y;exact cw j p Y
lemma cx{zN j:N}(Y:j<zN+4):ES j⊆C4 zN:=by
 intro p X;exact yp.mpr ⟨j,yn.mpr Y,X⟩
abbrev EG(zN:N)(T:D):Prop:=∀j<zN+4,(T∩ES j).Nonempty
lemma Vq:∃l:R,0<l∧l<1∧∀zN:N,l^(zN+4)<=∑T∈(C4 zN).powerset,Ak (C4 zN) T*(if EG zN T then (1:R) else 0):=by
 obtain⟨l,X,W,V⟩:=VD;refine⟨l,X,W,fun zN=>?_⟩;have h:=fh (Iz zN) (zf (zN+4)) ES (fun j U=>cx (yn.mp U)) X.le (fun j _=>V j);simpa only[card_range,yn,EG] using h
lemma EG.seed_primes{zN:N}{T:D}(h:EG zN T):({2,3,5,7}:D)⊆T:=by
 have Y {p:N}(X:(T∩{p}).Nonempty):p∈T:=by
  obtain⟨q,W⟩:=X;obtain⟨V,U⟩:=yo.mp W;simpa only[mem_singleton.mp U] using V
 have S:2∈T:=Y (h 0 (by omega))
 have P:3∈T:=Y (h 1 (by omega))
 have O:5∈T:=Y (h 2 (by omega))
 have M:7∈T:=Y (h 3 (by omega))
 simpa only[insert_subset_iff,singleton_subset_iff] using And.intro S ⟨P,O,M⟩
lemma EG.prime_windows{zN:N}{T:D}(h:EG zN T)(j:N)(Y:j<zN):(T∩DP j).Nonempty:=by
 exact h (j+4) (by omega)
lemma cs{p:N->N}{zN j:N}(X:∀i<zN,(p i).Prime)(W:∀i<zN,3*((3:R)/2)^i<=Z (p i))(U:∀i<zN,Z (p i)<=4*((3:R)/2)^i)(Y:j<zN):yP (BY p j) (p j):=by
 have T:7<p j:=by
  have P:(1:R)<=((3:R)/2)^j:=uo (by norm_num)
  have S:Z (7:R)<Z (p j):=by
   have:=W j Y;linarith[Nn]
  exact Nat.cast_lt.mp ((xR (by norm_num)
   (by exact_mod_cast (X j Y).pos)).mp S)
 apply Nat.Coprime.mul_left (Ld (X j Y) T);apply Nat.Coprime.prod_left;intro i V;exact (wL (X i ((yn.mp V).trans Y)) (X j Y)).mpr (N6 X W U (yn.mp V) Y).ne
lemma ct{p:N->N}{zN n:N}(Y:∀i<zN,(p i).Prime)(X:∀i<zN,3*((3:R)/2)^i<=Z (p i))(W:∀i<zN,Z (p i)<=4*((3:R)/2)^i)(V:210∣n)(U:∀i<zN,p i∣n):∀j≤zN,BY p j∣n:=by
 intro j;induction j with
 | zero=> simpa [BY] using fun _:0<=zN=>V
 | succ j ih=>
  intro T;rw[Kn]
  exact (cs Y X W (by omega)).mul_dvd_of_dvd_of_dvd
   (ih (by omega)) (U j (by omega))
def Ft(z90 n:N):Prop:=∃b:N,y8 b∧z90<=b∧b<z90^2∧b∣n
def Dk(z90:N)(T:D):R:={U:D | Ft z90 (∏p∈U,p)}.indicator (fun _=>(1:R)) T
lemma EG.hasPracticalSeed{zN z90:N}{T:D}(h:EG zN T)(P:210<z90)(O:Z (z90:R)<=4*((3:R)/2)^zN):Ft z90 (∏p∈T,p):=by
 have M:∀j:N,∃p:N,zN<=j∨(p∈T∧p∈DP j):=by
  intro j;by_cases Y:j<zN
  · obtain⟨p,X⟩:=h.prime_windows j Y
    exact⟨p,wa (yo.mp X)⟩
  · exact⟨2,wh (Nat.le_of_not_gt Y)⟩
 choose p L using M;have X:∀j<zN,p j∈T∧p j∈DP j:=fun j Y=>(L j).resolve_left (not_le_of_gt Y);have W:∀j<zN,(p j).Prime:=fun j Y=>(GF.mp (X j Y).2).1;have V:∀j<zN,3*((3:R)/2)^j<=Z (p j):=fun j Y=>(GF.mp (X j Y).2).2.1.le;have U:∀j<zN,Z (p j)<=4*((3:R)/2)^j:=fun j Y=>(GF.mp (X j Y).2).2.2
 have K:210∣∏p∈T,p:=by
  have S:=xW ({2,3,5,7}:D) T (fun q=>q) h.seed_primes;norm_num at S;exact S
 have J:∀j<zN,p j∣∏q∈T,q:=fun j Y=>Finset.dvd_prod_of_mem (fun q=>q) (X j Y).1;obtain⟨j,Y,H,G,F,_⟩:=Vr W V U P O;exact⟨BY p (j+1),H,G,F,ct W V U K J (j+1) (by omega)⟩
lemma Vt:∃l:R,0<l∧l<1∧∀zN z90:N,210<z90->Z (z90:R)<=4*((3:R)/2)^zN->l^(zN+4)<=∑T∈(C4 zN).powerset,Ak (C4 zN) T*Dk z90 T:=by
 obtain⟨l,W,V,U⟩:=Vq;refine⟨l,W,V,fun zN z90 S P=>(U zN).trans ?_⟩;apply uI;intro T _;simp only[Dk,wc,wj];by_cases X:EG zN T
 · rw[zn X,zn (X.hasPracticalSeed S P)]
 · simp only[zp X,zl]
   have O:0<=Ak (C4 zN) T:=(CM (Iz zN) T).le;split_ifs<;> simp_all
def CN(z90:N):N:=⌈Z (Z (z90:R)/4)/Z ((3:R)/2)⌉₊
lemma Gy{z90:N}(Y:210<z90):4<Z (z90:R):=by
 exact M6.trans_lt (log_lt_log (by norm_num) (by exact_mod_cast Y))
lemma gf{z90:N}(X:210<z90):Z (z90:R)<=4*((3:R)/2)^CN z90:=by
 have V:=Gy X;have W:0<Z ((3:R)/2):=uU (by norm_num)
 have Y:=y1 (Z (Z (z90:R)/4)/Z ((3:R)/2));change Z (Z (z90:R)/4)/Z ((3:R)/2)<=(CN z90:R) at Y;have h:=(ug W).mp Y;rw[←uZ] at h
 have U:=(u6 (by positivity:0<Z (z90:R)/4)
  (zB (by norm_num:(0:R)<3/2) _)).mp h
 linarith
lemma gi{z90:N}(X:210<z90):(CN z90:R)<Z (Z (z90:R))/Z ((3:R)/2)+1:=by
 have T:=Gy X;have Y:0<Z ((3:R)/2):=uU (by norm_num)
 have W:1<=Z (z90:R)/4:=by linarith
 have V:0<=Z (Z (z90:R)/4)/Z ((3:R)/2):=un (uV W) Y.le
 have U:Z (Z (z90:R)/4)<=Z (Z (z90:R)):=by
  rw[uY (by linarith:Z (z90:R)≠0) (by norm_num)]
  exact sub_le_self _ (uV (by norm_num))
 exact (wn V).trans_le (uj (uc U Y.le) zo)
lemma gg{z90 j:N}(Y:210<z90)(X:j<CN z90):4*((3:R)/2)^j<Z (z90:R):=by
 have U:=Gy Y;have W:0<Z ((3:R)/2):=uU (by norm_num)
 have V:(j:R)<Z (Z (z90:R)/4)/Z ((3:R)/2):=Nat.lt_ceil.mp X;have h:=(lt_div_iff₀ W).mp V;rw[←uZ] at h
 have T:=(xR (zB (by norm_num:(0:R)<3/2) _)
  (by positivity:0<Z (z90:R)/4)).mp h
 linarith
lemma cA{z90 p:N}(V:210<z90)(U:p∈C4 (CN z90)):p<z90:=by
 obtain⟨j,T,Y⟩:=yp.mp U;have P:=yn.mp T;rcases lt_or_ge j 4 with X | X
 · interval_cases j<;> simp only[ES,mem_singleton] at Y<;> omega
 · obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le X
   rw[jq 4 k] at Y;have W:=GF.mp Y;have S:Z (p:R)<Z (z90:R):=W.2.2.trans_lt (gg V (by omega))
   exact Nat.cast_lt.mp ((xR (by exact_mod_cast W.1.pos) (by exact_mod_cast (show 0<z90 by omega))).mp S)
lemma gh{l:R}(X:0<l)(T:l<1){z90:N}(W:210<z90):l^5/(Z (z90:R))^(-Z l/Z ((3:R)/2))<=l^(CN z90+4):=by
 have V:0<Z (z90:R):=by linarith[Gy W]
 have U:=u2 V (-Z l/Z ((3:R)/2));apply (u6 (up (zB X 5) U) (zB X (CN z90+4))).mp;rw[uY (zB X 5).ne' U.ne',uZ,log_rpow V,uZ];simp only[yZ,yT];have S:=mul_le_mul_of_nonpos_right (gi W).le (log_neg X T).le
 calc
  5*Z l-(-Z l/Z (3/2))*Z (Z (z90:R))=(Z (Z (z90:R))/Z (3/2)+1)*Z l+4*Z l:=by ring
  _<=((CN z90:R)+4)*Z l:=by linarith
lemma Vs:∃c:R,0<c∧∃C:R,0<C∧∀z90:N,210<z90->c/(Z (z90:R))^C<=∑T∈(C4 (CN z90)).powerset,Ak (C4 (CN z90)) T*Dk z90 T:=by
 obtain⟨l,Y,V,U⟩:=Vt;refine⟨l^5,zB Y 5,-Z l/Z ((3:R)/2),up (neg_pos.mpr (log_neg Y V)) (uU (by norm_num)),?_⟩
 intro z90 X;exact (gh Y V X).trans (U (CN z90) z90 X (gf X))
lemma NY{P B:D}(Y:∀p∈P,p.Prime)(X:B⊆P)(f:D->R)(W:zx f):(∑T∈B.powerset,Ak B T*f T)<=∑T∈P.powerset,Ak P T*f T:=by
 rw[←NZ Y X f];apply uI;intro T _;exact ua (W inter_subset_left) (CM Y T).le
lemma eY{P:D}(X:∀p∈P,p.Prime){I:R}(W:1<=I)(f:D->R)(U:∀T,0<=f T)(O:zx f):(∑T∈P.powerset,Ak P T*f T)<=∑T∈P.powerset,Ab P I T*f T:=by
 have V:0< I:=yH.trans_le W
 have M:zx (fun T:D=>I ^T.card):=by
  intro S T L;exact um W (xl L)
 have h:=fm X f (fun T=>I ^T.card) U (fun T=>(zB V T.card).le) O M;rw[Hy] at h
 have K:(∑T∈P.powerset,Ab P I T*f T)=(∑T∈P.powerset,Ak P T*(f T*I ^T.card))/AJ P I:=by
  rw[zD];apply uH rfl;intro T _;unfold Ab;ring
 rw[K];exact (uh (C6 X V)).mpr h
lemma Ft.of_dvd{z90 m n:N}(h:Ft z90 m)(Y:m∣n):Ft z90 n:=by
 obtain⟨b,X,W,V,U⟩:=h;exact⟨b,X,W,V,U.trans Y⟩
lemma cz(z90:N)(T:D):0<=Dk z90 T:=by
 simp only[Dk,wc,wj];split_ifs<;> norm_num
lemma cy(z90:N)(T:D):Dk z90 T<=1:=by
 simp only[Dk,wc,wj];split_ifs<;> norm_num
lemma NA(z90:N):zx (Dk z90):=by
 intro S T X;simp only[Dk,wc,wj];by_cases Y:Ft z90 (∏p∈S,p)
 · have W:=Y.of_dvd (xW S T (fun p=>p) X)
   rw[zn Y,zn W]
 · rw[zp Y]
   split_ifs<;> norm_num
lemma Me:∃c:R,0<c∧∃C:R,0<C∧∀z90:N,210<z90->∀P:D,(∀p∈P,p.Prime)->C4 (CN z90)⊆P->∀I:R,1<=I->c/(Z (z90:R))^C<=∑T∈P.powerset,Ab P I T*Dk z90 T:=by
 obtain⟨c,W,C,V,U⟩:=Vs;refine⟨c,W,C,V,?_⟩;intro z90 S P X O I M;exact (U z90 S).trans ((NY X O (Dk z90) (NA z90)).trans (eY X M (Dk z90) (cz z90) (NA z90)))
lemma iw{z90:N->N}{p:N->R}{c C:R}(Y:0<c)(M:∀ᶠ n in zc,210<z90 n)(L:∀ᶠ n in zc,c/(Z (z90 n:R))^C<=p n)(K:∀ᶠ n in zc,p n<=1)(J:zg (fun n:N=>Z (Z (z90 n:R))/n) zc (𝓝 0)):zg (fun n:N=>-Z (p n)/n) zc (𝓝 0):=by
 have H:zg (fun n:N=>-Z c/n+C*(Z (Z (z90 n:R))/n)) zc (𝓝 0):=by
  simpa using (xQ (-Z c)).add (J.const_mul C)
 have X:∀ᶠ n in zc,0<=-Z (p n)/n∧-Z (p n)/n<=-Z c/n+C*(Z (Z (z90 n:R))/n):=by
  filter_upwards[M,L,K,u9 0] with n G W F E
  have V:(0:R)<n:=mod_cast E;have U:0<Z (z90 n:R):=by linarith[Gy G]
  have T:=u2 U C;have S:=up Y T;have P:0<p n:=S.trans_le W;have O:=(u6 S P).mpr W;rw[uY Y.ne' T.ne',log_rpow U] at O;refine⟨un (neg_nonneg.mpr (log_nonpos P.le F)) V.le,?_⟩;have d9:=uc (neg_le_neg O) V.le
  calc
   _<=-(Z c-C*Z (Z (z90 n:R)))/n:=d9
   _=-Z c/n+C*(Z (Z (z90 n:R))/n):=by ring
 exact squeeze_zero' (X.mono fun _ h=>h.1) (X.mono fun _ h=>h.2) H
def Hq(z90:N)(P:D)(I:R):R:=∑T∈P.powerset,Ab P I T*Dk z90 T
lemma cB{P:D}(Y:∀p∈P,p.Prime){I:R}(W:0< I)(z90:N):Hq z90 P I<=1:=by
 calc
  _<=∑T∈P.powerset,Ab P I T:=by
   apply uI;intro T _;apply mul_le_of_le_one_right
   · exact un (ue (CM Y T).le (zB W _).le) (C6 Y W).le
   · exact cy z90 T
  _=1:=Fp Y W
lemma ix(z90:N->N)(P:N->D)(X:∀n p,p∈P n->p.Prime){I:R}(W:1<=I)(V:∀ᶠ n in zc,210<z90 n)(U:∀ᶠ n in zc,C4 (CN (z90 n))⊆P n)(T:zg (fun n:N=>Z (Z (z90 n:R))/n) zc (𝓝 0)):zg (fun n:N=>-Z (Hq (z90 n) (P n) I)/n) zc (𝓝 0):=by
 obtain⟨c,S,C,_hC,O⟩:=Me;apply iw (C:=C) S V _ _ T
 · filter_upwards[V,U] with n M L
   exact O (z90 n) M (P n) (X n) L I W
 · exact yX fun n=>
    cB (X n) (yH.trans_le W) (z90 n)
lemma GA{s:R}(W:0<=s):s<=Z (⌈Q s⌉₊:R)∧Z (⌈Q s⌉₊:R)<=s+Z 2:=by
 have Y:=y1 (Q s);have X:(0:R)<⌈Q s⌉₊:=(u1 s).trans_le Y;refine⟨(xw X).mpr Y,?_⟩;have U:1<=Q s:=one_le_exp W;have T:=wn (u1 s).le;have V:(⌈Q s⌉₊:R)<=2*Q s:=by linarith
 have h:=(u6 X (uq (by norm_num) (u1 s))).mpr V
 rw[uW (by norm_num:(2:R)≠0) (exp_ne_zero s),zU] at h
 linarith
lemma P7{P:D}{b L:N}(X:0<b)(T:b<L)(W:∀p∈P,p.Prime)(V:∀p∈P,L<=p):yP b (∏p∈P,p):=by
 apply jO;intro p Y;apply Nat.Coprime.symm;apply (W p Y).coprime_iff_not_dvd.mpr;intro U;have:=wx X U;have:=V p Y;omega
lemma As{a b:R}{p:N}:p∈Af a b↔p.Prime∧a<Z (p:R)∧Z (p:R)<=b:=by
 simp only[Af,zH,mem_Ioc];constructor
 · rintro ⟨⟨W,V⟩,Y⟩
   have X:(0:R)<p:=mod_cast Y.pos;exact⟨Y,(xx X).mpr ((w9 (u1 _).le).mp W),(u0 X).mpr ((y9 (u1 _).le).mp V)⟩
 · rintro ⟨Y,W,V⟩
   have X:(0:R)<p:=mod_cast Y.pos;exact⟨⟨(w9 (u1 _).le).mpr ((xx X).mp W),(y9 (u1 _).le).mpr ((u0 X).mp V)⟩,Y⟩
lemma dq{a b u h:R}(V:Z 2<=a)(F:0<=h):(∑p∈(Af a b).filter (fun p:N=>u<=Z (p:R)∧Z (p:R)<=u+h),1/(p:R))<=(h+1+2*Ao)/a:=by
 let q9:=(Af a b).filter (fun p:N=>u<=Z (p:R)∧Z (p:R)<=u+h);change (∑p∈q9,1/(p:R))<=_;have Y:0<a:=(uU (by norm_num:(1:R)<2)).trans_le V
 have U:0<=h+1+2*Ao:=by positivity [C2]
 by_cases T:q9.Nonempty
 · have S:q9⊆Af (max a (u-1)) (u+h):=by
    intro p X;obtain⟨M,P⟩:=zH.mp X;obtain⟨L,K,_hpb⟩:=As.mp M;exact As.mpr ⟨L,max_lt K (by linarith[P.1]),P.2⟩
   obtain⟨p,X⟩:=T;have O:=As.mp (S X);have J:max a (u-1)<=u+h:=O.2.1.le.trans O.2.2;have W:a<=max a (u-1):=uA _ _
   have H:u+h-max a (u-1)+2*Ao<=h+1+2*Ao:=by
    have:=uz a (u-1);linarith
   calc
    _<=A7 (max a (u-1)) (u+h):=by
     exact uJ S (fun _ _ _=>by positivity)
    _<=(u+h-max a (u-1)+2*Ao)/max a (u-1):=ND (V.trans W) J
    _<=(h+1+2*Ao)/max a (u-1):=uc H (Y.trans_le W).le
    _<=_:=ud U Y W
 · have G:q9=∅:=not_nonempty_iff_eq_empty.mp T
   rw[G,sum_empty];exact un U Y.le
def Ar(I:R)(p:N):R:=I/((p:R)+I-1)
lemma GN{p:N}(W:p.Prime){I:R}(V:0< I):0<Ar I p∧Ar I p<1:=by
 have U:(1:R)<p:=mod_cast W.one_lt;have X:0<(p:R)+I-1:=by linarith
 exact⟨up V X,(div_lt_one X).mpr (by linarith)⟩
lemma A8{P:D}(Y:∀p∈P,p.Prime){I:R}(W:0< I)(T:D):0<Ab P I T:=up (uq (CM Y T) (zB W _)) (C6 Y W)
lemma eF(P:D)(I z:R):∑T∈P.powerset,Ab P I T*z^T.card=AJ P (I*z)/AJ P I:=by
 simp only[Ab,xo,←zD];congr 1;rw[←Hy];apply uH rfl;intro T _;rw[z5];ring
lemma es{P:D}(X:∀p∈P,p.Prime){I:R}(S:0< I)(z:R):AJ P (I*z)/AJ P I=∏p∈P,(1+(z-1)*Ar I p):=by
 unfold AJ;rw[←xe];apply uK rfl;intro p W;have V:(p:R)≠0:=mod_cast (X p W).ne_zero;have O:(1:R)<p:=mod_cast (X p W).one_lt;have U:(p:R)+I-1≠0:=by linarith
 have T:1+(I-1)/(p:R)=((p:R)+I-1)/p:=by
  field_simp;ring
 rw[T];unfold Ar;field_simp[V,U];ring
lemma Ky{p:N}(X:p.Prime){I z:R}(W:0< I)(V:0<z):0<1+(z-1)*Ar I p:=by
 obtain⟨U,T⟩:=GN X W;have S:=uq V U;nlinarith
lemma br{p:N}(X:p.Prime){I z:R}(W:0< I)(V:0<z):Z (1+(z-1)*Ar I p)<=(z-1)*Ar I p:=by
 simpa using uT (Ky X W V)
lemma eG{P:D}(Y:∀p∈P,p.Prime){I z:R}(X:0< I)(U:0<z):(∑T∈P.powerset,Ab P I T*z^T.card)<=Q ((z-1)*∑p∈P,Ar I p):=by
 rw[eF,es Y X,uQ,exp_sum];apply w6
 · intro p W
   exact (Ky (Y p W) X U).le
 · intro p W
   exact (u0 (Ky (Y p W) X U)).mp (br (Y p W) X U)
lemma eI{P:D}(X:∀p∈P,p.Prime){I:R}(W:0< I)(s:R):(∑T∈P.powerset,Ab P I T*Q (s*T.card))<=Q ((Q s-1)*∑p∈P,Ar I p):=by
 simpa only[uv s,u5] using eG X W (u1 s)
lemma NS{P:D}(X:∀p∈P,p.Prime){I:R}(W:0< I)(F:D->Prop)[zs F](s a:R)(U:∀T∈P.powerset,F T->s*a<=s*(T.card:R)):(∑T∈P.powerset.filter F,Ab P I T)<=Q ((Q s-1)*(∑p∈P,Ar I p)-s*a):=by
 have S:(∑T∈P.powerset.filter F,Ab P I T)*Q (s*a)<=∑T∈P.powerset,Ab P I T*Q (s*T.card):=by
  rw[sum_mul]
  calc
   _<=∑T∈P.powerset.filter F,Ab P I T*Q (s*T.card):=by
    apply uI;intro T V;exact ua (yk.mpr (U T (zH.mp V).1 (zH.mp V).2)) (A8 X W T).le
   _<=_:=uJ (zV _ _) (fun T _ _=>ue (A8 X W T).le (u1 _).le)
 calc
  _<=Q ((Q s-1)*(∑p∈P,Ar I p))/Q (s*a):=(uh (u1 _)).mpr (S.trans (eI X W s))
  _=_:=(exp_sub _ _).symm
lemma Ot{P B:D}(M:B⊆P)(G:D->D->R):(∑T∈P.powerset,G (T∩B) (T \ B))=∑U∈B.powerset,∑V∈(P \ B).powerset,G U V:=by
 rw[←sum_product'];apply sum_bij (fun T _=>(T∩B,T \ B))
 · intro T L
   apply mem_product.mpr;constructor
   · exact ym.mpr inter_subset_right
   · apply ym.mpr
     intro p Y;exact ys.mpr ⟨ym.mp L (ys.mp Y).1,(ys.mp Y).2⟩
 · intro S _ T _ h
   have K:=zy (fun UV:D ×D=>UV.2∪UV.1) h;simpa only[sdiff_union_inter] using K
 · rintro ⟨U,V⟩ J
   obtain⟨H,F⟩:=mem_product.mp J;have X:U⊆B:=ym.mp H;have W:V⊆P \ B:=ym.mp F;refine⟨U∪V,ym.mpr ?_,?_⟩
   · intro p Y
     rcases yw.mp Y with Y | Y
     · exact M (X Y)
     · exact (ys.mp (W Y)).1
   · apply Prod.ext
     · apply Finset.ext
       intro p;simp only[yo,yw];constructor
       · rintro ⟨Y | Y,O⟩
         · exact Y
         · exact y3 ((ys.mp (W Y)).2 O)
       · intro Y
         exact⟨wh Y,X Y⟩
     · apply Finset.ext
       intro p;simp only[ys,yw];constructor
       · rintro ⟨Y | Y,O⟩
         · exact y3 (O (X Y))
         · exact Y
       · intro Y
         exact⟨wa Y,(ys.mp (W Y)).2⟩
 · intro T _
   rfl
lemma dQ{P B:D}(X:B⊆P)(T:D):Ak P T=Ak (P \ B) (T \ B)*Ak B (T∩B):=by
 unfold Ak;rw[←prod_sdiff X];congr 1
 · apply uK rfl
   intro p Y;simp[(ys.mp Y).2]
 · apply uK rfl
   intro p Y;simp[Y]
lemma et{P B:D}(X:B⊆P)(I:R):AJ P I=AJ (P \ B) I*AJ B I:=by
 exact (prod_sdiff X).symm
lemma IF{P B:D}(X:B⊆P)(T:D)(I:R):Ab P I T=Ab B I (T∩B)*Ab (P \ B) I (T \ B):=by
 simp only[Ab,dQ X T,et X I];rw[←card_inter_add_card_sdiff T B,zJ];simp only[uu,mul_inv_rev];ring
lemma HD{P B:D}(W:∀p∈P,p.Prime)(X:B⊆P){I:R}(S:0< I)(F:D->R):(∑T∈P.powerset,Ab P I T*F (T∩B))=∑U∈B.powerset,Ab B I U*F U:=by
 calc
  _=∑T∈P.powerset,Ab B I (T∩B)*Ab (P \ B) I (T \ B)*F (T∩B):=by
   apply uH rfl;intro T _;rw[IF X]
  _=∑U∈B.powerset,∑V∈(P \ B).powerset,Ab B I U*Ab (P \ B) I V*F U:=Ot X (fun U V=>Ab B I U*Ab (P \ B) I V*F U)
  _=_:=by
   apply uH rfl;intro U _
   calc
    _=(Ab B I U*F U)*∑V∈(P \ B).powerset,Ab (P \ B) I V:=by
     rw[uQ];apply uH rfl;intro V _;ring
    _=_:=by
     rw[Fp (fun p O=>W p (ys.mp O).1) S,zk]
lemma HC{P B:D}(X:∀p∈P,p.Prime)(W:B⊆P){I:R}(V:0< I)(F:D->Prop)[zs F]:(∑T∈P.powerset.filter (fun T=>F (T∩B)),Ab P I T)=∑U∈B.powerset.filter F,Ab B I U:=by
 simpa only[uR,zI,zk,zl] using HD X W V (fun U=>if F U then 1 else 0)
lemma Vp{v X:R}(V:0<v)(W:v<X):∃Y:R,0<Y∧Q (Y*v+X*(Q (-Y)-1))<1:=by
 let Y:R:=(X-v)/(2*v);have U:0<Y:=up (yC.mpr W) (by positivity)
 have T:0<1+Y:=by linarith
 have S:0<X:=V.trans W
 have P:v*(1+Y)<X:=by
  dsimp[Y];field_simp;nlinarith[uq V (yC.mpr W)]
 have O:Q (-Y)<=1/(1+Y):=by
  rw[zM,←zK];exact uf T (by linarith[xz Y])
 refine⟨Y,U,exp_lt_one_iff.mpr ?_⟩
 calc
  _<=Y*v+X*(1/(1+Y)-1):=uj zo (ua (x6 O 1) S.le)
  _=Y/(1+Y)*(v*(1+Y)-X):=by field_simp;ring
  _<0:=mul_neg_of_pos_of_neg (up U T) (sub_neg.mpr P)
lemma f0{x y q:R}(X:0<x)(Y:0< y)(V:0< q)(U:q<=y-x):1/y<=(Z y-Z x)/q:=by
 have W:=one_sub_inv_le_log_of_pos (up Y X);rw[inv_div,uY Y.ne' X.ne'] at W
 have T:q/y<=Z y-Z x:=by
  calc
   q/y<=(y-x)/y:=uc U Y.le
   _=1-x/y:=by field_simp
   _<=Z y-Z x:=W
 calc
  1/y=(q/y)/q:=by field_simp
  _<=(Z y-Z x)/q:=uc T V.le
lemma hO(s:D){L U q:R}(Y:0<L)(X:0< q)(O:L<=U)(W:∀n∈s,L<=(n:R)∧(n:R)<=U)(M:∀m∈s,∀n∈s,m<n->q<=(n:R)-(m:R)):(∑n∈s,1/(n:R))<=1/L+Z (U/L)/q:=by
 induction s using Finset.induction_on_max generalizing U with
 | empty=>
   simp only[sum_empty];exact xc (one_div_nonneg.mpr Y.le) (un (uV ((one_le_div Y).mpr O)) X.le)
 | @insert a s K ih=>
   have F:a∉s:=by
    intro E;exact (lt_irrefl a) (K a E)
   have J:L<=(a:R):=(W a (zP a s)).1;have d9:(a:R)<=U:=(W a (zP a s)).2;have T:0<(a:R):=Y.trans_le J;rw[xp F];by_cases S:s.Nonempty
   · let b:=s.max' S
     have P:b∈s:=max'_mem s S;have H:L<=(b:R):=(W b (z3 P)).1;have G:0<(b:R):=Y.trans_le H;have B:b<a:=K b P
     have A:∀n∈s,L<=(n:R)∧(n:R)<=(b:R):=by
      intro n V;exact⟨(W n (z3 V)).1,by exact_mod_cast le_max' s n V⟩
     have z:∀m∈s,∀n∈s,m<n->q<=(n:R)-(m:R):=by
      intro m y n V x;exact M m (z3 y) n (z3 V) x
     have w:=ih H A z;have v:=f0 G T X (M b (z3 P) a (zP a s) B)
     calc
      1/(a:R)+∑n∈s,1/(n:R)<=(Z (a:R)-Z (b:R))/q+(1/L+Z ((b:R)/L)/q):=uj v w
      _=1/L+Z ((a:R)/L)/q:=by
       rw[uY G.ne' Y.ne',uY T.ne' Y.ne'];ring
      _<=1/L+Z (U/L)/q:=by
       apply uj zo;apply uc _ X.le;exact uX (up T Y) (uc d9 Y.le)
   · have u:s=∅:=not_nonempty_iff_eq_empty.mp S
     rw[u,sum_empty,zO]
     calc
      1/(a:R)<=1/L:=uf Y J
      _<=1/L+Z (U/L)/q:=xr (un (uV ((one_le_div Y).mpr O)) X.le)
lemma h9(s:D){L U:R}{q a:N}(W:0<L)(V:0< q)(T:L<=U)(S:∀n∈s,L<=(n:R)∧(n:R)<=U)(Y:∀n∈s,yN q n a):(∑n∈s,1/(n:R))<=1/L+Z (U/L)/(q:R):=by
 apply hO s W (by exact_mod_cast V) T S
 intro m P n O X;have M:q∣n-m:=((Y m P).trans (Y n O).symm).dvd';have K:q<=n-m:=wx (Nat.sub_pos_of_lt X) M;have J:(q:R)<=((n-m:N):R):=mod_cast K;rwa [wZ X.le] at J
lemma ia{L U:R}{q a:N}(Y:0<L)(T:0< q)(W:L<=U):(∑n∈(Ioc ⌊L⌋₊ ⌊U⌋₊).filter (fun n=>yN q n a),1/(n:R))<=1/L+Z (U/L)/(q:R):=by
 apply h9 _ Y T W
 · intro n X
   have V:=mem_Ioc.mp (zH.mp X).1;exact⟨((w9 Y.le).mp V.1).le,(y9 (Y.le.trans W)).mp V.2⟩
 · intro n X
   exact (zH.mp X).2
lemma h8{v b:R}{q a:N}(Y:0< q)(X:v<=b):(∑n∈(Ioc ⌊Q v⌋₊ ⌊Q b⌋₊).filter (fun n=>yN q n a),1/(n:R))<=Q (-v)+(b-v)/(q:R):=by
 have h:=ia (a:=a) (u1 v) Y (yk.mpr X);simpa only[uY (exp_ne_zero b) (exp_ne_zero v),zU,zK,zM] using h
lemma dl{v Y:R}(X:Z 2<=v)(W:0<Y)(V:Y<=1)(P:8*Ao<=Y*v):Y/4<=A7 v ((1+Y)*v):=by
 have U:0<v:=(uU (by norm_num:(1:R)<2)).trans_le X
 have T:v<=(1+Y)*v:=by nlinarith
 have O:Y/2<=Z (1+Y):=by
  calc
   Y/2<=2*Y/(Y+2):=by
    apply (uh (by linarith:0<Y+2)).mpr
    nlinarith[ue W.le (yD.mpr V)]
   _<=Z (1+Y):=le_log_one_add_of_nonneg W.le
 have M:2*Ao/v<=Y/4:=by
  apply (ug U).mpr;nlinarith
 have h:=FW X T;have S:(1+Y)*v/v=1+Y:=by field_simp
 rw[S] at h;have L:=(yE.mp h).1;linarith
lemma dm{v Y:R}(X:Z 2<=v)(T:0<Y)(S:8*Ao<=Y*v):A7 v ((1+Y)*v)<=5*Y/4:=by
 have W:0<v:=(uU (by norm_num:(1:R)<2)).trans_le X
 have V:v<=(1+Y)*v:=by nlinarith
 have P:Z (1+Y)<=Y:=by
  have h:=uT (by linarith:0<1+Y)
  linarith
 have O:2*Ao/v<=Y/4:=by
  apply (ug W).mpr;nlinarith
 have h:=FW X V;have U:(1+Y)*v/v=1+Y:=by field_simp
 rw[U] at h;have M:=(yE.mp h).2;linarith
lemma ds{v b:R}{q a:N}(Y:0< q)(X:v<=b):(∑p∈(Af v b).filter (fun p=>yN q p a),1/(p:R))<=Q (-v)+(b-v)/(q:R):=by
 have W:(Af v b).filter (fun p=>yN q p a)⊆(Ioc ⌊Q v⌋₊ ⌊Q b⌋₊).filter (fun p=>yN q p a):=by
  intro p V;obtain⟨U,T⟩:=zH.mp V;exact zH.mpr ⟨(zH.mp U).1,T⟩
 calc
  _<=∑p∈(Ioc ⌊Q v⌋₊ ⌊Q b⌋₊).filter (fun p=>yN q p a),1/(p:R):=uJ W (fun _ _ _=>by positivity)
  _<=_:=h8 Y X
def Au{ι:Type*}[zd ι]{α:ι->Type*}(w:∀i,α i->R)(x:∀i,α i):R:=∏i,w i (x i)
lemma Et{ι:Type*}[zd ι]{α:ι->Type*}{w:∀i,α i->R}(Y:∀i y,0<=w i y)(x:∀i,α i):0<=Au w x:=uM (fun i _=>Y i (x i))
lemma Fo{ι:Type*}[zd ι][zj ι]{α:ι->Type*}[∀i,zd (α i)](w:∀i,α i->R)(Y:∀i,∑y,w i y=1):∑x:∀i,α i,Au w x=1:=by
 simp only[Au,←jD,Y,prod_const_one]
lemma W3{α β:Type*}[zd α][zd β](u:α->R)(v:β->R)(F:α->β->R)(c:R)(Y:∀x,0<=u x)(X:∑x,u x=1)(W:∀x,∑y,v y*F x y<=c):(∑x,∑y,u x*v y*F x y)<=c:=by
 calc
  _=∑x,u x*(∑y,v y*F x y):=by
   apply uH rfl;intro x _;rw[uQ];apply uH rfl;intro y _;ring
  _<=∑x,u x*c:=uI (fun x _=>ua (W x) (Y x))
  _=c:=by rw[←sum_mul,X,zu]
lemma V2{ι:Type*}[zd ι][zj ι]{α:ι->Type*}(w:∀i,α i->R)(i:ι)(x:∀i,α i):Au w x=w i (x i)*(∏j:{j:ι//j≠i},w j (x j)):=by
 unfold Au;rw[←mul_prod_erase univ (fun j=>w j (x j)) (zq i)];congr 1;exact prod_subtype (univ.erase i) (by intro j;simp) (fun j=>w j (x j))
lemma JH{ι:Type*}[zd ι][zj ι]{α:ι->Type*}[∀i,zd (α i)](w:∀i,α i->R)(F:(∀i,α i)->R)(i:ι)(c:R)(Y:∀i y,0<=w i y)(X:∀i,∑y,w i y=1)(W:∀z:∀j:{j:ι//j≠i},α j,∑y,w i y*F ((js i α).symm (y,z))<=c):(∑x:∀i,α i,Au w x*F x)<=c:=by
 let v:(∀j:{j:ι//j≠i},α j)->R:=fun z=>∏j:{j:ι//j≠i},w j (z j)
 have V:∀z,0<=v z:=fun z=>
  uM (fun (j:{j:ι//j≠i}) _=>Y j (z j))
 have U:∑z,v z=1:=Fo (fun j:{j:ι//j≠i}=>w j) (fun j=>X j)
 have T:(∑x:∀i,α i,Au w x*F x)=∑z,∑y,v z*w i y*F ((js i α).symm (y,z)):=by
  rw[←(js i α).symm.sum_comp (fun x=>Au w x*F x),Fintype.sum_prod_type,zE];apply uH rfl;intro z _;apply uH rfl;intro y _;rw[V2 w i]
  have S:(∏j:{j:ι//j≠i},w j ((js i α).symm (y,z) j))=v z:=by
   apply uK rfl;intro j _;simp[jE,j.property]
  rw[S];simp[jE,uv]
 rw[T];exact W3 v (w i) (fun z y=>F ((js i α).symm (y,z))) c V U W
lemma JI{α:Type*}(S:ze α)(w F:α->R){t:R}(W:0<t)(X:∀x∈S,0<=w x)(V:∀x∈S,0<=F x):(∑x∈S with t<=F x,w x)<=(∑x∈S,w x*F x)/t:=by
 apply (uh W).mpr;rw[sum_mul]
 calc
  _<=∑x∈S with t<=F x,w x*F x:=by
   apply uI;intro x Y;exact ua (zH.mp Y).2 (X x (zH.mp Y).1)
  _<=_:=uJ (zV _ _) (fun x Y _=>ue (X x Y) (V x Y))
lemma Gp{α ι:Type*}(S:ze α)(ii9:ze ι)(w:α->R)(U:∀x∈S,0<=w x)(E:ι->α->Prop)[DecidableRel E]:(∑x∈S,w x*(if ∃i∈ii9,E i x then 1 else 0))<=∑i∈ii9,∑x∈S,w x*(if E i x then 1 else 0):=by
 rw[zE];apply uI;intro x T
 have Y (i:ι):0<=w x*(if E i x then 1 else 0):=by
  split_ifs<;> simp_all
 by_cases X:∃i∈ii9,E i x
 · obtain⟨i,W,V⟩:=X
   rw[zn ⟨i,W,V⟩,zk]
   calc
    _=w x*(if E i x then 1 else 0):=by rw[zn V,zk]
    _<=_:=xb (fun j _=>Y j) W
 · rw[zp X,zl]
   exact uN (fun i _=>Y i)
lemma WV{ι α:Type*}[zd ι][zj ι][zd α][zj α](w:ι->α->R)(i j:ι)(X:i≠j)(a:R)(W:∀i y,0<=w i y)(V:∀i,∑y,w i y=1)(U:∀y,w i y<=a):(∑x:ι->α,Au w x*(if x i=x j then 1 else 0))<=a:=by
 apply JH w (fun x=>if x i=x j then 1 else 0) i a W V;intro z;have Y:j≠i:=Ne.symm X;simpa[jE,Y] using U (z ⟨j,Y⟩)
lemma JG{α:Type*}[zd α][zj α](n:N)(w:α->R){a:R}(V:0<=a)(W:∀y,0<=w y)(U:∑y,w y=1)(T:∀y,w y<=a):(∑x:Fin n->α,Au (fun _=>w) x*(if ∃i j:Fin n,i≠j∧x i=x j then 1 else 0))<=(n:R)^2*a:=by
 let ii9:ze (Fin n ×Fin n):=univ.filter (fun ij=>ij.1≠ij.2)
 have S (x:Fin n->α):(∃i j:Fin n,i≠j∧x i=x j)↔∃ij∈ii9,x ij.1=x ij.2:=by
  constructor
  · rintro ⟨i,j,Y,X⟩
    exact⟨(i,j),by simp[ii9,Y],X⟩
  · rintro ⟨⟨i,j⟩,Y,X⟩
    exact⟨i,j,(zH.mp Y).2,X⟩
 simp_rw[S]
 calc
  _<=∑ij∈ii9,∑x:Fin n->α,Au (fun _=>w) x*(if x ij.1=x ij.2 then 1 else 0):=Gp univ ii9 (Au (fun _=>w)) (fun x _=>Et (fun _=>W) x) _
  _<=∑_ij∈ii9,a:=by
   apply uI;intro ij Y;exact WV (fun _=>w) ij.1 ij.2 (zH.mp Y).2 a (fun _=>W) (fun _=>U) T
  _<=∑_ij:Fin n ×Fin n,a:=uJ (zV _ _) (fun _ _ _=>V)
  _=_:=by simp[pow_two]
lemma PN{P:D}{m:N}{v:R}(W:0< m)(V:0<v)(Y:∀p∈P,p.Prime)(U:∀p∈P,v<=Z (p:R))(T:∀p∈P,p∣m):(P.card:R)<=Z (m:R)/v:=by
 have S:0<∏p∈P,p:=uO (fun p X=>(Y p X).pos);have O:(∏p∈P,p)<=m:=wx W ((IE Y m).mpr T);apply (uh V).mpr
 calc
  (P.card:R)*v=∑_p∈P,v:=by simp
  _<=∑p∈P,Z (p:R):=uI U
  _=Z ((∏p∈P,p:N):R):=by
   rw[wm,Real.log_prod];intro p X;exact_mod_cast (Y p X).ne_zero
  _<=Z (m:R):=uX (by exact_mod_cast S)
   (by exact_mod_cast O)
lemma PM{P:D}{m:N}{v:R}(X:0< m)(W:0<v)(V:∀p∈P,p.Prime)(U:∀p∈P,v<=Z (p:R)):((P.filter (fun p=>p∣m)).card:R)<=Z (m:R)/v:=by
 apply PN X W
 · intro p Y
   exact V p (zH.mp Y).1
 · intro p Y
   exact U p (zH.mp Y).1
 · intro p Y
   exact (zH.mp Y).2
lemma WM(S ii9:D)(w:N->R)(X:∀p∈S,0<=w p)(F:N->N->Prop)[DecidableRel F]:(∑p∈S.filter (fun p=>∃d∈ii9,F d p),w p)<=∑d∈ii9,∑p∈S.filter (F d),w p:=by
 simp only[uR];rw[zE];apply uI;intro p W
 have Y (d:N):0<=if F d p then w p else 0:=by
  split_ifs
  · exact X p W
  · exact zo
 split_ifs with h
 · obtain⟨d,V,U⟩:=h
   calc
    w p=if F d p then w p else 0:=by rw[zn U]
    _<=∑d∈ii9,if F d p then w p else 0:=xb (fun d _=>Y d) V
 · exact uN (fun d _=>Y d)
def CL(T:D):R:=∏p∈T,1/((p:R)-1)
lemma NL{P T:D}(X:∀p∈P,p.Prime)(V:T⊆P):Ak P T=Ak P ∅*CL T:=by
 have U:P.filter (fun p=>p∈T)=T:=by
  ext p;simp only[zH];exact and_iff_right_of_imp (fun Y=>V Y)
 have S:(∏p∈P,if p∈T then 1/((p:R)-1) else 1)=CL T:=by
  rw[prod_ite];simp only[U,prod_const_one,zk,CL]
 rw[←S];unfold Ak;simp only[Finset.notMem_empty,xh];rw[←zX];apply uK rfl;intro p Y;have O:(p:R)≠0:=mod_cast (X p Y).ne_zero
 have M:(p:R)-1≠0:=by
  have h:=(X p Y).one_lt;exact sub_ne_zero.mpr (by exact_mod_cast Nat.ne_of_gt h)
 by_cases W:p∈T
 · simp only[zn W]
   field_simp
 · simp only[zp W,zk]
lemma NU{P T:D}{n:N}(X:∀p∈P,p.Prime)(W:T⊆P)(V:T.card=n)(I:R):Ab P I T=(Ak P ∅*I ^n/AJ P I)*CL T:=by
 rw[Ab,NL X W,V];ring
open MeasureTheory
def Br(d x y:R):R:=(yJ x (x+d)).indicator (fun _=>1/d) y
lemma Nj{d:R}(Y:0<=d)(x y:R):0<=Br d x y:=by
 unfold Br;exact Set.indicator_nonneg (fun _ _=>by positivity) y
lemma Ni(d x z y:R):Br d x y*Br d z y=(yJ x (x+d)∩yJ z (z+d)).indicator (fun _=>(1/d:R)*(1/d)) y:=by
 exact (Set.inter_indicator_mul _ _ _).symm
lemma Io(d x z:R):zz (fun y=>Br d x y*Br d z y):=by
 simp_rw[Ni,Set.Icc_inter_Icc];apply (integrable_indicator_iff uF).mpr;exact xC (by simp[Real.volume_Icc])
lemma aT(d x z:R):min (x+d) (z+d)-max x z=d - |x-z|:=by
 rcases le_total x z with Y | X
 · rw[min_eq_left (show x+d<=z+d by linarith),max_eq_right Y,abs_of_nonpos (sub_nonpos.mpr Y)]
   ring
 · rw[min_eq_right (show z+d<=x+d by linarith),xJ X,xF (yD.mpr X)]
   ring
lemma Nh(d x z:R):(∫y,Br d x y*Br d z y)=max (d - |x-z|) 0/d^2:=by
 simp_rw[Ni];rw[integral_indicator_const _ (uF.inter uF),Set.Icc_inter_Icc,Real.volume_real_Icc];change max (min (x+d) (z+d)-max x z) 0*(1/d*(1/d))=_;rw[aT];ring
def Bb{ι:Type*}(atom:ι->R)(d:R):zS:=⋃ i,yJ (atom i) (atom i+d)
lemma J7{ι:Type*}[zd ι](atom:ι->R)(d:R):zC (Bb atom d):=isCompact_iUnion (fun _=>xU)
def AB{α:Type*}[zj α]{P:ze α}{n:N}(x:Fin n->P):ze α:=univ.image (fun i=>(x i).val)
lemma IM{α:Type*}[zj α]{P:ze α}{n:N}(x:Fin n->P):AB x⊆P:=by
 intro p Y;obtain⟨i,_,rfl⟩:=yq.mp Y;exact (x i).property
lemma HK{α:Type*}[zj α]{P:ze α}{n:N}(x:Fin n->P)(Y:yM x):(AB x).card=n:=by
 rw[AB,yc]
 · exact card_fin n
 · intro i j X
   exact Y (y2 X)
lemma KB{α:Type*}[zj α]{P:ze α}{n:N}(x:Fin n->P)(Y:yM x)(w:α->R):(∏p∈AB x,w p)=∏i,w (x i).val:=by
 rw[AB,prod_image];intro i _ j _ X;exact Y (y2 X)
def iO{α:Type*}[zj α]{P T:ze α}{n:N}(W:T⊆P)(V:T.card=n):{x:Fin n->P//yM x∧AB x=T} ≃ (Fin n ↪ T):=by
 have U (e:Fin n ↪ T):jP e:=((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,by simp[V]⟩).2
 refine
  {toFun:=fun x=>
    {toFun:=fun i=>⟨(x.val i).val,?_⟩
     inj':=?_}
   invFun:=fun e=>⟨fun i=>⟨(e i).val,W (e i).property⟩,?_,?_⟩
   left_inv:=?_
   right_inv:=?_}
 · have O:(x.val i).val∈AB x.val:=yq.mpr ⟨i,zq i,rfl⟩
   exact (zy (fun S:ze α=>(x.val i).val∈S) x.property.2).mp O
 · intro i j Y
   apply x.property.1;apply y2;exact zy (fun z:T=>z.val) Y
 · intro i j Y
   apply e.injective;apply y2;exact zy (fun z:P=>z.val) Y
 · ext p
   constructor
   · intro X
     obtain⟨i,_,rfl⟩:=yq.mp X;exact (e i).property
   · intro X
     obtain⟨i,M⟩:=U e ⟨p,X⟩;exact yq.mpr ⟨i,zq i,zy Subtype.val M⟩
 · intro x
   apply y2;funext i;rfl
 · intro e
   apply Function.Embedding.ext;intro i;rfl
lemma La{α:Type*}[zj α]{P T:ze α}{n:N}(X:T⊆P)(Y:T.card=n):(univ.filter (fun x:Fin n->P=>yM x∧AB x=T)).card=n.factorial:=by
 have h:=Fintype.card_congr (iO X Y);simpa only[Fintype.card_subtype,Fintype.card_embedding_eq,Fintype.card_coe,wd,Y,Nat.descFactorial_self] using h
lemma gY{α:Type*}[zj α](P:ze α)(n:N)(G:ze α->R):(∑x∈univ.filter (yM:(Fin n->P)->Prop),G (AB x))=(n.factorial:R)*∑T∈P.powerset.filter (fun T=>T.card=n),G T:=by
 let S:=univ.filter (yM:(Fin n->P)->Prop);let q9:=P.powerset.filter (fun T=>T.card=n)
 have X:∀x∈S,AB x∈q9:=by
  intro x W;exact zH.mpr ⟨ym.mpr (IM x),HK x (zH.mp W).2⟩
 change (∑x∈S,G (AB x))=(n.factorial:R)*∑T∈q9,G T
 calc
  _=∑T∈q9,∑x∈S.filter (fun x=>AB x=T),G T:=(sum_fiberwise_of_maps_to' X G).symm
  _=∑T∈q9,(n.factorial:R)*G T:=by
   apply uH rfl;intro T Y
   have V:S.filter (fun x=>AB x=T)=univ.filter (fun x:Fin n->P=>yM x∧AB x=T):=by
    ext x;simp[S]
   have U:(S.filter (fun x=>AB x=T)).card=n.factorial:=by
    rw[V];exact La (ym.mp (zH.mp Y).1) (zH.mp Y).2
   simp only[zL,U,uy]
  _=_:=(uQ _ _ _).symm
lemma KH{α:Type*}[zj α](P:ze α)(n:N)(w:α->R)(F:ze α->R):(∑x∈univ.filter (yM:(Fin n->P)->Prop),(∏i,w (x i).val)*F (AB x))=(n.factorial:R)*∑T∈P.powerset.filter (fun T=>T.card=n),(∏p∈T,w p)*F T:=by
 calc
  _=∑x∈univ.filter (yM:(Fin n->P)->Prop),(∏p∈AB x,w p)*F (AB x):=by
   apply uH rfl;intro x Y;rw[KB x (zH.mp Y).2]
  _=_:=gY P n (fun T=>(∏p∈T,w p)*F T)
def Al{ι:Type*}[zd ι](P:ι->D):D:=univ.biUnion P
def ET{ι:Type*}[zd ι][zj ι](P:ι->D):ze (ι->D):=wt (fun j=>(P j).powerset)
lemma Nr{ι:Type*}[zd ι][zj ι]{P:ι->D}{U:ι->D}:U∈ET P↔∀j,U j⊆P j:=by
 simp[ET]
lemma Hs{ι:Type*}[zd ι](P:ι->D){T:D}(W:T⊆Al P):univ.biUnion (fun j=>T∩P j)=T:=by
 ext p;constructor
 · intro Y
   obtain⟨j,_,X⟩:=yp.mp Y;exact (yo.mp X).1
 · intro Y
   obtain⟨j,X,V⟩:=yp.mp (W Y);exact yp.mpr ⟨j,X,yo.mpr ⟨Y,V⟩⟩
lemma cQ{ι:Type*}[zd ι]{P U:ι->D}(Y:∀j,U j⊆P j):univ.biUnion U⊆Al P:=by
 intro p X;obtain⟨j,W,V⟩:=yp.mp X;exact yp.mpr ⟨j,W,Y j V⟩
lemma NB{ι:Type*}[zd ι]{P U:ι->D}(V:zt (fun i j=>zm (P i) (P j)))(X:∀j,U j⊆P j)(j:ι):univ.biUnion U∩P j=U j:=by
 ext p;constructor
 · intro Y
   obtain⟨T,S⟩:=yo.mp Y;obtain⟨i,_,W⟩:=yp.mp T
   have M:i=j:=by
    by_contra O;exact disjoint_left.mp (V O) (X i W) S
   subst i;exact W
 · intro Y
   exact yo.mpr ⟨yp.mpr ⟨j,zq j,Y⟩,X j Y⟩
lemma g6{ι:Type*}[zd ι][zj ι](P:ι->D)(X:zt (fun i j=>zm (P i) (P j)))(F:(ι->D)->R):(∑T∈(Al P).powerset,F (fun j=>T∩P j))=∑U∈ET P,F U:=by
 apply sum_bij (fun T _=>fun j=>T∩P j)
 · intro T _
   exact Nr.mpr (fun _=>inter_subset_right)
 · intro S W T V O
   have M:=zy (fun U:ι->D=>univ.biUnion U) O;simpa only[Hs P (ym.mp W),Hs P (ym.mp V)] using M
 · intro U L
   have Y:=Nr.mp L;refine⟨univ.biUnion U,ym.mpr (cQ Y),?_⟩;funext j;exact NB X Y j
 · intro T _
   rfl
lemma dO{ι:Type*}[zd ι](P:ι->D)(Y:zt (fun i j=>zm (P i) (P j)))(T:D):Ak (Al P) T=∏j,Ak (P j) (T∩P j):=by
 unfold Ak Al;rw[prod_biUnion (fun i _ j _ X=>Y X)];apply uK rfl;intro j _;apply uK rfl;intro p W;simp[W]
lemma er{ι:Type*}[zd ι](P:ι->D)(X:zt (fun i j=>zm (P i) (P j)))(I:R):AJ (Al P) I=∏j,AJ (P j) I:=by
 exact prod_biUnion (fun i _ j _ W=>X W)
lemma GX{ι:Type*}[zd ι](P:ι->D)(Y:zt (fun i j=>zm (P i) (P j))){T:D}(X:T⊆Al P):T.card=∑j,(T∩P j).card:=by
 calc
  T.card=(univ.biUnion (fun j=>T∩P j)).card:=zy Finset.card (Hs P X).symm
  _=_:=card_biUnion (fun i _ j _ W=>
   Disjoint.mono inter_subset_right inter_subset_right (Y W))
lemma eL{ι:Type*}[zd ι](P:ι->D)(Y:zt (fun i j=>zm (P i) (P j))){T:D}(W:T⊆Al P)(I:R):Ab (Al P) I T=∏j,Ab (P j) I (T∩P j):=by
 simp only[Ab,xe,zX];rw[dO P Y,er P Y,GX P Y W,prod_pow_eq_pow_sum]
lemma IG{ι:Type*}[zd ι][zj ι](P:ι->D)(X:zt (fun i j=>zm (P i) (P j)))(I:R)(F:(ι->D)->R):(∑T∈(Al P).powerset,Ab (Al P) I T*F (fun j=>T∩P j))=∑U∈ET P,(∏j,Ab (P j) I (U j))*F U:=by
 calc
  _=∑T∈(Al P).powerset,(∏j,Ab (P j) I (T∩P j))*F (fun j=>T∩P j):=by
   apply uH rfl;intro T W;rw[eL P X (ym.mp W)]
  _=_:=g6 P X (fun U=>(∏j,Ab (P j) I (U j))*F U)
def Ag(T:D)(d:R):zS:=Bb (fun U:T.powerset=>∑p∈(U:D),Z (p:R)) d
lemma DN{T:D}{d y:R}:y∈Ag T d↔∃U:D,U⊆T∧y∈yJ (∑p∈U,Z (p:R)) ((∑p∈U,Z (p:R))+d):=by
 constructor
 · intro Y
   obtain⟨U,X⟩:=y5.mp Y;exact⟨U.val,ym.mp U.property,X⟩
 · rintro ⟨U,X,Y⟩
   exact y5.mpr ⟨⟨U,ym.mpr X⟩,Y⟩
lemma Gz(T:D)(d:R):zC (Ag T d):=J7 _ _
lemma Kt{S T:D}(Y:S⊆T)(d:R):Ag S d⊆Ag T d:=by
 intro y X;obtain⟨U,W,V⟩:=DN.mp X;exact DN.mpr ⟨U,W.trans Y,V⟩
lemma eb(d:R)(K:zS):zx (fun T:D=>zh.real (Ag T d∩K)):=by
 intro S T Y;exact vb (Set.inter_subset_inter (Kt Y d) Set.Subset.rfl) (vc jF (Gz T d).measure_ne_top)
def CV(n:N)(d:R):zS:=Bb (fun m:n.divisors=>Z (m:N)) d
lemma ef{T:D}(X:∀p∈T,p.Prime)(d:R):Ag T d⊆CV (∏p∈T,p) d:=by
 intro y V;obtain⟨U,W,S⟩:=DN.mp V;have P:(∏p∈T,p)≠0:=Finset.prod_ne_zero_iff.mpr (fun p Y=>(X p Y).ne_zero);have O:(∏p∈U,p)∈(∏p∈T,p).divisors:=y7.mpr ⟨xW U T (fun p=>p) W,P⟩
 have M:Z ((∏p∈U,p:N):R)=∑p∈U,Z (p:R):=by
  rw[wm];exact log_prod (fun p Y=>by exact_mod_cast (X p (W Y)).ne_zero)
 exact y5.mpr ⟨⟨∏p∈U,p,O⟩,by simpa only[M] using S⟩
lemma IB{a b c:R}(U:a<=b)(T:b<=c):Af a b∪Af b c=Af a c:=by
 ext p;simp only[yw,As];constructor
 · rintro (⟨X,W,Y⟩ | ⟨X,Y,V⟩)
   · exact⟨X,W,Y.trans T⟩
   · exact⟨X,U.trans_lt Y,V⟩
 · rintro ⟨X,W,V⟩
   rcases le_or_gt (Z (p:R)) b with Y | Y
   · exact wh ⟨X,W,Y⟩
   · exact wa ⟨X,Y,V⟩
lemma ft{P q9:D}(X:∀p∈P,p.Prime)(V:q9⊆P){I:R}(W:0< I)(F:D->Prop)[zs F](U:∀S T:D,S⊆T->F S->F T):(∑T∈q9.powerset.filter F,Ab q9 I T)<=∑T∈P.powerset.filter F,Ab P I T:=by
 rw[←HC X V W F];apply j1
 · intro T O
   obtain⟨M,L⟩:=zH.mp O;exact zH.mpr ⟨M,U _ _ z4 L⟩
 · intro T _ _
   exact (A8 X W T).le
def AS{ι:Type*}[zd ι](w:ι->N)(c:ι->ℤ):ℤ:=∑i,c i*(w i:ℤ)
def AT{ι:Type*}[zd ι](w:ι->N)(H:N):Prop:=∀c c':ι->ℤ,(∀i,|c i|<=(H:ℤ))->(∀i,|c' i|<=(H:ℤ))->AS w c=AS w c'->c=c'
def Bo(ι:Type*)[zd ι](H:N):ze (ι->ℤ):=by
 exact wt (fun _:ι=>Icc (-(H:ℤ)) (H:ℤ))
lemma Ew{ι:Type*}[zd ι]{H:N}{c:ι->ℤ}:c∈Bo ι H↔∀i,|c i|<=(H:ℤ):=by
 simp only[Bo,Fintype.mem_piFinset,mem_Icc,yE]
lemma HJ(ι:Type*)[zd ι](H:N):(Bo ι H).card=(2*H+1)^yO ι:=by
 have Y:(Icc (-(H:ℤ)) (H:ℤ)).card=2*H+1:=by
  rw[Int.card_Icc];omega
 simp[Bo,Fintype.card_piFinset,Y]
lemma gz{ι:Type*}[zd ι](w:ι->N)(c c':ι->ℤ):AS w (fun i=>c i-c' i)=AS w c-AS w c':=by
 simp only[AS,sub_mul,uS]
lemma OO{ι:Type*}[zd ι](w:ι->N)(c:ι->ℤ){H:N}(Y:∀i,|c i|<=(H:ℤ)):|AS w c|<=(H:ℤ)*((∑i,w i:N):ℤ):=by
 calc
  _<=∑i,|c i*(w i:ℤ)|:=Finset.abs_sum_le_sum_abs _ _
  _<=∑i,(H:ℤ)*(w i:ℤ):=by
   apply uI;intro i _;rw[abs_mul,xF (Int.natCast_nonneg _)];exact ub (Y i) (Int.natCast_nonneg _)
  _=_:=by rw[←uQ,wW]
def ER{ι:Type*}[zd ι](w:ι->N)(H:N):D:=((Bo ι (2*H)).image (fun c=>(AS w c).natAbs)).erase 0
lemma ck{ι:Type*}[zd ι](w:ι->N)(H:N):(ER w H).card<=(4*H+1)^yO ι:=by
 calc
  _<=((Bo ι (2*H)).image (fun c=>(AS w c).natAbs)).card:=card_erase_le
  _<=(Bo ι (2*H)).card:=card_image_le
  _=_:=by rw[HJ];congr 1;omega
lemma cj{ι:Type*}[zd ι](w:ι->N)(H:N){m:N}(Y:m∈ER w H):0< m∧m<=2*H*∑i,w i:=by
 obtain⟨W,Y⟩:=yy.mp Y;obtain⟨c,V,rfl⟩:=yq.mp Y;refine⟨ww W,?_⟩;have X:=OO w c (Ew.mp V);rw[←Int.natCast_natAbs] at X;exact_mod_cast X
lemma gA{ι:Type*}[zd ι](w:ι->N){H:N}{c c':ι->ℤ}(Y:∀i,|c i|<=(H:ℤ))(X:∀i,|c' i|<=(H:ℤ))(W:AS w c-AS w c'≠0):(AS w c-AS w c').natAbs∈ER w H:=by
 apply yy.mpr;refine⟨Int.natAbs_ne_zero.mpr W,?_⟩;refine yq.mpr ⟨fun i=>c i-c' i,Ew.mpr ?_,?_⟩
 · intro i
   calc
    |c i-c' i|<=|c i|+|c' i|:=abs_sub _ _
    _<=(H:ℤ)+H:=uj (Y i) (X i)
    _=_:=by push_cast;ring
 · rw[gz]
def Gm{ι:Type*}(w:ι->N)(p:N):ι ⊕ ι->N:=Sum.elim w (fun i=>p*w i)
lemma Oi{ι:Type*}[zd ι](w:ι->N)(p:N)(c:ι ⊕ ι->ℤ):AS (Gm w p) c=AS w (fun i=>c (.inl i))+(p:ℤ)*AS w (fun i=>c (.inr i)):=by
 simp only[AS,Fintype.sum_sum_type,Gm,Sum.elim_inl,Sum.elim_inr,yY,uQ];congr 1;apply uH rfl;intro i _;ring
lemma bS{ι:Type*}[zd ι](w:ι->N){H p:N}(V:AT w H)(S:p≠0)(P:¬AT (Gm w p) H):∃m∈ER w H,p∣m:=by
 by_contra O;apply P;intro c c' Y X U;let u:=AS w (fun i=>c (.inl i)) -AS w (fun i=>c' (.inl i));let v:=AS w (fun i=>c (.inr i)) -AS w (fun i=>c' (.inr i))
 have W:u+(p:ℤ)*v=0:=by
  rw[Oi,Oi] at U;dsimp[u,v]
  linear_combination U
 have T:u=0:=by
  by_contra M;have L:u.natAbs∈ER w H:=gA w (fun i=>Y (.inl i)) (fun i=>X (.inl i)) M;have K:(p:ℤ)∣u:=⟨-v,by linear_combination W⟩
  exact O ⟨u.natAbs,L,Int.natCast_dvd.mp K⟩
 have J:(p:ℤ)≠0:=mod_cast S
 have G:v=0:=by
  rw[T,zT] at W;exact (mul_eq_zero.mp W).resolve_left J
 have F:(fun i=>c (.inl i))=(fun i=>c' (.inl i)):=V _ _ (fun i=>Y (.inl i)) (fun i=>X (.inl i)) (sub_eq_zero.mp T);have E:(fun i=>c (.inr i))=(fun i=>c' (.inr i)):=V _ _ (fun i=>Y (.inr i)) (fun i=>X (.inr i)) (sub_eq_zero.mp G);funext j;cases j with
 | inl i=> exact congrFun F i
 | inr i=> exact congrFun E i
lemma WR(P d9:D)(w:N->R)(Bad:N->Prop)[zs Bad]{v jn:R}{T:N}(U:0<v)(S:0<=jn)(M:∀p∈P,p.Prime)(L:∀p∈P,v<=Z (p:R))(O:∀p∈P,0<=w p)(K:∀p∈P,w p<=jn)(V:∀m∈d9,0< m∧m<=T)(J:∀p∈P,Bad p->∃m∈d9,p∣m):(∑p∈P.filter Bad,w p)<=(jn/v)*(d9.card:R)*Z (T:R):=by
 calc
  _<=∑p∈P.filter (fun p=>∃m∈d9,p∣m),w p:=by
   apply uJ
   · intro p X
     exact zH.mpr ⟨(zH.mp X).1,J p (zH.mp X).1 (zH.mp X).2⟩
   · intro p X _
     exact O p (zH.mp X).1
  _<=∑m∈d9,∑p∈P.filter (fun p=>p∣m),w p:=WM P d9 w O (fun m p=>p∣m)
  _<=∑m∈d9,jn*(Z (m:R)/v):=by
   apply uI;intro m W
   calc
    _<=∑_p∈P.filter (fun p=>p∣m),jn:=uI (fun p X=>K p (zH.mp X).1)
    _=jn*((P.filter (fun p=>p∣m)).card:R):=by simp[uv]
    _<=_:=ua (PM (V m W).1 U M L) S
  _<=∑_m∈d9,jn*(Z (T:R)/v):=by
   apply uI;intro m W;apply ua _ S
   exact uc (uX (by exact_mod_cast (V m W).1)
     (by exact_mod_cast (V m W).2)) U.le
  _=_:=by simp;ring
def Am(I:R)(p:N):R:=Z (1+I/((p:R)-1))
lemma FU{I:R}{p:N}(V:1<=I)(K:I<=2)(U:p.Prime):1/(p:R)<=Am I p∧Am I p<=4/(p:R):=by
 have T:(2:R)<=p:=mod_cast U.two_le;have X:(0:R)<p:=by linarith
 have S:0<(p:R)-1:=by linarith
 have W:0<1+I/((p:R)-1):=by positivity
 have P:=one_sub_inv_le_log_of_pos W;have O:=uT W;unfold Am;constructor
 · apply ur _ P
   have M:0<(p:R)-1+I:=by linarith
   have L:1-(1+I/((p:R)-1))⁻¹=I/((p:R)-1+I):=by field_simp;ring
   rw[L];apply (ux X M).mpr;nlinarith[ue (yD.mpr V) (yD.mpr T)]
 · apply O.trans
   have J:I/((p:R)-1)<=4/(p:R):=by
    apply (ux S X).mpr;nlinarith
   linarith
def BT(I v u:R)(p:N):R:=Am I p/∑q∈Af v u,Am I q
lemma Hu{I v Y:R}(W:1<=I)(V:I<=2)(U:Z 2<=v)(T:0<Y)(S:Y<=1)(P:8*Ao<=Y*v):Y/4<=∑p∈Af v ((1+Y)*v),Am I p:=by
 apply (dl U T S P).trans;apply uI;intro p O;exact (FU W V (As.mp O).1).1
lemma dd{I v Y:R}(W:1<=I)(V:I<=2)(T:Z 2<=v)(S:0<Y)(P:Y<=1)(O:8*Ao<=Y*v):(∀p∈Af v ((1+Y)*v),0<=BT I v ((1+Y)*v) p)∧(∑p∈Af v ((1+Y)*v),BT I v ((1+Y)*v) p)=1:=by
 have M:=Hu W V T S P O;have U:0<∑p∈Af v ((1+Y)*v),Am I p:=(by positivity:0<Y/4).trans_le M
 constructor
 · intro p L
   exact un ((by positivity:0<=1/(p:R)).trans
    (FU W V (As.mp L).1).1) U.le
 · simp only[BT,←zD]
   exact div_self U.ne'
lemma dc{I v Y:R}{p:N}(V:1<=I)(U:I<=2)(S:Z 2<=v)(P:0<Y)(O:Y<=1)(M:8*Ao<=Y*v)(L:p∈Af v ((1+Y)*v)):BT I v ((1+Y)*v) p<=16*Q (-v)/Y:=by
 have T:=Hu V U S P O M;have K:0<∑p∈Af v ((1+Y)*v),Am I p:=(by positivity:0<Y/4).trans_le T
 have W:=As.mp L;have J:(0:R)<p:=mod_cast W.1.pos
 have H:1/(p:R)<=Q (-v):=by
  rw[zM,←zK];exact uf (u1 v) (((xx J).mp W.2.1).le)
 unfold BT
 calc
  _<=(4/(p:R))/(∑q∈Af v ((1+Y)*v),Am I q):=uc (FU V U W.1).2 K.le
  _<=(4/(p:R))/(Y/4):=ud (by positivity) (by positivity) T
  _<=(4*Q (-v))/(Y/4):=uc (by simpa only[z2] using ua H (by norm_num:(0:R)<=4))
    (by positivity)
  _=_:=by ring
lemma fe(d9:D){T:N}{v Y coeff K W s:R}(X:0<v)(V:0<Y)(U:0<=coeff)(S:(d9.card:R)<=Q W)(P:Z (T:R)<=K*v)(O:W-v<=-s):(coeff*Q (-v)/Y/v)*(d9.card:R)*Z (T:R)<=(coeff*K/Y)*Q (-s):=by
 have M:=xG T;have L:Z (T:R)/v<=K:=(ug X).mpr P
 have J:(d9.card:R)*Q (-v)<=Q (-s):=by
  calc
   _<=Q W*Q (-v):=ub S (u1 _).le
   _=Q (W-v):=by rw[←u4];rfl
   _<=_:=yk.mpr O
 calc
  _=(coeff/Y)*((d9.card:R)*Q (-v))*(Z (T:R)/v):=by ring
  _<=(coeff/Y)*Q (-s)*K:=us (ua J (un U V.le)) L (un M X.le) (by positivity)
  _=_:=by ring
abbrev A1(P:D):=↥P.powerset
def Av(P:D)(U:A1 P):N:=∏p∈(U:D),p
lemma IW(P:D):yO (A1 P)=2^P.card:=by
 simp[A1]
lemma T1(P:D)(U:A1 P):Av P U∣∏p∈P,p:=xW U.val P id (ym.mp U.property)
lemma GP(P:D):(∑U:A1 P,Av P U)=∏p∈P,(1+p):=by
 unfold Av;rw[xT P.powerset (fun U:D=>∏p∈U,p)];exact (prod_one_add P).symm
lemma gE{P:D}(Y:∀p∈P,p.Prime):Squarefree (∏p∈P,p):=by
 refine squarefree_prod_of_pairwise_isCoprime (fun p X q W V=>?_) (fun p X=>(Y p X).squarefree);change IsRelPrime p q;rw[←Nat.coprime_iff_isRelPrime];exact (wL (Y p X) (Y q W)).mpr V
lemma L3{P:D}(X:∀p∈P,p.Prime):yM (Av P):=by
 intro U V W;apply y2;have T:(Av P U).primeFactors=U.val:=Nat.primeFactors_prod (fun p Y=>X p (ym.mp U.property Y));have S:(Av P V).primeFactors=V.val:=Nat.primeFactors_prod (fun p Y=>X p (ym.mp V.property Y));rw[←T,←S,W]
lemma Nb{P:D}(W:∀p∈P,p.Prime):univ.image (Av P)=(∏p∈P,p).divisors:=by
 have Y:=gE W;ext d;constructor
 · intro X
   obtain⟨U,_,rfl⟩:=yq.mp X;exact y7.mpr ⟨T1 P U,Y.ne_zero⟩
 · intro X
   have V:=(y7.mp X).1
   have T:d.primeFactors⊆P:=by
    have h:=Nat.primeFactors_mono V Y.ne_zero;rwa [Nat.primeFactors_prod W] at h
   refine yq.mpr ⟨⟨d.primeFactors,ym.mpr T⟩,zq _,?_⟩;exact Nat.prod_primeFactors_of_squarefree (Y.squarefree_of_dvd V)
lemma aW(H:N):AT (Av ∅) H:=by
 intro c c' _hc _hc' W;funext U;have Y:U.val=∅:=subset_empty.mp (ym.mp U.property)
 have T (V:A1 ∅):V=U:=by
  apply y2;exact (subset_empty.mp (ym.mp V.property)).trans Y.symm
 have X (a:A1 ∅->ℤ):AS (Av ∅) a=a U:=by
  unfold AS;rw[sum_eq_single U]
  · simp[Av,Y]
  · intro V _ S
    exact y3 (S (T V))
  · intro h
    exact y3 (h (zq U))
 rwa [X,X] at W
def L0(P:D)(p:N):A1 P ⊕ A1 P->A1 (insert p P)
 | .inl U=>⟨U.val,ym.mpr ((ym.mp U.property).trans (subset_insert _ _))⟩
 | .inr U=>⟨insert p U.val,ym.mpr (insert_subset_insert p (ym.mp U.property))⟩
lemma TZ(P:D)(p:N)(J:p∉P):Function.Bijective (L0 P p):=by
 have O (U:A1 P):p∉U.val:=fun h=>J (ym.mp U.property h);constructor
 · intro X Y H
   have W:=zy Subtype.val H;cases X with
   | inl U=>
    cases Y with
    | inl V=> exact zy Sum.inl (y2 W)
    | inr V=>
     change U.val=insert p V.val at W;exact y3 (O U (W.symm ▸ zP p V.val))
   | inr U=>
    cases Y with
    | inl V=>
     change insert p U.val=V.val at W;exact y3 (O V (W ▸ zP p U.val))
    | inr V=>
     change insert p U.val=insert p V.val at W;have L:=zy (fun S:D=>S.erase p) W;simp only[erase_insert (O U),erase_insert (O V)] at L;exact zy Sum.inr (y2 L)
 · intro U
   by_cases K:p∈U.val
   · have M:U.val.erase p⊆P:=by
      intro q T;have h:=ym.mp U.property (yy.mp T).2;rcases mem_insert.mp h with h | h
      · exact y3 ((yy.mp T).1 h)
      · exact h
     refine⟨.inr ⟨U.val.erase p,ym.mpr M⟩,?_⟩;apply y2;exact insert_erase K
   · have M:U.val⊆P:=by
      intro q T;rcases mem_insert.mp (ym.mp U.property T) with h | h
      · exact y3 (K (h ▸ T))
      · exact h
     exact⟨.inl ⟨U.val,ym.mpr M⟩,y2 rfl⟩
def Jz(P:D)(p:N)(Y:p∉P):A1 P ⊕ A1 P ≃ A1 (insert p P):=Equiv.ofBijective (L0 P p) (TZ P p Y)
lemma T2(P:D)(p:N)(Y:p∉P)(U:A1 P ⊕ A1 P):Av (insert p P) (Jz P p Y U)=Gm (Av P) p U:=by
 cases U with
 | inl U=> rfl
 | inr U=>
  exact xd (fun h=>Y (ym.mp U.property h))
lemma KF{ι κ:Type*}[zd ι][zd κ](e:ι ≃ κ)(w:κ->N)(c:κ->ℤ):AS (fun i=>w (e i)) (fun i=>c (e i))=AS w c:=e.sum_comp (fun j=>c j*(w j:ℤ))
lemma aV{ι κ:Type*}[zd ι][zd κ](e:ι ≃ κ)(w:κ->N)(H:N):AT (fun i=>w (e i)) H↔AT w H:=by
 constructor
 · intro h c c' Y X W
   have V:=h (fun i=>c (e i)) (fun i=>c' (e i)) (fun i=>Y (e i)) (fun i=>X (e i)) (by
     rw[KF,KF];exact W)
   funext j;simpa only[jG] using congrFun V (e.symm j)
 · intro h c c' Y X W
   have U (a:ι->ℤ):AS w (fun j=>a (e.symm j))=AS (fun i=>w (e i)) a:=by
    symm;simpa only[Equiv.symm_apply_apply] using KF e w (fun j=>a (e.symm j))
   have V:=h (fun j=>c (e.symm j)) (fun j=>c' (e.symm j)) (fun j=>Y (e.symm j)) (fun j=>X (e.symm j)) (by
     rw[U,U];exact W)
   funext i;simpa only[Equiv.symm_apply_apply] using congrFun V (e i)
lemma aX(P:D)(p:N)(Y:p∉P)(H:N):AT (Av (insert p P)) H↔AT (Gm (Av P) p) H:=by
 have h:=aV (Jz P p Y) (Av (insert p P)) H
 have X:(fun U=>Av (insert p P) (Jz P p Y U))=Gm (Av P) p:=by
  funext U;exact T2 P p Y U
 rw[X] at h;exact h.symm
lemma bR(P:D){H p:N}(Y:AT (Av P) H)(X:p∉P)(W:p≠0)(V:¬AT (Av (insert p P)) H):∃m∈ER (Av P) H,p∣m:=by
 apply bS (Av P) Y W;exact fun h=>V ((aX P p X H).mpr h)
lemma cl(P:D)(H:N){m:N}(Y:m∈ER (Av P) H):0< m∧m<=2*H*∏p∈P,(1+p):=by
 simpa only[GP] using cj (Av P) H Y
lemma cm(P:D)(H:N):(ER (Av P) H).card<=(4*H+1)^(2^P.card):=by
 simpa only[IW] using ck (Av P) H
def Fn{ι:Type*}[zj ι](i:ι)(c:ι->ℤ):ι->ℤ:=fun j=>if j=i then -c j else c j
lemma Og{ι:Type*}[zj ι](i:ι):Function.Involutive (Fn i):=by
 intro c;funext j;by_cases h:j=i<;> simp[Fn,h]
lemma Oh{ι:Type*}[zd ι][zj ι](i:ι){H:N}{c:ι->ℤ}(Y:c∈Bo ι H):Fn i c∈Bo ι H:=by
 apply Ew.mpr;intro j;have X:=Ew.mp Y j;by_cases h:j=i<;> simpa [Fn,h] using X
lemma gy{ι:Type*}[zd ι][zj ι](H:N)(i:ι)(F:(ι->ℤ)->R):(∑c∈Bo ι H,F (Fn i c))=∑c∈Bo ι H,F c:=sum_nbij' (Fn i) (Fn i) (fun _ Y=>Oh i Y) (fun _ Y=>Oh i Y) (fun c _=>Og i c) (fun c _=>Og i c) (fun _ _=>rfl)
lemma gv{ι:Type*}[zd ι](H:N){i j:ι}(Y:i≠j):(∑c∈Bo ι H,(c i:R)*(c j:R))=0:=by
 have h:=gy H i (fun c=>(c i:R)*(c j:R));simp[Fn,Y.symm] at h;linarith
lemma gw{ι:Type*}[zd ι](H:N)(t:ι->R):(∑c∈Bo ι H,(∑i,(c i:R)*t i)^2)=∑i,(∑c∈Bo ι H,(c i:R)^2)*t i^2:=by
 calc
  _=∑c∈Bo ι H,∑i,∑j,((c i:R)*(c j:R))*(t i*t j):=by
   apply uH rfl;intro c _;rw[sq,sum_mul_sum];apply uH rfl;intro i _;apply uH rfl;intro j _;ring
  _=∑i,∑j,(∑c∈Bo ι H,(c i:R)*(c j:R))*(t i*t j):=by
   rw[zE];apply uH rfl;intro i _;rw[zE];simp only[sum_mul]
  _=_:=by
   apply uH rfl;intro i _;rw[sum_eq_single i]
   · simp only[sq]
   · intro j _ Y
     rw[gv H Y.symm,xg]
   · simp
lemma gs{ι:Type*}[zd ι](H:N)(i:ι):(∑c∈Bo ι H,(c i:R)^2)<=(((2*H+1)^yO ι:N):R)*(H:R)^2:=by
 calc
  _<=∑_c∈Bo ι H,(H:R)^2:=by
   apply uI;intro c Y
   have X:|(c i:R)|<=(H:R):=by
    exact_mod_cast Ew.mp Y i
   simpa only[sq_abs] using (sq_le_sq₀ (abs_nonneg (c i:R)) (yK H)).mpr X
  _=_:=by rw[zL,uy,HJ]
lemma gx{ι:Type*}[zd ι](H:N)(t:ι->R):(∑c∈Bo ι H,(∑i,(c i:R)*t i)^2)/(((2*H+1)^yO ι:N):R)<=(H:R)^2*∑i,t i^2:=by
 have Y:(0:R)<((2*H+1)^yO ι:N):=by positivity
 apply (ug Y).mpr;rw[gw]
 calc
  _<=∑i,((((2*H+1)^yO ι:N):R)*(H:R)^2)*t i^2:=uI (fun i _=>ub (gs H i) (uk _))
  _=_:=by rw[←uQ];ring
lemma gu{ι:Type*}[zd ι](H:N)(t:ι->R):1-2*yS^2*(H:R)^2*(∑i,t i^2)<=(∑c∈Bo ι H,cos (2*yS*∑i,(c i:R)*t i))/(((2*H+1)^yO ι:N):R):=by
 let M:R:=((2*H+1)^yO ι:N);have Y:0<M:=by dsimp[M];positivity
 have X:(∑c∈Bo ι H,(1-2*yS^2*(∑i,(c i:R)*t i)^2))<=∑c∈Bo ι H,cos (2*yS*∑i,(c i:R)*t i):=by
  apply uI;intro c _;have h:=one_sub_sq_div_two_le_cos (x:=2*yS*∑i,(c i:R)*t i);nlinarith only[h]
 have W:(∑c∈Bo ι H,(1-2*yS^2*(∑i,(c i:R)*t i)^2))=M-2*yS^2*∑c∈Bo ι H,(∑i,(c i:R)*t i)^2:=by
  rw[uS,←uQ];simp only[zL,uy,zk,HJ,M]
 rw[W] at X;have V:=gx H t;have U:=ua V (show 0<=2*yS^2 by positivity)
 have T:=uc X Y.le
 have S:(M-2*yS^2*∑c∈Bo ι H,(∑i,(c i:R)*t i)^2)/M=1-2*yS^2*((∑c∈Bo ι H,(∑i,(c i:R)*t i)^2)/M):=by
  rw[sub_div,div_self Y.ne'];ring
 rw[S] at T;change _<=_/M;change 2*yS^2*(_/M)<=_ at U;linarith
end V859
end
section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace V859
def Ea{ι:Type*}[zd ι](w:ι->N)(H:N):ze ℤ:=(Bo ι H).image (AS w)
lemma jk{ι:Type*}[zd ι](w:ι->N)(H:N):0∈Ea w H:=by
 apply yq.mpr;refine⟨fun _=>0,Ew.mpr (fun _=>by simp),?_⟩
 simp[AS]
lemma N7{ι:Type*}[zd ι](w:ι->N){H:N}(Y:AT w H):(Ea w H).card=(2*H+1)^yO ι:=by
 rw[Ea,card_image_of_injOn]
 · exact HJ ι H
 · intro c X c' W V
   exact Y c c' (Ew.mp X) (Ew.mp W) V
def Fi(S:ze ℤ):C(zi (1:R),ℂ):=∑n∈S,fourier n
lemma aC(S:ze ℤ):(∫x:zi (1:R),‖Fi S x‖^2 ∂ wk)=(S.card:R):=by
 have X:=(orthonormal_fourier (T:=(1:R))).inner_sum (fun _:ℤ=>(1:ℂ)) (fun _:ℤ=>(1:ℂ)) S
 have W:ContinuousMap.toLp 2 wk ℂ (Fi S)=∑n∈S,fourierLp (T:=(1:R)) 2 n:=by
  simp only[Fi,map_sum,fourierLp]
 have Y:(∫x:zi (1:R),Fi S x*conj (Fi S x) ∂ wk)=(S.card:ℂ):=by
  rw[←ContinuousMap.inner_toLp,W];simpa only[one_smul,map_one,zk,zL,uy,zk] using X
 simp only[Complex.mul_conj',←Complex.ofReal_pow] at Y;exact_mod_cast Y
def C1(S:ze ℤ)(x:zi (1:R)):ℂ:=Fi S x/(S.card:ℂ)
lemma az{S:ze ℤ}(Y:S.Nonempty):(∫x:zi (1:R),‖C1 S x‖^2 ∂ wk)=1/(S.card:R):=by
 have X:(S.card:R)≠0:=mod_cast card_ne_zero.mpr Y;simp only[C1,norm_div,Complex.norm_natCast,div_pow];rw[integral_div,aC];field_simp
lemma fB{ι:Type*}[zd ι](w:ι->N){H:N}(Y:AT w H)(x:zi (1:R)):C1 (Ea w H) x=(∑c∈Bo ι H,fourier (AS w c) x)/((2*H+1)^yO ι:N):=by
 unfold C1;rw[N7 w Y];congr 1;simp only[Fi,ContinuousMap.sum_apply,Ea];apply xk;intro c X c' W V;exact Y c c' (Ew.mp X) (Ew.mp W) V
def Aw{ι:Type*}[zd ι](w:ι->N)(x:zi (1:R)):R:=∑i,‖w i • x‖^2
lemma Jx{ι:Type*}[zd ι](w:ι->N)(x:zi (1:R)):0<=Aw w x:=uN (fun _ _=>uk _)
lemma Ok{ι:Type*}[zd ι](w:ι->N)(c:ι->ℤ)(a:R):(fourier (AS w c) (a:zi (1:R))).re=Real.cos (2*yS*∑i,(c i:R)*(a*(w i:R)-(round (a*(w i:R)):ℤ))):=by
 have Y:2*yS*(AS w c:R)*a=(2*yS*∑i,(c i:R)*(a*(w i:R)-(round (a*(w i:R)):ℤ)))+((∑i,c i*round (a*(w i:R)):ℤ):R)*(2*yS):=by
  simp only[AS,Int.cast_sum,Int.cast_mul,Int.cast_natCast];simp only[uQ,sum_mul,←uP];apply uH rfl;intro i _;ring
 rw[fourier_coe_apply];simp only[Complex.ofReal_one]
 have X:(2*(yS:ℂ)*Complex.I*(AS w c:ℂ)*a/1)=((2*yS*(AS w c:R)*a:R):ℂ)*Complex.I:=by
  push_cast;ring
 rw[X,Complex.exp_ofReal_mul_I_re,Y,Real.cos_add_int_mul_two_pi]
lemma fC{ι:Type*}[zd ι](w:ι->N){H:N}(Y:AT w H)(x:zi (1:R)):1-2*yS^2*(H:R)^2*Aw w x<=(C1 (Ea w H) x).re:=by
 induction x using QuotientAddGroup.induction_on with
 | H a=>
  rw[fB w Y,Complex.div_natCast_re];simp only[Complex.re_sum,Ok]
  have X:Aw w (a:zi (1:R))=∑i,(a*(w i:R)-(round (a*(w i:R)):ℤ))^2:=by
   unfold Aw;apply uH rfl;intro i _;rw[←QuotientAddGroup.mk_nsmul,uy];simp only[uv (w i:R) a,jH,sq_abs]
  rw[X];exact gu H _
lemma P6(S:ze ℤ):Continuous (C1 S):=(Fi S).continuous.div_const _
lemma aB(S:ze ℤ):zz (fun x:zi (1:R)=>‖C1 S x‖^2) wk:=((P6 S).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma aA{S:ze ℤ}(W:S.Nonempty){r:R}(Y:0< r):wk.real {x:zi (1:R) | r<=‖C1 S x‖}<=1/(r^2*S.card):=by
 have X:=mul_meas_ge_le_integral_of_nonneg (yX (fun x:zi (1:R)=>
   uk ‖C1 S x‖))
  (aB S) (r^2)
 have V:{x:zi (1:R) | r^2<=‖C1 S x‖^2}={x:zi (1:R) | r<=‖C1 S x‖}:=by
  ext x;exact sq_le_sq₀ Y.le (norm_nonneg _)
 rw[az W,V] at X
 calc
  _<=(1/(S.card:R))/r^2:=by
   apply (uh (sq_pos_of_pos Y)).mpr;simpa only[uv] using X
  _=_:=by ring
lemma fy{ι:Type*}[zd ι](w:ι->N){H:N}(Y:AT w H){r e:R}(X:0< r)(U:r<=1-2*yS^2*(H:R)^2*e):wk.real {x:zi (1:R) | Aw w x<=e}<=1/(r^2*(2*(H:R)+1)^yO ι):=by
 have W:{x:zi (1:R) | Aw w x<=e}⊆{x:zi (1:R) | r<=‖C1 (Ea w H) x‖}:=by
  intro x V;have T:=ua V (show 0<=2*yS^2*(H:R)^2 by positivity)
  have S:=fC w Y x;have P:=Complex.re_le_norm (C1 (Ea w H) x);change r<=‖C1 (Ea w H) x‖;linarith
 calc
  _<=wk.real {x:zi (1:R) | r<=‖C1 (Ea w H) x‖}:=vb W
  _<=1/(r^2*(Ea w H).card):=aA ⟨0,jk w H⟩ X
  _=_:=by rw[N7 w Y];norm_cast
lemma TR{ι:Type*}[zd ι](w:ι->N)(x y:zi (1:R)):Aw w y<=2*Aw w x+2*((∑i,w i:N):R)^2*dist x y^2:=by
 have Y (i:ι):‖w i • y‖^2<=2*‖w i • x‖^2+2*(w i:R)^2*dist x y^2:=by
  have X:‖w i • y‖<=‖w i • x‖+(w i:R)*dist x y:=by
   calc
    _=‖w i • x+w i • (y-x)‖:=by congr 1;simp[nsmul_sub]
    _<=‖w i • x‖+‖w i • (y-x)‖:=norm_add_le _ _
    _<=‖w i • x‖+(w i:R)*dist x y:=by
     rw[dist_eq_norm,norm_sub_rev];exact uj zo norm_nsmul_le
  have W:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr X
  nlinarith only[W,uk (‖w i • x‖ - (w i:R)*dist x y)]
 have V:(∑i,(w i:R)^2)<=((∑i,w i:N):R)^2:=by
  simpa only[wW] using sum_sq_le_sq_sum_of_nonneg (s:=univ) (fun i _=>yK (w i))
 calc
  _<=∑i,(2*‖w i • x‖^2+2*(w i:R)^2*dist x y^2):=uI (fun i _=>Y i)
  _=2*Aw w x+2*(∑i,(w i:R)^2)*dist x y^2:=by
   rw[uP];simp only[Aw,←uQ,←sum_mul]
  _<=_:=by gcongr
def Jy{ι:Type*}[zd ι](w:ι->N)(e d:R):Set (zi (1:R)):={y | ∃x,Aw w x<=e∧dist x y<=d}
lemma fA{ι:Type*}[zd ι](w:ι->N){H:N}(Y:AT w H){r e d:R}(X:0< r)(W:0<=d)(V:r<=1-2*yS^2*(H:R)^2*(2*e+2*((∑i,w i:N):R)^2*d^2)):wk.real (Jy w e d)<=1/(r^2*(2*(H:R)+1)^yO ι):=by
 have U:Jy w e d⊆{y | Aw w y<=2*e+2*((∑i,w i:N):R)^2*d^2}:=by
  rintro y ⟨x,S,T⟩;have P:=(sq_le_sq₀ dist_nonneg W).mpr T;exact (TR w x y).trans (by gcongr)
 exact (vb U).trans (fy w Y X V)
lemma fz{ι:Type*}[zd ι](w:ι->N){H:N}(W:AT w H){Y:R}(X:0<Y)(V:32*(H:R)<=Y)(U:0<∑i,w i):wk.real (Jy w ((1/Y)^2) (1/(Y*∑i,(w i:R))))<=16/(9*(2*(H:R)+1)^yO ι):=by
 have O:(0:R)<∑i,(w i:R):=mod_cast U
 have T:2*(1/Y)^2+2*((∑i,w i:N):R)^2*(1/(Y*∑i,(w i:R)))^2=4/Y^2:=by
  rw[wW];field_simp;ring
 have S:yS^2<=16:=by nlinarith[Real.pi_lt_four,Real.pi_pos]
 have M:(32*(H:R))^2<=Y^2:=(sq_le_sq₀ (by positivity) X.le).mpr V
 have L:2*yS^2*(H:R)^2*(4/Y^2)<=1/4:=by
  rw[←ut,ug (sq_pos_of_pos X)];have K:=ub S (uk (H:R));nlinarith
 have P:(3:R)/4<=1-2*yS^2*(H:R)^2*(2*(1/Y)^2+2*((∑i,w i:N):R)^2*(1/(Y*∑i,(w i:R)))^2):=by rw[T];linarith
 have h:=fA w W (by norm_num:(0:R)<3/4)
  (by positivity:0<=1/(Y*∑i,(w i:R))) P
 convert h using 1;ring
end V859
end
section
namespace V859
open Finset MeasureTheory Metric
def Fv(F:Set (zi (1:R)))(d:R):Set (zi (1:R)):={y | ∃x∈F,dist x y<=d}
lemma iU:(wk:zY (zi (1:R)))=zh:=by
 simpa only[jS,one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T:=(1:R))).symm
lemma OA(x:zi (1:R)){r:R}(Y:0<=r):wk.real (ball x r)=min 1 (2*r):=by
 rw[iU,measureReal_def,←measure_congr (AddCircle.closedBall_ae_eq_ball (x:=x) (ε:=r)),AddCircle.volume_closedBall,wA];exact le_min (by norm_num) (by positivity)
lemma PZ{α:Type*}(S:ze α)(x:α->zi (1:R)){r:R}(Y:0<=r)(T:r<=1/2)(X:∀i∈S,∀j∈S,i≠j->2*r<=dist (x i) (x j)):wk.real (⋃ i∈S,ball (x i) r)=(S.card:R)*(2*r):=by
 rw[measureReal_biUnion_finset]
 · simp only[OA _ Y,min_eq_right (by linarith:2*r<=1),zL,uy]
 · intro i W j V U
   exact ball_disjoint_ball (by simpa only[two_mul] using X i W j V U)
 · intro _ _
   exact measurableSet_ball
lemma Lb{α:Type*}(S:ze α)(x:α->zi (1:R)){r:R}(Y:0<=r)(X:r<=1/2)(W:∀i∈S,∀j∈S,i≠j->2*r<=dist (x i) (x j)){E:Set (zi (1:R))}(V:∀i∈S,ball (x i) r⊆E):(S.card:R)*(2*r)<=wk.real E:=by
 rw[←PZ S x Y X W];apply vb _ (measure_ne_top _ _);intro y U;obtain⟨i,T⟩:=y5.mp U;obtain⟨P,O⟩:=y5.mp T;exact V i P O
lemma Lc{α:Type*}(S:ze α)(x:α->zi (1:R)){Ax zR:R}(Y:0<Ax)(M:Ax<=1)(L:0<=zR)(X:∀i∈S,∀j∈S,i≠j->Ax<=dist (x i) (x j))(z:zi (1:R))(W:∀i∈S,dist (x i) z<=zR):(S.card:R)<=2*zR/Ax+1:=by
 have h:=Lb S x (r:=Ax/2) (by positivity) (by linarith) (by simpa only[mul_div_cancel₀ _ (by norm_num:(2:R)≠0)] using X)
  (E:=ball z (zR+Ax/2)) (by
   intro i V y U;have K:dist (x i) y<Ax/2:=by simpa only[mem_ball,dist_comm] using U
   have J:=dist_triangle z (x i) y;have T:=W i V;rw[dist_comm (x i) z] at T;change dist y z<zR+Ax/2;rw[dist_comm y z];linarith)
 rw[OA _ (by positivity)] at h
 have H:min (1:R) (2*(zR+Ax/2))<=2*(zR+Ax/2):=xI _ _;have P:(S.card:R)*Ax<=2*zR+Ax:=by linarith
 have O:(2*zR/Ax+1)*Ax=2*zR+Ax:=by field_simp
 nlinarith only[P,O,Y]
def AV(q:N)(a:Fin q):zi (1:R):=a.val • (((1:R)/q:R):zi (1:R))
lemma PT(q:N)(a:Fin q):AV q a=(((a.val:R)/q:R):zi (1:R)):=by
 unfold AV;rw[←AddCircle.coe_nsmul,uy,z2]
lemma PU{q:N}(Y:0< q):yM (AV q):=by
 intro a b X;apply wo
 apply nsmul_injOn_Iio_addOrderOf (x:=(((1:R)/q:R):zi (1:R))) (by simpa only[Set.mem_Iio,jT Y] using a.isLt)
  (by simpa only[Set.mem_Iio,jT Y] using b.isLt)
 exact X
lemma P1{q:N}(Y:0< q){x y:zi (1:R)}(W:q • x=0)(V:q • y=0)(U:x≠y):1/(q:R)<=dist x y:=by
 have X:q • (x-y)=0:=by rw[nsmul_sub,W,V,sub_self]
 have T:IsOfFinAddOrder (x-y):=isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q,Y,X⟩;have S:addOrderOf (x-y)<=q:=wx Y (addOrderOf_dvd_iff_nsmul_eq_zero.mpr X);have P:=AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder T (sub_ne_zero.mpr U);have O:addOrderOf (x-y) • ‖x-y‖<=q • ‖x-y‖:=nsmul_le_nsmul_left (norm_nonneg _) S;simp only[uy] at P O;rw[dist_eq_norm];exact (ug (by exact_mod_cast Y:(0:R)< q)).mpr (by nlinarith)
lemma IY{q:N}(Y:0< q):∀a b:Fin q,a≠b->1/(q:R)<=dist (AV q a) (AV q b):=by
 have X (a:Fin q):q • AV q a=0:=by
  unfold AV;rw[smul_comm];have h:=addOrderOf_nsmul_eq_zero (((1:R)/q:R):zi (1:R));rw[jT Y] at h;rw[h,smul_zero]
 intro a b W;exact P1 Y (X a) (X b) (fun h=>W (PU Y h))
lemma Vl{α X:Type*}[PseudoMetricSpace X](S:ze α)(x:α->X){d:R}(w:0<d):∃J:ze α,J⊆S∧(∀i∈J,∀j∈J,i≠j->d<=dist (x i) (x j))∧∀i∈S,∃j∈J,dist (x i) (x j)<d:=by
 let Sep:ze α->Prop:=fun J=>∀i∈J,∀j∈J,i≠j->d<=dist (x i) (x j);let:zs Sep:=fun _=>Classical.propDecidable _;let A:=S.powerset.filter Sep;have L:A.Nonempty:=⟨∅,by simp[A,Sep]⟩
 obtain⟨J,K,H⟩:=A.exists_max_image Finset.card L;obtain⟨G,W⟩:=zH.mp K;change ∀i∈J,∀j∈J,i≠j->d<=dist (x i) (x j) at W;have T:J⊆S:=ym.mp G;refine⟨J,T,W,?_⟩;intro i F;by_contra Y;push Not at Y
 have E:i∉J:=by
  intro h;have d9:=Y i h;simp only[dist_self] at d9;linarith
 have B:insert i J∈A:=by
  apply zH.mpr;refine⟨ym.mpr (insert_subset F T),?_⟩;change ∀a∈insert i J,∀b∈insert i J,a≠b->d<=dist (x a) (x b);intro a z b P O;rcases mem_insert.mp z with v | M
  · subst a
    rcases mem_insert.mp P with V | U
    · exact y3 (O V.symm)
    · exact Y b U
  · rcases mem_insert.mp P with V | U
    · simpa only[V,dist_comm] using Y a M
    · exact W a M b U O
 have y:=H (insert i J) B;rw[card_insert_of_notMem E] at y;omega
lemma P0{α:Type*}(S:ze α)(g x:α->zi (1:R)){Ax d e:R}(V:0<Ax)(U:Ax<=1)(X:0<d)(p:d<=1/2)(o9:0<=e)(T:∀i∈S,∀j∈S,i≠j->Ax<=dist (g i) (g j))(F:Set (zi (1:R)))(P:∀i∈S,x i∈F)(O:∀i∈S,dist (g i) (x i)<=e):(S.card:R)<=((2*(d+e)/Ax+1)/d)*wk.real (Fv F d):=by
 obtain⟨J,M,L,K⟩:=Vl S x X
 have H:(J.card:R)*d<=wk.real (Fv F d):=by
  have h:=Lb J x (r:=d/2) (by positivity) (by linarith)
   (by simpa only[mul_div_cancel₀ _ (by norm_num:(2:R)≠0)] using L)
   (E:=Fv F d) (by
    intro j W y G;refine⟨x j,P j (M W),?_⟩;have n:dist (x j) y<d/2:=by simpa only[mem_ball,dist_comm] using G
    linarith)
  simpa only[mul_div_cancel₀ _ (by norm_num:(2:R)≠0)] using h
 let B:α->ze α:=fun j=>S.filter (fun i=>dist (g i) (x j)<=d+e)
 have d9:S⊆J.biUnion B:=by
  intro i Y;obtain⟨j,W,m⟩:=K i Y;apply yp.mpr;refine⟨j,W,zH.mpr ⟨Y,?_⟩⟩;have k:=dist_triangle (g i) (x i) (x j);have f:=O i Y;linarith
 have A (j:α):((B j).card:R)<=2*(d+e)/Ax+1:=by
  apply Lc (B j) g V U (by positivity)
   (fun i Y ll9 z w=>T i (zH.mp Y).1 ll9 (zH.mp z).1 w) (x j)
  intro i Y;exact (zH.mp Y).2
 have v:(S.card:R)<=(J.card:R)*(2*(d+e)/Ax+1):=by
  calc
   _<=∑j∈J,((B j).card:R):=by
    exact_mod_cast (xl d9).trans card_biUnion_le
   _<=∑_j∈J,(2*(d+e)/Ax+1):=uI (fun j _=>A j)
   _=_:=by simp;ring
 have u:0<=2*(d+e)/Ax+1:=by positivity
 have t:=ub v X.le;have s:=ua H u
 have q:(((2*(d+e)/Ax+1)/d)*wk.real (Fv F d))*d=(2*(d+e)/Ax+1)*wk.real (Fv F d):=by
  field_simp
 nlinarith only[t,s,q,X]
lemma PW{q:N}(X:0< q)(S:ze (Fin q)){d:R}(U:0<d)(T:d<=1/2)(F:Set (zi (1:R)))(W:∀a∈S,∃x∈F,dist (AV q a) x<=1/(q:R)):(S.card:R)<=(2*(q:R)+3/d)*wk.real (Fv F d):=by
 have L:(0:R)< q:=mod_cast X;have P:(1:R)<=q:=mod_cast X
 let x:Fin q->zi (1:R):=fun a=>
  if Y:a∈S then (W a Y).choose else 0
 have V (a:Fin q) (Y:a∈S):x a∈F∧dist (AV q a) (x a)<=1/(q:R):=by
  simpa only[x,dif_pos Y] using (W a Y).choose_spec
 have h:=P0 S (AV q) x (by positivity:0<1/(q:R)) (by simpa using uf (by norm_num:(0:R)<1) P)
  U T (by positivity:0<=1/(q:R))
  (fun a _ b _ O=>IY X a b O)
  F (fun a Y=>(V a Y).1) (fun a Y=>(V a Y).2)
 have M:(2*(d+1/(q:R))/(1/(q:R))+1)/d=2*(q:R)+3/d:=by field_simp;ring
 rwa [M] at h
open Real
lemma fx{ι:Type*}[zd ι](w:ι->N){H:N}(T:AT w H){Y:R}(P:0<Y)(O:32*(H:R)<=Y)(X:0<∑i,w i)(M:2<=Y*∑i,(w i:R)){q:N}(L:0< q)(S:ze (Fin q))(K:∀a∈S,∃x:zi (1:R),Aw w x<=(1/Y)^2∧dist (AV q a) x<=1/(q:R)):(S.card:R)<=6*((q:R)+Y*∑i,(w i:R))/(2*(H:R)+1)^yO ι:=by
 have d9:(0:R)<∑i,(w i:R):=mod_cast X;have J:0<1/(Y*∑i,(w i:R)):=by positivity
 have G:1/(Y*∑i,(w i:R))<=1/2:=uf (by norm_num) M
 have h:=PW L S J G {x | Aw w x<=(1/Y)^2} K;have W:=fz w T P O X;change wk.real (Fv {x | Aw w x<=(1/Y)^2} (1/(Y*∑i,(w i:R))))<=_ at W;have F:0<(2*(H:R)+1)^yO ι:=by positivity
 have V:=ua W (show 0<=2*(q:R)+3/(1/(Y*∑i,(w i:R))) by positivity)
 have U:3/(1/(Y*∑i,(w i:R)))=3*(Y*∑i,(w i:R)):=by
  simp only[uu,zu,inv_inv]
 rw[U] at V
 calc
  _<=(2*(q:R)+3*(Y*∑i,(w i:R)))*(16/(9*(2*(H:R)+1)^yO ι)):=by
   exact h.trans (by simpa only[U] using V)
  _<=_:=by
   apply (uh F).mpr;have E:((2*(q:R)+3*(Y*∑i,(w i:R)))*(16/(9*(2*(H:R)+1)^yO ι)))*(2*(H:R)+1)^yO ι=(16/9)*(2*(q:R)+3*(Y*∑i,(w i:R))):=by field_simp
   rw[E];have B:0<=Y*∑i,(w i:R):=by positivity
   have A:(0:R)<=q:=yK q;nlinarith
lemma W1(P:D)(wQ:N->R){a q:N}(W:yP a q){B:R}(V:0<=B)(U:∀p∈P,0<=wQ p)(T:∀r:N,(∑p∈P.filter (fun p=>yN q p r),wQ p)<=B)(r:N):(∑p∈P.filter (fun p=>yN q (p*a) r),wQ p)<=B:=by
 by_cases X:∃p∈P,yN q (p*a) r
 · obtain⟨p₀,M,S⟩:=X
   apply ur _ (T p₀);apply uJ
   · intro p Y
     refine zH.mpr ⟨(zH.mp Y).1,?_⟩;exact Nat.ModEq.cancel_right_of_coprime W.symm.gcd_eq_one ((zH.mp Y).2.trans S.symm)
   · intro p Y _
     exact U p (zH.mp Y).1
 · have O:P.filter (fun p=>yN q (p*a) r)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr;intro p Y;exact X ⟨p,(zH.mp Y).1,(zH.mp Y).2⟩
   simpa only[O,sum_empty] using V
lemma W2(P:D)(wQ:N->R){a q:N}(W:yP a q){B:R}(V:0<=B)(Y:∀p∈P,0<=wQ p)(U:∀r:N,(∑p∈P.filter (fun p=>yN q p r),wQ p)<=B)(S:ze (Fin q)):(∑p∈P.filter (fun p=>∃r∈S,yN q (p*a) r.val),wQ p)<=(S.card:R)*B:=by
 have X:=Gp P S wQ Y (fun r p=>yN q (p*a) r.val);simp only[zI,zk,zl,←uR] at X
 calc
  _<=∑r∈S,∑p∈P.filter (fun p=>yN q (p*a) r.val),wQ p:=X
  _<=∑_r∈S,B:=uI (fun r _=>
   W1 P wQ W V Y U r.val)
  _=_:=by simp
lemma df{I v Y:R}{q a:N}(W:1<=I)(V:I<=2)(U:Z 2<=v)(S:0<Y)(P:Y<=1)(O:8*Ao<=Y*v)(M:0< q):(∑p∈(Af v ((1+Y)*v)).filter (fun p=>yN q p a),BT I v ((1+Y)*v) p)<=16*v/(q:R)+16*Q (-v)/Y:=by
 have G:0<v:=(uU (by norm_num:(1:R)<2)).trans_le U
 have L:v<=(1+Y)*v:=by nlinarith
 have T:=Hu W V U S P O;have K:0<∑p∈Af v ((1+Y)*v),Am I p:=(by positivity:0<Y/4).trans_le T
 have J:(∑p∈(Af v ((1+Y)*v)).filter (fun p=>yN q p a),Am I p)<=4*(Q (-v)+((1+Y)*v-v)/(q:R)):=by
  calc
   _<=∑p∈(Af v ((1+Y)*v)).filter (fun p=>yN q p a),4/(p:R):=uI (fun p H=>
      (FU W V (As.mp (zH.mp H).1).1).2)
   _=4*∑p∈(Af v ((1+Y)*v)).filter (fun p=>yN q p a),1/(p:R):=by simp only[z2,uQ]
   _<=_:=ua (ds M L) (by norm_num)
 simp only[BT,←zD]
 calc
  _<=(4*(Q (-v)+((1+Y)*v-v)/(q:R)))/(∑p∈Af v ((1+Y)*v),Am I p):=uc J K.le
  _<=(4*(Q (-v)+((1+Y)*v-v)/(q:R)))/(Y/4):=ud (by positivity) (by positivity) T
  _=_:=by field_simp;ring
end V859
end
section
open Finset
namespace V859
lemma bG{ι:Type*}[zd ι](w:ι->N){Y a:R}(T:0<Y)(W:Aw w (a:zi (1:R))<=1/Y^2)(i:ι):Dx (1/Y) (a*(w i:R)):=by
 have V:‖w i • (a:zi (1:R))‖^2<=Aw w (a:zi (1:R)):=by
  unfold Aw;exact xb (fun j _=>uk ‖w j • (a:zi (1:R))‖) (zq i)
 have U:‖w i • (a:zi (1:R))‖^2<=(1/Y)^2:=by
  simpa only[div_pow,z9] using V.trans W
 have X:=(sq_le_sq₀ (norm_nonneg _) (by positivity:0<=1/Y)).mp U
 rw[←QuotientAddGroup.mk_nsmul,uy,jH] at X;refine⟨round (a*(w i:R)),?_⟩;simpa only[uv (w i:R) a] using X
open MeasureTheory Real
open scoped ENNReal
def Az(E:zS)(g:R):zS:=(fun x=>x-g) ⁻¹' E
lemma Ke{E:zS}(Y:MeasurableSet E)(g:R):MeasurableSet (Az E g):=Y.preimage (measurable_id.sub uG)
def Fq(E:zS)(g:R):R:=zh.real (E∩Az E g)
lemma iI(E:zS)(g:R):0<=Fq E g:=va
lemma Oz{E:zS}(Y:MeasurableSet E):Fq E=convolution (E.indicator (fun _=>(1:R))) (fun x=>E.indicator (fun _=>(1:R)) (-x)) (wN R R) zh:=by
 funext g;have X:=Y.inter (Ke Y g);rw[Fq,←integral_indicator_one X,convolution_def];apply integral_congr_ae;filter_upwards[] with x
 by_cases W:x∈E<;> by_cases V:x-g∈E<;>
  simp[Az,W,V,neg_sub]
lemma aH{E:zS}(Y:MeasurableSet E)(W:zh E≠∞):zz (Fq E):=by
 have X:zz (E.indicator (fun _=>(1:R))):=(xC (C:=(1:R)) W).integrable_indicator Y;rw[Oz Y];exact X.integrable_convolution (wN R R) X.comp_neg
lemma aQ{E:zS}(Y:MeasurableSet E)(W:zh E≠∞):(∫g:R,Fq E g)=(zh.real E)^2:=by
 have X:zz (E.indicator (fun _=>(1:R))):=(xC (C:=(1:R)) W).integrable_indicator Y;rw[Oz Y,integral_convolution (wN R R) X X.comp_neg,integral_neg_eq_self];simp only[integral_indicator Y,setIntegral_const,jU,z1,zk,pow_two]
def Cl(A ii9:zS)(g:R):R:=zh.real (ii9 \ (A∪Az A g))
lemma KE(A ii9:zS)(g:R):0<=Cl A ii9 g:=va
lemma Iu{A ii9:zS}(Y:MeasurableSet A)(X:MeasurableSet ii9):zA (Cl A ii9):=by
 let S:Set (R ×R):={z | z.2∈ii9∧z.2∉A∧z.2-z.1∉A};have W:MeasurableSet S:=(X.preimage xD).inter ((Y.compl.preimage xD).inter (Y.compl.preimage (measurable_snd.sub xM)))
 have V:Cl A ii9=fun g=>zh.real (Prod.mk g ⁻¹' S):=by
  funext g;apply zy zh.real;ext x;simp only[S,Az,wB,wj,Set.mem_sdiff,Set.mem_union,not_or]
 rw[V];exact (measurable_measure_prodMk_left W).ennreal_toReal
lemma f6{A:zS}{a b w g:R}(S:0<=w)(Y:g∈yJ (-w) w):Cl A (yJ (a+w) (b-w)) g<=Fq (yJ a b \ A) g:=by
 apply vb
 · intro x V
   obtain⟨X,W⟩:=V;have U:x∉A:=(not_or.mp W).1;have T:x-g∉A:=(not_or.mp W).2;refine⟨⟨⟨?_,?_⟩,U⟩,⟨⟨?_,?_⟩,T⟩⟩;all_goals linarith[X.1,X.2,Y.1,Y.2]
 · exact vc (Set.inter_subset_left.trans wG) isCompact_Icc.measure_ne_top
lemma iK{A:zS}(Y:MeasurableSet A){a b w:R}(X:0<w){f:R->R}(M:zA f)(L:∀g,0<=f g)(K:∀g,g∉yJ (-w) w->f g=0)(J:∀g,f g<=2/w):zz (fun g=>f g*Cl A (yJ (a+w) (b-w)) g)∧(∫g:R,f g*Cl A (yJ (a+w) (b-w)) g)<=2*(zh.real (yJ a b \ A))^2/w:=by
 let E:=yJ a b \ A;have W:MeasurableSet E:=uF.diff Y;have V:zh E≠∞:=vc wG isCompact_Icc.measure_ne_top;have U:0<=(2:R)/w:=(up (by norm_num) X).le
 have T:∀g,f g*Cl A (yJ (a+w) (b-w)) g<=(2/w)*Fq E g:=by
  intro g;by_cases S:g∈yJ (-w) w
  · exact us (J g) (f6 X.le S) (KE _ _ _) U
  · rw[K g S,xg]
    exact ue U (iI E g)
 have H:∀g,0<=f g*Cl A (yJ (a+w) (b-w)) g:=fun g=>ue (L g) (KE _ _ _);have P:=(aH W V).const_mul (2/w);have O:=P.mono_nonneg (M.mul (Iu Y uF)).aestronglyMeasurable (yX H) (yX T);refine⟨O,?_⟩
 calc
  _<=∫g:R,(2/w)*Fq E g:=integral_mono O P T
  _=(2/w)*(zh.real E)^2:=by
   rw[xK,aQ W V]
  _=_:=by ring
def AG(f:R->R):zY R:=volume.withDensity (fun g=>yL (f g))
lemma IL(f:R->R)(Y:(∫⁻ g:R,yL (f g))=1):zZ (AG f):=by
 constructor;rw[AG,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ];exact Y
lemma iM{A:zS}(T:MeasurableSet A){a b w:R}(S:0<w){f:R->R}(Y:zA f)(X:∀g,0<=f g)(P:∀g,g∉yJ (-w) w->f g=0)(O:∀g,f g<=2/w):zz (Cl A (yJ (a+w) (b-w))) (AG f)∧(∫g:R,Cl A (yJ (a+w) (b-w)) g ∂ AG f)<=2*(zh.real (yJ a b \ A))^2/w:=by
 have W:=iK T S Y X P O (a:=a) (b:=b);have V:∀ᵐ g:R ∂ zh,yL (f g)<∞:=yX (fun g=>ENNReal.ofReal_lt_top);have U:∀g,(yL (f g)).toReal=f g:=fun g=>wA (X g);constructor
 · rw[AG,integrable_withDensity_iff Y.ennreal_ofReal V]
   simpa only[U,uv] using W.1
 · rw[AG,integral_withDensity_eq_integral_toReal_smul Y.ennreal_ofReal V]
   simpa only[U,z1] using W.2
def BO(n:N):N:=3*2^n+n+7
lemma fG(n:N):(2:R)^(n+6)*(1/(2:R)^BO n)^2=1/(2:R)^BO (n+1):=by
 have Y:BO (n+1)+(n+6)=BO n*2:=by
  simp only[BO,zw];omega
 have X:(2:R)^BO (n+1)*(2:R)^(n+6)=((2:R)^BO n)^2:=by
  rw[←zJ,Y,pow_mul]
 have W:0<(2:R)^BO n:=by positivity
 have V:0<(2:R)^BO (n+1):=by positivity
 field_simp;nlinarith
def Bi(Y:R)(n:N):R:=Y/(2:R)^(n+4)
lemma Oa{Y:R}(X:0<Y)(n:N):0<Bi Y n:=by
 unfold Bi;positivity
lemma fH{Y b b':R}(X:0<Y)(n:N)(W:b'<=4*b^2/Bi Y n):b'/Y<=(2:R)^(n+6)*(b/Y)^2:=by
 apply (uc W X.le).trans_eq;rw[Bi,show n+6=(n+4)+2 by omega,zJ]
 norm_num;field_simp;simp only[zJ];norm_num;ring
def Ck(Y:R)(n:N):R:=∑i∈zf n,Bi Y i
lemma N9(Y:R):Ck Y 0=0:=by
 simp only[Ck,Finset.range_zero,Finset.sum_empty]
lemma N8(Y:R)(n:N):Ck Y (n+1)=Ck Y n+Bi Y n:=Finset.sum_range_succ _ n
def Cd(E B:zS)(g:R):R:=zh.real (E∩Az B g)
lemma Kf{E B:zS}(Y:MeasurableSet E)(X:MeasurableSet B):zA (Cd E B):=by
 let S:Set (R ×R):={z | z.2∈E∧z.2-z.1∈B};have W:MeasurableSet S:=(Y.preimage xD).inter (X.preimage (measurable_snd.sub xM));have V:Cd E B=fun g=>zh.real (Prod.mk g ⁻¹' S):=rfl;rw[V];exact (measurable_measure_prodMk_left W).ennreal_toReal
lemma LV{E B:zS}(Y:MeasurableSet E)(X:MeasurableSet B):Cd E B=convolution (E.indicator (fun _=>(1:R))) (fun x=>B.indicator (fun _=>(1:R)) (-x)) (wN R R) zh:=by
 funext g;have W:=Y.inter (Ke X g);rw[Cd,←integral_indicator_one W,convolution_def];apply integral_congr_ae;filter_upwards[] with x
 by_cases V:x∈E<;> by_cases U:x-g∈B<;>
  simp[Az,V,U,neg_sub]
lemma aD{E B:zS}(Y:MeasurableSet E)(X:MeasurableSet B)(W:zh E≠∞)(V:zh B≠∞):zz (Cd E B):=by
 have U:zz (E.indicator (fun _=>(1:R))):=(xC (C:=(1:R)) W).integrable_indicator Y;have T:zz (B.indicator (fun _=>(1:R))):=(xC (C:=(1:R)) V).integrable_indicator X;rw[LV Y X];exact U.integrable_convolution (wN R R) T.comp_neg
lemma aI{E B:zS}(Y:MeasurableSet E)(X:MeasurableSet B)(W:zh E≠∞)(V:zh B≠∞):(∫g:R,Cd E B g)=zh.real E*zh.real B:=by
 have U:zz (E.indicator (fun _=>(1:R))):=(xC (C:=(1:R)) W).integrable_indicator Y;have T:zz (B.indicator (fun _=>(1:R))):=(xC (C:=(1:R)) V).integrable_indicator X;rw[LV Y X,integral_convolution (wN R R) U T.comp_neg,integral_neg_eq_self];simp only[integral_indicator Y,integral_indicator X,setIntegral_const,jU,z1,zk]
lemma TK{E B:zS}(Y:zh E≠∞)(g:R):Cd E B g<=zh.real E:=vb jF Y
lemma TL{E B:zS}{L g:R}(V:E⊆yJ 0 L)(U:B⊆yJ 0 L)(T:g∉yJ (-L) L):Cd E B g=0:=by
 have S:E∩Az B g=∅:=by
  apply Set.eq_empty_iff_forall_notMem.mpr;intro x Y;have X:=V Y.1;have W:=U Y.2;apply T;constructor<;> linarith[X.1,X.2,W.1,W.2]
 simp only[Cd,S,measureReal_empty]
lemma Kh{E B:zS}(Y:MeasurableSet E)(X:MeasurableSet B)(W:zh E≠∞)(g:R):zh.real (E \ Az B g)=zh.real E-Cd E B g:=by
 have V:E \ Az B g=E \ (E∩Az B g):=by
  ext x;simp only[Set.mem_sdiff,jI];tauto
 rw[V];exact measureReal_sdiff jF (Y.inter (Ke X g)) W
lemma am{E B:zS}(Y:MeasurableSet E)(X:MeasurableSet B){L c:R}(U:E⊆yJ 0 L)(T:B⊆yJ 0 L){f:R->R}(S:zA f)(H:∀g,0<=f g)(G:∀g∈yJ (-L) L,c/L<=f g)(F:(∫⁻ g:R,yL (f g))=1):zz (fun g=>zh.real (E \ Az B g)) (AG f)∧(∫g:R,zh.real (E \ Az B g) ∂ AG f)<=(1-c*zh.real B/L)*zh.real E:=by
 let:zZ (AG f):=IL f F;have W:zh E≠∞:=vc U isCompact_Icc.measure_ne_top;have P:zh B≠∞:=vc T isCompact_Icc.measure_ne_top;have d9:=Kf Y X;have V:zz (Cd E B) (AG f):=(integrable_const (zh.real E)).mono_nonneg d9.aestronglyMeasurable (yX (fun _=>va)) (yX (TK W));have O:∀ᵐ g:R ∂ zh,yL (f g)<∞:=yX (fun _=>ENNReal.ofReal_lt_top);have M:∀g,(yL (f g)).toReal=f g:=fun g=>wA (H g)
 have A:zz (fun g=>f g*Cd E B g):=by
  have h:=(integrable_withDensity_iff S.ennreal_ofReal O).mp V;simpa only[M,uv] using h
 have z:(c/L)*(zh.real E*zh.real B)<=∫g:R,Cd E B g ∂ AG f:=by
  rw[AG,integral_withDensity_eq_integral_toReal_smul S.ennreal_ofReal O];simp only[M,z1]
  calc
   _=∫g:R,(c/L)*Cd E B g:=by
    rw[xK,aI Y X W P]
   _<=_:=by
    apply integral_mono ((aD Y X W P).const_mul _) A;intro g;change (c/L)*Cd E B g<=f g*Cd E B g;by_cases K:g∈yJ (-L) L
    · exact ub (G g K) va
    · rw[TL U T K]
      simp only[zl,z7]
 have J:zz (fun _:R=>zh.real E) (AG f):=integrable_const _;have y:(fun g=>zh.real (E \ Az B g))=fun g=>zh.real E-Cd E B g:=funext (Kh Y X W);rw[y];refine⟨J.sub V,?_⟩;rw[integral_sub J V,integral_const,probReal_univ,one_smul]
 calc
  _<=zh.real E-(c/L)*(zh.real E*zh.real B):=sub_le_sub_left z _
  _=_:=by ring
def Bl(u w v:R):R:=(yJ u (u+w)).indicator (fun v=>1/(v*Z (1+w/u))) v
lemma Kg(u w:R):zA (Bl u w):=by
 unfold Bl;exact (uG.div (measurable_id.mul uG)).indicator uF
lemma EQ{u w:R}(Y:0<w)(W:w<=u):0<Z (1+w/u)∧w/(u+w)<=Z (1+w/u)∧Z (1+w/u)<=w/u:=by
 have V:0<u:=Y.trans_le W;have T:0<w/u:=up Y V;have X:0<1+w/u:=by linarith
 refine⟨uU (by linarith),?_,?_⟩
 · have h:=one_sub_inv_le_log_of_pos X
   have U:1-(1+w/u)⁻¹=w/(u+w):=by
    field_simp;ring
   rwa [U] at h
 · have h:=uT X
   linarith
lemma J9{u w v:R}(Y:0<w)(U:w<=u)(X:v∈yJ u (u+w)):1/(2*w)<=Bl u w v∧Bl u w v<=2/w:=by
 have W:0<u:=Y.trans_le U;obtain⟨V,T,S⟩:=EQ Y U;have P:0<v*Z (1+w/u):=uq (W.trans_le X.1) V
 have O:v*Z (1+w/u)<=2*w:=by
  have h:=(uh W).mp S;nlinarith[ub (show v<=2*u by linarith[X.2]) V.le]
 have M:w/2<=v*Z (1+w/u):=by
  have h:=(ug (add_pos W Y)).mp T;nlinarith[ub (show u+w<=2*v by linarith[X.1]) V.le]
 simp only[Bl,wr X];constructor
 · exact uf P O
 · calc
    _<=1/(w/2):=uf (xf Y) M
    _=_:=by field_simp
lemma Is{u w:R}(X:0<w)(W:w<=u)(v:R):0<=Bl u w v:=by
 by_cases Y:v∈yJ u (u+w)
 · exact (by positivity:(0:R)<=1/(2*w)).trans (J9 X W Y).1
 · simp only[Bl,wy Y,z7]
lemma Ka{u w:R}(X:0<w)(W:w<=u)(v:R):Bl u w v<=2/w:=by
 by_cases Y:v∈yJ u (u+w)
 · exact (J9 X W Y).2
 · simp only[Bl,wy Y]
   positivity
lemma Ir{u w v:R}(Y:v∉yJ u (u+w)):Bl u w v=0:=wy Y _
lemma J4{u w:R}(X:0<w)(W:w<=u):zz (Bl u w):=by
 have V:zz ((yJ u (u+w)).indicator (fun _=>(2:R)/w)):=(xC isCompact_Icc.measure_ne_top).integrable_indicator uF;apply V.mono_nonneg (Kg u w).aestronglyMeasurable (yX (Is X W));filter_upwards[] with v
 by_cases Y:v∈yJ u (u+w)
 · simpa only[wr Y] using Ka X W v
 · simp only[Ir Y,wy Y,z7]
lemma J6{u w:R}(Y:0<w)(X:w<=u):(∫v:R,Bl u w v)=1:=by
 have W:0<u:=Y.trans_le X;have V:=(EQ Y X).1;have U:(fun v:R=>1/(v*Z (1+w/u)))=fun v=>(1/Z (1+w/u))*(1/v):=by funext v;ring
 unfold Bl;rw[integral_indicator uF,U,xK,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith:u<=u+w),integral_one_div_of_pos W (add_pos W Y)]
 have T:(u+w)/u=1+w/u:=by field_simp
 rw[T];simp only[zK,inv_mul_cancel₀ V.ne']
def C3(f:R->R)(t:R):R:=∫x:R,f x*f (x-t)
lemma Nu(f:R->R):C3 f=convolution f (fun x=>f (-x)) (wN R R) zh:=by
 funext t;simp only[C3,convolution_def,jU,z1,neg_sub]
lemma bB{f:R->R}(Y:zA f):zA (C3 f):=by
 exact ((Y.comp xD).mul (Y.comp (measurable_snd.sub xM))).stronglyMeasurable.integral_prod_right'.measurable
lemma Nv{f:R->R}(Y:∀x,0<=f x)(t:R):0<=C3 f t:=integral_nonneg (fun x=>ue (Y x) (Y (x-t)))
lemma aG{f:R->R}(Y:zz f):zz (C3 f):=by
 rw[Nu];exact Y.integrable_convolution (wN R R) Y.comp_neg
lemma aP{f:R->R}(Y:zz f):(∫t:R,C3 f t)=(∫x:R,f x)^2:=by
 rw[Nu,integral_convolution (wN R R) Y Y.comp_neg,integral_neg_eq_self];simp only[jU,z1,pow_two]
lemma J5{f:R->R}(X:zA f)(W:zz f)(Y:∀x,0<=f x){M:R}(V:∀x,f x<=M)(t:R):zz (fun x=>f x*f (x-t)):=by
 apply (W.mul_const M).mono_nonneg (X.mul (X.comp (measurable_id.sub uG))).aestronglyMeasurable (yX (fun x=>ue (Y x) (Y (x-t))));exact yX (fun x=>ua (V (x-t)) (Y x))
lemma b4{f:R->R}(V:zA f)(Y:zz f)(X:∀x,0<=f x)(U:(∫x:R,f x)=1){M:R}(W:∀x,f x<=M)(t:R):C3 f t<=M:=by
 calc
  _<=∫x:R,f x*M:=integral_mono (J5 V Y X W t) (Y.mul_const M) (fun x=>ua (W (x-t)) (X x))
  _=_:=by rw[integral_mul_const,U,zu]
lemma b2{f:R->R}{u w t:R}(W:∀x,x∉yJ u (u+w)->f x=0)(V:t∉yJ (-w) w):C3 f t=0:=by
 have U:(fun x=>f x*f (x-t))=fun _=>(0:R):=by
  funext x;by_cases X:x∈yJ u (u+w)
  · have Y:x-t∉yJ u (u+w):=by
     intro Y;apply V;constructor<;> linarith[X.1,X.2,Y.1,Y.2]
    rw[W (x-t) Y,zl]
  · rw[W x X,xg]
 rw[C3,U,integral_zero]
lemma b3{f:R->R}{u w:R}(V:0<w)(U:zA f)(T:zz f)(Y:∀x,0<=f x)(S:∀x,f x<=2/w)(P:∀x∈yJ u (u+w),1/(2*w)<=f x)(t:R):max (w - |t|) 0/(4*w^2)<=C3 f t:=by
 have W:∀x,Br w u x/2<=f x:=by
  intro x;by_cases X:x∈yJ u (u+w)
  · simpa only[Br,wr X,div_div,uv] using P x X
  · simpa only[Br,wy X,zero_div] using Y x
 have O:∀x,Br w (u+t) x=Br w u (x-t):=by
  intro x
  have M:x∈yJ (u+t) (u+t+w)↔x-t∈yJ u (u+w):=by
   constructor<;> intro h<;> constructor<;> linarith[h.1,h.2]
  simp only[Br,wc,M]
 calc
  _=(1/4:R)*(∫x:R,Br w u x*Br w (u+t) x):=by
   rw[Nh];have L:u-(u+t)=-t:=by ring
   rw[L,abs_neg];ring
  _=∫x:R,(1/4:R)*(Br w u x*Br w (u+t) x):=(xK _ _).symm
  _<=_:=by
   apply integral_mono ((Io w u (u+t)).const_mul _) (J5 U T Y S t);intro x;change (1/4:R)*(Br w u x*Br w (u+t) x)<=f x*f (x-t);rw[O];have h:=us (W x) (W (x-t)) (un (Nj V.le u (x-t)) (by norm_num)) (Y x)
   nlinarith
lemma iJ(f:R->R):(AG f).map Neg.neg=AG (fun x=>f (-x)):=by
 apply Measure.ext;intro S Y;simp only[AG];rw[wC measurable_neg Y,withDensity_apply _ (Y.preimage measurable_neg),withDensity_apply _ Y,←lintegral_indicator (Y.preimage measurable_neg),←lintegral_indicator Y]
 have X:((Neg.neg ⁻¹' S).indicator (fun x=>yL (f x)))=fun x=>S.indicator (fun y=>yL (f (-y))) (-x):=by
  funext x;by_cases W:-x∈S<;> simp[W]
 rw[X,lintegral_neg_eq_self]
lemma b5{f:R->R}(X:zA f)(W:zz f)(Y:∀x,0<=f x)(U:(∫x:R,f x)=1){M:R}(T:∀x,f x<=M):(AG f |>.prod (AG f)).map (fun z:R ×R=>z.1-z.2)=AG (C3 f):=by
 have S:(∫⁻ x:R,yL (f x))=1:=by
  rw[←ofReal_integral_eq_lintegral_ofReal W (yX Y),U,jS]
 let:zZ (AG f):=IL f S;have V:=Measure.map_prod_map (AG f) (AG f) measurable_id (measurable_neg:zA (Neg.neg:R->R));simp only[Measure.map_id] at V
 have P:(AG f |>.prod (AG f)).map (fun z:R ×R=>z.1-z.2)=Measure.conv (AG f) ((AG f).map Neg.neg):=by
  rw[Measure.conv,V,w1 (by fun_prop) (by fun_prop)]
  congr 1
 have O:lconvolution (fun x=>yL (f x)) (fun x=>yL (f (-x))) zh=fun t=>yL (C3 f t):=by
  funext t;rw[lconvolution_def,C3,ofReal_integral_eq_lintegral_ofReal (J5 X W Y T t) (yX (fun x=>ue (Y x) (Y (x-t))))];apply lintegral_congr;intro x;have L:-(-x+t)=x-t:=by ring
  rw[L,w2 (Y x)]
 rw[P,iJ];change Measure.conv (volume.withDensity (fun x=>yL (f x))) (volume.withDensity (fun x=>yL (f (-x))))=_
 have K:zA (fun x=>yL (f (-x))):=(X.comp measurable_neg).ennreal_ofReal;rw[conv_withDensity_eq_lconvolution X.ennreal_ofReal K,O];rfl
def CJ(u w:R):R->R:=C3 (Bl u w)
lemma Kc{u w:R}(Y:0<w)(X:w<=u):zA (CJ u w)∧(∀t,0<=CJ u w t)∧(∫⁻ t:R,yL (CJ u w t))=1∧(∀t,t∉yJ (-w) w->CJ u w t=0)∧(∀t,CJ u w t<=2/w)∧(∀t,max (w - |t|) 0/(4*w^2)<=CJ u w t):=by
 have U:=Kg u w;have W:=J4 Y X;have V:=Is Y X;have S:=J6 Y X;have P:=Ka Y X;refine⟨bB U,Nv V,?_,(fun _ O=>b2 (fun _ T=>Ir T) O),b4 U W V S P,?_⟩
 · change (∫⁻ t:R,yL (C3 (Bl u w) t))=1
   rw[←ofReal_integral_eq_lintegral_ofReal (aG W) (yX (Nv V)),aP W,S,z9,jS]
 · exact b3 Y U W V P (fun _ T=>(J9 Y X T).1)
lemma a8{u w:R}(Y:0<w)(X:w<=u):(AG (Bl u w) |>.prod (AG (Bl u w))).map (fun z:R ×R=>z.1-z.2)=AG (CJ u w):=b5 (Kg u w) (J4 Y X) (Is Y X) (J6 Y X) (Ka Y X)
lemma b6{n:N}(W:0<n)(f:N->ℤ)(V:wI f n)(U:∑i∈zf n,f i=0):∃r<n,∀k≤n,(∑i∈zf k,f (r+i))<=0:=by
 let s:N->ℤ:=fun k=>∑i∈zf k,f i;obtain⟨r,Y,X⟩:=(zf n).exists_max_image s ⟨0,yn.mpr W⟩;refine⟨r,yn.mp Y,?_⟩;intro k M;have L:s (r+k)=s r+∑i∈zf k,f (r+i):=xP f r k
 have K:s (r+k)<=s r:=by
  by_cases T:r+k<n
  · exact X (r+k) (yn.mpr T)
  · have S:r+k-n<n:=by have:=yn.mp Y;omega
    have P:s (r+k)=s (r+k-n):=by
     have O:r+k=n+(r+k-n):=by omega
     conv_lhs=> rw[O]
     dsimp only[s];rw[xP];simp only[U,zT];exact uH rfl (fun i _=>by simpa only[jq] using V i)
    rw[P];exact X _ (yn.mpr S)
 omega
def Ib{n:N}{α:Type*}(r:Fin n)(x:Fin n->α):Fin n->α:=fun i=>x (finCycle r i)
def Bt{n:N}(x:Fin n->N):Prop:=∀k≤n,(∑i:Fin n with i.val<k,x i)<=k
lemma gO{n k:N}(Y:0<n)(W:k<=n)(x:Fin n->N)(r:Fin n):(∑i:Fin n with i.val<k,Ib r x i)=∑j∈zf k,x ⟨(r.val+j) % n,wU _ Y⟩:=by
 apply sum_bij (fun i _=>i.val)
 · intro i V
   exact yn.mpr (zH.mp V).2
 · intro i _ j _ U
   exact wo U
 · intro j X
   have T:j<n:=(yn.mp X).trans_le W;exact⟨⟨j,T⟩,zH.mpr ⟨zq _,yn.mp X⟩,rfl⟩
 · intro i _
   change x (finCycle r i)=x ⟨(r.val+i.val) % n,wU _ Y⟩;congr 1;apply wo;change (i.val+r.val) % n=(r.val+i.val) % n;rw[jq]
lemma Ve{n:N}(Y:0<n)(x:Fin n->N)(W:∑i,x i=n):∃r:Fin n,Bt (Ib r x):=by
 let f:N->ℤ:=fun j=>(x ⟨j % n,wU _ Y⟩:ℤ)-1
 have V:wI f n:=by
  intro j;simp[f]
 have U:(∑j∈zf n,f j)=0:=by
  rw[←wM f n]
  have T (i:Fin n):f i.val=(x i:ℤ)-1:=by
   simp only[f,Nat.mod_eq_of_lt i.isLt]
  simp_rw[T];rw[uS];simp only[←wW,W,zL,xa,wd,uy,zk,sub_self]
 obtain⟨r,S,P⟩:=b6 Y f V U;refine⟨⟨r,S⟩,?_⟩;intro k X;rw[gO Y X];have h:=P k X;dsimp only[f] at h;rw[uS] at h;simp only[zL,card_range,uy,zk] at h;exact_mod_cast (sub_nonpos.mp h)
lemma jj{α ι:Type*}[zj α][zd ι](S:ze α)(e:ι->wf α)(W:α->R)(gQx:α->Prop)[zs gQx](X:∀r x,e r x∈S↔x∈S)(V:∀x∈S,0<=W x)(U:∀r x,x∈S->W (e r x)=W x)(T:∀x∈S,∃r,gQx (e r x)):(∑x∈S,W x)<=(yO ι:R)*∑x∈S with gQx x,W x:=by
 have P (r:ι):(∑x∈S,if gQx (e r x) then W x else 0)=∑x∈S with gQx x,W x:=by
  rw[uR];apply sum_bij (fun x _=>e r x)
  · intro x Y
    exact (X r x).mpr Y
  · intro x _ y _ O
    exact (e r).injective O
  · intro y M
    refine⟨(e r).symm y,?_,(e r).apply_symm_apply y⟩;exact (X r _).mp (by simpa using M)
  · intro x Y
    rw[U r x Y]
 calc
  _<=∑x∈S,∑r:ι,if gQx (e r x) then W x else 0:=by
   apply uI;intro x Y;obtain⟨r,L⟩:=T x Y
   have K (i:ι):0<=if gQx (e i x) then W x else 0:=by
    split_ifs<;> first | exact V x Y | exact zo
   simpa only[zn L] using xb (fun i _=>K i) (zq r)
  _=∑r:ι,∑x∈S,if gQx (e r x) then W x else 0:=zE
  _=_:=by simp only[P,zL,xa,uy]
lemma KU{A ι:Type*}[AddCommMonoid A](ψ:AddChar A ℂ)(s:ze ι)(f:ι->A):ψ (∑i∈s,f i)=∏i∈s,ψ (f i):=by
 induction s using wK with
 | empty=> simp
 | @insert i s Y ih=> simp only[xp Y,xd Y,AddChar.map_add_eq_mul,ih]
def Cm{r:N}[zG r]{Ω:Type*}[zd Ω](v:Ω->ZMod r)(a:ZMod r):ℂ:=(∑z,we (a*v z))/(yO Ω:ℂ)
lemma ga{r:N}[zG r]{Ω:Type*}[zd Ω][Nonempty Ω](v:Ω->ZMod r):Cm v 0=1:=by
 have Y:(yO Ω:ℂ)≠0:=mod_cast Fintype.card_ne_zero;simp[Cm,Y]
lemma f8{r:N}[zG r]{Ω:Type*}[zd Ω](v:Ω->ZMod r){x:ZMod r}(Y:∀z,v z≠x):(∑a:ZMod r,Cm v a*we (-(a*x)))=0:=by
 simp only[Cm,xo,←zD];suffices (∑a:ZMod r,(∑z,we (a*v z))*we (-(a*x)))=0 by rw[this,zero_div]
 simp only[sum_mul,←AddChar.map_add_eq_mul];rw[zE];apply sum_eq_zero;intro z _;have X:v z-x≠0:=sub_ne_zero.mpr (Y z);have h:=AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar r X);simp only[AddChar.mulShift_apply] at h;convert h using 1;apply uH rfl;intro a _;congr 1;ring
lemma gb{r:N}[zG r]{Ω:Type*}[zd Ω][Nonempty Ω](v:Ω->ZMod r)(W:(∑a∈(univ:ze (ZMod r)).erase 0,‖Cm v a‖)<1):jP v:=by
 intro x;by_contra V;have U:∀z,v z≠x:=by simpa only[not_exists] using V
 have T:=f8 v U;have Y:=sum_erase_add (univ:ze (ZMod r)) (fun a=>Cm v a*we (-(a*x))) (zq 0);rw[T,ga] at Y;simp only[xg,neg_zero,AddChar.map_zero_eq_one,zk] at Y
 have S:(∑a∈(univ:ze (ZMod r)).erase 0,Cm v a*we (-(a*x)))=-1:=by
  linear_combination Y
 have X:=norm_sum_le ((univ:ze (ZMod r)).erase 0) (fun a=>Cm v a*we (-(a*x)));rw[S] at X;simp only[norm_neg,norm_one,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,zk] at X;exact (uC X) W
lemma f9{r:N}[zG r]{Ω:Type*}[zd Ω](v:Ω->ZMod r)(L:N)(a:ZMod r):Cm (fun z:Fin L->Ω=>∑i,v (z i)) a=Cm v a^L:=by
 unfold Cm;simp only[uQ,KU];rw[←Fintype.sum_pow (fun z:Ω=>we (a*v z)) L];simp only[Fintype.card_fun,wd,wF,div_pow]
lemma gc{r:N}[zG r]{Ω:Type*}[zd Ω][Nonempty Ω](v:Ω->ZMod r){q:R}(Y:∀a:ZMod r,a≠0->‖Cm v a‖<=q){L:N}(X:((r:R)-1)*q^L<1):jP (fun z:Fin L->Ω=>∑i,v (z i)):=by
 apply gb
 calc
  _<=∑_a∈(univ:ze (ZMod r)).erase 0,q^L:=by
   apply uI;intro a W;rw[f9,norm_pow];exact ul (norm_nonneg _) (Y a (yy.mp W).1) L
  _=((r:R)-1)*q^L:=by
   rw[zL,uy,card_erase_of_mem (zq 0),xa,ZMod.card];rw[wZ (jV.mpr (zG.ne r)),yW]
  _<1:=X
def DV{r:N}[zG r]{ι:Type*}[zd ι](w:ι->N)(c:ι->Bool):ZMod r:=∑i,if c i then (w i:ZMod r) else 0
lemma Pk{r:N}[zG r]{ι:Type*}[zd ι](w:ι->N){L:N}(z:Fin L->ι->Bool):∃c:ι->N,(∀i,c i<=L)∧(∑j,DV w (z j))=∑i,(c i:ZMod r)*(w i:ZMod r):=by
 let c:ι->N:=fun i=>∑j:Fin L,if z j i then 1 else 0;refine⟨c,?_,?_⟩
 · intro i
   calc
    c i<=∑_j:Fin L,1:=by
     apply uI;intro j _;cases z j i<;> norm_num
    _=L:=by simp
 · unfold DV
   rw[zE];apply uH rfl;intro i _;simp only[c,wW,sum_mul];apply uH rfl;intro j _;cases z j i<;> simp
lemma Pl{r:N}[zG r]{ι:Type*}[zd ι](w:ι->N){L:N}(Y:jP (fun z:Fin L->ι->Bool=>
   ∑j,DV (r:=r) w (z j))):
  ∀x:ZMod r,∃c:ι->N,(∀i,c i<=L)∧(∑i,c i*w i:N)=x:=by
 intro x;obtain⟨z,X⟩:=Y x;obtain⟨c,W,V⟩:=Pk (r:=r) w z;refine⟨c,W,?_⟩;push_cast;exact V.symm.trans X
lemma Pn{r:N}[zG r]{ι:Type*}[zd ι][zj ι](w:ι->N){q:R}(Y:∀a:ZMod r,a≠0->‖Cm (DV w) a‖<=q){L:N}(X:((r:R)-1)*q^L<1):∀x:ZMod r,∃c:ι->N,(∀i,c i<=L)∧(∑i,c i*w i:N)=x:=Pl w (gc (DV w) Y X)
lemma Pq{ι:Type*}[zd ι](w:ι->N){c:ι->N}{L:N}(Y:∀i,c i<=L):(∑i,c i*w i)<=L*∑i,w i:=by
 rw[uQ];exact uI (fun i _=>wl (w i) (Y i))
lemma VG{r L:N}[zG r]{u:R}(W:Z (2*(r:R))<=u*(L:R)):((r:R)-1)*Q (-u)^L<1:=by
 have V:(1:R)<=r:=mod_cast jV.mpr (zG.ne r);have Y:(0:R)<2*(r:R):=by linarith
 have X:Q (-u)^L<=1/(2*(r:R)):=by
  rw[←Real.exp_nat_mul]
  calc
   _<=Q (-Z (2*(r:R))):=Real.exp_le_exp.mpr (by nlinarith)
   _=_:=by rw[zM,Real.exp_log Y,zK]
 calc
  _<=((r:R)-1)*(1/(2*(r:R))):=ua X (by linarith)
  _<1:=by rw[z2,ui Y];linarith
def Bd(r:N)(Y:R):N:=⌈Y^2*Z (2*(r:R))⌉₊
lemma O6{r:N}[zG r]{Y:R}(X:0<Y):((r:R)-1)*Q (-(2/Y^2))^Bd r Y<1:=by
 have V:(1:R)<=r:=mod_cast jV.mpr (zG.ne r);have W:0<=Z (2*(r:R)):=Real.log_nonneg (by linarith)
 have U:Y^2*Z (2*(r:R))<=(Bd r Y:R):=y1 _;apply VG;rw[xo];apply (uh (sq_pos_of_pos X)).mpr;have T:=ue (uk Y) W;nlinarith
lemma Pm{r:N}[zG r]{ι:Type*}[zd ι][zj ι](w:ι->N){Y:R}(X:0<Y)(W:∀a:ZMod r,a≠0->‖Cm (DV w) a‖<=Q (-(2/Y^2))):∀x:ZMod r,∃c:ι->N,(∀i,c i<=Bd r Y)∧(∑i,c i*w i:N)=x:=Pn w W (O6 X)
lemma bJ(z:ℂ)(Y:‖z‖=1):‖(1+z)/2‖^2=(1+z.re)/2:=by
 have X:z.re*z.re+z.im*z.im=1:=by
  simpa only[Complex.normSq_apply,Y,z9] using Complex.normSq_eq_norm_sq z
 rw[norm_div,Complex.norm_ofNat,div_pow,Complex.sq_norm,Complex.normSq_apply];simp only[Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zT];nlinarith
lemma Z5(a:R):(fourier 1 (a:zi (1:R))).re=cos (2*yS*(a-(round a:R))):=by
 simpa[AS] using Ok (fun _:Fin 1=>1) (fun _=>1) a
lemma Pc(x:zi (1:R)):‖(1+fourier 1 x)/2‖^2<=1-4*‖x‖^2:=by
 induction x using QuotientAddGroup.induction_on with
 | H a=>
  let t:R:=a-(round a:R)
  have U:|t|<=1/2:=by
   simpa only[jH,abs_one] using (AddCircle.norm_le_half_period (1:R) (by norm_num) (x:=(a:zi (1:R))))
  have Y:|2*yS*t|<=yS:=by
   rw[abs_mul,abs_of_pos (by positivity:(0:R)<2*yS)]
   nlinarith[Real.pi_pos]
  have X:=Real.cos_le_one_sub_mul_cos_sq Y
  have W:2/yS^2*(2*yS*t)^2=8*t^2:=by
   field_simp;ring
  rw[W] at X
  have V:‖fourier 1 (a:zi (1:R))‖=1:=by
   rw[fourier_apply];exact Circle.norm_coe _
  rw[bJ _ V,Z5,jH,sq_abs];change (1+cos (2*yS*t))/2<=1-4*t^2;linarith
lemma Pb(x:zi (1:R)):‖(1+fourier 1 x)/2‖<=Q (-2*‖x‖^2):=by
 apply (sq_le_sq₀ (norm_nonneg _) (u1 _).le).mp
 calc
  _<=1-4*‖x‖^2:=Pc x
  _<=Q (-4*‖x‖^2):=by linarith[xz (-4*‖x‖^2)]
  _=_:=by rw[←u5];congr 1;ring
lemma Pg{ι:Type*}[zd ι](w:ι->N)(x:zi (1:R)):‖∏i,((1+fourier 1 (w i • x))/2)‖<=Q (-2*Aw w x):=by
 rw[norm_prod]
 calc
  _<=∏i,Q (-2*‖w i • x‖^2):=uL (fun _ _=>norm_nonneg _) (fun i _=>Pb (w i • x))
  _=_:=by rw[←exp_sum];simp only[Aw,←uQ]
lemma gG{r:N}[zG r](a:ZMod r):we a=fourier 1 (jt a):=by
 rw[fourier_one];rfl
lemma gH{r:N}[zG r](a:ZMod r)(w:N):we (a*(w:ZMod r))=fourier 1 (w • jt a):=by
 rw[gG];congr 1;have Y:a*(w:ZMod r)=w • a:=by simp only[uy,uv]
 rw[Y,map_nsmul]
lemma f7{r:N}[zG r]{ι:Type*}[zd ι][zj ι](w:ι->N)(a:ZMod r):Cm (DV w) a=∏i,((1+we (a*(w i:ZMod r)))/2):=by
 have Y (c:ι->Bool):we (a*DV w c)=∏i,if c i then we (a*(w i:ZMod r)) else 1:=by
  unfold DV;rw[uQ,KU];apply uK rfl;intro i _;cases c i<;> simp
 have X (i:ι):(∑b:Bool,if b then we (a*(w i:ZMod r)) else 1)=1+we (a*(w i:ZMod r)):=by
  simp[add_comm]
 unfold Cm;simp_rw[Y]
 rw[←jD (fun i (b:Bool)=>
  if b then we (a*(w i:ZMod r)) else 1)]
 simp_rw[X];rw[xe];simp only[xu,xa,Fintype.card_fun,Fintype.card_bool,wF,yT]
lemma Ph{r:N}[zG r]{ι:Type*}[zd ι][zj ι](w:ι->N)(a:ZMod r):‖Cm (DV w) a‖<=Q (-2*Aw w (jt a)):=by
 rw[f7];simp_rw[gH];exact Pg w (jt a)
lemma Pj{r:N}[zG r]{ι:Type*}[zd ι][zj ι](w:ι->N)(a:ZMod r){l:R}(X:l<=Aw w (jt a)):‖Cm (DV w) a‖<=Q (-2*l):=by
 exact (Ph w a).trans (Real.exp_le_exp.mpr (by linarith))
lemma Pp{r:N}[zG r]{ι:Type*}[zd ι](w:ι->N){Y:R}(X:0<Y)(W:∀a:ZMod r,a≠0->1/Y^2<=Aw w (jt a)):∀x:ZMod r,∃c:ι->N,(∀i,c i<=Bd r Y)∧(∑i,c i*w i:N)=x:=by
 apply Pm w X;intro a V;have h:=Pj w a (W a V);convert h using 1;congr 1;ring
lemma Po{r:N}[zG r]{ι:Type*}[zd ι](w:ι->N){Y:R}(X:0<Y)(W:∀a:N,0<a->a< r->1/Y^2<=Aw w (((a:R)/r:R):zi (1:R))):∀x:ZMod r,∃c:ι->N,(∀i,c i<=Bd r Y)∧(∑i,c i*w i:N)=x:=by
 apply Pp w X;intro a V
 have U:0<a.val:=by
  apply ww;intro T;exact V ((ZMod.val_eq_zero a).mp T)
 simpa only[ZMod.toAddCircle_apply] using W a.val U (ZMod.val_lt a)
lemma P2{r:N}[zG r]{ι:Type*}[zd ι](w:ι->N){C z90 t:N}(X:∀x:ZMod r,∃c:ι->N,(∀i,c i<=C)∧(∑i,c i*w i:N)=x)(W:C*∑i,w i<=t)(V:t<=z90*r):∃b:N,∃c:ι->N,b<=z90∧(∀i,c i<=C)∧t=r*b+∑i,c i*w i:=by
 obtain⟨c,Y,U⟩:=X (t:ZMod r);let z:N:=∑i,c i*w i;have T:z<=t:=(Pq w Y).trans W;have S:z ≡ t [MOD r]:=(ZMod.natCast_eq_natCast_iff z t r).mp U;have P:r∣t-z:=S.dvd';refine⟨(t-z)/r,c,?_,Y,?_⟩
 · calc
    _<=(z90*r)/r:=Nat.div_le_div_right ((w3 t z).trans V)
    _=z90:=Nat.mul_div_cancel z90 (NeZero.pos r)
 · rw[Nat.mul_div_cancel' P]
   exact (jQ T).symm
lemma P3{r:N}[zG r]{ι:Type*}[zd ι](w:ι->N){C z90 t:N}(Y:∀x:ZMod r,∃c:ι->N,(∀i,c i<=C)∧(∑i,c i*w i:N)=x)(X:4*C*∑i,w i<=z90*r)(W:(z90:R)*r/4<=t)(V:(t:R)<=3*z90*r/4):∃b:N,∃c:ι->N,b<=z90∧(∀i,c i<=C)∧t=r*b+∑i,c i*w i:=by
 apply P2 w Y
 · have U:(4:R)*C*(∑i,w i:N)<=z90*r:=mod_cast X
   have h:(C:R)*(∑i,w i:N)<=t:=by nlinarith
   exact_mod_cast h
 · have h:(t:R)<=(z90:R)*r:=by
    have T:(0:R)<=(z90:R)*r:=by positivity
    nlinarith
   exact_mod_cast h
lemma WA(S:D){r b C z90:N}(X:r∉S)(W:b<=z90)(V:C<=z90)(c:S->N)(U:∀i,c i<=C):∃f:N->N,(∀d,f d<=z90)∧(∀d,d∉insert r S->f d=0)∧(∑d∈insert r S,d*f d)=r*b+∑i:S,c i*(i:N):=by
 let f:N->N:=fun d=>if d=r then b else if Y:d∈S then c ⟨d,Y⟩ else 0;refine⟨f,?_,?_,?_⟩
 · intro d
   dsimp[f];split_ifs with h T
   · exact W
   · exact (U ⟨d,T⟩).trans V
   · exact wH _
 · intro d Y
   have P:d≠r:=by intro h;subst d;exact Y (zP _ _)
   have O:d∉S:=fun h=>Y (z3 h);simp only[f,zp P,dif_neg O]
 · rw[xp X]
   have M:f r=b:=by simp[f]
   rw[M];congr 1;rw[←sum_attach];change (∑i:S,(i:N)*f i)=_;apply uH rfl;intro i _;have L:(i:N)≠r:=by intro h;exact X (h ▸ i.property)
   simp only[f,zp L,dif_pos i.property,uv]
lemma cb{n b r z90 t:N}[zG r](X:y8 b)(W:b≠0)(V:n≠0)(U:yP b n)(T:z90<=b)(S:D)(P:S⊆n.divisors)(O:r∈n.divisors)(M:r∉S){Y:R}(L:0<Y)(K:∀a:N,0<a->a< r->1/Y^2<=Aw (fun d:S=>(d:N)) (((a:R)/r:R):zi (1:R)))(J:Bd r Y<=z90)(p:4*Bd r Y*∑d∈S,d<=z90*r)(H:(z90:R)*r/4<=t)(G:(t:R)<=3*z90*r/4):b*n∈yV t:=by
 have F:=Po (fun d:S=>(d:N)) L K
 have E:4*Bd r Y*(∑d:S,(d:N))<=z90*r:=by
  change 4*Bd r Y*(∑d∈S.attach,(d:N))<=z90*r;rwa [Finset.sum_attach S (fun d:N=>d)]
 obtain⟨q,c,d9,B,A⟩:=P3 (fun d:S=>(d:N)) F E H G;obtain⟨f,z,y,x⟩:=WA S M d9 J c B;have w:insert r S⊆n.divisors:=insert_subset O P
 have v:(∑d∈n.divisors,d*f d)=t:=by
  calc
   _=∑d∈insert r S,d*f d:=by
    symm;apply sum_subset w;intro d _ u;rw[y d u,zl]
   _=r*q+∑d:S,c d*(d:N):=x
   _=t:=A.symm
 have s:=K3 X W V U f (fun d _=>(z d).trans T);simpa only[v] using s
open Filter
open scoped Topology
def AD(k:N):N:=⌈Q (3*(k:R)^3)⌉₊
def Cp(k:N):N:=⌈Q ((k:R)^3)⌉₊
lemma Ki{t:R}(Y:0<=t):(⌈Q t⌉₊:R)<=Q (t+1):=by
 have W:1<=Q t:=Real.one_le_exp_iff.mpr Y;have X:2<=Q (1:R):=by linarith[xz (1:R)]
 calc
  _<=Q t+1:=(wn (u1 t).le).le
  _<=Q t*2:=by linarith
  _<=Q t*Q 1:=ua X (u1 t).le
  _=_:=(u4 _ _).symm
lemma E0(k:N):Q (3*(k:R)^3)<=(AD k:R)∧(AD k:R)<=Q (3*(k:R)^3+1):=⟨y1 _,Ki (by positivity)⟩
lemma KY(k:N):Q ((k:R)^3)<=(Cp k:R)∧(Cp k:R)<=Q ((k:R)^3+1):=⟨y1 _,Ki (by positivity)⟩
lemma F6(k:N):0<AD k:=by
 have h:=(u1 _).trans_le (E0 k).1;exact_mod_cast h
lemma KZ{k:N}(Y:6<=k):210<AD k:=by
 have X:(6:R)<=k:=mod_cast Y;have W:=ul (by norm_num:(0:R)<=6) X 3
 have V:=xz (3*(k:R)^3);have U:=(E0 k).1;have h:(210:R)<AD k:=by norm_num at W;linarith
 exact_mod_cast h
lemma IT:∀ᶠ k in zc,210<AD k:=(u8 6).mono (fun _ Y=>KZ Y)
lemma K1{k:N}(Y:0<k):(AD k:R)^2<Q (10*(k:R)^3):=by
 have X:(1:R)<=k:=mod_cast Y;have W:=ul (by norm_num:(0:R)<=1) X 3
 have V:=ul (yK (AD k)) (E0 k).2 2
 calc
  _<=Q (3*(k:R)^3+1)^2:=V
  _=Q (6*(k:R)^3+2):=by rw[←u5];congr 1;ring
  _<_:=Real.exp_lt_exp.mpr (by norm_num at W;linarith)
lemma K0{k:N}(Y:0<k):0<=Z (Z (AD k:R))∧Z (Z (AD k:R))<=Z 4+3*Z (k:R):=by
 have X:(1:R)<=k:=mod_cast Y;have W:(0:R)<k:=mod_cast Y;have V:=ul (by norm_num:(0:R)<=1) X 3
 norm_num at V;have U:(0:R)<AD k:=mod_cast F6 k;have T:=uX (u1 _) (E0 k).1;have S:=uX U (E0 k).2;rw[zU] at T S;have P:1<=Z (AD k:R):=by linarith
 refine⟨uV P,?_⟩;have O:Z (AD k:R)<=4*(k:R)^3:=by linarith
 calc
  _<=Z (4*(k:R)^3):=uX (by linarith) O
  _=_:=by rw[uW (by norm_num) (pow_ne_zero 3 W.ne'),uZ];norm_num
lemma il:zg (fun k:N=>Z (Z (AD k:R))/k) zc (𝓝 0):=by
 have X:zg (fun k:N=>Z (k:R)/k) zc (𝓝 0):=by
  simpa only[y4,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (uE (R:=R))
 have W:zg (fun k:N=>Z 4/k+3*(Z (k:R)/k)) zc (𝓝 0):=by
  simpa using (xQ (Z 4)).add (X.const_mul 3)
 apply squeeze_zero' _ _ W
 · filter_upwards[u9 0] with k Y
   exact un (K0 Y).1 (yK k)
 · filter_upwards[u9 0] with k Y
   simpa only[add_div,ut] using uc (K0 Y).2 (yK k)
lemma O8(P:N->D)(X:∀k p,p∈P k->p.Prime){I:R}(W:1<=I)(V:∀ᶠ k in zc,C4 (CN (AD k))⊆P k):zg (fun k:N=>
   -Z (Hq (AD k) (P k) I)/k)
   zc (𝓝 0):=
 ix AD P X W IT V il
lemma O5{k r:N}[zG r]{C:R}(T:0<=C)(Y:Z (2*(r:R))<=Q (C*k)):(Bd r (Cp k:R):R)<=Q (2*(k:R)^3+C*k+3):=by
 have S:(1:R)<=r:=mod_cast jV.mpr (zG.ne r);have X:0<=Z (2*(r:R)):=uV (by linarith)
 have W:(Cp k:R)^2<=Q (2*(k:R)^3+2):=by
  calc
   _<=Q ((k:R)^3+1)^2:=ul (yK _) (KY k).2 2
   _=_:=by rw[←u5];congr 1;ring
 have V:(Cp k:R)^2*Z (2*(r:R))<=Q (2*(k:R)^3+2+C*k):=by
  calc
   _<=Q (2*(k:R)^3+2)*Q (C*k):=us W Y X (u1 _).le
   _=_:=(u4 _ _).symm
 have U:(Bd r (Cp k:R):R)<=(⌈Q (2*(k:R)^3+2+C*k)⌉₊:R):=by
  unfold Bd;exact_mod_cast Nat.ceil_le_ceil V
 calc
  _<=_:=U
  _<=Q (2*(k:R)^3+2+C*k+1):=Ki (by positivity)
  _=_:=by congr 1;ring
lemma Pe{k r zN:N}[zG r]{C:R}(Y:0<=C)(O:(C+20)*k+7<=(k:R)^3)(X:Z (2*(r:R))<=Q (C*k))(W:zN<=2^(20*k)):4*Bd r (Cp k:R)*zN<=AD k:=by
 have V:(2:R)<=Q 1:=by linarith[xz (1:R)]
 have U:(zN:R)<=Q (20*(k:R)):=by
  calc
   _<=(2:R)^(20*k):=mod_cast W
   _<=Q 1^(20*k):=ul (by norm_num) V _
   _=_:=by rw[←u5];congr 1;push_cast;ring
 have T:(4:R)<=Q 4:=by linarith[xz (4:R)]
 have S:=O5 Y X
 have P:(4:R)*Bd r (Cp k:R)*zN<=AD k:=by
  calc
   _<=Q 4*Q (2*(k:R)^3+C*k+3)*Q (20*(k:R)):=us (us T S (by positivity) (by positivity))
     U (by positivity) (by positivity)
   _=Q (2*(k:R)^3+(C+20)*k+7):=by
    rw[←u4,←u4];congr 1;ring
   _<=Q (3*(k:R)^3):=Real.exp_le_exp.mpr (by linarith)
   _<=_:=(E0 k).1
 exact_mod_cast P
lemma Pf{C:R}(V:0<=C){k:N}(Y:⌈C+27⌉₊<=k):(C+20)*k+7<=(k:R)^3:=by
 have X:C+27<=(k:R):=(y1 _).trans (by exact_mod_cast Y)
 have W:(1:R)<=k:=by linarith
 have U:=ub X (yK k);have T:=ub W (uk (k:R));nlinarith
lemma Pd{C:R}(Y:0<=C):∀ᶠ k:N in zc,∀r zN:N,0< r->Z (2*(r:R))<=Q (C*k)->zN<=2^(20*k)->4*Bd r (Cp k:R)*zN<=AD k:=by
 filter_upwards[u8 ⌈C+27⌉₊] with k X
 intro r zN W V U;let:zG r:=⟨W.ne'⟩;exact Pe Y (Pf Y X) V U
def A6{n:N}(x:Fin n->Fin n)(j:Fin n):N:=∑i,if x i=j then 1 else 0
lemma g1{n:N}(x:Fin n->Fin n):∑j,A6 x j=n:=by
 unfold A6;rw[zE];simp
lemma bT{n k:N}(x:Fin n->Fin n):(∑j:Fin n with j.val<k,A6 x j)=(univ.filter (fun i:Fin n=>(x i).val<k)).card:=by
 unfold A6;rw[zE];simp
lemma bV{n:N}(x:Fin n->Fin n):Bt (A6 x)↔∀k≤n,(univ.filter (fun i:Fin n=>(x i).val<k)).card<=k:=by
 simp only[Bt,bT]
def Kj{n:N}(r:Fin n):wf (Fin n->Fin n) where
 toFun x i:=(finCycle r).symm (x i)
 invFun x i:=finCycle r (x i)
 left_inv x:=by funext i;exact (finCycle r).apply_symm_apply (x i)
 right_inv x:=by funext i;exact (finCycle r).symm_apply_apply (x i)
lemma bU{n:N}(r:Fin n)(x:Fin n->Fin n):A6 (Kj r x)=Ib r (A6 x):=by
 funext j;simp only[A6,Kj,Equiv.coe_fn_mk,Ib,Equiv.symm_apply_eq]
def KL(n:N):R:=((univ.filter (fun x:Fin n->Fin n=>Bt (A6 x))).card:R)/(n:R)^n
lemma iP{n:N}(Y:0<n):1/(n:R)<=KL n:=by
 have h:=jj (univ:ze (Fin n->Fin n)) Kj (fun _=>1) (fun x=>Bt (A6 x)) (fun _ _=>by simp) (fun _ _=>z8) (fun _ _ _=>rfl) ?_
 · have X:(0:R)<n:=mod_cast Y
   have W:(0:R)<(n:R)^n:=zB X n;apply (ux X W).mpr
   simpa only[KL,zu,zk,uv] using (show (n:R)^n<=n*((univ.filter (fun x:Fin n->Fin n=>Bt (A6 x))).card:R) by
     simpa using h)
 · intro x _
   obtain⟨r,V⟩:=Ve Y (A6 x) (g1 x);exact⟨r,by rw[bU];exact V⟩
lemma bk{n:N}(Y:0<n):Z (n.factorial:R)<=((n:R)+1)*Z n-n+1:=by
 induction n with
 | zero=> omega
 | succ n ih=>
  by_cases U:n=0
  · subst n;norm_num
  · have Y:0<n:=ww U
    have W:(0:R)<n:=mod_cast Y;have X:(0:R)<(n:R)+1:=by positivity
    have P:=ih Y;have V:=one_sub_inv_le_log_of_pos (up X W);rw[uY X.ne' W.ne'] at V
    have O:1<=((n:R)+1)*(Z ((n:R)+1)-Z n):=by
     have T:=ua V X.le
     have S:((n:R)+1)*(1-(((n:R)+1)/n)⁻¹)=1:=by
      field_simp;ring
     rwa [S] at T
    rw[jJ,yY,uW (by positivity)
     (by exact_mod_cast jB n)]
    push_cast;nlinarith
lemma cg{Y:R}(W:0<Y){n:N}(V:0<n):Q (-(n:R)*(Y-1-Z Y))/(Q 1*(n:R)^2)<=Q (-Y*n)*(Y*n)^n/n.factorial/n:=by
 have X:(0:R)<n:=mod_cast V;have U:(0:R)<n.factorial:=mod_cast wv n;have T:0<Q (-(n:R)*(Y-1-Z Y))/(Q 1*(n:R)^2):=by positivity
 have S:0<Q (-Y*n)*(Y*n)^n/n.factorial/n:=by
  positivity
 apply (u6 T S).mp;rw[uY (u1 _).ne' (by positivity),uW (u1 _).ne' (zB X 2).ne',zU,zU,uZ,uY (by positivity) X.ne',uY (by positivity) U.ne',uW (u1 _).ne' (zB (uq W X) n).ne',zU,uZ,uW W.ne' X.ne']
 have P:=bk V;push_cast;nlinarith
def EM{α β:Type*}[zd α][zj β](wQ:α->R)(bin:α->β)(j:β):R:=∑p with bin p=j,wQ p
lemma Wy{ι α β:Type*}[zd ι][zj ι][zd α][zd β][zj β](wQ:α->R)(bin:α->β)(y:ι->β):(∑x:ι->α with (fun i=>bin (x i))=y,∏i,wQ (x i))=∏i,EM wQ bin (y i):=by
 simp only[EM,uR];rw[jD];apply uH rfl;intro x _;rw[Fintype.prod_ite_zero];simp only[funext_iff]
lemma Wx{ι α β:Type*}[zd ι][zj ι][zd α][zd β][zj β](wQ:α->R)(bin:α->β)(gQx:(ι->β)->Prop)[zs gQx]:(∑x:ι->α with gQx (fun i=>bin (x i)),∏i,wQ (x i))=∑y:ι->β with gQx y,∏i,EM wQ bin (y i):=by
 simp_rw[←Wy];symm;simpa only[zH,zq,xj] using yd (univ:ze (ι->α)) (univ.filter gQx) (fun x i=>bin (x i)) (fun x=>∏i,wQ (x i))
lemma Ww{n:N}{α:Type*}[zd α](wQ:α->R)(bin:α->Fin n):(∑x:Fin n->α with Bt (A6 (fun i=>bin (x i))),∏i,wQ (x i))=∑y:Fin n->Fin n with Bt (A6 y),∏i,EM wQ bin (y i):=Wx wQ bin (fun y=>Bt (A6 y))
lemma OX{n:N}(x:Fin n->Fin n)(X:Bt (A6 x))(i:Fin n):i<=x (wp x i):=by
 by_contra h;have W:x (wp x i)< i:=uB h;have Y:=(Tuple.lt_card_lt_iff_apply_lt_of_monotone (j:=i) (a:=i) (ju x)).mpr W
 have V:(univ.filter (fun j=>x (wp x j)< i)).card=(univ.filter (fun j=>x j< i)).card:=by
  simpa using Equiv.sum_comp (wp x) (fun j=>if x j< i then (1:N) else 0)
 have U:=(bV x).mp X i.val i.isLt.le;change i.val<(univ.filter (fun j=>x (wp x j)< i)).card at Y;rw[V] at Y;simp only[Fin.lt_def] at Y;omega
lemma OW{n:N}(x:Fin n->Fin n)(Y:Bt (A6 x))(a:Fin n->R)(X:∀j,0<=a j)(W:zx a):(∏j,a j)<=∏i,a (x i):=by
 calc
  _<=∏i,a (x (wp x i)):=uL (fun j _=>X j) (fun i _=>W (OX x Y i))
  _=_:=Equiv.prod_comp (wp x) (fun i=>a (x i))
lemma Wv{n:N}(W:0<n){α:Type*}[zd α](wQ:α->R)(bin:α->Fin n)(a:Fin n->R)(Y:∀j,0<=a j)(U:zx a)(T:∀j,a j<=EM wQ bin j):((n:R)^n/n)*(∏j,a j)<=∑x:Fin n->α with Bt (A6 (fun i=>bin (x i))),∏i,wQ (x i):=by
 have X:(0:R)<n:=mod_cast W;have S:(0:R)<(n:R)^n:=zB X n;have V:=iP W;unfold KL at V
 have P:(n:R)^n/n<=((univ.filter (fun y:Fin n->Fin n=>Bt (A6 y))).card:R):=by
  apply (ug X).mpr;simpa only[zu] using (ux X S).mp V
 rw[Ww]
 calc
  _<=((univ.filter (fun y:Fin n->Fin n=>Bt (A6 y))).card:R)*(∏j,a j):=ub P (uM (fun j _=>Y j))
  _=∑y:Fin n->Fin n with Bt (A6 y),∏j,a j:=by simp
  _<=_:=by
   apply uI;intro y O;exact (OW y (zH.mp O).2 a Y U).trans (uL (fun i _=>Y (y i)) (fun i _=>T (y i)))
def Cn(A B:R)(j:N):R:=Z ((A+B*2^(j+1))/(A+B*2^j))
lemma bn{x:R}(Y:0<=x)(W:x<=1):x*Z 2<=Z (1+x):=by
 have h:=strictConcaveOn_log_Ioi.concaveOn.2 (show (1:R)∈wi 0 by norm_num)
  (show (2:R)∈wi 0 by norm_num)
  (show 0<=1-x by linarith) Y (by ring:1-x+x=1)
 simp only[z1,log_one,zl,zT] at h;have X:(1-x)*1+x*2=1+x:=by ring
 rw[X] at h;exact h
lemma KM{A B:R}(Y:0<=A)(X:0<B)(j:N):Cn A B j=Z (1+1/(1+(A/B)/(2:R)^j)):=by
 have W:(0:R)<2^j:=by positivity
 have V:0<A+B*2^j:=by positivity
 have U:0<1+(A/B)/(2:R)^j:=by positivity
 unfold Cn;congr 1;rw[zw];field_simp;ring
lemma IN{A B:R}(Y:0<=A)(X:0<B)(j:N):Z 2/(1+(A/B)/(2:R)^j)<=Cn A B j:=by
 rw[KM Y X]
 have W:1<=1+(A/B)/(2:R)^j:=by
  have h:0<=(A/B)/(2:R)^j:=by positivity
  linarith
 have V:0<=1/(1+(A/B)/(2:R)^j):=by positivity
 have U:1/(1+(A/B)/(2:R)^j)<=1:=(uD (by positivity)).mpr W
 simpa only[zK,uu,uv,zu,zk] using bn V U
lemma KN{A B:R}(Y:0<=A)(X:0<B)(j:N):0<Cn A B j:=(up (uU (by norm_num:(1:R)<2)) (by positivity)).trans_le
  (IN Y X j)
lemma iX{A B:R}(Y:0<=A)(X:0<B):zx (Cn A B):=by
 intro i j W;rw[KM Y X,KM Y X];have V:(2:R)^i<=2^j:=um (by norm_num) W
 have U:(A/B)/(2:R)^j<=(A/B)/(2:R)^i:=ud (un Y X.le) (by positivity) V
 have T:1/(1+(A/B)/(2:R)^i)<=1/(1+(A/B)/(2:R)^j):=uf (by positivity) (by linarith)
 exact uX (by positivity) (by linarith)
lemma OJ{K:R}(Y:0<=K)(m:N):(∑j∈zf m,Z (1+K/(2:R)^j))<=m*Z (1+K):=by
 calc
  _<=∑_j∈zf m,Z (1+K):=by
   apply uI;intro j _;apply uX (by positivity)
   have X:(1:R)<=2^j:=uo (by norm_num)
   have h:K/(2:R)^j<=K:=by
    apply (ug (by positivity)).mpr
    nlinarith
   linarith
  _=_:=by simp
lemma jf{K:R}(W:0<=K){J:N}(Y:K<=(2:R)^J)(m:N):(∑j∈zf m,Z (1+K/(2:R)^(J+j)))<=2:=by
 have X:(∑j∈zf m,((1:R)/2)^j)<=2:=by
  have h:=x5 (m:=0) (n:=m) (by norm_num:(0:R)<=1/2) (by norm_num:(1:R)/2<1)
  norm_num at h ⊢;exact h
 apply ur _ X;apply uI;intro j _;have V:=uT (show 0<1+K/(2:R)^(J+j) by positivity)
 have U:K/(2:R)^(J+j)<=((1:R)/2)^j:=by
  calc
   _<=(2:R)^J/2^(J+j):=uc Y (by positivity)
   _=_:=by
    rw[zJ,div_mul_eq_div_div,div_self (by positivity),div_pow,z9]
 linarith
lemma OI{K:R}(Y:0<=K){J:N}(X:K<=(2:R)^J)(n:N):(∑j∈zf n,Z (1+K/(2:R)^j))<=J*Z (1+K)+2:=by
 by_cases W:n<=J
 · have V:0<=Z (1+K):=uV (by linarith)
   have U:(n:R)<=J:=mod_cast W;have h:=OJ Y n;have T:=ub U V;linarith
 · have S:J<=n:=by omega
   rw[show n=J+(n-J) by omega,xP]
   exact uj (OJ Y J) (jf Y X (n-J))
lemma je{K:R}(Y:0<=K){J:N}(X:K<=(2:R)^J)(n:N):(∏j∈zf n,(1+K/(2:R)^j))<=Q (J*Z (1+K)+2):=by
 apply (u6 (uO (fun j _=>by positivity)) (u1 _)).mp
 rw[log_prod (fun j _=>by positivity),zU]
 exact OI Y X n
lemma iY{A B:R}(Y:0<=A)(X:0<B){J:N}(V:A/B<=(2:R)^J)(n:N):Z 2^n*Q (-(J:R)*Z (1+A/B)-2)<=∏j∈zf n,Cn A B j:=by
 have U:0<=A/B:=un Y X.le;have T:0<∏j∈zf n,(1+(A/B)/(2:R)^j):=uO (fun j _=>by positivity)
 have W:0<=Z (2:R):=uV (by norm_num)
 calc
  _=Z 2^n/Q (J*Z (1+A/B)+2):=by
   rw[show -(J:R)*Z (1+A/B)-2=-(J*Z (1+A/B)+2) by ring,zM]
   rfl
  _<=Z 2^n/(∏j∈zf n,(1+(A/B)/(2:R)^j)):=ud (zQ W n) T (je U V n)
  _=∏j∈zf n,Z 2/(1+(A/B)/(2:R)^j):=by
   rw[xe,xu,card_range]
  _<=_:=uL (fun j _=>un W (by positivity))
   (fun j _=>IN Y X j)
lemma jd{n:N}(U:0<n){α:Type*}[zd α](wQ:α->R)(bin:α->Fin n){A B I:R}(X:0<=A)(W:0<B)(V:0<=I){J:N}(T:A/B<=(2:R)^J)(S:∀j,I*Cn A B j.val<=EM wQ bin j):((n:R)^n/n)*(I*Z 2)^n*Q (-(J:R)*Z (1+A/B)-2)<=∑x:Fin n->α with Bt (A6 (fun i=>bin (x i))),∏i,wQ (x i):=by
 have P:(I*Z 2)^n*Q (-(J:R)*Z (1+A/B)-2)<=∏j:Fin n,I*Cn A B j.val:=by
  rw[zX,xu,xa,wd,Fin.prod_univ_eq_prod_range (Cn A B) n,z5];simpa only[uw] using ua (iY X W T n) (zQ V n)
 have O:=Wv U wQ bin (fun j=>I*Cn A B j.val) (fun j=>ue V (KN X W j.val).le) (fun i j M=>ua (iX X W M) V) S;apply ur ?_ O;simpa only[uw] using ua P (by positivity:0<=(n:R)^n/n)
end V859
end
section
namespace V859
open Finset Real
lemma IA{I:R}{p:N}(L:1<=I)(K:I<=2)(V:p.Prime):0<=Am I p/I-1/(p:R)∧Am I p/I-1/(p:R)<=1/((p:R)*((p:R)-1)):=by
 have J:(2:R)<=p:=mod_cast V.two_le;have U:(0:R)<p:=by linarith
 have T:0<(p:R)-1:=by linarith
 have X:0< I:=by linarith
 have W:=le_log_one_add_of_nonneg (un X.le T.le);have S:0<2*(p:R)+I-2:=by linarith
 have P:2*(I/((p:R)-1))/(I/((p:R)-1)+2)=2*I/(2*(p:R)+I-2):=by
  field_simp;ring
 rw[P] at W
 have O:I/(p:R)<=Am I p:=by
  apply ur _ W;apply (ux U S).mpr;nlinarith
 have M:Am I p<=I/((p:R)-1):=by
  have h:=uT (by positivity:0<1+I/((p:R)-1))
  unfold Am;linarith
 constructor
 · apply yD.mpr
   apply (uh X).mpr;simpa only[one_div_mul_eq_div] using O
 · calc
    _<=(I/((p:R)-1))/I-1/(p:R):=x6 (uc M X.le) _
    _=_:=by field_simp;ring
lemma KJ{f:N->R}(Y:∀n,2<=n->f n<=1/((n:R)*((n:R)-1))){zN:N}(U:1<=zN)(m:N):(∑n∈zf m,f (n+(zN+1)))<=1/(zN:R)-1/((zN:R)+m):=by
 induction m with
 | zero=> simp
 | succ m ih=>
   rw[sum_range_succ];have X:0<(zN:R)+m:=mod_cast (by omega:0<zN+m)
   have W:=Y (m+(zN+1)) (by omega)
   have V:1/(((m+(zN+1):N):R)*(((m+(zN+1):N):R)-1))=1/((zN:R)+m)-1/((zN:R)+(m+1)):=by
    calc
     _=1/(((zN:R)+m+1)*((zN:R)+m)):=by
      congr 1;push_cast;ring
     _=_:=by
      field_simp[X.ne',(by linarith:(zN:R)+m+1≠0)]
      ring
   rw[V] at W;push_cast;linarith
lemma ig{f:N->R}(Y:∀n,0<=f n)(X:∀n,2<=n->f n<=1/((n:R)*((n:R)-1))):Summable f:=by
 have W:Summable (fun n=>f (n+2)):=by
  apply summable_of_sum_range_le (c:=1) (fun n=>Y _);intro m;have h:=KJ X (zN:=1) (by omega) m
  norm_num only[yW,one_div_one] at h;exact h.trans (sub_le_self _ (by positivity))
 exact (summable_nat_add_iff 2).mp W
lemma iN{f:N->R}(Y:∀n,0<=f n)(X:∀n,2<=n->f n<=1/((n:R)*((n:R)-1))){zN:N}(W:1<=zN):(∑' n:N,f (n+(zN+1)))<=1/(zN:R):=by
 apply Real.tsum_le_of_sum_range_le (fun n=>Y _);intro m;exact (KJ X W m).trans (sub_le_self _ (by positivity))
def BN(I:R)(p:N):R:=if p.Prime then Am I p/I-1/(p:R) else 0
lemma Kp{I:R}(W:1<=I)(V:I<=2):(∀p,0<=BN I p)∧∀p,2<=p->BN I p<=1/((p:R)*((p:R)-1)):=by
 constructor
 · intro p
   by_cases Y:p.Prime
   · simpa only[BN,zn Y] using (IA W V Y).1
   · simp only[BN,zp Y,z7]
 · intro p U
   by_cases Y:p.Prime
   · simpa only[BN,zn Y] using (IA W V Y).2
   · simp only[BN,zp Y]
     have T:(2:R)<=p:=mod_cast U;exact one_div_nonneg.mpr (ue (yK p) (by linarith))
lemma ie{I:R}(X:1<=I)(W:I<=2):Summable (BN I):=ig (Kp X W).1 (Kp X W).2
def GJ(I:R):R:=PrimeMertens.M+∑' p:N,BN I p
def Ad:R:=Ao+2
lemma BZ:0<Ad:=by
 unfold Ad;linarith[C2]
lemma da{I:R}(W:1<=I)(V:I<=2){zN:N}(U:1<=zN):|(∑p∈zf (zN+1),BN I p) -∑' p:N,BN I p|<=1/(zN:R):=by
 have X:=Kp W V;have O:=(ie W V).sum_add_tsum_nat_add (zN+1);have T:=iN X.1 X.2 U;have S:0<=∑' n:N,BN I (n+(zN+1)):=tsum_nonneg (fun n=>X.1 _);have P:(∑p∈zf (zN+1),BN I p) -∑' p:N,BN I p=-(∑' n:N,BN I (n+(zN+1))):=by linarith
 rw[P,abs_neg,xF S];exact T
lemma Oo{f:N->R}(X:f 0=0)(zN:N):(∑p∈Ioc 0 zN,f p)=∑p∈zf (zN+1),f p:=by
 apply sum_subset
 · intro p Y
   simp only[Finset.mem_Ioc,yn] at Y ⊢;omega
 · intro p Y W
   have U:=yn.mp Y
   have V:p=0:=by
    simp only[Finset.mem_Ioc] at W;omega
   simpa only[V] using X
def Dw(I x:R):R:=∑p∈(Ioc 0 ⌊x⌋₊).filter yQ,Am I p/I
lemma du(I x:R):Dw I x=B0 x+∑p∈zf (⌊x⌋₊+1),BN I p:=by
 have W:B0 x=∑p∈zf (⌊x⌋₊+1),if p.Prime then 1/(p:R) else 0:=by
  unfold B0;rw[uR];exact Oo (by norm_num) _
 have V:Dw I x=∑p∈zf (⌊x⌋₊+1),if p.Prime then Am I p/I else 0:=by
  unfold Dw;rw[uR];exact Oo (by norm_num) _
 rw[W,V,←uP];apply uH rfl;intro p _;by_cases X:p.Prime
 · simp only[BN,zn X]
   ring
 · simp only[BN,zp X,zO]
lemma NG{I v:R}(U:1<=I)(T:I<=2)(X:Z 2<=v):|Dw I (Q v)-Z v-GJ I|<=Ad/v:=by
 have S:0<v:=(uU (by norm_num:(1:R)<2)).trans_le X
 have P:2<=Q v:=(u0 (by norm_num:(0:R)<2)).mp X
 have H:=Nat.div_two_lt_floor (by linarith:1<=Q v)
 have W:(0:R)<⌊Q v⌋₊:=by linarith[u1 v]
 have O:1<=⌊Q v⌋₊:=by
  have:0<⌊Q v⌋₊:=mod_cast W;omega
 have L:=da U T O;have V:=Hz P;rw[zU] at V
 have K:1/(⌊Q v⌋₊:R)<=2/v:=by
  apply (ux W S).mpr;linarith[xz v]
 rw[du,GJ];have J:B0 (Q v)+(∑p∈zf (⌊Q v⌋₊+1),BN I p)-Z v -(PrimeMertens.M+∑' p:N,BN I p)=(B0 (Q v)-Z v-PrimeMertens.M)+((∑p∈zf (⌊Q v⌋₊+1),BN I p) -∑' p:N,BN I p):=by ring
 rw[J]
 calc
  _<=|B0 (Q v)-Z v-PrimeMertens.M|+|(∑p∈zf (⌊Q v⌋₊+1),BN I p) -∑' p:N,BN I p|:=abs_add_le _ _
  _<=Ao/v+2/v:=uj V (L.trans K)
  _=_:=by unfold Ad;ring
def BG(I u v:R):R:=∑p∈Af u v,Am I p/I
lemma dw{u v:R}(X:u<=v)(I:R):BG I u v=Dw I (Q v)-Dw I (Q u):=by
 have h:=sum_Ioc_consecutive (fun p:N=>if p.Prime then Am I p/I else 0) (wH ⌊Q u⌋₊) (Nat.floor_mono (yk.mpr X));simp only[←uR] at h;unfold BG Af Dw;linarith
lemma FX{I u v:R}(U:1<=I)(T:I<=2)(W:Z 2<=u)(X:u<=v):|BG I u v-Z (v/u)|<=2*Ad/u:=by
 have V:0<u:=(uU (by norm_num:(1:R)<2)).trans_le W
 have S:0<v:=V.trans_le X;have P:=NG U T W;have O:=NG U T (W.trans X);rw[dw X,uY S.ne' V.ne'];have M:Dw I (Q v)-Dw I (Q u) -(Z v-Z u)=(Dw I (Q v)-Z v-GJ I) -(Dw I (Q u)-Z u-GJ I):=by ring
 rw[M]
 calc
  _<=|Dw I (Q v)-Z v-GJ I|+|Dw I (Q u)-Z u-GJ I|:=abs_sub _ _
  _<=Ad/v+Ad/u:=uj O P
  _<=Ad/u+Ad/u:=uj (ud BZ.le V X) zo
  _=_:=by ring
lemma dy{I:R}(X:1<=I)(W:I<=2)(u v:R):0<=BG I u v:=by
 apply uN;intro p V;have h:=(IA X W (As.mp V).1).1;linarith[show 0<=1/(p:R) by positivity]
lemma dx{I u v z:R}(W:1<=I)(V:I<=2)(U:v<=z):BG I u v<=BG I u z:=by
 apply uJ
 · intro p Y
   obtain⟨Y,T,S⟩:=As.mp Y;exact As.mpr ⟨Y,T,S.trans U⟩
 · intro p Y _
   have h:=(IA W V (As.mp Y).1).1;linarith[show 0<=1/(p:R) by positivity]
lemma NH{I u w:R}(T:1<=I)(S:I<=2)(P:Z 2<=u)(X:0<w)(V:w<=u)(K:8*Ad<=w):w/(4*u)<=BG I u (u+w)∧BG I u (u+w)<=5*w/(4*u):=by
 have U:0<u:=X.trans_le V;obtain⟨_,O,J⟩:=EQ X V;have H:w/(2*u)<=Z (1+w/u):=(ud X.le (add_pos U X) (by linarith:u+w<=2*u)).trans O
 have G:2*Ad/u<=w/(4*u):=by
  calc
   _<=(w/4)/u:=uc (by linarith) U.le
   _=_:=by ring
 have W:=FX T S P (by linarith:u<=u+w)
 have M:(u+w)/u=1+w/u:=by field_simp
 rw[M] at W;have F:=(yE.mp W).1;have E:=(yE.mp W).2;constructor
 · have L:w/(2*u)-w/(4*u)=w/(4*u):=by ring
   linarith
 · have L:w/u+w/(4*u)=5*w/(4*u):=by ring
   linarith
lemma bM{a b s h Ax:R}(U:0<=a)(T:a<=s)(Y:0<s)(X:0<h)(W:|a-b|<=Ax)(S:|s-h|<=Ax):|a/s-b/h|<=2*Ax/h:=by
 have O:0<=Ax:=(abs_nonneg _).trans W;have V:0<=a/s:=un U Y.le;have M:a/s<=1:=(uD Y).mpr T
 have P:a/s-b/h=((a-b)-(a/s)*(s-h))/h:=by
  field_simp;ring
 rw[P,abs_div,abs_of_pos X];apply uc _ X.le
 calc
  _<=|a-b|+|(a/s)*(s-h)|:=abs_sub _ _
  _=|a-b|+(a/s)*|s-h|:=by rw[abs_mul,xF V]
  _<=Ax+(a/s)*Ax:=uj W (ua S V)
  _<=2*Ax:=by nlinarith
lemma dv{I u w v:R}(X:1<=I)(W:I<=2)(U:Z 2<=u)(V:0<w)(T:w<=u)(P:8*Ad<=w)(O:u<=v)(M:v<=u+w):|BG I u v/BG I u (u+w) -Z (v/u)/Z (1+w/u)|<=8*Ad/w:=by
 have d9:=BZ;have L:0<u:=V.trans_le T;obtain⟨K,J,_⟩:=EQ V T;have H:w/(2*u)<=Z (1+w/u):=(ud V.le (add_pos L V) (by linarith:u+w<=2*u)).trans J
 have G:=(NH X W U V T P).1;have F:0<BG I u (u+w):=(by positivity:0<w/(4*u)).trans_le G
 have S:=FX X W U (by linarith:u<=u+w)
 have E:(u+w)/u=1+w/u:=by field_simp
 rw[E] at S;have h:=bM (dy X W u v) (dx X W M) F K (FX X W U O) S
 calc
  _<=2*(2*Ad/u)/Z (1+w/u):=h
  _<=2*(2*Ad/u)/(w/(2*u)):=ud (by positivity) (by positivity) H
  _=_:=by field_simp;ring
lemma NI{I u w v:R}(X:0< I):BG I u v/BG I u (u+w)=∑p∈Af u v,BT I u (u+w) p:=by
 unfold BG BT;simp only[←zD];exact div_div_div_cancel_right₀ X.ne' _ _
lemma dp{u v z:R}(V:v<=z):(Af u z).filter (fun p:N=>Z (p:R)<=v)=Af u v:=by
 ext p;simp only[zH,As];constructor
 · exact fun ⟨⟨X,W,_⟩,Y⟩=>⟨X,W,Y⟩
 · exact fun ⟨X,W,Y⟩=>⟨⟨X,W,Y.trans V⟩,Y⟩
lemma dg{I u w v:R}(W:1<=I)(V:I<=2)(U:Z 2<=u)(T:0<w)(S:w<=u)(P:8*Ad<=w)(O:u<=v)(X:v<=u+w):|(∑p∈(Af u (u+w)).filter (fun p:N=>Z (p:R)<=v),BT I u (u+w) p) -Z (v/u)/Z (1+w/u)|<=8*Ad/w:=by
 rw[dp X,←NI (by linarith:0< I)]
 exact dv W V U T S P O X
lemma gN{zN M:N}(Y:1<=zN):(∑p∈Ioc zN M,1/((p:R)*((p:R)-1)))<=1/(zN:R):=by
 have X:Ioc zN M=Ico (zN+1) (M+1):=by
  ext p;simp only[Finset.mem_Ioc,Finset.mem_Ico];omega
 rw[X,sum_Ico_eq_sum_range];have h:=KJ (f:=fun p=>1/((p:R)*((p:R)-1))) (fun _ _=>zo) Y ((M+1)-(zN+1));have W:=h.trans (sub_le_self _ (by positivity))
 simpa only[jq] using W
lemma bO{α:Type*}[zj α](P:ze α)(n:N)(w:α->R)(F:ze α->R){M:R}(X:M≠0):M^n/(n.factorial:R)*(∑x∈univ.filter (yM:(Fin n->P)->Prop),(∏i,w (x i).val/M)*F (AB x))=∑T∈P.powerset.filter (fun T=>T.card=n),(∏p∈T,w p)*F T:=by
 have Y (x:Fin n->P):(∏i,w (x i).val/M)=(∏i,w (x i).val)/M^n:=by
  rw[xe];simp
 simp_rw[Y,xo];rw[←zD,KH];have W:(n.factorial:R)≠0:=mod_cast jB n;field_simp
lemma Kw{P:D}(W:∀p∈P,p.Prime){I:R}(S:0< I):Ab P I ∅=Q (-(∑p∈P,Am I p)):=by
 have U (p:N) (Y:p∈P):(p:R)≠0:=by
  exact_mod_cast (W p Y).ne_zero
 have V (p:N) (Y:p∈P):0<(p:R)-1:=by
  have h:(1:R)<p:=mod_cast (W p Y).one_lt;linarith
 have T (p:N) (Y:p∈P):0<1+I/((p:R)-1):=by
  exact add_pos_of_pos_of_nonneg yH (un S.le (V p Y).le)
 unfold Ab Ak AJ;simp only[Finset.notMem_empty,xh,card_empty,pow_zero,zk];rw[←xe,zM,exp_sum,←prod_inv_distrib];apply uK rfl;intro p Y;rw[Am,u3 (T p Y)];have O:=(V p Y).ne'
 have M:1+(I-1)/(p:R)≠0:=by
  have L:1+(I-1)/(p:R)=((p:R)-1+I)/p:=by field_simp[U p Y];ring
  rw[L];exact (up (by linarith[V p Y]) (by exact_mod_cast (W p Y).pos)).ne'
 rw[←zK];apply (div_eq_div_iff M (T p Y).ne').mpr;field_simp[U p Y,O];ring
lemma Kx{P T:D}(X:∀p∈P,p.Prime)(W:T⊆P)(I:R):Ab P I T=Ab P I ∅*∏p∈T,I/((p:R)-1):=by
 rw[NU X W rfl];simp only[Ab,card_empty,pow_zero,zk,CL,xe,xu,z9];ring
lemma eW{P:D}(V:∀p∈P,p.Prime){I:R}(S:0< I)(n:N)(w:N->R)(F:D->R)(O:∀p∈P,0<=w p)(M:∀p∈P,w p<=I/((p:R)-1))(L:∀T∈P.powerset.filter (fun T=>T.card=n),0<=F T)(K:0<∑p∈P,w p):Q (-(∑p∈P,Am I p))*(∑p∈P,w p)^n/(n.factorial:R)*(∑x∈univ.filter (yM:(Fin n->P)->Prop),(∏i,w (x i).val/(∑p∈P,w p))*F (AB x))<=
   ∑T∈P.powerset.filter (fun T=>T.card=n),Ab P I T*F T:=by
 have J:=bO P n w F K.ne'
 calc
  _=Q (-(∑p∈P,Am I p))*((∑p∈P,w p)^n/(n.factorial:R)*(∑x∈univ.filter (yM:(Fin n->P)->Prop),(∏i,w (x i).val/(∑p∈P,w p))*F (AB x))):=by ring
  _=Q (-(∑p∈P,Am I p))*(∑T∈P.powerset.filter (fun T=>T.card=n),(∏p∈T,w p)*F T):=by
   rw[J]
  _<=_:=by
   rw[uQ];apply uI;intro T U;have X:=ym.mp (zH.mp U).1;rw[Kx V X,Kw V S];rw[←uw];apply ub _ (L T U);apply ua _ (u1 _).le;exact uL (fun p W=>O p (X W)) (fun p W=>M p (X W))
lemma EB{I:R}{p:N}(X:0< I)(W:p.Prime):0<=Am I p∧Am I p<=I/((p:R)-1):=by
 have V:0<(p:R)-1:=by
  have h:(1:R)<p:=mod_cast W.one_lt;linarith
 have U:0< I/((p:R)-1):=up X V;constructor
 · exact uV (by linarith)
 · have h:=uT (by linarith:0<1+I/((p:R)-1))
   simpa only[Am,x8] using h
lemma eV{P:D}(X:∀p∈P,p.Prime){I:R}(W:0< I)(n:N)(F:D->R)(U:∀T∈P.powerset.filter (fun T=>T.card=n),0<=F T)(S:0<∑p∈P,Am I p):Q (-(∑p∈P,Am I p))*(∑p∈P,Am I p)^n/(n.factorial:R)*(∑x∈univ.filter (yM:(Fin n->P)->Prop),(∏i,Am I (x i).val/(∑p∈P,Am I p))*F (AB x))<=∑T∈P.powerset.filter (fun T=>T.card=n),Ab P I T*F T:=
 eW X W n (Am I) F (fun p V=>(EB W (X p V)).1) (fun p V=>(EB W (X p V)).2) U S
lemma WE{α:Type*}[zd α](w:α->R)(gQx Keep:α->Prop)[zs gQx][zs Keep](Y:∀x,0<=w x)(X:∑x,w x=1){b c:R}(S:(∑x,w x*(if gQx x then 0 else 1))<=b)(P:(∑x,w x*(if Keep x then 0 else 1))<=c):1-b-c<=∑x∈univ.filter (fun x=>Keep x∧gQx x),w x:=by
 have W (x:α):w x<=(if Keep x∧gQx x then w x else 0)+w x*(if gQx x then 0 else 1)+w x*(if Keep x then 0 else 1):=by
  by_cases V:gQx x<;> by_cases U:Keep x<;> simp[V,U,Y x]
 have T:=uI (fun x (_:x∈(univ:ze α))=>W x);rw[uP,uP,X,←uR] at T;linarith
lemma WH{α:Type*}[zd α][zj α](n:N)(w:α->R)(gQx:(Fin n->α)->Prop)[zs gQx]{a b:R}(T:0<=a)(V:∀y,0<=w y)(U:∑y,w y=1)(S:∀y,w y<=a)(P:(∑x:Fin n->α,Au (fun _=>w) x*(if gQx x then 0 else 1))<=b):1-b-(n:R)^2*a<=∑x∈univ.filter (fun x:Fin n->α=>yM x∧gQx x),Au (fun _=>w) x:=by
 apply WE (Au (fun _=>w)) gQx yM (Et (fun _=>V)) (Fo _ (fun _=>U)) P
 have O (x:Fin n->α):(if yM x then (0:R) else 1)=(if ∃i j:Fin n,i≠j∧x i=x j then 1 else 0):=by
  by_cases Y:yM x
  · have M:¬∃i j:Fin n,i≠j∧x i=x j:=by
     rintro ⟨i,j,X,W⟩;exact X (Y W)
    simp[Y,M]
  · obtain⟨i,j,W,X⟩:=Function.not_injective_iff.mp Y
    simp[Y,show ∃i j:Fin n,i≠j∧x i=x j from ⟨i,j,X,W⟩]
 simp_rw[O];exact JG n w T V U S
def Dv{P:D}{n:N}(I:R)(x:Fin n->P):R:=Au (fun _ p=>Am I p.val/∑q∈P,Am I q) x
lemma c3{P:D}{I:R}(X:0<∑p∈P,Am I p)(n:N):(∑x:Fin n->P,Dv I x)=1:=by
 apply Fo;intro i;rw[←zD];simp only[xT];exact div_self X.ne'
lemma eZ{P:D}(V:∀p∈P,p.Prime){I:R}(U:0< I)(n:N)(gQx:D->Prop)[zs gQx](X:0<∑p∈P,Am I p){jn jo:R}(M:0<=jn)(L:∀p∈P,Am I p/(∑q∈P,Am I q)<=jn)(K:(∑x:Fin n->P,Dv I x*(if gQx (AB x) then 0 else 1))<=jo):Q (-(∑p∈P,Am I p))*(∑p∈P,Am I p)^n/(n.factorial:R)*(1-jo-(n:R)^2*jn)<=
   ∑T∈P.powerset.filter (fun T=>T.card=n∧gQx T),Ab P I T:=by
 let w:P->R:=fun p=>Am I p.val/∑q∈P,Am I q;have J (p:P):0<=w p:=un (EB U (V p.val p.property)).1 X.le
 have H:∑p,w p=1:=by
  simp only[w,←zD,xT];exact div_self X.ne'
 have G:=WH n w (fun x=>gQx (AB x)) M J H (fun p=>L p.val p.property) K;have O:=eV V U n (fun T=>if gQx T then 1 else 0) (fun T _=>by split_ifs<;> norm_num) X
 have F:(∑x∈univ.filter (yM:(Fin n->P)->Prop),(∏i,Am I (x i).val/(∑p∈P,Am I p))*(if gQx (AB x) then 1 else 0))=∑x∈univ.filter (fun x:Fin n->P=>yM x∧gQx (AB x)),Au (fun _=>w) x:=by
  simp only[uR,w,Au,zI,zk,zl,ite_and]
 rw[F] at O;have E:0<=Q (-(∑p∈P,Am I p))*(∑p∈P,Am I p)^n/(n.factorial:R):=by positivity
 have h:=(ua G E).trans O;simpa only[uR,zI,zk,zl,ite_and] using h
lemma db{I v Y:R}(W:1<=I)(V:I<=2)(U:Z 2<=v)(T:0<Y)(S:8*Ao<=Y*v):(∑p∈Af v ((1+Y)*v),Am I p)<=5*Y:=by
 calc
  _<=∑p∈Af v ((1+Y)*v),4*(1/(p:R)):=by
   apply uI;intro p P;simpa only[z2] using (FU W V (As.mp P).1).2
  _=4*A7 v ((1+Y)*v):=by rw[←uQ];rfl
  _<=_:=by
   have h:=dm U T S;linarith
lemma NW{I v Y:R}(U:1<=I)(S:I<=2)(O:Z 2<=v)(M:0<Y)(H:Y<=1)(L:8*Ao<=Y*v)(n:N)(gQx:D->Prop)[zs gQx]{jo l:R}(F:0<=l)(E:l<=1-jo-(n:R)^2*(16*Q (-v)/Y))(d9:(∑x:Fin n->Af v ((1+Y)*v),Dv I x*(if gQx (AB x) then 0 else 1))<=jo):l*Q (-5*Y)*(Y/4)^n/(n.factorial:R)<=∑T∈(Af v ((1+Y)*v)).powerset.filter (fun T=>T.card=n∧gQx T),
    Ab (Af v ((1+Y)*v)) I T:=by
 let P:=Af v ((1+Y)*v);let X:=∑p∈P,Am I p;have G:Y/4<=X:=Hu U S O M H L;have z:X<=5*Y:=db U S O M L;have B:0<X:=(by positivity:0<Y/4).trans_le G
 have A:Q (-5*Y)*(Y/4)^n/(n.factorial:R)<=Q (-X)*X^n/(n.factorial:R):=by
  apply uc _ (by positivity)
  exact us (yk.mpr (by linarith))
   (ul (by positivity) G n) (by positivity) (u1 _).le
 have h:=eZ (P:=P) (fun p J=>(As.mp J).1) (xm yH U) n gQx B (jn:=16*Q (-v)/Y) (by positivity)
  (fun p J=>dc U S O M H L J) d9
 calc
  _=(Q (-5*Y)*(Y/4)^n/(n.factorial:R))*l:=by ring
  _<=(Q (-X)*X^n/(n.factorial:R))*l:=ub A F
  _<=(Q (-X)*X^n/(n.factorial:R))*(1-jo-(n:R)^2*(16*Q (-v)/Y)):=ua E (by positivity)
  _<=_:=h
lemma Pr{Y:R}(P:0<Y){n:N}(V:0<n):Q (-5*Y-(n:R)*Z (4*n/Y))<=Q (-5*Y)*(Y/4)^n/(n.factorial:R):=by
 have U:(0:R)<n:=mod_cast V;have X:(0:R)<n.factorial:=mod_cast wv n;have W:0<Y/4:=by positivity
 have O:Z (n.factorial:R)<=(n:R)*Z n:=by
  have T:(n.factorial:R)<=(n:R)^n:=mod_cast Nat.factorial_le_pow n;simpa only[uZ] using uX X T
 have S:4*(n:R)/Y=n/(Y/4):=by ring
 apply (u6 (u1 _) (by positivity)).mp
 rw[zU,uY (by positivity) X.ne',uW (u1 _).ne' (zB W n).ne',zU,uZ,S,uY U.ne' W.ne']
 nlinarith
open Filter
open scoped Topology
lemma iC{r:R}(T:r<1)(a b:R):zg (fun k:N=>(k:R)^r*(a+b*Z k)/k) zc (𝓝 0):=by
 have W:0<1-r:=by linarith
 have V:zg (fun k:N=>(k:R)^r/k) zc (𝓝 0):=by
  have h:=(tendsto_rpow_neg_atTop W).comp (uE (R:=R));apply h.congr';filter_upwards[u9 0] with k Y
  have X:(0:R)<k:=mod_cast Y;simp only[y4];rw[neg_sub,rpow_sub X,rpow_one]
 have U:zg (fun k:N=>(k:R)^r*Z k/k) zc (𝓝 0):=by
  have h:=(isLittleO_log_rpow_atTop W).tendsto_div_nhds_zero.comp (uE (R:=R));apply h.congr';filter_upwards[u9 0] with k Y
  have X:(0:R)<k:=mod_cast Y;simp only[y4];rw[rpow_sub X,rpow_one];field_simp
 convert (V.const_mul a).add (U.const_mul b) using 1
 · ext k
   ring
 · ring
lemma Ps{k n:N}{Y C d9 r:R}(W:0<k)(V:0<n)(K:0<C)(U:0<Y)(J:Y<=1)(T:(k:R)^(-d9)<=Y)(S:(n:R)<=C*(k:R)^r):0<=5*Y+(n:R)*Z (4*n/Y)∧5*Y+(n:R)*Z (4*n/Y)<=5+C*(k:R)^r*(Z (4*C)+(r+d9)*Z k):=by
 have X:(0:R)<k:=mod_cast W;have H:(1:R)<=n:=mod_cast V;have P:0<(k:R)^(-d9):=u2 X _
 have O:0<=Z (4*n/Y):=by
  apply uV;apply (uh U).mpr;nlinarith
 have M:4*(n:R)/Y<=4*C*(k:R)^(r+d9):=by
  calc
   _<=(4*C*(k:R)^r)/(k:R)^(-d9):=xX (by positivity) (by nlinarith) P T
   _=_:=by rw[rpow_add X,rpow_neg X.le];simp only[uu,inv_inv];ring
 have L:Z (4*n/Y)<=Z (4*C)+(r+d9)*Z k:=by
  have h:=uX (by positivity:0<4*(n:R)/Y) M
  rwa [uW (by positivity) (u2 X _).ne',log_rpow X] at h
 constructor
 · positivity
 · have G:=us S L O (by positivity:0<=C*(k:R)^r)
   nlinarith
def D8(P:D)(I:R)(n:N)(gQx:D->Prop):R:=by
 exact ∑T∈P.powerset.filter (fun T=>T.card=n∧gQx T),Ab P I T
lemma eT{I v Y:R}(O:1<=I)(M:I<=2)(L:Z 2<=v)(V:0<Y)(K:Y<=1)(J:8*Ao<=Y*v){n:N}(H:0<n)(gQx:D->Prop)[zs gQx]{jo l:R}(S:0<=l)(G:l<=1-jo-(n:R)^2*(16*Q (-v)/Y))(F:(∑x:Fin n->Af v ((1+Y)*v),Dv I x*(if gQx (AB x) then 0 else 1))<=jo):l*Q (-(5*Y+(n:R)*Z (4*n/Y)))<=D8 (Af v ((1+Y)*v)) I n gQx:=by
 have P:=ua (Pr V H) S;have h:=NW O M L V K J n gQx S G F;have E:l*(Q (-5*Y)*(Y/4)^n/(n.factorial:R))=l*Q (-5*Y)*(Y/4)^n/(n.factorial:R):=by ring
 rw[E] at P
 have d9:D8 (Af v ((1+Y)*v)) I n gQx=∑T∈(Af v ((1+Y)*v)).powerset.filter (fun T=>T.card=n∧gQx T),Ab (Af v ((1+Y)*v)) I T:=by
  unfold D8;apply uH
  · ext T
    simp only[zH]
  · intro T _
    rfl
 rw[d9];have B:-(5*Y+(n:R)*Z (4*n/Y))=-5*Y-(n:R)*Z (4*n/Y):=by ring
 rw[B];exact P.trans h
def M9(k:N):N:=⌈(k:R)^((3:R)/4)⌉₊
lemma Na{k:N}(X:0<k):0<M9 k∧(M9 k:R)<=2*(k:R)^((3:R)/4):=by
 have V:(1:R)<=k:=mod_cast X;have Y:0<(k:R)^((3:R)/4):=u2 (by linarith) _
 have U:1<=(k:R)^((3:R)/4):=one_le_rpow V (by norm_num)
 constructor
 · exact Nat.one_le_ceil_iff.mpr Y
 · have h:=wn Y.le
   change (⌈(k:R)^((3:R)/4)⌉₊:R)<=_;linarith
lemma WT{ι:Type*}[zd ι][zj ι]{α:ι->Type*}[∀i,zd (α i)](wQ:∀i,α i->R)(E:∀i,α i->Prop)[∀i,zs (E i)]:(∑x:∀i,α i,Au wQ x*(if ∀i,E i (x i) then 1 else 0))=∏i,∑y,wQ i y*(if E i y then 1 else 0):=by
 unfold Au;simp_rw[←Fintype.prod_boole,←zX];exact (jD (fun i y=>wQ i y*(if E i y then 1 else 0))).symm
lemma WU{ι:Type*}[zd ι][zj ι]{α:ι->Type*}[∀i,zd (α i)](wQ:∀i,α i->R)(E:∀i,α i->Prop)[∀i,zs (E i)](bound:ι->R)(Y:∀i y,0<=wQ i y)(X:∀i,(∑y,wQ i y*(if E i y then 1 else 0))<=bound i):(∑x:∀i,α i,Au wQ x*(if ∀i,E i (x i) then 1 else 0))<=∏i,bound i:=by
 rw[WT];exact uL (fun i _=>uN (fun y _=>ue (Y i y) (by split_ifs<;> norm_num))) (fun i _=>X i)
lemma al{m:N}(P:Fin m->D)(wQ:Fin m->N->R)(Y:∀i p,p∈P i->0<=wQ i p){q a:N}(W:yP a q)(S:ze (Fin q)){B:R}(V:0<=B)(U:∀i r,(∑p∈(P i).filter (fun p=>yN q p r),wQ i p)<=B):(∑x:(i:Fin m)->P i,Au (fun i p=>wQ i p.val) x*(if ∀i,∃r∈S,yN q ((x i).val*a) r.val then 1 else 0))<=((S.card:R)*B)^m:=by
 have h:=WU (fun i (p:P i)=>wQ i p.val) (fun i (p:P i)=>∃r∈S,yN q (p.val*a) r.val) (fun _=>(S.card:R)*B) (fun i p=>Y i p.val p.property) (by
   intro i;have T:=W2 (P i) (wQ i) W V (Y i) (U i) S;rw[xT (P i) (fun p=>wQ i p*(if ∃r∈S,yN q (p*a) r.val then 1 else 0))];simpa only[uR,zI,zk,zl] using T)
 simp only[xu,xa,wd] at h;convert h using 1;apply uH rfl;intro x _;by_cases X:∀i,∃r∈S,yN q ((x i).val*a) r.val
 · simp only[zn X]
 · simp only[zp X]
lemma ak{m:N}(P:Fin m->D)(wQ:Fin m->N->R)(O:∀i p,p∈P i->0<=wQ i p)(J:D)(S:∀q,ze (Fin q))(C B:N->R)(X:∀q∈J,0<=B q)(V:∀q∈J,((S q).card:R)<=C q)(K:∀i q,q∈J->∀r,(∑p∈(P i).filter (fun p=>yN q p r),wQ i p)<=B q)(Bad:((i:Fin m)->P i)->Prop)[zs Bad](H:∀x,Bad x->∃q∈J,∃a∈S q,yP a.val q∧∀i,∃r∈S q,yN q ((x i).val*a.val) r.val):
  (∑x:(i:Fin m)->P i,Au (fun i p=>wQ i p.val) x*(if Bad x then 1 else 0))<=∑q∈J,C q*(C q*B q)^m:=by
 let E:(Sigma Fin)->((i:Fin m)->P i)->Prop:=fun qa x=>
  yP qa.2.val qa.1∧∀i,∃r∈S qa.1,yN qa.1 ((x i).val*qa.2.val) r.val
 have M (x:(i:Fin m)->P i):0<=Au (fun i p=>wQ i p.val) x:=Et (fun i p=>O i p.val p.property) x;have L (q:N) (Y:q∈J):0<=C q:=(yK _).trans (V q Y)
 have G (qa:Sigma Fin) (F:qa∈J.sigma S):(∑x:(i:Fin m)->P i,Au (fun i p=>wQ i p.val) x*(if E qa x then 1 else 0))<=(C qa.1*B qa.1)^m:=by
  have Y:=(mem_sigma.mp F).1;by_cases W:yP qa.2.val qa.1
  · have d9:=(al P wQ O W (S qa.1) (X qa.1 Y) (fun i r=>K i qa.1 Y r)).trans (ul (ue (yK _) (X qa.1 Y)) (ub (V qa.1 Y) (X qa.1 Y)) m)
    have A:(∑x:(i:Fin m)->P i,Au (fun i p=>wQ i p.val) x*(if E qa x then 1 else 0))=∑x:(i:Fin m)->P i,Au (fun i p=>wQ i p.val) x*(if ∀i,∃r∈S qa.1,yN qa.1 ((x i).val*qa.2.val) r.val then 1 else 0):=by
     apply uH rfl;intro x _;have U:E qa x↔∀i,∃r∈S qa.1,yN qa.1 ((x i).val*qa.2.val) r.val:=and_iff_right W;simp only[U]
    rw[A];exact d9
  · simp only[E,W,false_and,xh,zl,sum_const_zero]
    exact zQ (ue (L qa.1 Y) (X qa.1 Y)) m
 calc
  _<=∑x:(i:Fin m)->P i,Au (fun i p=>wQ i p.val) x*(if ∃qa∈J.sigma S,E qa x then 1 else 0):=by
   apply uI;intro x _;apply ua _ (M x);by_cases T:Bad x
   · obtain⟨q,Y,a,z,W,y⟩:=H x T
     have U:∃qa∈J.sigma S,E qa x:=⟨⟨q,a⟩,mem_sigma.mpr ⟨Y,z⟩,W,y⟩;simp only[zn T,zn U,z7]
   · simp only[zp T]
     split_ifs<;> norm_num
  _<=∑qa∈J.sigma S,∑x:(i:Fin m)->P i,Au (fun i p=>wQ i p.val) x*(if E qa x then 1 else 0):=Gp univ (J.sigma S) (Au (fun i p=>wQ i p.val)) (fun x _=>M x) E
  _<=∑qa∈J.sigma S,(C qa.1*B qa.1)^m:=uI G
  _=∑q∈J,((S q).card:R)*(C q*B q)^m:=by
   rw[sum_sigma];simp
  _<=_:=uI (fun q Y=>ub (V q Y) (zQ (ue (L q Y) (X q Y)) m))
lemma fV{q9 zR M G Pmin:R}(U:0< q9)(F:0<=zR)(E:0<M)(T:0<=G)(S:0<Pmin){m:N}(d9:1<=m)(J:D)(P:(J.card:R)<=2*q9)(X:∀q∈J,q9<=(q:R)∧(q:R)<=2*q9):(∑q∈J,(6*((q:R)+zR)/M)*((6*((q:R)+zR)/M)*(G/(q:R)*(1+(q:R)/Pmin)))^m)<=12*(6*G)^m*(1+2*q9/Pmin)^m*(2*q9+zR)^(m+1)/(M^(m+1)*q9^(m-1)):=by
 have Y:0<=6*(2*q9+zR)/M:=by positivity
 have O:0<=G/q9*(1+2*q9/Pmin):=by positivity
 have L (q:N) (W:q∈J):(6*((q:R)+zR)/M)*((6*((q:R)+zR)/M)*(G/(q:R)*(1+(q:R)/Pmin)))^m<=(6*(2*q9+zR)/M)*((6*(2*q9+zR)/M)*(G/q9*(1+2*q9/Pmin)))^m:=by
  have V:6*((q:R)+zR)/M<=6*(2*q9+zR)/M:=by
   gcongr;exact (X q W).2
  have K:G/(q:R)*(1+(q:R)/Pmin)<=G/q9*(1+2*q9/Pmin):=by
   apply us (ud T U (X q W).1) (uj zo (uc (X q W).2 S.le)) (by positivity) (by positivity)
  have H:=us V K (by positivity) Y
  exact us V (ul (by positivity) H m) (by positivity) Y
 calc
  _<=∑_q∈J,(6*(2*q9+zR)/M)*((6*(2*q9+zR)/M)*(G/q9*(1+2*q9/Pmin)))^m:=uI L
  _=(J.card:R)*((6*(2*q9+zR)/M)*((6*(2*q9+zR)/M)*(G/q9*(1+2*q9/Pmin)))^m):=by simp
  _<=(2*q9)*((6*(2*q9+zR)/M)*((6*(2*q9+zR)/M)*(G/q9*(1+2*q9/Pmin)))^m):=ub P (ue Y (zQ (ue Y O) m))
  _=_:=by
   cases m with
   | zero=> omega
   | succ n=>
    simp only[jW,zw,z5,div_pow];field_simp;ring
def Db(F:Set (zi (1:R)))(q:N):ze (Fin q):=by
 exact univ.filter (fun a=>∃x∈F,dist (AV q a) x<=1/(q:R))
lemma Iw{F:Set (zi (1:R))}{q:N}{a:Fin q}:a∈Db F q↔∃x∈F,dist (AV q a) x<=1/(q:R):=by
 simp only[Db,zH,zq,xj]
def GY{q:N}(Y:0< q)(p:N)(a:Fin q):Fin q:=⟨(p*a.val) % q,wU _ Y⟩
lemma PV{q:N}(Y:0< q)(p:N)(a:Fin q):AV q (GY Y p a)=p • AV q a:=by
 unfold AV GY;rw[←mul_nsmul];have h:=mod_addOrderOf_nsmul (((1:R)/q:R):zi (1:R)) (p*a.val);rw[jT Y] at h;simpa only[wJ] using h
lemma PP{q:N}(Y:0< q)(p:N)(a:Fin q):yN q (p*a.val) (GY Y p a).val:=by
 change (p*a.val) % q=((p*a.val) % q) % q;rw[Nat.mod_mod]
lemma iR(p:N)(x y:zi (1:R)):dist (p • x) (p • y)<=(p:R)*dist x y:=by
 rw[dist_eq_norm,dist_eq_norm,←nsmul_sub];exact norm_nsmul_le
lemma bC{F:Set (zi (1:R))}{U:R}(S:1<=U){q:N}(X:0< q)(a:Fin q){jn:zi (1:R)}(W:jn∈F)(V:dist jn (AV q a)<=1/((q:R)*U)):a∈Db F q:=by
 have T:(0:R)< q:=mod_cast X;apply Iw.mpr;refine⟨jn,W,?_⟩;rw[dist_comm];apply V.trans;apply uf T;nlinarith
lemma PO{F:Set (zi (1:R))}{U:R}(S:1<=U){q:N}(X:0< q)(a:Fin q){p:N}(W:(p:R)<=U){jn:zi (1:R)}(V:p • jn∈F)(T:dist jn (AV q a)<=1/((q:R)*U)):GY X p a∈Db F q:=by
 have P:(0:R)< q:=mod_cast X;have O:0<U:=by linarith
 apply Iw.mpr;refine⟨p • jn,V,?_⟩;rw[PV]
 calc
  _<=(p:R)*dist (AV q a) jn:=iR _ _ _
  _<=(p:R)*(1/((q:R)*U)):=ua (by simpa only[dist_comm] using T) (yK p)
  _<=U*(1/((q:R)*U)):=ub W (by positivity)
  _=1/(q:R):=by field_simp
def EV{m:N}{P:Fin m->D}(F:Set (zi (1:R)))(J:D)(U:R)(x:(i:Fin m)->P i):Prop:=∃jn∈F,∃q∈J,∃a:Fin q,yP a.val q∧dist jn (AV q a)<=1/((q:R)*U)∧∀i,(x i).val • jn∈F
lemma dW{m:N}(P:Fin m->D)(F:Set (zi (1:R)))(J:D){U:R}(W:1<=U)(X:∀q∈J,0< q)(T:∀i p,p∈P i->(p:R)<=U)(x:(i:Fin m)->P i)(S:EV F J U x):∃q∈J,∃a∈Db F q,yP a.val q∧∀i,∃r∈Db F q,yN q ((x i).val*a.val) r.val:=by
 obtain⟨jn,O,q,Y,a,M,V,L⟩:=S;refine⟨q,Y,a,bC W (X q Y) a O V,M,?_⟩;intro i;exact⟨GY (X q Y) (x i).val a,PO W (X q Y) a (T i (x i).val (x i).property) (L i) V,PP (X q Y) (x i).val a⟩
def Dj{m:N}(P:Fin m->D)(wQ:Fin m->N->R)(F:Set (zi (1:R)))(J:D)(U:R):R:=by
 exact ∑x:(i:Fin m)->P i,Au (fun i p=>wQ i p.val) x*(if EV F J U x then 1 else 0)
lemma Nc{m:N}(P:Fin m->D)(wQ:Fin m->N->R)(Y:∀i p,p∈P i->0<=wQ i p)(F:Set (zi (1:R)))(J:D){U:R}(X:1<=U)(W:∀q∈J,0< q)(V:∀i p,p∈P i->(p:R)<=U)(C B:N->R)(T:∀q∈J,0<=B q)(S:∀q∈J,((Db F q).card:R)<=C q)(O:∀i q,q∈J->∀r,(∑p∈(P i).filter (fun p=>yN q p r),wQ i p)<=B q):Dj P wQ F J U<=∑q∈J,C q*(C q*B q)^m:=by
 exact ak P wQ Y J (Db F) C B T S O (EV F J U) (dW P F J X W V)
lemma fw{ι:Type*}[zd ι](w:ι->N){H:N}(W:AT w H){Y:R}(V:0<Y)(T:32*(H:R)<=Y)(S:0<∑i,w i)(O:2<=Y*∑i,(w i:R)){m:N}(P:Fin m->D)(wQ:Fin m->N->R)(M:∀i p,p∈P i->0<=wQ i p)(J:D){U:R}(L:1<=U)(X:∀q∈J,0< q)(K:∀i p,p∈P i->(p:R)<=U)(B:N->R)(G:∀q∈J,0<=B q)(F:∀i q,q∈J->∀r,(∑p∈(P i).filter (fun p=>yN q p r),wQ i p)<=B q):
  Dj P wQ {jn | Aw w jn<=(1/Y)^2} J U<=∑q∈J,(6*((q:R)+Y*∑i,(w i:R))/(2*(H:R)+1)^yO ι)*((6*((q:R)+Y*∑i,(w i:R))/(2*(H:R)+1)^yO ι)*B q)^m:=by
 apply Nc P wQ M _ J L X K _ B G _ F;intro q E;exact fx w W V T S O (X q E) _ (fun _ d9=>Iw.mp d9)
lemma iT(jn:zi (1:R)){U:N}(X:0<U):∃q:N,0< q∧q<=U∧∃a:Fin q,yP a.val q∧dist jn (AV q a)<=1/((q:R)*(U:R)):=by
 obtain⟨xi,rfl⟩:=QuotientAddGroup.mk_surjective jn;obtain⟨r,V,T⟩:=Real.exists_rat_abs_sub_le_and_den_le xi X
 have S:addOrderOf (((r:R):zi (1:R)))=r.den:=by
  simpa only[zk] using (AddCircle.addOrderOf_coe_rat (p:=(1:R)) (q:=r))
 obtain⟨a,W,P,O⟩:=(AddCircle.addOrderOf_eq_pos_iff r.pos).mp S;refine⟨r.den,r.pos,T,⟨a,W⟩,P,?_⟩
 have M:AV r.den ⟨a,W⟩=((r:R):zi (1:R)):=by
  simpa only[PT,zk] using O
 rw[M];have L:(0:R)< r.den:=mod_cast r.pos;have K:(0:R)<U:=mod_cast X
 calc
  _<=|xi-(r:R)|:=by
   rw[dist_eq_norm,←AddCircle.coe_sub];exact QuotientAddGroup.norm_mk_le_norm
  _<=1/(((U:R)+1)*(r.den:R)):=V
  _<=_:=uf (uq L K) (by nlinarith)
lemma iS(jn:zi (1:R)){U:N}(W:0<U)(V:1/(U:R)<‖jn‖):∃q:N,2<=q∧q<=U∧∃a:Fin q,yP a.val q∧dist jn (AV q a)<=1/((q:R)*(U:R)):=by
 obtain⟨q,K,T,a,S,Y⟩:=iT jn W
 have P:2<=q:=by
  by_contra J;have O:q=1:=by omega
  have M:a.val=0:=by have:=a.isLt;omega
  have L:AV q a=0:=by simp[AV,M]
  rw[L,x1,O] at Y;simp only[yW,zu] at Y;exact (not_le_of_gt V) Y
 exact⟨q,P,T,a,S,Y⟩
def GH{m:N}{P:Fin m->D}(F:Set (zi (1:R)))(U:R)(x:(i:Fin m)->P i):Prop:=∃jn∈F,1/U<‖jn‖∧∀i,(x i).val • jn∈F
def D7{m:N}(P:Fin m->D)(wQ:Fin m->N->R)(F:Set (zi (1:R)))(U:R):R:=by
 exact ∑x:(i:Fin m)->P i,Au (fun i p=>wQ i p.val) x*(if GH F U x then 1 else 0)
lemma f2{q:N}(T:2<=q)(a:Fin q)(X:yP a.val q):1/(q:R)<=‖AV q a‖:=by
 have Y:0< q:=by omega
 have W:a.val≠0:=by
  intro V;have S:q=1:=by simpa only[V,Nat.coprime_zero_left] using X
  omega
 have U:a≠(⟨0,Y⟩:Fin q):=by
  intro h;exact W (zy Fin.val h)
 have h:=IY Y a ⟨0,Y⟩ U;simpa only[AV,zero_smul,x1] using h
lemma bL{q:N}(X:2<=q)(a:Fin q)(W:yP a.val q){U:R}(S:0<U){jn:zi (1:R)}(P:dist jn (AV q a)<=1/((q:R)*U)):(1-1/U)/(q:R)<=‖jn‖:=by
 have O:(0:R)< q:=mod_cast (show 0< q by omega)
 have M:=f2 X a W;have V:=dist_triangle (AV q a) jn 0;rw[x1,x1,dist_comm (AV q a) jn] at V
 have T:(1-1/U)/(q:R)=1/(q:R)-1/((q:R)*U):=by
  field_simp
 rw[T];linarith
lemma f1{Y U:R}(X:0<Y)(V:2<U){q:N}(T:2<=q)(a:Fin q)(S:yP a.val q){jn:zi (1:R)}(P:‖jn‖<=1/Y)(O:dist jn (AV q a)<=1/((q:R)*U)):Y/2<(q:R):=by
 have M:(0:R)< q:=mod_cast (show 0< q by omega)
 have L:=bL T a S (by linarith:0<U) O
 have H:1/U<(1:R)/2:=one_div_lt_one_div_of_lt (by norm_num) V
 by_contra K;have G:(q:R)<=Y/2:=xH K
 have J:1/Y<(1-1/U)/(q:R):=by
  apply (div_lt_div_iff₀ X M).mpr;have F:=x7 (show (1:R)/2<1-1/U by linarith) X
  nlinarith
 exact (uC (L.trans P)) J
lemma bK{ι:Type*}[zd ι](w:ι->N)(i:ι)(W:w i=1){Y:R}(T:0<Y){jn:zi (1:R)}(V:Aw w jn<=(1/Y)^2):‖jn‖<=1/Y:=by
 have U:‖jn‖^2<=Aw w jn:=by
  have h:=xb (s:=(univ:ze ι)) (f:=fun j=>‖w j • jn‖^2) (fun j _=>uk _) (zq i);simpa only[W,one_smul,Aw] using h
 exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (U.trans V)
lemma PX{Y:R}(O:0<Y){q:N}(X:0< q)(S:ze (Fin q))(W:∀a∈S,‖AV q a‖<=1/Y+1/(q:R)):(S.card:R)<=2*(q:R)/Y+3:=by
 have M:(0:R)< q:=mod_cast X;have V:(1:R)<=q:=mod_cast X
 have h:=Lc S (AV q) (by positivity:0<1/(q:R))
  (by simpa only[one_div_one] using uf (by norm_num:(0:R)<1) V)
  (by positivity:0<=1/Y+1/(q:R))
  (fun a _ b _ U=>IY X a b U) 0
  (fun a T=>by simpa only[x1] using W a T)
 have P:2*(1/Y+1/(q:R))/(1/(q:R))+1=2*(q:R)/Y+3:=by
  field_simp;ring
 rwa [P] at h
lemma PY{Y:R}(X:0<Y){q:N}(W:0< q)(T:Y/2<(q:R))(S:ze (Fin q))(V:∀a∈S,‖AV q a‖<=1/Y+1/(q:R)):(S.card:R)<=8*(q:R)/Y:=by
 apply (PX X W S V).trans;apply (uh X).mpr;have U:(2*(q:R)/Y+3)*Y=2*(q:R)+3*Y:=by field_simp
 rw[U];linarith
lemma PS{F:Set (zi (1:R))}{Y:R}(X:∀x∈F,‖x‖<=1/Y){q:N}{a:Fin q}(W:a∈Db F q):‖AV q a‖<=1/Y+1/(q:R):=by
 obtain⟨x,V,T⟩:=Iw.mp W;have U:=dist_triangle (AV q a) x 0;rw[x1,x1] at U;have S:=X x V;linarith
lemma PQ{F:Set (zi (1:R))}{Y:R}(X:0<Y)(W:∀x∈F,‖x‖<=1/Y){q:N}(V:0< q)(U:Y/2<(q:R)):((Db F q).card:R)<=8*(q:R)/Y:=PY X V U _ (fun _ T=>PS W T)
lemma PR(F:Set (zi (1:R)))(q:N):((Db F q).card:R)<=(q:R):=by
 have h:(Db F q).card<=q:=by
  simpa only[xa,wd] using xl (subset_univ (Db F q))
 exact_mod_cast h
lemma g4(J:D){Q0:R}(W:0<=Q0)(X:∀q∈J,0< q∧(q:R)<=Q0):(∑q∈J,(q:R))<=Q0^2:=by
 have V:J⊆Icc 1 ⌊Q0⌋₊:=by
  intro q Y;exact mem_Icc.mpr ⟨(X q Y).1,wO (X q Y).2⟩
 have U:J.card<=⌊Q0⌋₊:=by
  simpa only[Nat.card_Icc,jW] using xl V
 have T:(J.card:R)<=Q0:=(by exact_mod_cast U:(J.card:R)<=(⌊Q0⌋₊:R)).trans (ws W)
 calc
  _<=∑_q∈J,Q0:=uI (fun q Y=>(X q Y).2)
  _=(J.card:R)*Q0:=by simp
  _<=Q0*Q0:=ub T W
  _=Q0^2:=(pow_two Q0).symm
lemma aj{m:N}(P:Fin m->D)(wQ:Fin m->N->R)(S:∀i p,p∈P i->0<=wQ i p)(F:Set (zi (1:R))){Y U G Pmin Q0:R}(O:0<Y)(M:1<=U)(v:0<=G)(L:0<Pmin)(K:0<=Q0)(H:Q0<=Pmin)(E:∀x∈F,‖x‖<=1/Y)(J:D)(W:∀q∈J,0< q∧Y/2<(q:R)∧(q:R)<=Q0)(d9:∀i p,p∈P i->(p:R)<=U)(A:∀i q,q∈J->∀r,(∑p∈(P i).filter (fun p=>yN q p r),wQ i p)<=G/(q:R)*(1+(q:R)/Pmin)):
  Dj P wQ F J U<=Q0^2*(16*G/Y)^m:=by
 let C:N->R:=fun q=>((Db F q).card:R);let B:N->R:=fun q=>G/(q:R)*(1+(q:R)/Pmin);have T (q:N):0<=C q:=yK _;have V (q:N):0<=B q:=by dsimp[B];positivity
 have z (q:N) (X:q∈J):C q*B q<=16*G/Y:=by
  have u:(0:R)< q:=mod_cast (W q X).1;have y:C q<=8*(q:R)/Y:=PQ O E (W q X).1 (W q X).2.1
  have w:B q<=2*G/(q:R):=by
   have t:(q:R)/Pmin<=1:=(uD L).mpr ((W q X).2.2.trans H)
   calc
    _<=G/(q:R)*2:=ua (by linarith:1+(q:R)/Pmin<=2)
     (by positivity)
    _=_:=by ring
  calc
   _<=(8*(q:R)/Y)*(2*G/(q:R)):=us y w (V q) (by positivity)
   _=_:=by field_simp;ring
 calc
  _<=∑q∈J,C q*(C q*B q)^m:=Nc P wQ S F J M (fun q X=>(W q X).1) d9 C B (fun q _=>V q) (fun _ _=>zo) A
  _<=∑q∈J,(q:R)*(16*G/Y)^m:=by
   apply uI;intro q X;exact us (PR F q) (ul (ue (T q) (V q)) (z q X) m) (zQ (ue (T q) (V q)) m) (yK q)
  _=(∑q∈J,(q:R))*(16*G/Y)^m:=(sum_mul _ _ _).symm
  _<=_:=ub (g4 J K (fun q X=>⟨(W q X).1,(W q X).2.2⟩)) (zQ (by positivity) m)
lemma O7(k:N):3*(k:R)^3<=Z (AD k:R)∧Z (AD k:R)<=3*(k:R)^3+1:=by
 have Y:=uX (u1 _) (E0 k).1
 have X:=uX (by exact_mod_cast F6 k)
  (E0 k).2
 simpa only[zU] using And.intro Y X
lemma fK{zN t:N}(Y:t∈Icc (zN/4+1) (3*zN/4)):(zN:R)/4<=t∧(t:R)<=3*zN/4:=by
 obtain⟨V,U⟩:=mem_Icc.mp Y;have X:zN<=4*t:=by omega
 have W:4*t<=3*zN:=by omega
 have T:(zN:R)<=4*t:=mod_cast X;have S:4*(t:R)<=3*zN:=mod_cast W;constructor
 · linarith
 · linarith
lemma fJ{zN:N}(T:4<=zN):(1:R)/4<=∑t∈Icc (zN/4+1) (3*zN/4),1/(t:R):=by
 have Y:(0:R)<zN:=mod_cast (show 0<zN by omega)
 have X:zN<=4*(Icc (zN/4+1) (3*zN/4)).card:=by
  rw[Nat.card_Icc];omega
 have S:(zN:R)<=4*((Icc (zN/4+1) (3*zN/4)).card:R):=by
  exact_mod_cast X
 calc
  _<=((Icc (zN/4+1) (3*zN/4)).card:R)/zN:=by
   apply (uh Y).mpr;linarith
  _=∑_t∈Icc (zN/4+1) (3*zN/4),1/(zN:R):=by simp[uu]
  _<=_:=by
   apply uI;intro t W;obtain⟨P,O⟩:=mem_Icc.mp W;have V:(0:R)<t:=mod_cast (show 0<t by omega)
   have U:(t:R)<=zN:=mod_cast (show t<=zN by omega)
   exact uf V U
open MeasureTheory
def B8(P:ze R)(a:R->R)(v:R):R:=∑x∈P.filter (fun x=>x<=v),a x
def EN(P:ze R)(a:R->R)(v:R):R:=∑x∈P.filter (fun x=>x<v),a x
def DI(P:ze R)(a:R->R)(x:R):zS:=yU (EN P a x) (B8 P a x)
lemma V0{P:ze R}(a:R->R){x:R}(Y:x∈P):B8 P a x-EN P a x=a x:=by
 have X:P.filter (fun y=>y<=x)=insert x (P.filter (fun y=>y<x)):=by
  ext y;simp only[zH,yt];constructor
  · intro h
    rcases h.2.eq_or_lt with W | V
    · exact wh W
    · exact wa ⟨h.1,V⟩
  · rintro (rfl | ⟨U,T⟩)
    · exact⟨Y,zo⟩
    · exact⟨U,T.le⟩
 unfold B8 EN;rw[X,xp (by simp)]
 ring
lemma JF{P:ze R}{a:R->R}(X:∀x∈P,0<=a x){v x:R}(W:v<x):B8 P a v<=EN P a x:=by
 apply uJ
 · intro y Y
   exact zH.mpr ⟨(zH.mp Y).1,((zH.mp Y).2).trans_lt W⟩
 · intro y Y _
   exact X y (zH.mp Y).1
lemma V3{P:ze R}{a:R->R}(X:∀x∈P,0<=a x)(V:∑x∈P,a x=1)(x:R):DI P a x⊆yU 0 1:=by
 intro s W;have U:0<=EN P a x:=uN (fun y Y=>X y (zH.mp Y).1)
 have T:B8 P a x<=1:=by
  rw[←V];exact uJ (zV _ _) (fun y Y _=>X y Y)
 exact⟨U.trans_lt W.1,W.2.trans T⟩
lemma Mm{P:ze R}{a:R->R}(X:∀x∈P,0<=a x):(P:zS).PairwiseDisjoint (DI P a):=by
 intro x _ y _ U;change zm (DI P a x) (DI P a y);rw[Set.disjoint_left];intro s W V;rcases xV U with h | h
 · have Y:=JF X h
   exact (uC (W.2.trans Y)) V.1
 · have Y:=JF X h
   exact (uC (V.2.trans Y)) W.1
lemma Vk{P:ze R}{a:R->R}(X:∑x∈P,a x=1){s:R}(U:s∈yU (0:R) 1):∃x∈P,s∈DI P a x:=by
 have W:P.Nonempty:=by
  by_contra h;have V:P=∅:=not_nonempty_iff_eq_empty.mp h;simp only[V,sum_empty] at X;norm_num at X
 let S:=P.filter (fun x=>s<=B8 P a x)
 have H:B8 P a (P.max' W)=1:=by
  unfold B8;rw[filter_eq_self.mpr (fun y G=>le_max' P y G)];exact X
 have T:S.Nonempty:=by
  refine⟨P.max' W,zH.mpr ⟨max'_mem P W,?_⟩⟩;simpa only[H] using U.2
 let x:=S.min' T;have O:x∈S:=min'_mem S T;have F:x∈P:=(zH.mp O).1;have E:s<=B8 P a x:=(zH.mp O).2;refine⟨x,F,?_,E⟩;by_contra d9;have B:s<=EN P a x:=xH d9;let q9:=P.filter (fun y=>y<x)
 have M:q9.Nonempty:=by
  by_contra h;have V:q9=∅:=not_nonempty_iff_eq_empty.mp h
  have Y:EN P a x=0:=by
   change (∑y∈q9,a y)=0;rw[V,sum_empty]
  linarith[U.1]
 let y:=q9.max' M;have L:y∈q9:=max'_mem q9 M;have A:y∈P:=(zH.mp L).1;have K:y<x:=(zH.mp L).2
 have w:P.filter (fun z=>z<=y)=q9:=by
  ext z;simp only[zH];constructor
  · exact fun ⟨Y,v⟩=>zH.mpr ⟨Y,v.trans_lt K⟩
  · intro Y
    have J:z∈q9:=Y;exact⟨(zH.mp J).1,le_max' q9 z J⟩
 have u:B8 P a y=EN P a x:=by
  unfold B8;rw[w];rfl
 have t:y∈S:=zH.mpr ⟨A,u ▸ B⟩;have r:x<=y:=min'_le S y t;exact (uC r) K
lemma jg{P:ze R}(a:R->R){x:R}(Y:x∈P):zh (DI P a x)=yL (a x):=by
 rw[DI,jv,V0 a Y]
def CF(P:ze R)(a:R->R)(s:R):R:=∑x∈P,(DI P a x).indicator (fun _=>x) s
lemma GB(P:ze R)(a:R->R):zA (CF P a):=by
 apply Finset.measurable_sum;intro x _;exact uG.indicator measurableSet_Ioc
lemma Mo{P:ze R}{a:R->R}(W:∀x∈P,0<=a x){x s:R}(Y:x∈P)(X:s∈DI P a x):CF P a s=x:=by
 unfold CF;rw[sum_eq_single x]
 · exact wr X _
 · intro y V U
   apply wy;intro T;have S:=Mm W V Y U;exact Set.disjoint_left.mp S T X
 · exact fun h=>y3 (h Y)
lemma Mp{P:ze R}{a:R->R}(W:∀x∈P,0<=a x)(V:∑x∈P,a x=1){s:R}(U:s∈yU (0:R) 1):CF P a s∈P∧s∈DI P a (CF P a s):=by
 obtain⟨x,Y,X⟩:=Vk V U;rw[Mo W Y X];exact⟨Y,X⟩
lemma V7{P:ze R}{a H:R->R}(U:∀x∈P,0<=a x)(d9:∑x∈P,a x=1){u z K e s v:R}(X:0<K)(T:0<=e)(B:∀x∈P,x∈yJ u z)(S:∀x∈yJ u z,∀y∈yJ u z,x<=y->(y-x)/K<=H y-H x)(O:∀y∈yJ u z,|B8 P a y-H y|<=e)(A:s∈yU (0:R) 1)(W:v∈yJ u z)(M:H v=s):|CF P a s-v|<=K*e:=by
 obtain⟨w,L⟩:=Mp U d9 A;let x:=CF P a s;have V:x∈yJ u z:=B x w;have t:=O x V;have r:EN P a x<s:=L.1;have o9:s<=B8 P a x:=L.2;apply yE.mpr;constructor
 · by_cases J:x<=v
   · have Y:=S x V v W J
     rw[M] at Y;have n:=(ug X).mp Y;have q:=(yE.mp t).2;nlinarith
   · have m:v<x:=uB J
     change -(K*e)<=x-v;nlinarith[ue X.le T]
 · by_contra p
   have ll9:K*e<x-v:=uB p;let y:=(x+v+K*e)/2;have G:v<=y:=by dsimp[y];nlinarith[ue X.le T]
   have F:y<x:=by dsimp[y];linarith
   have E:y∈yJ u z:=⟨W.1.trans G,F.le.trans V.2⟩;have k:B8 P a y<s:=(JF U F).trans_lt r;have Y:=(ug X).mp (S v W y E G);rw[M] at Y;have q:=(yE.mp (O y E)).1;dsimp[y] at Y;nlinarith
lemma Wd{P:ze R}{a:R->R}(W:∀x∈P,0<=a x)(V:∑x∈P,a x=1)(B:zS)[zs (fun x=>x∈B)]:(CF P a ⁻¹' B)∩yU 0 1=⋃ x∈P.filter (fun x=>x∈B),DI P a x:=by
 ext s;simp only[jI,wB,y5];constructor
 · rintro ⟨U,T⟩
   obtain⟨Y,X⟩:=Mp W V T;exact⟨CF P a s,zH.mpr ⟨Y,U⟩,X⟩
 · rintro ⟨x,Y,X⟩
   have S:=(zH.mp Y).1;have O:=Mo W S X;refine⟨?_,V3 W V x X⟩;rw[O];exact (zH.mp Y).2
lemma jh{P:ze R}{a:R->R}(X:∀x∈P,0<=a x)(W:∑x∈P,a x=1)(B:zS)[zs (fun x=>x∈B)]:zh ((CF P a ⁻¹' B)∩yU 0 1)=∑x∈P.filter (fun x=>x∈B),yL (a x):=by
 rw[Wd X W]
 have V:((P.filter (fun x=>x∈B)):zS).PairwiseDisjoint (DI P a):=by
  intro x Y y U T;exact Mm X (zH.mp Y).1 (zH.mp U).1 T
 rw[measure_biUnion_finset V (fun _ _=>measurableSet_Ioc)];apply uH rfl;intro x Y;exact jg a (zH.mp Y).1
def Go(P:ze R)(a:R->R):zY R:=∑x∈P,yL (a x) • Measure.dirac x
lemma Wc{P:ze R}{a:R->R}(W:∀x∈P,0<=a x)(V:∑x∈P,a x=1):yR (CF P a) (zh.restrict (yU (0:R) 1))=Go P a:=by
 ext B Y;rw[wC (GB P a) Y,jw ((GB P a) Y),jh W V];simp only[Go,Measure.coe_finsetSum,Finset.sum_apply,Measure.smul_apply,z1];rw[uR];apply uH rfl;intro x _;by_cases X:x∈B
 · simp[X]
 · simp[X]
lemma Mq:zZ (zh.restrict (yU (0:R) 1)):=by
 constructor;simp only[j2,jv];norm_num
def BM(u w s:R):R:=u*Q (s*Z (1+w/u))
lemma DM(u w:R):zA (BM u w):=by
 unfold BM;fun_prop
lemma Kd{u w s:R}(Y:0<w)(X:w<=u)(W:s∈yJ (0:R) 1):BM u w s∈yJ u (u+w):=by
 have V:0<u:=Y.trans_le X;have U:=(EQ Y X).1;have T:0<1+w/u:=by positivity
 have P:1<=Q (s*Z (1+w/u)):=one_le_exp (ue W.1 U.le)
 have S:Q (s*Z (1+w/u))<=1+w/u:=by
  calc
   _<=Q (Z (1+w/u)):=yk.mpr (by nlinarith[W.2])
   _=_:=u3 T
 unfold BM;constructor
 · nlinarith
 · have O:=ua S V.le
   have M:u*(1+w/u)=u+w:=by field_simp
   linarith
lemma bc{u w s:R}(Y:0<w)(X:w<=u):Z (BM u w s/u)/Z (1+w/u)=s:=by
 have U:0<u:=Y.trans_le X;have W:=(EQ Y X).1
 have V:BM u w s/u=Q (s*Z (1+w/u)):=by
  unfold BM;field_simp
 rw[V,zU];exact mul_div_cancel_right₀ s W.ne'
lemma a4{u w x y:R}(U:0<w)(T:w<=u)(P:x∈yJ u (u+w))(S:y∈yJ u (u+w))(O:x<=y):(y-x)/(2*w)<=Z (y/u)/Z (1+w/u) -Z (x/u)/Z (1+w/u):=by
 have Y:0<u:=U.trans_le T;have W:0<x:=Y.trans_le P.1;have X:0< y:=Y.trans_le S.1;obtain⟨V,_,M⟩:=EQ U T
 have L:y*Z (1+w/u)<=2*w:=by
  have H:=(uh Y).mp M;have G:y*Z (1+w/u)<=2*u*Z (1+w/u):=ub (by linarith[S.2]) V.le
  nlinarith
 have K:(y-x)/y<=Z (y/x):=by
  have h:=one_sub_inv_le_log_of_pos (up X W);have J:1-(y/x)⁻¹=(y-x)/y:=by field_simp
  rwa [J] at h
 calc
  _<=(y-x)/(y*Z (1+w/u)):=ud (yD.mpr O) (uq X V) L
  _=((y-x)/y)/Z (1+w/u):=by ring
  _<=Z (y/x)/Z (1+w/u):=uc K V.le
  _=_:=by
   rw[uY X.ne' W.ne',uY X.ne' Y.ne',uY W.ne' Y.ne'];ring
lemma Wa{P:ze R}{a:R->R}(V:∀x∈P,0<=a x)(U:∑x∈P,a x=1){u w e s:R}(Y:0<w)(X:w<=u)(T:0<=e)(S:∀x∈P,x∈yJ u (u+w))(O:∀v∈yJ u (u+w),|B8 P a v-Z (v/u)/Z (1+w/u)|<=e)(W:s∈yU (0:R) 1):|CF P a s-BM u w s|<=2*w*e:=by
 exact V7 V U (by positivity) T S
  (fun _ M _ L K=>a4 Y X M L K) O W
  (Kd Y X ⟨W.1.le,W.2⟩) (bc Y X)
lemma Wb{P:ze R}{a:R->R}(Y:∀x∈P,0<=a x)(X:∑x∈P,a x=1){u w s:R}(W:0<w)(V:w<=u)(U:∀x∈P,x∈yJ u (u+w))(T:∀v∈yJ u (u+w),|B8 P a v-Z (v/u)/Z (1+w/u)|<=8*Ad/w)(S:s∈yU (0:R) 1):|CF P a s-BM u w s|<=16*Ad:=by
 have O:=BZ;have h:=Wa Y X W V (by positivity) U T S
 convert h using 1;field_simp;ring
def D0(P:ze R)(a q9:R->R):zY (R ×R):=yR (fun s=>(CF P a s,q9 s)) (zh.restrict (yU (0:R) 1))
lemma V5{P:ze R}{a q9:R->R}(Y:∀x∈P,0<=a x)(X:∑x∈P,a x=1)(W:zA q9):yR Prod.fst (D0 P a q9)=Go P a:=by
 unfold D0;rw[w1 xM ((GB P a).prodMk W)];exact Wc Y X
lemma V6(P:ze R)(a:R->R){q9:R->R}(Y:zA q9):yR Prod.snd (D0 P a q9)=yR q9 (zh.restrict (yU (0:R) 1)):=by
 unfold D0;rw[w1 xD ((GB P a).prodMk Y)];rfl
lemma V4(P:ze R)(a:R->R){q9:R->R}(W:zA q9){r:R}(V:∀s∈yU (0:R) 1,|CF P a s-q9 s|<=r):D0 P a q9 {z | |z.1-z.2|<=r}=1:=by
 have Y:MeasurableSet {z:R ×R | |z.1-z.2|<=r}:=by measurability
 have X:=(GB P a).prodMk W;unfold D0;rw[wC X Y,jw (X Y)]
 have U:((fun s=>(CF P a s,q9 s)) ⁻¹' {z | |z.1-z.2|<=r})∩ yU (0:R) 1=yU 0 1:=by
  ext s;simp only[jI,wB,wj];exact and_iff_right_of_imp (V s)
 rw[U,jv];norm_num
lemma V8{P:ze R}{a:R->R}(Y:∀x∈P,0<=a x)(X:∑x∈P,a x=1){u w:R}(W:0<w)(V:w<=u)(U:∀x∈P,x∈yJ u (u+w))(T:∀v∈yJ u (u+w),|B8 P a v-Z (v/u)/Z (1+w/u)|<=8*Ad/w):D0 P a (BM u w) {z | |z.1-z.2|<=16*Ad}=1:=by
 exact V4 P a (DM u w) (fun _ S=>Wb Y X W V U T S)
lemma Kb{u w:R}(Y:0<w)(X:w<=u){B:zS}(W:MeasurableSet B):AG (Bl u w) B=yL (∫x in B,Bl u w x):=by
 rw[AG,withDensity_apply _ W];symm;exact ofReal_integral_eq_lintegral_ofReal (J4 Y X).integrableOn (yX (Is Y X))
lemma a7{u w v:R}(V:0<w)(U:w<=u)(X:v∈yJ u (u+w)):AG (Bl u w) (wu v)=yL (Z (v/u)/Z (1+w/u)):=by
 have T:0<u:=V.trans_le U;have S:0<v:=T.trans_le X.1;rw[Kb V U xN];congr 1;unfold Bl;rw[setIntegral_indicator uF]
 have P:wu v∩yJ u (u+w)=yJ u v:=by
  ext x;simp only[jI,Set.mem_Iic,wz];constructor
  · exact fun ⟨Y,W,_⟩=>⟨W,Y⟩
  · exact fun ⟨W,Y⟩=>⟨Y,W,Y.trans X.2⟩
 rw[P];have O:(fun x:R=>1/(x*Z (1+w/u)))=fun x=>(1/Z (1+w/u))*(1/x):=by funext x;ring
 rw[O,xK,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le X.1,integral_one_div_of_pos T S];ring
lemma a6{u w v:R}(Y:0<w)(X:w<=u)(W:v<u):AG (Bl u w) (wu v)=0:=by
 rw[Kb Y X xN]
 have V:(∫x in wu v,Bl u w x)=0:=by
  apply setIntegral_eq_zero_of_forall_eq_zero;intro x U;apply Ir;intro T;exact (uC T.1) (U.trans_lt W)
 rw[V,ENNReal.ofReal_zero]
lemma a5{u w v:R}(Y:0<w)(X:w<=u)(W:u+w<=v):AG (Bl u w) (wu v)=1:=by
 rw[Kb Y X xN]
 have V:(∫x in wu v,Bl u w x)=∫x,Bl u w x:=by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero;intro x U;apply Ir;intro T;exact U (T.2.trans W)
 rw[V,J6 Y X,jS]
lemma bd{u w v s:R}(Y:0<w)(X:w<=u)(V:0<v):BM u w s<=v↔s<=Z (v/u)/Z (1+w/u):=by
 have W:0<u:=Y.trans_le X;have U:=(EQ Y X).1;unfold BM;rw[←le_div_iff₀' W,←xw (up V W),←uh U]
lemma bg{u w v:R}(X:0<w)(W:w<=u)(T:v∈yJ u (u+w)):yR (BM u w) (zh.restrict (yU (0:R) 1)) (wu v)=yL (Z (v/u)/Z (1+w/u)):=by
 have V:0<u:=X.trans_le W;have S:0<v:=V.trans_le T.1;have P:=(EQ X W).1
 have O:Z (v/u)/Z (1+w/u)<=1:=by
  apply (uD P).mpr;apply uX (up S V);have M:1+w/u=(u+w)/u:=by field_simp
  rw[M];exact uc T.2 V.le
 rw[wC (DM u w) xN,jw ((DM u w) xN)]
 have L:(BM u w ⁻¹' wu v)∩yU (0:R) 1=yU 0 (Z (v/u)/Z (1+w/u)):=by
  ext s;simp only[jI,wB,Set.mem_Iic,Set.mem_Ioc,bd X W S];constructor
  · exact fun ⟨Y,U,_⟩=>⟨U,Y⟩
  · exact fun ⟨U,Y⟩=>⟨Y,U,Y.trans O⟩
 rw[L,jv,z6]
lemma bf{u w v:R}(X:0<w)(W:w<=u)(V:v<u):yR (BM u w) (zh.restrict (yU (0:R) 1)) (wu v)=0:=by
 rw[wC (DM u w) xN,jw ((DM u w) xN)]
 have U:(BM u w ⁻¹' wu v)∩yU (0:R) 1=∅:=by
  apply Set.eq_empty_iff_forall_notMem.mpr;intro s Y;have T:=Kd X W ⟨Y.2.1.le,Y.2.2⟩;exact (uC T.1) (Y.1.trans_lt V)
 rw[U,measure_empty]
lemma be{u w v:R}(X:0<w)(W:w<=u)(V:u+w<=v):yR (BM u w) (zh.restrict (yU (0:R) 1)) (wu v)=1:=by
 rw[wC (DM u w) xN,jw ((DM u w) xN)]
 have U:(BM u w ⁻¹' wu v)∩yU (0:R) 1=yU 0 1:=by
  apply Set.inter_eq_right.mpr;intro s Y;exact (Kd X W ⟨Y.1.le,Y.2⟩).2.trans V
 rw[U,jv];norm_num
lemma bh{u w:R}(Y:0<w)(X:w<=u):yR (BM u w) (zh.restrict (yU (0:R) 1))=AG (Bl u w):=by
 let:zZ (zh.restrict (yU (0:R) 1)):=Mq;let:zZ (yR (BM u w) (zh.restrict (yU (0:R) 1))):=j3 (DM u w).aemeasurable;apply Measure.ext_of_Iic;intro v;by_cases W:v<u
 · rw[bf Y X W,a6 Y X W]
 · by_cases V:u+w<=v
   · rw[be Y X V,a5 Y X V]
   · have U:v∈yJ u (u+w):=⟨xH W,(uB V).le⟩
     rw[bg Y X U,a7 Y X U]
lemma V9{P:ze R}{a:R->R}(Y:∀x∈P,0<=a x)(X:∑x∈P,a x=1){u w:R}(W:0<w)(V:w<=u):yR Prod.fst (D0 P a (BM u w))=Go P a∧yR Prod.snd (D0 P a (BM u w))=AG (Bl u w):=by
 constructor
 · exact V5 Y X (DM u w)
 · rw[V6 P a (DM u w),bh W V]
lemma eX{P:D}(V:∀p∈P,p.Prime){I:R}(S:0< I)(n:N)(w:N->R)(F:D->R)(O:∀p∈P,0<=w p)(M:∀p∈P,w p<=I/((p:R)-1))(L:∀T∈P.powerset.filter (fun T=>T.card=n),0<=F T):Q (-(∑p∈P,Am I p))/(n.factorial:R)*(∑x∈univ.filter (yM:(Fin n->P)->Prop),(∏i,w (x i).val)*F (AB x))<=∑T∈P.powerset.filter (fun T=>T.card=n),Ab P I T*F T:=by
 rw[KH,←uw,xO _ (by exact_mod_cast jB n),uQ]
 apply uI;intro T U;have X:=ym.mp (zH.mp U).1;rw[Kx V X,Kw V S,←uw];apply ub _ (L T U);apply ua _ (u1 _).le;exact uL (fun p W=>O p (X W)) (fun p W=>M p (X W))
def FY{n:N}(P:D)(bin:P->Fin n)(T:D)(j:Fin n):N:=by
 exact (univ.filter (fun p:P=>p.val∈T∧bin p=j)).card
def EC{n:N}(P:D)(bin:P->Fin n)(T:D):Prop:=Bt (FY P bin T)
lemma d6{n:N}{P:D}(bin:P->Fin n)(x:Fin n->P)(V:yM x)(j:Fin n):FY P bin (AB x) j=A6 (fun i=>bin (x i)) j:=by
 have U:univ.filter (fun p:P=>p.val∈AB x∧bin p=j)=(univ.filter (fun i:Fin n=>bin (x i)=j)).image x:=by
  ext p;constructor
  · intro Y
    obtain⟨i,_,X⟩:=yq.mp (zH.mp Y).2.1;have W:x i=p:=y2 X;exact yq.mpr ⟨i,zH.mpr ⟨zq i,W.symm ▸ (zH.mp Y).2.2⟩,W⟩
  · intro Y
    obtain⟨i,X,rfl⟩:=yq.mp Y;exact zH.mpr ⟨zq _,yq.mpr ⟨i,zq i,rfl⟩,(zH.mp X).2⟩
 unfold FY;rw[U,yc _ V];simp[A6]
lemma d4{n:N}{P:D}(bin:P->Fin n)(x:Fin n->P)(Y:yM x):EC P bin (AB x)↔Bt (A6 (fun i=>bin (x i))):=by
 have X:FY P bin (AB x)=A6 (fun i=>bin (x i)):=funext (d6 bin x Y);simp only[EC,X]
lemma WG{α:Type*}[zd α](w:α->R)(gQx Keep:α->Prop)[zs gQx][zs Keep](Y:∀x,0<=w x):(∑x∈univ.filter gQx,w x)-(∑x∈univ.filter (fun x=>¬Keep x),w x)<=∑x∈univ.filter (fun x=>Keep x∧gQx x),w x:=by
 rw[uR,uR,uR,←uS];apply uI;intro x _;by_cases X:gQx x<;> by_cases W:Keep x<;> simp[X,W,Y x]
lemma WJ{α:Type*}[zd α][zj α](n:N)(w:α->R)(V:∀x,0<=w x){M jn:R}(W:0<M)(U:∑x,w x=M)(T:0<=jn)(S:∀x,w x/M<=jn):(∑x∈univ.filter (fun x:Fin n->α=>¬yM x),∏i,w (x i))<=M^n*((n:R)^2*jn):=by
 have P:∑x,w x/M=1:=by rw[←zD,U,div_self W.ne']
 have Y:=JG n (fun x=>w x/M) T (fun x=>un (V x) W.le) P S
 have O (x:Fin n->α):(∃i j:Fin n,i≠j∧x i=x j)↔¬yM x:=by
  rw[Function.not_injective_iff];aesop
 simp_rw[O] at Y
 have L (x:Fin n->α):Au (fun (_:Fin n) y=>w y/M) x=(∏i,w (x i))/M^n:=by
  rw[Au,xe];simp
 simp_rw[L,zI,zk,zl] at Y;rw[←uR,←zD] at Y;have h:=(ug (zB W n)).mp Y;simpa only[uv] using h
lemma eS{n:N}{P:D}(X:∀p∈P,p.Prime){I:R}(W:0< I)(bin:P->Fin n){M L jn:R}(H:0<M)(K:∑p∈P,Am I p=M)(G:0<=jn)(F:∀p∈P,Am I p/M<=jn)(E:L<=∑x:Fin n->P with Bt (A6 (fun i=>bin (x i))),∏i,Am I (x i).val):Q (-M)/(n.factorial:R)*(L-M^n*((n:R)^2*jn))<=D8 P I n (EC P bin):=by
 let w:P->R:=fun p=>Am I p.val;have J (p:P):0<=w p:=(EB W (X p.val p.property)).1;have d9:∑p,w p=M:=by simpa only[w,xT] using K
 have B:=WJ n w J H d9 G (fun p=>F p.val p.property);have A:=WG (fun x:Fin n->P=>∏i,w (x i)) (fun x=>Bt (A6 (fun i=>bin (x i)))) yM (fun x=>uM (fun i _=>J (x i)))
 have z:L-M^n*((n:R)^2*jn)<=∑x∈univ.filter (fun x:Fin n->P=>yM x∧Bt (A6 (fun i=>bin (x i)))),∏i,w (x i):=by
  exact (sub_le_sub E B).trans A
 have U:=eX X W n (Am I) (fun T=>if EC P bin T then 1 else 0) (fun p S=>(EB W (X p S)).1) (fun p S=>(EB W (X p S)).2) (fun T _=>by split_ifs<;> norm_num)
 rw[K] at U
 have y:(∑x∈univ.filter (yM:(Fin n->P)->Prop),(∏i,Am I (x i).val)*(if EC P bin (AB x) then 1 else 0))=∑x∈univ.filter (fun x:Fin n->P=>yM x∧Bt (A6 (fun i=>bin (x i)))),∏i,w (x i):=by
  rw[uR,uR];apply uH rfl;intro x _;by_cases O:yM x
  · simp only[O,if_true,xj,d4 bin x O,zI,zk,zl,w]
  · simp only[O,xh,false_and]
 rw[y] at U;have h:=(ua z (by positivity:0<=Q (-M)/(n.factorial:R))).trans U
 simpa only[D8,uR,zI,zk,zl,ite_and] using h
def Bg(A B:R)(j:N):D:=Af (A+B*2^j) (A+B*2^(j+1))
def Ap(A B:R)(n:N):D:=(zf n).biUnion (Bg A B)
def AC(B:R):R:=2*Ad/(B*Z 2)
lemma iW{A B:R}(Y:0<=A)(X:0<B)(j:N):Z 2*B*2^j/(A+B*2^j)<=Cn A B j:=by
 have V:(0:R)<2^j:=by positivity
 have U:0<A+B*2^j:=by positivity
 have T:0<1+(A/B)/(2:R)^j:=by positivity
 have W:Z 2*B*2^j/(A+B*2^j)=Z 2/(1+(A/B)/(2:R)^j):=by
  field_simp;ring
 rw[W];exact IN Y X j
lemma iV{A B C:R}(Y:0<=A)(X:0<B)(V:0<=C)(j:N):2*C/(A+B*2^j)<=(2*C/(B*Z 2))*Cn A B j:=by
 have U:0<Z (2:R):=uU (by norm_num)
 have W:0<A+B*2^j:=by positivity
 have T:(1:R)<=2^j:=uo (by norm_num)
 calc
  _<=(2*C*2^j)/(A+B*2^j):=uc (by nlinarith) W.le
  _=(2*C/(B*Z 2))*(Z 2*B*2^j/(A+B*2^j)):=by
   field_simp
  _<=_:=ua (iW Y X j) (by positivity)
lemma ja{A B I:R}(X:0<=A)(W:0<B)(O:Z 2<=A+B)(V:1<=I)(U:I<=2)(j:N):(1-AC B)*Cn A B j<=BG I (A+B*2^j) (A+B*2^(j+1)):=by
 have M:(1:R)<=2^j:=uo (by norm_num)
 have T:Z 2<=A+B*2^j:=by nlinarith
 have S:A+B*2^j<=A+B*2^(j+1):=by rw[zw];nlinarith
 have P:=(yE.mp (FX V U T S)).1;have L:=iV X W BZ.le j;change -(2*Ad/(A+B*2^j))<=BG I (A+B*2^j) (A+B*2^(j+1)) -Cn A B j at P;unfold AC;nlinarith
lemma KS{A B I:R}(W:0<=A)(V:0<B)(U:Z 2<=A+B)(T:1<=I)(S:I<=2)(j:N):(I*(1-AC B))*Cn A B j<=∑p∈Bg A B j,Am I p:=by
 have P:0< I:=by linarith
 have X:=ua (ja W V U T S j) P.le
 have O:I*BG I (A+B*2^j) (A+B*2^(j+1))=∑p∈Bg A B j,Am I p:=by
  unfold BG Bg;rw[uQ];apply uH rfl;intro p _;field_simp
 rw[O] at X;simpa only[uw] using X
lemma OD{B:R}(X:0<B)(Y:2*Ad<=B*Z 2):0<=AC B∧AC B<=1:=by
 have W:0<Z (2:R):=uU (by norm_num)
 unfold AC;exact⟨by positivity [BZ],(uD (by positivity)).mpr Y⟩
lemma KO{A B:R}(U:0<B){i j:N}(Y:i≠j):zm (Bg A B i) (Bg A B j):=by
 apply disjoint_left.mpr;intro p X W;obtain⟨_,T,S⟩:=As.mp X;obtain⟨_,P,O⟩:=As.mp W;rcases xV Y with Y | Y
 · have V:(2:R)^(i+1)<=2^j:=um (by norm_num) (by omega)
   nlinarith
 · have V:(2:R)^(j+1)<=2^i:=um (by norm_num) (by omega)
   nlinarith
lemma HE(A B:R){n j:N}(Y:j<n):Bg A B j⊆Ap A B n:=by
 intro p X;exact yp.mpr ⟨j,yn.mpr Y,X⟩
lemma OF(A B:R)(n:N)(p:Ap A B n):∃j:Fin n,p.val∈Bg A B j.val:=by
 obtain⟨j,Y,X⟩:=yp.mp p.property;exact⟨⟨j,yn.mp Y⟩,X⟩
def CA(A B:R)(n:N)(p:Ap A B n):Fin n:=Classical.choose (OF A B n p)
lemma KQ(A B:R)(n:N)(p:Ap A B n):p.val∈Bg A B (CA A B n p).val:=Classical.choose_spec (OF A B n p)
lemma KP{A B:R}(Y:0<B)(n:N)(p:Ap A B n)(j:Fin n):CA A B n p=j↔p.val∈Bg A B j.val:=by
 constructor
 · intro h
   simpa only[h] using KQ A B n p
 · intro X
   apply wo;by_contra h;exact (disjoint_left.mp (KO Y h)) (KQ A B n p) X
lemma i5{A B:R}(X:0<B)(n:N)(wQ:N->R)(j:Fin n):EM (fun p:Ap A B n=>wQ p.val) (CA A B n) j=∑p∈Bg A B j.val,wQ p:=by
 unfold EM;apply sum_bij (fun p _=>p.val)
 · intro p Y
   exact (KP X n p j).mp (zH.mp Y).2
 · intro p _ q _ W
   exact y2 W
 · intro p Y
   let q:Ap A B n:=⟨p,HE A B j.isLt Y⟩;exact⟨q,zH.mpr ⟨zq _,(KP X n q j).mpr Y⟩,rfl⟩
 · intro p _
   rfl
lemma B1{A B:R}(U:0<B)(n:N):Ap A B n=Af (A+B) (A+B*2^n):=by
 induction n with
 | zero=>
   ext p;simp only[Ap,range_zero,biUnion_empty,notMem_empty,As,pow_zero,zk];exact⟨y3,fun ⟨_,Y,X⟩=>(uC X) Y⟩
 | succ n ih=>
   have T:(1:R)<=2^n:=uo (by norm_num)
   have W:A+B<=A+B*2^n:=by nlinarith
   have V:A+B*2^n<=A+B*2^(n+1):=by rw[zw];nlinarith
   calc
    Ap A B (n+1)=Ap A B n∪Bg A B n:=by
     simp only[Ap,range_add_one,biUnion_insert,union_comm]
    _=_:=by rw[ih,Bg,IB W V]
lemma i3{n:N}(V:0<n){A B I:R}(W:0<=A)(X:0<B)(U:Z 2<=A+B)(T:1<=I)(S:I<=2)(P:2*Ad<=B*Z 2){J:N}(O:A/B<=(2:R)^J):((n:R)^n/n)*(I*(1-AC B)*Z 2)^n*Q (-(J:R)*Z (1+A/B)-2)<=∑x:Fin n->Ap A B n with
    Bt (A6 (fun i=>CA A B n (x i))),∏i,Am I (x i).val:=by
 have M:0<=I*(1-AC B):=ue (by linarith) (yD.mpr (OD X P).2)
 have L (j:Fin n):(I*(1-AC B))*Cn A B j.val<=EM (fun p:Ap A B n=>Am I p.val) (CA A B n) j:=by
  rw[i5 X];exact KS W X U T S j.val
 exact jd V (fun p:Ap A B n=>Am I p.val) (CA A B n) W X M O L
lemma OG{B:R}(Y:0<B)(W:4*Ad<=B*Z 2):AC B<=1/2:=by
 have X:0<B*Z 2:=uq Y (uU (by norm_num))
 unfold AC;apply (ug X).mpr;linarith
lemma i8{n:N}(S:0<n){A B I:R}(W:0<=A)(X:0<B)(P:Z 2<=A+B)(V:1<=I)(O:I<=2)(M:4*Ad<=B*Z 2):0<∑p∈Ap A B n,Am I p:=by
 have J:=OG X M;have U:0< I:=yH.trans_le V;have L:0< I*(1-AC B):=uq U (by linarith)
 have K:0<∑p∈Bg A B 0,Am I p:=(uq L (KN W X 0)).trans_le (KS W X P V O 0);apply K.trans_le;apply uJ (HE A B S);intro p T _;rw[B1 X] at T;exact (EB U (As.mp T).1).1
lemma i6{n:N}{A B I M:R}(V:0<B)(U:1<=I)(T:I<=2)(S:0<M){p:N}(W:p∈Ap A B n):Am I p/M<=4*Q (-(A+B))/M:=by
 rw[B1 V] at W;have X:=As.mp W;have P:(0:R)<p:=mod_cast X.1.pos
 have O:1/(p:R)<=Q (-(A+B)):=by
  rw[zM,←zK];exact uf (u1 _) ((xx P).mp X.2.1).le
 apply uc _ S.le
 calc
  _<=4/(p:R):=(FU U T X.1).2
  _<=_:=by
   simpa only[z2] using ua O (by norm_num:(0:R)<=4)
def F2(A B I:R)(n:N):R:=D8 (Ap A B n) I n (EC (Ap A B n) (CA A B n))
lemma OH{A B I:R}(J:0<=A)(W:0<B)(V:Z 2<=A+B)(U:1<=I)(T:I<=2)(n:N):(∑p∈Ap A B n,Am I p)<=I*n*Z 2+2*I*Ad/(A+B):=by
 have X:0<A+B:=by positivity
 have S:0< I:=by linarith
 have H:(1:R)<=2^n:=uo (by norm_num)
 have P:A+B<=A+B*2^n:=by nlinarith
 have O:0<A+B*2^n:=by positivity
 have M:(A+B*2^n)/(A+B)<=(2:R)^n:=by
  apply (ug X).mpr;nlinarith
 have G:Z ((A+B*2^n)/(A+B))<=n*Z 2:=by
  have h:=uX (up O X) M;simpa only[uZ] using h
 have F:=(yE.mp (FX U T V P)).2;have L:BG I (A+B) (A+B*2^n)<=n*Z 2+2*Ad/(A+B):=by linarith
 have K:(∑p∈Ap A B n,Am I p)=I*BG I (A+B) (A+B*2^n):=by
  rw[B1 W];unfold BG;rw[uQ];apply uH rfl;intro p _;field_simp
 rw[K]
 calc
  _<=I*(n*Z 2+2*Ad/(A+B)):=ua L S.le
  _=_:=by ring
lemma bp{xi:R}(X:0<=xi)(W:xi<=1/2):-2*xi<=Z (1-xi):=by
 have Y:0<1-xi:=by linarith
 have h:=one_sub_inv_le_log_of_pos Y
 have V:(1-xi)⁻¹<=1+2*xi:=by
  rw[←zK];apply (ug Y).mpr;nlinarith[ua W X]
 linarith
lemma bW{xi:R}(Y:0<=xi)(X:xi<=1/2)(n:N):Q (-2*(n:R)*xi)<=(1-xi)^n:=by
 have W:0<1-xi:=by linarith
 have h:=ua (bp Y X) (yK n)
 calc
  _<=Q ((n:R)*Z (1-xi)):=yk.mpr (by nlinarith)
  _=_:=by rw[u5,u3 W]
lemma OV{n:N}(X:0<n){Y xi M W err d9:R}(V:0<Y)(U:0<=xi)(T:xi<=1/2)(J:M<=Y*n+err)(S:((n:R)^n/n)*(Y*(1-xi))^n*Q (-d9)<=W):Q (-(n:R)*(Y-1-Z Y)-err-d9-2*n*xi)/(Q 1*(n:R)^2)<=Q (-M)/n.factorial*W:=by
 have H:(0:R)<n:=mod_cast X;have P:(0:R)<n.factorial:=mod_cast wv n;have G:0<1-xi:=by linarith
 have O:=cg V X;have L:=bW U T n;have K:Q (-Y*n-err)<=Q (-M):=yk.mpr (by linarith)
 calc
  _=(Q (-(n:R)*(Y-1-Z Y))/(Q 1*(n:R)^2)*Q (-err-d9))*Q (-2*n*xi):=by
   rw[show -(n:R)*(Y-1-Z Y)-err-d9-2*n*xi=(-(n:R)*(Y-1-Z Y)+(-err-d9))+(-2*n*xi) by ring,u4,u4]
   ring
  _<=(Q (-Y*n)*(Y*n)^n/n.factorial/n*Q (-err-d9))*(1-xi)^n:=us (ub O (u1 _).le) L (u1 _).le (by positivity)
  _=Q (-Y*n-err)/n.factorial*(((n:R)^n/n)*(Y*(1-xi))^n*Q (-d9)):=by
   simp only[z5,exp_sub,zM];ring
  _<=_:=us (uc K P.le) S (by positivity) (by positivity)
lemma i2{n:N}(W:0<n){A B I:R}(V:0<=A)(X:0<B)(U:Z 2<=A+B)(T:1<=I)(S:I<=2)(E:4*Ad<=B*Z 2){J:N}(M:A/B<=(2:R)^J):Q (-(n:R)*(I*Z 2-1-Z (I*Z 2)) -2*I*Ad/(A+B) -J*Z (1+A/B)-2-2*n*AC B)/(Q 1*(n:R)^2)<=Q (-(∑p∈Ap A B n,Am I p))/n.factorial*(∑x:Fin n->Ap A B n with
    Bt (A6 (fun i=>CA A B n (x i))),∏i,Am I (x i).val):=by
 have P:0<Z (2:R):=uU (by norm_num)
 have O:2*Ad<=B*Z 2:=by
  linarith[BZ]
 have L:=(OD X O).1
 have K:AC B<=1/2:=by
  unfold AC;apply (ug (uq X P)).mpr;linarith
 have H:(∑p∈Ap A B n,Am I p)<=(I*Z 2)*n+2*I*Ad/(A+B):=by
  simpa only[uw,uv,xs] using OH V X U T S n
 have G:=i3 W V X U T S O M
 have F:((n:R)^n/n)*((I*Z 2)*(1-AC B))^n*Q (-(J*Z (1+A/B)+2))<=∑x:Fin n->Ap A B n with
    Bt (A6 (fun i=>CA A B n (x i))),∏i,Am I (x i).val:=by
  rw[show (I*Z 2)*(1-AC B)=I*(1-AC B)*Z 2 by ring,show -(J*Z (1+A/B)+2)=-(J:R)*Z (1+A/B)-2 by ring]
  exact G
 have h:=OV W (uq (by linarith:0< I) P) L K H F
 simpa only[sub_add_eq_sub_sub] using h
lemma ch{M:R}(Y:0<=M)(n:N):Q (-M)*M^n/(n.factorial:R)<=1:=by
 calc
  _=Q (-M)*(M^n/(n.factorial:R)):=by ring
  _<=Q (-M)*Q M:=ua (pow_div_factorial_le_exp M Y n) (u1 _).le
  _=1:=by rw[←u4,neg_add_cancel,exp_zero]
lemma i7{n:N}(T:0<n){A B I:R}(W:0<=A)(X:0<B)(S:Z 2<=A+B)(V:1<=I)(P:I<=2)(O:4*Ad<=B*Z 2):B*Z 2/(2*(A+B))<=∑p∈Ap A B n,Am I p:=by
 have K:=OG X O;have M:(1:R)/2<=I*(1-AC B):=by nlinarith
 have J:0<Z (2:R):=uU (by norm_num)
 have H:0<1+A/B:=by positivity
 have L:B*Z 2/(2*(A+B))=(1/2:R)*(Z 2/(1+A/B)):=by
  field_simp;ring
 calc
  _=(1/2:R)*(Z 2/(1+A/B)):=L
  _<=(1/2:R)*Cn A B 0:=by
   apply ua _ (by norm_num)
   simpa only[pow_zero,div_one] using IN W X 0
  _<=I*(1-AC B)*Cn A B 0:=ub M (KN W X 0).le
  _<=∑p∈Bg A B 0,Am I p:=KS W X S V P 0
  _<=_:=by
   apply uJ (HE A B T);intro p U _;rw[B1 X] at U;exact (EB (yH.trans_le V) (As.mp U).1).1
lemma i4{n:N}(O:0<n){A B I:R}(L:0<=A)(V:0<B)(K:Z 2<=A+B)(U:1<=I)(S:I<=2)(H:4*Ad<=B*Z 2){J:N}(F:A/B<=(2:R)^J):Q (-(n:R)*(I*Z 2-1-Z (I*Z 2)) -2*I*Ad/(A+B) -J*Z (1+A/B)-2-2*n*AC B)/(Q 1*(n:R)^2) -(8*(n:R)^2*(A+B)/(B*Z 2))*Q (-(A+B))<=F2 A B I n:=by
 let P:=Ap A B n;let M:=∑p∈P,Am I p
 let W:=∑x:Fin n->P with
  Bt (A6 (fun i=>CA A B n (x i))),∏i,Am I (x i).val
 let jn:=4*Q (-(A+B))/M;have G:0<M:=i8 O L V K U S H;have E:0<=jn:=by dsimp[jn];positivity
 have d9 (p:N) (T:p∈P):p.Prime:=by
  change p∈Ap A B n at T;rw[B1 V] at T;exact (As.mp T).1
 have z:=eS d9 (yH.trans_le U) (CA A B n) G rfl E (fun _ T=>i6 V U S G T) (z7 W);have y:=i2 O L V K U S H F
 have w:Q (-M)/(n.factorial:R)*(M^n*((n:R)^2*jn))<=(n:R)^2*jn:=by
  calc
   _=(Q (-M)*M^n/(n.factorial:R))*((n:R)^2*jn):=by ring
   _<=1*((n:R)^2*jn):=ub (ch G.le n) (by positivity)
   _=_:=zu _
 have v:B*Z 2/(2*(A+B))<=M:=i7 O L V K U S H;have s:0<Z (2:R):=uU (by norm_num)
 have r:0<A+B:=by positivity
 have u:jn<=(8*(A+B)/(B*Z 2))*Q (-(A+B)):=by
  calc
   _<=(4*Q (-(A+B)))/(B*Z 2/(2*(A+B))):=ud (by positivity) (by positivity) v
   _=_:=by field_simp;ring
 have t:(n:R)^2*jn<=(8*(n:R)^2*(A+B)/(B*Z 2))*Q (-(A+B)):=by
  calc
   _<=(n:R)^2*((8*(A+B)/(B*Z 2))*Q (-(A+B))):=ua u (uk (n:R))
   _=_:=by ring
 calc
  _<=_-(n:R)^2*jn:=sub_le_sub_left t _
  _<=Q (-M)/(n.factorial:R)*W -Q (-M)/(n.factorial:R)*(M^n*((n:R)^2*jn)):=sub_le_sub y w
  _=Q (-M)/(n.factorial:R)*(W-M^n*((n:R)^2*jn)):=by ring
  _<=_:=z
def Aj(k:N):R:=10*(k:R)^3
def Aq(k:N):R:=(501/500:R)*((k:R)^2+3)
def CS(k:N):N:=⌈zr (k:R)⌉₊
lemma Eg(k:N):0<=Aj k:=by
 unfold Aj;positivity
lemma BK(k:N):0<Aq k:=by
 unfold Aq;positivity
lemma Lj(k:N):(k:R)<=Aq k:=by
 unfold Aq;nlinarith[uk ((k:R)-1/2)]
lemma HQ(k:N):Aj k/Aq k<=10*k:=by
 apply (ug (BK k)).mpr;unfold Aj Aq;nlinarith[zQ (yK (α:=R) k) 3,yK (α:=R) k]
lemma Lm(k:N):Z 2<=Aj k+Aq k:=by
 have Y:Z (2:R)<=1:=by
  have h:=uT (by norm_num:(0:R)<2)
  norm_num at h;exact h
 have X:=Eg k;unfold Aq;nlinarith[uk (k:R)]
lemma HP:zg Aq zc zc:=x2 Lj (uE (R:=R))
lemma Qp:zg (fun k=>Aj k+Aq k) zc zc:=x2 (fun k=>by linarith[Eg k]) HP
lemma ii:zg (fun k:N=>Z (k:R)/zr (k:R)) zc (𝓝 0):=by
 simpa only[y4,sqrt_eq_rpow] using (isLittleO_log_rpow_atTop (by norm_num:(0:R)<1/2)).tendsto_div_nhds_zero.comp
   (uE (R:=R))
lemma Ox(c:R):zg (fun k:N=>(c+Z (k:R))/zr (k:R)) zc (𝓝 0):=by
 have Y:zg (fun k:N=>zr (k:R)) zc zc:=tendsto_sqrt_atTop.comp (uE (R:=R));simpa only[add_div,zT] using (Y.const_div_atTop c).add ii
lemma I0(k:N):zr (k:R)<=(CS k:R)∧(CS k:R)<=zr (k:R)+1:=⟨y1 _,(wn (sqrt_nonneg _)).le⟩
lemma Qn{k:N}(Y:0<k):(CS k:R)<=2*zr (k:R):=by
 have X:(1:R)<=k:=mod_cast Y;have W:=one_le_sqrt.mpr X;linarith[(I0 k).2]
lemma Qu:∀ᶠ k in zc,Aj k/Aq k<=(2:R)^CS k:=by
 have Y:0<Z (2:R):=uU (by norm_num)
 filter_upwards[(Ox (Z 10)).eventually_lt_const Y,u9 0] with k W V
 have X:(0:R)<k:=mod_cast V;have U:0<zr (k:R):=sqrt_pos.mpr X;have S:=(ui U).mp W;have P:=ub (I0 k).1 Y.le
 have T:10*(k:R)<=(2:R)^CS k:=by
  apply (u6 (by positivity) (by positivity)).mp
  rw[uW (by norm_num) X.ne',uZ]
  nlinarith
 exact (HQ k).trans T
lemma Qt{k:N}(Y:0<k):Z (1+Aj k/Aq k)<=Z 11+Z (k:R):=by
 have W:(1:R)<=k:=mod_cast Y;have X:(0:R)<k:=mod_cast Y;have V:0<=Aj k/Aq k:=un (Eg k) (BK k).le
 have h:=uX (by positivity:0<1+Aj k/Aq k)
  (show 1+Aj k/Aq k<=11*(k:R) by
   linarith[HQ k])
 rwa [uW (by norm_num) X.ne'] at h
lemma Qs{k:N}(Y:0<k):(CS k:R)*Z (1+Aj k/Aq k)/k<=2*((Z 11+Z (k:R))/zr (k:R)):=by
 have V:0<=Aj k/Aq k:=un (Eg k) (BK k).le;have X:0<=Z (1+Aj k/Aq k):=uV (by linarith)
 have W:=us (Qn Y) (Qt Y) X (by positivity)
 calc
  _<=(2*zr (k:R)*(Z 11+Z (k:R)))/k:=uc W (yK k)
  _=2*(Z 11+Z (k:R))*(zr (k:R)/k):=by ring
  _=_:=by rw[sqrt_div_self'];ring
lemma Qr:zg (fun k:N=>(CS k:R)*Z (1+Aj k/Aq k)/k) zc (𝓝 0):=by
 have Y:zg (fun k:N=>2*((Z 11+Z (k:R))/zr (k:R))) zc (𝓝 0):=by
  simpa using (Ox (Z 11)).const_mul 2
 apply squeeze_zero' _ _ Y
 · exact yX fun k=>un (ue (yK _) (uV (by
     have h:=un (Eg k) (BK k).le;linarith))) (yK k)
 · exact (u9 0).mono fun _ X=>Qs X
lemma Ln:zg (fun k=>AC (Aq k)) zc (𝓝 0):=by
 have h:=(HP.const_div_atTop (2*Ad)).div_const (Z 2);simpa only[AC,div_div,zero_div] using h
def HO(I:R)(k:N):R:=2*I*Ad/(Aj k+Aq k)+(CS k:R)*Z (1+Aj k/Aq k)+2+2*k*AC (Aq k)
lemma Qq(I:R):zg (fun k:N=>HO I k/k) zc (𝓝 0):=by
 have X:zg (fun k:N=>(k:R)) zc zc:=uE;have W:=(Qp.const_div_atTop (2*I*Ad)).div_atTop X
 have V:zg (fun k:N=>
   (2*k*AC (Aq k))/k) zc (𝓝 0):=by
  apply (show zg (fun k=>2*AC (Aq k)) zc (𝓝 0) by simpa using Ln.const_mul 2).congr'
  filter_upwards[u9 0] with k U
  have T:(k:R)≠0:=mod_cast U.ne';field_simp
 simpa only[HO,add_div,zT] using ((W.add Qr).add (xQ (2:R))).add V
end V859
end
section
namespace V859
open Real
def ED(m:N)(G M zR q9 Pmin:R):R:=12*(6*G)^m*(1+2*q9/Pmin)^m*(2*q9+zR)^(m+1)/(M^(m+1)*q9^(m-1))
lemma Nx(m:N){c:R}(Y:0<=c)(X:c<=1000):36*c^m<=(1000:R)^(m+1):=by
 calc
  _<=(1000:R)*1000^m:=us (by norm_num) (ul Y X m) (zQ Y m) (by norm_num)
  _=_:=by rw[zw];ring
lemma b9{M:R}(Y:0<M)(u:R)(k ll9 n:N):(M^u)^k/(M^ll9*M^n)=M^(u*(k:R)-((ll9:R)+(n:R))):=by
 rw[←rpow_mul_natCast Y.le,←u7 M ll9,←u7 M n,←rpow_add Y,←rpow_sub Y]
lemma Nw{M q9:R}(Y:0<M)(X:0< q9){m:N}(W:1<=m):q9^(m+1)/(M^(m+1)*q9^(m-1))=q9^2/M^(m+1):=by
 cases m with
 | zero=> omega
 | succ n=>
  simp only[jW,zw];field_simp
lemma Od{m:N}{G M zR q9 Pmin V:R}(T:0<=G)(S:0<M)(P:0<=zR)(Y:0< q9)(X:q9<=Pmin)(W:q9<=V)(O:zR<=V):ED m G M zR q9 Pmin<=(36*(54:R)^m*G^m)*(V^(m+1)/(M^(m+1)*q9^(m-1))):=by
 have U:0<Pmin:=Y.trans_le X;have L:0<V:=Y.trans_le W
 have K:1+2*q9/Pmin<=3:=by
  have h:=(uD U).mpr X;rw[ut];linarith
 have J:2*q9+zR<=3*V:=by linarith
 unfold ED
 calc
  _<=12*(6*G)^m*3^m*(3*V)^(m+1)/(M^(m+1)*q9^(m-1)):=by gcongr
  _=_:=by
   rw[show (54:R)=6*3*3 by norm_num]
   simp only[z5,zw];ring
lemma ca{M q9:R}(X:1<M)(W:M<=q9){m:N}(V:8<=m):(M^(5/4:R))^(m+1)/(M^(m+1)*q9^(m-1))<=M^(-(m:R)/2):=by
 have Y:0<M:=by linarith
 have U:1<=m:=by omega
 have T:(8:R)<=m:=mod_cast V
 calc
  _<=(M^(5/4:R))^(m+1)/(M^(m+1)*M^(m-1)):=by
   apply ud (by positivity) (by positivity)
   exact ua (ul Y.le W (m-1)) (by positivity)
  _=M^((5/4:R)*((m:R)+1)-(((m:R)+1)+((m:R)-1))):=by
   rw[b9 Y,yZ,yW,wZ U,yW]
  _<=_:=xS X.le (by linarith)
lemma b8{M q9 a:R}(W:1<M)(X:0< q9)(V:q9<=M^a){m:N}(U:8<=m)(T:8*a<=(m:R)):q9^(m+1)/(M^(m+1)*q9^(m-1))<=M^(-(m:R)/2):=by
 have Y:0<M:=by linarith
 have S:(8:R)<=m:=mod_cast U;rw[Nw Y X (by omega)]
 calc
  _<=(M^a)^2/M^(m+1):=uc (ul X.le V 2) (by positivity)
  _=M^(2*a-((m:R)+1)):=by
   rw[←rpow_mul_natCast Y.le,←u7 M (m+1),←rpow_sub Y];congr 1;push_cast;ring
  _<=_:=xS W.le (by linarith)
lemma Oc{m:N}{G M zR q9 Pmin a:R}(X:0<=G)(V:1<M)(U:0<=zR)(T:zR<=M^(5/4:R))(S:M<=q9)(L:q9<=M^a)(P:q9<=Pmin)(O:8<=m)(K:8*a<=(m:R)):ED m G M zR q9 Pmin<=(1000:R)^(m+1)*G^m*M^(-(m:R)/2):=by
 have Y:0<M:=by linarith
 have W:0< q9:=Y.trans_le S
 have J:ED m G M zR q9 Pmin<=(36*(54:R)^m*G^m)*M^(-(m:R)/2):=by
  rcases le_total q9 (M^(5/4:R)) with H | F
  · exact (Od X Y U W P H T).trans (ua (ca V S O) (by positivity))
  · exact (Od X Y U W P zo (T.trans F)).trans (ua (b8 V W L O K) (by positivity))
 apply J.trans
 exact ub (ub (Nx m (by norm_num:(0:R)<=54) (by norm_num))
   (zQ X m)) (rpow_nonneg Y.le _)
lemma fU{m:N}{G M zR q9 Pmin:R}(T:0<=G)(W:0<M)(S:0<=zR)(Y:0<Pmin)(X:Pmin<=q9)(P:zR<=Pmin)(V:1<=m):ED m G M zR q9 Pmin<=(36*(54:R)^m*G^m)*(q9^2*(q9/Pmin)^m/M^(m+1)):=by
 have U:0< q9:=Y.trans_le X
 have O:1+2*q9/Pmin<=3*(q9/Pmin):=by
  have h:=(one_le_div Y).mpr X;rw[ut];linarith
 have L:2*q9+zR<=3*q9:=by linarith
 unfold ED
 calc
  _<=12*(6*G)^m*(3*(q9/Pmin))^m*(3*q9)^(m+1)/(M^(m+1)*q9^(m-1)):=by gcongr
  _=(36*(54:R)^m*G^m)*(q9/Pmin)^m*(q9^(m+1)/(M^(m+1)*q9^(m-1))):=by
   rw[show (54:R)=6*3*3 by norm_num]
   simp only[z5,zw];ring
  _=_:=by rw[Nw W U V];ring
lemma b7{M q9 Pmin U a:R}(V:1<M)(X:0< q9)(W:0<Pmin)(T:q9<=U)(S:U<=M^a)(P:U/(2*M^(1/8:R))<=Pmin){m:N}(O:8<=m)(K:8*a<=(m:R)):q9^2*(q9/Pmin)^m/M^(m+1)<=(2:R)^m*M^(-(m:R)/2):=by
 have Y:0<M:=by linarith
 have J:(8:R)<=m:=mod_cast O
 have L:q9/Pmin<=2*M^(1/8:R):=by
  apply (ug W).mpr;have h:=(ug (show 0<2*M^(1/8:R) by positivity)).mp P
  nlinarith
 calc
  _<=(M^a)^2*(2*M^(1/8:R))^m/M^(m+1):=uc (us (ul X.le (T.trans S) 2) (ul (un X.le W.le) L m) (zQ (un X.le W.le) m) (uk _)) (by positivity)
  _=(2:R)^m*((M^a)^2*(M^(1/8:R))^m/M^(m+1)):=by
   rw[z5];ring
  _=(2:R)^m*M^(a*2+(1/8:R)*(m:R)-((m:R)+1)):=by
   rw[←rpow_mul_natCast Y.le,←rpow_mul_natCast Y.le,←rpow_add Y,←u7 M (m+1),←rpow_sub Y];norm_num
  _<=_:=ua (xS V.le (by linarith)) (by positivity)
lemma fT{m:N}{G M zR q9 Pmin U a:R}(X:0<=G)(T:1<M)(S:0<=zR)(Y:0<Pmin)(W:Pmin<=q9)(P:zR<=Pmin)(O:q9<=U)(L:U<=M^a)(K:U/(2*M^(1/8:R))<=Pmin)(J:8<=m)(H:8*a<=(m:R)):ED m G M zR q9 Pmin<=(1000:R)^(m+1)*G^m*M^(-(m:R)/2):=by
 have V:0<M:=by linarith
 have F:0< q9:=Y.trans_le W
 calc
  _<=(36*(54:R)^m*G^m)*(q9^2*(q9/Pmin)^m/M^(m+1)):=fU X V S Y W P (by omega)
  _<=(36*(54:R)^m*G^m)*((2:R)^m*M^(-(m:R)/2)):=ua (b7 T F Y O L K J H) (by positivity)
  _=(36*(108:R)^m*G^m)*M^(-(m:R)/2):=by
   rw[show (108:R)=54*2 by norm_num,z5]
   ring
  _<=_:=ub (ub (Nx m (by norm_num:(0:R)<=108) (by norm_num))
    (zQ X m)) (rpow_nonneg V.le _)
open Finset
lemma c1{β:Type*}{m:N}{P:Fin m->D}(F:Set (zi (1:R))){Y:R}(K:0<Y){U:N}(H:2<U)(G:∀jn∈F,‖jn‖<=1/Y)(sJ:D)(mZ:ze β)(J:β->D)(sF:β->Set (zi (1:R)))(O:∀b∈mZ,F⊆sF b)(E:∀q:N,2<=q->q<=U->Y/2<(q:R)->q∈sJ∨∃b∈mZ,q∈J b){x:(i:Fin m)->P i}(d9:GH F (U:R) x):EV F sJ (U:R) x∨∃b∈mZ,EV (sF b) (J b) (U:R) x:=by
 obtain⟨jn,W,B,M⟩:=d9;obtain⟨q,L,A,a,V,T⟩:=iS jn (by omega) B
 have z:=f1 K (by exact_mod_cast H) L a V
  (G jn W) T
 rcases E q L A z with y | ⟨b,S,w⟩
 · exact wh ⟨jn,W,q,y,a,V,T,M⟩
 · exact wa ⟨b,S,jn,O b S W,q,w,a,V,T,fun i=>O b S (M i)⟩
lemma ah{β:Type*}{m:N}(P:Fin m->D)(wQ:Fin m->N->R)(V:∀i p,p∈P i->0<=wQ i p)(F:Set (zi (1:R)))(U:R)(sJ:D)(mZ:ze β)(J:β->D)(sF:β->Set (zi (1:R)))(T:∀x:(i:Fin m)->P i,GH F U x->EV F sJ U x∨∃b∈mZ,EV (sF b) (J b) U x):D7 P wQ F U<=Dj P wQ F sJ U+∑b∈mZ,Dj P wQ (sF b) (J b) U:=by
 let W:((i:Fin m)->P i)->R:=Au (fun i p=>wQ i p.val);have Y (x:(i:Fin m)->P i):0<=W x:=Et (fun i p=>V i p.val p.property) x;let E:β->((i:Fin m)->P i)->Prop:=fun b x=>EV (sF b) (J b) U x
 have S (x:(i:Fin m)->P i):W x*(if GH F U x then 1 else 0)<=W x*(if EV F sJ U x then 1 else 0)+W x*(if ∃b∈mZ,E b x then 1 else 0):=by
  by_cases X:GH F U x
  · rcases T x X with O | M
    · rw[zn X,zn O,zk]
      exact xr (ue (Y x) (by split_ifs<;> norm_num))
    · have L:∃b∈mZ,E b x:=M
      rw[zn X,zn L,zk];exact ya (ue (Y x) (by split_ifs<;> norm_num))
  · rw[zp X,zl]
    exact xc (ue (Y x) (by split_ifs<;> norm_num))
     (ue (Y x) (by split_ifs<;> norm_num))
 have K:D7 P wQ F U<=Dj P wQ F sJ U+∑x:(i:Fin m)->P i,W x*(if ∃b∈mZ,E b x then 1 else 0):=by
  unfold D7 Dj;rw[←uP];exact uI (fun x _=>S x)
 apply K.trans;apply uj zo;exact Gp univ mZ W (fun x _=>Y x) E
lemma af{β:Type*}{m:N}(P:Fin m->D)(wQ:Fin m->N->R)(X:∀i p,p∈P i->0<=wQ i p)(F:Set (zi (1:R))){Y:R}(W:0<Y){U:N}(V:2<U)(T:∀jn∈F,‖jn‖<=1/Y)(sJ:D)(mZ:ze β)(J:β->D)(sF:β->Set (zi (1:R)))(S:∀b∈mZ,F⊆sF b)(O:∀q:N,2<=q->q<=U->Y/2<(q:R)->q∈sJ∨∃b∈mZ,q∈J b):D7 P wQ F (U:R)<=Dj P wQ F sJ (U:R)+∑b∈mZ,Dj P wQ (sF b) (J b) (U:R):=
 ah P wQ X F (U:R) sJ mZ J sF (fun _ M=>c1 F W V T sJ mZ J sF S O M)
lemma g2{β:Type*}(mZ:ze β)(M:β->R){M0 G:R}(Y:0<M0)(U:0<=G)(X:∀b∈mZ,M0<=M b)(m:N):(∑b∈mZ,(1000:R)^(m+1)*G^m*M b^(-(m:R)/2))<=(mZ.card:R)*(1000:R)^(m+1)*G^m*M0^(-(m:R)/2):=by
 have W:-(m:R)/2<=0:=div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (yK m)) (by norm_num)
 calc
  _<=∑_b∈mZ,(1000:R)^(m+1)*G^m*M0^(-(m:R)/2):=uI (fun b V=>ua (rpow_le_rpow_of_nonpos Y (X b V) W) (by positivity))
  _=_:=by simp;ring
lemma ag{β:Type*}{m:N}(P:Fin m->D)(wQ:Fin m->N->R)(X:∀i p,p∈P i->0<=wQ i p)(F:Set (zi (1:R))){Y:R}(W:0<Y){U:N}(V:2<U)(T:∀jn∈F,‖jn‖<=1/Y)(sJ:D)(mZ:ze β)(J:β->D)(sF:β->Set (zi (1:R)))(S:∀b∈mZ,F⊆sF b)(O:∀q:N,2<=q->q<=U->Y/2<(q:R)->q∈sJ∨∃b∈mZ,q∈J b){G Q0 M0:R}(L:0<=G)(K:0<M0)(M:β->R)(H:∀b∈mZ,M0<=M b)
  (E:Dj P wQ F sJ (U:R)<=Q0^2*(16*G/Y)^m)
  (d9:∀b∈mZ,Dj P wQ (sF b) (J b) (U:R)<=(1000:R)^(m+1)*G^m*M b^(-(m:R)/2)):
  D7 P wQ F (U:R)<=Q0^2*(16*G/Y)^m+(mZ.card:R)*(1000:R)^(m+1)*G^m*M0^(-(m:R)/2):=by
 apply (af P wQ X F W V T sJ mZ J sF S O).trans;apply uj E;exact (uI d9).trans (g2 mZ M K L H m)
open MeasureTheory
def FJ{ι:Type*}(P:ze ι)(a:ι->R)(f:ι->R)(x:R):R:=∑i∈P.filter (fun i=>f i=x),a i
lemma Wg{ι:Type*}{P:ze ι}{a:ι->R}(Y:∀i∈P,0<=a i)(f:ι->R)(x:R):0<=FJ P a f x:=uN (fun i X=>Y i (zH.mp X).1)
lemma gV{ι:Type*}(P:ze ι)(a:ι->R)(f:ι->R):(∑x∈P.image f,FJ P a f x)=∑i∈P,a i:=by
 exact sum_fiberwise_of_maps_to (fun i Y=>xL f Y) a
lemma Wf{ι:Type*}(P:ze ι)(a:ι->R)(f:ι->R)(v:R):B8 (P.image f) (FJ P a f) v=∑i∈P.filter (fun i=>f i<=v),a i:=by
 unfold B8 FJ;rw[yd];congr 1;ext i;simp only[zH];constructor
 · exact fun ⟨Y,_,X⟩=>⟨Y,X⟩
 · exact fun ⟨Y,X⟩=>⟨Y,xL f Y,X⟩
def DG{ι:Type*}(P:ze ι)(a:ι->R)(f:ι->R):zY R:=∑i∈P,yL (a i) • Measure.dirac (f i)
lemma V1{ι:Type*}{P:ze ι}{a:ι->R}(X:∀i∈P,0<=a i)(f:ι->R):Go (P.image f) (FJ P a f)=DG P a f:=by
 unfold Go DG
 calc
  _=∑x∈P.image f,∑i∈P.filter (fun i=>f i=x),yL (a i) • Measure.dirac (f i):=by
   apply uH rfl;intro x _;rw[FJ,ENNReal.ofReal_sum_of_nonneg (fun i Y=>X i (zH.mp Y).1),sum_smul];apply uH rfl;intro i Y;rw[(zH.mp Y).2]
  _=_:=sum_fiberwise_of_maps_to (fun i Y=>xL f Y) _
def GI(u w:R):ze R:=(Af u (u+w)).image (fun p:N=>Z (p:R))
def Ht(I u w:R):R->R:=FJ (Af u (u+w)) (BT I u (u+w)) (fun p:N=>Z (p:R))
lemma c4{u w x:R}(X:x∈GI u w):x∈yJ u (u+w):=by
 obtain⟨p,Y,rfl⟩:=Finset.mem_image.mp X;exact⟨(As.mp Y).2.1.le,(As.mp Y).2.2⟩
lemma Kq{I u w:R}(W:1<=I)(V:I<=2)(P:Z 2<=u)(U:0<w)(T:w<=u)(O:8*Ad<=w):(∀p∈Af u (u+w),0<=BT I u (u+w) p)∧(∑p∈Af u (u+w),BT I u (u+w) p)=1:=by
 have K:0<u:=U.trans_le T;have M:=(NH W V P U T O).1;have L:0<BG I u (u+w):=(by positivity:0<w/(4*u)).trans_le M
 have S:∀p∈Af u (u+w),0<=Am I p:=by
  intro p X
  exact (by positivity:0<=1/(p:R)).trans
   (FU W V (As.mp X).1).1
 constructor
 · intro p X
   exact un (S p X) (uN S)
 · rw[←NI (v:=u+w) (by linarith:0< I)]
   exact div_self L.ne'
lemma c9{I u w:R}(X:1<=I)(W:I<=2)(V:Z 2<=u)(U:0<w)(T:w<=u)(S:8*Ad<=w):(∀x∈GI u w,0<=Ht I u w x)∧(∑x∈GI u w,Ht I u w x)=1:=by
 have h:=Kq X W V U T S;constructor
 · intro x _
   exact Wg h.1 _ x
 · exact (gV _ _ _).trans h.2
lemma c8{I u w v:R}(W:1<=I)(V:I<=2)(U:Z 2<=u)(T:0<w)(S:w<=u)(P:8*Ad<=w)(X:v∈yJ u (u+w)):|B8 (GI u w) (Ht I u w) v -Z (v/u)/Z (1+w/u)|<=8*Ad/w:=by
 rw[GI,Ht,Wf];exact dg W V U T S P X.1 X.2
def Hv(I u w:R):zY R:=DG (Af u (u+w)) (BT I u (u+w)) (fun p:N=>Z (p:R))
def GK(I u w:R):zY (R ×R):=D0 (GI u w) (Ht I u w) (BM u w)
lemma dk{I u w:R}(U:1<=I)(T:I<=2)(S:Z 2<=u)(X:0<w)(W:w<=u)(P:8*Ad<=w):yR Prod.fst (GK I u w)=Hv I u w∧yR Prod.snd (GK I u w)=AG (Bl u w)∧GK I u w {z | |z.1-z.2|<=16*Ad}=1:=by
 have V:=c9 U T S X W P;have O:=V9 V.1 V.2 X W;refine⟨?_,O.2,?_⟩
 · exact O.1.trans (V1 (Kq U T S X W P).1 _)
 · exact V8 V.1 V.2 X W (fun _ M=>c4 M) (fun _ L=>c8 U T S X W P L)
def Kk(z:(R ×R) ×(R ×R)):R ×R:=(z.1.1-z.2.1,z.1.2-z.2.2)
lemma It:zA Kk:=by
 unfold Kk;fun_prop
def Fk(μ:zY (R ×R)):zY (R ×R):=yR Kk (μ.prod μ)
lemma bZ(μ:zY (R ×R))[SFinite μ]:yR Prod.fst (Fk μ)=yR (fun z:R ×R=>z.1-z.2) ((yR Prod.fst μ).prod (yR Prod.fst μ)):=by
 unfold Fk;rw[w1 xM It,Measure.map_prod_map μ μ xM xM,w1 (by fun_prop) (measurable_fst.prodMap xM)]
 rfl
lemma b1(μ:zY (R ×R))[SFinite μ]:yR Prod.snd (Fk μ)=yR (fun z:R ×R=>z.1-z.2) ((yR Prod.snd μ).prod (yR Prod.snd μ)):=by
 unfold Fk;rw[w1 xD It,Measure.map_prod_map μ μ xD xD,w1 (by fun_prop) (measurable_snd.prodMap xD)]
 rfl
lemma bY(μ:zY (R ×R))[zZ μ]{r:R}(X:μ {z | |z.1-z.2|<=r}=1):Fk μ {z | |z.1-z.2|<=2*r}=1:=by
 have W:MeasurableSet {z:R ×R | |z.1-z.2|<=2*r}:=by measurability
 rw[Fk,wC It W];apply le_antisymm prob_le_one
 have V:μ.prod μ ({z:R ×R | |z.1-z.2|<=r} ×ˢ {z:R ×R | |z.1-z.2|<=r})=1:=by
  rw[Measure.prod_prod,X,zu]
 rw[←V];apply measure_mono;intro z Y;change |(z.1.1-z.2.1)-(z.1.2-z.2.2)|<=2*r;have U:(z.1.1-z.2.1)-(z.1.2-z.2.2)=(z.1.1-z.1.2)-(z.2.1-z.2.2):=by ring
 rw[U];have T:|z.1.1-z.1.2|<=r:=Y.1;have S:|z.2.1-z.2.2|<=r:=Y.2;exact (abs_sub _ _).trans (by linarith)
lemma Mn(P:ze R)(a:R->R){q9:R->R}(Y:zA q9):zZ (D0 P a q9):=by
 let:zZ (zh.restrict (yU (0:R) 1)):=Mq;exact j3 ((GB P a).prodMk Y).aemeasurable
def FV(I u w:R):zY (R ×R):=Fk (GK I u w)
lemma dh{I u w:R}(V:1<=I)(U:I<=2)(T:Z 2<=u)(X:0<w)(W:w<=u)(S:8*Ad<=w):yR Prod.fst (FV I u w)=yR (fun z:R ×R=>z.1-z.2) ((Hv I u w).prod (Hv I u w))∧yR Prod.snd (FV I u w)=AG (CJ u w)∧FV I u w {z | |z.1-z.2|<=32*Ad}=1:=by
 let:zZ (GK I u w):=Mn _ _ (DM u w);have h:=dk V U T X W S;constructor
 · rw[FV,bZ,h.1]
 · constructor
   · rw[FV,b1,h.2.1,a8 X W]
   · have P:=bY _ h.2.2
     simpa only[FV,show 2*(16*Ad)=32*Ad by ring] using P
open scoped ENNReal
def D1{ι:Type*}(A:zS)(P:ze ι)(x:ι->R):zS:=⋃ S:P.powerset,Az A (∑i∈(S:ze ι),x i)
lemma GC{ι:Type*}{A:zS}{P:ze ι}{x:ι->R}{z:R}:z∈D1 A P x↔∃S:ze ι,S⊆P∧z-(∑i∈S,x i)∈A:=by
 constructor
 · intro Y
   obtain⟨S,X⟩:=y5.mp Y;exact⟨S.val,ym.mp S.property,X⟩
 · rintro ⟨S,X,Y⟩
   exact y5.mpr ⟨⟨S,ym.mpr X⟩,Y⟩
def Bn(A:zS)(d:R):zS:={z | ∃a∈A,|z-a|<=d}
lemma KC(A:zS):Bn A 0=A:=by
 ext z;constructor
 · rintro ⟨a,Y,X⟩
   have W:z=a:=sub_eq_zero.mp (abs_nonpos_iff.mp X);simpa only[W] using Y
 · intro V
   exact⟨z,V,by simp⟩
lemma J8{A:zS}(X:zC A)(d:R):zC (Bn A d):=by
 have W:Bn A d=(fun q:R ×R=>q.1+q.2) '' (A ×ˢ yJ (-d) d):=by
  ext z;constructor
  · rintro ⟨a,Y,V⟩
    refine⟨(a,z-a),⟨Y,?_⟩,by simp⟩
    exact yE.mp V
  · rintro ⟨⟨a,b⟩,⟨Y,U⟩,rfl⟩
    exact⟨a,Y,by simpa only[x8] using yE.mpr U⟩
 rw[W];exact (X.prod xU).image (by fun_prop)
lemma Np{A:zS}(Y:zC A)(d:R):MeasurableSet (Bn A d):=(J8 Y d).measurableSet
def Bc{ι:Type*}(A:zS)(P:ze ι)(x:ι->R)(d:R):zS:=D1 (Bn A d) P x
lemma GD{ι:Type*}{A:zS}{P:ze ι}{x:ι->R}{d z:R}:z∈Bc A P x d↔∃S:ze ι,S⊆P∧∃a∈A,|z-a-(∑i∈S,x i)|<=d:=by
 rw[Bc,GC];constructor
 · rintro ⟨S,Y,a,X,W⟩
   refine⟨S,Y,a,X,?_⟩;have V:z-a-(∑i∈S,x i)=z-(∑i∈S,x i)-a:=by ring
   rw[V];exact W
 · rintro ⟨S,Y,a,X,W⟩
   refine⟨S,Y,a,X,?_⟩;have V:z-(∑i∈S,x i)-a=z-a-(∑i∈S,x i):=by ring
   rw[V];exact W
def FH{n:N}(A:zS)(x:Fin n->R):zS:=⋃ b:Fin n->Bool,Az A (∑i,if b i then x i else 0)
lemma Fb{n:N}(A:zS)(x:Fin n->R):FH A x=D1 A univ x:=by
 ext z;constructor
 · intro Y
   obtain⟨b,X⟩:=y5.mp Y;refine GC.mpr ⟨univ.filter (fun i=>b i),zV _ _,?_⟩;change z-(∑i,if b i then x i else 0)∈A at X;simpa only[uR] using X
 · intro Y
   obtain⟨S,_,V⟩:=GC.mp Y;apply y5.mpr;refine⟨fun i=>decide (i∈S),?_⟩;change z-(∑i:Fin n,if decide (i∈S) then x i else 0)∈A
   have W:(∑i:Fin n,if decide (i∈S) then x i else 0)=∑i∈S,x i:=by
    simp only[decide_eq_true_eq];rw[←uR];simp
   rwa [W]
lemma JE(A:zS)(x:Fin 0->R):FH A x=A:=by
 ext z;constructor
 · intro Y
   obtain⟨b,X⟩:=y5.mp Y;simpa only[Az,Fin.sum_univ_zero,z6,wB] using X
 · intro Y
   refine y5.mpr ⟨fun _=>false,?_⟩;simpa only[Az,Fin.sum_univ_zero,z6,wB] using Y
lemma JD{n:N}(A:zS)(x:Fin n->R)(g:R):FH A (y6 x g)=FH A x∪Az (FH A x) g:=by
 have W (b:Fin (n+1)->Bool):(∑i:Fin (n+1),if b i then y6 x g i else 0)=(∑i:Fin n,if b i.castSucc then x i else 0)+if b (Fin.last n) then g else 0:=by
  rw[Fin.sum_univ_castSucc];simp only[wR,wS]
 ext z;constructor
 · intro X
   obtain⟨b,Y⟩:=y5.mp X;change z-(∑i,if b i then y6 x g i else 0)∈A at Y;rw[W b] at Y;cases U:b (Fin.last n)
   · apply wh
     apply y5.mpr;refine⟨fun i=>b i.castSucc,?_⟩;change z-(∑i:Fin n,if b i.castSucc then x i else 0)∈A;simpa only[U,Bool.false_eq_true,xh,zO] using Y
   · apply wa
     change z-g∈FH A x;apply y5.mpr;refine⟨fun i=>b i.castSucc,?_⟩;change z-g-(∑i:Fin n,if b i.castSucc then x i else 0)∈A;have V:z-g-(∑i:Fin n,if b i.castSucc then x i else 0)=z-((∑i:Fin n,if b i.castSucc then x i else 0)+g):=by ring
     rw[V];simpa only[U,if_true] using Y
 · rintro (X | X)
   · obtain⟨b,Y⟩:=y5.mp X
     apply y5.mpr;refine⟨y6 b false,?_⟩;change z-_∈A;rw[W];change z-(∑i:Fin n,if b i then x i else 0)∈A at Y;simpa only[wR,wS,Bool.false_eq_true,xh,zO] using Y
   · change z-g∈FH A x at X
     obtain⟨b,Y⟩:=y5.mp X;apply y5.mpr;refine⟨y6 b true,?_⟩;change z-_∈A;rw[W];simp only[wR,wS,if_true];have V:z-((∑i,if b i then x i else 0)+g)=z-g-(∑i,if b i then x i else 0):=by ring
     rw[V];exact Y
abbrev IP(n:N)(P:D):=↥n.divisors ⊕ (↥P ×↥n.divisors)
def Eo(n:N)(P:D):IP n P->N
 | .inl d=> d.val
 | .inr pd=> pd.1.val*pd.2.val
def EK(n:N)(P:D):D:=univ.image (Eo n P)
lemma Uz(n:N)(P:D)(i:IP n P):Eo n P i∣n*∏p∈P,p:=by
 cases i with
 | inl d=> exact dvd_mul_of_dvd_left (y7.mp d.property).1 _
 | inr pd=>
  have Y:pd.1.val∣∏p∈P,p:=dvd_prod_of_mem id pd.1.property;have X:pd.2.val∣n:=(y7.mp pd.2.property).1;simpa only[Eo,wJ] using Nat.mul_dvd_mul Y X
lemma UA{n:N}{P:D}(X:∀p∈P,p.Prime)(U:∀p∈P,¬p∣n):yM (Eo n P):=by
 intro i j Y;have V (p:P) (d:n.divisors):¬p.val∣d.val:=fun h=>U p.val p.property (h.trans (y7.mp d.property).1);cases i with
 | inl d=>
  cases j with
  | inl e=> exact zy Sum.inl (y2 Y)
  | inr pe=>
   change d.val=pe.1.val*pe.2.val at Y;exact y3 (V pe.1 d (Y.symm ▸ dvd_mul_right pe.1.val pe.2.val))
 | inr pd=>
  cases j with
  | inl e=>
   change pd.1.val*pd.2.val=e.val at Y;exact y3 (V pd.1 e (Y ▸ dvd_mul_right pd.1.val pd.2.val))
  | inr qe=>
   change pd.1.val*pd.2.val=qe.1.val*qe.2.val at Y;have T:pd.1.val∣qe.1.val*qe.2.val:=Y ▸ dvd_mul_right pd.1.val pd.2.val
   have W:pd.1.val=qe.1.val:=by
    rcases (X pd.1.val pd.1.property).dvd_mul.mp T with W | S
    · exact (Nat.prime_dvd_prime_iff_eq (X pd.1.val pd.1.property) (X qe.1.val qe.1.property)).mp W
    · exact y3 (V pd.1 qe.2 S)
   have O:pd.2.val=qe.2.val:=by
    rw[←W] at Y;exact Nat.eq_of_mul_eq_mul_left (X pd.1.val pd.1.property).pos Y
   exact zy Sum.inr (Prod.ext (y2 W) (y2 O))
lemma bD{n d:N}{P:D}:d∈EK n P↔d∈n.divisors∨∃p∈P,∃e∈n.divisors,d=p*e:=by
 constructor
 · intro Y
   obtain⟨i,_,rfl⟩:=yq.mp Y;cases i with
   | inl e=> exact wh e.property
   | inr pe=> exact wa ⟨pe.1.val,pe.1.property,pe.2.val,pe.2.property,rfl⟩
 · intro Y
   rcases Y with Y | ⟨p,X,e,W,rfl⟩
   · exact yq.mpr ⟨.inl ⟨d,Y⟩,zq _,rfl⟩
   · exact yq.mpr ⟨.inr (⟨p,X⟩,⟨e,W⟩),zq _,rfl⟩
lemma TO{n:N}{P:D}(Y:∀p∈P,p.Prime)(X:∀p∈P,¬p∣n)(x:zi (1:R)):Aw (Eo n P) x=∑d∈EK n P,‖d • x‖^2:=by
 rw[EK,xk]
 · rfl
 · exact fun _ _ _ _ h=>UA Y X h
lemma LX(n:N)(P:D)(x:zi (1:R)):Aw (Eo n P) x=Aw (fun d:n.divisors=>d.val) x+∑p∈P,Aw (fun d:n.divisors=>d.val) (p • x):=by
 unfold Aw;simp only[IP,Fintype.sum_sum_type,Fintype.sum_prod_type,Eo];apply zy (fun z:R=>(∑d:n.divisors,‖d.val • x‖^2)+z);rw[xT P (fun p:N=>∑d:n.divisors,‖(p*d.val) • x‖^2)];apply uH rfl;intro p _;apply uH rfl;intro d _;rw[mul_nsmul]
lemma TQ(n:N)(P:D)(x:zi (1:R)):Aw (fun d:n.divisors=>d.val) x<=Aw (Eo n P) x:=by
 rw[LX];exact xr (uN (fun _ _=>Jx _ _))
lemma TP(n:N)(P:D){p:N}(Y:p∈P)(x:zi (1:R)):Aw (fun d:n.divisors=>d.val) (p • x)<=Aw (Eo n P) x:=by
 rw[LX];exact (xb (fun q _=>Jx (fun d:n.divisors=>d.val) (q • x)) Y).trans (ya (Jx _ _))
lemma TN{ι κ:Type*}[zd ι][zd κ](w:κ->N)(f:ι->κ)(Y:yM f)(x:zi (1:R)):Aw (fun i=>w (f i)) x<=Aw w x:=by
 unfold Aw
 have X:(∑i,‖w (f i) • x‖^2)=∑j∈univ.image f,‖w j • x‖^2:=by
  rw[xk];exact fun _ _ _ _ h=>Y h
 rw[X];exact uJ (subset_univ _) (fun _ _ _=>uk _)
end V859
end
section
open Finset Filter Real
open scoped Topology
namespace V859
def Gc(I:R):R:=I*Z 2-1-Z (I*Z 2)
def E6(I:R)(k:N):R:=Q (-(k:R)*Gc I-HO I k)/(Q 1*(k:R)^2)
def Gb(k:N):R:=(8*(k:R)^2*(Aj k+Aq k)/(Aq k*Z 2))*Q (-(Aj k+Aq k))
def HS(I:R)(k:N):R:=HO I k+1+2*Z (k:R)
lemma Q1(I:R):zg (fun k:N=>HS I k/k) zc (𝓝 0):=by
 have X:zg (fun k:N=>Z (k:R)/k) zc (𝓝 0):=by
  simpa only[y4,id_eq] using isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (uE (R:=R))
 simpa only[HS,add_div,ut,zT,zl] using ((Qq I).add (xQ (1:R))).add (X.const_mul 2)
lemma Q6{k:N}(X:0<k)(I:R):E6 I k=Q (-(k:R)*Gc I-HS I k):=by
 have W:(0:R)<k:=mod_cast X
 have V:Q (1+2*Z (k:R))=Q 1*(k:R)^2:=by
  rw[u4,show (2:R)*Z (k:R)=(2:N)*Z (k:R) by norm_num,u5,u3 W]
 unfold E6 HS;rw[←V,←exp_sub];congr 1;ring
lemma Q7(I:R){X:R}(V:0<X):∀ᶠ k:N in zc,Q (-(k:R)*(Gc I+X))<=E6 I k:=by
 filter_upwards[(Q1 I).eventually_lt_const V,u9 0] with k U W
 have T:(0:R)<k:=mod_cast W;have S:=(ui T).mp U;rw[Q6 W];apply yk.mpr;nlinarith
lemma Q5{k:N}(Y:0<k):Gb k<=(88/Z 2:R)*(k:R)^3*Q (-10*(k:R)^3):=by
 have V:(1:R)<=k:=mod_cast Y;have U:0<Z (2:R):=uU (by norm_num)
 have T:=BK k
 have X:8*(k:R)^2*(Aj k+Aq k)/(Aq k*Z 2)<=(88/Z 2:R)*(k:R)^3:=by
  calc
   _=(8*(k:R)^2/Z 2)*(1+Aj k/Aq k):=by field_simp;ring
   _<=(8*(k:R)^2/Z 2)*(11*k):=by
    apply ua _ (by positivity)
    linarith[HQ k]
   _=_:=by ring
 have W:Q (-(Aj k+Aq k))<=Q (-10*(k:R)^3):=by
  apply yk.mpr;unfold Aj;linarith
 exact us X W (u1 _).le (by positivity)
lemma Q4{k:N}(Y:0<k):Gb k<=Q (Z (528/Z 2:R)+(k:R)-10*(k:R)^3):=by
 have X:0<Z (2:R):=uU (by norm_num)
 have W:(k:R)^3<=6*Q (k:R):=by
  have h:=pow_div_factorial_le_exp (k:R) (yK k) 3;norm_num at h;linarith
 calc
  _<=(88/Z 2:R)*(k:R)^3*Q (-10*(k:R)^3):=Q5 Y
  _<=(88/Z 2:R)*(6*Q (k:R))*Q (-10*(k:R)^3):=by
   gcongr
  _=_:=by
   rw[show Z (528/Z 2:R)+(k:R)-10*(k:R)^3=(Z (528/Z 2:R)+(k:R))+(-10*(k:R)^3) by ring,u4,u4,u3 (by positivity:0<(528/Z 2:R))]
   ring
lemma Q2(c:R):∀ᶠ k:N in zc,Gb k<=Q (-c*(k:R)):=by
 have W:zg (fun k:N=>(k:R)) zc zc:=uE;filter_upwards[(xQ (Z (528/Z 2:R))).eventually_lt_const (by norm_num:(0:R)<1),W.eventually_ge_atTop (c+2),u9 0] with k V S Y
 have U:(1:R)<=k:=mod_cast Y;have X:(0:R)<k:=mod_cast Y
 have P:Z (528/Z 2:R)<=k:=by
  have h:=(ui X).mp V;linarith
 have O:(k:R)<=(k:R)^2:=by
  nlinarith[ue X.le (yD.mpr U)]
 have T:c+2<=10*(k:R)^2:=by nlinarith[uk (k:R)]
 have M:=ub T X.le
 calc
  _<=Q (Z (528/Z 2:R)+(k:R)-10*(k:R)^3):=Q4 Y
  _<=_:=yk.mpr (by nlinarith)
lemma Q3(I:R):∀ᶠ k:N in zc,Gb k<=(1/2:R)*E6 I k:=by
 have X:zg (fun k:N=>(k:R)) zc zc:=uE;filter_upwards[Q2 (Gc I+2),Q7 I (by norm_num:(0:R)<1),X.eventually_ge_atTop (Z 2)] with k W V T
 have U:Q (-(k:R))<=(1/2:R):=by
  calc
   _<=Q (-Z (2:R)):=yk.mpr (by linarith)
   _=_:=by rw[zM,u3 (by norm_num)];norm_num
 calc
  _<=Q (-(Gc I+2)*(k:R)):=W
  _=Q (-(k:R))*Q (-(k:R)*(Gc I+1)):=by
   rw[←u4];congr 1;ring
  _<=(1/2:R)*E6 I k:=us U V (u1 _).le (by norm_num)
lemma gU(K:N):(∑j∈zf K,(2:R)^j)=(2:R)^K-1:=by
 induction K with
 | zero=> norm_num
 | succ K ih=> rw[sum_range_succ,ih,zw];ring
lemma ib(n K:N):(∑j∈zf K,(2:R)^(n+j))=(2:R)^(n+K)-(2:R)^n:=by
 simp only[zJ,←uQ,gU];ring
lemma Ow(v:N->R)(r h:N):(∑i∈zf (r*h),v i)=∑b∈zf r,∑j∈zf h,v (b*h+j):=by
 induction r with
 | zero=> simp
 | succ r ih=> rw[Nat.succ_mul,xP,ih,sum_range_succ]
lemma Ty(r h:N):((2:R)^h-1)*(∑b∈zf r,(2:R)^((b+1)*h))=(2:R)^h*((2:R)^(r*h)-1):=by
 induction r with
 | zero=> norm_num
 | succ r ih=>
  rw[sum_range_succ,mul_add,ih];simp only[Nat.add_mul,zu,zJ];ring
lemma Tz(r:N){h:N}(Y:0<h):(∑b∈zf r,(2:R)^((b+1)*h))<=(2:R)^(r*h)/(1-((2:R)^h)⁻¹):=by
 have X:(1:R)<2^h:=one_lt_pow₀ (by norm_num) (Nat.ne_of_gt Y)
 have W:0<1-((2:R)^h)⁻¹:=by
  have U:=inv_lt_one_of_one_lt₀ X;linarith
 apply (uh W).mpr
 have V:(∑b∈zf r,(2:R)^((b+1)*h))*(1-((2:R)^h)⁻¹)=(2:R)^(r*h)-1:=by
  apply (mul_right_cancel₀ (by positivity:(2:R)^h≠0))
  calc
   _=((2:R)^h-1)*(∑b∈zf r,(2:R)^((b+1)*h)):=by
    field_simp
   _=(2:R)^h*((2:R)^(r*h)-1):=Ty r h
   _=_:=uv _ _
 rw[V];linarith
open MeasureTheory
open scoped ENNReal
lemma TI(Y:zY (R ×R))[zZ Y]{r:R}(W:Y {z | |z.1-z.2|<=r}=1){E G:zS}(V:MeasurableSet E)(U:MeasurableSet G)(T:∀x∈E,∀y,|y-x|<=r->y∈G):(yR Prod.snd Y) E<=(yR Prod.fst Y) G:=by
 have S:MeasurableSet {z:R ×R | |z.1-z.2|<=r}:=by measurability
 have P:=(prob_compl_eq_zero_iff S).mpr W;rw[wC xD V,wC xM U,←measure_inter_conull P];apply measure_mono;intro z X;exact T z.2 X.1 z.1 X.2
lemma b0(Y:zY (R ×R))[zZ Y]:zZ (Fk Y):=j3 It.aemeasurable
lemma dj{I u w:R}(X:1<=I)(W:I<=2)(V:Z 2<=u)(U:0<w)(T:w<=u)(S:8*Ad<=w){E G:zS}(P:MeasurableSet E)(O:MeasurableSet G)(M:∀x∈E,∀y,|y-x|<=32*Ad->y∈G):AG (CJ u w) E<=(yR (fun z:R ×R=>z.1-z.2) ((Hv I u w).prod (Hv I u w))) G:=by
 let:zZ (GK I u w):=Mn _ _ (DM u w);let:zZ (FV I u w):=b0 _;have h:=dh X W V U T S;simpa only[h.1,h.2.1] using TI _ h.2.2 P O M
lemma Mk{ι:Type*}(P:ze ι)(a:ι->R)(f:ι->R){G:zS}[zs (·∈G)](Y:MeasurableSet G):(yR (fun z:R ×R=>z.1-z.2) ((DG P a f).prod (DG P a f))) G=∑p∈P,∑q∈P,yL (a p)*yL (a q)*(if f p-f q∈G then 1 else 0):=by
 let:SFinite (DG P a f):=by
  unfold DG;rw[←xT,←Measure.sum_fintype]
  infer_instance
 rw[wC (by fun_prop) Y,Measure.prod_apply (Y.preimage (by fun_prop))]
 simp only[DG,lintegral_finsetSum_measure,lintegral_smul_measure,z1,lintegral_dirac,Measure.coe_finsetSum,Finset.sum_apply,Measure.smul_apply,uQ];apply uH rfl;intro p _;apply uH rfl;intro q _;rw[Measure.dirac_apply' _ ((Y.preimage (by fun_prop)).preimage measurable_prodMk_left)]
 simp only[wc,wB,Pi.one_apply];ring
lemma VS{ι:Type*}{P:ze ι}{a:ι->R}(Y:∀p∈P,0<=a p)(f:ι->R){G:zS}[zs (·∈G)](W:MeasurableSet G):((yR (fun z:R ×R=>z.1-z.2) ((DG P a f).prod (DG P a f))) G).toReal=∑p∈P,∑q∈P,a p*a q*(if f p-f q∈G then 1 else 0):=by
 rw[Mk P a f W]
 have X (p q:ι):yL (a p)*yL (a q)*(if f p-f q∈G then 1 else 0)≠∞:=by
  split_ifs
  · simpa only[zk] using ENNReal.mul_ne_top w4 w4
  · simp
 rw[ENNReal.toReal_sum (fun p _=>ENNReal.sum_ne_top.mpr (fun q _=>X p q))];apply uH rfl;intro p V;rw[ENNReal.toReal_sum (fun q _=>X p q)];apply uH rfl;intro q U;simp only[jX,wA (Y p V),wA (Y q U)];split_ifs<;> simp
lemma VR{ι:Type*}(P:ze ι)(a:ι->R)(f:ι->R){G:zS}(Y:MeasurableSet G):(yR (fun z:R ×R=>z.1-z.2) ((DG P a f).prod (DG P a f))) G≠∞:=by
 rw[Mk P a f Y];apply ENNReal.sum_ne_top.mpr;intro p _;apply ENNReal.sum_ne_top.mpr;intro q _;split_ifs
 · simpa only[zk] using ENNReal.mul_ne_top w4 w4
 · simp
lemma di{I u w W:R}(V:1<=I)(U:I<=2)(T:Z 2<=u)(S:0<w)(P:w<=u)(O:8*Ad<=w){E G:zS}[zs (·∈G)](L:MeasurableSet E)(X:MeasurableSet G)(K:∀x∈E,∀y,|y-x|<=32*Ad->y∈G)(J:W<=(AG (CJ u w) E).toReal):W<=∑p∈Af u (u+w),∑q∈Af u (u+w),BT I u (u+w) p*BT I u (u+w) q*(if Z (p:R)-Z (q:R)∈G then 1 else 0):=by
 have h:=dj V U T S P O L X K;have H:=Kq V U T S P O;have M:=jK (VR _ _ _ X) h;rw[VS H.1 _ X] at M;exact J.trans M
lemma WP{α:Type*}[zd α](a:α->R)(F:α->α->R):(∑x:Fin 2->α,Au (fun _=>a) x*F (x 0) (x 1))=∑p,∑q,a p*a q*F p q:=by
 rw[←Fintype.sum_prod_type' (fun p q=>a p*a q*F p q)];apply Fintype.sum_equiv (finTwoArrowEquiv α);intro x;simp only[Au,Fin.prod_univ_two,finTwoArrowEquiv_apply];rfl
def EH(G:zS)(T:D):Prop:=∃p∈T,∃q∈T,Z (p:R)-Z (q:R)∈G
lemma d7{P:D}{G:zS}(x:Fin 2->P)(Y:Z ((x 0).val:R)-Z ((x 1).val:R)∈G):EH G (AB x):=⟨(x 0).val,xL _ (zq 0),(x 1).val,xL _ (zq 1),Y⟩
lemma c2{P:D}{I W:R}(U:∀p∈P,p.Prime)(T:0< I)(V:0<∑p∈P,Am I p){G:zS}[zs (·∈G)][zs (EH G)](J:W<=∑p∈P,∑q∈P,(Am I p/∑r∈P,Am I r)*(Am I q/∑r∈P,Am I r)*(if Z (p:R)-Z (q:R)∈G then 1 else 0)):(∑x:Fin 2->P,Dv I x*(if EH G (AB x) then 0 else 1))<=1-W:=by
 let a:P->R:=fun p=>Am I p.val/∑r∈P,Am I r;have S (p:P):0<=a p:=un (EB T (U p.val p.property)).1 V.le;have O (x:Fin 2->P):0<=Dv I x:=Et (fun _=>S) x
 have M:(∑x:Fin 2->P,Dv I x*(if Z ((x 0).val:R)-Z ((x 1).val:R)∈G then 1 else 0))=∑p∈P,∑q∈P,(Am I p/∑r∈P,Am I r)*(Am I q/∑r∈P,Am I r)*(if Z (p:R)-Z (q:R)∈G then 1 else 0):=by
  calc
   _=∑p:P,∑q:P,a p*a q*(if Z (p.val:R)-Z (q.val:R)∈G then 1 else 0):=WP a (fun p q:P=>
     if Z (p.val:R)-Z (q.val:R)∈G then 1 else 0)
   _=_:=by
    let F:N->N->R:=fun p q=>
     (Am I p/∑r∈P,Am I r)*(Am I q/∑r∈P,Am I r)*(if Z (p:R)-Z (q:R)∈G then 1 else 0)
    change (∑p:P,∑q:P,F p.val q.val)=∑p∈P,∑q∈P,F p q;rw[xT P (fun p:N=>∑q:P,F p q.val)];apply uH rfl;intro p _;exact xT P (F p)
 have L (x:Fin 2->P):Dv I x*(if EH G (AB x) then 0 else 1)+Dv I x*(if Z ((x 0).val:R)-Z ((x 1).val:R)∈G then 1 else 0)<=Dv I x:=by
  by_cases X:Z ((x 0).val:R)-Z ((x 1).val:R)∈G
  · simp[X,d7 x X]
  · simp only[X,↓reduceIte,zl,zO]
    split_ifs<;> simp[O x]
 have K:=uI (fun x (_:x∈univ)=>L x);rw[uP,c3 V 2,M] at K;linarith
lemma NX{I u Y U l:R}(S:1<=I)(P:I<=2)(V:Z 2<=u)(O:0<Y)(M:Y<=1)(L:8*Ad<=Y*u){E G:zS}[zs (·∈G)][zs (EH G)](F:MeasurableSet E)(d9:MeasurableSet G)(B:∀x∈E,∀y,|y-x|<=32*Ad->y∈G)(A:U<=(AG (CJ u (Y*u)) E).toReal)(z:0<=l)(w:l<=U-64*Q (-u)/Y):l*Q (-5*Y)*(Y/4)^2/2<=∑T∈(Af u ((1+Y)*u)).powerset.filter (fun T=>T.card=2∧EH G T),
    Ab (Af u ((1+Y)*u)) I T:=by
 have K:0<u:=(uU (by norm_num:(1:R)<2)).trans_le V
 have v:0<Y*u:=uq O K;have t:Y*u<=u:=mul_le_of_le_one_left K.le M
 have J:8*Ao<=Y*u:=by
  unfold Ad at L;linarith
 have s:u+Y*u=(1+Y)*u:=by ring
 have H:=di S P V v t L F d9 B A;rw[s] at H
 have r:0<∑p∈Af u ((1+Y)*u),Am I p:=(by positivity:0<Y/4).trans_le
   (Hu S P V O M J)
 have q:=c2 (fun p o9=>(As.mp o9).1) (by linarith:0< I) r H
 have n:l<=1-(1-U)-(2:R)^2*(16*Q (-u)/Y):=by
  convert w using 1;ring
 have h:=NW S P V O M J 2 (EH G) z n q;norm_num only[jJ,Nat.factorial_zero,yT] at h;exact h
def FZ(P S:D)(I:R):R:=∑T∈P.powerset.filter (fun T=>T.card=1∧T⊆S),Ab P I T
lemma ic{P S:D}(W:S⊆P)(f:D->R):(∑T∈P.powerset.filter (fun T=>T.card=1∧T⊆S),f T)=∑p∈S,f {p}:=by
 symm;apply sum_bij (fun p _=>{p})
 · intro p Y
   exact zH.mpr ⟨ym.mpr (singleton_subset_iff.mpr (W Y)),card_singleton p,singleton_subset_iff.mpr Y⟩
 · intro p _ q _ V
   exact singleton_injective V
 · intro T X
   obtain⟨p,rfl⟩:=card_eq_one.mp (zH.mp X).2.1;exact⟨p,singleton_subset_iff.mp (zH.mp X).2.2,rfl⟩
 · intro p _
   rfl
lemma ey{P S:D}(X:∀p∈P,p.Prime)(W:S⊆P){I:R}(V:0< I):FZ P S I=Q (-(∑p∈P,Am I p))*∑p∈S,I/((p:R)-1):=by
 rw[FZ,ic W,uQ];apply uH rfl;intro p U;rw[Kx X (singleton_subset_iff.mpr (W U)),Kw X V,prod_singleton]
lemma ez{P S:D}(X:∀p∈P,p.Prime)(W:S⊆P){I:R}(V:0< I):Q (-(∑p∈P,Am I p))*(∑p∈S,Am I p)<=FZ P S I:=by
 rw[ey X W V];exact ua (uI (fun p U=>(EB V (X p (W U))).2)) (u1 _).le
lemma N4{ι:Type*}[zd ι][zj ι](P:ι->D)(X:zt (fun i j=>zm (P i) (P j)))(I:R)(E:ι->D->Prop)[∀i,zs (E i)]:(∑T∈(Al P).powerset.filter (fun T=>∀i,E i (T∩P i)),Ab (Al P) I T)=∏i,∑T∈(P i).powerset.filter (E i),Ab (P i) I T:=by
 have h:=IG P X I (fun U=>if ∀i,E i (U i) then 1 else 0);simp only[zI,zk,zl,←uR] at h;rw[h];simp only[uR]
 have W (U:ι->D):(if ∀i,E i (U i) then ∏i,Ab (P i) I (U i) else 0)=∏i,Ab (P i) I (U i)*(if E i (U i) then (1:R) else 0):=by
  rw[zX,prod_boole];simp only[zq,forall_true_left,zI,zk,zl]
 simp_rw[W];symm;simpa only[ET,zI,zk,zl] using prod_univ_sum (fun i=>(P i).powerset) (fun i T=>Ab (P i) I T*(if E i T then (1:R) else 0))
lemma gn{A t:R}(S:0<=A)(V:0<t)(l:R):l*t/(A+t)<=Z ((A+t*Q l)/(A+t)):=by
 have W:0<A+t:=by positivity
 have U:0<=t/(A+t):=un V.le W.le;have P:t/(A+t)<=1:=(uD W).mpr (by linarith)
 have X:=strictConcaveOn_log_Ioi.concaveOn.2 (show (1:R)∈wi 0 by norm_num)
  (show Q l∈wi 0 from u1 l)
  (show 0<=1-t/(A+t) by linarith) U
  (by ring:1-t/(A+t)+t/(A+t)=1)
 simp only[z1,log_one,zl,zT,zU] at X;have T:(1-t/(A+t))*1+(t/(A+t))*Q l=(A+t*Q l)/(A+t):=by field_simp;ring
 rw[T] at X;simpa only[uu,uw,uv,xs] using X
lemma gp{A t l:R}(V:0<=A)(U:0<t)(X:0<=l):Z ((A+t*Q l)/(A+t))<=l:=by
 have T:1<=Q l:=yu.mpr X
 have W:(A+t*Q l)/(A+t)<=Q l:=by
  apply (ug (by positivity:0<A+t)).mpr
  nlinarith
 simpa only[zU] using uX (by positivity) W
def DY(A B l:R)(j:N):D:=Af (A+B*2^j) (A+B*Q l*2^j)
lemma Tu{A B l:R}(T:0<B)(W:l<=Z 2)(j:N):DY A B l j⊆Bg A B j:=by
 intro p X;obtain⟨X,V,U⟩:=As.mp X;have S:Q l<=2:=by simpa only[u3 (by norm_num:(0:R)<2)] using yk.mpr W
 apply As.mpr;refine⟨X,V,U.trans ?_⟩;rw[zw];have P:0<=B*(2:R)^j:=by positivity
 nlinarith
lemma N0{I:R}(X:0< I)(u v:R):(∑p∈Af u v,Am I p)=I*BG I u v:=by
 unfold BG;rw[uQ];apply uH rfl;intro p _;field_simp
lemma Tw{A B l I:R}(W:0<=A)(M:0<B)(L:Z 2<=A+B)(V:0<=l)(U:1<=I)(T:I<=2)(j:N):I*(l*B*2^j/(A+B*2^j) -2*Ad/(A+B*2^j))<=∑p∈DY A B l j,Am I p:=by
 have K:(1:R)<=2^j:=uo (by norm_num)
 have J:1<=Q l:=yu.mpr V;have S:Z 2<=A+B*2^j:=by nlinarith
 have P:A+B*2^j<=A+B*Q l*2^j:=by
  have H:0<=B*(2:R)^j:=by positivity
  nlinarith
 have G:=(yE.mp (FX U T S P)).1;have O:=gn W (by positivity:0<B*(2:R)^j) l
 have F:l*B*2^j/(A+B*2^j)<=Z ((A+B*Q l*2^j)/(A+B*2^j)):=by
  simpa only[uw,uv,xs] using O
 rw[DY,N0 (by linarith:0< I)]
 apply ua _ (by linarith:0<=I)
 linarith
lemma Tv{A B l I:R}(U:0<=A)(W:0<B)(T:Z 2<=A+B)(V:0<l)(S:1<=I)(P:I<=2)(O:4*Ad<=l*B)(j:N):I*l*B*2^j/(2*(A+B*2^j))<=∑p∈DY A B l j,Am I p:=by
 have M:(1:R)<=2^j:=uo (by norm_num)
 have L:0<A+B*2^j:=by positivity
 have J:4*Ad<=l*B*2^j:=by
  apply O.trans;simpa only[zk] using ua M (uq V W).le
 apply ur _ (Tw U W T V.le S P j)
 have H:2*Ad/(A+B*2^j)<=l*B*2^j/(2*(A+B*2^j)):=by
  apply (ux L (by positivity)).mpr
  nlinarith
 have G:l*B*2^j/(A+B*2^j)=2*(l*B*2^j/(2*(A+B*2^j))):=by field_simp
 have K:l*B*2^j/(2*(A+B*2^j))<=l*B*2^j/(A+B*2^j) -2*Ad/(A+B*2^j):=by linarith
 calc
  _=I*(l*B*2^j/(2*(A+B*2^j))):=by ring
  _<=_:=ua K (by linarith)
lemma i9{A B I:R}(X:0<=A)(S:0<B)(P:Z 2<=A+B)(W:1<=I)(V:I<=2)(j:N):(∑p∈Bg A B j,Am I p)<=I*(Z 2+2*Ad/(A+B*2^j)):=by
 have O:(1:R)<=2^j:=uo (by norm_num)
 have U:Z 2<=A+B*2^j:=by nlinarith
 have T:A+B*2^j<=A+B*2^(j+1):=by rw[zw];nlinarith
 have M:=(yE.mp (FX W V U T)).2
 have L:Z ((A+B*2^(j+1))/(A+B*2^j))<=Z 2:=by
  simpa only[u3 (by norm_num:(0:R)<2),zw,uw] using
   gp X (by positivity:0<B*(2:R)^j)
    (uV (by norm_num:(1:R)<=2))
 rw[Bg,N0 (by linarith:0< I)]
 apply ua _ (by linarith:0<=I)
 linarith
lemma Tx{A B l I:R}(V:0<=A)(W:0<B)(U:Z 2<=A+B)(P:0<l)(O:l<=Z 2)(T:1<=I)(S:I<=2)(M:4*Ad<=l*B)(j:N):Q (-(I*(Z 2+2*Ad/(A+B*2^j))))*(I*l*B*2^j/(2*(A+B*2^j)))<=FZ (Bg A B j) (DY A B l j) I:=by
 have L:0<=I*l*B*2^j/(2*(A+B*2^j)):=by positivity
 have K:=Tv V W U P T S M j;have J:=yk.mpr (neg_le_neg (i9 V W U T S j))
 calc
  _<=Q (-(∑p∈Bg A B j,Am I p))*(I*l*B*2^j/(2*(A+B*2^j))):=ub J L
  _<=Q (-(∑p∈Bg A B j,Am I p))*(∑p∈DY A B l j,Am I p):=ua K (u1 _).le
  _<=_:=ez (fun _ H=>(As.mp H).1) (Tu W O j) (by linarith)
lemma bI{Y:zY R}[zZ Y]{H:R->R}(P:zA H)(W:∀x,0<=H x)(U:zz H Y){zR:R}(O:0<=zR)(T:(∫x,H x ∂Y)<=zR/2):(1:R)/2<=Y.real {x | H x<=zR}:=by
 have S:MeasurableSet {x | H x<=zR}:=xq P uG;by_cases V:zR=0
 · have M:(∫x,H x ∂Y)=0:=by
    apply le_antisymm _ (integral_nonneg W);simpa only[V,zero_div] using T
   have L:=(integral_eq_zero_iff_of_nonneg W U).mp M
   have K:{x | H x<=zR}∈ae Y:=by
    filter_upwards[L] with x X
    simp only[X,Pi.zero_apply,V,z7]
   have J:=(mem_ae_iff_prob_eq_one S).mp K;simp only[zY.real,J,ENNReal.toReal_one];norm_num
 · have F:0<zR:=x0 O (Ne.symm V)
   have G:=mul_meas_ge_le_integral_of_nonneg (yX W) U zR
   have E:Y.real {x | zR<=H x}<=(1:R)/2:=by
    nlinarith[G.trans T]
   have d9:Y.real {x | H x<=zR}ᶜ<=Y.real {x | zR<=H x}:=by
    apply vb _ (measure_ne_top _ _);intro x X;change ¬H x<=zR at X;exact (uB X).le
   have B:=probReal_add_probReal_compl (μ:=Y) S;linarith
lemma iL{A:zS}(Y:MeasurableSet A){a b w:R}(W:0<w){f:R->R}(V:zA f)(U:∀g,0<=f g)(T:∀g,g∉yJ (-w) w->f g=0)(S:∀g,f g<=2/w)(P:(∫⁻ g:R,yL (f g))=1):(1:R)/2<=(AG f).real {g | Cl A (yJ (a+w) (b-w)) g<=4*(zh.real (yJ a b \ A))^2/w}:=by
 let:zZ (AG f):=IL f P;have X:=iM Y W V U T S (a:=a) (b:=b);apply bI (Iu Y uF) (KE _ _) X.1 (by positivity)
 convert X.2 using 1;ring
lemma ba{A:zS}(W:MeasurableSet A){a b u w:R}(X:0<w)(V:w<=u):(1:R)/2<=(AG (CJ u w)).real {g | Cl A (yJ (a+w) (b-w)) g<=4*(zh.real (yJ a b \ A))^2/w}:=by
 have Y:=Kc X V;exact iL W X Y.1 Y.2.1 Y.2.2.2.1 Y.2.2.2.2.1 Y.2.2.1
lemma iQ{A:zS}{x y e:R}(X:0<=e)(W:|y-x|<=e):A∪Az A x⊆Bn A e∪Az (Bn A e) y:=by
 intro z Y;rcases Y with Y | Y
 · exact wh ⟨z,Y,by simpa only[sub_self,abs_zero] using X⟩
 · apply wa
   refine⟨z-x,Y,?_⟩;have V:z-y-(z-x)=x-y:=by ring
   rw[V,abs_sub_comm];exact W
lemma f5{A ii9:zS}{x y e:R}(Y:0<=e)(X:|y-x|<=e)(W:zh ii9≠∞):Cl (Bn A e) ii9 y<=Cl A ii9 x:=by
 apply vb _ (vc wG W);exact Set.sdiff_subset_sdiff_right (iQ Y X)
lemma Oe(A:zS)(y e:R):Bn (A∪Az A y) e=Bn A e∪Az (Bn A e) y:=by
 ext z;constructor
 · rintro ⟨a,Y | Y,X⟩
   · exact wh ⟨a,Y,X⟩
   · apply wa
     refine⟨a-y,Y,?_⟩;have W:z-y-(a-y)=z-a:=by ring
     rwa [W]
 · rintro (⟨a,Y,X⟩ | ⟨a,Y,X⟩)
   · exact⟨a,wh Y,X⟩
   · refine⟨a+y,wa ?_,?_⟩
     · simpa only[Az,wB,add_sub_cancel_right] using Y
     · have W:z-(a+y)=z-y-a:=by ring
       rwa [W]
def HG(A ii9:zS)(e r:R)(T:D):Prop:=∃p∈T,∃q∈T,zh.real (ii9 \ Bn (A∪Az A (Z (p:R)-Z (q:R))) e)<=r
lemma dD(A ii9:zS)(e r:R):HG A ii9 e r=EH {y | Cl (Bn A e) ii9 y<=r}:=by
 funext T;apply propext;simp only[HG,EH,Oe,Cl,wj]
lemma e5{A:zS}(X:zC A){a b I u Y l:R}(M:1<=I)(L:I<=2)(U:Z 2<=u)(S:0<Y)(P:Y<=1)(K:8*Ad<=Y*u)(J:0<=l)(H:l<=(1:R)/2-64*Q (-u)/Y):l*Q (-5*Y)*(Y/4)^2/2<=∑T∈(Af u ((1+Y)*u)).powerset.filter (fun T=>
    T.card=2∧HG A (yJ (a+Y*u) (b-Y*u)) (32*Ad) (4*(zh.real (yJ a b \ A))^2/(Y*u)) T),
    Ab (Af u ((1+Y)*u)) I T:=by
 let ii9:=yJ (a+Y*u) (b-Y*u);let zR:=4*(zh.real (yJ a b \ A))^2/(Y*u);let E:zS:={x | Cl A ii9 x<=zR};let G:zS:={y | Cl (Bn A (32*Ad)) ii9 y<=zR};have F:MeasurableSet E:=xq (Iu X.measurableSet uF) uG;have d9:MeasurableSet G:=xq (Iu (Np X _) uF) uG;have B:0<=32*Ad:=ue (by norm_num) BZ.le
 have z:∀x∈E,∀y,|y-x|<=32*Ad->y∈G:=by
  intro x w y v;exact (f5 B v isCompact_Icc.measure_ne_top).trans w
 have O:0<u:=(uU (by norm_num:(1:R)<2)).trans_le U
 have t:(1:R)/2<=(AG (CJ u (Y*u)) E).toReal:=ba X.measurableSet (uq S O) (mul_le_of_le_one_left O.le P);have h:=NX M L U S P K F d9 z t J H;simpa only[dD,G,ii9,zR] using h
end V859
end
section
open MeasureTheory Set
open scoped ENNReal
namespace V859
end V859
end
section
open Finset Real MeasureTheory
namespace V859
end V859
end
section
open Finset Real MeasureTheory
namespace V859
def An(p:N):R:=1/((p-1:N):R)
lemma Ca(p:N):0<=An p:=by
 unfold An;positivity
lemma Il{p:N}(Y:p.Prime):An p=1/((p:R)-1):=by
 unfold An;rw[wZ Y.one_le,yW]
def Cu(A B:R)(n K:N):Option (Fin K)->D
 | none=> Ap A B n
 | some j=> Bg A B (n+j.val)
def EW(A B l:R)(n K:N)(T:D):Prop:=(T∩Ap A B n).card=n∧EC (Ap A B n) (CA A B n) (T∩Ap A B n)∧∀j:Fin K,(T∩Bg A B (n+j.val)).card=1∧T∩Bg A B (n+j.val)⊆DY A B l (n+j.val)
def FA(A B l I:R)(n K:N):R:=by
 exact ∑T∈(Ap A B (n+K)).powerset.filter (EW A B l n K),Ab (Ap A B (n+K)) I T
lemma I4(A B:R)(n K:N):Al (Cu A B n K)=Ap A B (n+K):=by
 ext p;constructor
 · intro X
   obtain⟨j,_,V⟩:=yp.mp X;cases j with
   | none=>
    obtain⟨i,W,Y⟩:=yp.mp V;exact yp.mpr ⟨i,yn.mpr (by have:=yn.mp W;omega),Y⟩
   | some j=>
    exact yp.mpr ⟨n+j.val,yn.mpr (by omega),V⟩
 · intro X
   obtain⟨i,W,Y⟩:=yp.mp X;by_cases U:i<n
   · exact yp.mpr ⟨none,zq _,yp.mpr ⟨i,yn.mpr U,Y⟩⟩
   · have T:i-n<K:=by have:=yn.mp W;omega
     refine yp.mpr ⟨some ⟨i-n,T⟩,zq _,?_⟩;simpa only[Cu,jY (by omega:n<=i)] using Y
lemma OE{A B:R}(Y:0<B){n j:N}(T:n<=j):zm (Ap A B n) (Bg A B j):=by
 apply disjoint_left.mpr;intro p X W;obtain⟨i,V,U⟩:=yp.mp X;exact disjoint_left.mp (KO Y (by have:=yn.mp V;omega)) U W
lemma I3{A B:R}(Y:0<B)(n K:N):zt (fun i j=>zm (Cu A B n K i) (Cu A B n K j)):=by
 intro i j X;cases i with
 | none=>
  cases j with
  | none=> exact y3 (X rfl)
  | some j=> exact OE Y (jL n j.val)
 | some i=>
  cases j with
  | none=> exact (OE Y (jL n i.val)).symm
  | some j=>
   apply KO Y;intro h;exact X (zy some (wo (Nat.add_left_cancel h)))
def Ga(A B l:R)(n K:N):Option (Fin K)->D->Prop
 | none,T=> T.card=n∧
   EC (Ap A B n) (CA A B n) T
 | some j,T=> T.card=1∧T⊆DY A B l (n+j.val)
lemma QN(A B l:R)(n K:N)(T:D):EW A B l n K T↔∀i,Ga A B l n K i (T∩Cu A B n K i):=by
 constructor
 · intro h i
   cases i with
   | none=> exact⟨h.1,h.2.1⟩
   | some j=> exact h.2.2 j
 · intro h
   exact⟨(h none).1,(h none).2,fun j=>h (some j)⟩
lemma QJ{A B:R}(V:0<B)(l I:R)(n K:N):FA A B l I n K=F2 A B I n*∏j:Fin K,FZ (Bg A B (n+j.val)) (DY A B l (n+j.val)) I:=by
 have h:=N4 (Cu A B n K) (I3 V n K) I (Ga A B l n K);simp_rw[←QN] at h;rw[I4,Fintype.prod_option] at h
 have U:(∑T∈(Cu A B n K none).powerset.filter (Ga A B l n K none),Ab (Cu A B n K none) I T)=F2 A B I n:=by
  simp only[F2,D8,Cu,Ga,uR];apply uH rfl;intro T _;by_cases W:T.card=n∧EC (Ap A B n) (CA A B n) T
  · simp only[W]
  · simp only[W,xh]
 have S (j:Fin K):(∑T∈(Cu A B n K (some j)).powerset.filter (Ga A B l n K (some j)),Ab (Cu A B n K (some j)) I T)=FZ (Bg A B (n+j.val)) (DY A B l (n+j.val)) I:=by
  simp only[FZ,Cu,Ga,uR];apply uH rfl;intro T _;by_cases W:T.card=1∧T⊆DY A B l (n+j.val)
  · simp only[W]
  · simp only[W,xh]
 rw[U] at h;simp_rw[S] at h;exact h
lemma Ou{ι:Type*}[zd ι](P:ι->D)(Y:zt (fun i j=>zm (P i) (P j))){T:D}(X:T⊆Al P)(f:N->R):(∑p∈T,f p)=∑i,∑p∈T∩P i,f p:=by
 rw[←Hs P X];rw[sum_biUnion (fun i _ j _ W=>Disjoint.mono inter_subset_right inter_subset_right (Y W))];simp only[NB Y (fun _=>inter_subset_right)]
lemma QM{A B l:R}{n K:N}{T:D}(W:0<B)(U:T⊆Ap A B (n+K))(Y:EW A B l n K T):T.card=n+K:=by
 have V:T⊆Al (Cu A B n K):=by rwa [I4]
 rw[GX (Cu A B n K) (I3 W n K) V,Fintype.sum_option];simp only[Cu,Y.1,(Y.2.2 _).1,zL,xa,wd,z1,zk]
lemma QO{A B l W:R}{n K:N}{T:D}(V:0<B)(d9:T⊆Ap A B (n+K))(U:EW A B l n K T)(L:(n:R)<=W*(2:R)^K):(∑p∈T,Z (p:R))<=(n+K:N)*A+B*(Q l+W)*(2:R)^(n+K):=by
 have J:(∑p∈T∩Ap A B n,Z (p:R))<=(n:R)*(A+B*2^n):=by
  have S:∀p∈T∩Ap A B n,Z (p:R)<=A+B*2^n:=by
   intro p X;have O:=(yo.mp X).2;rw[B1 V] at O;exact (As.mp O).2.2
  have P:=uI (fun p X=>S p X);simpa only[zL,uy,U.1] using P
 have H (j:Fin K):(∑p∈T∩Bg A B (n+j.val),Z (p:R))<=A+B*Q l*2^(n+j.val):=by
  have S:∀p∈T∩Bg A B (n+j.val),Z (p:R)<=A+B*Q l*2^(n+j.val):=fun _ X=>(As.mp ((U.2.2 j).2 X)).2.2;have P:=uI (fun p X=>S p X);simpa only[zL,uy,(U.2.2 j).1,yW,zu] using P
 have G:T⊆Al (Cu A B n K):=by rwa [I4]
 have M:=Ou (Cu A B n K) (I3 V n K) G (fun p=>Z (p:R));rw[Fintype.sum_option] at M
 have F:(∑j:Fin K,(A+B*Q l*2^(n+(j:N))))=(K:R)*A+B*Q l*((2:R)^(n+K)-(2:R)^n):=by
  rw[wM (fun j:N=>A+B*Q l*2^(n+j)),uP,←uQ,ib];simp
 have z:(n:R)*(2:R)^n<=W*(2:R)^(n+K):=by
  have h:=ub L (by positivity:(0:R)<=2^n)
  simpa only[zJ,uw,uv,xs] using h
 have E:(n:R)*(2:R)^n+Q l*((2:R)^(n+K)-(2:R)^n)<=(Q l+W)*(2:R)^(n+K):=by
  nlinarith[show 0<=Q l*(2:R)^n by positivity]
 calc
  _=_:=M
  _<=(n:R)*(A+B*2^n)+∑j:Fin K,(A+B*Q l*2^(n+j.val)):=uj J (uI (fun j _=>H j))
  _=(n+K:N)*A+B*((n:R)*(2:R)^n+Q l*((2:R)^(n+K)-(2:R)^n)):=by rw[F];push_cast;ring
  _<=_:=by simpa only[uw] using uj zo (ua E V.le)
def FB(A B l I:R)(n K:N):R:=∏j:Fin K,Q (-(I*(Z 2+2*Ad/(A+B*2^(n+j.val)))))*(I*l*B*2^(n+j.val)/(2*(A+B*2^(n+j.val))))
def I5(A B I:R)(n J:N):R:=Q (-(n:R)*(I*Z 2-1-Z (I*Z 2)) -2*I*Ad/(A+B) -J*Z (1+A/B)-2-2*n*AC B)/(Q 1*(n:R)^2) -(8*(n:R)^2*(A+B)/(B*Z 2))*Q (-(A+B))
lemma OB{A B I:R}(W:0<B)(V:0< I)(n:N):0<=F2 A B I n:=by
 unfold F2 D8;apply uN;intro T _
 exact (A8 (fun p X=>by
  rw[B1 W] at X;exact (As.mp X).1) V T).le
lemma Lp{A B l I:R}(W:0<=A)(V:0<B)(U:0<=l)(T:0<=I)(n K:N):0<=FB A B l I n K:=by
 apply uM;intro j _;positivity
lemma QL{A B l I L:R}(V:0<=A)(W:0<B)(T:Z 2<=A+B)(U:0<l)(S:l<=Z 2)(P:1<=I)(O:I<=2)(M:4*Ad<=l*B)(n K:N)(J:L<=F2 A B I n):L*FB A B l I n K<=FA A B l I n K:=by
 rw[QJ W];apply us J
 · apply uL
   · intro j _
     positivity
   · intro j _
     exact Tx V W T U S P O M (n+j.val)
 · exact Lp V W U.le (by linarith) n K
 · exact OB W (by linarith) n
lemma QI{n:N}(M:0<n)(K:N){A B l I:R}(V:0<=A)(W:0<B)(U:Z 2<=A+B)(L:0<l)(T:l<=Z 2)(S:1<=I)(P:I<=2)(O:4*Ad<=l*B){J:N}(H:A/B<=(2:R)^J):max 0 (I5 A B I n J)*FB A B l I n K<=FA A B l I n K:=by
 have G:4*Ad<=B*Z 2:=O.trans (by simpa only[uv] using ub T W.le)
 apply QL V W U L T S P O n K
 exact max_le (OB W (by linarith) n)
  (i4 M V W U S P G H)
def Bw(A B:R)(h b:N):D:=Ap A (B*2^(b*h)) h
lemma Jd{A B:R}(Y:0<B)(h b:N):Bw A B h b=Af (A+B*2^(b*h)) (A+B*2^((b+1)*h)):=by
 rw[Bw,B1 (by positivity:0<B*(2:R)^(b*h))]
 simp only[Nat.add_mul,zu,zJ,uw]
lemma Jc{A B:R}(Y:0<B)(h:N):zt (fun b c=>zm (Bw A B h b) (Bw A B h c)):=by
 intro b c X;rw[Jd Y,Jd Y];apply disjoint_left.mpr;intro p W V;obtain⟨_,T,S⟩:=As.mp W;obtain⟨_,P,O⟩:=As.mp V;rcases xV X with X | M
 · have U:(2:R)^((b+1)*h)<=2^(c*h):=um (by norm_num) (wl h (by omega))
   nlinarith
 · have U:(2:R)^((c+1)*h)<=2^(b*h):=um (by norm_num) (wl h (by omega))
   nlinarith
lemma LD{A B:R}(Y:0<B)(r h:N):(zf r).biUnion (Bw A B h)=Ap A B (r*h):=by
 induction r with
 | zero=> simp[Ap]
 | succ r ih=>
  rw[range_add_one,biUnion_insert,ih,union_comm];simp only[B1 Y,Jd Y];apply IB
  · have X:(1:R)<=2^(r*h):=uo (by norm_num)
    nlinarith
  · have X:(2:R)^(r*h)<=2^((r+1)*h):=um (by norm_num) (wl h (by omega))
    nlinarith
lemma Je{A B:R}(W:0<B)(r h:N):Al (fun b:Fin r=>Bw A B h b.val)=Ap A B (r*h):=by
 rw[←LD W r h];ext p;constructor
 · intro Y
   obtain⟨b,_,X⟩:=yp.mp Y;exact yp.mpr ⟨b.val,yn.mpr b.isLt,X⟩
 · intro Y
   obtain⟨b,V,X⟩:=yp.mp Y;exact yp.mpr ⟨⟨b,yn.mp V⟩,zq _,X⟩
lemma RD{A B:R}(Y:0<B){r b:N}(X:b< r)(h:N):Bw A B h b⊆Ap A B (r*h):=by
 rw[←LD Y];intro p W;exact yp.mpr ⟨b,yn.mpr X,W⟩
def CO(A B l:R)(n K r:N)(T:D):Prop:=∀b:Fin r,EW A (B*2^(b.val*(n+K))) l n K (T∩Bw A B (n+K) b.val)
def E8(A B l I:R)(n K r:N):R:=by
 exact ∑T∈(Ap A B (r*(n+K))).powerset.filter (CO A B l n K r),Ab (Ap A B (r*(n+K))) I T
lemma RG{A B:R}(W:0<B)(l I:R)(n K r:N):E8 A B l I n K r=∏b:Fin r,FA A (B*2^(b.val*(n+K))) l I n K:=by
 have U:zt (fun b c:Fin r=>zm (Bw A B (n+K) b.val) (Bw A B (n+K) c.val)):=fun _ _ S=>Jc W _ (fun h=>S (wo h));have h:=N4 (fun b:Fin r=>Bw A B (n+K) b.val) U I (fun b=>EW A (B*2^(b.val*(n+K))) l n K);rw[Je W] at h;convert h using 1
 ·
  simp only[E8,CO,uR];apply uH rfl;intro T _;by_cases V:∀b:Fin r,EW A (B*2^(b.val*(n+K))) l n K (T∩Bw A B (n+K) b.val)
  · simp only[V]
  · simp only[V,xh]
 · apply uK rfl
   intro b _;simp only[FA,Bw,uR]
lemma Jf{A B l:R}{n K r:N}{T:D}(Y:0<B)(O:T⊆Ap A B (r*(n+K)))(W:CO A B l n K r T):T.card=r*(n+K):=by
 have V:zt (fun b c:Fin r=>zm (Bw A B (n+K) b.val) (Bw A B (n+K) c.val)):=fun _ _ U=>Jc Y _ (fun h=>U (wo h))
 have S:T⊆Al (fun b:Fin r=>Bw A B (n+K) b.val):=by
  rwa [Je Y]
 rw[GX _ V S]
 have P (b:Fin r):(T∩Bw A B (n+K) b.val).card=n+K:=QM (by positivity:0<B*(2:R)^(b.val*(n+K)))
   inter_subset_right (W b)
 simp only[P,zL,xa,wd,z1]
lemma RK{A B l Y:R}{n K r:N}{T:D}(W:0<B)(U:0<n+K)(F:T⊆Ap A B (r*(n+K)))(S:CO A B l n K r T)(V:(n:R)<=Y*(2:R)^K):(∑p∈T,Z (p:R))<=(r*(n+K):N)*A+B*(Q l+Y)*(2:R)^(r*(n+K))/(1-((2:R)^(n+K))⁻¹):=by
 have E:0<=Y:=nonneg_of_mul_nonneg_left ((yK n).trans V) (by positivity:(0:R)<2^K)
 have P:zt (fun b c:Fin r=>zm (Bw A B (n+K) b.val) (Bw A B (n+K) c.val)):=fun _ _ O=>Jc W _ (fun h=>O (wo h))
 have M:T⊆Al (fun b:Fin r=>Bw A B (n+K) b.val):=by
  rwa [Je W]
 have L (b:Fin r):(∑p∈T∩Bw A B (n+K) b.val,Z (p:R))<=(n+K:N)*A+B*(Q l+Y)*(2:R)^((b.val+1)*(n+K)):=by
  have h:=QO (by positivity:0<B*(2:R)^(b.val*(n+K)))
   inter_subset_right (S b) V
  have J:(2:R)^((b.val+1)*(n+K))=(2:R)^(b.val*(n+K))*(2:R)^(n+K):=by
   rw[Nat.add_mul,zu,zJ]
  have H:(B*(2:R)^(b.val*(n+K)))*(Q l+Y)*(2:R)^(n+K)=B*(Q l+Y)*(2:R)^((b.val+1)*(n+K)):=by rw[J];ring
  rw[H] at h;exact h
 have G:(∑b:Fin r,(2:R)^((b.val+1)*(n+K)))<=(2:R)^(r*(n+K))/(1-((2:R)^(n+K))⁻¹):=by
  rw[wM (fun b:N=>(2:R)^((b+1)*(n+K)))];exact Tz r U
 calc
  _=∑b:Fin r,∑p∈T∩Bw A B (n+K) b.val,Z (p:R):=Ou _ P M _
  _<=∑b:Fin r,((n+K:N)*A+B*(Q l+Y)*(2:R)^((b.val+1)*(n+K))):=uI (fun b _=>L b)
  _=(r*(n+K):N)*A+B*(Q l+Y)*∑b:Fin r,(2:R)^((b.val+1)*(n+K)):=by
   rw[uP];simp only[zL,xa,wd,uy,yY];rw[←uQ];ring
  _<=(r*(n+K):N)*A+B*(Q l+Y)*((2:R)^(r*(n+K))/(1-((2:R)^(n+K))⁻¹)):=uj zo (ua G (by positivity))
  _=_:=by ring
lemma CO.restrictBlocks{A B l:R}{n K r s:N}{T:D}(X:CO A B l n K r T)(W:0<B)(V:s<=r):CO A B l n K s (T∩Ap A B (s*(n+K))):=by
 intro b;have U:=RD (A:=A) W b.isLt (n+K)
 have S:(T∩Ap A B (s*(n+K)))∩Bw A B (n+K) b.val=T∩Bw A B (n+K) b.val:=by
  rw[inter_assoc,yB.mpr U]
 rw[S];exact X ⟨b.val,b.isLt.trans_le V⟩
lemma RJ{A B l W:R}{n K r s:N}{T:D}(Y:0<B)(U:0<n+K)(S:s<=r)(P:CO A B l n K r T)(O:(n:R)<=W*(2:R)^K):(T∩Ap A B (s*(n+K))).card=s*(n+K)∧(∑p∈T∩Ap A B (s*(n+K)),Z (p:R))<=(s*(n+K):N)*A+B*(Q l+W)*(2:R)^(s*(n+K))/(1-((2:R)^(n+K))⁻¹):=by
 have V:=P.restrictBlocks Y S;exact⟨Jf Y inter_subset_right V,RK Y U inter_subset_right V O⟩
lemma RI{A B l I:R}(W:0<B)(n K r:N)(L:Fin r->R)(V:∀b,0<=L b)(U:∀b,L b<=FA A (B*2^(b.val*(n+K))) l I n K):(∏b,L b)<=E8 A B l I n K r:=by
 rw[RG W];exact uL (fun b _=>V b) (fun b _=>U b)
lemma g3{α:Type*}[zj α](S:N->ze α)(n:N)(F:(Fin (n+1)->α)->R):(∑x∈wt (fun i:Fin (n+1)=>S i.val),F x)=∑x∈wt (fun i:Fin n=>S i.val),∑y∈S n,F (y6 x y):=by
 have Y:=Finset.filter_piFinset_eq_map_snocEquiv (fun i:Fin (n+1)=>S i.val) (fun _=>True);simp only[filter_true] at Y;rw[Y,sum_map,sum_product,zE];rfl
lemma Mt{α:Type*}[zj α](S:N->ze α)(w:N->α->R)(c:N->R)(gQx:(n:N)->(Fin n->α)->Prop)[∀n,zs (gQx n)](W:∀i x,x∈S i->0<=w i x)(O:∀x,gQx 0 x)(n:N)(V:∀i<n,0<=c i)(U:∀i<n,∀x∈wt (fun j:Fin i=>S j.val),gQx i x->c i<=∑y∈S i,w i y*(if gQx (i+1) (y6 x y) then 1 else 0)):(∏i∈zf n,c i)<=∑x∈wt (fun i:Fin n=>S i.val),
    (∏i,w i.val (x i))*(if gQx n x then 1 else 0):=by
 induction n with
 | zero=> simp[O]
 | succ n ih=>
  have Y:=ih (fun i Y=>V i (by omega)) (fun i Y=>U i (by omega))
  rw[prod_range_succ];apply (ub Y (V n (by omega))).trans
  rw[sum_mul,g3];apply uI;intro x T;have P:0<=∏i:Fin n,w i.val (x i):=uM (fun i _=>W i.val (x i) (Fintype.mem_piFinset.mp T i))
  have M:(∑y∈S n,(∏i:Fin (n+1),w i.val ((y6 x y:Fin (n+1)->α) i))*(if gQx (n+1) (y6 x y) then 1 else 0))=(∏i:Fin n,w i.val (x i))*(∑y∈S n,w n y*(if gQx (n+1) (y6 x y) then 1 else 0)):=by
   rw[uQ];apply uH rfl;intro y _;rw[Fin.prod_univ_castSucc];simp only[wR,wS,Fin.val_castSucc,Fin.val_last,uw]
  rw[M];by_cases X:gQx n x
  · rw[zn X,zk]
    exact ua (U n (by omega) x T X) P
  · rw[zp X,zl,xg]
    exact ue P (uN (fun y L=>ue (W n y L) (by split_ifs<;> norm_num)))
lemma Nl{A:zS}(Y:zC A)(g:R):zC (Az A g):=by
 have X:Az A g=(fun x:R=>x+g) '' A:=by
  ext z;constructor
  · intro W
    exact⟨z-g,W,sub_add_cancel z g⟩
  · rintro ⟨x,V,rfl⟩
    simpa only[Az,wB,add_sub_cancel_right] using V
 rw[X];exact Y.image (by fun_prop)
def D9(Y a b:R)(n:N):zS:=yJ (a+Ck Y n) (b-Ck Y n)
lemma fD(Y a b:R)(n:N):D9 Y a b (n+1)=yJ ((a+Ck Y n)+Bi Y n) ((b-Ck Y n)-Bi Y n):=by
 simp only[D9,N8,add_assoc,sub_add_eq_sub_sub]
inductive CP (Y e a b:R) (A:zS):
  (n:N)->(Fin n->D)->zS->Prop where
 | initial (x:Fin 0->D):CP Y e a b A 0 x A
 | step {n:N}{x:Fin n->D}{S:zS}
   (X:CP Y e a b A n x S)
   {T:D}(W:T.card=2) {p q:N}(V:p∈T) (U:q∈T)
   (P:zh.real (D9 Y a b (n+1) \Bn (S∪Az S (Z (p:R)-Z (q:R))) e)<=4*(zh.real (D9 Y a b n \ S))^2/Bi Y n):
   CP Y e a b A (n+1) (y6 x T) (Bn (S∪Az S (Z (p:R)-Z (q:R))) e)
lemma CP.isCompact{Y e a b:R}{A S:zS}{n:N}{x:Fin n->D}(h:CP Y e a b A n x S)(X:zC A):zC S:=by
 induction h with
 | initial=> exact X
 | step _ _ _ _ _ ih=>
  exact J8 (ih.union (Nl ih _)) _
lemma CP.counts{Y e a b:R}{A S:zS}{n:N}{x:Fin n->D}(h:CP Y e a b A n x S):∀i,(x i).card=2:=by
 induction h with
 | initial=> exact fun i=>Fin.elim0 i
 | step _ X _ _ _ ih=>
  apply Fin.lastCases
  · simpa only[wS] using X
  · intro i
    simpa only[wR] using ih i
lemma CP.hole_bound{Y e a b:R}{A S:zS}{n:N}{x:Fin n->D}(h:CP Y e a b A n x S)(X:0<Y)(V:zh.real (yJ a b \ A)<=Y/(2:R)^10):zh.real (D9 Y a b n \ S)<=Y/(2:R)^BO n:=by
 induction h with
 | initial=>
  simpa only[D9,N9,zO,z6,BO,pow_zero,Nat.mul_one,Nat.add_zero] using V
 | @step n x S L T K p q J H U ih=>
  have P:zh.real (D9 Y a b n \ S)/Y<=1/(2:R)^BO n:=by
   apply (ug X).mpr;simpa only[uu,zu,uv] using ih
  have O:=fH X n U;have W:=O.trans (ua (ul (un va X.le) P 2) (by positivity))
  rw[fG n] at W;have M:=(ug X).mp W;simpa only[uu,zu,uv] using M
lemma iG{A S:zS}{ι:Type*}{P:ze ι}{x:ι->R}{d e:R}(Y:S⊆Bc A P x d):Bn S e⊆Bc A P x (d+e):=by
 intro z X;obtain⟨t,W,O⟩:=X;obtain⟨J,V,a,U,M⟩:=GD.mp (Y W);refine GD.mpr ⟨J,V,a,U,?_⟩;have T:z-a-(∑i∈J,x i)=(z-t)+(t-a-(∑i∈J,x i)):=by ring
 rw[T];exact (abs_add_le _ _).trans (by linarith)
lemma Ms{n:N}(A:zS)(x:Fin n->R)(g d:R):Bc A univ (y6 x g) d=Bc A univ x d∪ Az (Bc A univ x d) g:=by
 simpa only[Bc,Fb] using JD (Bn A d) x g
lemma iF{A S:zS}{n:N}{x:Fin n->R}{d e g:R}(X:S⊆Bc A univ x d):Bn (S∪Az S g) e⊆Bc A univ (y6 x g) (d+e):=by
 rw[Oe,Ms];have Y:=iG (e:=e) X;exact Set.union_subset_union Y (fun _ W=>Y W)
lemma CP.geometry{X e a b:R}{A S:zS}{n:N}{x:Fin n->D}(h:CP X e a b A n x S):∃g:Fin n->R,(∀i,∃p∈x i,∃q∈x i,g i=Z (p:R)-Z (q:R))∧S⊆Bc A univ g ((n:R)*e):=by
 induction h with
 | initial x=>
  let g:Fin 0->R:=fun i=>Fin.elim0 i;refine⟨g,fun i=>Fin.elim0 i,?_⟩;have Y:=JE A g;rw[Fb] at Y;simpa only[w0,xg,Bc,KC,Y] using Set.Subset.refl A
 | @step n x S M T L p q W V K ih=>
  obtain⟨g,U,P⟩:=ih;refine⟨y6 g (Z (p:R)-Z (q:R)),?_,?_⟩
  · apply Fin.lastCases
    · simpa only[wS] using ⟨p,W,q,V,rfl⟩
    · intro i
      simpa only[wR] using U i
  · have O:=iF (e:=e) (g:=Z (p:R)-Z (q:R)) P
    convert O using 1;congr 1;push_cast;ring
def Dy(Y e a b:R)(A:zS)(n:N)(x:Fin n->D):Prop:=∃S,CP Y e a b A n x S
def BH(Y l:R):R:=l*Q (-5*Y)*(Y/4)^2/2
def GS(W:R)(u Y l:N->R)(n:N):Prop:=∀i<n,Z 2<=u i∧0<Y i∧Y i<=1∧8*Ad<=Y i*u i∧0<=l i∧l i<=(1:R)/2-64*Q (-u i)/Y i∧Y i*u i=Bi W i
lemma e1{A:zS}(J:zC A){W a b I:R}(H:1<=I)(G:I<=2)(u X l:N->R)(n:N)(L:GS W u X l n):(∏i∈zf n,BH (X i) (l i))<=∑x∈ET (fun i:Fin n=>Af (u i.val) ((1+X i.val)*u i.val)),(∏i,Ab (Af (u i.val) ((1+X i.val)*u i.val)) I (x i))*(if Dy W (32*Ad) a b A n x then 1 else 0):=by
 let P:N->D:=fun i=>Af (u i) ((1+X i)*u i);change (∏i∈zf n,BH (X i) (l i))<=∑x∈wt (fun i:Fin n=>(P i.val).powerset),(∏i,Ab (P i.val) I (x i))*(if Dy W (32*Ad) a b A n x then 1 else 0);apply Mt (fun i=>(P i).powerset) (fun i T=>Ab (P i) I T) (fun i=>BH (X i) (l i)) (Dy W (32*Ad) a b A)
 · intro i T _
   exact (A8 (fun p U=>(As.mp U).1) (by linarith:0< I) T).le
 · intro x
   exact⟨A,CP.initial x⟩
 · intro i M
   have k:=(L i M).2.2.2.2.1;unfold BH;positivity
 · intro i M x _ F
   obtain⟨S,K⟩:=F;obtain⟨E,d9,B,z,y,w,v⟩:=L i M;let ai:=a+Ck W i;let bi:=b-Ck W i;let StepGood:D->Prop:=fun T=>T.card=2∧HG S (yJ (ai+X i*u i) (bi-X i*u i)) (32*Ad) (4*(zh.real (yJ ai bi \ S))^2/(X i*u i)) T;have t:BH (X i) (l i)<=∑T∈(P i).powerset.filter StepGood,Ab (P i) I T:=e5 (K.isCompact J) H G E d9 B z y w
   have s (T:D) (O:StepGood T):Dy W (32*Ad) a b A (i+1) (y6 x T):=by
    obtain⟨r,p,U,q,o9,m⟩:=O;refine⟨_,CP.step K r U o9 ?_⟩;rw[fD];simpa only[ai,bi,v,D9] using m
   apply t.trans;rw[uR];apply uI;intro T _;have ll9:0<=Ab (P i) I T:=(A8 (fun p U=>(As.mp U).1) (by linarith:0< I) T).le
   change (if StepGood T then Ab (P i) I T else 0)<=Ab (P i) I T*(if Dy W (32*Ad) a b A (i+1) (y6 x T) then 1 else 0);by_cases O:StepGood T
   · simp only[zn O,zn (s T O),zk,z7]
   · simp only[zp O]
     exact ue ll9 (by split_ifs<;> norm_num)
lemma eQ{A:zS}(U:zC A){W a b I:R}(S:1<=I)(P:I<=2)(u Y l:N->R)(n:N)(O:GS W u Y l n)(M:zt (fun i j:Fin n=>
   zm (Af (u i.val) ((1+Y i.val)*u i.val)) (Af (u j.val) ((1+Y j.val)*u j.val)))):
  (∏i∈zf n,BH (Y i) (l i))<=∑T∈(Al (fun i:Fin n=>
    Af (u i.val) ((1+Y i.val)*u i.val))).powerset,
    Ab (Al (fun i:Fin n=>
     Af (u i.val) ((1+Y i.val)*u i.val))) I T*
     (if Dy W (32*Ad) a b A n (fun i=>T∩Af (u i.val) ((1+Y i.val)*u i.val)) then 1 else 0):=by
 rw[IG _ M I (fun x=>if Dy W (32*Ad) a b A n x then 1 else 0)];exact e1 U S P u Y l n O
open scoped ENNReal
lemma bH{Y:zY R}[zZ Y]{H:R->R}(O:zA H)(W:∀x,0<=H x)(U:zz H Y){d b:R}(_hd:0<=d)(d9:d<=1)(T:0<=b)(S:(∫x,H x ∂Y)<=(1-d)*b):d/2<=Y.real {x | H x<=(1-d/2)*b}:=by
 let zR:=(1-d/2)*b;have P:MeasurableSet {x | H x<=zR}:=xq O uG;by_cases V:b=0
 · have M:(∫x,H x ∂Y)=0:=by
    apply le_antisymm _ (integral_nonneg W);simpa only[V,zl] using S
   have L:=(integral_eq_zero_iff_of_nonneg W U).mp M
   have K:{x | H x<=zR}∈ae Y:=by
    filter_upwards[L] with x X
    simp only[X,Pi.zero_apply,zR,V,zl,z7]
   have J:=(mem_ae_iff_prob_eq_one P).mp K;change d/2<=Y.real {x | H x<=zR};rw[zY.real,J,ENNReal.toReal_one];linarith
 · have G:0<b:=x0 T (Ne.symm V)
   have B:0<zR:=uq (by linarith) G
   have F:=mul_meas_ge_le_integral_of_nonneg (yX W) U zR
   have E:(1-d)*b<=zR*(1-d/2):=by
    dsimp[zR];nlinarith[ue (uk d) T]
   have A:Y.real {x | zR<=H x}<=1-d/2:=by
    have z:=(F.trans S).trans E;nlinarith
   have y:Y.real {x | H x<=zR}ᶜ<=Y.real {x | zR<=H x}:=by
    apply vb _ (measure_ne_top _ _);intro x X;change ¬H x<=zR at X;exact (uB X).le
   have w:=probReal_add_probReal_compl (μ:=Y) P;change d/2<=Y.real {x | H x<=zR};linarith
lemma a9{u L t:R}(Y:0<L)(X:2*L<=u)(W:t∈yJ (-L) L):(1/16:R)/L<=CJ u (2*L) t:=by
 have V:=(Kc (by positivity:(0:R)<2*L) X).2.2.2.2.2 t
 have U:|t|<=L:=yE.mpr W;apply ur _ V;rw[xJ (by linarith:0<=2*L - |t|)]
 have T:0<4*(2*L)^2:=by positivity
 apply (ux Y T).mpr;nlinarith[ua U Y.le]
lemma an{E B:zS}(X:MeasurableSet E)(W:MeasurableSet B){L c Y:R}(V:E⊆yJ 0 L)(P:B⊆yJ 0 L)(O:0<L)(U:0<=c)(M:0<=Y)(K:c*Y<=1)(J:Y*L<=zh.real B){f:R->R}(H:zA f)(G:∀g,0<=f g)(F:∀g∈yJ (-L) L,c/L<=f g)(T:(∫⁻ g:R,yL (f g))=1):c*Y/2<=(AG f).real {g | zh.real (E \ Az B g)<=(1-c*Y/2)*zh.real E}:=by
 let:zZ (AG f):=IL f T;have d9:zh E≠∞:=vc V isCompact_Icc.measure_ne_top
 have A:zA (fun g=>zh.real (E \ Az B g)):=by
  have z:(fun g=>zh.real (E \ Az B g))=fun g=>zh.real E-Cd E B g:=funext (Kh X W d9);rw[z];exact uG.sub (Kf X W)
 have S:=am X W V P H G F T
 have y:c*Y<=c*zh.real B/L:=by
  apply (uh O).mpr;nlinarith[ua J U]
 apply bH A (fun _=>va) S.1 (ue U M) K va;exact S.2.trans (ub (sub_le_sub_left y 1) va)
lemma O4{B:zS}{Y L:R}(X:0<L)(W:B⊆yJ 0 L)(U:Y*L<=zh.real B):Y<=1:=by
 have V:=vb (μ:=zh) W isCompact_Icc.measure_ne_top;rw[volume_real_Icc_of_le X.le,z6] at V;nlinarith
def Dz(A B ii9:zS)(g:R):R:=zh.real (ii9 \ (A∪Az B g))
lemma KX(A B ii9:zS)(g:R):Dz A B ii9 g=zh.real ((ii9 \ A) \ Az B g):=by
 unfold Dz;apply zy zh.real;ext x;simp only[Set.mem_sdiff,Set.mem_union,not_or];tauto
lemma Nq{A B ii9:zS}(Y:MeasurableSet A)(X:MeasurableSet B)(W:MeasurableSet ii9)(V:zh ii9≠∞):zA (Dz A B ii9):=by
 have U:Dz A B ii9=fun g=>
   zh.real (ii9 \ A)-Cd (ii9 \ A) B g:=by
  funext g;rw[KX,Kh (W.diff Y) X (vc wG V)]
 rw[U];exact uG.sub (Kf (W.diff Y) X)
lemma bb{A B:zS}(S:MeasurableSet A)(P:MeasurableSet B){L Y u:R}(X:0<L)(O:0<=Y)(V:B⊆yJ 0 L)(U:Y*L<=zh.real B)(T:2*L<=u):Y/32<=(AG (CJ u (2*L))).real {g | Dz A B (yJ 0 L) g<=(1-Y/32)*zh.real (yJ 0 L \ A)}:=by
 have K:=O4 X V U;have W:=Kc (by positivity:(0:R)<2*L) T
 have h:=an (uF.diff S) P wG V X (c:=1/16) (by norm_num) O (by linarith)
  U W.1 W.2.1 (fun g M=>a9 X T M) W.2.2.1
 simpa only[KX,show (1/16:R)*Y/2=Y/32 by ring] using h
lemma O3{A B ii9:zS}{x y e:R}(Y:|y-x|<=e)(X:zh ii9≠∞):Dz A (Bn B e) ii9 y<=Dz A B ii9 x:=by
 apply vb _ (vc wG X);apply Set.sdiff_subset_sdiff_right;apply Set.union_subset_union_right;intro z W;refine⟨z-x,W,?_⟩;have V:z-y-(z-x)=x-y:=by ring
 rw[V,abs_sub_comm];exact Y
def KT(A B:zS)(L Y e:R)(T:D):Prop:=∃p∈T,∃q∈T,Dz A (Bn B e) (yJ 0 L) (Z (p:R)-Z (q:R))<=(1-Y/32)*zh.real (yJ 0 L \ A)
lemma e3{A B:zS}(W:zC A)(V:zC B){L X I u Y l:R}(K:0<L)(J:0<=X)(H:B⊆yJ 0 L)(F:X*L<=zh.real B)(d9:1<=I)(z:I<=2)(P:Z 2<=u)(w:0<Y)(O:Y<=1)(v:8*Ad<=Y*u)(M:Y*u=2*L)(t:0<=l)(s:l<=X/32-64*Q (-u)/Y):BH Y l<=∑T∈(Af u ((1+Y)*u)).powerset.filter (fun T=>T.card=2∧KT A B L X (32*Ad) T),Ab (Af u ((1+Y)*u)) I T:=by
 let zR:=(1-X/32)*zh.real (yJ 0 L \ A);let E:zS:={x | Dz A B (yJ 0 L) x<=zR};let G:zS:={y | Dz A (Bn B (32*Ad)) (yJ 0 L) y<=zR};have r:MeasurableSet E:=xq (Nq W.measurableSet V.measurableSet uF isCompact_Icc.measure_ne_top) uG;have q:MeasurableSet G:=xq (Nq W.measurableSet (Np V _) uF isCompact_Icc.measure_ne_top) uG
 have p:∀x∈E,∀y,|y-x|<=32*Ad->y∈G:=by
  intro x o9 y n;exact (O3 n isCompact_Icc.measure_ne_top).trans o9
 have m:0<u:=(uU (by norm_num:(1:R)<2)).trans_le P
 have ll9:2*L<=u:=M.symm ▸ mul_le_of_le_one_left m.le O
 have k:X/32<=(AG (CJ u (Y*u)) E).toReal:=by
  rw[M];exact bb W.measurableSet V.measurableSet K J H F ll9
 have h:=NX d9 z P w O v r q p k t s;exact h
inductive B3 (L Y e:R) (B:zS):
  (n:N)->(Fin n->D)->zS->Prop where
 | initial (x:Fin 0->D):B3 L Y e B 0 x B
 | step {n:N}{x:Fin n->D}{A:zS}
   (X:B3 L Y e B n x A)
   {T:D}(W:T.card=2) {p q:N}(V:p∈T) (U:q∈T)
   (S:Dz A (Bn B e) (yJ 0 L) (Z (p:R)-Z (q:R))<=(1-Y/32)*zh.real (yJ 0 L \ A)):
   B3 L Y e B (n+1) (y6 x T) (A∪Az (Bn B e) (Z (p:R)-Z (q:R)))
lemma B3.isCompact{L X e:R}{A B:zS}{n:N}{x:Fin n->D}(h:B3 L X e B n x A)(Y:zC B):zC A:=by
 induction h with
 | initial=> exact Y
 | step _ _ _ _ _ ih=>
  exact ih.union (Nl (J8 Y _) _)
lemma B3.counts{L Y e:R}{A B:zS}{n:N}{x:Fin n->D}(h:B3 L Y e B n x A):∀i,(x i).card=2:=by
 induction h with
 | initial=> exact fun i=>Fin.elim0 i
 | step _ X _ _ _ ih=>
  apply Fin.lastCases
  · simpa only[wS] using X
  · intro i
    simpa only[wR] using ih i
lemma B3.hole_bound{L Y e:R}{A B:zS}{n:N}{x:Fin n->D}(h:B3 L Y e B n x A)(W:0<=L)(U:Y<=32):zh.real (yJ 0 L \ A)<=(1-Y/32)^n*L:=by
 induction h with
 | initial=>
  have X:=vb (μ:=zh) (wG (s:=yJ 0 L) (t:=B)) isCompact_Icc.measure_ne_top;simpa only[volume_real_Icc_of_le W,z6,pow_zero,zu] using X
 | @step n x A S T P p q O M X ih=>
  have V:=X.trans (ua ih (by linarith:0<=1-Y/32))
  simpa only[Dz,zw,xs,uw] using V
lemma B3.geometry{L X e:R}{A B:zS}{n:N}{x:Fin n->D}(h:B3 L X e B n x A)(W:0<=e):∃g:Fin n->R,(∀i,∃p∈x i,∃q∈x i,g i=Z (p:R)-Z (q:R))∧A⊆Bc B univ g e:=by
 induction h with
 | initial x=>
  let g:Fin 0->R:=fun i=>Fin.elim0 i;refine⟨g,fun i=>Fin.elim0 i,?_⟩;have Y:=JE (Bn B e) g;rw[Fb] at Y;change B⊆D1 (Bn B e) univ g;rw[Y];intro z V;exact⟨z,V,by simpa only[sub_self,abs_zero] using W⟩
 | @step n x A M T K p q U S J ih=>
  obtain⟨g,P,O⟩:=ih;refine⟨y6 g (Z (p:R)-Z (q:R)),?_,?_⟩
  · apply Fin.lastCases
    · simpa only[wS] using ⟨p,U,q,S,rfl⟩
    · intro i
      simpa only[wR] using P i
  · rw[Ms]
    apply Set.union_subset_union O;intro z Y;apply GC.mpr;refine⟨∅,empty_subset _,?_⟩;change z-(Z (p:R)-Z (q:R))∈Bn B e at Y;simpa only[sum_empty,z6] using Y
def Do(L Y e:R)(B:zS)(n:N)(x:Fin n->D):Prop:=∃A,B3 L Y e B n x A
def GU(L W:R)(u Y l:N->R)(n:N):Prop:=∀i<n,Z 2<=u i∧0<Y i∧Y i<=1∧8*Ad<=Y i*u i∧0<=l i∧l i<=W/32-64*Q (-u i)/Y i∧Y i*u i=2*L
lemma e2{B:zS}(M:zC B){L X I:R}(H:0<L)(G:0<=X)(F:B⊆yJ 0 L)(E:X*L<=zh.real B)(d9:1<=I)(z:I<=2)(u W l:N->R)(n:N)(K:GU L X u W l n):(∏i∈zf n,BH (W i) (l i))<=∑x∈ET (fun i:Fin n=>Af (u i.val) ((1+W i.val)*u i.val)),(∏i,Ab (Af (u i.val) ((1+W i.val)*u i.val)) I (x i))*(if Do L X (32*Ad) B n x then 1 else 0):=by
 let P:N->D:=fun i=>Af (u i) ((1+W i)*u i);change (∏i∈zf n,BH (W i) (l i))<=∑x∈wt (fun i:Fin n=>(P i.val).powerset),(∏i,Ab (P i.val) I (x i))*(if Do L X (32*Ad) B n x then 1 else 0);apply Mt (fun i=>(P i).powerset) (fun i T=>Ab (P i) I T) (fun i=>BH (W i) (l i)) (Do L X (32*Ad) B)
 · intro i T _
   exact (A8 (fun p U=>(As.mp U).1) (by linarith:0< I) T).le
 · intro x
   exact⟨B,B3.initial x⟩
 · intro i O
   have e:=(K i O).2.2.2.2.1;unfold BH;positivity
 · intro i O x _ y
   obtain⟨A,J⟩:=y;obtain⟨w,v,t,s,r,o9,m⟩:=K i O;let StepGood:D->Prop:=fun T=>T.card=2∧KT A B L X (32*Ad) T;have ll9:BH (W i) (l i)<=∑T∈(P i).powerset.filter StepGood,Ab (P i) I T:=e3 (J.isCompact M) M H G F E d9 z w v t s m r o9
   have k (T:D) (S:StepGood T):Do L X (32*Ad) B (i+1) (y6 x T):=by
    obtain⟨j,p,U,q,h,g⟩:=S;exact⟨_,B3.step J j U h g⟩
   apply ll9.trans;rw[uR];apply uI;intro T _;have f:0<=Ab (P i) I T:=(A8 (fun p U=>(As.mp U).1) (by linarith:0< I) T).le
   change (if StepGood T then Ab (P i) I T else 0)<=Ab (P i) I T*(if Do L X (32*Ad) B (i+1) (y6 x T) then 1 else 0);by_cases S:StepGood T
   · simp only[zn S,zn (k T S),zk,z7]
   · simp only[zp S]
     exact ue f (by split_ifs<;> norm_num)
lemma eR{B:zS}(U:zC B){L X I:R}(S:0<L)(P:0<=X)(O:B⊆yJ 0 L)(M:X*L<=zh.real B)(K:1<=I)(J:I<=2)(u Y l:N->R)(n:N)(H:GU L X u Y l n)(G:zt (fun i j:Fin n=>
   zm (Af (u i.val) ((1+Y i.val)*u i.val)) (Af (u j.val) ((1+Y j.val)*u j.val)))):
  (∏i∈zf n,BH (Y i) (l i))<=∑T∈(Al (fun i:Fin n=>
    Af (u i.val) ((1+Y i.val)*u i.val))).powerset,
    Ab (Al (fun i:Fin n=>
     Af (u i.val) ((1+Y i.val)*u i.val))) I T*
     (if Do L X (32*Ad) B n (fun i=>T∩Af (u i.val) ((1+Y i.val)*u i.val)) then 1 else 0):=by
 rw[IG _ G I (fun x=>if Do L X (32*Ad) B n x then 1 else 0)];exact e2 U S P O M K J u Y l n H
lemma Vw{Y:R}(W:0<Y):∃n:N,(1-Y/32)^n<=1/(2:R)^10:=by
 obtain⟨n,X⟩:=exists_pow_lt_of_lt_one (by positivity:(0:R)<1/(2:R)^10)
  (by linarith:1-Y/32<1)
 exact⟨n,X.le⟩
end V859
end
section
open MeasureTheory Set
open scoped ENNReal
namespace V859
end V859
end
section
open MeasureTheory Set Real
open scoped ENNReal
namespace V859
end V859
end
section
namespace V859
open Finset Real
def Dc(J h b:N):N:=J-b*h
lemma Lo{A B:R}(_hB:0<B){J:N}(Y:A/B<=(2:R)^J)(h b:N):A/(B*(2:R)^(b*h))<=(2:R)^Dc J h b:=by
 rw[div_mul_eq_div_div];by_cases X:b*h<=J
 · rw[Dc,pow_sub₀ _ (by norm_num:(2:R)≠0) X,←uu]
   exact uc Y (by positivity)
 · have W:(2:R)^J<=2^(b*h):=um (by norm_num) (by omega)
   simp only[Dc,Nat.sub_eq_zero_of_le (by omega:J<=b*h),pow_zero]
   exact (uD (by positivity)).mpr (Y.trans W)
lemma QQ{J h b:N}(Y:0<h)(V:J/h+1<=b):Dc J h b=0:=by
 have X:J/h<b:=by omega
 have W:J<b*h:=(Nat.div_lt_iff_lt_mul Y).mp X;exact Nat.sub_eq_zero_of_le W.le
lemma Nm{x:R}(X:0<=x){J:N}(W:x<=(2:R)^J):Z (1+x)<=(J+1:N)*Z 2:=by
 have V:(1:R)<=2^J:=uo (by norm_num)
 have Y:1+x<=(2:R)^(J+1):=by rw[zw];linarith
 simpa only[uZ] using uX (by positivity) Y
lemma QR{A B:R}(F:0<=A)(W:0<B){J h:N}(V:0<h)(U:A/B<=(2:R)^J)(r:N):(∑b∈zf r,(Dc J h b:R)*Z (1+A/(B*(2:R)^(b*h))))<=(min r (J/h+1):N)*(J:R)*(J+1:N)*Z 2:=by
 let f:N->R:=fun b=>(Dc J h b:R)*Z (1+A/(B*(2:R)^(b*h)))
 have T:(∑b∈zf r,f b)=∑b∈zf (min r (J/h+1)),f b:=by
  symm;apply sum_subset (fun b Y=>yn.mpr ((yn.mp Y).trans_le (xy _ _)));intro b Y S
  have P:J/h+1<=b:=by
   have:=yn.mp Y;have E:¬b< min r (J/h+1):=by simpa only[yn] using S
   omega
  simp only[f,QQ V P,w0,xg]
 have O (b:N):f b<=(J:R)*(J+1:N)*Z 2:=by
  have M:0<=A/(B*(2:R)^(b*h)):=by positivity
  have X:Dc J h b<=J:=w3 _ _;have L:=(Lo W U h b).trans (um (by norm_num:(1:R)<=2) X)
  have K:=Nm M L;have H:(Dc J h b:R)<=J:=mod_cast X;have G:=us H K (uV (by linarith)) (yK J)
  simpa only[f,uw] using G
 change (∑b∈zf r,f b)<=_;rw[T]
 calc
  _<=∑_b∈zf (min r (J/h+1)),(J:R)*(J+1:N)*Z 2:=uI (fun b _=>O b)
  _=_:=by simp only[zL,card_range,uy];ring
lemma Op{h:N}(V:0<h)(r:N):(∑b∈zf r,1/(2:R)^(b*h))<=2:=by
 have Y:(∑b∈zf r,((1:R)/2)^b)<=2:=by
  have h:=x5 (m:=0) (n:=r) (by norm_num:(0:R)<=1/2) (by norm_num:(1:R)/2<1)
  norm_num at h ⊢;exact h
 apply ur _ Y;apply uI;intro b _
 have X:b<=b*h:=by
  simpa only[Nat.mul_one] using wP b (by omega:1<=h)
 have W:(2:R)^b<=2^(b*h):=um (by norm_num) X
 simpa only[div_pow,z9] using uf (by positivity) W
lemma Lq{A B:R}(X:0<=A)(W:0<B){h:N}(Y:0<h)(r:N):(∑b∈zf r,1/(A+B*(2:R)^(b*h)))<=2/B:=by
 calc
  _<=∑b∈zf r,(1/B)*(1/(2:R)^(b*h)):=by
   apply uI;intro b _
   calc
    _<=1/(B*(2:R)^(b*h)):=uf (by positivity) (by linarith)
    _=_:=by field_simp
  _=(1/B)*∑b∈zf r,1/(2:R)^(b*h):=(uQ _ _ _).symm
  _<=(1/B)*2:=ua (Op Y r) (by positivity)
  _=_:=by ring
lemma iZ{B:R}(Y:0<B)(j:N):AC (B*(2:R)^j)=AC B*(1/(2:R)^j):=by
 have X:0<Z (2:R):=uU (by norm_num)
 unfold AC;field_simp
lemma QY{B:R}(Y:0<B){h:N}(X:0<h)(r:N):(∑b∈zf r,AC (B*(2:R)^(b*h)))<=2*AC B:=by
 have W:0<=AC B:=by
  unfold AC;positivity [BZ,uU (by norm_num:(1:R)<2)]
 simp only[iZ Y,←uQ];simpa only[uv] using ua (Op X r) W
lemma QX{A B I:R}(V:0<=A)(X:0<B)(T:0<=I){J h:N}(W:0<h)(U:A/B<=(2:R)^J)(n r:N):(∑b∈zf r,(2*I*Ad/(A+B*(2:R)^(b*h))+(Dc J h b:R)*Z (1+A/(B*(2:R)^(b*h)))+2+2*(n:R)*AC (B*(2:R)^(b*h))))<=4*I*Ad/B+(min r (J/h+1):N)*(J:R)*(J+1:N)*Z 2+2*(r:R)+4*(n:R)*AC B:=by
 have S:(∑b∈zf r,2*I*Ad/(A+B*(2:R)^(b*h)))<=4*I*Ad/B:=by
  calc
   _=(2*I*Ad)*∑b∈zf r,1/(A+B*(2:R)^(b*h)):=by
    rw[uQ];apply uH rfl;intro b _;ring
   _<=(2*I*Ad)*(2/B):=ua (Lq V X W r) (by positivity [BZ])
   _=_:=by ring
 have P:(∑b∈zf r,2*(n:R)*AC (B*(2:R)^(b*h)))<=4*(n:R)*AC B:=by
  rw[←uQ];have h:=ua (QY X W r) (by positivity:0<=2*(n:R))
  calc
   _<=2*(n:R)*(2*AC B):=h
   _=_:=by ring
 simp only[uP,zL,card_range,uy];have O:=QR V X W U r;linarith
lemma TA{x:R}(Y:0<=x){J:N}(X:x<=(2:R)^J)(zN:N):(∑ll9∈zf zN,Z (1+x/(2:R)^ll9))<=((J+1:N):R)^2*Z 2+2:=by
 have h:=OI Y X zN;have W:=Nm Y X;have V:=ua W (yK J);have U:0<=Z (2:R):=uV (by norm_num)
 have T:(0:R)<=J:=yK J;push_cast at V ⊢;nlinarith
lemma TF{A B:R}(Y:0<=A)(X:0<B){J:N}(W:A/B<=(2:R)^J)(r n K:N):(∑b∈zf r,∑j∈zf K,Z (1+(A/B)/(2:R)^(b*(n+K)+n+j)))<=((J+1:N):R)^2*Z 2+2:=by
 have V (ll9:N):0<=Z (1+(A/B)/(2:R)^ll9):=by
  apply uV;have:0<=(A/B)/(2:R)^ll9:=by positivity
  linarith
 apply ur _ (TA (un Y X.le) W (r*(n+K)));rw[Ow];apply uI;intro b _;rw[xP];simp only[Nat.add_assoc];exact ya (uN (fun i _=>V (b*(n+K)+i)))
end V859
end
section
open MeasureTheory Set Real
open scoped ENNReal
namespace V859
end V859
end
section
namespace V859
open Finset Real MeasureTheory
def GM{ι:Type*}(p q:ι->N)(z:ι ×Bool):N:=if z.2 then p z.1 else q z.1
def IS{ι:Type*}(p q:ι->N):Prop:=∀x y:ι ×Bool,GM p q x=GM p q y->x.1=y.1
def ID{ι:Type*}[zd ι](p q:ι->N):D:=univ.image p∪univ.image q
def Hx{ι:Type*}[zd ι](p q:ι->N)(b:ι->Bool):D:=univ.image (fun i=>GM p q (i,b i))
lemma dB{ι:Type*}[zd ι](p q:ι->N)(b:ι->Bool):Hx p q b⊆ID p q:=by
 intro r Y;obtain⟨i,_,rfl⟩:=Finset.mem_image.mp Y;cases X:b i
 · exact Finset.mem_union_right _ (xL q (zq i))
 · exact Finset.mem_union_left _ (xL p (zq i))
lemma dA{ι:Type*}[zd ι]{p q:ι->N}(Y:IS p q)(b:ι->Bool):(∑r∈Hx p q b,Z (r:R))=(∑i,Z (q i:R))+∑i,if b i then Z (p i:R)-Z (q i:R) else 0:=by
 rw[Hx,xk (fun i _ j _ X=>Y (i,b i) (j,b j) X)]
 calc
  _=∑i,(Z (q i:R)+if b i then Z (p i:R)-Z (q i:R) else 0):=by
   apply uH rfl;intro i _;cases b i<;> simp[GM]
  _=_:=uP
lemma fl{ι:Type*}[zd ι]{p q:ι->N}{C:D}(P:IS p q)(O:zm C (ID p q))(d e:R):Az (Bc (Ag C d) univ (fun i=>Z (p i:R)-Z (q i:R)) e) ((∑i,Z (q i:R))+e)⊆Ag (C∪ID p q) (d+2*e):=by
 intro z Y;change z-((∑i,Z (q i:R))+e)∈D1 (Bn (Ag C d) e) univ (fun i=>Z (p i:R)-Z (q i:R)) at Y;obtain⟨J,_,a,M,X⟩:=GC.mp Y;let b:ι->Bool:=fun i=>decide (i∈J)
 have L:(∑i,if b i then Z (p i:R)-Z (q i:R) else 0)=∑i∈J,(Z (p i:R)-Z (q i:R)):=by
  simp only[b,decide_eq_true_eq];rw[←uR];simp
 rw[←L] at X;obtain⟨U,W,V⟩:=DN.mp M;have T:=dB p q b;have K:zm U (Hx p q b):=O.mono W T;refine DN.mpr ⟨U∪Hx p q b,union_subset_union W T,?_⟩;rw[sum_union K,dA P b];have S:=yE.mp X;constructor<;> linarith[V.1,V.2,S.1,S.2]
lemma bX{ι:Type*}{T:ι->D}{p q:ι->N}(X:zt (fun i j=>zm (T i) (T j)))(W:∀i,p i∈T i)(V:∀i,q i∈T i):IS p q:=by
 have Y (x:ι ×Bool):GM p q x∈T x.1:=by
  cases U:x.2<;> simp only[GM,U,Bool.false_eq_true,xh,if_true]
  · exact V x.1
  · exact W x.1
 intro x y S;by_contra P;exact Finset.disjoint_left.mp (X P) (Y x) (S ▸ Y y)
lemma dE{ι:Type*}[zd ι]{T:ι->D}{p q:ι->N}(X:∀i,p i∈T i)(W:∀i,q i∈T i):ID p q⊆Al T:=by
 intro r Y;rcases Finset.mem_union.mp Y with Y | Y
 · obtain⟨i,_,rfl⟩:=Finset.mem_image.mp Y
   exact yp.mpr ⟨i,zq i,X i⟩
 · obtain⟨i,_,rfl⟩:=Finset.mem_image.mp Y
   exact yp.mpr ⟨i,zq i,W i⟩
lemma OK{A:zS}(Y:MeasurableSet A)(t:R):zh (Az A t)=zh A:=by
 rw[Az,←wC (f:=fun x:R=>x-t) (by fun_prop) Y]
 simpa only[sub_eq_add_neg] using zy (fun X:zY R=>X A) (map_add_right_eq_self zh (-t))
lemma fX(a b t:R):Az (yJ a b) t=yJ (a+t) (b+t):=by
 ext z;change (a<=z-t∧z-t<=b)↔(a+t<=z∧z<=b+t);constructor<;> rintro ⟨Y,X⟩<;> constructor<;> linarith
lemma iH{A d9 ii9:zS}(Y:MeasurableSet A)(X:MeasurableSet ii9)(V:zh ii9≠⊤)(t:R)(U:Az A t⊆d9):zh.real (Az ii9 t \ d9)<=zh.real (ii9 \ A):=by
 have T:zh (Az (ii9 \ A) t)≠⊤:=by
  rw[OK (X.diff Y)];exact vc wG V
 calc
  _<=zh.real (Az (ii9 \ A) t):=by
   apply vb _ T;intro z W;exact⟨W.1,fun S=>W.2 (U S)⟩
  _=_:=zy ENNReal.toReal (OK (X.diff Y) t)
end V859
end
section
open Finset Real
namespace V859
def A2(zN:N):R:=∑q∈(Ioc 0 zN).filter yQ,An q
lemma MN(zN:N):0<=A2 zN:=uN fun q _=>Ca q
lemma JS:zx A2:=by
 intro zN M X;apply uJ
 · intro q Y
   exact zH.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp (zH.mp Y).1).1,(mem_Ioc.mp (zH.mp Y).1).2.trans X⟩,(zH.mp Y).2⟩
 · intro q _ _
   exact Ca q
open MeasureTheory
open scoped ENNReal
def AE(I:R):R:=I*Z 2-1-Z (I*Z 2)
def Gj(l I:R):R:=I*Z 2-Z (I*l/2)
def DB(A B I:R)(n J:N):R:=2*I*Ad/(A+B)+J*Z (1+A/B)+2+2*n*AC B
def CD(A B I:R)(n J:N):R:=Q (-(n:R)*(I*Z 2-1-Z (I*Z 2)) -2*I*Ad/(A+B) -J*Z (1+A/B)-2-2*n*AC B)/(Q 1*(n:R)^2)
def Eh(A B:R)(n:N):R:=(8*(n:R)^2*(A+B)/(B*Z 2))*Q (-(A+B))
lemma QU(A B I:R)(n J:N):I5 A B I n J=CD A B I n J-Eh A B n:=rfl
lemma QT{n:N}(X:0<n)(A B I:R)(J:N):CD A B I n J/2=Q (-((n:R)*AE I+DB A B I n J+(1+Z 2+2*Z (n:R)))):=by
 have W:(0:R)<n:=mod_cast X
 have V:Q (1+Z 2+2*Z (n:R))=Q 1*2*(n:R)^2:=by
  rw[u4,u4,show (2:R)*Z (n:R)=Z (n:R)+Z (n:R) by ring,u4,u3 W,u3 (by norm_num:(0:R)<2)]
  ring
 have U:-((n:R)*AE I+DB A B I n J+(1+Z 2+2*Z (n:R)))=(-(n:R)*(I*Z 2-1-Z (I*Z 2)) -2*I*Ad/(A+B)-J*Z (1+A/B) -2-2*n*AC B)-(1+Z 2+2*Z (n:R)):=by
  unfold AE DB;ring
 rw[U,exp_sub,V,CD];ring
def En(A B l I:R)(ll9:N):R:=Gj l I+2*I*Ad/(A+B*2^ll9)+Z (1+(A/B)/(2:R)^ll9)
lemma Ts{A B l I:R}(T:0<=A)(S:0<B)(P:0<l)(O:0< I)(ll9:N):Q (-(I*(Z 2+2*Ad/(A+B*2^ll9))))*(I*l*B*2^ll9/(2*(A+B*2^ll9)))=Q (-En A B l I ll9):=by
 have W:0<1+(A/B)/(2:R)^ll9:=by positivity
 have V:0< I*l/2:=by positivity
 have U:I*l*B*2^ll9/(2*(A+B*2^ll9))=(I*l/2)/(1+(A/B)/(2:R)^ll9):=by field_simp;ring
 calc
  _=Q (-(I*(Z 2+2*Ad/(A+B*2^ll9))))*Q (Z (I*l/2)-Z (1+(A/B)/(2:R)^ll9)):=by
   rw[exp_sub,u3 V,u3 W,U]
  _=_:=by rw[←u4];congr 1;unfold En Gj;ring
lemma QW{A B l I:R}(W:0<=A)(V:0<B)(U:0<l)(T:0< I)(n K:N):FB A B l I n K=Q (-(∑j∈zf K,En A B l I (n+j))):=by
 unfold FB;simp_rw[Ts W V U T];rw[←exp_sum,←sum_neg_distrib,wM (fun j:N=>-En A B l I (n+j))]
lemma Tt(A B l I:R)(s ll9:N):En A (B*(2:R)^s) l I ll9=En A B l I (s+ll9):=by
 simp only[En,zJ,uw,div_mul_eq_div_div]
lemma QK{n:N}(T:0<n)(K:N){A B l I:R}(W:0<=A)(V:0<B)(S:Z 2<=A+B)(U:0<l)(P:l<=Z 2)(O:1<=I)(M:I<=2)(L:4*Ad<=l*B){J:N}(H:A/B<=(2:R)^J)(E:Eh A B n<=CD A B I n J/2):(CD A B I n J/2)*FB A B l I n K<=FA A B l I n K:=by
 have G:CD A B I n J/2<=I5 A B I n J:=by
  rw[QU];linarith
 have F:=ub (G.trans (uz 0 _)) (Lp W V U.le (show (0:R)<=I by linarith) n K)
 exact F.trans (QI T K W V S U P O M L H)
lemma TE{A B:R}(Y:0<=A)(X:0<B)(r n K:N):(∑b∈zf r,∑j∈zf K,1/(A+B*(2:R)^(b*(n+K)+n+j)))<=2/B:=by
 have W:(∑ll9∈zf (r*(n+K)),1/(A+B*(2:R)^ll9))<=2/B:=by
  simpa only[Nat.mul_one] using Lq Y X (by norm_num:0<1) (r*(n+K))
 apply ur _ W;rw[Ow];apply uI;intro b _;rw[xP];simp only[Nat.add_assoc];exact ya (uN (fun _ _=>by positivity))
def FC(A B l I:R)(n K J b:N):R:=(n:R)*AE I+DB A (B*2^(b*(n+K))) I n (Dc J (n+K) b)+(1+Z 2+2*Z (n:R))+∑j∈zf K,En A B l I (b*(n+K)+n+j)
def Ge(_A B l I:R)(n K r J:N):R:=(r:R)*n*AE I+(r:R)*K*Gj l I+r*(3+Z 2+2*Z (n:R))+(min r (J/(n+K)+1):N)*(J:R)*(J+1:N)*Z 2+((J+1:N):R)^2*Z 2+2+8*I*Ad/B+4*n*AC B
lemma TD{A B l I:R}(W:0<=A)(V:0<B)(T:0<=I){J:N}(U:A/B<=(2:R)^J)(r n K:N):(∑b∈zf r,∑j∈zf K,En A B l I (b*(n+K)+n+j))<=(r:R)*K*Gj l I+4*I*Ad/B+((J+1:N):R)^2*Z 2+2:=by
 have S:(∑b∈zf r,∑j∈zf K,2*I*Ad/(A+B*(2:R)^(b*(n+K)+n+j)))<=4*I*Ad/B:=by
  calc
   _=(2*I*Ad)*∑b∈zf r,∑j∈zf K,1/(A+B*(2:R)^(b*(n+K)+n+j)):=by
    simp only[uQ];apply uH rfl;intro b _;apply uH rfl;intro j _;ring
   _<=(2*I*Ad)*(2/B):=ua (TE W V r n K) (by positivity [BZ])
   _=_:=by ring
 have P:=TF W V U r n K;simp only[En,uP,zL,card_range,uy];linarith
lemma RP{A B l I:R}(W:0<=A)(V:0<B)(U:0<=I){n K J:N}(P:0<n+K)(T:A/B<=(2:R)^J)(r:N):(∑b∈zf r,FC A B l I n K J b)<=Ge A B l I n K r J:=by
 have S:=QX W V U P T n r;change (∑b∈zf r,DB A (B*2^(b*(n+K))) I n (Dc J (n+K) b))<=_ at S;have O:=TD (l:=l) W V U T r n K;simp only[FC,uP,zL,card_range,uy];unfold Ge;convert uj (z7 ((r:R)*n*AE I+r*(1+Z 2+2*Z (n:R)))) (uj S O) using 1<;> first | rfl | ring
lemma RO{A B l I:R}(W:0<=A)(S:0<B)(V:0<l)(U:0< I){n:N}(T:0<n)(K J b:N):Q (-FC A B l I n K J b)=(CD A (B*2^(b*(n+K))) I n (Dc J (n+K) b)/2)*FB A (B*2^(b*(n+K))) l I n K:=by
 rw[QT T,QW W (by positivity) V U,←u4]
 congr 1;simp only[FC,Tt,Nat.add_assoc];ring
lemma RH{n:N}(U:0<n)(K r:N){A B l I:R}(T:0<=A)(W:0<B)(P:Z 2<=A+B)(V:0<l)(O:l<=Z 2)(M:1<=I)(L:I<=2)(H:4*Ad<=l*B){J:N}(G:A/B<=(2:R)^J)(F:∀b:Fin r,Eh A (B*2^(b.val*(n+K))) n<=CD A (B*2^(b.val*(n+K))) I n (Dc J (n+K) b.val)/2):Q (-(∑b∈zf r,FC A B l I n K J b))<=E8 A B l I n K r:=by
 have E:0< I:=by linarith
 have d9:=RI (A:=A) (l:=l) (I:=I) W n K r (fun b=>Q (-FC A B l I n K J b.val)) (fun _=>(u1 _).le) (fun b=>?_)
 · convert d9 using 1
   rw[←exp_sum,sum_neg_distrib,wM (fun b:N=>FC A B l I n K J b)]
 · rw[RO T W V E U]
   have z:(1:R)<=2^(b.val*(n+K)):=uo (by norm_num)
   have S:B<=B*(2:R)^(b.val*(n+K)):=by
    simpa only[zk] using ua z W.le
   exact QK U K T (by positivity)
    (P.trans (uj zo S)) V O M L
    (H.trans (ua S V.le))
    (Lo W G (n+K) b.val) (F b)
lemma RF{n:N}(T:0<n)(K r:N){A B l I:R}(W:0<=A)(V:0<B)(S:Z 2<=A+B)(P:0<l)(O:l<=Z 2)(M:1<=I)(L:I<=2)(H:4*Ad<=l*B){J:N}(U:A/B<=(2:R)^J)(G:∀b:Fin r,Eh A (B*2^(b.val*(n+K))) n<=CD A (B*2^(b.val*(n+K))) I n (Dc J (n+K) b.val)/2):Q (-Ge A B l I n K r J)<=E8 A B l I n K r:=by
 apply ur (yk.mpr (neg_le_neg (RP W V (show (0:R)<=I by linarith) (by omega) U r)))
 exact RH T K r W V S P O M L H U G
open Filter
open scoped Topology
lemma SO{I:R}(X:0< I):0<=AE I:=by
 have W:0< I*Z 2:=uq X (uU (by norm_num))
 have h:=uT W;unfold AE;linarith
lemma I6(A B I:R)(n J:N):CD A B I n J=Q (-(n:R)*AE I-DB A B I n J)/(Q 1*(n:R)^2):=by
 unfold CD AE DB;congr 2;ring
lemma QF{A B₀ B:R}(W:0<=A)(Y:0<B₀)(X:B₀<=B){n k:N}(V:n<=k):Eh A B n<=Eh A B₀ k:=by
 have M:0<B:=Y.trans_le X;have U:0<Z (2:R):=uU (by norm_num)
 have L:(n:R)<=k:=mod_cast V;have T:(n:R)^2<=(k:R)^2:=by gcongr
 have S:=ud W Y X
 have P:(8*(n:R)^2/Z 2)*(1+A/B)<=(8*(k:R)^2/Z 2)*(1+A/B₀):=us (uc (ua T (by norm_num)) U.le)
   (uj zo S) (by positivity) (by positivity)
 have O:Q (-(A+B))<=Q (-(A+B₀)):=yk.mpr (by linarith)
 calc
  _=((8*(n:R)^2/Z 2)*(1+A/B))*Q (-(A+B)):=by
   unfold Eh;field_simp;ring
  _<=((8*(k:R)^2/Z 2)*(1+A/B₀))*Q (-(A+B₀)):=us P O (u1 _).le (by positivity)
  _=_:=by
   unfold Eh;field_simp;ring
lemma QS{A B₀ B I:R}(W:0<=A)(V:0<B₀)(X:B₀<=B)(d9:0<=I){n k J H:N}(U:n<=k)(T:J<=H):DB A B I n J<=DB A B₀ I k H:=by
 have S:0<B:=V.trans_le X;have P:0<Z (2:R):=uU (by norm_num)
 have O:=ud (show 0<=2*I*Ad by positivity [BZ])
  (show 0<A+B₀ by positivity) (show A+B₀<=A+B by linarith)
 have M:=ud W V X;have L:Z (1+A/B)<=Z (1+A/B₀):=uX (by positivity) (uj zo M)
 have K:=us (show (J:R)<=H by exact_mod_cast T) L
  (uV (xr (un W S.le))) (yK H)
 have G:AC B<=AC B₀:=by
  unfold AC
  exact ud (by positivity [BZ])
   (by positivity) (ub X P.le)
 have F:0<=AC B:=by
  unfold AC;positivity [BZ]
 have E:=us (ua (show (n:R)<=k by exact_mod_cast U) (by norm_num:(0:R)<=2))
  G F (by positivity:0<=2*(k:R))
 unfold DB;exact uj (uj (uj O K) zo) E
lemma QV{A B₀ B I:R}(V:0<=A)(U:0<B₀)(T:B₀<=B)(X:0< I){n k J H:N}(S:0<n)(W:n<=k)(P:J<=H):CD A B₀ I k H<=CD A B I n J:=by
 have K:(0:R)<n:=mod_cast S;have O:(n:R)<=k:=mod_cast W;have G:=QS V U T X.le W P;have F:=ub O (SO X);have M:Q (-(k:R)*AE I-DB A B₀ I k H)<=Q (-(n:R)*AE I-DB A B I n J):=yk.mpr (by linarith)
 have L:Q 1*(n:R)^2<=Q 1*(k:R)^2:=by gcongr
 rw[I6,I6]
 exact (uc M (by positivity)).trans
  (ud (u1 _).le (by positivity) L)
lemma QG{k n:N}{B:R}(Y:Aq k<=B)(X:n<=k):Eh (Aj k) B n<=Gb k:=QF (Eg k) (BK k) Y X
lemma QZ{I:R}(X:0< I){k n J:N}{B:R}(W:Aq k<=B)(V:0<n)(U:n<=k)(T:J<=CS k):E6 I k<=CD (Aj k) B I n J:=by
 have S:E6 I k=CD (Aj k) (Aq k) I k (CS k):=by
  rw[I6];rfl
 rw[S];exact QV (Eg k) (BK k) W X V U T
lemma QH{I:R}(V:0< I):∀ᶠ k:N in zc,∀(B:R) (n J:N),Aq k<=B->0<n->n<=k->J<=CS k->Eh (Aj k) B n<=CD (Aj k) B I n J/2:=by
 filter_upwards[Q3 I] with k U
 intro B n J X T W S;have P:=QZ V X T W S
 calc
  _<=Gb k:=QG X W
  _<=E6 I k/2:=by simpa only[zK,zu,uv,uu] using U
  _<=_:=uc P (by norm_num)
lemma RE{l I:R}(V:0<l)(S:l<=Z 2)(P:1<=I)(O:I<=2):∀ᶠ k:N in zc,∀(B:R) (n K r J:N),Aq k<=B->0<n->n<=k->J<=CS k->Aj k/B<=(2:R)^J->Q (-Ge (Aj k) B l I n K r J)<=E8 (Aj k) B l I n K r:=by
 have M:∀ᶠ k:N in zc,4*Ad<=l*Aq k:=by
  filter_upwards[HP.eventually_ge_atTop (4*Ad/l)] with k L
  simpa only[uv] using (ug V).mp L
 filter_upwards[QH (show 0< I by linarith),M]
  with k H G
 intro B n K r J W U F E d9;have T:0<B:=(BK k).trans_le W;apply RF U K r (Eg k) T ((Lm k).trans (uj zo W)) V S P O (G.trans (ua W V.le)) d9;intro b
 have A:Aq k<=B*(2:R)^(b.val*(n+K)):=by
  apply W.trans;simpa only[zk] using ua (uo (by norm_num:(1:R)<=2):(1:R)<=2^(b.val*(n+K))) T.le
 exact H _ _ _ A U F ((w3 J _).trans E)
end V859
end
section
open MeasureTheory Set Real Filter
open scoped ENNReal
namespace V859
end V859
end
section
namespace V859
open Finset MeasureTheory
open Real
open scoped Classical
open scoped ENNReal
open scoped Pointwise
end V859
end
section
open Finset Real Filter
namespace V859
lemma Ys(zN:N):0<=A2 zN-B0 (zN:R)∧A2 zN-B0 (zN:R)<=1:=by
 have V:A2 zN-B0 (zN:R)=∑p∈(Ioc 0 zN).filter yQ,1/((p:R)*((p:R)-1)):=by
  unfold A2 B0;rw[j0,←uS];apply uH rfl;intro p Y;have X:=(zH.mp Y).2;have W:(2:R)<=p:=mod_cast X.two_le;rw[Il X];field_simp[(by linarith:(p:R)-1≠0),(by linarith:(p:R)≠0)]
  ring
 rw[V];constructor
 · apply uN
   intro p Y;have W:(2:R)<=p:=mod_cast (zH.mp Y).2.two_le;exact one_div_nonneg.mpr (ue (yK _) (by linarith))
 · have U:(∑p∈Ioc 1 zN,1/((p:R)*((p:R)-1)))<=1:=by
    simpa only[yW,one_div_one] using gN (zN:=1) (M:=zN) (by omega)
   apply ur _ U;apply uJ
   · intro p Y
     exact mem_Ioc.mpr ⟨(zH.mp Y).2.one_lt,(mem_Ioc.mp (zH.mp Y).1).2⟩
   · intro p Y _
     have W:(2:R)<=p:=mod_cast (by have:=(mem_Ioc.mp Y).1;omega:2<=p)
     exact one_div_nonneg.mpr (ue (yK _) (by linarith))
def D3:R:=|PrimeMertens.M|+Ao/Z 2+1
lemma Xy:0< D3:=by
 have:=C2;have:0<Z (2:R):=uU (by norm_num)
 unfold D3;positivity
lemma Yu{zN:N}(X:2<=zN):|A2 zN-Z (Z (zN:R))|<=D3:=by
 have Y:(2:R)<=zN:=mod_cast X;have V:=Ys zN;have W:=Hz Y
 have U:Ao/Z (zN:R)<=Ao/Z 2:=ud C2.le (uU (by norm_num))
   (uX (by norm_num) Y)
 apply yE.mpr;have T:=yE.mp W;have S:=yE.mp (z7 |PrimeMertens.M|);unfold D3;constructor<;> linarith
def D6(zN:N):N:=⌈A2 zN/Z 2⌉₊
lemma ML(zN:N):A2 zN<=Z 2*D6 zN:=by
 have h:=y1 (A2 zN/Z 2);have Y:0<Z (2:R):=uU (by norm_num)
 exact (ug Y).mp h |>.trans_eq (uv _ _)
lemma Yq(zN:N):Z 2*D6 zN<A2 zN+Z 2:=by
 have Y:0<Z (2:R):=uU (by norm_num)
 have h:=wn (un (MN zN) Y.le);have X:=mul_lt_mul_of_pos_left h Y;dsimp only[D6]
 calc
  _<Z 2*(A2 zN/Z 2+1):=X
  _=_:=by field_simp
lemma Yp{zN:N}(Y:2<=zN):0< D6 zN:=by
 have X:A2 2=1:=by
  have W:((Ioc 0 2).filter yQ)={2}:=by decide
  simp only[A2,W,sum_singleton];norm_num[An]
 have V:0<A2 zN:=by
  have h:=JS Y;rw[X] at h;linarith
 exact Nat.ceil_pos.mpr (up V (uU (by norm_num)))
lemma MM{zN:N}(Y:2<=zN):|Z 2*D6 zN-Z (Z (zN:R))|<=D3+Z 2:=by
 have X:=yE.mp (Yu Y);have W:=ML zN;have V:=Yq zN;have U:0<Z (2:R):=uU (by norm_num)
 exact yE.mpr ⟨by linarith,by linarith⟩
def AI(v k:N):R:=(2*Z 2*v)^k/((k+1).factorial:R)
lemma Gs(v k:N):0<=AI v k:=by
 unfold AI;have:0<Z (2:R):=uU (by norm_num)
 positivity
lemma MG(v k:N):((k:R)+2)*AI v (k+1)=(2*Z 2*v)*AI v k:=by
 unfold AI;rw[show k+1+1=(k+1)+1 by omega,jJ]
 push_cast;rw[zw];field_simp;ring
lemma XN{v k:N}(Y:10<=v)(V:k<v):AI v k<=(4/5:R)*AI v (k+1):=by
 have U:(10:R)<=v:=mod_cast Y;have T:(k:R)+2<=(v:R)+1:=mod_cast (by omega:k+2<=v+1)
 have S:=log_two_gt_d9;have P:0<2*Z 2*v:=by positivity
 have X:(k:R)+2<=(4/5:R)*(2*Z 2*v):=by nlinarith
 have W:=ub X (Gs v (k+1));rw[MG] at W;nlinarith
lemma XM{v k:N}(Y:10<=v)(V:k<=v):AI v k<=(4/5:R)^(v-k)*AI v v:=by
 suffices h:∀j k:N,k+j=v->AI v k<=(4/5:R)^j*AI v v by
  exact h (v-k) k (by omega)
 intro j;induction j with
 | zero=> intro k h;simp[show k=v by omega]
 | succ j ih=>
  intro k h;have X:=XN Y (by omega:k<v)
  have W:=ih (k+1) (by omega)
  calc
   _<=(4/5:R)*AI v (k+1):=X
   _<=(4/5:R)*((4/5:R)^j*AI v v):=ua W (by norm_num)
   _=_:=by rw[zw];ring
lemma XL(v j:N):AI v (v+j)<=(2*(4/5:R))^j*AI v v:=by
 induction j with
 | zero=> simp
 | succ j ih=>
  have V:=MG v (v+j);have Y:=Gs v (v+j);have U:=log_two_lt_d9;have T:=yK (α:=R) v;have S:=yK (α:=R) j
  have X:2*Z 2*v<=(2*(4/5:R))*((v+j:N)+2):=by
   push_cast;nlinarith
  have P:=ub X Y;have O:0<((v+j:N):R)+2:=by positivity
  have W:AI v (v+(j+1))<=(2*(4/5:R))*AI v (v+j):=by
   rw[show v+(j+1)=v+j+1 by omega]
   nlinarith
  calc
   _<=(2*(4/5:R))*AI v (v+j):=W
   _<=(2*(4/5:R))*((2*(4/5:R))^j*AI v v):=ua ih (by norm_num)
   _=_:=by rw[zw];ring
def D2(v k:N):R:=AI v k*(1+((k:R)-v)^2)/(1+Q (Z 2*((k:R)-v)))
def Di(j:N):R:=(4/5:R)^j*(1+(j:R)^2)
lemma Xf{v k:N}(X:10<=v)(Y:k<=v):D2 v k<=AI v v*Di (v-k):=by
 have W:0<=AI v k*(1+((k:R)-v)^2):=by
  exact ue (Gs v k) (by positivity)
 have V:1<=1+Q (Z 2*((k:R)-v)):=by linarith[u1 (Z 2*((k:R)-v))]
 calc
  _<=AI v k*(1+((k:R)-v)^2):=div_le_self W V
  _<=((4/5:R)^(v-k)*AI v v)*(1+((k:R)-v)^2):=ub (XM X Y) (by positivity)
  _=_:=by unfold Di;rw[wZ Y];ring
lemma Xe(v j:N):D2 v (v+j)<=AI v v*Di j:=by
 have Y:Q (Z 2*(((v+j:N):R)-v))=(2:R)^j:=by
  push_cast;rw[x8,uv,u5,u3 (by norm_num:(0:R)<2)]
 have W:0<(2:R)^j:=by positivity
 unfold D2;rw[Y];apply (ug (by positivity:0<1+(2:R)^j)).mpr
 have X:=ub (XL v j) (by positivity:0<=1+(j:R)^2)
 have V:0<=AI v v*Di j:=by
  unfold Di;exact ue (Gs v v) (by positivity)
 simp only[yZ,x8]
 calc
  _<=((2*(4/5:R))^j*AI v v)*(1+(j:R)^2):=X
  _=(AI v v*Di j)*(2:R)^j:=by
   unfold Di;rw[z5];ring
  _<=_:=by nlinarith
lemma MJ(s:D):(∑j∈s,Di j)<=250:=by
 have Y:=hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=R) 2 (by norm_num:‖(4/5:R)‖<1)
 have X:(∑' j:N,((j+2).choose 2:R)*(4/5:R)^j)=125:=by
  calc
   _=1/(1-(4/5:R))^(2+1):=Y.tsum_eq
   _=125:=by norm_num
 have W (j:N):Di j<=2*(((j+2).choose 2:R)*(4/5:R)^j):=by
  have h:=Nat.descFactorial_eq_factorial_mul_choose (j+2) 2;norm_num[Nat.descFactorial_succ,show j+2-1=j+1 by omega] at h
  have U:((j:R)+2)*((j:R)+1)=2*((j+2).choose 2:R):=by
   rw[uv];exact_mod_cast h
  have V:1+(j:R)^2<=2*((j+2).choose 2:R):=by
   nlinarith[yK (α:=R) j]
  have T:=ua V (by positivity:0<=(4/5:R)^j)
  unfold Di;nlinarith
 calc
  _<=∑j∈s,2*(((j+2).choose 2:R)*(4/5:R)^j):=uI fun j _=>W j
  _=2*∑j∈s,((j+2).choose 2:R)*(4/5:R)^j:=by rw[uQ]
  _<=2*∑' j:N,((j+2).choose 2:R)*(4/5:R)^j:=ua (Y.summable.sum_le_tsum s (fun j _=>by positivity)) (by norm_num)
  _=250:=by rw[X];norm_num
lemma Xg{v:N}(U:10<=v)(s:D):(∑k∈s,D2 v k)<=500*AI v v:=by
 have Y:(∑k∈s.filter (fun k=>k<=v),Di (v-k))<=250:=by
  rw[←xk]
  · exact MJ _
  · intro a X b Y V
    have:=(zH.mp X).2;have:=(zH.mp Y).2;omega
 have X:(∑k∈s.filter (fun k=>¬k<=v),Di (k-v))<=250:=by
  rw[←xk]
  · exact MJ _
  · intro a X b Y V
    dsimp only at V;have:=(zH.mp X).2;have:=(zH.mp Y).2;omega
 have S:(∑k∈s.filter (fun k=>k<=v),D2 v k)<=AI v v*250:=by
  calc
   _<=∑k∈s.filter (fun k=>k<=v),AI v v*Di (v-k):=uI fun k W=>Xf U (zH.mp W).2
   _=_:=by rw[←uQ]
   _<=_:=ua Y (Gs v v)
 have P:(∑k∈s.filter (fun k=>¬k<=v),D2 v k)<=AI v v*250:=by
  calc
   _<=∑k∈s.filter (fun k=>¬k<=v),AI v v*Di (k-v):=by
    apply uI;intro k W;have T:v<=k:=by have:=(zH.mp W).2;omega
    simpa only[jY T] using Xe v (k-v)
   _=_:=by rw[←uQ]
   _<=_:=ua X (Gs v v)
 have O:=yj s (fun k=>k<=v) (D2 v);linarith
open MeasureTheory
open scoped ENNReal
open scoped Topology
def Ds:R:=Z 2+1+Z (Z 2)
def AK:R:=Ds/Z 2
lemma Xh:0< Ds:=by
 have X:0<Z (2:R):=uU (by norm_num)
 have Y:(1/2:R)<Z 2:=by linarith[log_two_gt_d9]
 have h:=log_lt_log (by norm_num:(0:R)<1/2) Y
 rw[uY (by norm_num:(1:R)≠0) (by norm_num:(2:R)≠0),log_one] at h
 unfold Ds;linarith
lemma Gw:0<AK:=up Xh (uU (by norm_num))
lemma MV:AK=1+(1+Z (Z 2))/Z 2:=by
 unfold AK Ds;field_simp;ring
lemma XO{v:N}(Y:0<v):Z (AI v v)<=Ds*v-(3/2:R)*Z (v:R):=by
 have X:(0:R)<v:=mod_cast Y;have W:0<Z (2:R):=uU (by norm_num)
 have V:(0:R)<v.factorial:=by positivity
 have U:(0:R)<(v+1).factorial:=by positivity
 have P:=Stirling.le_log_factorial_stirling Y.ne';have O:0<=Z (2*π):=uV (by linarith[pi_gt_three])
 have M:Z (v:R)<=Z ((v:R)+1):=uX X (by linarith)
 have T:Z (((v+1).factorial:R))=Z ((v:R)+1)+Z (v.factorial:R):=by
  rw[jJ,yY,yZ,yW,uW (by positivity) V.ne']
 have S:Z (AI v v)=(v:R)*(Z 2+Z (Z 2)+Z (v:R)) -Z (((v+1).factorial:R)):=by
  unfold AI;rw[uY (by positivity) U.ne',uZ,uW (by positivity:2*Z (2:R)≠0) X.ne',uW (by norm_num:(2:R)≠0) W.ne']
 rw[S,T];unfold Ds;linarith
lemma XQ{v:N}(Y:0<v):AI v v<=Q (Ds*v)/(v:R)^(3/2:R):=by
 have X:(0:R)<v:=mod_cast Y
 have W:0<AI v v:=by
  unfold AI;have:0<Z (2:R):=uU (by norm_num)
  positivity
 calc
  _=Q (Z (AI v v)):=(u3 W).symm
  _<=Q (Ds*v-(3/2:R)*Z (v:R)):=yk.mpr (XO Y)
  _=_:=by rw[exp_sub,xt X];congr 2;ring
lemma XP{v:N}(X:0<v):(v:R)^(1/4:R)*AI v v<=Q (Ds*v)/(v:R)^(5/4:R):=by
 have Y:(0:R)<v:=mod_cast X
 calc
  _<=(v:R)^(1/4:R)*(Q (Ds*v)/(v:R)^(3/2:R)):=ua (XQ X) (by positivity)
  _=_:=by
   rw[xt Y,xt Y,xt Y];rw[←ut,←u4,←exp_sub,←exp_sub];congr 1;ring
def Hi:R:=Q (AK*(D3+Z 2))*(2*Z 2)^(5/4:R)
lemma YT:0<Hi:=by
 unfold Hi;have:0<Z (2:R):=uU (by norm_num)
 positivity
lemma Yo{zN:N}(Y:2<=zN)(M:2*(D3+Z 2)<=Z (Z (zN:R))):(D6 zN:R)^(1/4:R)*AI (D6 zN) (D6 zN)<=Hi*(Z (zN:R))^AK/(Z (Z (zN:R)))^(5/4:R):=by
 let v:=D6 zN;let C:=D3+Z 2;have W:0<Z (2:R):=uU (by norm_num)
 have L:0<C:=add_pos Xy W;have V:0<Z (Z (zN:R)):=by linarith
 have U:0<Z (zN:R):=uU (by exact_mod_cast (by omega:1<zN))
 have X:=Yp Y;have K:(0:R)<v:=mod_cast X;have T:=yE.mp (MM Y)
 have S:Z (Z (zN:R))/(2*Z 2)<=(v:R):=by
  apply (ug (by positivity:0<2*Z (2:R))).mpr
  change Z (Z (zN:R))<=(v:R)*(2*Z 2);dsimp only[v];linarith
 have P:Q (Ds*(v:R))<=Q (AK*C)*(Z (zN:R))^AK:=by
  rw[xt U,←u4];apply yk.mpr;have J:=ua T.2 Gw.le
  have H:AK*(Z 2*(v:R))=Ds*v:=by
   unfold AK;field_simp
  dsimp only[v,C] at*
  nlinarith
 have O:=xE (by positivity:0<=Z (Z (zN:R))/(2*Z 2)) S
  (by norm_num:(0:R)<=5/4)
 calc
  _<=Q (Ds*v)/(v:R)^(5/4:R):=XP X
  _<=(Q (AK*C)*(Z (zN:R))^AK)/(Z (Z (zN:R))/(2*Z 2))^(5/4:R):=xX (by positivity) P (by positivity) O
  _=_:=by
   rw[div_rpow V.le (by positivity)]
   unfold Hi;dsimp only[C];rw[div_div_eq_mul_div];ring
def Ac(s:N):N:=2^s
def AP(s:N):N:=2*s+4
def AO(s:N):N:=Ac s-AP s
def AF(s:N):N:=2^(4*Ac s)
def o(s:N):N:=Ac s*AF s
def Bx(s:N):N:=10*Ac s
lemma B6(s:N):0<Ac s:=by
 unfold Ac;positivity
lemma Gi(s:N):0<AF s:=by
 unfold AF;positivity
lemma AH(s:N):0< o s:=Nat.mul_pos (B6 s) (Gi s)
lemma Jr(s:N):Ac s<=o s:=by
 unfold o;simpa only[Nat.mul_one] using wP (Ac s) (Gi s)
lemma El:zg Ac zc zc:=yh (by norm_num:(1:N)<2)
lemma B7:zg o zc zc:=x2 Jr El
lemma Js:zg (fun s=>(Ac s:R)) zc zc:=(uE (R:=R)).comp El
lemma Cv:zg (fun s=>(o s:R)) zc zc:=(uE (R:=R)).comp B7
lemma Ju:zg (fun s=>(AP s:R)/Ac s) zc (𝓝 0):=by
 have Y:zg (fun s:N=>(s:R)/(2:R)^s) zc (𝓝 0):=by
  simpa only[pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num:(1:R)<2)
 have X:=Js.const_div_atTop (4:R)
 convert (Y.const_mul 2).add X using 1<;>
  simp only[AP,Ac,yZ,yY,yT,wF,add_div,ut,zl,zT]
lemma Em:∀ᶠ s:N in zc,0<AO s∧AO s+AP s=Ac s:=by
 filter_upwards[Ju.eventually_lt_const (by norm_num:(0:R)<1)] with s X
 have W:(0:R)<Ac s:=mod_cast B6 s
 have Y:AP s<Ac s:=by
  exact_mod_cast (div_lt_one W).mp X
 exact⟨Nat.sub_pos_of_lt Y,jQ Y.le⟩
lemma S2:zg (fun s=>(AO s:R)/Ac s) zc (𝓝 1):=by
 have Y:=(tendsto_const_nhds:zg (fun _:N=>(1:R)) zc (𝓝 1)).sub Ju;simp only[z6] at Y;apply Y.congr';filter_upwards[Em] with s X
 have W:(AO s:R)+AP s=Ac s:=by
  exact_mod_cast X.2
 have V:(Ac s:R)≠0:=mod_cast (B6 s).ne';field_simp;linarith
lemma LR:zg (fun s=>(Ac s:R)/AF s) zc (𝓝 0):=by
 have h:=(tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num:(1:R)<16)).comp
  El
 simpa only[y4,pow_one,AF,wF,yT,pow_mul,show (2:R)^4=16 by norm_num] using h
lemma H9:zg (fun s=>(Ac s:R)^2/o s) zc (𝓝 0):=by
 apply LR.congr'
 exact yX fun s=>by
  have Y:(Ac s:R)≠0:=mod_cast (B6 s).ne';simp only[o,yY];field_simp
lemma SY:∀ᶠ s:N in zc,Bx s<=CS (o s):=by
 filter_upwards[LR.eventually_lt_const (by norm_num:(0:R)<1/100)] with s Y
 have X:(0:R)<AF s:=mod_cast Gi s;have W:(0:R)<Ac s:=mod_cast B6 s;have T:=(ui X).mp Y
 have V:(Bx s:R)^2<=o s:=by
  simp only[Bx,o,yY,yT];nlinarith[uq W (show 0<(AF s:R)-100*Ac s by linarith)]
 have U:(Bx s:R)<=zr (o s:R):=(le_sqrt (by positivity) (by positivity)).mpr V
 exact_mod_cast U.trans (I0 (o s)).1
lemma Tf(s:N):Aj (o s)/Aq (o s)<=(2:R)^Bx s:=by
 have V:1<=Ac s:=B6 s;have Y:Ac s<=2^Ac s:=(Ac s).lt_two_pow_self.le
 have X:10<=2^(5*Ac s):=by
  calc
   10<=2^(5:N):=by norm_num
   _<=_:=wY (by norm_num) (by omega)
 have W:10*o s<=2^Bx s:=by
  calc
   _<=2^(5*Ac s)*(2^Ac s*2^(4*Ac s)):=by
    unfold o AF;exact Nat.mul_le_mul X (wl _ Y)
   _=_:=by
    rw[←zJ,←zJ];congr 1;unfold Bx;omega
 exact (HQ (o s)).trans (by exact_mod_cast W)
lemma Td:zg (fun s=>(AO s:R)/(2:R)^AP s) zc (𝓝 0):=by
 have Y:=(yi (by norm_num:(0:R)<=1/2) (by norm_num:(1:R)/2<1)).const_mul (1/16:R)
 apply xA (fun s=>by positivity) (fun s=>?_) (by simpa only[zl] using Y)
 have X:(AO s:R)<=Ac s:=by
  exact_mod_cast w3 (Ac s) (AP s)
 calc
  _<=(Ac s:R)/(2:R)^AP s:=uc X (by positivity)
  _=(1/16:R)*(1/2:R)^s:=by
   simp only[Ac,AP,wF,yT,zJ,pow_mul,div_pow,z9];rw[show (2:R)^2=2*2 by norm_num,z5]
   field_simp;ring
lemma Tc(l:R):zg (fun s=>(Q l+(AO s:R)/(2:R)^AP s)/(1-((2:R)^Ac s)⁻¹)) zc (𝓝 (Q l)):=by
 have X:=(yi (by norm_num:(0:R)<=1/2) (by norm_num:(1:R)/2<1)).comp El
 have W:zg (fun s=>((2:R)^Ac s)⁻¹) zc (𝓝 0):=by
  simpa only[y4,div_pow,z9,zK,inv_pow] using X
 simpa only[zO,z6,div_one] using! (tendsto_const_nhds.add Td).div (tendsto_const_nhds.sub W) (by norm_num:(1:R)-0≠0)
def H6(s:N):R:=(min (AF s) (Bx s/(AO s+AP s)+1):N)*(Bx s:R)*(Bx s+1:N)*Z 2
def Jt(l I:R)(s:N):R:=Ge (Aj (o s)) (Aq (o s)) l I (AO s) (AP s) (AF s) (Bx s)
lemma SX{s:N}(X:AO s+AP s=Ac s):H6 s<=1210*(Ac s:R)^2*Z 2:=by
 have Y:0<Ac s:=B6 s;have P:(1:R)<=Ac s:=mod_cast Y
 have W:Bx s/(AO s+AP s)+1=11:=by
  rw[X,Bx,Nat.mul_div_left _ Y]
 have V:((min (AF s) (Bx s/(AO s+AP s)+1):N):R)<=11:=by
  rw[W];exact_mod_cast xI (AF s) 11
 have U:(Bx s+1:N)<=(11:R)*Ac s:=by
  simp only[Bx,yZ,yY,yT,yW];linarith
 have T:=us (ub V (yK (Bx s))) U (yK (Bx s+1)) (by positivity:0<=11*(Bx s:R))
 have S:=ub T (uV (by norm_num:(1:R)<=2))
 convert S using 1<;> first | rfl | (simp only[Bx,yY,yT];ring)
lemma SW:zg (fun s=>H6 s/o s) zc (𝓝 0):=by
 have Y:=H9.const_mul (1210*Z 2);simp only[zl] at Y
 apply squeeze_zero' (yX fun s=>by
  unfold H6;positivity [uV (by norm_num:(1:R)<=2)]) _ Y
 filter_upwards[Em] with s X
 convert uc (SX X.2) (yK (o s)) using 1<;> first | rfl | ring
lemma SZ:zg (fun s=>((Bx s+1:N):R)^2/o s) zc (𝓝 0):=by
 have Y:=H9.const_mul 121;simp only[zl] at Y;apply xA (fun s=>by positivity) (fun s=>?_) Y
 have W:(1:R)<=Ac s:=mod_cast B6 s
 have V:((Bx s+1:N):R)<=11*Ac s:=by
  simp only[Bx,yZ,yY,yT,yW];linarith
 have X:((Bx s+1:N):R)^2<=121*(Ac s:R)^2:=by
  nlinarith[uk (((Bx s+1:N):R)-11*Ac s)]
 convert uc X (yK (o s)) using 1<;> first | rfl | ring
lemma Te:zg (fun s=>Z (AO s:R)/Ac s) zc (𝓝 0):=by
 have X:=isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Js;apply squeeze_zero' _ _ X
 · filter_upwards[Em] with s Y
   exact un (uV (by exact_mod_cast Y.1)) (yK _)
 · filter_upwards[Em] with s Y
   have W:(0:R)<AO s:=mod_cast Y.1
   have V:(AO s:R)<=Ac s:=by
    exact_mod_cast (show AO s<=Ac s from
     w3 (Ac s) (AP s))
   simpa only[y4,id_eq] using! uc (uX W V) (yK (Ac s))
lemma Tg:zg (fun s=>(4*(AO s:R)*AC (Aq (o s)))/o s) zc (𝓝 0):=by
 have Y:=(Ln.comp B7).const_mul 4;simp only[zl,y4] at Y
 have X (s:N):0<=AC (Aq (o s)):=by
  have U:=BK (o s);have T:0<Z (2:R):=uU (by norm_num)
  unfold AC;positivity [BZ]
 apply xA (fun s=>by positivity [X s]) (fun s=>?_) Y
 have W:(AO s:R)<=o s:=by
  exact_mod_cast (w3 (Ac s) (AP s)).trans (Jr s)
 have V:(0:R)< o s:=mod_cast AH s;apply (ug V).mpr;nlinarith[ub W (X s)]
lemma SV(l I:R):zg (fun s=>Jt l I s/o s) zc (𝓝 (AE I)):=by
 have V:zg (fun s=>((AF s:R)*AO s*AE I)/o s) zc (𝓝 (AE I)):=by
  have h:=S2.mul_const (AE I);simp only[zu] at h;apply h.congr'
  exact yX fun s=>by
   have W:(AF s:R)≠0:=mod_cast (Gi s).ne';simp only[o,yY];field_simp
 have U:zg (fun s=>((AF s:R)*AP s*Gj l I)/o s) zc (𝓝 0):=by
  have h:=Ju.mul_const (Gj l I);simp only[xg] at h;apply h.congr'
  exact yX fun s=>by
   have W:(AF s:R)≠0:=mod_cast (Gi s).ne';simp only[o,yY];field_simp
 have T:zg (fun s=>((AF s:R)*(3+Z 2+2*Z (AO s:R)))/o s) zc (𝓝 0):=by
  have h:=(Js.const_div_atTop (3+Z 2)).add (Te.const_mul 2);simp only[zl,zO] at h;apply h.congr'
  exact yX fun s=>by
   have W:(AF s:R)≠0:=mod_cast (Gi s).ne';have K:(Ac s:R)≠0:=mod_cast (B6 s).ne';simp only[o,yY];field_simp
 have S:zg (fun s=>(((Bx s+1:N):R)^2*Z 2)/o s) zc (𝓝 0):=by
  simpa only[xg,xo] using SZ.mul_const (Z 2)
 have P:=Cv.const_div_atTop (2:R);have O:=HP.comp B7;have M:=(O.const_div_atTop (8*I*Ad)).div_atTop Cv;have L:=((((((V.add U).add T).add SW).add S).add P).add M).add Tg;simpa only[Jt,Ge,H6,add_div,zO,y4] using! L
lemma Tb{l I W:R}(V:0<l)(U:l<=Z 2)(T:1<=I)(S:I<=2)(P:0<W):∀ᶠ s:N in zc,Q (-(AE I+W)*(o s:R))<=E8 (Aj (o s)) (Aq (o s)) l I (AO s) (AP s) (AF s):=by
 have O:=B7.eventually (RE V U T S);filter_upwards[O,Em,SY,(SV l I).eventually_lt_const (lt_add_of_pos_right _ P)] with s M L K J
 have H:(0:R)< o s:=mod_cast AH s;have G:=(ui H).mp J
 calc
  _<=Q (-Jt l I s):=yk.mpr (by nlinarith)
  _<=_:=M _ _ _ _ _ zo L.1 ((w3 (Ac s) (AP s)).trans (Jr s)) K (Tf s)
end V859
end
section
namespace V859
open Finset Real MeasureTheory
open scoped Classical
open Filter
open scoped Topology
def A9:R:=2-AK
lemma Xz:A9=1-(1+Z (Z 2))/Z 2:=by
 unfold A9;rw[MV];ring
lemma eA{P:D}(W:∀p∈P,p.Prime)(I:R):Ab P I P=∏p∈P,Ar I p:=by
 have V:Ak P P=∏p∈P,1/(p:R):=by
  unfold Ak;apply uK rfl;intro p X;simp only[X,if_true]
 calc
  _=∏p∈P,((1/(p:R))*I)/(1+(I-1)/(p:R)):=by
   simp only[xe,zX,xu,Ab,V,AJ]
  _=_:=by
   apply uK rfl;intro p X;have U:(p:R)≠0:=mod_cast (W p X).ne_zero;unfold Ar;field_simp;ring
lemma fu{P S:D}(X:∀p∈P,p.Prime)(W:S⊆P){I:R}(V:0< I):(∑T∈P.powerset.filter (fun T=>S⊆T),Ab P I T)=∏p∈S,Ar I p:=by
 have h:=HC X W V (fun U=>U=S)
 have O:P.powerset.filter (fun T=>S⊆T)=P.powerset.filter (fun T=>T∩S=S):=by
  ext T;simp only[zH,yB]
 rw[O,h];simp only[filter_eq',mem_powerset_self,if_true,sum_singleton];exact eA (fun p M=>X p (W M)) I
lemma Mu{α ι:Type*}(S:ze α)(ii9:ze ι)(w:α->R)(Y:∀x∈S,0<=w x)(E:ι->α->Prop)[DecidableRel E]:(∑x∈S.filter (fun x=>∃i∈ii9,E i x),w x)<=∑i∈ii9,∑x∈S.filter (E i),w x:=by
 simpa only[uR,zI,zk,zl] using Gp S ii9 w Y E
def DT(P:D)(Bad:D->N->Prop)(T:D):Prop:=∃S∈P.powerset,∃p∈P,p∉S∧Bad S p∧insert p S⊆T
lemma fc{P:D}(X:∀p∈P,p.Prime){I:R}(W:0< I)(Bad:D->N->Prop)[DecidableRel Bad]:(∑T∈P.powerset.filter (DT P Bad),Ab P I T)<=∑S∈P.powerset,(∏q∈S,Ar I q)*∑p∈P.filter (fun p=>p∉S∧Bad S p),Ar I p:=by
 have V:P.powerset.filter (DT P Bad)=P.powerset.filter (fun T=>∃S∈P.powerset,∃p∈P.filter (fun p=>p∉S∧Bad S p),insert p S⊆T):=by
  ext T;simp only[zH,DT];aesop
 rw[V];apply (Mu P.powerset P.powerset (Ab P I) (fun T _=>(A8 X W T).le) (fun S T=>∃p∈P.filter (fun p=>p∉S∧Bad S p),insert p S⊆T)).trans;apply uI;intro S U;apply (Mu P.powerset (P.filter (fun p=>p∉S∧Bad S p)) (Ab P I) (fun T _=>(A8 X W T).le) (fun p T=>insert p S⊆T)).trans;apply le_of_eq;rw[uQ];apply uH rfl;intro p O;obtain⟨M,L,_⟩:=zH.mp O;rw[fu X (insert_subset M (ym.mp U)) W,xd L];ring
lemma fs{P:D}(X:∀p∈P,p.Prime){I:R}(W:0< I):(∑S∈P.powerset,∏p∈S,Ar I p)<=Q (∑p∈P,Ar I p):=by
 rw[←prod_one_add,exp_sum];apply uL
 · intro p V
   linarith[(GN (X p V) W).1]
 · intro p _
   linarith[xz (Ar I p)]
lemma fd{P:D}(W:∀p∈P,p.Prime){I:R}(V:0< I)(Bad:D->N->Prop)[DecidableRel Bad]{X:R}(O:0<=X)(M:∀S∈P.powerset,(∑p∈P.filter (fun p=>p∉S∧Bad S p),Ar I p)<=X):(∑T∈P.powerset.filter (DT P Bad),Ab P I T)<=Q (∑p∈P,Ar I p)*X:=by
 apply (fc W V Bad).trans
 calc
  _<=∑S∈P.powerset,(∏q∈S,Ar I q)*X:=by
   apply uI;intro S U
   exact ua (M S U) (uM (fun q L=>
    (GN (W q (ym.mp U L)) V).1.le))
  _=(∑S∈P.powerset,∏q∈S,Ar I q)*X:=(sum_mul _ _ _).symm
  _<=_:=ub (fs W V) O
lemma ew{p:N}(W:p.Prime){I:R}(T:1<=I)(V:I<=2):Ar I p<=2/(p:R):=by
 have X:(0:R)<p:=mod_cast W.pos;have U:0<=I:=by linarith
 unfold Ar
 exact (ud U X (by linarith)).trans
  (uc V X.le)
lemma eu{p:N}(X:p.Prime){I v:R}(W:1<=I)(V:I<=2)(U:v<=Z (p:R)):Ar I p<=2*Q (-v):=by
 have T:(0:R)<p:=mod_cast X.pos;have S:Q v<=p:=(xw T).mp U
 have P:1/(p:R)<=Q (-v):=by
  rw[zM,←zK];exact uf (u1 _) S
 exact (ew X W V).trans (by
  simpa only[z2] using ua P (by norm_num:(0:R)<=2))
lemma ev{p:N}(X:p.Prime){I:R}(V:0< I):Ar I p<=Am I p:=by
 have U:(1:R)<p:=mod_cast X.one_lt;have T:0<(p:R)-1:=by linarith
 have S:0<(p:R)+I-1:=by linarith
 have W:Ar I p=1-(1+I/((p:R)-1))⁻¹:=by
  unfold Ar;field_simp;ring
 rw[W];exact one_sub_inv_le_log_of_pos (by positivity)
lemma bj{S:D}(X:∀p∈S,p.Prime){H k:N}(W:0<H)(U:S.card<=k){V:R}(T:0<=V)(P:∀p∈S,Z (p:R)<=V):Z ((2*H*∏p∈S,(1+p):N):R)<=Z ((2*H:N):R)+2*k*V:=by
 have O:(0:R)<(2*H:N):=mod_cast (Nat.mul_pos (by norm_num:0<2) W)
 have M:(0:R)<(∏p∈S,(1+p):N):=by positivity
 rw[yY,uW O.ne' M.ne',wm,log_prod (fun p _=>by positivity)]
 apply uj zo
 calc
  _<=∑_p∈S,2*V:=by
   apply uI;intro p Y;have J:(2:R)<=p:=mod_cast (X p Y).two_le
   have L:Z (((1+p:N):R))<=2*Z (p:R):=by
    have h:=uX (by positivity:(0:R)<((1+p:N):R))
     (show ((1+p:N):R)<=(p:R)^2 by push_cast;nlinarith)
    simpa only[uZ,yT] using h
   exact L.trans (ua (P p Y) (by norm_num))
  _<=_:=by
   simp only[zL,uy];have K:(S.card:R)<=k:=mod_cast U;nlinarith[ub K T]
def DU(A B:R)(k H:N)(S:D)(p:N):Prop:=S.card<=k∧AT (Av S) H∧¬AT (Av (insert p S)) H∧A+B*(2:R)^S.card<=Z (p:R)
lemma fS{P S:D}(M:∀p∈P,p.Prime)(K:S⊆P){A B V I:R}{k H:N}(z:0<A)(e:0<B)(y:0<=V)(x:1<=I)(w:I<=2)(u:0<H)(t:Z ((4*H+1:N):R)<=B)(s:∀p∈P,Z (p:R)<=V):(∑p∈P.filter (fun p=>p∉S∧DU A B k H S p),Ar I p)<=(2/A)*Q (-A)*(Z ((2*H:N):R)+2*k*V):=by
 have r:0< I:=by linarith
 let L:R:=Z ((2*H:N):R)+2*k*V
 have q:0<=L:=by
  exact xc (uV (by exact_mod_cast (show 1<=2*H by omega))) (by positivity)
 by_cases U:S.card<=k∧AT (Av S) H
 · let v:R:=A+B*(2:R)^S.card
   let d9:D:=ER (Av S) H;let T:N:=2*H*∏p∈S,(1+p);let W:R:=(2:R)^S.card*Z ((4*H+1:N):R);have J:0<v:=by dsimp[v];positivity
   have o9:A<=v:=by exact xr (by positivity)
   have O (p:N) (Y:p∈P.filter (fun p:N=>v<=Z (p:R))):p.Prime:=M p (zH.mp Y).1;have G (p:N) (Y:p∈P.filter (fun p:N=>v<=Z (p:R))):v<=Z (p:R):=(zH.mp Y).2
   have n:=WR (P.filter (fun p:N=>v<=Z (p:R))) d9 (Ar I) (fun p=>p∉S∧¬AT (Av (insert p S)) H) J (show 0<=2*Q (-v) by positivity) O G
    (fun p Y=>(GN (O p Y) r).1.le)
    (fun p Y=>eu (O p Y) x w (G p Y))
    (fun _ m=>cl S H m)
    (fun p Y F=>bR S U.2 F.1 (O p Y).ne_zero F.2)
   have ll9:(d9.card:R)<=Q W:=by
    calc
     _<=(((4*H+1)^(2^S.card):N):R):=by
      exact_mod_cast cm S H
     _=_:=by
      dsimp[W];rw[show (2:R)^S.card=((2^S.card:N):R) by norm_cast,u5,u3 (by positivity)]
      norm_cast
   have j:Z (T:R)<=L:=bj (fun p Y=>M p (K Y)) u U.1 y (fun p Y=>s p (K Y))
   have i:Z (T:R)<=(L/A)*v:=by
    apply j.trans
    calc
     L=(L/A)*A:=by field_simp
     _<=_:=ua o9 (un q z.le)
   have h:W-v<=-A:=by
    dsimp[W,v];nlinarith[ub t (by positivity:0<=(2:R)^S.card)]
   have E:=fe d9 J (by norm_num:(0:R)<1)
    (by norm_num:(0:R)<=2) ll9 i h
   have g:P.filter (fun p=>p∉S∧DU A B k H S p)=(P.filter (fun p:N=>v<=Z (p:R))).filter (fun p=>p∉S∧¬AT (Av (insert p S)) H):=by
    ext p;simp only[zH,DU,U.1,U.2,xj,v];aesop
   rw[g];apply n.trans;dsimp[L] at E;convert E using 1<;> first | rfl | ring
 · have f:(∑p∈P.filter (fun p=>p∉S∧DU A B k H S p),Ar I p)=0:=by
    apply sum_eq_zero;intro p Y;exact y3 (U ⟨(zH.mp Y).2.2.1,(zH.mp Y).2.2.2.1⟩)
   rw[f];change 0<=(2/A)*Q (-A)*L;positivity
lemma fR{P:D}(X:∀p∈P,p.Prime){A B V I:R}{k H:N}(W:0<A)(U:0<B)(O:0<=V)(M:1<=I)(L:I<=2)(K:0<H)(J:Z ((4*H+1:N):R)<=B)(G:∀p∈P,Z (p:R)<=V):(∑T∈P.powerset.filter (DT P (DU A B k H)),Ab P I T)<=Q (∑p∈P,Ar I p)*((2/A)*Q (-A)*(Z ((2*H:N):R)+2*k*V)):=by
 apply fd X (by linarith) _
 · have E:0<=Z ((2*H:N):R):=uV (by exact_mod_cast (show 1<=2*H by omega))
   positivity
 · intro S F
   exact fS X (ym.mp F) W U O M L K J G
def AM(k:N):N:=⌈Q ((k:R)^2)⌉₊
lemma G5(k:N):0<AM k:=by
 have h:(0:R)<AM k:=(u1 _).trans_le (y1 _);exact_mod_cast h
lemma LP(k:N):Z ((4*AM k+1:N):R)<=(k:R)^2+8:=by
 have V:(1:R)<=Q ((k:R)^2):=one_le_exp (uk _)
 have U:(AM k:R)<=2*Q ((k:R)^2):=by
  have X:=wn (u1 ((k:R)^2)).le;change (AM k:R)<Q ((k:R)^2)+1 at X;linarith
 have W:((4*AM k+1:N):R)<=9*Q ((k:R)^2):=by
  push_cast;linarith
 have h:=uX (by positivity:(0:R)<((4*AM k+1:N):R)) W
 rw[uW (by norm_num) (exp_ne_zero _),zU] at h
 have T:Z (9:R)<=8:=by
  have Y:=uT (by norm_num:(0:R)<9)
  norm_num at Y;exact Y
 linarith
lemma SR(k:N):Z ((2*AM k:N):R)<=(k:R)^2+2:=by
 have Y:=(GA (uk (k:R))).2;have X:(0:R)<AM k:=mod_cast G5 k
 have W:Z (2:R)<=1:=by
  have h:=uT (by norm_num:(0:R)<2)
  norm_num at h;exact h
 rw[yY,yT,uW (by norm_num) X.ne']
 change Z (AM k:R)<=(k:R)^2+Z 2 at Y;linarith
lemma SS{k:N}(Y:50<=k):Z ((4*AM k+1:N):R)<=Aq k:=by
 have X:(50:R)<=k:=mod_cast Y;apply (LP k).trans;unfold Aq;nlinarith[uk ((k:R)-50)]
def G6(I:R)(k:N):R:=Q (I*k*Z 2+2*I*Ad/(Aj k+Aq k))*((2/Aj k)*Q (-Aj k)*(Z ((2*AM k:N):R)+2*k*(Aj k+Aq k*(2:R)^k)))
lemma SU{k:N}(X:0<k){I:R}(_hlam:1<=I)(U:I<=2):G6 I k<=Q (Z 936+4*Ad+4*(k:R)-10*(k:R)^3):=by
 have T:(1:R)<=k:=mod_cast X;have W:(0:R)<k:=mod_cast X;have V:(1:R)<=2^k:=uo (by norm_num)
 have S:(k:R)^2<=(k:R)^3:=by nlinarith[ue (uk (k:R)) (yD.mpr T)]
 have P:(k:R)^2<=(k:R)^4:=by nlinarith[uk ((k:R)^2-1)]
 have O:0<Aj k:=by unfold Aj;positivity
 have M:2<=Aj k:=by unfold Aj;nlinarith
 have w:=BK k;have L:0<Z (2:R):=uU (by norm_num)
 have K:Z (2:R)<=1:=by
  have h:=uT (by norm_num:(0:R)<2)
  norm_num at h;exact h
 have v:=BZ
 have J:Aq k<=8*(k:R)^2:=by
  unfold Aq;nlinarith
 have H:Aj k+Aq k*(2:R)^k<=18*(k:R)^3*(2:R)^k:=by
  have G:=ua V (show 0<=10*(k:R)^3 by positivity)
  have F:=ub J (by positivity:0<=(2:R)^k)
  have E:=ub S (by positivity:0<=8*(2:R)^k)
  unfold Aj;nlinarith
 have d9:Z ((2*AM k:N):R)+2*k*(Aj k+Aq k*(2:R)^k)<=39*(k:R)^4*(2:R)^k:=by
  have G:=ua H (by positivity:0<=2*(k:R))
  have F:=ua V (uk (k:R));have E:=ub P (by positivity:0<=(2:R)^k)
  nlinarith[SR k]
 have B:I*k*Z 2+2*I*Ad/(Aj k+Aq k)<=2*(k:R)+4*Ad:=by
  have u:=us (ub U W.le) K L.le (by positivity:0<=2*(k:R))
  have t:2*I*Ad<=4*Ad:=by nlinarith
  have A:1<=Aj k+Aq k:=by linarith
  have s:2*I*Ad/(Aj k+Aq k)<=4*Ad:=by
   apply (ug (by positivity)).mpr
   nlinarith[ua A (show 0<=4*Ad by positivity)]
  nlinarith
 have r:(k:R)^4<=24*Q (k:R):=by
  have h:=pow_div_factorial_le_exp (k:R) W.le 4;norm_num at h;linarith
 have q:(2:R)^k<=Q (k:R):=by
  calc
   _=Q ((k:R)*Z 2):=by rw[u5,u3 (by norm_num)]
   _<=_:=yk.mpr (by nlinarith)
 have z:Z ((2*AM k:N):R)+2*k*(Aj k+Aq k*(2:R)^k)<=936*Q (2*(k:R)):=by
  apply d9.trans
  calc
   _<=39*(24*Q (k:R))*Q (k:R):=by gcongr
   _=_:=by rw[show (2:R)*k=(k:R)+k by ring,u4];ring
 have y:0<=Z ((2*AM k:N):R)+2*k*(Aj k+Aq k*(2:R)^k):=by
  exact xc (xG _) (by positivity)
 have x:2/Aj k<=1:=(uD O).mpr M;unfold G6
 calc
  _<=Q (2*(k:R)+4*Ad)*(1*Q (-Aj k)*(936*Q (2*(k:R)))):=by
   apply us (yk.mpr B) (us (ub x (u1 _).le) z y (by positivity))
    (by positivity) (u1 _).le
  _=_:=by
   rw[show Z (936:R)+4*Ad+4*(k:R)-10*(k:R)^3=(2*(k:R)+4*Ad)+(-Aj k)+(Z 936+2*(k:R)) by unfold Aj;ring]
   simp only[u4,u3 (by norm_num:(0:R)<936)]
   ring
lemma ST{I:R}(V:1<=I)(U:I<=2)(c:R):∀ᶠ k:N in zc,G6 I k<=Q (-c*(k:R)):=by
 have T:zg (fun k:N=>(k:R)) zc zc:=uE;filter_upwards[(xQ (Z (936:R)+4*Ad)).eventually_lt_const (by norm_num:(0:R)<1),T.eventually_ge_atTop (c+5),u9 0] with k S O X
 have M:(1:R)<=k:=mod_cast X;have W:(0:R)<k:=mod_cast X
 have L:Z (936:R)+4*Ad<=k:=by
  simpa only[zu] using ((ui W).mp S).le
 have K:(k:R)<=(k:R)^2:=by nlinarith
 have P:c+5<=10*(k:R)^2:=by nlinarith[uk (k:R)]
 have J:=ub P W.le;exact (SU X V U).trans (yk.mpr (by nlinarith))
lemma jc{k:N}(O:50<=k){I:R}(V:1<=I)(U:I<=2):(∑T∈(Ap (Aj k) (Aq k) k).powerset.filter (DT (Ap (Aj k) (Aq k) k) (DU (Aj k) (Aq k) k (AM k))),Ab (Ap (Aj k) (Aq k) k) I T)<=G6 I k:=by
 have M:0<k:=by omega
 have H:(0:R)<k:=mod_cast M;have S:0<Aj k:=by unfold Aj;positivity
 have W:=BK k
 have P (p:N) (X:p∈Ap (Aj k) (Aq k) k):p.Prime:=by
  rw[B1 W] at X;exact (As.mp X).1
 have L (p:N) (X:p∈Ap (Aj k) (Aq k) k):Z (p:R)<=Aj k+Aq k*(2:R)^k:=by
  rw[B1 W] at X;exact (As.mp X).2.2
 have K:(∑p∈Ap (Aj k) (Aq k) k,Ar I p)<=I*k*Z 2+2*I*Ad/(Aj k+Aq k):=by
  apply (uI (fun p X=>ev (P p X) (by linarith))).trans
  exact OH S.le W (Lm k) V U k
 have J:=fR (k:=k) P S W (by positivity)
  V U (G5 k) (SS O) L
 apply J.trans;unfold G6;exact ub (yk.mpr K) (by positivity [xG (2*AM k)])
lemma jb{I:R}(X:1<=I)(W:I<=2)(c:R):∀ᶠ k:N in zc,(∑T∈(Ap (Aj k) (Aq k) k).powerset.filter (DT (Ap (Aj k) (Aq k) k) (DU (Aj k) (Aq k) k (AM k))),Ab (Ap (Aj k) (Aq k) k) I T)<=Q (-c*(k:R)):=by
 filter_upwards[u8 50,ST X W c] with k V U
 exact (jc V X W).trans U
def BV(s:N):D:=Ap (Aj (o s)) (Aq (o s)) (o s)
def HF(l:R)(s:N)(T:D):Prop:=CO (Aj (o s)) (Aq (o s)) l (AO s) (AP s) (AF s) T∧¬DT (BV s) (DU (Aj (o s)) (Aq (o s)) (o s) (AM (o s))) T
def H7(l I:R)(s:N):R:=by
 exact ∑T∈(BV s).powerset.filter (HF l s),Ab (BV s) I T
lemma Mv{α:Type*}(S:ze α)(w:α->R)(gQx Bad:α->Prop)[zs gQx][zs Bad](Y:∀x∈S,0<=w x):(∑x∈S.filter gQx,w x)-(∑x∈S.filter Bad,w x)<=∑x∈S.filter (fun x=>gQx x∧¬Bad x),w x:=by
 rw[uR,uR,uR,←uS];apply uI;intro x X;by_cases W:gQx x<;> by_cases V:Bad x<;> simp[W,V,Y x X]
lemma S1{l I X:R}(L:0<l)(K:l<=Z 2)(S:1<=I)(O:I<=2)(v:0<X):∀ᶠ s:N in zc,Q (-(AE I+X)*(o s:R))<=H7 l I s:=by
 have M:0<X/2:=by linarith
 have J:=Tb L K S O M;have H:=B7.eventually (jb S O (AE I+X/2+1));filter_upwards[J,H,Em,Cv.eventually_ge_atTop (Z 2),Cv.eventually_ge_atTop (Z 2/(X/2))] with s G F E d9 B
 let k:=o s;let P:=BV s;let gQx:=CO (Aj k) (Aq k) l (AO s) (AP s) (AF s);let Bad:=DT P (DU (Aj k) (Aq k) k (AM k))
 have A (p:N) (V:p∈P):p.Prime:=by
  change p∈Ap (Aj k) (Aq k) k at V;rw[B1 (BK k)] at V;exact (As.mp V).1
 have z:AF s*(AO s+AP s)=k:=by
  rw[E.2];exact wJ _ _
 have u:Q (-(AE I+X/2)*(k:R))<=∑T∈P.powerset.filter gQx,Ab P I T:=by
  simpa only[E8,z] using! G
 have t:(∑T∈P.powerset.filter Bad,Ab P I T)<=Q (-(AE I+X/2+1)*(k:R)):=F
 have y:Q (-(k:R))<=(1/2:R):=by
  calc
   _<=Q (-Z 2):=yk.mpr (by simpa only[k] using neg_le_neg d9)
   _=_:=by rw[zM,u3 (by norm_num)];norm_num
 have x:Q (-(X/2)*(k:R))<=(1/2:R):=by
  have r:=(ug M).mp B
  calc
   _<=Q (-Z 2):=yk.mpr (by dsimp[k];nlinarith)
   _=_:=by rw[zM,u3 (by norm_num)];norm_num
 have q:Q (-(AE I+X/2+1)*(k:R))<=(1/2:R)*Q (-(AE I+X/2)*(k:R)):=by
  calc
   _=Q (-(k:R))*Q (-(AE I+X/2)*(k:R)):=by
    rw[←u4];congr 1;ring
   _<=_:=ub y (u1 _).le
 have o9:Q (-(AE I+X)*(k:R))<=(1/2:R)*Q (-(AE I+X/2)*(k:R)):=by
  calc
   _=Q (-(X/2)*(k:R))*Q (-(AE I+X/2)*(k:R)):=by
    rw[←u4];congr 1;ring
   _<=_:=ub x (u1 _).le
 have n:=Mv P.powerset (Ab P I) gQx Bad (fun T _=>(A8 A (by linarith) T).le)
 have w:Q (-(AE I+X)*(k:R))<=∑T∈P.powerset.filter (fun T=>gQx T∧¬Bad T),Ab P I T:=by
  linarith
 apply w.trans;apply le_of_eq;unfold H7;simp only[uR];apply uH rfl;intro T _;by_cases h:HF l s T
 · have U:gQx T∧¬Bad T:=h
   rw[zn U,zn h]
 · have U:¬(gQx T∧¬Bad T):=h
   rw[zp U,zp h]
lemma KR(A B:R){m n:N}(Y:m<=n):Ap A B m⊆Ap A B n:=by
 intro p X;obtain⟨j,W,V⟩:=yp.mp X;exact yp.mpr ⟨j,yn.mpr ((yn.mp W).trans_le Y),V⟩
lemma i1(A B:R)(n:N):Ap A B (n+1)=Ap A B n∪Bg A B n:=by
 simp only[Ap,range_add_one,biUnion_insert,union_comm]
lemma OC{A B:R}(W:0<B){n j:N}(V:j<=n)(p:Ap A B n):(CA A B n p).val<j↔p.val∈Ap A B j:=by
 constructor
 · intro Y
   exact HE A B Y (KQ A B n p)
 · intro Y
   obtain⟨i,X,U⟩:=yp.mp Y;let q:Fin n:=⟨i,(yn.mp X).trans_le V⟩;have T:=(KP W n p q).mpr U;rw[T];exact yn.mp X
lemma d5{A B:R}(W:0<B){n j:N}(X:j<=n){T:D}(U:EC (Ap A B n) (CA A B n) T):(T∩Ap A B j).card<=j:=by
 let P:=Ap A B n;let bin:=CA A B n
 have S:(∑i:Fin n with i.val<j,FY P bin T i)=(univ.filter fun p:P=>p.val∈T∧(bin p).val<j).card:=by
  simpa only[FY,filter_filter,zH,zq,xj] using sum_card_fiberwise_eq_card_filter (univ.filter fun p:P=>p.val∈T) (univ.filter fun i:Fin n=>i.val<j) bin
 have O:(univ.filter fun p:P=>p.val∈T∧(bin p).val<j).card=(T∩Ap A B j).card:=by
  apply card_bij (fun p _=>p.val)
  · intro p Y
    exact yo.mpr ⟨(zH.mp Y).2.1,(OC W X p).mp (zH.mp Y).2.2⟩
  · intro p _ q _ M
    exact y2 M
  · intro p Y
    let q:P:=⟨p,KR A B X (yo.mp Y).2⟩;refine⟨q,zH.mpr ⟨zq _,(yo.mp Y).1,?_⟩,rfl⟩;exact (OC W X q).mpr (yo.mp Y).2
 have V:=U j X;change (∑i:Fin n with i.val<j,FY P bin T i)<=j at V;rwa [S,O] at V
lemma QP{A B l:R}(U:0<B){n K:N}{T:D}(Y:EW A B l n K T):∀j≤n+K,(T∩Ap A B j).card<=j:=by
 intro j;induction j with
 | zero=> intro _;simp[Ap]
 | succ j ih=>
  intro L;by_cases X:j+1<=n
  · have h:=d5 U X Y.2.1
    have S:(T∩Ap A B n)∩Ap A B (j+1)=T∩Ap A B (j+1):=by
     rw[inter_assoc,yB.mpr (KR A B X)]
    rwa [S] at h
  · have P:n<=j:=by omega
    have O:j-n<K:=by omega
    have W:=(Y.2.2 ⟨j-n,O⟩).1;simp only[jY P] at W;rw[i1,yg];have M:=card_union_le (T∩Ap A B j) (T∩Bg A B j);have J:=ih (by omega)
    rw[W] at M;omega
lemma i0{A B:R}(Y:0<B)(s i:N):Ap A B (s+i)=Ap A B s∪ Ap A (B*2^s) i:=by
 rw[B1 Y,B1 Y,B1 (by positivity:0<B*(2:R)^s)]
 simp only[zJ,uw];apply (IB ?_ ?_).symm
 · have V:(1:R)<=2^s:=uo (by norm_num)
   nlinarith
 · have X:(1:R)<=2^i:=uo (by norm_num)
   have W:=ua X (show (0:R)<=B*2^s by positivity)
   nlinarith only[W]
lemma RL{A B l:R}(S:0<B){n K r:N}{T:D}:CO A B l n K r T->∀j≤r*(n+K),(T∩Ap A B j).card<=j:=by
 induction r with
 | zero=>
  intro _ j X;have H:j=0:=by omega
  subst j;simp[Ap]
 | succ r ih=>
  intro W j X
  have V:CO A B l n K r T:=fun b=>
   W ⟨b.val,b.isLt.trans (jr r)⟩
  by_cases P:j<=r*(n+K)
  · exact ih V j P
  · have O:r*(n+K)<=j:=by omega
    have U:j-r*(n+K)<=n+K:=by
     rw[Nat.succ_mul] at X;omega
    have M:=QP (by positivity:0<B*(2:R)^(r*(n+K)))
     (W ⟨r,jr r⟩) (j-r*(n+K)) U
    have L:(T∩Bw A B (n+K) r)∩ Ap A (B*2^(r*(n+K))) (j-r*(n+K))=T∩Ap A (B*2^(r*(n+K))) (j-r*(n+K)):=by
     rw[Bw,inter_assoc,yB.mpr (KR A _ U)]
    rw[L] at M;have G:=ih V (r*(n+K)) zo
    have J:Ap A B j=Ap A B (r*(n+K))∪ Ap A (B*2^(r*(n+K))) (j-r*(n+K)):=by
     nth_rw 1 [←jY O]
     exact i0 S _ _
    rw[J,yg];have F:=card_union_le (T∩Ap A B (r*(n+K))) (T∩Ap A (B*2^(r*(n+K))) (j-r*(n+K)));omega
lemma RN{A B l:R}(Y:0<B){n K r:N}{T:D}(W:T⊆Ap A B (r*(n+K)))(L:CO A B l n K r T):∀p∈T,A+B*(2:R)^(T.filter (fun q=>q<p)).card<=Z (p:R):=by
 intro p V;obtain⟨j,J,U⟩:=yp.mp (W V);have H:j< r*(n+K):=yn.mp J;obtain⟨_,G,F⟩:=As.mp U
 have E:insert p (T.filter (fun q=>q<p))⊆T∩Ap A B (j+1):=by
  intro q X;rcases mem_insert.mp X with rfl | X
  · exact yo.mpr ⟨V,HE A B (jr j) U⟩
  · obtain⟨S,d9⟩:=zH.mp X
    have P:=W S;rw[B1 Y] at P;obtain⟨O,z,_⟩:=As.mp P;have y:Z (q:R)<=Z (p:R):=uX (by exact_mod_cast O.pos) (by exact_mod_cast d9.le)
    apply yo.mpr ⟨S,?_⟩;rw[B1 Y];exact As.mpr ⟨O,z,y.trans F⟩
 have x:=(xl E).trans (RL Y L (j+1) (jC H));have w:p∉T.filter (fun q=>q<p):=by simp
 rw[card_insert_of_notMem w] at x;have v:(T.filter (fun q=>q<p)).card<=j:=by omega
 calc
  _<=A+B*(2:R)^j:=uj zo (ua (um (by norm_num) v) Y.le)
  _<=_:=G.le
lemma ac{P T:D}{A B:R}{k H:N}(V:T⊆P)(L:T.card<=k)(K:0<=B)(J:∀p∈T,A+B*(2:R)^(T.filter (fun q=>q<p)).card<=Z (p:R))(G:¬AT (Av T) H):DT P (DU A B k H) T:=by
 obtain⟨S,U,F⟩:=(T.powerset.filter (fun S=>¬AT (Av S) H)).exists_min_image Finset.card ⟨T,zH.mpr ⟨mem_powerset_self T,G⟩⟩;have Y:S⊆T:=ym.mp (zH.mp U).1;have E:=(zH.mp U).2
 have W:S.Nonempty:=by
  apply nonempty_iff_ne_empty.mpr;intro d9;exact E (d9 ▸ aW H)
 let p:=S.max' W;have X:p∈S:=max'_mem S W;have O:p∈T:=Y X
 have z:AT (Av (S.erase p)) H:=by
  by_contra y;have h:=F (S.erase p) (zH.mpr ⟨ym.mpr ((erase_subset _ _).trans Y),y⟩);have s:=card_erase_of_mem X;have r:=card_pos.mpr W;omega
 have x:S.erase p⊆T.filter (fun q=>q<p):=by
  intro q w;obtain⟨v,M⟩:=yy.mp w;have u:q<=p:=le_max' S q M;exact zH.mpr ⟨Y M,x0 u v⟩
 have t:A+B*(2:R)^(S.erase p).card<=Z (p:R):=by
  apply ur _ (J p O);exact uj zo (ua (um (by norm_num:(1:R)<=2) (xl x)) K)
 refine⟨S.erase p,ym.mpr ((erase_subset _ _).trans (Y.trans V)),p,V O,notMem_erase _ _,?_,?_⟩
 · refine⟨(xl ((erase_subset _ _).trans Y)).trans L,z,?_,t⟩
   rwa [Finset.insert_erase X]
 · simpa only[insert_erase X] using Y
lemma Oj{ι κ:Type*}[zd ι][zd κ](f:ι->κ)(Y:yM f)(w:κ->N)(c:ι->ℤ):AS w (jz f c (fun _=>0))=AS (fun i=>w (f i)) c:=by
 unfold AS
 calc
  _=∑j∈univ.image f,jz f c (fun _=>0) j*(w j:ℤ):=by
   symm;apply sum_subset (subset_univ _);intro j _ X;have W:¬∃i,f i=j:=by simpa only[yq,zq,xj] using X
   rw[Function.extend_apply' _ _ _ W,xg]
  _=∑i,jz f c (fun _=>0) (f i)*(w (f i):ℤ):=xk (fun i _ j _ V=>Y V)
  _=_:=by simp only[Y.extend_apply]
lemma AT.restrict_injective{ι κ:Type*}[zd ι][zd κ]{w:κ->N}{H:N}(U:AT w H)(f:ι->κ)(Y:yM f):AT (fun i=>w (f i)) H:=by
 have W (c:ι->ℤ) (X:∀i,|c i|<=(H:ℤ)):∀j,|jz f c (fun _=>0) j|<=(H:ℤ):=by
  intro j;by_cases V:∃i,f i=j
  · obtain⟨i,rfl⟩:=V
    simpa only[Y.extend_apply] using X i
  · rw[Function.extend_apply' _ _ _ V]
    simp only[abs_zero,Int.natCast_nonneg]
 intro c c' X T S
 have P:=U (jz f c (fun _=>0)) (jz f c' (fun _=>0)) (W c X) (W c' T) (by
   rw[Oj f Y,Oj f Y];exact S)
 funext i;simpa only[Y.extend_apply] using congrFun P (f i)
def JA{S T:D}(Y:S⊆T):A1 S->A1 T:=fun U=>⟨U.val,ym.mpr ((ym.mp U.property).trans Y)⟩
lemma L2{S T:D}(Y:S⊆T):yM (JA Y):=by
 intro U V W;exact y2 (zy (fun X:A1 T=>X.val) W)
lemma aY{S T:D}{H:N}(Y:S⊆T)(X:AT (Av T) H):AT (Av S) H:=X.restrict_injective (JA Y) (L2 Y)
lemma RM{A B l:R}{n K r H:N}{T:D}(Y:0<B)(X:T⊆Ap A B (r*(n+K)))(W:CO A B l n K r T)(U:¬DT (Ap A B (r*(n+K))) (DU A B (r*(n+K)) H) T):AT (Av T) H:=by
 by_contra S;exact U (ac X (Jf Y X W).le Y.le (RN Y X W) S)
lemma H8(s:N):∀p∈BV s,p.Prime:=by
 intro p Y;rw[BV,B1 (BK _)] at Y;exact (As.mp Y).1
lemma HF.proper{l:R}{s:N}{T:D}(Y:HF l s T)(V:AO s+AP s=Ac s)(U:T⊆BV s):AT (Av T) (AM (o s)):=by
 have X:AF s*(AO s+AP s)=o s:=by
  rw[V];exact wJ _ _
 apply RM (BK _) (by simpa only[X,BV] using U) Y.1
 simpa only[X,BV] using Y.2
def Bs(l:R)(s:N)(T:D):Prop:=CO (Aj (o s)) (Aq (o s)) l (AO s) (AP s) (AF s) T∧AT (Av T) (AM (o s))
def FF(l I:R)(s:N):R:=by
 exact ∑T∈(BV s).powerset.filter (Bs l s),Ab (BV s) I T
lemma S0{l I:R}(U:0< I){s:N}(S:AO s+AP s=Ac s):H7 l I s<=FF l I s:=by
 unfold H7 FF;apply uJ
 · intro T Y
   obtain⟨Y,V⟩:=zH.mp Y;exact zH.mpr ⟨Y,V.1,V.proper S (ym.mp Y)⟩
 · intro T _ _
   exact (A8 (H8 s) U T).le
lemma S8{l I W:R}(V:0<l)(U:l<=Z 2)(T:1<=I)(S:I<=2)(P:0<W):∀ᶠ s:N in zc,Q (-(AE I+W)*(o s:R))<=FF l I s:=by
 filter_upwards[S1 V U T S P,Em] with s O M
 exact O.trans (S0 (by linarith) M.2)
lemma Bs.subset_proper{l:R}{s:N}{S T:D}(X:Bs l s T)(W:S⊆T):AT (Av S) (AM (o s)):=aY W X.2
lemma Bs.card{l:R}{s:N}{T:D}(W:Bs l s T)(V:AO s+AP s=Ac s)(U:T⊆BV s):T.card=o s:=by
 have Y:AF s*(AO s+AP s)=o s:=by
  rw[V];exact wJ _ _
 simpa only[Y] using Jf (BK _) (by simpa only[Y,BV] using U) W.1
lemma Bs.endpoint{l:R}{s b:N}{T:D}(W:Bs l s T)(V:AO s+AP s=Ac s)(U:b<=AF s):
  let S:=T∩Ap (Aj (o s)) (Aq (o s)) (b*Ac s)
  AT (Av S) (AM (o s))∧S.card=b*Ac s∧(∑p∈S,Z (p:R))<=(b*Ac s:N)*Aj (o s)+Aq (o s)*(Q l+(AO s:R)/(2:R)^AP s)*(2:R)^(b*Ac s)/(1-((2:R)^Ac s)⁻¹):=by
 have P:0<AO s+AP s:=by
  rw[V];exact B6 s
 have O:(AO s:R)<=((AO s:R)/(2:R)^AP s)*(2:R)^AP s:=by rw[xO _ (by positivity)]
 have Y:=RJ (BK _) P U W.1 O;simp only[V] at Y;exact⟨W.subset_proper inter_subset_left,Y.1,Y.2⟩
lemma bw(S:D):Z ((∑U:A1 S,Av S U:N):R)=∑p∈S,Z (1+(p:R)):=by
 rw[GP,wm,Real.log_prod]
 · simp only[yZ,yW]
 · intro p _
   positivity
lemma bo{p:N}{A:R}(X:p.Prime)(W:A<=Z (p:R)):Z (1+(p:R))<=Z (p:R)+Q (-A):=by
 have Y:(0:R)<p:=mod_cast X.pos;have V:Q A<=(p:R):=(xw Y).mp W
 have T:(p:R)⁻¹<=Q (-A):=by
  rw[zM];exact inv_anti₀ (u1 _) V
 have S:=uT (show 0<1+(p:R)⁻¹ by positivity)
 have U:1+(p:R)=(p:R)*(1+(p:R)⁻¹):=by
  field_simp;ring
 rw[U,uW Y.ne' (by positivity)]
 linarith
lemma bx{S:D}{A:R}(X:∀p∈S,p.Prime)(W:∀p∈S,A<=Z (p:R)):Z ((∑U:A1 S,Av S U:N):R)<=(∑p∈S,Z (p:R))+(S.card:R)*Q (-A):=by
 rw[bw]
 calc
  _<=∑p∈S,(Z (p:R)+Q (-A)):=uI fun p Y=>bo (X p Y) (W p Y)
  _=_:=by simp only[uP,zL,uy]
def Bf(k:N):N:=⌈Q ((k:R)^3)⌉₊
lemma G4(k:N):0<Bf k:=by
 have h:(0:R)<Bf k:=(u1 _).trans_le (y1 _);exact_mod_cast h
lemma SK(k:N):Z (Bf k:R)<=(k:R)^3+1:=by
 have h:=(GA (show 0<=(k:R)^3 by positivity)).2
 have X:Z (2:R)<=1:=by
  have Y:=uT (by norm_num:(0:R)<2)
  norm_num at Y;exact Y
 change Z (Bf k:R)<=(k:R)^3+Z 2 at h;linarith
lemma SQ(k:N):(k:R)^2<=Z ((2*AM k+1:N):R):=by
 have h:=(GA (uk (k:R))).1;change (k:R)^2<=Z (AM k:R) at h
 exact h.trans (uX (by exact_mod_cast G5 k) (by
  push_cast;have Y:(0:R)<=AM k:=yK _;linarith))
lemma bE:AntitoneOn (fun t:N=>(t:R)/(2:R)^t) {t | 1<=t}:=by
 apply antitoneOn_nat_Ici_of_succ_le;intro t Y;have X:(1:R)<=t:=mod_cast Y;rw[yZ,yW,zw];apply (ux (by positivity) (by positivity)).mpr
 nlinarith[zB (by norm_num:(0:R)<2) t]
def E3(s:N):R:=100*(Ac s:R)^2/(2:R)^Ac s
lemma Qc:zg E3 zc (𝓝 0):=by
 change zg (fun s=>100*(Ac s:R)^2/(2:R)^Ac s) zc (𝓝 0);have h:=((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num:(1:R)<2)).comp El).const_mul 100
 simpa only[y4,zl,ut] using h
lemma Qk(s:N){t:N}(Y:5*Ac s<=t):(o s:R)^3+1+(t:R)*(Aj (o s)+1)<=E3 s*(o s:R)^2*(2:R)^t:=by
 let h:=Ac s;let k:=o s;have M:(1:R)<=h:=mod_cast B6 s;have W:(1:R)<=k:=mod_cast AH s;have L:(1:R)<=(k:R)^3:=uo W;have X:1<=5*h:=by have K:0<h:=B6 s;omega
 have V:=bE X (X.trans Y) Y;have U:(t:R)*(2:R)^(5*h)<=(5*h:N)*(2:R)^t:=(ux (by positivity) (by positivity)).mp V
 have T:(2:R)^(5*h)<=(2:R)^t:=um (by norm_num) Y
 have J:((k:R)^3+1)*(2:R)^(5*h)<=((k:R)^3+1)*(2:R)^t:=ua T (by positivity)
 have H:=ua U (show 0<=10*(k:R)^3+1 by positivity)
 have S:(k:R)^3+1+(5*h:N)*(10*(k:R)^3+1)<=100*h*(k:R)^3:=by
  push_cast;nlinarith[ue (show 0<=(h:R)-1 by linarith) (show 0<=(k:R)^3 by positivity),ue (show 0<=(h:R) by positivity) (show 0<=(k:R)^3-1 by linarith)]
 have P:((k:R)^3+1+(t:R)*(10*(k:R)^3+1))*(2:R)^(5*h)<=(100*h*(k:R)^3)*(2:R)^t:=by
  calc
   _<=((k:R)^3+1+(5*h:N)*(10*(k:R)^3+1))*(2:R)^t:=by nlinarith
   _<=_:=ub S (by positivity)
 have O:E3 s*(k:R)^2*(2:R)^(5*h)=100*h*(k:R)^3:=by
  dsimp[E3,k,h,o,AF];push_cast;rw[show 5*Ac s=Ac s+4*Ac s by omega,zJ]
  field_simp
 change (k:R)^3+1+(t:R)*(10*(k:R)^3+1)<=_;apply (mul_le_mul_iff_left₀ (zB (by norm_num:(0:R)<2) (5*h))).mp
 calc
  _<=_:=P
  _=_:=by rw[←O];ring
def Fy(l:R)(s:N):R:=(Q l+(AO s:R)/(2:R)^AP s)/(1-((2:R)^Ac s)⁻¹)
def F8(l:R)(s:N):R:=(Aq (o s)/(o s:R)^2)*Fy l s+E3 s
def BQ(T:D)(s b:N):D:=T∩Ap (Aj (o s)) (Aq (o s)) (b*Ac s)
def Ai(s t:N):R:=((2*AM (o s)+1:N):R)^(2^t)
lemma Dp(s t:N):0<Ai s t:=by
 unfold Ai;positivity
lemma Le(s t:N):Z (Ai s t)=Z ((2*AM (o s)+1:N):R)*(2:R)^t:=by
 rw[Ai,uZ];push_cast;ring
lemma E2(s t:N):(o s:R)^2*(2:R)^t<=Z (Ai s t):=by
 rw[Le];exact ub (SQ _) (by positivity)
lemma Ta:zg (fun s=>Aq (o s)/(o s:R)^2) zc (𝓝 (501/500:R)):=by
 have X:=(Cv.const_div_atTop (1:R)).pow 2;have Y:=((tendsto_const_nhds:zg (fun _:N=>(1:R)) zc (𝓝 1)).add (X.const_mul 3)).const_mul (501/500:R);simp only[zero_pow (by norm_num:(2:N)≠0),zl,zO,zk] at Y
 apply Y.congr'
 exact yX fun s=>by
  have W:(o s:R)≠0:=mod_cast (AH s).ne';dsimp[Aq];field_simp
lemma Qb(l:R):zg (F8 l) zc (𝓝 ((501/500:R)*Q l)):=by
 change zg (fun s=>Aq (o s)/(o s:R)^2*Fy l s+E3 s) _ _;have h:=(Ta.mul (Tc l)).add Qc;simpa only[zO,F8,Fy] using h
lemma Qj{l:R}{s t:N}{S:D}(X:∀p∈S,p.Prime)(W:∀p∈S,Aj (o s)<=Z (p:R))(V:S.card=t)(T:5*Ac s<=t)(J:(∑p∈S,Z (p:R))<=(t:R)*Aj (o s)+Aq (o s)*Fy l s*(2:R)^t):Z ((Bf (o s):R)*(∑U:A1 S,Av S U:N))<=F8 l s*(o s:R)^2*(2:R)^t:=by
 let k:=o s;have H:(k:R)≠0:=mod_cast (AH s).ne';have P:(0:R)<Bf k:=mod_cast G4 k
 have O:(0:R)<(∑U:A1 S,Av S U:N):=by
  rw[GP,wm];exact uO fun p _=>by positivity
 rw[uW P.ne' O.ne'];have M:=bx X W;rw[V] at M
 have L:Q (-Aj k)<=1:=yI.mpr (by
  linarith[Eg k])
 have G:=ua L (yK t);have F:=Qk s T;have E:=SK k
 have K:F8 l s*(k:R)^2*(2:R)^t=E3 s*(k:R)^2*(2:R)^t+Aq k*Fy l s*(2:R)^t:=by
  unfold F8;change (Aq k/(k:R)^2*Fy l s+E3 s)*(k:R)^2*(2:R)^t=_;field_simp;ring
 rw[K];dsimp[k] at*
 linarith
lemma Bs.anchor_log_size{l:R}{s b:N}{T:D}(S:Bs l s T)(P:AO s+AP s=Ac s)(O:5<=b)(M:b<=AF s):Z ((Bf (o s):R)*(∑U:A1 (BQ T s b),Av (BQ T s b) U:N))<=F8 l s*(o s:R)^2*(2:R)^(b*Ac s):=by
 have V:=S.endpoint P M;apply Qj (l:=l) (t:=b*Ac s)
 · intro p W
   have Y:=(yo.mp W).2;rw[B1 (BK _)] at Y;exact (As.mp Y).1
 · intro p W
   have Y:=(yo.mp W).2;rw[B1 (BK _)] at Y;exact (xr (BK _).le).trans (As.mp Y).2.1.le
 · exact V.2.1
 · exact wl _ O
 · convert V.2.2 using 1<;> first | rfl | dsimp[Fy];ring
lemma LQ{l c:R}(X:(501/500:R)*Q l<c):∀ᶠ s:N in zc,∀T:D,Bs l s T->∀b:N,5<=b->b<=AF s->(Bf (o s):R)*(∑U:A1 (BQ T s b),Av (BQ T s b) U:N)<=Ai s (b*Ac s)^c:=by
 have W:0<=c:=(show 0<(501/500:R)*Q l by positivity).le.trans X.le
 filter_upwards[Em,(Qb l).eventually_lt_const X] with s V S
 intro T P b O M;have h:=(P.anchor_log_size V.2 O M).trans (ub (ub S.le (uk _)) (by positivity))
 rw[uw] at h;have L:=h.trans (ua (E2 s (b*Ac s)) W)
 have K:(0:R)<Bf (o s):=by
  exact_mod_cast G4 _
 have J:(0:R)<(∑U:A1 (BQ T s b),Av (BQ T s b) U:N):=by
  rw[GP,wm];exact uO fun p _=>by positivity
 apply (u6 (uq K J) (u2 (Dp _ _) _)).mp;rw[log_rpow (Dp _ _)];exact L
def Ay(k:N):N:=⌈(k:R)^(3/4:R)⌉₊
lemma G3{k:N}(Y:0<k):0<Ay k:=by
 have X:(0:R)<k:=mod_cast Y;have h:(0:R)<Ay k:=(u2 X _).trans_le (y1 _);exact_mod_cast h
lemma H4(k:N):(k:R)^3<=Z (Bf k:R):=(GA (show 0<=(k:R)^3 by positivity)).1
lemma H3(s:N):(2:R)^(3*Ac s)<=Ay (o s):=by
 have X:(2:R)^(4*Ac s)<=o s:=by
  have W:(1:R)<=Ac s:=mod_cast B6 s;simp only[o,AF,yY,wF,yT];exact x3 (by positivity) W
 have Y:=xE (by positivity) X (by norm_num:(0:R)<=3/4)
 have V:((2:R)^(4*Ac s))^(3/4:R)=(2:R)^(3*Ac s):=by
  rw[←rpow_natCast_mul (by norm_num:(0:R)<=2)]
  have U:((4*Ac s:N):R)*(3/4:R)=((3*Ac s:N):R):=by push_cast;ring
  rw[U,u7]
 rw[V] at Y;exact Y.trans (y1 _)
lemma Lf{s t:N}:Z (Ai s t)<=9*(o s:R)^2*(2:R)^t:=by
 have X:(1:R)<=o s:=mod_cast AH s
 have Y:Z ((2*AM (o s)+1:N):R)<=(o s:R)^2+8:=by
  apply (uX (by positivity) (show
   ((2*AM (o s)+1:N):R)<=
   ((4*AM (o s)+1:N):R) by
    push_cast;have W:(0:R)<=AM (o s):=yK _;linarith)).trans
  exact LP _
 rw[Le];exact ub (Y.trans (by nlinarith)) (by positivity)
lemma Qd(s:N):Z (Ai s (5*Ac s))/((Ay (o s):R)*Z (Bf (o s):R))<=9/(2:R)^(2*Ac s):=by
 let h:=Ac s;let k:=o s;have X:(1:R)<=h:=mod_cast B6 s;have U:(0:R)<k:=mod_cast AH s;have W:(2:R)^(3*h)*(k:R)^3<=(Ay k:R)*Z (Bf k:R):=us (H3 s) (H4 k) (by positivity) (yK _)
 have Y:0<(2:R)^(3*h)*(k:R)^3:=by positivity
 have V:0<=Z (Ai s (5*h)):=(show 0<=(k:R)^2*(2:R)^(5*h) by positivity).trans
   (E2 _ _)
 calc
  _<=Z (Ai s (5*h))/((2:R)^(3*h)*(k:R)^3):=ud V Y W
  _<=(9*(k:R)^2*(2:R)^(5*h))/((2:R)^(3*h)*(k:R)^3):=uc Lf Y.le
  _=9/((h:R)*(2:R)^(2*h)):=by
   have T:(h:R)≠0:=ne_of_gt (by linarith)
   dsimp[k,o,AF];push_cast;change (9*((h:R)*(2:R)^(4*h))^2*(2:R)^(5*h))/((2:R)^(3*h)*((h:R)*(2:R)^(4*h))^3)=_;rw[show 5*h=3*h+2*h by omega,zJ,show 4*h=2*h+2*h by omega,zJ]
   field_simp
  _<=9/(2:R)^(2*h):=ud (by norm_num) (by positivity)
    (x3 (by positivity) X)
lemma Qe:zg (fun s=>Z (Ai s (5*Ac s))/((Ay (o s):R)*Z (Bf (o s):R))) zc (𝓝 0):=by
 have Y:=(yi (by norm_num:(0:R)<=1/4) (by norm_num:(1:R)/4<1)).comp
   El
 apply xA (fun s=>?_) Qd (by simpa only[y4,pow_mul,show (2:R)^2=4 by norm_num,div_pow,z9,zl,uu,inv_pow,zu] using Y.const_mul 9)
 apply un
 · exact (show 0<=(o s:R)^2*(2:R)^(5*Ac s) by positivity).trans (E2 _ _)
 · exact ue (yK _) ((by positivity:0<=(o s:R)^3).trans
    (H4 _))
def Dm(zN:N):D:=Icc (zN/4+1) (3*zN/4)
lemma Ob{zN M:N}(h:3*zN<M):zm (Dm zN) (Dm M):=by
 apply disjoint_left.mpr;intro t Y X;obtain⟨_,W⟩:=mem_Icc.mp Y;obtain⟨V,_⟩:=mem_Icc.mp X;omega
lemma fI{n:N}(zN:Fin n->N)(Y:∀i,4<=zN i)(X:∀i j,i<j->4*zN i<=zN j):(n:R)/4<=∑t∈univ.biUnion (fun i=>Dm (zN i)),1/(t:R):=by
 have W:∀i∈(univ:ze (Fin n)),∀j∈univ,i≠j->zm (Dm (zN i)) (Dm (zN j)):=by
  intro i _ j _ V;rcases xV V with U | T
  · exact Ob (by have:=X i j U;have:=Y i;omega)
  · exact (Ob (by have:=X j i T;have:=Y j;omega)).symm
 rw[sum_biUnion W]
 calc
  _=∑_i:Fin n,(1:R)/4:=by simp[uu]
  _<=_:=uI (fun i _=>fJ (Y i))
lemma Vx{zR:D}{a b g:R}{n:N}(F:0<=g)(E:(n:R)*(g+Z 4)<=b-a)(V:∀r∈zR,0< r)(M:∀x:R,a<=x->x+g<=b->∃r∈zR,x<=Z (r:R)∧Z (r:R)<=x+g):∃r:Fin n->N,(∀i,r i∈zR)∧(∀i,a<=Z (r i:R)∧Z (r i:R)<=b)∧∀i j,i<j->4*r i<=r j:=by
 have d9:0<Z (4:R):=uU (by norm_num)
 have Y:0<g+Z 4:=by linarith
 have L:∀i:Fin n,∃r∈zR,a+(i.val:R)*(g+Z 4)<=Z (r:R)∧Z (r:R)<=a+(i.val:R)*(g+Z 4)+g:=by
  intro i;apply M
  · exact xr (ue (yK i.val) Y.le)
  · have X:(i.val:R)+1<=n:=mod_cast i.isLt
    have U:=ub X Y.le;nlinarith
 choose r W T S using L;refine⟨r,W,?_,?_⟩
 · intro i
   have X:(i.val:R)+1<=n:=mod_cast i.isLt;have U:=ub X Y.le;constructor
   · exact (xr (ue (yK i.val) Y.le)).trans (T i)
   · nlinarith[S i]
 · intro i j K
   have J:(i.val:R)+1<=j.val:=mod_cast K;have U:=ub J Y.le
   have P:Z 4+Z (r i:R)<=Z (r j:R):=by
    nlinarith[S i,T j]
   have O:(0:R)< r i:=mod_cast V _ (W i);have H:(0:R)< r j:=mod_cast V _ (W j);rw[←uW (by norm_num:(4:R)≠0) O.ne'] at P
   have G:=(u6 (uq (by norm_num) O) H).mp P
   exact_mod_cast G
lemma a3{zR:D}{a b g:R}{n z90:N}(W:0<=g)(V:(n:R)*(g+Z 4)<=b-a)(U:∀r∈zR,0< r)(T:∀x:R,a<=x->x+g<=b->∃r∈zR,x<=Z (r:R)∧Z (r:R)<=x+g)(S:∀r∈zR,4<=z90*r)(H:D)(E:N->Prop)(P:∀r∈zR,Dm (z90*r)⊆H)(O:∀r∈zR,∀t∈Dm (z90*r),E t):(n:R)/4<=∑t∈H.filter E,1/(t:R):=by
 obtain⟨r,Y,_,M⟩:=Vx W V U T;have L:∀i,4<=z90*r i:=fun i=>S _ (Y i)
 have K:∀i j,i<j->4*(z90*r i)<=z90*r j:=by
  intro i j J;simpa only[uw,xs] using wP z90 (M i j J)
 apply (fI (fun i=>z90*r i) L K).trans;apply uJ
 · intro t G
   obtain⟨i,_,X⟩:=yp.mp G;exact zH.mpr ⟨P _ (Y i) X,O _ (Y i) _ X⟩
 · intro t _ _
   positivity
lemma WQ{α:Type*}(S:ze α)(X:S.Nonempty)(w d:α->R)(W:∀t∈S,0<w t){c:R}(V:c*(∑t∈S,w t)<=∑t∈S,w t*d t):∃t∈S,c<=d t:=by
 have U:(∑t∈S,w t*c)<=∑t∈S,w t*d t:=by
  simpa only[←sum_mul,uv c] using V
 obtain⟨t,Y,T⟩:=exists_le_of_sum_le X U;exact⟨t,Y,(mul_le_mul_iff_right₀ (W t Y)).mp T⟩
lemma Z8{q E S M H jo W:R}(Y:1< q)(U:0<E)(T:0<S)(P:0<M)(O:0<H)(L:S<=E^(1-q⁻¹)*M^q⁻¹)(K:Q (-jo*H)<=S)(F:Z M<=W*H):-Z E/H<=(q*jo+W)/(q-1):=by
 have J:0< q:=by linarith
 have V:=uX (u1 _) K;rw[zU] at V;have G:=bl Y U T P L;have d9:=(ug (yC.mpr Y)).mp G;have B:=ua V J.le;apply (ug O).mpr;rw[xo];apply (uh (yC.mpr Y)).mpr;nlinarith
def G8(S:D)(w:N->R):R:=(∑t∈S,w t*AU t)/∑t∈S,w t
def BI(S:D)(w:N->R)(T:D):R:=(∑t∈S,w t*(if (∏p∈T,p)∈yV t then 1 else 0))/∑t∈S,w t
lemma Wp{S:D}(Y:S.Nonempty){w:N->R}(X:∀t∈S,0<w t):0<G8 S w:=up (sum_pos (fun t W=>uq (X t W) (G7 t)) Y) (sum_pos X Y)
lemma Ku{S:D}{w:N->R}(Y:∀t∈S,0<=w t)(T:D):0<=BI S w T:=by
 unfold BI;apply un _ (uN Y);exact uN fun t X=>ue (Y t X) (by split_ifs<;> norm_num)
lemma em{S:D}(X:S.Nonempty){w:N->R}(Y:∀t∈S,0<w t)(T:D):BI S w T<=1:=by
 unfold BI;apply (uD (sum_pos Y X)).mpr;exact uI fun t W=>by split_ifs<;> simp[le_of_lt (Y t W)]
lemma ei(S:D)(w:N->R)(T:D):BI S w T=(∑t∈S.filter (fun t=>(∏p∈T,p)∈yV t),w t)/∑t∈S,w t:=by
 simp only[BI,uR,zI,zk,zl]
lemma en{P S:D}(X:∀p∈P,p.Prime)(W:S.Nonempty){w:N->R}(Y:∀t∈S,0<w t):(∑T∈P.powerset,Ak P T*BI S w T)<=G8 S w:=by
 let F:N->D->R:=fun t T=>
  if (∏p∈T,p)∈yV t then 1 else 0
 have V (t:N):(∑T∈P.powerset,Ak P T*F t T)<=AU t:=by
  apply fj X t (F t)
  · intro T
    dsimp[F];split_ifs<;> norm_num
  · intro T _ U
    by_contra O;simp[F,O] at U
 have M:(∑T∈P.powerset,Ak P T*BI S w T)=(∑t∈S,w t*∑T∈P.powerset,Ak P T*F t T)/∑t∈S,w t:=by
  simp only[BI,←ut,←zD];congr 1;simp only[uQ];rw[zE];apply uH rfl;intro t _;apply uH rfl;intro T _;dsimp[F];ring
 rw[M];exact uc (uI fun t L=>ua (V t) (Y t L).le) (sum_pos Y W).le
lemma el{P S:D}(Y:∀p∈P,p.Prime)(O:S.Nonempty){w:N->R}(V:∀t∈S,0<w t){I q:R}(W:0< I)(M:1<=q):(∑T∈P.powerset,Ab P I T*BI S w T)<=G8 S w^(1-q⁻¹)*(AJ P (I ^q)/AJ P I ^q)^q⁻¹:=by
 have h:=Z9 P.powerset M (Ak P) (BI S w) (HA P I) (fun T=>(CM Y T).le) (Ku (fun t U=>(V t U).le)) (em O V) (fun T=>un (zQ W.le _) (C6 Y W).le)
 have L (T:D):Ak P T*BI S w T*HA P I T=Ab P I T*BI S w T:=by
  unfold HA Ab;ring
 simp_rw[L] at h;rw[ep Y W] at h;apply h.trans;apply ub _ (rpow_nonneg (up (C6 Y (u2 W q)) (u2 (C6 Y W) q)).le _);apply xE
 · exact uN fun T _=>ue (CM Y T).le (Ku (fun t U=>(V t U).le) T)
 · exact en Y O V
 · have K:q⁻¹<=(1:R):=by
    simpa using uf (by norm_num:(0:R)<1) M
   linarith
lemma eo{P S:D}(W:∀p∈P,p.Prime){w:N->R}(U:∀t∈S,0<=w t){I c:R}(V:0< I)(gQx:D->Prop)(O:∀T∈P.powerset,gQx T->c<=BI S w T):c*(∑T∈P.powerset.filter gQx,Ab P I T)<=∑T∈P.powerset,Ab P I T*BI S w T:=by
 rw[uR,uQ];apply uI;intro T M;by_cases X:gQx T
 · rw[zn X]
   simpa only[uv c] using ua (O T M X) (A8 W V T).le
 · rw[zp X,zl]
   exact ue (A8 W V T).le (Ku U T)
lemma ej{P S:D}(V:∀p∈P,p.Prime)(X:S.Nonempty){w:N->R}(W:∀t∈S,0<w t){I q H jo M:R}(U:0< I)(L:1< q)(K:0<H)(J:Q (-jo*H)<=∑T∈P.powerset,Ab P I T*BI S w T)(F:Z (AJ P (I ^q)/AJ P I ^q)<=M*H):∃t∈S,-Z (AU t)/H<=(q*jo+M)/(q-1):=by
 have G:=Wp X W;have E:0<AJ P (I ^q)/AJ P I ^q:=up (C6 V (u2 U q)) (u2 (C6 V U) q);have d9:=Z8 L G ((u1 _).trans_le J) E K (el V X W U L.le) J F
 obtain⟨t,B,A⟩:=WQ S X w AU W (show G8 S w*(∑t∈S,w t)<=∑t∈S,w t*AU t from by
    rw[G8,xO _ (sum_pos W X).ne'])
 refine⟨t,B,ur ?_ d9⟩;exact uc (neg_le_neg (uX G A)) K.le
lemma ek{P S:D}(O:∀p∈P,p.Prime)(M:S.Nonempty){w:N->R}(L:∀t∈S,0<w t){I q H jo W:R}(K:0< I)(J:1< q)(V:0<H)(G:∀t∈S,H<=Z (Z (t:R)))(F:Q (-jo*H)<=∑T∈P.powerset,Ab P I T*BI S w T)(E:Z (AJ P (I ^q)/AJ P I ^q)<=W*H):∃t∈S,-Z (AU t)/Z (Z (t:R))<=(q*jo+W)/(q-1):=by
 obtain⟨t,U,d9⟩:=ej O M L K J V F E;refine⟨t,U,ur ?_ d9⟩;exact ud (neg_nonneg.mpr (log_nonpos (G7 t).le (T5 t))) V (G t U)
lemma WK(H:D){B:R}(W:0<=B)(X:∀t∈H,0<t)(V:∀t∈H,Z (t:R)<=B):(∑t∈H,1/(t:R))<=1+B:=by
 have U:H⊆Icc 1 ⌊Q B⌋₊:=by
  intro t Y;have T:(0:R)<t:=mod_cast X t Y;exact mem_Icc.mpr ⟨X t Y,(y9 (u1 B).le).mpr ((u0 T).mp (V t Y))⟩
 calc
  _<=∑t∈Icc 1 ⌊Q B⌋₊,1/(t:R):=uJ U (fun _ _ _=>by positivity)
  _=(harmonic ⌊Q B⌋₊:R):=by
   simp only[harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,zK]
  _<=1+Z (Q B):=harmonic_floor_le_one_add_log _ (yu.mpr W)
  _=1+B:=by rw[zU]
lemma Z7{x:R}(Y:2<=x):x/2<=(⌊x⌋₊:R):=by
 have W:=w7 x;have X:2<=⌊x⌋₊:=(y9 (by linarith:0<=x)).mpr Y
 have V:(2:R)<=⌊x⌋₊:=mod_cast X;linarith
lemma a2{zR:D}{a b g:R}{z90:N}(Y:0<=g)(W:2*(g+Z 4)<=b-a)(V:∀r∈zR,0< r)(U:∀x:R,a<=x->x+g<=b->∃r∈zR,x<=Z (r:R)∧Z (r:R)<=x+g)(T:∀r∈zR,4<=z90*r)(H:D)(E:N->Prop)(S:∀r∈zR,Dm (z90*r)⊆H)(P:∀r∈zR,∀t∈Dm (z90*r),E t):(b-a)/(8*(g+Z 4))<=∑t∈H.filter E,1/(t:R):=by
 have X:0<g+Z 4:=yb Y (uU (by norm_num))
 have O:2<=(b-a)/(g+Z 4):=(uh X).mpr W;have M:=ws (show 0<=(b-a)/(g+Z 4) by linarith)
 have L:((⌊(b-a)/(g+Z 4)⌋₊:N):R)*(g+Z 4)<=b-a:=(uh X).mp M;have K:=a3 Y L V U T H E S P;have J:=Z7 O;apply ur _ K
 calc
  _=((b-a)/(g+Z 4)/2)/4:=by
   rw[div_div,div_div];congr 1;ring
  _<=_:=uc J (by norm_num)
lemma a1{zR H:D}{a b g B:R}{z90:N}(Y:0<=g)(X:2*(g+Z 4)<=b-a)(T:∀r∈zR,0< r)(S:∀x:R,a<=x->x+g<=b->∃r∈zR,x<=Z (r:R)∧Z (r:R)<=x+g)(P:∀r∈zR,4<=z90*r)(E:N->Prop)(O:∀r∈zR,Dm (z90*r)⊆H)(M:∀r∈zR,∀t∈Dm (z90*r),E t)(L:0<=B)(K:∀t∈H,0<t)(J:∀t∈H,Z (t:R)<=B):(b-a)/(8*(g+Z 4)*(1+B))<=(∑t∈H.filter E,1/(t:R))/(∑t∈H,1/(t:R)):=by
 have W:0<g+Z 4:=yb Y (uU (by norm_num))
 have G:0<b-a:=(uq (by norm_num) W).trans_le X
 have V:=a2 Y X T S P H E O M;have U:0<∑t∈H.filter E,1/(t:R):=(up G (uq (by norm_num) W)).trans_le V
 have F:(∑t∈H.filter E,1/(t:R))<=∑t∈H,1/(t:R):=uJ (zV _ _) (fun _ _ _=>by positivity)
 have d9:0<∑t∈H,1/(t:R):=U.trans_le F;have A:=WK H L K J
 calc
  _=((b-a)/(8*(g+Z 4)))/(1+B):=by rw[div_div]
  _<=(∑t∈H.filter E,1/(t:R))/(1+B):=uc V (by linarith)
  _<=_:=ud U.le d9 A
lemma VX{ι:Type*}[zd ι](atom:ι->R){a b d h x:R}(M:0<h)(L:zh.real (yJ a b \ Bb atom d)<h)(K:a+h<=x)(W:x<=b):∃i,x-(d+h)<=atom i∧atom i<=x:=by
 by_contra! V
 have U:yJ (x-h) x⊆yJ a b \ Bb atom d:=by
  intro z Y;refine⟨⟨by linarith[Y.1],Y.2.trans W⟩,?_⟩
  intro T;obtain⟨i,X⟩:=y5.mp T;have S:x-(d+h)<=atom i:=by linarith[X.2,Y.1]
  have P:atom i<=x:=X.1.trans Y.2;exact (uC P) (V i S)
 have O:=vb (μ:=zh) U (vc wG (xU:zC (yJ a b)).measure_ne_top);rw[volume_real_Icc_of_le (by linarith:x-h<=x)] at O
 linarith
lemma L7{n:N}{a b d h x:R}(Y:0<h)(X:zh.real (yJ a b \ CV n d)<h)(W:a+h<=x)(V:x<=b):∃q∈n.divisors,x-(d+h)<=Z (q:R)∧Z (q:R)<=x:=by
 obtain⟨q,U⟩:=VX (fun q:n.divisors=>Z (q:N)) Y X W V;exact⟨q,q.property,U⟩
lemma Uw{n:N}{a b d h x:R}(T:0<=d)(Y:0<h)(X:zh.real (yJ a b \ CV n d)<h)(S:a<=x)(W:x+(d+h)<=b):∃q∈n.divisors,x<=Z (q:R)∧Z (q:R)<=x+(d+h):=by
 obtain⟨q,V,P,U⟩:=L7 Y X (show a+h<=x+(d+h) by linarith) W
 exact⟨q,V,by linarith,U⟩
lemma cd(S:D)(T:∀q∈S,0< q){a b g x₀ Y x:R}(L:2<Y)(y:0<g)(K:Q (2*g)<=Y/2)(w:a+g<=x₀)(J:∀z,a<=z->z<=b->∃q∈S,z-g<=Z (q:R)∧Z (q:R)<=z)(W:0<=x)(H:x*Q x₀<=1/2)(P:∀q∈S,Dx (1/Y) (x*(q:R))):∀q∈S,Z (q:R)<=b->x*(q:R)<=1/Y:=by
 intro q;induction q using Nat.strong_induction_on with
 | h q ih=>
  intro V v;have X:(0:R)< q:=wg.mpr (T q V);by_cases O:Z (q:R)<=x₀
  · have G:(q:R)<=Q x₀:=by
     simpa only[u3 X] using yk.mpr O
    have F:x*(q:R)<=1/2:=(ua G W).trans H
    exact Om ((ui (show 0<Y by linarith)).mpr (by linarith))
     (ue W X.le) F (P q V)
  · have u:x₀<Z (q:R):=uB O
    obtain⟨p,M,t,s⟩:=J (Z (q:R)-g) (by linarith) (by linarith)
    have U:(0:R)<p:=wg.mpr (T p M);have E:(p:R)< q:=(xR U X).mp (by linarith)
    have d9:p< q:=mod_cast E;have B:=ih p d9 M (by linarith:Z (p:R)<=b)
    have A:(q:R)<=Y/2*(p:R):=by
     calc
      (q:R)=Q (Z (q:R)):=(u3 X).symm
      _<=Q (2*g+Z (p:R)):=yk.mpr (by linarith)
      _=Q (2*g)*(p:R):=by rw[u4,u3 U]
      _<=Y/2*(p:R):=ub K U.le
    exact ce L W X.le B A (P q V)
lemma TS(S:D)(P:∀q∈S,0< q){r:N}(V:0< r){a:ℤ}(O:a≠0){lo g x₀ Y:R}(M:2<Y)(L:0<g)(K:Q (2*g)<=Y/2)(J:lo+g<=x₀)(H:∀z,lo<=z->z<=Z (r:R)->∃q∈insert r S,z-g<=Z (q:R)∧Z (q:R)<=z)(G:Aw (fun q:S=>(q:N)) (((a:R)/r:R):zi (1:R))<=1/Y^2->|(a:R)/r| *Q x₀<=1/2):1/Y^2<Aw (fun q:S=>(q:N)) (((a:R)/r:R):zi (1:R)):=by
 by_contra! U;have T:0<Y:=by linarith
 have W:(0:R)< r:=wg.mpr V
 have F:∀q∈insert r S,0< q:=by
  intro q X;rcases mem_insert.mp X with rfl | X
  · exact V
  · exact P q X
 have E:∀q∈insert r S,Dx (1/Y) (|(a:R)/r| *(q:R)):=by
  intro q X
  have d9:Dx (1/Y) (((a:R)/r)*(q:R)):=by
   rcases mem_insert.mp X with rfl | X
   · refine⟨a,?_⟩
     rw[xO _ W.ne',sub_self,abs_zero];positivity
   · exact bG (fun q:S=>(q:N)) T U ⟨q,X⟩
  simpa only[abs_mul,xF (show (0:R)<=q from yK q)] using d9.abs
 have B:=cd (insert r S) F M L K J H (abs_nonneg _) (G U) E r (zP _ _) zo;rw[abs_div,abs_of_pos W,xO _ W.ne'] at B;have A:(1:ℤ)<=|a|:=by have:=abs_pos.mpr O;omega
 have y:(1:R)<=|(a:R)|:=mod_cast A;have x:(1:R)/Y<1:=(div_lt_one T).mpr (by linarith)
 linarith
lemma TT(S:D)(T:∀q∈S,0< q){r a:N}(X:0<a)(P:a< r){lo g x₀ Y:R}(O:2<Y)(M:0<g)(L:Q (2*g)<=Y/2)(K:lo+g<=x₀)(J:∀z,lo<=z->z<=Z (r:R)->∃q∈insert r S,z-g<=Z (q:R)∧Z (q:R)<=z)(H:Aw (fun q:S=>(q:N)) (((a:R)/r:R):zi (1:R))<=1/Y^2->‖(((a:R)/r:R):zi (1:R))‖*Q x₀<=1/2):1/Y^2<Aw (fun q:S=>(q:N)) (((a:R)/r:R):zi (1:R)):=by
 have W:0< r:=X.trans P;have G:(r:R)≠0:=mod_cast Nat.ne_of_gt W;let m:ℤ:=(a:ℤ)-round ((a:R)/r)*(r:ℤ)
 have F:m≠0:=by
  intro E
  have d9:(r:ℤ)∣(a:ℤ):=by
   refine⟨round ((a:R)/r),?_⟩;dsimp[m] at E;nlinarith
  have w:=wx X (Int.natCast_dvd_natCast.mp d9);omega
 have V:(m:R)/r=(a:R)/r-(round ((a:R)/r):R):=by
  simp only[m,Int.cast_sub,Int.cast_mul,Int.cast_natCast];rw[sub_div,mul_div_cancel_right₀ _ G]
 have B:(((round ((a:R)/r):ℤ):R):zi (1:R))=0:=by
  apply (AddCircle.coe_eq_zero_iff (1:R)).mpr;exact⟨round ((a:R)/r),by simp⟩
 have U:(((m:R)/r:R):zi (1:R))=(((a:R)/r:R):zi (1:R)):=by
  rw[V,AddCircle.coe_sub,B,z6]
 have A:|(m:R)/r|=‖(((a:R)/r:R):zi (1:R))‖:=by
  rw[jH,V]
 have y:=TS S T W F O M L K J (fun x=>by
   rw[A];exact H (by simpa only[U] using x))
 simpa only[U] using y
def BE(n r:N):D:=n.divisors.filter (fun q=>q< r)
lemma Ux{n r:N}(V:0< r){a b d h:R}(U:0<h)(T:zh.real (yJ a b \ CV n d)<h)(S:Z (r:R)<=b):∀x,a+h<=x->x<=Z (r:R)->∃q∈insert r (BE n r),x-(d+h)<=Z (q:R)∧Z (q:R)<=x:=by
 intro x P Y;obtain⟨q,X,O,W⟩:=L7 U T P (Y.trans S);have M:(0:R)< q:=wg.mpr (wE X);have L:(0:R)< r:=wg.mpr V;have K:q<=r:=mod_cast (u6 M L).mp (W.trans Y);refine⟨q,?_,O,W⟩;rcases lt_or_eq_of_le K with J | rfl
 · exact z3 (zH.mpr ⟨X,J⟩)
 · exact zP _ _
lemma bm{n b r z90 t:N}[zG r](U:y8 b)(T:b≠0)(P:n≠0)(O:yP b n)(M:z90<=b)(S:D)(X:S⊆n.divisors)(L:r∈n.divisors)(K:r∉S){lo g x₀ Y:R}(J:2<Y)(H:0<g)(G:Q (2*g)<=Y/2)(F:lo+g<=x₀)(E:∀z,lo<=z->z<=Z (r:R)->∃q∈insert r S,z-g<=Z (q:R)∧Z (q:R)<=z)(d9:∀a:N,0<a->a< r->Aw (fun q:S=>(q:N)) (((a:R)/r:R):zi (1:R))<=1/Y^2->
   ‖(((a:R)/r:R):zi (1:R))‖*Q x₀<=1/2)
  (B:Bd r Y<=z90)
  (A:4*Bd r Y*∑q∈S,q<=z90*r)
  (y:(z90:R)*r/4<=t) (x:(t:R)<=3*z90*r/4):
  b*n∈yV t:=by
 apply cb U T P O M S X L K (show 0<Y by linarith) _ B A y x
 intro a W V;exact (TT S (fun q w=>wE (X w)) W V J H G F E (d9 a W V)).le
lemma gD{n jp r z90 t:N}(U:y8 jp)(T:jp≠0)(S:n≠0)(P:yP jp n)(O:z90<=jp)(W:r∈n.divisors){A B d h x₀ Y:R}(x:0<=d)(M:0<h)(L:2<Y)(K:zh.real (yJ A B \ CV n d)<h)(J:Z (r:R)<=B)(H:A+h+(d+h)<=x₀)(G:Q (2*(d+h))<=Y/2)(F:∀a:N,0<a->a< r->Aw (fun q:BE n r=>(q:N)) (((a:R)/r:R):zi (1:R))<=1/Y^2->‖(((a:R)/r:R):zi (1:R))‖*Q x₀<=1/2)
  (E:Bd r Y<=z90)
  (d9:4*Bd r Y*∑q∈BE n r,q<=z90*r)
  (z:(z90:R)*r/4<=t) (y:(t:R)<=3*z90*r/4):
  jp*n∈yV t:=by
 have V:=wE W;have:zG r:=⟨Nat.ne_of_gt V⟩
 apply bm U T S P O (BE n r) (zV _ _) W (by simp[BE]) L (show 0<d+h by linarith) G H
  (Ux V M K J)
  F E d9 z y
lemma gC{T H:D}{n jp z90:N}(y:∀p∈T,p.Prime)(w:y8 jp)(v:jp≠0)(u:n≠0)(s:yP jp n)(o9:z90<=jp)(m:jp*n∣∏p∈T,p){A B a b d h x₀ Y U:R}(O:0<=d)(M:0<h)(ll9:2<Y)(L:zh.real (yJ A B \ CV n d)<h)(k:A<=a)(K:b<=B)(j:2*(d+h+Z 4)<=b-a)(i:A+h+(d+h)<=x₀)(g:Q (2*(d+h))<=Y/2)(f:∀r∈n.divisors,a<=Z (r:R)->Z (r:R)<=b->∀c:N,0<c->c< r->
    Aw (fun q:BE n r=>(q:N)) (((c:R)/r:R):zi (1:R))<=1/Y^2->
    ‖(((c:R)/r:R):zi (1:R))‖*Q x₀<=1/2)
  (e:∀r∈n.divisors,a<=Z (r:R)->Z (r:R)<=b->Bd r Y<=z90∧4*Bd r Y*∑q∈BE n r,q<=z90*r)
  (o:∀r∈n.divisors,a<=Z (r:R)->Z (r:R)<=b->4<=z90*r)
  (Ab:∀r∈n.divisors,a<=Z (r:R)->Z (r:R)<=b->Dm (z90*r)⊆H)
  (hU:0<=U) (Ad:∀t∈H,0<t) (Ae:∀t∈H,Z (t:R)<=U):
  (b-a)/(8*(d+h+Z 4)*(1+U))<=BI H (fun t=>1/(t:R)) T:=by
 let zR:=n.divisors.filter (fun r:N=>a<=Z (r:R)∧Z (r:R)<=b);have W (r:N) (X:r∈zR):r∈n.divisors∧a<=Z (r:R)∧Z (r:R)<=b:=zH.mp X;have Af:∀r∈zR,0< r:=fun r X=>wE (W r X).1
 have Ag:∀x:R,a<=x->x+(d+h)<=b->∃r∈zR,x<=Z (r:R)∧Z (r:R)<=x+(d+h):=by
  intro x J G;obtain⟨r,X,F,E⟩:=Uw O M L (k.trans J) (G.trans K);exact⟨r,zH.mpr ⟨X,J.trans F,E.trans G⟩,F,E⟩
 have Ah:(∏p∈T,p)≠0:=yz.mpr (fun p hp=>(y p hp).ne_zero)
 have Aj:∀r∈zR,∀t∈Dm (z90*r),(∏p∈T,p)∈yV t:=by
  intro r X t ht;obtain⟨S,d9,P⟩:=W r X;obtain⟨Al,Am⟩:=fK ht;have z:=e r S d9 P;apply Ma m Ah;apply gD w v u s o9 S O M ll9 L (P.trans K) i g (f r S d9 P) z.1 z.2
  · simpa only[yY] using Al
  · simpa only[yY,yT,uw] using Am
 rw[ei]
 exact a1 (show 0<=d+h by linarith) j Af Ag
  (fun r X=>o r (W r X).1 (W r X).2.1 (W r X).2.2)
  (fun t=>(∏p∈T,p)∈yV t)
  (fun r X=>Ab r (W r X).1 (W r X).2.1 (W r X).2.2)
  Aj hU Ad Ae
def Fz(s:N):D:=Icc 5 (AF s)
lemma H5(s:N):5<=AF s:=by
 have Y:=B6 s
 calc
  5<=2^(4:N):=by norm_num
  _<=_:=wY (by norm_num) (by omega)
lemma Bs.anchor_proper{l:R}{s b:N}{T:D}(X:Bs l s T):AT (Av (BQ T s b)) (AM (o s)):=X.subset_proper inter_subset_left
lemma Bs.anchor_card{l:R}{s b:N}{T:D}(X:Bs l s T)(W:AO s+AP s=Ac s)(V:b<=AF s):(BQ T s b).card=b*Ac s:=(X.endpoint W V).2.1
lemma Lg(s b:N):Ai s ((b+1)*Ac s)=Ai s (b*Ac s)^(2^Ac s):=by
 unfold Ai;rw[Nat.add_mul,Nat.one_mul,Nat.pow_add,pow_mul]
lemma F9(s:N):Ai s (AF s*Ac s)=Ai s (o s):=by
 rw[wJ];rfl
lemma Qf(s:N){x:R}(U:Ai s (5*Ac s)<=x)(T:x<Ai s (o s)):∃b∈Fz s,b<AF s∧Ai s (b*Ac s)<=x∧x<Ai s (b*Ac s)^(2^Ac s):=by
 let d9:=(Fz s).filter fun b=>Ai s (b*Ac s)<=x;have X:d9.Nonempty:=⟨5,zH.mpr ⟨mem_Icc.mpr ⟨zo,H5 s⟩,U⟩⟩;let b:=d9.max' X;have S:b∈d9:=max'_mem d9 X;obtain⟨W,Y⟩:=zH.mp S;have K:=mem_Icc.mp W
 have P:b<AF s:=by
  by_contra V;have O:b=AF s:=by omega
  rw[O,F9] at Y;exact (not_le_of_gt T) Y
 have M:x<Ai s ((b+1)*Ac s):=by
  by_contra V;have L:b+1∈d9:=zH.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,xH V⟩
  have J:b+1<=b:=le_max' d9 _ L;omega
 exact⟨b,W,P,Y,by simpa only[Lg] using M⟩
lemma SJ{k:N}(X:10<=k):32*(AM k:R)<=Bf k:=by
 have U:(10:R)<=k:=mod_cast X;have Y:(0:R)<AM k:=mod_cast G5 k;have W:(0:R)<Bf k:=mod_cast G4 k;apply (u6 (uq (by norm_num) Y) W).mp
 rw[uW (by norm_num:(32:R)≠0) Y.ne']
 have T:Z (32:R)<=31:=by
  have h:=uT (by norm_num:(0:R)<32)
  norm_num at h;exact h
 have S:Z (2:R)<=1:=by
  have h:=uT (by norm_num:(0:R)<2)
  norm_num at h;exact h
 have V:=(GA (uk (k:R))).2;change Z (AM k:R)<=(k:R)^2+Z 2 at V;have P:=H4 k;nlinarith[ue (show 0<=(k:R)-10 by linarith) (uk (k:R))]
lemma SH:∀ᶠ s:N in zc,8*(2:R)^Ac s<=Ay (o s):=by
 filter_upwards[El.eventually_ge_atTop 2] with s X
 have Y:(2:R)^(3+Ac s)<=(2:R)^(3*Ac s):=um (by norm_num) (by omega)
 rw[zJ] at Y;norm_num at Y;exact Y.trans (H3 s)
lemma SP{l c:R}(V:(501/500:R)*Q l<c):∀ᶠ s:N in zc,32*(AM (o s):R)<=Bf (o s)∧8*(2:R)^Ac s<=Ay (o s)∧∀T:D,Bs l s T->∀b∈Fz s,AT (Av (BQ T s b)) (AM (o s))∧(BQ T s b).card=b*Ac s∧(Bf (o s):R)*(∑U:A1 (BQ T s b),Av (BQ T s b) U:N)<=Ai s (b*Ac s)^c:=by
 filter_upwards[Em,SH,B7.eventually_ge_atTop 10,LQ V] with s S P O M
 refine⟨SJ O,P,?_⟩;intro T Y b L;have X:=mem_Icc.mp L;exact⟨Y.anchor_proper,Y.anchor_card S.2 X.2,M T Y b X.1 X.2⟩
lemma HN:(0:R)<1/1000∧(1/1000:R)<=Z 2∧(501/500:R)*Q (1/1000:R)<5/4:=by
 have Y:=exp_bound_div_one_sub_of_interval (by norm_num:(0:R)<=1/1000) (by norm_num:(1/1000:R)<1)
 norm_num at Y;refine⟨by norm_num,?_,?_⟩
 · exact ((xx (by norm_num:(0:R)<2)).mpr (by linarith)).le
 · linarith
def Cz(q9:R):D:=Icc ⌈q9⌉₊ ⌊2*q9⌋₊
lemma Iy{q9:R}(Y:0<=q9)(q:N):q∈Cz q9↔q9<=(q:R)∧(q:R)<=2*q9:=by
 rw[Cz,mem_Icc,Nat.ceil_le,y9 (by positivity)]
lemma fW{q9:R}(Y:0< q9):((Cz q9).card:R)<=2*q9:=by
 have X:Cz q9⊆Icc 1 ⌊2*q9⌋₊:=by
  intro q W;obtain⟨V,U⟩:=mem_Icc.mp W;exact mem_Icc.mpr ⟨(Nat.one_le_ceil_iff.mpr Y).trans V,U⟩
 have T:(Cz q9).card<=⌊2*q9⌋₊:=by
  simpa only[Nat.card_Icc,jW] using xl X
 exact (show ((Cz q9).card:R)<=⌊2*q9⌋₊ by exact_mod_cast T).trans
  (ws (by positivity))
def Gn(E:R)(U:N):D:=(zf (Nat.log 2 U+1)).filter fun ll9=>E*(2:R)^ll9<=U
lemma UM(E:R)(U:N):(Gn E U).card<=Nat.log 2 U+1:=by
 exact (card_filter_le _ _).trans_eq (card_range _)
lemma UN(E:R)(U:N):((Gn E U).card:R)<=1+Z (U:R)/Z 2:=by
 have X:((Gn E U).card:R)<=(Nat.log 2 U:R)+1:=by
  exact_mod_cast UM E U
 have Y:=natLog_le_logb U 2;simp only[logb,yT] at Y;linarith
lemma UO{E:R}(V:1<=E){q U:N}(T:E<=(q:R))(X:q<=U):∃ll9∈Gn E U,q∈Cz (E*(2:R)^ll9):=by
 have Y:0<E:=by linarith
 have S:1<=(q:R)/E:=(one_le_div Y).mpr T;obtain⟨ll9,P,O⟩:=exists_nat_pow_near S (by norm_num:(1:R)<2)
 have W:E*(2:R)^ll9<=(q:R):=by
  have h:=(uh Y).mp P;linarith
 have M:(q:R)<2*(E*(2:R)^ll9):=by
  have h:=(ui Y).mp O;rw[zw] at h;nlinarith
 have K:(U:R)<(2:R)^(Nat.log 2 U+1):=by
  exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num:1<2) U
 have L:ll9<Nat.log 2 U+1:=by
  by_contra J;have H:(2:R)^(Nat.log 2 U+1)<=(2:R)^ll9:=um (by norm_num) (by omega)
  have G:(2:R)^ll9<=E*(2:R)^ll9:=x3 (by positivity) V
  have F:(q:R)<=U:=mod_cast X;linarith
 refine⟨ll9,zH.mpr ⟨yn.mpr L,W.trans (by exact_mod_cast X)⟩,?_⟩
 exact (Iy (by positivity) q).mpr ⟨W,M.le⟩
lemma Fx(s t:N):1<Ai s t:=by
 have X:(0:R)< o s:=mod_cast AH s
 have Y:0<Z (Ai s t):=(show 0<(o s:R)^2*(2:R)^t by positivity).trans_le
   (E2 s t)
 have h:=exp_lt_exp.mpr Y;simpa only[exp_zero,u3 (Dp s t)] using h
lemma Li(s:N){q9:R}(X:Ai s (5*Ac s)<=q9):∃b∈Fz s,Ai s (b*Ac s)<=q9∧(b<AF s->q9<Ai s (b*Ac s)^(2^Ac s)):=by
 by_cases Y:q9<Ai s (o s)
 · obtain⟨b,W,_,V,U⟩:=Qf s X Y
   exact⟨b,W,V,fun _=>U⟩
 · refine⟨AF s,mem_Icc.mpr ⟨H5 s,zo⟩,?_,by omega⟩
   simpa only[F9] using xH Y
def Gh(s:N)(q9:R):N:=if Y:Ai s (5*Ac s)<=q9 then
  Classical.choose (Li s Y) else 5
lemma SF(s:N){q9:R}(Y:Ai s (5*Ac s)<=q9):Gh s q9∈Fz s∧Ai s (Gh s q9*Ac s)<=q9∧(Gh s q9<AF s->q9<Ai s (Gh s q9*Ac s)^(2^Ac s)):=by
 rw[Gh,dif_pos Y];exact Classical.choose_spec (Li s Y)
def Ia(s:N)(Y:R):D:=(Icc 2 ⌊Ai s (5*Ac s)⌋₊).filter fun q=>Y/2<(q:R)
lemma Qg(s:N)(U:N)(Y:R){q:N}(W:2<=q)(V:q<=U)(T:Y/2<(q:R)):q∈Ia s Y∨∃ll9∈Gn (Ai s (5*Ac s)) U,q∈Cz (Ai s (5*Ac s)*(2:R)^ll9):=by
 by_cases X:(q:R)<=Ai s (5*Ac s)
 · exact wh (zH.mpr ⟨mem_Icc.mpr ⟨W,wO X⟩,T⟩)
 · exact wa (UO (Fx _ _).le (le_of_not_ge X) V)
def CE(T:D)(Y:R):Set (zi (1:R)):={jn | Aw (Av T) jn<=(1/Y)^2}
lemma T0{S T:D}(X:S⊆T)(Y:R):CE T Y⊆CE S Y:=by
 intro jn V;exact (TN (Av T) (JA X) (L2 X) jn).trans V
lemma L1{T:D}{Y:R}(W:0<Y){jn:zi (1:R)}(V:jn∈CE T Y):‖jn‖<=1/Y:=bK (Av T) ⟨∅,ym.mpr (empty_subset T)⟩ (by simp[Av]) W V
lemma fv{ι:Type*}[zd ι](w:ι->N){H:N}(V:AT w H){Y:R}(T:0<Y)(S:32*(H:R)<=Y)(O:0<∑i,w i)(M:2<=Y*∑i,(w i:R)){m:N}(L:1<=m)(P:Fin m->D)(wQ:Fin m->N->R)(K:∀i p,p∈P i->0<=wQ i p){U q9 G Pmin:R}(J:1<=U)(X:0< q9)(F:0<=G)(E:0<Pmin)(d9:∀i p,p∈P i->(p:R)<=U)(B:∀i q,q∈Cz q9->∀r,(∑p∈(P i).filter (fun p=>yN q p r),wQ i p)<=
    G/(q:R)*(1+(q:R)/Pmin)):
  Dj P wQ {jn | Aw w jn<=(1/Y)^2} (Cz q9) U<=ED m G ((2*(H:R)+1)^yO ι) (Y*∑i,(w i:R)) q9 Pmin:=by
 have A (q:N) (W:q∈Cz q9):0< q:=by
  have h:=X.trans_le ((Iy X.le q).mp W).1;exact_mod_cast h
 apply (fw w V T S O M P wQ K (Cz q9) J A d9 (fun q=>G/(q:R)*(1+(q:R)/Pmin)) (fun q _=>by positivity) B).trans
 exact fV X (by positivity) (by positivity) F E L
  (Cz q9) (fW X)
  (fun q W=>(Iy X.le q).mp W)
def CR(s ll9:N):R:=Ai s (5*Ac s)*(2:R)^ll9
def DA(s ll9:N):N:=Gh s (CR s ll9)
def Cs(s ll9:N):R:=Ai s (DA s ll9*Ac s)
def GZ(T:D)(s ll9:N)(Y:R):Set (zi (1:R)):=CE (BQ T s (DA s ll9)) Y
lemma IZ(s ll9:N):Ai s (5*Ac s)<=CR s ll9:=xB (Dp _ _).le (uo (by norm_num))
lemma Fw(s ll9:N):DA s ll9∈Fz s∧Cs s ll9<=CR s ll9∧(DA s ll9<AF s->CR s ll9<Cs s ll9^(2^Ac s)):=SF s (IZ s ll9)
lemma P9(T:D)(s ll9:N)(Y:R):CE T Y⊆GZ T s ll9 Y:=T0 inter_subset_left Y
lemma Qi{l:R}{s ll9:N}{T:D}(X:Bs l s T)(M:AO s+AP s=Ac s){Y:R}(L:0<Y)(K:32*(AM (o s):R)<=Y){m:N}(J:1<=m)(P:Fin m->D)(wQ:Fin m->N->R)(H:∀i p,p∈P i->0<=wQ i p){U G Pmin:R}(F:1<=U)(E:0<=G)(d9:0<Pmin)(B:∀i p,p∈P i->(p:R)<=U)(A:∀i q,q∈Cz (CR s ll9)->∀r,(∑p∈(P i).filter (fun p=>yN q p r),wQ i p)<=G/(q:R)*(1+(q:R)/Pmin)):
  Dj P wQ (GZ T s ll9 Y) (Cz (CR s ll9)) U<=ED m G (Cs s ll9) (Y*(∑V:A1 (BQ T s (DA s ll9)),Av (BQ T s (DA s ll9)) V:N)) (CR s ll9) Pmin:=by
 let S:=BQ T s (DA s ll9)
 have W:0<∑V:A1 S,Av S V:=by
  rw[GP];exact uO (fun p _=>by positivity)
 have x:(1:R)<=AM (o s):=by
  exact_mod_cast G5 _
 have w:(1:R)<=∑V:A1 S,(Av S V:R):=by
  exact_mod_cast W
 have z:2<=Y*∑V:A1 S,(Av S V:R):=by
  nlinarith
 have h:=fv (Av S) X.anchor_proper L K W z J P wQ H F ((Dp _ _).trans_le (IZ s ll9)) E d9 B A;have y:=X.anchor_card M (mem_Icc.mp (Fw s ll9).1).2;simpa only[GZ,CE,Cs,Ai,IW,y,yZ,yY,yW,yT,wW,S] using h
lemma HM(s:N){t u:N}(Y:t<=u):Ai s t<=Ai s u:=by
 unfold Ai;apply um
 · push_cast
   have X:(0:R)<=AM (o s):=yK _;linarith
 · exact wY (by norm_num) Y
lemma P8(s ll9:N):Ai s (5*Ac s)<=Cs s ll9∧Cs s ll9<=Ai s (o s):=by
 have Y:=mem_Icc.mp (Fw s ll9).1;refine⟨HM s (wl _ Y.1),?_⟩;have h:=HM s (wl (Ac s) Y.2);simpa only[F9,Cs] using h
def HL(T:D)(s ll9:N)(Y:R):R:=Y*(∑V:A1 (BQ T s (DA s ll9)),Av (BQ T s (DA s ll9)) V:N)
lemma Qa{s ll9 m:N}{T:D}{Y G Pmin U a:R}(t:0<Y)(W:0<=G)(E:0<Pmin)(V:HL T s ll9 Y<=Cs s ll9^(5/4:R))(M:CR s ll9<=U)(L:U<=Ai s (o s)^a)(K:Ai s (o s)^(5/4:R)<=Pmin)(d9:U/(2*Ai s (o s)^(1/8:R))<=Pmin)(S:8<=m)(J:8*a<=(m:R))(B:8*(2:R)^Ac s<=(m:R)):ED m G (Cs s ll9) (HL T s ll9 Y) (CR s ll9) Pmin<=(1000:R)^(m+1)*G^m*Cs s ll9^(-(m:R)/2):=by
 have r:=mem_Icc.mp (Fw s ll9).1;have P:1<Cs s ll9:=Fx _ _;have O:0<=HL T s ll9 Y:=by unfold HL;positivity
 have A:=Fx s (o s)
 have z:Ai s (o s)<=Pmin:=by
  apply ur _ K;simpa only[rpow_one] using xS A.le (by norm_num:(1:R)<=5/4)
 by_cases y:DA s ll9=AF s
 · have X:Cs s ll9=Ai s (o s):=by
    unfold Cs;rw[y,F9]
   by_cases H:CR s ll9<=Pmin
   · exact Oc W P O V (Fw s ll9).2.1 (M.trans (by simpa only[X] using L)) H S J
   · apply fT W P O E (le_of_not_ge H) (V.trans (by simpa only[X] using K)) M
      (by simpa only[X] using L)
      (by simpa only[X] using d9) S J
 · have x:DA s ll9<AF s:=by omega
   have F:=(Fw s ll9).2.2 x
   have w:CR s ll9<Ai s (o s):=by
    apply xm F;unfold Cs;rw[←Lg];have v:(DA s ll9+1)*Ac s<=AF s*Ac s:=wl _ (by omega)
    simpa only[F9] using HM s v
   have u:CR s ll9<=Cs s ll9^((2^Ac s:N):R):=by
    simpa only[u7] using F.le
   apply Oc W P O V (Fw s ll9).2.1 (by simpa only[wF,yT] using u)
    (w.le.trans z) S B
lemma Qh{l:R}{s:N}{T:D}(y:Bs l s T)(x:AO s+AP s=Ac s){Y:R}(W:0<Y)(w:32*(AM (o s):R)<=Y)(v:∀b∈Fz s,Y*(∑V:A1 (BQ T s b),Av (BQ T s b) V:N)<=Ai s (b*Ac s)^(5/4:R)){m:N}(u:8<=m)(t:8*(2:R)^Ac s<=(m:R))(P:Fin m->D)(wQ:Fin m->N->R)(O:∀i p,p∈P i->0<=wQ i p){U:N}(o9:2<U){G Pmin a:R}(S:0<=G)(M:0<Pmin)(J:∀i p,p∈P i->(p:R)<=U)
  (H:∀i q,0< q->∀r,(∑p∈(P i).filter (fun p=>yN q p r),wQ i p)<=G/(q:R)*(1+(q:R)/Pmin))
  (n:(U:R)<=Ai s (o s)^a)
  (F:Ai s (o s)^(5/4:R)<=Pmin)
  (k:(U:R)/(2*Ai s (o s)^(1/8:R))<=Pmin)
  (j:8*a<=(m:R)):
  D7 P wQ (CE T Y) (U:R)<=Ai s (5*Ac s)^2*(16*G/Y)^m+(1+Z (U:R)/Z 2)*(1000:R)^(m+1)*G^m*Ai s (5*Ac s)^(-(m:R)/2):=by
 let E:=Ai s (5*Ac s);let mZ:=Gn E U;have d9:(1:R)<=U:=mod_cast (show 1<=U by omega)
 have g:E<=Pmin:=by
  apply (HM s (show 5*Ac s<=o s by
   calc
    _<=AF s*Ac s:=wl _ (H5 s)
    _=_:=wJ _ _)).trans
  apply ur _ F;simpa only[rpow_one] using xS (Fx s (o s)).le (by norm_num:(1:R)<=5/4)
 have B (q:N) (X:q∈Ia s Y):0< q∧Y/2<(q:R)∧(q:R)<=E:=by
  obtain⟨f,L⟩:=zH.mp X;obtain⟨Af,e⟩:=mem_Icc.mp f;exact⟨by omega,L,(y9 (Dp _ _).le).mp e⟩
 have d:=aj P wQ O (CE T Y) W d9 S M (Dp _ _).le g (fun _ K=>L1 W K) (Ia s Y) B J (fun i q X=>H i q (B q X).1)
 have c (ll9:N) (hl:ll9∈mZ):Dj P wQ (GZ T s ll9 Y) (Cz (CR s ll9)) (U:R)<=(1000:R)^(m+1)*G^m*Cs s ll9^(-(m:R)/2):=by
  have A:0<CR s ll9:=(Dp _ _).trans_le (IZ s ll9)
  apply (Qi y x W w (by omega)
   P wQ O d9 S M J (fun i q X=>H i q (by
    have h:=A.trans_le ((Iy A.le q).mp X).1;exact_mod_cast h))).trans
  exact Qa W S M (v _ (Fw s ll9).1) (zH.mp hl).2 n F k u j t
 have Ad:=ag P wQ O (CE T Y) W o9 (fun _ K=>L1 W K) (Ia s Y) mZ (fun ll9=>Cz (CR s ll9)) (fun ll9=>GZ T s ll9 Y) (fun ll9 _=>P9 T s ll9 Y) (fun q X Ae L=>Qg s U Y X Ae L) S (Dp _ _) (Cs s) (fun ll9 _=>(P8 s ll9).1) d c;apply Ad.trans;apply uj zo
 exact ub (ub (ub (UN E U) (by positivity))
   (zQ S m)) (rpow_nonneg (Dp _ _).le _)
def LN(s U:N)(G:R):R:=Ai s (5*Ac s)^2*(16*G/(Bf (o s):R))^Ay (o s)+(1+Z (U:R)/Z 2)*(1000:R)^(Ay (o s)+1)*G^Ay (o s)*Ai s (5*Ac s)^(-(Ay (o s):R)/2)
lemma S7{l:R}(V:(501/500:R)*Q l<5/4):∀ᶠ s:N in zc,∀T:D,Bs l s T->∀(P:Fin (Ay (o s))->D) (wQ:Fin (Ay (o s))->N->R),(∀i p,p∈P i->0<=wQ i p)->∀(U:N) (G Pmin a:R),2<U->0<=G->0<Pmin->(∀i p,p∈P i->(p:R)<=U)->(∀i q,0< q->∀r,(∑p∈(P i).filter (fun p=>yN q p r),wQ i p)<=G/(q:R)*(1+(q:R)/Pmin))->(U:R)<=Ai s (o s)^a->
   Ai s (o s)^(5/4:R)<=Pmin->
   (U:R)/(2*Ai s (o s)^(1/8:R))<=Pmin->
   8*a<=(Ay (o s):R)->
   D7 P wQ (CE T (Bf (o s))) (U:R)<=LN s U G:=by
 filter_upwards[Em,SP V] with s S Y
 intro T W P wQ O U G Pmin a M L K J H F E d9 B
 have A:8<=Ay (o s):=by
  have y:(1:R)<=(2:R)^Ac s:=uo (by norm_num)
  have x:=Y.2.1;have h:(8:R)<=Ay (o s):=by linarith
  exact_mod_cast h
 exact Qh W S.2 (by exact_mod_cast G4 (o s)) Y.1
  (fun b z=>(Y.2.2 T W b z).2.2) A Y.2.1 P wQ O M L K
  J H F E d9 B
lemma cf{E Y G k:R}{m:N}(K:0<E)(W:0<Y)(V:0<G)(J:4<=k)(U:1<=(m:R))(T:2*Z E<=(m:R)*Z Y/4)(S:Z 16+Z G<=Z Y/4)(X:k^3<=Z Y):E^2*(16*G/Y)^m<=Q (-k):=by
 apply (u0 (by positivity:0<E^2*(16*G/Y)^m)).mp
 rw[uW (by positivity) (by positivity),uZ,uZ,uY (by positivity) W.ne',uW (by norm_num:(16:R)≠0) V.ne']
 norm_num only[yT];have P:0<=Z Y:=(show 0<=k^3 by positivity).trans X
 have O:=ua S (show 0<=(m:R) by positivity)
 have M:k^3<=(m:R)*Z Y:=X.trans (x3 P U);have L:2*k<=k^3:=by nlinarith[ue (show 0<=k-4 by linarith) (uk k)]
 nlinarith only[T,O,M,L]
lemma cc{B E G C k:R}{m:N}(V:0<B)(X:0<E)(d9:0<G)(A:0<=C)(z:4<=k)(Y:1<=(m:R))(U:Z B<=C*k)(T:Z G<=C*k)(S:k^2<=Z E)(P:2*Z 1000+2*C*k<=k^2/4):B*(1000:R)^(m+1)*G^m*E^(-(m:R)/2)<=Q (-k):=by
 apply (u0 (by positivity:0<B*(1000:R)^(m+1)*G^m*E^(-(m:R)/2))).mp
 rw[uW (by positivity) (u2 X _).ne',uW (by positivity) (by positivity),uW V.ne' (by positivity),uZ,uZ,log_rpow X]
 push_cast;have W:0<=Z (1000:R):=uV (by norm_num)
 have O:C*k<=(m:R)*(C*k):=x3 (by positivity) Y
 have M:=ua T (show 0<=(m:R) by positivity)
 have L:=ua P (show 0<=(m:R) by positivity)
 have K:=ua S (show 0<=(m:R)/2 by positivity)
 have J:((m:R)+1)*Z 1000<=2*(m:R)*Z 1000:=by
  nlinarith only[Y,W,ue (show 0<=(m:R)-1 by linarith) W]
 have H:k^2<=(m:R)*k^2:=x3 (uk _) Y;have F:4*k<=k^2:=by nlinarith
 nlinarith only[U,O,M,L,K,J,H,F]
lemma SG{C:R}(L:0<=C):∀ᶠ s:N in zc,∀(U:N) (G:R),1<=U->0<=G->G<=Q (C*o s)->1+Z (U:R)/Z 2<=Q (C*o s)->LN s U G<=2*Q (-(o s:R)):=by
 filter_upwards[Cv.eventually_ge_atTop (10000+16*C),Qe.eventually_lt_const (by norm_num:(0:R)<1/8)] with s q K
 intro U G J H F d9;let k:=o s;let m:=Ay k;let E:=Ai s (5*Ac s);let Y:R:=Bf k;let B:R:=1+Z (U:R)/Z 2;have W:(4:R)<=k:=by dsimp[k];linarith
 have V:0< m:=G3 (AH s);have T:(1:R)<=m:=mod_cast V;have S:0<E:=Dp _ _;have A:0<Y:=by dsimp[Y];exact_mod_cast G4 k
 have P:0<B:=by
  have z:(1:R)<=U:=mod_cast J;have p:0<=Z (U:R):=uV z;have o9:0<Z (2:R):=uU (by norm_num)
  dsimp[B];positivity
 have O:(k:R)^3<=Z Y:=H4 k
 have y:(k:R)^2<=Z E:=by
  apply ur _ (E2 _ _);exact xB (uk _) (uo (by norm_num))
 have x:0<Z Y:=(show 0<(k:R)^3 by positivity).trans_le O
 have w:0<(m:R)*Z Y:=uq (by positivity) x
 have v:2*Z E<=(m:R)*Z Y/4:=by
  have h:=(ui w).mp K;dsimp[E,m,Y,k] at*
  linarith
 have n:Z (16:R)<=15:=by
  have h:=uT (by norm_num:(0:R)<16)
  norm_num at h;exact h
 have ll9:Z (1000:R)<=999:=by
  have h:=uT (by norm_num:(0:R)<1000)
  norm_num at h;exact h
 have j:C*(k:R)<=(k:R)^2/16:=by
  have i:=ue (show 0<=(k:R)-16*C by dsimp[k];linarith)
   (show 0<=(k:R) by positivity)
  nlinarith
 have g:(10000:R)<=k:=by dsimp[k];linarith
 have f:Z 16+C*(k:R)<=Z Y/4:=by
  have e:(k:R)^2*4<=(k:R)^3:=by
   nlinarith[ue (show 0<=(k:R)-4 by linarith) (uk (k:R))]
  nlinarith
 have u:2*Z 1000+2*C*(k:R)<=(k:R)^2/4:=by nlinarith
 change E^2*(16*G/Y)^m+B*(1000:R)^(m+1)*G^m*E^(-(m:R)/2)<=_;by_cases M:G=0
 · simp only[M,zl,zero_div,zero_pow V.ne',xg,zT]
   positivity
 have X:0<G:=x0 H (Ne.symm M);have t:Z G<=C*(k:R):=(u0 X).mpr F;have r:Z B<=C*(k:R):=(u0 P).mpr d9;have d:=cf S A X W T v (show Z 16+Z G<=Z Y/4 by linarith) O
 have c:=cc P S X L W T r t y u;linarith
lemma de{I v Y:R}{q r:N}(U:1<=I)(T:I<=2)(W:Z 2<=v)(S:0<Y)(P:Y<=1)(O:8*Ao<=Y*v)(V:0< q):(∑p∈(Af v ((1+Y)*v)).filter (fun p=>yN q p r),BT I v ((1+Y)*v) p)<=(16*(v+1/Y))/(q:R)*(1+(q:R)/Q v):=by
 have J:0<v:=(uU (by norm_num:(1:R)<2)).trans_le W
 have M:(0:R)< q:=mod_cast V;apply (df U T W S P O V).trans
 have L:16*v/(q:R)<=16*(v+1/Y)/(q:R):=by
  apply uc _ M.le;have H:0<=1/Y:=by positivity
  linarith
 have K:16*Q (-v)/Y<=16*(v+1/Y)*Q (-v):=by
  calc
   _=(16*(1/Y))*Q (-v):=by ring
   _<=_:=ub (by linarith) (u1 _).le
 calc
  _<=16*(v+1/Y)/(q:R)+16*(v+1/Y)*Q (-v):=uj L K
  _=_:=by rw[zM];field_simp
def BP(T:D)(Y U:R)(S:D):Prop:=∀jn:zi (1:R),jn∈CE T Y->(∀p∈S,p • jn∈CE T Y)->‖jn‖<=1/U
lemma bP{P:D}{m:N}(T:D)(Y U:R)(x:Fin m->P):¬BP T Y U (AB x)↔GH (CE T Y) U x:=by
 constructor
 · intro S
   by_contra O;apply S;intro jn W V;by_contra M;apply O;refine⟨jn,W,uB M,?_⟩;intro i;exact V (x i).val (yq.mpr ⟨i,zq _,rfl⟩)
 · rintro ⟨jn,W,L,V⟩ K
   apply (not_le_of_gt L) (K jn W ?_);intro p J;obtain⟨i,_,rfl⟩:=yq.mp J;exact V i
lemma Ja(T:D)(Y U I v u:R)(m:N):(∑x:Fin m->Af v u,Dv I x*(if BP T Y U (AB x) then 0 else 1))=D7 (fun _:Fin m=>Af v u) (fun _=>BT I v u) (CE T Y) U:=by
 unfold D7;apply uH rfl;intro x _;have V:=bP T Y U x;have S:Dv I x=Au (fun (_:Fin m) (p:Af v u)=>BT I v u p.val) x:=rfl;rw[S];by_cases W:BP T Y U (AB x)
 · rw[zn W,zp (fun h=>(V.mpr h) W)]
 · rw[zp W,zn (V.mp W)]
lemma S5{l I C:R}(H:(501/500:R)*Q l<5/4)(P:1<=I)(O:I<=2)(G:0<=C):∀ᶠ s:N in zc,∀T:D,Bs l s T->∀(v Y a:R) (U:N),Z 2<=v->0<Y->Y<=1->8*Ao<=Y*v->2<U->Q ((1+Y)*v)<=U->(U:R)<=Ai s (o s)^a->Ai s (o s)^(5/4:R)<=Q v->(U:R)/(2*Ai s (o s)^(1/8:R))<=Q v->8*a<=(Ay (o s):R)->16*(v+1/Y)<=Q (C*o s)->1+Z (U:R)/Z 2<=Q (C*o s)->
   (∑x:Fin (Ay (o s))->Af v ((1+Y)*v),Dv I x*(if BP T (Bf (o s)) U (AB x) then 0 else 1))<=2*Q (-(o s:R)):=by
 filter_upwards[S7 H,SG G] with s F E
 intro T d9 v Y a U V M L K B A z y w u t r;have ll9:0<v:=(uU (by norm_num:(1:R)<2)).trans_le V
 have J:0<=16*(v+1/Y):=by positivity
 have o9:=(dd P O V M L K).1;rw[Ja];apply (F T d9 (fun _=>Af v ((1+Y)*v)) (fun _=>BT I v ((1+Y)*v)) (fun _ p W=>o9 p W) U (16*(v+1/Y)) (Q v) a B J (u1 v) ?_ (fun _ q n _=>de P O V M L K n) z y w u).trans
 · exact E U _ (by omega) J t r
 · intro i p W
   have m:(0:R)<p:=mod_cast (As.mp W).1.pos;exact ((u0 m).mp (As.mp W).2.2).trans A
lemma Ro{I v X Y U jo:R}(S:1<=I)(P:I<=2)(O:Z 2<=v)(M:0<X)(L:X<=1)(K:8*Ao<=X*v){n:N}(J:0<n)(T:D)(H:D7 (fun _:Fin n=>Af v ((1+X)*v)) (fun _=>BT I v ((1+X)*v)) (CE T Y) U<=jo)(G:jo+(n:R)^2*(16*Q (-v)/X)<=1/2):(1/2:R)*Q (-(5*X+(n:R)*Z (4*n/X)))<=D8 (Af v ((1+X)*v)) I n (BP T Y U):=by
 apply eT (jo:=jo) S P O M L K J (BP T Y U) (by norm_num:(0:R)<=1/2) (by linarith)
 simpa only[Ja] using H
def EE(l:R)(s:N)(T:D):Prop:=∃C:D,C⊆T∩BV s∧Bs l s C
lemma EE.mono{l:R}{s:N}{S T:D}(X:S⊆T)(W:EE l s S):EE l s T:=by
 obtain⟨C,V,U⟩:=W;exact⟨C,V.trans (inter_subset_inter X Subset.rfl),U⟩
lemma S4{P:D}(U:∀p∈P,p.Prime){l I:R}{s:N}(V:0< I)(S:BV s⊆P):FF l I s<=∑T∈P.powerset.filter (EE l s),Ab P I T:=by
 calc
  _<=∑T∈(BV s).powerset.filter (EE l s),Ab (BV s) I T:=by
   apply uJ
   · intro T W
     obtain⟨W,O⟩:=zH.mp W;exact zH.mpr ⟨W,T,subset_inter Subset.rfl (ym.mp W),O⟩
   · intro T _ _
     exact (A8 (H8 s) V T).le
  _<=_:=ft U S V (EE l s) (fun _ _ M L=>L.mono M)
lemma e0{P:D}(V:∀p∈P,p.Prime){I:R}(U:0< I)(F G:D->Prop)(O:∀S T:D,S⊆T->F S->F T)(M:∀S T:D,S⊆T->G S->G T):(∑T∈P.powerset.filter F,Ab P I T)*(∑T∈P.powerset.filter G,Ab P I T)<=∑T∈P.powerset.filter (fun T=>F T∧G T),Ab P I T:=by
 have W (E:D->Prop) (L:∀S T:D,S⊆T->E S->E T):zx (fun T:D=>if E T then (1:R) else 0):=by
  intro S T K;by_cases X:E S
  · simp only[zn X,zn (L S T K X),z7]
  · simp only[zp X]
    split_ifs<;> norm_num
 have h:=e4 V U (fun T=>if F T then (1:R) else 0) (fun T=>if G T then (1:R) else 0) (fun _=>by split_ifs<;> norm_num) (fun _=>by split_ifs<;> norm_num)
  (W F O) (W G M)
 simpa only[uR,zI,zk,zl,←ite_and,and_comm] using h
def DS(l:R)(s:N)(d threshold X countCap:R)(T:D):Prop:=EE l s T∧threshold<=zh.real (Ag T d∩yJ 0 X)∧(T.card:R)<=countCap
lemma TG{P:D}(V:∀p∈P,p.Prime){l I d threshold U countCap:R}{s:N}(W:0< I)(L:BV s⊆P)(K:(1:R)/2<=∑T∈P.powerset.filter (fun T=>
   threshold<=zh.real (Ag T d∩yJ 0 U)),Ab P I T):
  FF l I s/2 -Q ((Q 1-1)*(∑p∈P,Ar I p)-countCap)<=∑T∈P.powerset.filter (DS l s d threshold U countCap),Ab P I T:=by
 let Support:D->Prop:=fun T=>
  threshold<=zh.real (Ag T d∩yJ 0 U)
 let gQx:D->Prop:=fun T=>EE l s T∧Support T;let Bad:D->Prop:=fun T=>countCap<(T.card:R);have J:=S4 V W L (l:=l);have H:0<=FF l I s:=uN fun T _=>(A8 (H8 s) W T).le;have G:0<=∑T∈P.powerset.filter Support,Ab P I T:=uN fun T _=>(A8 V W T).le
 have F:FF l I s/2<=∑T∈P.powerset.filter gQx,Ab P I T:=by
  have h:=e0 V W (EE l s) Support (fun _ _ S O=>O.mono S) (fun _ _ S O=>O.trans (eb d (yJ 0 U) S));apply ur _ h;simpa only[Support,uu,zu,uv] using us K J H G
 have E:(∑T∈P.powerset.filter Bad,Ab P I T)<=Q ((Q 1-1)*(∑p∈P,Ar I p)-countCap):=by
  simpa only[zu] using NS V W Bad 1 countCap (fun T _ d9=>by dsimp[Bad] at d9;linarith)
 have B:=Mv P.powerset (Ab P I) gQx Bad (fun T _=>(A8 V W T).le);have M:=(sub_le_sub F E).trans B
 have A:P.powerset.filter (fun T=>gQx T∧¬Bad T)=P.powerset.filter (DS l s d threshold U countCap):=by
  ext T;simp only[zH,gQx,Support,Bad,DS,not_lt,and_assoc]
 rw[A] at M;exact M
def Ct(k:N):R:=Aj k+Aq k*(2:R)^k
def Bv(s:N):D:=Af (Aj (o s)) (Ct (o s))
def Dq(k:N):R:=Aj k/1000
lemma Lk{k:N}(Y:0<k):0<Aj k:=by
 unfold Aj;positivity
lemma HR(k:N):(k:R)<=Aj k:=by
 by_cases Y:k=0
 · simp[Y,Aj]
 have X:(1:R)<=k:=mod_cast ww Y;have W:(1:R)<=(k:R)^2:=uo X;have V:=ua W (yK (α:=R) k);unfold Aj;nlinarith
lemma Ll:zg Aj zc zc:=x2 HR uE
lemma Qo{k:N}(X:0<k):Aq k<=Aj k:=by
 have Y:(1:R)<=k:=mod_cast X;have W:(1:R)<=(k:R)^2:=uo Y;have V:=ua Y (uk (k:R));unfold Aq Aj;nlinarith
lemma E4(k:N):Aj k<=Ct k:=by
 unfold Ct;exact xr (ue (BK k).le (by positivity))
lemma Qw{k:N}(Y:0<k):Ct k<=Aj k*(2:R)^(k+1):=by
 have X:=Lk Y;have W:(1:R)<=2^k:=uo (by norm_num)
 have V:=ua W X.le;have U:=ub (Qo Y) (show (0:R)<=2^k by positivity)
 unfold Ct;rw[zw];nlinarith
lemma Qv:∀ᶠ k:N in zc,2*Aj k<=Ct k:=by
 filter_upwards[Qu,u9 0] with k Y X
 have W:CS k<=k:=by
  apply Nat.ceil_le.mpr;exact sqrt_le_self_iff.mpr (wa (by exact_mod_cast X))
 have V:(2:R)^CS k<=2^k:=um (by norm_num) W
 have h:=(ug (BK k)).mp (Y.trans V);unfold Ct;nlinarith
lemma E5(s:N):∀p∈Bv s,p.Prime:=fun _ Y=>(As.mp Y).1
lemma S3(s:N):BV s⊆Bv s:=by
 intro p Y;change p∈Ap (Aj (o s)) (Aq (o s)) (o s) at Y;rw[B1 (BK _)] at Y;obtain⟨Y,X,W⟩:=As.mp Y;apply As.mpr;exact⟨Y,(lt_add_of_pos_right _ (BK _)).trans X,W⟩
lemma QC{I:R}(E:1<=I)(O:I<=2):∀ᶠ s:N in zc,(∑p∈Bv s,Ar I p)<=6*(o s:R):=by
 have M:=(Ll.comp B7).eventually_ge_atTop (2*Ao);filter_upwards[M] with s L
 let k:=o s;let A:=Aj k;let X:=Ct k;have V:0<k:=AH s;have K:(1:R)<=k:=mod_cast V;have W:0<A:=Lk V;have U:A<=X:=E4 k;have J:0<X:=W.trans_le U;have T:Z (2:R)<=1:=by linarith[log_two_lt_d9]
 have H:Z 2<=A:=T.trans (K.trans (HR k));have G:X/A<=(2:R)^(k+1):=(ug W).mpr (by simpa only[uv] using Qw V)
 have S:=uX (up J W) G;rw[uZ] at S;have d9:2*Ao/A<=1:=(uD W).mpr L;have B:=(yE.mp (FW H U)).2
 have z:A7 A X<=((k:R)+1)*Z 2+1:=by
  push_cast at S;linarith
 have y:(∑p∈Bv s,Ar I p)<=2*A7 A X:=by
  rw[show A7 A X=∑p∈Bv s,1/(p:R) from rfl,uQ];apply uI;intro p F;have P:(0:R)<p:=mod_cast (E5 s p F).pos;unfold Ar
  calc
   _<=I/p:=ud (by linarith) P (by linarith)
   _<=2/p:=uc O P.le
   _=_:=by ring
 have x:=ua T (by positivity:0<=(k:R)+1)
 nlinarith
lemma SN{I:R}(X:1< I*Z 2)(U:I<=2):AE I<=1:=by
 have T:0<Z (2:R):=uU (by norm_num)
 have W:0< I:=by nlinarith
 have V:Z (2:R)<=1:=by linarith[log_two_lt_d9]
 have S:=ua V W.le;have P:0<=Z (I*Z 2):=uV X.le;unfold AE;linarith
section
open Finset Filter Real Asymptotics
open scoped Topology Classical
open MeasureTheory
def zSums (T:ze N):ze R:=T.powerset.image (fun U:ze N=>∑p∈U,Z (p:R))
def zSets (T:ze N)(d L:R):ze (ze R):=(zSums T).powerset.filter
 (fun S=>(∀x∈S,x+d<=L)∧∀x∈S,∀y∈S,x≠y->d < |x-y|)
def zzV (T:ze N)(d L:R):R:=((zSets T d L).sup card:N)*d
lemma zHi {T:ze N}{S:ze R}{d L:R}(hd:0<=d)(h:S∈zSets T d L):
 (S.card:R)*d<=zzV T d L:=ub (Nat.cast_le.mpr (le_sup (f:=card) h)) hd
lemma zLo (T:ze N){d L:R}(hd:d<=L):
 ∃S∈zSets T d L,S.Nonempty∧zzV T d L=S.card*d:=by
 have hz:({0}:ze R)∈zSets T d L:=by
  have h:0∈zSums T:=yq.mpr ⟨∅,by simp,by simp⟩
  simp[zSets,h,hd]
 obtain⟨S,h,e⟩:=exists_max_image (zSets T d L) card ⟨_,hz⟩;have E:(zSets T d L).sup card=S.card:=le_antisymm (Finset.sup_le_iff.mpr e) (le_sup h);exact⟨S,h,card_pos.mp (by simpa using e _ hz),by rw[zzV,E]⟩
lemma zUp {T U:ze N}{d L M:R}(h:0<=d)(a:d<=L)(b:L<=M)(s:T⊆U):
 zzV T d L<=zzV U d M:=by
 obtain⟨S,w,_,e⟩:=zLo T a;obtain⟨i,j,k⟩:=zH.mp w;rw[e];refine zHi h (zH.mpr ⟨ym.mpr ?_,fun x hx=>(j x hx).trans b,k⟩);intro x hx;obtain⟨V,t,rfl⟩:=yq.mp (ym.mp i hx);exact yq.mpr ⟨V,ym.mpr ((ym.mp t).trans s),rfl⟩
lemma zVol (T:ze N){d L:R}(h:0<=d)(a:d<=L):
 zzV T d L<=zh.real (Ag T d∩Set.Icc 0 L):=by
 obtain⟨S,w,_,e⟩:=zLo T a;obtain⟨i,j,k⟩:=zH.mp w
 have E:zh.real (⋃x∈S,Set.Icc x (x+d))=S.card*d:=by
  rw[measureReal_biUnion_finset (h:=fun _ _=>xU.measure_ne_top)]
  · simp[Real.volume_real_Icc,h,zL]
  · intro x hx y hy n
    apply Set.disjoint_left.mpr;rintro z ⟨u,v⟩ ⟨ll9,m⟩;exact (k x hx y hy n).not_ge (yE.mpr ⟨by linarith,by linarith⟩)
  exact fun _ _=>uF
 rw[e,←E];apply vb _ (vc Set.inter_subset_left (Gz T d).measure_ne_top);intro y hy;obtain⟨x,hx,lo,hi⟩:=Set.mem_iUnion₂.mp hy;obtain⟨U,t,rfl⟩:=yq.mp (ym.mp i hx);exact⟨DN.mpr ⟨U,ym.mp t,lo,hi⟩,(uN fun p _=>xG p).trans lo,hi.trans (j _ hx)⟩
def zLoss (S:ze R)(d:R)(p:N):ze R:=
 S.filter (fun x=>∃y∈S,|y-(x+Z p)|<=d)
lemma zDouble {T:ze N}{S:ze R}{p:N}{d L M:R}(hd:0<=d)(w:S∈zSets T d L)
 (hp:p∉T)(hm:L+Z p<=M):
 ((S.card:R)+(S.card-(zLoss S d p).card:R))*d<=zzV (T∪{p}) d M:=by
 let f:=fun x:R=>x+Z p;let B:=S \ zLoss S d p;obtain⟨i,j,k⟩:=zH.mp w
 have g:∀x∈B,∀y∈S,d < |y-f x|:=by
  intro x hx y hy;exact uB fun h=>(mem_sdiff.mp hx).2 (zH.mpr ⟨(mem_sdiff.mp hx).1,y,hy,h⟩)
 have u:zm S (B.image f):=by
  apply disjoint_left.mpr;intro y hy v;obtain⟨x,hx,rfl⟩:=yq.mp v;exact (not_lt.mpr hd) (by simpa using g x hx _ hy)
 have e:((S∪B.image f).card:R)=S.card+(S.card-(zLoss S d p).card:R):=by
  rw[card_union_of_disjoint u,yc _ (show Function.Injective f from fun _ _ h=>add_right_cancel h),show B.card=S.card-(zLoss S d p).card from card_sdiff_of_subset (show zLoss S d p⊆S from zV _ _)];rw[Nat.cast_add,Nat.cast_sub (xl (show zLoss S d p⊆S from zV _ _))]
 rw[←e];apply zHi hd;refine zH.mpr ⟨ym.mpr ?_,?_,?_⟩
 · intro x hx
   rcases yw.mp hx with ll9|ll9
   · obtain⟨U,t,rfl⟩:=yq.mp (ym.mp i ll9)
     exact yq.mpr ⟨U,ym.mpr ((ym.mp t).trans subset_union_left),rfl⟩
   obtain⟨y,b,rfl⟩:=yq.mp ll9;obtain⟨U,t,rfl⟩:=yq.mp (ym.mp i (mem_sdiff.mp b).1);refine yq.mpr ⟨insert p U,ym.mpr (insert_subset (by simp) ((ym.mp t).trans subset_union_left)),?_⟩
   rw[xp (fun h=>hp (ym.mp t h)),add_comm]
 · intro x hx
   rcases yw.mp hx with ll9|ll9
   · linarith[j _ ll9,xG p]
   obtain⟨y,b,rfl⟩:=yq.mp ll9;unfold f;linarith[j _ (mem_sdiff.mp b).1]
 intro x hx y hy n;rcases yw.mp hx with ll9|ll9 <;> rcases yw.mp hy with r|r
 · exact k x ll9 y r n
 · obtain⟨z,b,rfl⟩:=yq.mp r;exact g z b x ll9
 · obtain⟨z,b,rfl⟩:=yq.mp ll9;rw[abs_sub_comm];exact g z b y r
 obtain⟨z,b,rfl⟩:=yq.mp r;obtain⟨a,c,rfl⟩:=yq.mp ll9;simpa [f] using k a (mem_sdiff.mp c).1 z (mem_sdiff.mp b).1 (fun e=>n (zy f e))
lemma zHits (S:ze R){d d9 H:R}(hd:1<=d)(hD:Z 2<=d9):
 (∑p∈Af d9 H,1/(p:R)*((zLoss S d p).card:R))<=
 (S.card:R)*(S.card:R)*((3+2*Ao)*d/d9):=by
 let P:=Af d9 H;let rR:=fun (x y:R)(p:N)=>y-x-d<=Z p∧Z p<=y-x-d+2*d;let w:=fun p:N=>1/(p:R)
 calc
  _ <= ∑p∈P,∑x∈S,∑y∈S,if rR x y p then w p else 0:=by
   apply uI;intro p _;have wp:0<=w p:=by unfold w;positivity
   rw[show 1/(p:R)*((zLoss S d p).card:R)=∑_x∈zLoss S d p,w p by rw[zL,uy,uv]]
   refine ur (uI ?_) (uJ (zV _ _) (fun _ _ _=>uN fun _ _=>by split <;> simp[wp]))
   intro x hx;obtain⟨_,y,hy,hy'⟩:=zH.mp hx;have hr:rR x y p:=by unfold rR;constructor <;> linarith[yE.mp hy']
   exact (zn hr).symm.le.trans (xb (f:=fun y=>if rR x y p then w p else 0) (fun _ _=>by split <;> simp[wp]) hy)
  _ <= ∑_x∈S,∑_y∈S,(3+2*Ao)*d/d9:=by
   rw[zE];apply uI;intro x _;rw[zE];apply uI;intro y _;rw[←uR];exact (dq (u:=y-x-d) (b:=H) hD (show 0<=2*d by linarith)).trans (uc (by nlinarith[C2]) (by linarith[log_two_gt_d9]))
  _ = _:=by simp only[zL,uy];ring

lemma zGood {A d9 C d j v u r h:R}(hj:1<=j)(hj':j<=2)
 (hD:Z 2<=d9)(hh:0<h)(hr:r<h)(h0:0< r)
 (he:v*h<=Q (-(5*(Q h-1)))*j*r)
 (hs:8*Ao<=(Q h-1)*d9)(ht:2*Ao/d9<=(h-r)/2)
 (hu:0<u)(hu':u<Z 2)(hd:1<=d)(hc:d<=C*d9)
 (hm:C*d9+Q h*d9<=C*(Q h*d9))
 {T:ze N}(w:T⊆Af A d9)
 (hw:(3+2*Ao)*zzV T d (C*d9)<=(h-r)/2*(2-Q u)*d9):
 ∃G⊆Af d9 (Q h*d9),v*h<=∑p∈G,Ab (Af d9 (Q h*d9)) j {p} ∧
 ∀p∈G,Q u*zzV T d (C*d9)<=zzV (T∪{p}) d (C*(Q h*d9)):=by
 let H:=Q h*d9;let P:=Af d9 H;have hj0:0<j:=by linarith
 have d0:0<d:=by linarith
 have D0:0<d9:=by linarith[log_two_gt_d9]
 have q9:1<Q h:=one_lt_exp_iff.mpr hh;have co:0<2-Q u:=by linarith[(xx (by norm_num:(0:R)<2)).mp hu']
 obtain⟨S,mem,n,e⟩:=zLo T hc;have cp:0<(S.card:R):=by exact_mod_cast card_pos.mpr n
 let b:=(2-Q u)*S.card;let G:=P.filter (fun p=>((zLoss S d p).card:R)<b);refine⟨G,zV _ _,?_,?_⟩
 · have cut:(∑p∈P with b<=((zLoss S d p).card:R),1/(p:R))<=(h-r)/2:=by
    refine (JI P (fun p=>1/(p:R)) (fun p=>((zLoss S d p).card:R)) (uq co cp) (fun _ _=>by positivity) (fun _ _=>by positivity)).trans ?_
    apply (ug (uq co cp)).mpr;refine (zHits S hd hD).trans ?_;rw[←ut];apply (ug D0).mpr;rw[e] at hw;linarith only[ub hw cp.le]
   have mass:r<=∑p∈G,1/(p:R):=by
    have m:=(yE.mp (FW hD (show d9<=H from x3 D0.le q9.le))).1;rw[show H/d9=Q h by unfold H;field_simp,zU] at m
    have a:=yj P (fun p=>b<=((zLoss S d p).card:R)) (fun p=>1/(p:R));simp only[not_le] at a;change _ + (∑p∈G,1/(p:R))=A7 d9 H at a;linarith
   have ll9:Q (-(5*(Q h-1)))<=Ab P j ∅:=by
    rw[Kw (NE _ _) hj0];apply yk.mpr;apply neg_le_neg;simpa only[add_sub_cancel] using db hj hj' hD (yC.mpr q9) hs
   refine he.trans ((us (ub ll9 hj0.le) mass h0.le (ue (A8 (NE _ _) hj0 _).le hj0.le)).trans ?_);rw[uQ];apply uI;intro p hp;have hp':p∈P:=(zH.mp hp).1;rw[Kx (NE _ _) (singleton_subset_iff.mpr hp') j,prod_singleton,uw,z2];have pp:(1:R)<p:=by exact_mod_cast (As.mp hp').1.one_lt
   exact ua (ud hj0.le (by linarith) (by linarith)) (A8 (NE _ _) hj0 _).le
 intro p hp;obtain⟨i,ll9⟩:=zH.mp hp;obtain⟨_,a,b'⟩:=As.mp i;refine ur ?_ (zDouble d0.le mem (fun t=>a.not_ge (As.mp (w t)).2.2) (ur (add_le_add_right b' _) hm));rw[e,←uw];apply ub _ d0.le;unfold b at ll9;linarith

def zPot (a d9 X:R):R:=Q (a*Z (d9/X))
lemma zPos (T:ze N){d L:R}(h:0<d)(ll9:d<=L):d<=zzV T d L:=by
 obtain⟨S,_,n,e⟩:=zLo T ll9;rw[e];exact x3 h.le (by exact_mod_cast card_pos.mpr n)
lemma zStep {d9 X Y h u a:R}(ha:0<a)(d:0<d9)(x:0<X)(hy:Q u*X<=Y):
 zPot a (Q h*d9) Y<=Q (-(a*u))*Q (a*h)*zPot a d9 X:=by
 have p:=uq (u1 u) x;unfold zPot;rw[←u4,←u4];apply yk.mpr;refine (ua (uX (up (by positivity) (p.trans_le hy)) (ud (by positivity) p hy)) ha.le).trans_eq ?_
 rw[uY (by positivity) p.ne',uW (by positivity) d.ne',uW (by positivity) x.ne',uY d.ne' x.ne',zU,zU]
 ring
lemma zDrop {P G:ze N}{j x y b:R}(F:ze N->R)
 (H:∀p∈P,p.Prime)(hj:0<j)(s:G⊆P)(m:b<=∑p∈G,Ab P j {p})
 (ll9:y<=x)(h:∀T∈P.powerset,F T<=x)(g:∀p∈G,F {p}<=y):
 (∑T∈P.powerset,Ab P j T*F T)<=x-b*(x-y):=by
 have u:(∑T∈P.powerset,Ab P j T*(x-F T))≥b*(x-y):=by
  refine (ub m (yD.mpr ll9)).trans ?_;rw[sum_mul];let f:=fun p:N=>({p}:ze N)
  have sub:G.image f⊆P.powerset:=by
   intro U hu;obtain⟨p,hp,rfl⟩:=yq.mp hu;exact ym.mpr (singleton_subset_iff.mpr (s hp))
  refine ur ?_ (uJ sub (fun t ht _=>ue (A8 H hj _).le (yD.mpr (h _ ht))));rw[xk (show Set.InjOn f G from fun _ _ _ _ e=>singleton_injective e)];exact uI fun p hp=>ua (sub_le_sub_left (g p hp) _) (A8 H hj _).le
 simp only[mul_sub,uS,←sum_mul,Fp H hj,zu] at u;linarith
def zPhi (a d C d9:R)(T:ze N):R:=zPot a d9 (zzV T d (C*d9))
lemma zLocal {A d9 C d j v u r h a K:R}(hj:1<=j)(hj':j<=2)
 (hD:Z 2<=d9)(hh:0<h)(hr:r<h)(h0:0< r)
 (he:v*h<=Q (-(5*(Q h-1)))*j*r)
 (hs:8*Ao<=(Q h-1)*d9)(ht:2*Ao/d9<=(h-r)/2)
 (hu:0<u)(hu':u<Z 2)(hd:1<=d)(hc:d<=C*d9)
 (hm:C*d9+Q h*d9<=C*(Q h*d9))(ha:0<a)
 (k:Q h*(3+2*Ao)<=K*((h-r)/2*(2-Q u)))(kp:0<K)
 {T:ze N}(w:T⊆Af A d9):
 (∑U∈(Af d9 (Q h*d9)).powerset,Ab (Af d9 (Q h*d9)) j U*zPhi a d C (Q h*d9) (T∪U))<=
 Q (a*h+v*h*(Q (-(a*u))-1))*zPhi a d C d9 T+Q (a*Z K):=by
 let X:=zzV T d (C*d9);let H:=Q h*d9;let P:=Af d9 H;have hj0:0<j:=by linarith
 have d0:0<d:=by linarith
 have D0:0<d9:=by linarith[log_two_gt_d9]
 have hp:0<H:=by unfold H;positivity
 have xp:0<X:=d0.trans_le (zPos T d0 hc);have mono (U:ze N):X<=zzV (T∪U) d (C*H):=zUp d0.le hc (by change C*d9+H<=C*H at hm;linarith) subset_union_left
 have po:0<zPhi a d C d9 T:=u1 _;by_cases hw:(3+2*Ao)*X<=(h-r)/2*(2-Q u)*d9
 · obtain⟨G,s,b,g⟩:=zGood hj hj' hD hh hr h0 he hs ht hu hu' hd hc hm w hw
   let B:=Q (a*h)*zPhi a d C d9 T;let F:=fun U=>zPhi a d C H (T∪U);have BP:0<B:=by unfold B;positivity
   have e:Q (-(a*u))*B<=B:=mul_le_of_le_one_left BP.le (yI.mpr (by nlinarith))
   have ll9:∀U∈P.powerset,F U<=B:=by
    intro U _;simpa [B,F,zPhi,H] using zStep (h:=h) (u:=0) ha D0 xp (show Q 0*X<=zzV (T∪U) d (C*H) by simpa using mono U)
   have y:∀p∈G,F {p}<=Q (-(a*u))*B:=by
    intro p i;exact (zStep (h:=h) ha D0 xp (g p i)).trans_eq (uw _ _ _)
   refine (zDrop F (NE _ _) hj0 s b e ll9 y).trans ?_;rw[u4];have z90:=ub (xz (v*h*(Q (-(a*u))-1))) BP.le;unfold B at *
   linarith only[z90,u1 (a*Z K)]
 have z:H<=K*X:=by
  apply le_of_mul_le_mul_right _ (show 0<3+2*Ao by linarith[C2])
  unfold H;nlinarith only[ub k D0.le,ua (le_of_not_ge hw) kp.le]
 have lim:∀U∈P.powerset,zPhi a d C H (T∪U)<=Q (a*Z K):=by
  intro U _;exact yk.mpr (ua (uX (up hp (xp.trans_le (mono U))) ((ug (xp.trans_le (mono U))).mpr (z.trans (ua (mono U) kp.le)))) ha.le)
 refine (uI (s:=P.powerset) (fun U i=>ua (lim U i) (A8 (NE d9 H) hj0 U).le)).trans ?_;rw[←sum_mul,Fp (NE _ _) hj0,zu];exact ya (by positivity)

lemma zChain {A q j M rR B:R}(hj:0<j)(hA:0<A)(hq:1< q)
 (hR:0< rR)(hM:rR*M+B<=M)(F:R->ze N->R)(base:F A ∅<=M)
 (step:∀d9:R,A<=d9->∀T⊆Af A d9,
  (∑U∈(Af d9 (q*d9)).powerset,Ab (Af d9 (q*d9)) j U*F (q*d9) (T∪U))<=rR*F d9 T+B)
 (n:N):
 (∑T∈(Af A (A*q^n)).powerset,Ab (Af A (A*q^n)) j T*F (A*q^n) T)<=M:=by
 induction n with
 | zero=>
  have e:Af A A=∅:=by ext;rw[As];simp
  simpa [e,Ab,Ak,AJ] using base
 | succ n ih=>
  let d9:=A*q^n;let P:=Af A (q*d9);let L:=Af A d9;have da:A<=d9:=xB hA.le (uo hq.le);have ge:d9<=q*d9:=x3 (hA.le.trans da) hq.le
  have sub:L⊆P:=by
   intro p hp;obtain⟨i,ll9,k⟩:=As.mp hp;exact As.mpr ⟨i,ll9,k.trans ge⟩
  have e:P \ L=Af d9 (q*d9):=by
   ext p;simp only[P,L,Finset.mem_sdiff,As];grind
  rw[show A*q^(n+1)=q*d9 by unfold d9;ring]
  let G:=fun T U=>Ab L j T*(Ab (P \ L) j U*F (q*d9) (T∪U))
  calc
   _ = ∑T∈P.powerset,G (T∩L) (T \ L):=by
    apply uH rfl;intro T _;dsimp only[G];rw[←uw (Ab L j _),←IF sub,union_comm,sdiff_union_inter]
   _ = _:=Ot sub G
   _ <= ∑T∈L.powerset,Ab L j T*(rR*F d9 T+B):=by
    apply uI;intro T ht;unfold G;rw[←uQ,e];exact ua (step d9 da T (ym.mp ht)) (A8 (NE _ _) hj _).le
   _ = rR*(∑T∈L.powerset,Ab L j T*F d9 T)+B:=by
    simp only[mul_add,uP,←sum_mul];rw[show (∑T∈L.powerset,Ab L j T)=1 from Fp (NE _ _) hj,zu,uQ];congr 1
    exact uH rfl fun _ _=>xs _ _ _
   _ <= _:=ur (add_le_add_left (ua ih hR.le) _) hM

lemma zWindow {j:R}(hj:1<=j)(hj':j<=2)(J:1<j*Z 2):
 ∃c:R,0<c∧∃C:R,0<C∧∃A0:R,0<A0∧
 ∀A:R,A0<=A->∀X:R,2*A<=X->∀d:R,(1/1000)*A<=d->d<=(1/1000)*A->
 ∀P:ze N,(∀p∈P,p.Prime)->Af A X⊆P->
 (1:R)/2<=∑T∈P.powerset.filter (fun T=>c*X<=zh.real (Ag T d∩Set.Icc 0 (C*X))),Ab P j T:=by
 have jp:0<j:=by linarith
 obtain⟨u,u1',ul⟩:=exists_between (show 1/j<Z 2 from (ui jp).mpr (by linarith))
 have up':0<u:=(up yH jp).trans u1';obtain⟨v,v1,vj⟩:=exists_between (show 1/u<j from (ui up').mpr (by linarith[(ui jp).mp u1']))
 obtain⟨Y,Yp,z⟩:=Vp (up yH up') v1;let a:=Y/u;have ap:0<a:=up Yp up';have va:0<v:=(up yH up').trans v1;obtain⟨w,wl,wh⟩:=exists_between (show v/j<1 from (ui jp).mpr (by linarith))
 have wp:0<w:=(up va jp).trans wl;have ee:Continuous (fun h:R=>Q (-(5*(Q h-1)))*j*w):=by fun_prop
 have nn:∀ᶠ x:R in 𝓝[>] (0:R),0<x:=self_mem_nhdsWithin
 have loc:zg (fun h:R=>Q (-(5*(Q h-1)))*j*w) (𝓝[>] (0:R)) (𝓝 (j*w)):=by
  have t:= (ee.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:R)));simpa using t
 obtain⟨h,hh,hv⟩:=(nn.and (loc.eventually_const_lt (show v<j*w by linarith[(ui jp).mp wl]))).exists
 change 0<h at hh;let q:=Q h;have hq:1< q:=one_lt_exp_iff.mpr hh;have qp:0< q:=by linarith
 let r:=w*h;have rp:0< r:=uq wp hh;have rh:r<h:=mul_lt_of_lt_one_left hh wh;let rR:=Q (a*h+v*h*(Q (-(a*u))-1))
 have rr:rR<1:=by
  have o9:=exp_lt_one_iff.mp z;rw[show Y*(1/u)=a by unfold a;ring] at o9
  apply exp_lt_one_iff.mpr;rw[show a*u=Y from xO _ up'.ne'];linarith only[mul_neg_of_pos_of_neg hh o9]
 let C:=q/(q-1);have cg:1<=C:=(uh (by linarith:0< q-1)).mpr (by linarith)
 have cp:0<C:=by linarith
 let K:=q*(3+2*Ao)/((h-r)/2*(2-Q u));have ep:0<(h-r)/2*(2-Q u):=uq (xf (yC.mpr rh)) (by linarith[(xx (by norm_num:(0:R)<2)).mp ul])
 have kp:0<K:=up (uq qp (by linarith[C2])) ep
 let B:=Q (a*Z K);let M:=max (Q (a*Z 1000)) (B/(1-rR));have mp:0<M:=(u1 _).trans_le (uA _ _);have mb:rR*M+B<=M:=by linarith[(ug (by linarith:0<1-rR)).mp (show B/(1-rR)<=M from uz _ _)]
 let L:=Q (Z (2*M)/a);have lp:0<L:=u1 _;obtain⟨A0,h1,h2,h3⟩:=((u8 (1000:R)).and ((u8 (8*Ao/(q-1))).and (u8 (2*Ao/((h-r)/2))))).exists;refine⟨1/(q*L),by positivity,C,cp,A0,by linarith,?_⟩
 intro A ha X hx d lo hi P p s;have hA:0<A:=by linarith
 have hd:1<=d:=by linarith
 have d0:0<d:=by linarith
 have hc:∀d9:R,A<=d9->d<=C*d9:=fun d9 e=>ur (by linarith:d<=d9) (x3 (by linarith) cg)
 obtain⟨n,i,k⟩:=exists_nat_pow_near (show 1<=X/A from (uh hA).mpr (by linarith)) hq
 let d9:=A*q^n;have da:A<=d9:=xB hA.le (uo hq.le);have dx:d9<=X:=by unfold d9;rw[uv];exact (uh hA).mp i
 have e:X< q*d9:=by
  have y:=(ui hA).mp k;rw[zw] at y;unfold d9;linarith
 have dp:0<d9:=by linarith
 have base:zPhi a d C A ∅<=M:=by
  refine ur ?_ (uA _ _);have pos:=zPos ∅ d0 (hc A zo);exact yk.mpr (ua (uX (up hA (d0.trans_le pos)) ((ug (d0.trans_le pos)).mpr (by linarith))) ap.le)
 have avg:(∑T∈(Af A d9).powerset,Ab (Af A d9) j T*zPhi a d C d9 T)<=M:=by
  apply zChain jp hA hq (show 0< rR from u1 _) mb _ base _ n;intro z90 Zg T t;have zp:0<z90:=by linarith
  refine zLocal hj hj' (by linarith[log_two_lt_d9]) hh rh rp ?_ ?_ ?_ up' ul hd (hc z90 Zg) ?_ ap ?_ kp t
  · unfold r
    exact (ub hv.le hh.le).trans_eq (by ring)
  · have ll9:=(ug (yC.mpr hq)).mp (h2.trans (ha.trans Zg))
    rw[uv z90] at ll9;exact ll9
  · apply (ug zp).mpr
    linarith[(ug (xf (yC.mpr rh))).mp (h3.trans (ha.trans Zg))]
  · have ll9:C*(q-1)=q:=xO _ (by linarith)
    change C*z90+q*z90<=C*(q*z90);linarith only[zy (fun b=>b*z90) ll9]
  · exact (xO (q*(3+2*Ao)) ep.ne').symm.le
 let F:=fun T=>1/(q*L)*X<=zh.real (Ag T d∩Set.Icc 0 (C*X))
 have sub:Af A d9⊆P:=by
  intro t ht;obtain⟨ll9,y,f⟩:=As.mp ht;exact s (As.mpr ⟨ll9,y,f.trans dx⟩)
 refine ur ?_ (ft p sub jp F (fun _ _ st h=>h.trans (eb d _ st)))
 have bad:(∑T∈(Af A d9).powerset.filter (fun T=>¬F T),Ab (Af A d9) j T)<=1/2:=by
  have pos:0<2*M:=by positivity
  refine ur ?_ ((JI (Af A d9).powerset (Ab (Af A d9) j) (zPhi a d C d9) pos (fun _ _=>(A8 (NE A d9) jp _).le) (fun _ _=>(u1 _).le)).trans ((ug pos).mpr (by linarith)))
  apply uJ _ (fun _ _ _=>(A8 (NE _ _) jp _).le);intro T ht;obtain⟨i,b⟩:=zH.mp ht;refine zH.mpr ⟨i,?_⟩;have o9:zzV T d (C*d9)<1/(q*L)*X:=(zVol T d0.le (hc d9 da)).trans_lt (lt_of_le_of_lt (vb (Set.inter_subset_inter Set.Subset.rfl (Set.Icc_subset_Icc zo (ua dx cp.le))) (vc Set.inter_subset_left (Gz T d).measure_ne_top)) (uB b));have zp:=d0.trans_le (zPos T d0 (hc d9 da))
  have y:L<=d9/zzV T d (C*d9):=by
   field_simp at o9;apply (uh zp).mpr;apply le_of_mul_le_mul_left _ qp;linarith
  exact (u0 pos).mp (((ug ap).mp ((xw (up dp zp)).mpr y)).trans_eq (uv _ _))
 have g:=yj (Af A d9).powerset F (Ab (Af A d9) j);rw[Fp (NE _ _) jp] at g;linarith

end
lemma QE{l I:R}(M:0<l)(L:l<=Z 2)(S:1< I*Z 2)(P:1<=I)(V:I<=2):∃c:R,0<c∧∃C:R,0<C∧∀X:R,0<X->∀ᶠ s:N in zc,Q (-(AE I+X)*(o s:R))<=∑T∈(Bv s).powerset.filter (DS l s (Dq (o s)) (c*Ct (o s)) (C*Ct (o s)) (18*o s)),Ab (Bv s) I T:=by
 obtain⟨c,K,C,J,A0,_hA0,H⟩:=zWindow P V S;refine⟨c,K,C,J,?_⟩;intro X O;let e:=min (X/2) (1/2:R);have G:0<e:=lt_min (xf O) (by norm_num)
 have F:e<=X/2:=xy _ _;have q:e<=1/2:=xI _ _;have o9:=SN S V;have E:0< I:=by linarith
 filter_upwards[S8 M L P V G,QC P V,(Ll.comp B7).eventually_ge_atTop A0,B7.eventually Qv,Cv.eventually_ge_atTop (Z 4),Cv.eventually_ge_atTop (2*Z 4/X)] with s n d9 B A m z
 let k:=o s;have U:(0:R)<=k:=yK _
 have y:=H (Aj k) B (Ct k) A (Dq k) (by simp only[Dq];ring_nf;rfl)
  (by simp only[Dq];ring_nf;rfl)
  (Bv s) (E5 s) Subset.rfl
 have x:=TG (E5 s) E (S3 s) y (l:=l) (countCap:=18*k);have w:Q 1-1<=(2:R):=by linarith[exp_one_lt_three]
 have v:0<=Q 1-1:=by linarith[u1 1,exp_one_gt_two]
 have u:Q ((Q 1-1)*(∑p∈Bv s,Ar I p)-18*k)<=(1/4:R)*Q (-(AE I+e)*k):=by
  have ll9:=ua d9 v;have j:=ub w (show (0:R)<=6*k by positivity)
  have t:(Q 1-1)*(∑p∈Bv s,Ar I p)-18*k<=-Z 4-(AE I+e)*k:=by
   have i:=ub (show AE I+e<=2 by linarith) U
   dsimp[k] at U ⊢;nlinarith
  calc
   _<=Q (-Z 4-(AE I+e)*k):=yk.mpr t
   _=_:=by rw[sub_eq_add_neg,u4,zM,u3 (by norm_num)];norm_num;ring
 have r:Q (-(AE I+X)*k)<=(1/4:R)*Q (-(AE I+e)*k):=by
  have h:=(ug O).mp z;have g:=ub F U
  calc
   _<=Q (-Z 4-(AE I+e)*k):=yk.mpr (by dsimp[k] at*;nlinarith)
   _=_:=by rw[sub_eq_add_neg,u4,zM,u3 (by norm_num)];norm_num;ring
 dsimp[k] at u r x;linarith
def Ae(s:N):N:=8*Ac s
def Ah(s:N):R:=Aj (o s)+Aq (o s)*(2:R)^o s
lemma Jg(s:N):0<Ae s:=Nat.mul_pos (by norm_num) (B6 s)
lemma R3:zg Ae zc zc:=by
 apply x2 (fun s=>?_) El;unfold Ae;omega
lemma R4(s:N):2*Ae s<=o s:=by
 have Y:=B6 s
 have X:16<=2^(4*Ac s):=by
  calc
   16=2^(4:N):=by norm_num
   _<=_:=wY (by norm_num) (by omega)
 unfold Ae o AF;nlinarith
lemma R0(s:N):o s<=2^Ae s:=by
 have Y:=(Ac s).lt_two_pow_self.le
 calc
  o s<=2^Ac s*2^(4*Ac s):=wl _ Y
  _=2^(5*Ac s):=by rw[←zJ];congr 1;omega
  _<=_:=wY (by norm_num) (by unfold Ae;omega)
lemma R2:zg (fun s=>(Ae s:R)^2/o s) zc (𝓝 0):=by
 convert H9.const_mul 64 using 1<;>
  simp only[Ae,yY,yT,z5,zl]
 ring
lemma HY(Y:N):zg (fun s=>((Ae s+Y+1:N):R)^2/o s) zc (𝓝 0):=by
 have X:=H9.const_mul (((Y:R)+9)^2);simp only[zl] at X;apply xA (fun _=>by positivity) (fun s=>?_) X
 have U:(1:R)<=Ac s:=mod_cast B6 s
 have W:((Ae s+Y+1:N):R)<=((Y:R)+9)*Ac s:=by
  simp only[Ae,yZ,yY,yT,yW];nlinarith[yK (α:=R) Y]
 have V:=ul (by positivity:(0:R)<=((Ae s+Y+1:N):R)) W 2
 exact (uc V (yK _)).trans_eq (by ring)
lemma RX(C:R)(Y:N){X:R}(V:0<X):∀ᶠ s in zc,Q (-X*o s)<=Q (-C*((Ae s+Y+1:N):R)^2):=by
 have W:=(HY Y).const_mul C;simp only[zl] at W;filter_upwards[W.eventually_lt_const V] with s U
 have T:(0:R)< o s:=mod_cast AH s
 have S:C*((Ae s+Y+1:N):R)^2<X*o s:=by
  apply (ui T).mp;simpa only[ut] using U
 exact yk.mpr (by linarith)
lemma RY(E:R):zg (fun s=>(Ae s:R)*E/(o s:R)^3) zc (𝓝 0):=by
 have X:zg (fun s=>(Ae s:R)/(o s:R)^3) zc (𝓝 0):=by
  apply xA (fun _=>by positivity) (fun s=>?_) R2
  have W:(1:R)<=o s:=mod_cast AH s;have T:(1:R)<=Ae s:=mod_cast Jg s;apply (ux (by positivity) (by positivity)).mpr
  have V:(o s:R)<=(o s:R)^3:=by
   simpa only[pow_one] using um W (by norm_num:1<=(3:N))
  have U:(Ae s:R)<=(Ae s:R)^2:=by nlinarith
  exact us U V (by positivity) (by positivity)
 have Y:=X.mul_const E;simp only[xg] at Y;apply Y.congr';exact yX (fun s=>by ring)
lemma RZ{Y:R}(X:0<Y):∀ᶠ s in zc,(Ae s:R)*(32*Ad)<=Y*(o s:R)^3:=by
 filter_upwards[(RY (32*Ad)).eventually_lt_const X] with s W
 have V:(0:R)< o s:=mod_cast AH s;exact ((ui (by positivity:(0:R)<(o s:R)^3)).mp W).le
lemma Df(s:N):(2:R)^o s<=Ah s:=by
 have Y:(1:R)<=o s:=mod_cast AH s;have X:=Y.trans (Lj (o s));have h:=ub X (by positivity:(0:R)<=(2:R)^o s)
 dsimp[Ah];linarith[Eg (o s)]
lemma LI(s:N):Ah s<=15*(o s:R)^3*(2:R)^o s:=by
 let k:=o s;have W:(1:R)<=k:=mod_cast AH s;have V:(k:R)^2<=(k:R)^3:=by nlinarith
 have U:(1:R)<=(k:R)^3:=by nlinarith
 have Y:Aq k<=5*(k:R)^3:=by
  unfold Aq;nlinarith
 have X:(1:R)<=(2:R)^k:=uo (by norm_num)
 have T:Aj k<=10*(k:R)^3*(2:R)^k:=by
  unfold Aj;exact xB (by positivity) X
 have S:=ub Y (by positivity:(0:R)<=(2:R)^k)
 change Aj k+Aq k*(2:R)^k<=_;nlinarith
lemma Sv{C:R}(Y:0<=C)(s:N):C*Ah s/(2:R)^BO (Ae s)<=15*C*(o s:R)^3/(2:R)^o s:=by
 have X:2*o s<=BO (Ae s):=by
  have h:=R0 s;unfold BO;omega
 calc
  _<=C*Ah s/(2:R)^(2*o s):=ud (ue Y ((by positivity:(0:R)<=(2:R)^o s).trans (Df s)))
    (by positivity) (um (by norm_num) X)
  _<=C*(15*(o s:R)^3*(2:R)^o s)/(2:R)^(2*o s):=uc (ua (LI s) Y) (by positivity)
  _=_:=by
   rw[show 2*o s=o s+o s by omega,zJ]
   field_simp
lemma Su{C:R}(Y:0<=C):zg (fun s=>C*Ah s/(2:R)^BO (Ae s)) zc (𝓝 0):=by
 have X:=((tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num:(1:R)<2)).comp B7).const_mul (15*C)
 simp only[y4,zl] at X
 apply xA (fun s=>?_) (Sv Y) (by
  simpa only[ut] using X)
 exact un (ue Y ((by positivity:(0:R)<=(2:R)^o s).trans
  (Df s))) (by positivity)
lemma St{C:R}(Y:0<=C):∀ᶠ s in zc,C*Ah s/(2:R)^BO (Ae s)<=(o s:R)^3/10000:=by
 filter_upwards[(Su Y).eventually_lt_const (by norm_num:(0:R)<1/10000)] with s W
 have X:(1:R)<=o s:=mod_cast AH s;have V:(1:R)<=(o s:R)^3:=uo X;linarith
lemma Sw{C:R}(Y:0<=C)(s j:N)(V:j<Ae s):(C/16)*(2:R)^Ae s<=Bi (C*Ah s) j:=by
 have X:=R4 s;have W:C*(2:R)^(2*Ae s)<=C*Ah s:=ua ((um (by norm_num) X).trans (Df s)) Y
 unfold Bi
 calc
  _=C*(2:R)^(2*Ae s)/(2:R)^(Ae s+4):=by
   rw[show 2*Ae s=Ae s+Ae s by omega,zJ,zJ]
   norm_num;field_simp
  _<=C*Ah s/(2:R)^(Ae s+4):=uc W (by positivity)
  _<=_:=ud (ue Y ((by positivity:(0:R)<=(2:R)^o s).trans (Df s)))
   (by positivity) (um (by norm_num) (by omega))
lemma Sq{C:R}(Y:0<C)(W:R):∀ᶠ s in zc,∀j<Ae s,W<=Bi (C*Ah s) j:=by
 have X:=((yh (by norm_num:(1:R)<2)).comp
  R3).const_mul_atTop (by positivity:(0:R)<C/16)
 filter_upwards[X.eventually_ge_atTop W] with s V
 intro j U;exact V.trans (Sw Y.le s j U)
lemma Jl(s:N):Ah s=Ct (o s):=rfl
def AW(k:N):R:=(k:R)^3*Ct k
def A4(s:N):D:=(Ioc 0 ⌊Q (AW (o s))⌋₊).filter yQ
def Dd(s:N):D:=(Ioc 0 ⌊Q (AW (o s))⌋₊).filter (fun t=>Ct (o s)<=Z (t:R))
lemma Ho{s p:N}:p∈A4 s↔p.Prime∧Z (p:R)<=AW (o s):=by
 constructor
 · intro X
   obtain⟨X,Y⟩:=zH.mp X;have W:(0:R)<p:=mod_cast Y.pos;exact⟨Y,(u0 W).mpr ((y9 (u1 _).le).mp (mem_Ioc.mp X).2)⟩
 · rintro ⟨Y,V⟩
   have W:(0:R)<p:=mod_cast Y.pos;exact zH.mpr ⟨mem_Ioc.mpr ⟨Y.pos,(y9 (u1 _).le).mpr ((u0 W).mp V)⟩,Y⟩
lemma DW(s:N):∀p∈A4 s,p.Prime:=fun _ Y=>(Ho.mp Y).1
lemma FS{s t:N}:t∈Dd s↔0<t∧Ct (o s)<=Z (t:R)∧Z (t:R)<=AW (o s):=by
 constructor
 · intro X
   obtain⟨X,W⟩:=zH.mp X;obtain⟨Y,V⟩:=mem_Ioc.mp X
   exact⟨Y,W,(u0 (by exact_mod_cast Y)).mpr
    ((y9 (u1 _).le).mp V)⟩
 · rintro ⟨Y,W,U⟩
   exact zH.mpr ⟨mem_Ioc.mpr ⟨Y,(y9 (u1 _).le).mpr ((u0 (by exact_mod_cast Y)).mp U)⟩,W⟩
lemma HT(s:N):Ct (o s)<=AW (o s):=by
 have Y:(1:R)<=o s:=mod_cast AH s
 exact x3 ((by positivity:(0:R)<=2^o s).trans (Df s))
  (uo Y)
lemma QA(s:N):Bv s⊆A4 s:=by
 intro p Y;obtain⟨Y,_,X⟩:=As.mp Y;exact Ho.mpr ⟨Y,X.trans (HT s)⟩
lemma HU(s:N):(2:R)^o s<=AW (o s):=(Df s).trans (HT s)
lemma Re(s:N):AW (o s)<=15*(o s:R)^6*(2:R)^o s:=by
 have h:=ua (LI s) (show (0:R)<=(o s:R)^3 by positivity)
 convert h using 1<;> first | rfl | ring
lemma Lu:zg (fun s=>AW (o s)) zc zc:=by
 apply x2 (fun s=>?_) Cv;exact (HR _).trans ((E4 _).trans (HT s))
lemma Ls(s:N):(o s:R)*Z 2<=Z (AW (o s))∧Z (AW (o s))<=(o s:R)*Z 2+Z 15+6*Z (o s:R):=by
 have X:(0:R)< o s:=mod_cast AH s;have Y:0<AW (o s):=(by positivity:(0:R)<2^o s).trans_le (HU s)
 constructor
 · have h:=uX (by positivity:(0:R)<2^o s)
    (HU s)
   simpa only[uZ] using h
 · have h:=uX Y (Re s)
   rw[uW (by positivity) (by positivity),uW (by norm_num) (by positivity),uZ,uZ] at h
   norm_num only[yT] at h;linarith
lemma Lt:zg (fun s=>Z (AW (o s))/((o s:R)*Z 2)) zc (𝓝 1):=by
 have W:=(isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Cv);have X:=(Cv.const_div_atTop (Z 15)).add (W.const_mul 6);simp only[zO,zl,y4,id_eq] at X
 have V:zg (fun s=>Z (AW (o s))/(o s:R)-Z 2) zc (𝓝 0):=by
  apply xA (fun s=>?_) (fun s=>?_) X
  · have Y:(0:R)< o s:=mod_cast AH s
    have h:Z 2<=Z (AW (o s))/(o s:R):=(uh Y).mpr (by nlinarith[(Ls s).1])
    linarith
  · have Y:(0:R)< o s:=mod_cast AH s
    have h:=uc (Ls s).2 Y.le;rw[add_div,add_div,mul_div_cancel_left₀ _ Y.ne',ut] at h;linarith
 have h:=(tendsto_sub_nhds_zero_iff.mp V).div_const (Z 2);simpa only[div_div,div_self (uU (by norm_num:(1:R)<2)).ne'] using h
lemma Ri{s t:N}(Y:t∈Dd s):(o s:R)*Z 2<=Z (Z (t:R)):=by
 have X:=(FS.mp Y).2.1;have W:(2:R)^o s<=Z (t:R):=(Df s).trans X;have h:=uX (by positivity:(0:R)<2^o s) W
 simpa only[uZ] using h
lemma Rg(zN:N):∀ᶠ s:N in zc,∀t∈Dd s,zN<=t:=by
 filter_upwards[B7.eventually_ge_atTop zN] with s Y
 intro t X;obtain⟨W,V,_⟩:=FS.mp X;have U:(zN:R)<=Z (t:R):=(Nat.cast_le.mpr Y).trans ((HR _).trans ((E4 _).trans V));have T:=uT (by exact_mod_cast W:(0:R)<t)
 exact_mod_cast (show (zN:R)<=t by linarith)
lemma Rh:∀ᶠ s:N in zc,(Dd s).Nonempty:=by
 filter_upwards[B7.eventually_ge_atTop 2] with s U
 let k:=o s;let X:=Ct k;let t:=⌈Q X⌉₊;have T:(2:R)<=k:=mod_cast U;have L:1<=X:=(uo (by norm_num:(1:R)<=2)).trans (Df s)
 have Y:0<X:=by linarith
 have W:0<t:=Nat.ceil_pos.mpr (u1 X);have V:(0:R)<t:=mod_cast W
 have S:X<=Z (t:R):=by
  rw[xw V];exact y1 _
 have K:Z (2:R)<=1:=by linarith[log_two_lt_d9]
 have P:Z 2+X<=AW k:=by
  have O:2<=(k:R)^3:=by
   have h:=ul (by norm_num:(0:R)<=2) T 3
   norm_num at h;linarith
  have J:=ub O Y.le;unfold AW;dsimp[X] at*
  linarith
 have H:1<=Q X:=yu.mpr Y.le
 have M:(t:R)<=Q (Z 2+X):=by
  rw[u4,u3 (by norm_num)]
  have h:=wn (u1 X).le;dsimp[t];linarith
 exact⟨t,FS.mpr ⟨W,S,(u0 V).mpr (M.trans (yk.mpr P))⟩⟩
end V859
end
section
open Finset Real Filter
open scoped Topology
namespace V859
lemma HV(s:N):0<(o s:R)*Z 2:=uq (by exact_mod_cast AH s) (uU (by norm_num))
lemma I8:zg (fun s=>(o s:R)*Z 2) zc zc:=Cv.atTop_mul_const (uU (by norm_num))
lemma Rf:zg (fun s=>(∑p∈A4 s,1/(p:R))/((o s:R)*Z 2)) zc (𝓝 1):=by
 have Y:zg (fun s=>((∑p∈A4 s,1/(p:R)) -Z (AW (o s))-PrimeMertens.M)/((o s:R)*Z 2)) zc (𝓝 0):=by
  apply squeeze_zero_norm' _ (I8.const_div_atTop Ao);filter_upwards[Lu.eventually_ge_atTop 1,Lu.eventually_ge_atTop (Z 2)] with s X W
  have V:0<AW (o s):=by linarith
  have U:2<=Q (AW (o s)):=by
   rw[←u3 (by norm_num:(0:R)<2)]
   exact yk.mpr W
  have h:=Hz U;simp only[zU] at h;have T:Ao/AW (o s)<=Ao:=(ug V).mpr (xB C2.le X);rw[wV,abs_div,abs_of_pos (HV s)];exact uc (h.trans T) (HV s).le
 have h:=(Y.add Lt).add (I8.const_div_atTop PrimeMertens.M);simp only[zT,zO] at h;apply h.congr;intro s;ring
lemma bz(P:N->D)(scale:N->R)(X:zg scale zc zc)(V:zg (fun s=>(∑p∈P s,1/(p:R))/scale s) zc (𝓝 1)){I:R}(U:1<=I):zg (fun s=>Z (AJ (P s) I)/scale s) zc (𝓝 (I-1)):=by
 have T:zg (fun s=>
   (Z (AJ (P s) I)-(I-1)*∑p∈P s,1/(p:R))/scale s) zc (𝓝 0):=by
  apply squeeze_zero_norm' _ (X.const_div_atTop ((I-1)^2*KD));filter_upwards[X.eventually_gt_atTop 0] with s W
  rw[wV,abs_div,abs_of_pos W];exact uc (bq (P s) U) W.le
 have h:=T.add (V.const_mul (I-1));simp only[zk,zT] at h;apply h.congr;intro s;ring
lemma Lv{I:R}(X:1<=I):zg (fun s=>Z (AJ (A4 s) I)/((o s:R)*Z 2)) zc (𝓝 (I-1)):=bz A4 _ I8 Rf X
def I7(I q:R)(s:N):R:=AJ (A4 s) (I ^q)/AJ (A4 s) I ^q
lemma Rd{I q:R}(X:1<=I)(V:0<=q):zg (fun s=>Z (I7 I q s)/((o s:R)*Z 2)) zc (𝓝 (I ^q-1-q*(I-1))):=by
 have W:0< I:=yH.trans_le X;have h:=(Lv (one_le_rpow X V)).sub ((Lv X).const_mul q);apply h.congr;intro s;unfold I7;rw[uY (C6 (DW s) (u2 W q)).ne' (u2 (C6 (DW s) W) q).ne',log_rpow (C6 (DW s) W)];ring
lemma Rc{I q X:R}(W:1<=I)(V:0<=q)(U:0<X):∀ᶠ s:N in zc,Z (I7 I q s)<=(I ^q-1-q*(I-1)+X)*((o s:R)*Z 2):=by
 filter_upwards[(Rd W V).eventually_lt_const (lt_add_of_pos_right _ U)] with s T
 exact ((ui (HV s)).mp T).le
open scoped Classical
lemma NJ{u w:R}(W:0<u)(V:0<w):64*Q (-u)/(w/u)<=64/w:=by
 have Y:u<=Q u:=by linarith[xz u]
 have X:u*Q (-u)<=1:=by
  rw[zM,←uu];exact (uD (u1 u)).mpr Y
 calc
  _=(64/w)*(u*Q (-u)):=by field_simp
  _<=(64/w)*1:=ua X (by positivity)
  _=_:=zk _
lemma dI{Y:R}(u:N->R)(n:N)(T:∀i<n,Z 2<=u i∧0<Bi Y i∧Bi Y i<=u i∧8*Ad<=Bi Y i∧256<=Bi Y i):GS Y u (fun i=>Bi Y i/u i) (fun _=>1/4) n:=by
 intro i S;obtain⟨V,W,P,O,M⟩:=T i S;have X:0<u i:=(uU (by norm_num:(1:R)<2)).trans_le V
 have U:Bi Y i/u i*u i=Bi Y i:=xO _ X.ne';refine⟨V,up W X,(uD X).mpr P,?_,by norm_num,?_,U⟩
 · rwa [U]
 · have L:=NJ X W
   have K:64/Bi Y i<=(1:R)/4:=(ug W).mpr (by linarith)
   change (1:R)/4<=1/2-64*Q (-u i)/(Bi Y i/u i);linarith
lemma dJ{L Y:R}(u:N->R)(n:N)(O:0<Y)(M:0<L)(K:8*Ad<=2*L)(J:4096<=Y*(2*L))(T:∀i<n,Z 2<=u i∧2*L<=u i):GU L Y u (fun i=>2*L/u i) (fun _=>Y/64) n:=by
 intro i S;obtain⟨V,P⟩:=T i S;have X:0<u i:=(uU (by norm_num:(1:R)<2)).trans_le V
 have W:0<2*L:=by positivity
 have U:2*L/u i*u i=2*L:=xO _ X.ne';refine⟨V,up W X,(uD X).mpr P,?_,by positivity,?_,U⟩
 · rwa [U]
 · have H:=NJ X W
   have G:64/(2*L)<=Y/64:=(ug W).mpr (by nlinarith)
   change Y/64<=Y/32-64*Q (-u i)/(2*L/u i);linarith
lemma dF{Y l:R}(_heps:0<Y)(U:Y<=1)(W:0<=l):l*Q (-5)/32*Y^2<=BH Y l:=by
 have V:Q (-5)<=Q (-5*Y):=yk.mpr (by linarith)
 have T:=ua V (ue W (uk Y));unfold BH;nlinarith
lemma dH(W:N->R)(n:N){l jn:R}(T:0<l)(U:0<jn)(S:∀i<n,jn<=W i∧W i<=1):(l*Q (-5)/32*jn^2)^n<=∏i∈zf n,BH (W i) l:=by
 calc
  _=∏_i∈zf n,l*Q (-5)/32*jn^2:=by simp
  _<=_:=by
   apply uL
   · intro i _
     positivity
   · intro i P
     have V:=S i (yn.mp P);apply ur _ (dF (U.trans_le V.1) V.2 T.le);exact ua (ul U.le V.1 2) (by positivity)
lemma dG(W:N->R)(n:N){l jn:R}(V:0<l)(U:0<jn)(T:∀i<n,jn<=W i∧W i<=1):Q (-(n:R)*(5+Z 32-Z l-2*Z jn))<=∏i∈zf n,BH (W i) l:=by
 have S:0<l*Q (-5)/32*jn^2:=by positivity
 have P:Z (l*Q (-5)/32*jn^2)=-(5+Z 32-Z l-2*Z jn):=by
  rw[uW (up (uq V (u1 _)) (by norm_num)).ne' (zB U 2).ne',uY (uq V (u1 _)).ne' (by norm_num:(32:R)≠0),uW V.ne' (u1 _).ne',zU,uZ]
  ring
 have O:Q (-(n:R)*(5+Z 32-Z l-2*Z jn))=(l*Q (-5)/32*jn^2)^n:=by
  rw[←u3 S,←u5,P];congr 1;ring
 rw[O];exact dH W n V U T
def BB(C:R):R:=100*(C+1)
def AL(C:R)(s i:N):R:=BB C*((i:R)+1)*Ah s
def CU(C:R)(Y s i:N):R:=if i<Y then 2*(C*Ah s) else Bi (C*Ah s) (i-Y)
def Dr(C:R)(Y s i:N):R:=CU C Y s i/AL C s i
def Be(C:R)(Y s i:N):D:=Af (AL C s i) (AL C s i+CU C Y s i)
def Ej(C:R)(s i:N):R:=2*(C*Ah s)/AL C s i
def CT(C:R)(Y s j:N):R:=AL C s (Y+j)
def Ek(C:R)(Y s j:N):R:=Bi (C*Ah s) j/CT C Y s j
lemma AY(s:N):0<Ah s:=(by positivity:(0:R)<(2:R)^o s).trans_le (Df s)
lemma Se:zg Ah zc zc:=x2 Df ((yh (by norm_num:(1:R)<2)).comp B7)
lemma DX{C:R}(Y:0<C):0<BB C:=by
 unfold BB;positivity
lemma FE{C:R}(Y:0<C)(s i:N):0<AL C s i:=by
 unfold AL;exact uq (uq (DX Y) (by positivity)) (AY s)
lemma H0{C:R}(Y:0<C)(s i:N):Ah s<AL C s i:=by
 have X:(1:R)<BB C:=by unfold BB;linarith
 have W:(1:R)<=(i:R)+1:=by linarith[yK (α:=R) i]
 have V:(1:R)<BB C*((i:R)+1):=X.trans_le (xB (DX Y).le W);unfold AL;simpa only[zu] using x7 V (AY s)
lemma LK{C:R}(Y:0<C)(s i:N):Z 2<=AL C s i:=by
 have X:Z (2:R)<=1:=by
  have h:=uT (by norm_num:(0:R)<2)
  norm_num at h;exact h
 exact X.trans ((uo (by norm_num:(1:R)<=2)).trans
  ((Df s).trans (H0 Y s i).le))
lemma LL{C:R}(Y:0<C)(X s i:N):0<CU C X s i:=by
 unfold CU;split_ifs
 · exact uq (by norm_num) (uq Y (AY s))
 · exact Oa (uq Y (AY s)) _
lemma Jm{C:R}(X:0<C)(Y s i:N):CU C Y s i<=2*(C*Ah s):=by
 unfold CU;split_ifs
 · rfl
 · have W:=uq X (AY s)
   have V:Bi (C*Ah s) (i-Y)<=C*Ah s:=by
    unfold Bi;exact div_le_self W.le (uo (by norm_num))
   linarith
lemma Jq{C:R}(Y:0<C)(s i:N):2*(C*Ah s)<=AL C s i:=by
 have X:2*C<=BB C:=by unfold BB;linarith
 have W:2*C<=BB C*((i:R)+1):=X.trans (xB (DX Y).le (by linarith[yK (α:=R) i]))
 have h:=ub W (AY s).le;unfold AL;nlinarith
lemma Sh{C:R}(Y:0<C)(X s i:N):0< Dr C X s i∧Dr C X s i<=1:=by
 unfold Dr;exact⟨up (LL Y X s i) (FE Y s i),(uD (FE Y s i)).mpr ((Jm Y X s i).trans (Jq Y s i))⟩
lemma H1{C:R}(Y:0<C)(X s:N){i j:N}(W:i<j):AL C s i+CU C X s i<AL C s j:=by
 have S:(i:R)+1<=j:=mod_cast W;have V:2*C<BB C:=by unfold BB;linarith
 have U:(i:R)+1+1<=(j:R)+1:=by linarith
 have T:=ua U (DX Y).le;have P:=x7 V (AY s);have O:=ub T (AY s).le;have M:=Jm Y X s i;unfold AL;nlinarith
lemma Jn{C:R}(W:0<C)(Y s:N):zt (fun i j:N=>zm (Be C Y s i) (Be C Y s j)):=by
 intro i j T;apply disjoint_left.mpr;intro p S P;have V:=As.mp S;have U:=As.mp P;rcases xV T with O | M
 · have X:=H1 W Y s O
   exact (uC (V.2.2.trans X.le)) U.2.1
 · have X:=H1 W Y s M
   exact (uC (U.2.2.trans X.le)) V.2.1
lemma Sl{C:R}(Y:0<C){X s i p:N}(W:p∈Be C X s i):Ah s<Z (p:R):=(H0 Y s i).trans (As.mp W).2.1
lemma LM{C:R}(X:0<C)(Y s i:N):Be C Y s i=Af (AL C s i) ((1+Dr C Y s i)*AL C s i):=by
 unfold Be Dr;rw[add_mul,zu,xO _ (FE X s i).ne']
lemma Sm{C:R}(X:0<C){Y s i:N}(W:i<Y):Be C Y s i=Af (AL C s i) ((1+Ej C s i)*AL C s i):=by
 rw[LM X];simp only[Dr,CU,zn W,Ej]
lemma Sn{C:R}(X:0<C)(Y s j:N):Be C Y s (Y+j)=Af (CT C Y s j) ((1+Ek C Y s j)*CT C Y s j):=by
 rw[LM X];simp only[Dr,CU,not_lt.mpr (jL _ _),xh,Nat.add_sub_cancel_left,Ek,CT]
lemma Sa{C X:R}(Y:0<C)(W:0<X)(V:N):∀ᶠ s in zc,GU (C*Ah s) X (AL C s) (Ej C s) (fun _=>X/64) V:=by
 have U:=Se.const_mul_atTop Y
 have T:=(U.const_mul_atTop (by norm_num:(0:R)<2)).eventually_ge_atTop
  (8*Ad)
 have S:=((U.const_mul_atTop (by norm_num:(0:R)<2)).const_mul_atTop W).eventually_ge_atTop 4096
 filter_upwards[T,S] with s P O
 exact dJ (AL C s) V W (uq Y (AY s)) P O (fun i _=>⟨LK Y s i,Jq Y s i⟩)
lemma Sd{C:R}(X:0<C)(Y:N):∀ᶠ s in zc,GS (C*Ah s) (CT C Y s) (Ek C Y s) (fun _=>1/4) (Ae s):=by
 filter_upwards[Sq X (max (8*Ad) 256)] with s W
 apply dI (CT C Y s) (Ae s);intro j V;refine⟨LK X s (Y+j),Oa (uq X (AY s)) j,?_,(uA _ _).trans (W j V),(uz _ _).trans (W j V)⟩;have U:=Jm X Y s (Y+j);simp only[CU,not_lt.mpr (jL _ _),xh,Nat.add_sub_cancel_left] at U;exact U.trans (Jq X s (Y+j))
lemma fE(L:R)(n:N):Ck L n=L/8-L/(2:R)^(n+3):=by
 induction n with
 | zero=> rw[N9];norm_num
 | succ n ih=>
  rw[N8,ih,Bi];rw[show n+1+3=n+4 by omega,show n+4=(n+3)+1 by omega,zw]
  field_simp;ring
lemma fF{L:R}(Y:0<=L)(n:N):Ck L n<=L/8:=by
 rw[fE];exact sub_le_self _ (by positivity)
lemma N2{P A:D}(K:∀p∈P,p.Prime)(M:A⊆P){I:R}(J:0< I)(q9:D->D)(L:∀S⊆A,q9 S⊆P \ A)(F:D->D->R):(∑T∈P.powerset,Ab P I T*F (T∩A) (T∩q9 (T∩A)))=∑S∈A.powerset,Ab A I S*∑U∈(q9 S).powerset,Ab (q9 S) I U*F S U:=by
 have H (T:D):T∩q9 (T∩A)=(T \ A)∩q9 (T∩A):=by
  ext p;constructor
  · intro X
    obtain⟨O,W⟩:=yo.mp X;have G:=(ys.mp (L _ inter_subset_right W)).2;exact yo.mpr ⟨ys.mpr ⟨O,G⟩,W⟩
  · intro X
    obtain⟨O,W⟩:=yo.mp X;exact yo.mpr ⟨(ys.mp O).1,W⟩
 calc
  _=∑T∈P.powerset,Ab A I (T∩A)*Ab (P \ A) I (T \ A)*F (T∩A) ((T \ A)∩q9 (T∩A)):=by
   apply uH rfl;intro T _;rw[IF M,H T]
  _=∑S∈A.powerset,∑V∈(P \ A).powerset,Ab A I S*Ab (P \ A) I V*F S (V∩q9 S):=Ot M (fun S V=>Ab A I S*Ab (P \ A) I V*F S (V∩q9 S))
  _=_:=by
   apply uH rfl;intro S E
   rw[show (∑V∈(P \ A).powerset,Ab A I S*Ab (P \ A) I V*F S (V∩q9 S))=Ab A I S*∑V∈(P \ A).powerset,Ab (P \ A) I V*F S (V∩q9 S) by
    simp only[uQ,uw]]
   rw[HD (fun p X=>K p (ys.mp X).1) (L S (ym.mp E)) J]
lemma fq{P A:D}(W:∀p∈P,p.Prime)(V:A⊆P){I:R}(O:0< I)(q9:D->D)(L:∀S⊆A,q9 S⊆P \ A)(gQx:D->Prop)(Step:D->D->Prop){c:R}(K:∀S⊆A,gQx S->c<=∑U∈(q9 S).powerset.filter (Step S),Ab (q9 S) I U):c*(∑S∈A.powerset.filter gQx,Ab A I S)<=∑T∈P.powerset.filter (fun T=>gQx (T∩A)∧Step (T∩A) (T∩q9 (T∩A))),Ab P I T:=by
 have M:=N2 W V O q9 L (fun S U=>if gQx S∧Step S U then 1 else 0);simp only[zI,zk,zl,←uR] at M;rw[M,uR,uQ];apply uI;intro S J;have H:=ym.mp J;by_cases X:gQx S
 · simp only[X,xj,if_true]
   simpa only[uv] using ua (K S H X) (A8 (fun p G=>W p (V G)) O S).le
 · simp only[X,false_and,filter_false,sum_empty,xh,zl,z7]
lemma Kz{P A:D}(W:∀p∈P,p.Prime)(O:A⊆P){I:R}(V:0< I)(q9:D->D)(M:∀S⊆A,q9 S⊆P \ A)(gQx:D->Prop)(Step:D->D->Prop)(Success:D->Prop){c:R}(L:∀S⊆A,gQx S->c<=∑U∈(q9 S).powerset.filter (Step S),Ab (q9 S) I U)(K:∀T⊆P,gQx (T∩A)->Step (T∩A) (T∩q9 (T∩A))->Success T):c*(∑S∈A.powerset.filter gQx,Ab A I S)<=
   ∑T∈P.powerset.filter Success,Ab P I T:=by
 apply (fq W O V q9 M gQx Step L).trans;apply uJ
 · intro T X
   obtain⟨X,J,H⟩:=zH.mp X;exact zH.mpr ⟨X,K T (ym.mp X) J H⟩
 · intro T _ _
   exact (A8 W V T).le
open MeasureTheory
lemma Ip{ι:Type*}[zd ι](P:ι->D)(T:D)(i:ι):(T∩Al P)∩P i=T∩P i:=by
 have Y:P i⊆Al P:=by
  intro p X;exact yp.mpr ⟨i,zq i,X⟩
 rw[inter_assoc,yB.mpr Y]
def C9{n r:N}(L Y e:R)(B:zS)(P:Fin n->D)(q9:Fin r->D)(T:D):Prop:=∃A,B3 L Y e B n (fun i=>T∩P i) A∧Dy L e 0 L A r (fun j=>T∩q9 j)
lemma eU{n r:N}(P:Fin n->D)(q9:Fin r->D)(F:∀i p,p∈P i->p.Prime)(E:∀i p,p∈q9 i->p.Prime)(d9:zm (Al P) (Al q9)){I L V e:R}(H:0< I){B:zS}(z:zC B){cI cR:R}(y:0<=cR)(x:cI<=∑S∈(Al P).powerset.filter (fun S=>Do L V e B n (fun i=>S∩P i)),Ab (Al P) I S)(w:∀A:zS,zC A->cR<=∑U∈(Al q9).powerset.filter (fun U=>Dy L e 0 L A r (fun j=>U∩q9 j)),
     Ab (Al q9) I U):
  cI*cR<=∑T∈(Al P∪Al q9).powerset.filter (C9 L V e B P q9),Ab (Al P∪Al q9) I T:=by
 let ii9:=Al P;let J:=Al q9;let W:=ii9∪J
 have v:∀p∈ii9,p.Prime:=by
  intro p Y;obtain⟨i,_,M⟩:=yp.mp Y;exact F i p M
 have G:∀p∈J,p.Prime:=by
  intro p Y;obtain⟨i,_,M⟩:=yp.mp Y;exact E i p M
 have u:∀p∈W,p.Prime:=by
  intro p Y;rcases yw.mp Y with Y | Y
  · exact v p Y
  · exact G p Y
 let gQx:D->Prop:=fun S=>Do L V e B n (fun i=>S∩P i)
 let Step:D->D->Prop:=fun S U=>
  ∃A,B3 L V e B n (fun i=>S∩P i) A∧Dy L e 0 L A r (fun j=>U∩q9 j)
 have t:∀S⊆ii9,gQx S->cR<=∑U∈J.powerset.filter (Step S),Ab J I U:=by
  intro S _ s;obtain⟨A,O⟩:=s;apply (w A (O.isCompact z)).trans;apply uJ
  · intro U K
    obtain⟨K,q⟩:=zH.mp K;exact zH.mpr ⟨K,A,O,q⟩
  · intro U _ _
    exact (A8 G H U).le
 have o9:J⊆W \ ii9:=by
  intro p Y;exact ys.mpr ⟨mem_union_right ii9 Y,fun m=>disjoint_left.mp d9 m Y⟩
 have ll9:=Kz u (subset_union_left:ii9⊆W) H (fun _=>J) (fun _ _=>o9) gQx Step (C9 L V e B P q9) t (fun T _ _ k=>by
   obtain⟨A,O,h⟩:=k;refine⟨A,?_,?_⟩
   · simpa only[ii9,Ip] using O
   · simpa only[J,Ip] using h)
 apply ur _ ll9;simpa only[uv cR] using ua x y
lemma Ws{ι:Type*}{A B:zS}{v:R}(Y:Az A v⊆B)(ii9:ze ι)(x:ι->R)(e:R):Az (Bc A ii9 x e) v⊆Bc B ii9 x e:=by
 intro z X;obtain⟨J,W,a,V,T⟩:=GD.mp X;apply GD.mpr;refine⟨J,W,a+v,Y ?_,?_⟩
 · change a+v-v∈A
   simpa only[add_sub_cancel_right] using V
 · have U:z-(a+v) - ∑i∈J,x i=(z-v)-a - ∑i∈J,x i:=by ring
   rwa [U]
lemma gj{ι:Type*}[zd ι]{T:ι->D}{p q:ι->N}{C:D}{A:zS}{v d e:R}(V:Az A v⊆Ag C d)(U:zt (fun i j=>zm (T i) (T j)))(Y:∀i,p i∈T i)(X:∀i,q i∈T i)(S:zm C (Al T)):Az (Bc A univ (fun i=>Z (p i:R)-Z (q i:R)) e) (v+(∑i,Z (q i:R))+e)⊆Ag (C∪Al T) (d+2*e):=by
 have W:=dE Y X;have P:=(fl (bX U Y X) (S.mono Set.Subset.rfl W) d e).trans (Kt (union_subset_union Set.Subset.rfl W) _);intro z M;apply P;apply Ws V univ (fun i=>Z (p i:R)-Z (q i:R)) e;change z-((∑i,Z (q i:R))+e)-v∈Bc A univ (fun i=>Z (p i:R)-Z (q i:R)) e;have O:z-((∑i,Z (q i:R))+e)-v=z-(v+(∑i,Z (q i:R))+e):=by ring
 rwa [O]
lemma Of{ι:Type*}[zd ι]{T:ι->D}{p q:ι->N}{C:D}{A S:zS}{v d e:R}(Y:Az A v⊆Ag C d)(X:S⊆Bc A univ (fun i=>Z (p i:R)-Z (q i:R)) e)(W:zt (fun i j=>zm (T i) (T j)))(V:∀i,p i∈T i)(U:∀i,q i∈T i)(P:zm C (Al T)):Az S (v+(∑i,Z (q i:R))+e)⊆Ag (C∪Al T) (d+2*e):=by
 intro z O;exact gj Y W V U P (X O)
lemma dK{n r:N}{L Y e d:R}{B A S:zS}{C:D}{x:Fin n->D}{y:Fin r->D}(X:B3 L Y e B n x A)(W:CP L e 0 L A r y S)(G:zC B)(F:B⊆Ag C d)(U:0<L)(E:Y<=32)(d9:0<=e)(w:(1-Y/32)^n<=1/(2:R)^10)(v:zt (fun i j=>zm (x i) (x j)))(u:zt (fun i j=>zm (y i) (y j)))(t:zm (Al x) (Al y))(s:zm C (Al x))(q:zm C (Al y))(o9:∀p∈(C∪Al x)∪Al y,p.Prime):
  ∃q₀:Fin n->N,∃q₁:Fin r->N,(∀i,q₀ i∈x i)∧(∀j,q₁ j∈y j)∧
   let V:=((∑i,Z (q₀ i:R))+e)+(∑j,Z (q₁ j:R))+(r:R)*e
   zh.real (yJ (Ck L r+V) (L-Ck L r+V) \CV (∏p∈(C∪Al x)∪Al y,p) (d+2*e+2*((r:R)*e)))<=L/(2:R)^BO r:=by
 obtain⟨g₀,m,T⟩:=X.geometry d9;choose p₀ ll9 q₀ P k using m;have h:g₀=fun i=>Z (p₀ i:R)-Z (q₀ i:R):=funext k;rw[h] at T;obtain⟨g₁,g,O⟩:=W.geometry;choose p₁ f q₁ M c using g;have b:g₁=fun j=>Z (p₁ j:R)-Z (q₁ j:R):=funext c;rw[b] at O
 have a:Az B 0⊆Ag C d:=by
  intro z hz;apply F;simpa only[Az,wB,z6] using hz
 have K:=Of a T v ll9 P s;simp only[zT] at K;have Ab:zm (C∪Al x) (Al y):=disjoint_union_left.mpr ⟨q,t⟩;have Ac:=Of K O u f M Ab;have Ad:=Ac.trans (ef o9 _);have Ae:=W.isCompact (X.isCompact G)
 have Af:zh.real (yJ 0 L \ A)<=L/(2:R)^10:=by
  apply (X.hole_bound U.le E).trans;simpa only[uu,zu,uv] using ub w U.le
 have J:=W.hole_bound U Af;simp only[D9,zT] at J;have H:=iH (ii9:=yJ (Ck L r) (L-Ck L r)) Ae.measurableSet uF isCompact_Icc.measure_ne_top (((∑i,Z (q₀ i:R))+e)+(∑j,Z (q₁ j:R))+(r:R)*e) Ad;rw[fX] at H;refine⟨q₀,q₁,P,M,?_⟩;simpa only[D9,zT] using H.trans J
lemma GG{ι:Type*}[zd ι](P:ι->D)(T:D):Al (fun i=>T∩P i)=T∩Al P:=by
 ext p;simp only[Al,yp,zq,xj,yo];aesop
lemma dC{n r:N}{P:Fin n->D}{q9:Fin r->D}{T:D}(Y:T⊆Al P∪Al q9)(C:D):(C∪Al (fun i=>T∩P i))∪ Al (fun j=>T∩q9 j)=C∪T:=by
 rw[GG,GG,union_assoc,←yg,yA.mpr Y]
lemma C9.card{n r:N}{L Y e:R}{B:zS}{P:Fin n->D}{q9:Fin r->D}{T:D}(X:C9 L Y e B P q9 T)(W:T⊆Al P∪Al q9)(V:zt (fun i j=>zm (P i) (P j)))(U:zt (fun i j=>zm (q9 i) (q9 j)))(O:zm (Al P) (Al q9)):T.card=2*(n+r):=by
 obtain⟨A,M,S,K⟩:=X
 have J:T=(T∩Al P)∪(T∩Al q9):=by
  rw[←yg,yA.mpr W]
 have H:(T∩Al P).card=2*n:=by
  rw[GX P V inter_subset_right];simp only[Ip,M.counts,zL,xa,wd,z1];omega
 have G:(T∩Al q9).card=2*r:=by
  rw[GX q9 U inter_subset_right];simp only[Ip,K.counts,zL,xa,wd,z1];omega
 have F:zm (T∩Al P) (T∩Al q9):=O.mono inter_subset_right inter_subset_right
 calc
  T.card=((T∩Al P)∪(T∩Al q9)).card:=zy Finset.card J
  _=(T∩Al P).card+(T∩Al q9).card:=card_union_of_disjoint F
  _=2*(n+r):=by rw[H,G];omega
lemma C9.divisor_support{n r:N}{L Y e d:R}{B:zS}{C T:D}{P:Fin n->D}{q9:Fin r->D}(M:C9 L Y e B P q9 T)(K:T⊆Al P∪Al q9)(J:zC B)(H:B⊆Ag C d)(G:0<L)(F:Y<=32)(E:0<=e)(d9:(1-Y/32)^n<=1/(2:R)^10)(z:zt (fun i j=>zm (P i) (P j)))(y:zt (fun i j=>zm (q9 i) (q9 j)))(x:zm (Al P) (Al q9))(U:zm C (Al P∪Al q9))(h:∀p∈C∪T,p.Prime):
  ∃q₀:Fin n->N,∃q₁:Fin r->N,(∀i,q₀ i∈T∩P i)∧(∀j,q₁ j∈T∩q9 j)∧
   let V:=(∑i,Z (q₀ i:R))+(∑j,Z (q₁ j:R))+(r+1:R)*e
   zh.real (yJ (Ck L r+V) (L-Ck L r+V) \CV (∏p∈C∪T,p) (d+2*((r+1:R)*e)))<=L/(2:R)^BO r:=by
 obtain⟨A,w,S,v⟩:=M;have u:zt (fun i j=>zm (T∩P i) (T∩P j)):=fun _ _ X=>(z X).mono inter_subset_right inter_subset_right;have t:zt (fun i j=>zm (T∩q9 i) (T∩q9 j)):=fun _ _ X=>(y X).mono inter_subset_right inter_subset_right;have O:=dC K C
 have s:zm (Al (fun i=>T∩P i)) (Al (fun j=>T∩q9 j)):=by
  rw[GG,GG];exact x.mono inter_subset_right inter_subset_right
 have q:zm C (Al (fun i=>T∩P i)):=by
  rw[GG];exact (disjoint_union_right.mp U).1.mono_right inter_subset_right
 have o9:zm C (Al (fun i=>T∩q9 i)):=by
  rw[GG];exact (disjoint_union_right.mp U).2.mono_right inter_subset_right
 have m:∀p∈(C∪Al (fun i=>T∩P i))∪ Al (fun j=>T∩q9 j),p.Prime:=by rwa [O]
 obtain⟨q₀,q₁,ll9,k,W⟩:=dK w v J H G F E d9 u t s q o9 m;refine⟨q₀,q₁,ll9,k,?_⟩;dsimp only at W ⊢;rw[O] at W;convert W using 1;ring
def G2(Y:R)(X i:N):R:=if i<X then Y/64 else 1/4
def Fa(C:R)(n:N):R:=C/(BB C*((n:R)+1)*(2:R)^(n+4))
def Gf(C X:R)(Y s:N):R:=∏i∈zf (Y+Ae s),BH (Dr C Y s i) (G2 X Y i)
def E9(C Y:R):R:=|5+Z 32-Z (min (Y/64) (1/4))-2*Z C+2*Z (BB C)|+12
lemma Sg{C:R}(Y:0<C)(n:N):0<Fa C n:=by
 unfold Fa;positivity [DX Y]
lemma Si{C:R}(X:0<C){Y s i:N}(V:i<Y+Ae s):Fa C (Y+Ae s)<=Dr C Y s i:=by
 let n:=Y+Ae s;have U:=AY s;have P:=DX X;have W:=uq X U
 have T:C*Ah s/(2:R)^(n+4)<=CU C Y s i:=by
  unfold CU;split_ifs with O
  · have M:=div_le_self W.le (uo (by norm_num:(1:R)<=2) (n:=n+4))
    linarith
  · unfold Bi
    exact ud W.le (by positivity)
     (um (by norm_num) (by dsimp[n];omega))
 have S:AL C s i<=BB C*((n:R)+1)*Ah s:=by
  have L:(i:R)<=n:=mod_cast V.le;unfold AL;gcongr
 calc
  _=(C*Ah s/(2:R)^(n+4))/(BB C*((n:R)+1)*Ah s):=by
   unfold Fa;dsimp[n];field_simp
  _<=CU C Y s i/(BB C*((n:R)+1)*Ah s):=uc T (by positivity)
  _<=_:=ud (LL X Y s i).le (FE X s i) S
lemma RT{C Y:R}(_hC:0<C)(V:0<Y)(X s:N):(∏i∈zf (X+Ae s),BH (Dr C X s i) (min (Y/64) (1/4)))<=Gf C Y X s:=by
 have U:0< min (Y/64) (1/4:R):=lt_min (by positivity) (by norm_num)
 apply w6
 · intro i _
   unfold BH;positivity
 · intro i _
   have W:min (Y/64) (1/4:R)<=G2 Y X i:=by
    unfold G2;split_ifs
    · exact xy _ _
    · exact xI _ _
   unfold BH;exact uc (ub (ub W (u1 _).le) (uk _)) (by norm_num)
lemma RS(C Y:R):0<E9 C Y:=by
 unfold E9;positivity
lemma Sf{C Y:R}(W:0<C)(_hrho:0<Y)(n:N):(n:R)*(5+Z 32-Z (min (Y/64) (1/4))-2*Z (Fa C n))<=E9 C Y*((n:R)+1)^2:=by
 let K:=5+Z 32-Z (min (Y/64) (1/4))-2*Z C+2*Z (BB C);have V:(0:R)<=n:=yK n;have X:(0:R)<(n:R)+1:=by positivity
 have U:=DX W
 have T:Z (Fa C n)=Z C-Z (BB C)-Z ((n:R)+1)-((n:R)+4)*Z 2:=by
  unfold Fa;rw[uY W.ne' (by positivity),uW (by positivity) (by positivity),uW U.ne' X.ne',uZ]
  push_cast;ring
 have M:Z ((n:R)+1)<=n:=by
  have h:=uT X;linarith
 have S:Z (2:R)<=1:=by
  have h:=uT (by norm_num:(0:R)<2)
  linarith
 have P:5+Z 32-Z (min (Y/64) (1/4))-2*Z (Fa C n)<=K+4*(n:R)+8:=by
  rw[T];have L:=ua S (show (0:R)<=2*((n:R)+4) by positivity)
  dsimp[K];linarith
 have O:K+4*(n:R)+8<=E9 C Y*((n:R)+1):=by
  change K+4*(n:R)+8<=(|K|+12)*((n:R)+1);nlinarith[le_abs_self K,abs_nonneg K,ue (abs_nonneg K) V]
 calc
  _<=(n:R)*(E9 C Y*((n:R)+1)):=ua (P.trans O) V
  _<=((n:R)+1)*(E9 C Y*((n:R)+1)):=ub (by linarith) (ue (RS C Y).le X.le)
  _=_:=by ring
lemma RV{C W:R}(X:0<C)(V:0<W)(Y s:N):Q (-E9 C W*((Ae s+Y+1:N):R)^2)<=Gf C W Y s:=by
 let n:=Y+Ae s
 have h:=dG (Dr C Y s) n (lt_min (by positivity:(0:R)<W/64) (by norm_num:(0:R)<1/4))
  (Sg X n) (fun i U=>
   ⟨Si X U,(Sh X Y s i).2⟩)
 apply ur _ (h.trans (RT X V Y s));apply yk.mpr;have S:=Sf X V n;have T:((Ae s+Y+1:N):R)=(n:R)+1:=by dsimp[n];push_cast;ring
 rw[T];linarith
lemma RW(C X:R)(Y s:N):Gf C X Y s=(∏i∈zf Y,BH (Ej C s i) (X/64))*∏j∈zf (Ae s),BH (Ek C Y s j) (1/4):=by
 unfold Gf;rw[prod_range_add];congr 1
 · apply uK rfl
   intro i W;simp only[Dr,CU,G2,zn (yn.mp W),Ej]
 · apply uK rfl
   intro j _;simp only[Dr,CU,G2,not_lt.mpr (jL Y j),xh,Nat.add_sub_cancel_left,Ek,CT]
lemma RU{C Y W:R}(V:0<C)(U:0<Y)(T:0<W)(X:N):∀ᶠ s in zc,Q (-W*o s)<=Gf C Y X s:=by
 filter_upwards[RX (E9 C Y) X T] with s S
 exact S.trans (RV V U X s)
def Cg(C:R)(Y s:N):Fin Y->D:=fun i=>Be C Y s i.val
def Ch(C:R)(Y s:N):Fin (Ae s)->D:=fun j=>Be C Y s (Y+j.val)
def BL(C:R)(Y s:N):D:=Al (Cg C Y s)∪Al (Ch C Y s)
lemma Jh{C:R}(X:0<C)(Y s:N):zt (fun i j=>zm (Cg C Y s i) (Cg C Y s j)):=by
 intro i j W;exact Jn X Y s (fun V=>W (wo V))
lemma Jj{C:R}(X:0<C)(Y s:N):zt (fun i j=>zm (Ch C Y s i) (Ch C Y s j)):=by
 intro i j W;exact Jn X Y s (fun V=>W (wo (Nat.add_left_cancel V)))
lemma Jp{C:R}(X:0<C)(Y s:N):zm (Al (Cg C Y s)) (Al (Ch C Y s)):=by
 apply disjoint_left.mpr;intro p W V;obtain⟨i,_,U⟩:=yp.mp W;obtain⟨j,_,T⟩:=yp.mp V;have S:i.val≠Y+j.val:=by have:=i.isLt;omega
 exact disjoint_left.mp (Jn X Y s S) U T
lemma Jo(C:R)(W s:N):∀p∈BL C W s,p.Prime:=by
 intro p Y;rcases yw.mp Y with Y | Y
 · obtain⟨i,_,X⟩:=yp.mp Y
   exact (As.mp X).1
 · obtain⟨i,_,X⟩:=yp.mp Y
   exact (As.mp X).1
lemma H2{C:R}(V:0<C){Y s p:N}(X:p∈BL C Y s):Ah s<Z (p:R)∧Z (p:R)<AL C s (Y+Ae s):=by
 have U {i:N}(W:i<Y+Ae s) (T:p∈Be C Y s i):Ah s<Z (p:R)∧Z (p:R)<AL C s (Y+Ae s):=⟨Sl V T,(As.mp T).2.2.trans_lt (H1 V Y s W)⟩;rcases yw.mp X with X | X
 · obtain⟨i,_,W⟩:=yp.mp X
   exact U (by have:=i.isLt;omega) W
 · obtain⟨i,_,W⟩:=yp.mp X
   exact U (Nat.add_lt_add_left i.isLt Y) W
lemma So{C:R}(Y:0<C){X s:N}{P:D}(W:∀p∈P,Z (p:R)<=Ah s):zm P (BL C X s):=by
 apply disjoint_left.mpr;intro p V U;exact (uC (W p V)) (H2 Y U).1
lemma RR{C X I:R}(W:0<C)(J:0<X)(P:1<=I)(O:I<=2)(Y s:N)(H:GU (C*Ah s) X (AL C s) (Ej C s) (fun _=>X/64) Y)(G:GS (C*Ah s) (CT C Y s) (Ek C Y s) (fun _=>1/4) (Ae s)){B:zS}(M:zC B)(F:B⊆yJ 0 (C*Ah s))(E:X*(C*Ah s)<=zh.real B):Gf C X Y s<=∑T∈(BL C Y s).powerset.filter (C9 (C*Ah s) X (32*Ad) B (Cg C Y s) (Ch C Y s)),
    Ab (BL C Y s) I T:=by
 have L (i:Fin Y):Af (AL C s i.val) ((1+Ej C s i.val)*AL C s i.val)=Cg C Y s i:=(Sm W i.isLt).symm;have K (j:Fin (Ae s)):Af (CT C Y s j.val) ((1+Ek C Y s j.val)*CT C Y s j.val)=Ch C Y s j:=(Sn W Y s j.val).symm
 have d9:zt (fun i j:Fin Y=>
   zm (Af (AL C s i.val) ((1+Ej C s i.val)*AL C s i.val))
   (Af (AL C s j.val) ((1+Ej C s j.val)*AL C s j.val))):=by
  simpa only[L] using Jh W Y s
 have z:zt (fun i j:Fin (Ae s)=>
   zm (Af (CT C Y s i.val) ((1+Ek C Y s i.val)*CT C Y s i.val))
   (Af (CT C Y s j.val) ((1+Ek C Y s j.val)*CT C Y s j.val))):=by
  simpa only[K] using Jj W Y s
 have y:=eR M (uq W (AY s)) J.le F E P O (AL C s) (Ej C s) (fun _=>X/64) Y H d9;have x (A:zS) (U:zC A):=eQ (a:=0) (b:=C*Ah s) U P O (CT C Y s) (Ek C Y s) (fun _=>1/4) (Ae s) G z;rw[RW];apply eU (Cg C Y s) (Ch C Y s) (fun _ _ S=>(As.mp S).1) (fun _ _ S=>(As.mp S).1) (Jp W Y s) (by linarith:0< I) M
 · apply uM
   intro i _;unfold BH;positivity
 · simpa only[L,zI,zk,zl,←uR] using y
 · intro A U
   simpa only[K,zI,zk,zl,←uR] using x A U
lemma RQ{C W I S:R}(X:0<C)(U:0<W)(P:1<=I)(O:I<=2)(M:0<S)(Y:N):∀ᶠ s in zc,∀B:zS,zC B->B⊆yJ 0 (C*Ah s)->W*(C*Ah s)<=zh.real B->Q (-S*o s)<=∑T∈(BL C Y s).powerset.filter (C9 (C*Ah s) W (32*Ad) B (Cg C Y s) (Ch C Y s)),Ab (BL C Y s) I T:=by
 filter_upwards[Sa X U Y,Sd X Y,RU X U M Y] with s L K J
 intro B H G F;exact J.trans (RR X U P O Y s L K H G F)
def Dg(s:N):D:=C4 (CN (AD (o s)))
def F4(s:N)(T:D):Prop:=Ft (AD (o s)) (∏p∈T,p)
def FG(I:R)(s:N):R:=∑T∈(Dg s).powerset.filter (F4 s),Ab (Dg s) I T
lemma Jv(s:N):∀p∈Dg s,p.Prime:=Iz _
lemma LU(I:R)(s:N):FG I s=Hq (AD (o s)) (Dg s) I:=by
 simp only[FG,Hq,Dk,wc,wj,F4,uR,zI,zk,zl];congr 1
lemma LS:∀ᶠ s:N in zc,∀p∈Dg s,Z (p:R)<Aj (o s):=by
 filter_upwards[B7.eventually IT] with s X
 intro p Y;have W:=cA X Y;have V:(0:R)<p:=mod_cast (Jv s p Y).pos
 have T:(1:R)<=AD (o s):=by
  exact_mod_cast F6 (o s)
 have U:(AD (o s):R)<=(AD (o s):R)^2:=by nlinarith
 apply (log_lt_iff_lt_exp V).mpr
 exact (show (p:R)<AD (o s) by exact_mod_cast W).trans_le
  (U.trans (K1 (AH s)).le)
lemma Tl:∀ᶠ s:N in zc,Dg s⊆A4 s:=by
 filter_upwards[LS] with s X
 intro p Y;exact Ho.mpr ⟨Jv s p Y,(X p Y).le.trans ((E4 _).trans (HT s))⟩
lemma Tk:∀ᶠ s:N in zc,∀zR:D,(∀p∈zR,Aj (o s)<Z (p:R))->zm (Dg s) zR:=by
 filter_upwards[LS] with s Y
 intro zR X;apply disjoint_left.mpr;intro p W V;exact lt_asymm (Y p W) (X p V)
lemma Tn{I:R}(W:1<=I):∀ᶠ s:N in zc,0<FG I s:=by
 obtain⟨c,V,C,_hC,U⟩:=Me;filter_upwards[B7.eventually IT] with s X
 have h:=U _ X (Dg s) (Jv s) Subset.rfl I W
 have T:0<Z (AD (o s):R):=by
  linarith[Gy X]
 rw[LU];exact (up V (u2 T C)).trans_le h
lemma To{I:R}(X:1<=I):zg (fun s=>-Z (FG I s)/o s) zc (𝓝 0):=by
 have h:=O8 (fun k=>C4 (CN (AD k))) (fun k=>Iz _) X (yX fun _=>Subset.rfl);simpa only[y4,LU,Dg] using h.comp B7
lemma Tm{I X:R}(W:1<=I)(V:0<X):∀ᶠ s:N in zc,Q (-X*(o s:R))<=FG I s:=by
 filter_upwards[Tn W,(To W).eventually_lt_const V] with s U T
 have S:(0:R)< o s:=mod_cast AH s;have h:=(ui S).mp T;exact (xw U).mp (by linarith)
lemma fr{P A B:D}(V:∀p∈P,p.Prime)(O:A⊆P)(M:B⊆P)(L:zm A B){I:R}(K:0< I)(F G:D->Prop):(∑T∈P.powerset.filter (fun T=>F (T∩A)∧G (T∩B)),Ab P I T)=(∑S∈A.powerset.filter F,Ab A I S)*(∑U∈B.powerset.filter G,Ab B I U):=by
 have J:B⊆P \ A:=by
  intro p X;exact ys.mpr ⟨M X,fun H=>disjoint_left.mp L H X⟩
 have h:=N2 V O K (fun _=>B) (fun _ _=>J) (fun S U=>if F S∧G U then (1:R) else 0);simp only[zI,zk,zl,←uR] at h;rw[h,uR,sum_mul];apply uH rfl;intro S _;by_cases W:F S
 · simp[W]
 · simp[W]
def Eb(s:N)(zR:D)(gQx:D->Prop)(T:D):Prop:=F4 s (T∩Dg s)∧gQx (T∩zR)
lemma Tr{s:N}{zR:D}{I:R}(X:0< I)(W:Dg s⊆A4 s)(V:zR⊆A4 s)(S:zm (Dg s) zR)(gQx:D->Prop):(∑T∈(A4 s).powerset.filter (Eb s zR gQx),Ab (A4 s) I T)=FG I s*(∑U∈zR.powerset.filter gQx,Ab zR I U):=by
 have P:(A4 s).powerset.filter (Eb s zR gQx)=(A4 s).powerset.filter (fun T=>F4 s (T∩Dg s)∧gQx (T∩zR)):=by
  ext T;simp only[zH,Eb]
 rw[P,FG];exact fr (DW s) W V S X (F4 s) gQx
lemma Tq{I W:R}(X:1<=I)(S:0<W):∀ᶠ s:N in zc,∀zR:D,zR⊆A4 s->(∀p∈zR,Aj (o s)<Z (p:R))->∀gQx:D->Prop,Q (-W*(o s:R))*(∑U∈zR.powerset.filter gQx,Ab zR I U)<=∑T∈(A4 s).powerset.filter (Eb s zR gQx),Ab (A4 s) I T:=by
 filter_upwards[Tl,Tk,Tm X S] with s P O M
 intro zR V L gQx;rw[Tr (yH.trans_le X) P V (O zR L) gQx]
 exact ub M (uN fun U _=>
  (A8 (fun p K=>DW s p (V K)) (yH.trans_le X) U).le)
lemma TB{s p:N}(Y:p.Prime)(X:Aj (o s)<Z (p:R)):AD (o s)^2<p:=by
 have W:(0:R)<p:=mod_cast Y.pos;have h:=(K1 (AH s)).trans ((xx W).mp X);exact_mod_cast h
lemma Tp{s:N}{zR T:D}(X:zR⊆A4 s)(S:∀p∈zR,Aj (o s)<Z (p:R))(P:F4 s (T∩Dg s)):∃b:N,y8 b∧AD (o s)<=b∧b<AD (o s)^2∧yP b (∏p∈T∩zR,p)∧b*(∏p∈T∩zR,p)∣∏p∈T,p:=by
 obtain⟨b,O,W,V,M⟩:=P;have L:=(F6 (o s)).trans_le W;have U:yP b (∏p∈T∩zR,p):=P7 L V (fun p Y=>DW s p (X (yo.mp Y).2)) (fun p Y=>(TB (DW s p (X (yo.mp Y).2)) (S p (yo.mp Y).2)).le);have K:b∣∏p∈T,p:=M.trans (xW _ _ (fun p=>p) inter_subset_left);have J:(∏p∈T∩zR,p)∣∏p∈T,p:=xW _ _ (fun p=>p) inter_subset_left;exact⟨b,O,W,V,U,U.mul_dvd_of_dvd_of_dvd K J⟩
def AX(s:N):R:=Z (Ai s (o s))/8
def Bq(s:N)(v:R):R:=AX s/v
def AQ(s:N)(v:R):N:=⌈Q (v+AX s)⌉₊
def E7(s:N)(v:R):R:=(v+AX s+1)/Z (Ai s (o s))
lemma Ly(s:N){v:R}(Y:v≠0):(1+Bq s v)*v=v+AX s:=by
 unfold Bq;field_simp
lemma Rp{s:N}{v:R}(X:1<=Z (Ai s (o s)))(W:2*Z (Ai s (o s))<=v):0<Bq s v∧Bq s v<=1:=by
 have Y:0<v:=by linarith
 unfold Bq AX;constructor
 · positivity
 · apply (uD Y).mpr
   linarith
lemma Rr{s:N}{v:R}(Y:v≠0):Bq s v*v=AX s:=by
 unfold Bq;exact xO _ Y
lemma HX{s:N}{v:R}(T:1<=Z (Ai s (o s)))(S:2*Z (Ai s (o s))<=v):2<AQ s v∧Q ((1+Bq s v)*v)<=AQ s v∧Z (AQ s v:R)<=v+AX s+1:=by
 have Y:0<v:=by linarith
 have P:0<AX s:=by unfold AX;positivity
 have X:0<=v+AX s:=by positivity
 have W:=(GA X).2
 have O:Z (2:R)<=1:=by
  have h:=uT (by norm_num:(0:R)<2)
  norm_num at h;exact h
 have V:Q (v+AX s)<=(AQ s v:R):=y1 _;refine⟨?_,?_,?_⟩
 · have M:=xz (v+AX s)
   have U:(2:R)<AQ s v:=by linarith
   exact_mod_cast U
 · rw[Ly s Y.ne']
   exact V
 · change Z (AQ s v:R)<=v+AX s+Z 2 at W
   linarith
lemma Ru{s:N}{v:R}(X:1<=Z (Ai s (o s)))(W:2*Z (Ai s (o s))<=v):(AQ s v:R)<=Ai s (o s)^E7 s v∧Ai s (o s)^(5/4:R)<=Q v∧(AQ s v:R)/(2*Ai s (o s)^(1/8:R))<=Q v:=by
 let M:=Ai s (o s);have Y:0<M:=Dp _ _;have L:0<Z M:=by linarith
 have K:0<v:=by linarith
 have J:0<AX s:=by unfold AX;positivity
 have V:(0:R)<AQ s v:=(u1 _).trans_le (y1 _);have U:=(HX X W).2.2;refine⟨?_,?_,?_⟩
 · rw[xt Y]
   apply (u0 V).mp
   have T:Z M*E7 s v=v+AX s+1:=by
    unfold E7;change Z M*((v+AX s+1)/Z M)=_;field_simp
   simpa only[T] using U
 · rw[xt Y]
   apply yk.mpr;linarith
 · apply (ug (show 0<2*M^(1/8:R) by positivity)).mpr
   have S:0<=v+AX s:=by positivity
   have P:=(wn (u1 (v+AX s)).le).le;change (AQ s v:R)<=Q (v+AX s)+1 at P;have H:=one_le_exp S;have O:(AQ s v:R)<=2*Q (v+AX s):=by linarith
   apply O.trans_eq;rw[u4,xt Y];unfold AX;change 2*(Q v*Q (Z M/8))=_;simp only[uu,zu];ring
lemma LO{k:N}(Y:0<k):(Ay k:R)<=2*k:=by
 have X:=(Na Y).2;change (Ay k:R)<=2*(k:R)^(3/4:R) at X;apply X.trans;have W:(1:R)<=k:=mod_cast Y;have V:=xS W (by norm_num:(3/4:R)<=1)
 simpa only[rpow_one] using ua V (by norm_num:(0:R)<=2)
lemma Rs{s:N}{v:R}(X:1<=Z (Ai s (o s)))(W:(32:R)<=Ay (o s))(V:v<=(Ay (o s):R)/16*Z (Ai s (o s))):8*E7 s v<=Ay (o s):=by
 have Y:0<Z (Ai s (o s)):=by linarith
 unfold E7 AX;rw[←ut];apply (ug Y).mpr
 nlinarith[ue (show 0<=(Ay (o s):R)-32 by linarith)
  (show 0<=Z (Ai s (o s)) by linarith)]
lemma Rq{s:N}{v:R}(W:1<=Z (Ai s (o s)))(Y:0<v)(V:v<=(Ay (o s):R)/16*Z (Ai s (o s))):1/(o s:R)<=Bq s v:=by
 have X:(0:R)< o s:=mod_cast AH s;have U:=LO (AH s);unfold Bq AX;apply (uh Y).mpr;rw[one_div_mul_eq_div];apply (ug X).mpr
 nlinarith[ue (show 0<=2*(o s:R)-Ay (o s) by linarith)
  (show 0<=Z (Ai s (o s)) by linarith)]
lemma Lh(s:N):(o s:R)^2<=Z (Ai s (o s)):=(xB (uk _) (uo (by norm_num))).trans
  (E2 _ _)
lemma Rt{s:N}{v:R}(J:(144:R)<=o s)(W:1<=Z (Ai s (o s)))(V:2*Z (Ai s (o s))<=v)(U:v<=Q (o s:R)):16*(v+1/Bq s v)<=Q (2*o s)∧1+Z (AQ s v:R)/Z 2<=Q (2*o s):=by
 let L:=Z (Ai s (o s));have T:0<L:=by linarith
 have H:1<=v:=by linarith
 have Y:0<v:=by linarith
 have S:1/Bq s v=8*v/L:=by
  unfold Bq AX;change 1/((L/8)/v)=_;field_simp
 have G:1/Bq s v<=8*v:=by
  rw[S];apply (ug T).mpr;nlinarith[ue (show 0<=L-1 by linarith) Y.le]
 have P:16*(v+1/Bq s v)<=144*v:=by linarith
 have F:(1/2:R)<=Z 2:=by
  have h:=one_sub_inv_le_log_of_pos (by norm_num:(0:R)<2)
  norm_num at h;exact h
 have O:0<Z (2:R):=by linarith
 have E:Z (AQ s v:R)<=3*v:=by
  have h:=(HX W V).2.2;unfold AX at h;change Z (AQ s v:R)<=v+L/8+1 at h;linarith
 have d9:Z (AQ s v:R)/Z 2<=6*v:=by
  apply (ug O).mpr;nlinarith[ue (show 0<=Z (2:R)-1/2 by linarith) Y.le]
 have M:1+Z (AQ s v:R)/Z 2<=144*v:=by linarith
 have B:Z (144:R)<=143:=by
  have h:=uT (by norm_num:(0:R)<144)
  norm_num at h;exact h
 have K:144*Q (o s:R)<=Q (2*o s):=by
  have h:=yk.mpr (show Z (144:R)+o s<=2*o s by linarith)
  simpa only[u4,u3 (by norm_num:(0:R)<144)] using h
 have X:144*v<=Q (2*o s):=(ua U (by norm_num)).trans K
 exact⟨P.trans X,M.trans X⟩
structure OL (s:N) (v:R):Prop where
 start_ge_log_two:Z 2<=v
 epsilon_pos:0<Bq s v
 epsilon_le_one:Bq s v<=1
 mertens_large:8*Ao<=Bq s v*v
 horizon_gt_two:2<AQ s v
 marks_le_horizon:Q ((1+Bq s v)*v)<=AQ s v
 horizon_le_power:(AQ s v:R)<=Ai s (o s)^E7 s v
 prime_start_ge_power:Ai s (o s)^(5/4:R)<=Q v
 prime_start_ge_horizon:(AQ s v:R)/(2*Ai s (o s)^(1/8:R))<=Q v
 exponent_le_count:8*E7 s v<=Ay (o s)
 epsilon_lower:1/(o s:R)<=Bq s v
 residue_growth:16*(v+1/Bq s v)<=Q (2*o s)
 horizon_growth:1+Z (AQ s v:R)/Z 2<=Q (2*o s)
lemma Lx:∀ᶠ s:N in zc,∀v:R,2*Z (Ai s (o s))<=v->v<=(Ay (o s):R)/16*Z (Ai s (o s))->v<=Q (o s:R)->OL s v:=by
 filter_upwards[Cv.eventually_ge_atTop 144,Cv.eventually_ge_atTop (64*Ao+1),El.eventually_ge_atTop 2] with s O J H
 intro v X V M;have G:=Lh s;have Y:1<=Z (Ai s (o s)):=by nlinarith
 have U:0<v:=by linarith
 have L:(32:R)<=Ay (o s):=by
  have K:(2:R)^6<=(2:R)^(3*Ac s):=um (by norm_num) (by omega)
  norm_num at K
  exact (show (32:R)<=(2:R)^(3*Ac s) by linarith).trans
   (H3 s)
 have F:Z (2:R)<=1:=by
  have h:=uT (by norm_num:(0:R)<2)
  norm_num at h;exact h
 have T:=Rp Y X;have S:=HX Y X;have W:=Ru Y X;have P:=Rt O Y X M;refine⟨by linarith,T.1,T.2,?_,S.1,S.2.1,W.1,W.2.1,W.2.2,Rs Y L V,Rq Y U V,P.1,P.2⟩
 rw[Rr U.ne',AX];nlinarith
lemma S9{l I:R}(V:(501/500:R)*Q l<5/4)(U:1<=I)(S:I<=2):∀ᶠ s:N in zc,∀T:D,Bs l s T->∀v:R,2*Z (Ai s (o s))<=v->v<=(Ay (o s):R)/16*Z (Ai s (o s))->v<=Q (o s:R)->D7 (fun _:Fin (Ay (o s))=>
     Af v ((1+Bq s v)*v))
    (fun _=>BT I v ((1+Bq s v)*v))
    (CE T (Bf (o s)))
    (AQ s v)<=2*Q (-(o s:R)):=by
 filter_upwards[Lx,S5 V U S (by norm_num:(0:R)<=2)]
   with s P O
 intro T M v L K J;have Y:=P v L K J;have h:=O T M v (Bq s v) (E7 s v) (AQ s v) Y.start_ge_log_two Y.epsilon_pos Y.epsilon_le_one Y.mertens_large Y.horizon_gt_two Y.marks_le_horizon Y.horizon_le_power Y.prime_start_ge_power Y.prime_start_ge_horizon Y.exponent_le_count Y.residue_growth Y.horizon_growth;simpa only[Ja] using h
lemma Rn{k:N}(W:1000<=k){v Y:R}(P:2*(k:R)^2<=v)(V:0<Y)(U:1/(k:R)<=Y):(Ay k:R)^2*(16*Q (-v)/Y)<=Q (-(k:R)):=by
 have T:0<k:=by omega
 have O:(1000:R)<=k:=mod_cast W;have X:(0:R)<k:=by positivity
 have M:=LO T;have L:0<=(Ay k:R):=yK _
 have K:1/Y<=(k:R):=by
  apply (ug V).mpr;have h:=(ug X).mp U;nlinarith
 have J:(Ay k:R)^2<=4*(k:R)^2:=by nlinarith
 have H:Q (-v)<=Q (-2*(k:R)^2):=yk.mpr (by linarith)
 have S:64*(k:R)^3<=Q ((k:R)^2):=by
  apply (u0 (by positivity:0<64*(k:R)^3)).mp
  rw[uW (by norm_num:(64:R)≠0) (by positivity),uZ]
  have G:Z (64:R)<=63:=by
   have h:=uT (by norm_num:(0:R)<64)
   norm_num at h;exact h
  have F:=uT X;norm_num only[yT];nlinarith
 calc
  _=((Ay k:R)^2*16)*(1/Y)*Q (-v):=by ring
  _<=(4*(k:R)^2*16)*(k:R)*Q (-2*(k:R)^2):=by gcongr
  _=(64*(k:R)^3)*Q (-2*(k:R)^2):=by ring
  _<=Q ((k:R)^2)*Q (-2*(k:R)^2):=ub S (u1 _).le
  _=Q (-(k:R)^2):=by rw[←u4];congr 1;ring
  _<=_:=yk.mpr (by nlinarith)
def I9(k:N):R:=5+2*(k:R)^(3/4:R)*(Z 8+(7/4:R)*Z k)
lemma Rk{k:N}(X:0<k){Y:R}(V:0<Y)(U:Y<=1)(T:1/(k:R)<=Y):5*Y+(Ay k:R)*Z (4*Ay k/Y)<=I9 k:=by
 have W:=(Na X).2;change (Ay k:R)<=2*(k:R)^(3/4:R) at W
 have h:=(Ps (d9:=1) X (G3 X) (by norm_num:(0:R)<2) V U
  (by simpa only[rpow_neg_one,zK] using T) W).2
 norm_num only[show (4:R)*2=8 by norm_num,show (3/4:R)+1=7/4 by norm_num] at h
 exact h
lemma Rj:zg (fun k:N=>(I9 k+Z 2)/k) zc (𝓝 0):=by
 have h:=(xQ (5+Z (2:R))).add ((iC (by norm_num:(3/4:R)<1) (Z 8) (7/4)).const_mul 2)
 convert h using 1
 · ext k
   dsimp[I9];ring
 · ring
def HW(T:D)(s:N)(I v:R):R:=D8 (Af v (v+AX s)) I (Ay (o s)) (BP T (Bf (o s)) (AQ s v))
lemma Rm{l I epsRate:R}(L:(501/500:R)*Q l<5/4)(U:1<=I)(S:I<=2)(K:0<epsRate):∀ᶠ s:N in zc,∀T:D,Bs l s T->∀v:R,2*Z (Ai s (o s))<=v->v<=(Ay (o s):R)/16*Z (Ai s (o s))->v<=Q (o s:R)->Q (-epsRate*o s)<=HW T s I v:=by
 have J:=(Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Cv)).const_mul 3
 have H:zg (fun s=>3*Q (-(o s:R))) zc (𝓝 0):=by
  simpa only[zl,y4] using! J
 have G:∀ᶠ s:N in zc,3*Q (-(o s:R))<1/2:=H.eventually_lt_const (by norm_num:(0:R)<1/2)
 have F:=(Rj.comp B7).eventually_lt_const K;filter_upwards[S9 L U S,Lx,B7.eventually_ge_atTop 1000,G,F] with s E d9 B r A
 intro T z v P O M;have Y:=d9 v P O M;have y:=E T z v P O M;have W:=AH s;have x:(0:R)< o s:=mod_cast W;have w:0<v:=(uU (by norm_num:(1:R)<2)).trans_le Y.start_ge_log_two
 have q:=Rn B (show 2*(o s:R)^2<=v by
   linarith[Lh s]) Y.epsilon_pos Y.epsilon_lower
 have u:=Ro U S Y.start_ge_log_two Y.epsilon_pos Y.epsilon_le_one Y.mertens_large (G3 W) T y (by linarith:2*Q (-(o s:R))+
   (Ay (o s):R)^2*(16*Q (-v)/Bq s v)<=1/2)
 have p:=Rk W Y.epsilon_pos Y.epsilon_le_one Y.epsilon_lower;have o9:=(ui x).mp A
 have t:Q (-epsRate*o s)<=(1/2:R)*Q (-(5*Bq s v+(Ay (o s):R)*Z (4*Ay (o s)/Bq s v))):=by
  rw[show (1/2:R)=Q (-Z 2) by rw[zM,u3 (by norm_num)];norm_num,←u4]
  apply yk.mpr;linarith
 apply t.trans;simpa only[HW,Ly s w.ne'] using u
lemma LW{T:D}(X:∀p∈T,p.Prime)(jn:zi (1:R)):Aw (Av T) jn=Aw (fun d:(∏p∈T,p).divisors=>d.val) jn:=by
 unfold Aw
 calc
  _=∑d∈univ.image (Av T),‖d • jn‖^2:=by
   rw[xk];exact fun _ _ _ _ h=>L3 X h
  _=∑d∈(∏p∈T,p).divisors,‖d • jn‖^2:=by rw[Nb X]
  _=_:=(xT _ _).symm
lemma BP.indexed_star_localizes{T S:D}{Y U:R}(P:BP T Y U S)(W:∀p∈T,p.Prime){jn:zi (1:R)}(V:Aw (Eo (∏p∈T,p) S) jn<=(1/Y)^2):‖jn‖<=1/U:=by
 apply P jn
 · change Aw (Av T) jn<=_
   rw[LW W];exact (TQ _ _ _).trans V
 · intro p O
   change Aw (Av T) (p • jn)<=_;rw[LW W];exact (TP _ _ O _).trans V
lemma BP.actual_star_localizes{T S:D}{Y U:R}(W:BP T Y U S)(V:∀p∈T,p.Prime)(P:∀p∈S,p.Prime)(O:∀p∈S,¬p∣∏q∈T,q){jn:zi (1:R)}(M:(∑d∈EK (∏p∈T,p) S,‖d • jn‖^2)<=(1/Y)^2):‖jn‖<=1/U:=by
 apply W.indexed_star_localizes V;rwa [TO P O]
def G1(Y s:N)(q:Fin (Y+Ae s)->N):R:=∑i,Z (q i:R)
def Bj(Y s:N)(q:Fin (Y+Ae s)->N):R:=G1 Y s q+((Ae s:R)+1)*(32*Ad)
def BR(C:R)(Y s:N)(q:Fin (Y+Ae s)->N):R:=Bj Y s q+C*Ah s/4
def AR(C:R)(Y s:N)(q:Fin (Y+Ae s)->N):R:=BR C Y s q-AX s
def DC(C:R):R:=BB C+C+32*Ad+2
lemma Ss(n:N):(∑i:Fin n,((i.val:R)+1))=(n:R)*((n:R)+1)/2:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Fin.sum_univ_castSucc];simp only[Fin.val_castSucc,Fin.val_last,ih,yZ,yW];ring
lemma Sk(C:R)(s n:N):(∑i:Fin n,AL C s i.val)=BB C*((n:R)*((n:R)+1)/2)*Ah s:=by
 simp only[AL,←sum_mul,←uQ,Ss]
lemma LH{C:R}(X:0<C){Y s:N}(q:Fin (Y+Ae s)->N)(W:∀i,q i∈Be C Y s i.val):BB C*(((Y+Ae s:N):R)*(((Y+Ae s:N):R)+1)/2)*Ah s<=G1 Y s q∧G1 Y s q<=BB C*((((Y+Ae s:N):R)+1)^2)*Ah s:=by
 constructor
 · rw[←Sk]
   exact uI fun i _=>(As.mp (W i)).2.1.le
 · have V:G1 Y s q<=((Y+Ae s:N):R)*AL C s (Y+Ae s):=by
    calc
     _<=∑_i:Fin (Y+Ae s),AL C s (Y+Ae s):=by
      apply uI;intro i _;exact ((As.mp (W i)).2.2.trans_lt (H1 X Y s i.isLt)).le
     _=_:=by simp
   apply V.trans;unfold AL;have S:(0:R)<=((Y+Ae s:N):R):=yK _;have U:=(DX X).le;have T:=(AY s).le;nlinarith[ue U T]
lemma Ji{C:R}(X:0<C){Y s:N}(q:Fin (Y+Ae s)->N)(U:∀i,q i∈Be C Y s i.val):AL C s (Y+Ae s)<=Bj Y s q:=by
 have T:=(LH X q U).1
 have S:(2:R)<=((Y+Ae s:N):R):=by
  have P:=B6 s;have:2<=Y+Ae s:=by unfold Ae;omega
  exact_mod_cast this
 have W:=(DX X).le;have V:=(AY s).le
 have O:0<=((Ae s:R)+1)*(32*Ad):=by
  positivity [BZ]
 unfold Bj AL;nlinarith[ue W V,ue (show 0<=(((Y+Ae s:N):R)-2)*(((Y+Ae s:N):R)+1) by positivity) (ue W V)]
lemma Jk(s:N):Z (Ai s (o s))<=9*Ah s∧Ah s<=15*Z (Ai s (o s)):=by
 let k:=o s;have U:(1:R)<=k:=mod_cast AH s;have Y:(k:R)<=(2:R)^k:=mod_cast k.lt_two_pow_self.le;have X:(k:R)^2<=Aq k:=by unfold Aq;nlinarith
 have W:Aq k<=5*(k:R)^2:=by unfold Aq;nlinarith
 have T:=E2 s k;have V:=Lf (s:=s) (t:=k)
 have S:(k:R)^2*(2:R)^k<=Ah s:=by
  have h:=ub X (by positivity:(0:R)<=2^k)
  change _<=10*(k:R)^3+Aq k*(2:R)^k;nlinarith
 constructor
 · exact V.trans (by nlinarith)
 · have h:=ub W (by positivity:(0:R)<=2^k)
   have P:=ua Y (show 0<=10*(k:R)^2 by positivity)
   change 10*(k:R)^3+Aq k*(2:R)^k<=_;nlinarith
lemma LG{C:R}(X:0<C){Y s:N}(q:Fin (Y+Ae s)->N)(W:∀i,q i∈Be C Y s i.val):BR C Y s q+C*Ah s<=DC C*((((Y+Ae s:N):R)+1)^2)*Ah s:=by
 have P:=(LH X q W).2;have V:1<=Ah s:=(uo (by norm_num:(1:R)<=2)).trans (Df s)
 have U:(Ae s:R)+1<=(((Y+Ae s:N):R)+1)^2:=by
  push_cast;nlinarith[yK (α:=R) Y,yK (α:=R) (Ae s)]
 have T:2<=(((Y+Ae s:N):R)+1)^2:=by
  have O:(1:R)<=Ae s:=mod_cast Jg s;push_cast;nlinarith[yK (α:=R) Y]
 have S:0<=32*Ad:=by positivity [BZ]
 have M:=ub U S;have L:=ua V (show 0<=((((Y+Ae s:N):R)+1)^2)*(32*Ad) by positivity)
 have K:=ub T (ue X.le (AY s).le);unfold BR Bj DC;nlinarith
lemma Gg{C:R}(W:100<=C){Y s:N}(q:Fin (Y+Ae s)->N)(V:∀i,q i∈Be C Y s i.val):2*Z (Ai s (o s))<=AR C Y s q∧AL C s (Y+Ae s)<AR C Y s q:=by
 have X:0<C:=by linarith
 have U:=Ji X q V;have T:0<=Bj Y s q:=(FE X s _).le.trans U;have S:=(Jk s).1;have P:=ub W (AY s).le;have O:=AY s;unfold AR BR AX;constructor<;> nlinarith
lemma Sb{C:R}(Y:0<C):0< DC C:=by
 unfold DC;positivity [DX Y,BZ]
lemma HZ{C:R}(W:0<C)(Y:N):∀ᶠ s in zc,∀q:Fin (Y+Ae s)->N,(∀i,q i∈Be C Y s i.val)->BR C Y s q+C*Ah s<=(o s:R)*Ah s:=by
 have X:=(HY Y).const_mul (DC C);simp only[zl] at X;filter_upwards[X.eventually_lt_const (by norm_num:(0:R)<1)] with s V
 intro q U;have T:(0:R)< o s:=mod_cast AH s
 have S:DC C*((((Y+Ae s:N):R)+1)^2)<=o s:=by
  have h:=(ui T).mp (show DC C*(((Ae s+Y+1:N):R)^2)/o s<1 by simpa only[ut] using V)
  push_cast at h ⊢;nlinarith
 exact (LG W q U).trans (ub S (AY s).le)
lemma PK{T:D}(Y:∀p∈T,p.Prime):(∏p∈T,p).divisors.card=2^T.card:=by
 rw[←Nb Y,yc _ (L3 Y),xa,IW]
lemma TX(n r:N):∑q∈BE n r,q<=n.divisors.card*r:=by
 calc
  _<=∑_q∈BE n r,r:=uI (fun _ Y=>(zH.mp Y).2.le)
  _=(BE n r).card*r:=by simp
  _<=_:=wl r (xl (zV _ _))
lemma dY{T:D}(X:∀p∈T,p.Prime){r z90:N}{Y:R}(W:4*Bd r Y*2^T.card<=z90):Bd r Y<=z90∧4*Bd r Y*∑q∈BE (∏p∈T,p) r,q<=z90*r:=by
 have V:1<=2^T.card:=Nat.one_le_pow _ _ (by omega)
 constructor
 · have U:=wP (4*Bd r Y) V
   omega
 · calc
    _<=4*Bd r Y*((∏p∈T,p).divisors.card*r):=wP _ (TX _ _)
    _=(4*Bd r Y*2^T.card)*r:=by
     simp only[PK X,Nat.mul_assoc]
    _<=z90*r:=wl r W
lemma dZ{C:R}(Y:0<=C):∀ᶠ k:N in zc,∀T:D,(∀p∈T,p.Prime)->T.card<=20*k->∀r:N,0< r->Z (2*(r:R))<=Q (C*k)->Bd r (Cp k:R)<=AD k∧4*Bd r (Cp k:R)*∑q∈BE (∏p∈T,p) r,q<=AD k*r:=by
 filter_upwards[Pd Y] with k X
 intro T W V r U S;apply dY W;exact X r (2^T.card) U S (wY (by omega) V)
lemma Uy{n m:N}(Y:n∣m)(X:m≠0)(d:R):CV n d⊆CV m d:=by
 intro x W;obtain⟨q,V⟩:=y5.mp W;have U:(q:N)∈m.divisors:=y7.mpr ⟨(y7.mp q.property).1.trans Y,X⟩;exact y5.mpr ⟨⟨q,U⟩,V⟩
lemma L8{n m:N}(Y:n∣m)(X:m≠0){a b c d e:R}(W:c<=a)(V:b<=d):zh.real (yJ a b \ CV m e)<=zh.real (yJ c d \ CV n e):=by
 apply MeasureTheory.measureReal_mono
 · exact Set.sdiff_subset_sdiff (jR W V) (Uy Y X e)
 · exact MeasureTheory.measure_ne_top_of_subset wG isCompact_Icc.measure_ne_top
def G0(C:R)(s:N)(S:D):zS:=Ag S (Dq (o s))∩yJ 0 (C*Ah s)
def Bu(C:R)(Y s:N):D:=Bv s∪BL C Y s
def Dn(l c C W:R)(Y s:N)(T:D):Prop:=DS l s (Dq (o s)) (c*Ah s) (C*Ah s) (18*(o s:R)) (T∩Bv s)∧C9 (C*Ah s) W (32*Ad) (G0 C s (T∩Bv s)) (Cg C Y s) (Ch C Y s) T
lemma Nk(C:R)(s:N)(S:D):zC (G0 C s S):=(Gz _ _).inter_right isClosed_Icc
lemma DS.mono_horizon{l d threshold X W countCap:R}{s:N}{T:D}(V:X<=W)(h:DS l s d threshold X countCap T):DS l s d threshold W countCap T:=by
 refine⟨h.1,h.2.1.trans ?_,h.2.2⟩;exact vb (Set.inter_subset_inter Set.Subset.rfl (jR zo V)) ((Gz T d).inter_right isClosed_Icc).measure_ne_top
lemma QD{l I:R}(U:0<l)(S:l<=Z 2)(P:1< I*Z 2)(O:1<=I)(M:I<=2):∃c:R,0<c∧∃C:R,100<=C∧∀X:R,0<X->∀ᶠ s in zc,Q (-(AE I+X)*(o s:R))<=∑T∈(Bv s).powerset.filter (DS l s (Dq (o s)) (c*Ah s) (C*Ah s) (18*(o s:R))),Ab (Bv s) I T:=by
 obtain⟨c,L,C₀,_hC₀,K⟩:=QE U S P O M;refine⟨c,L,max C₀ 100,uz _ _,?_⟩;intro X J;filter_upwards[K X J] with s H
 apply H.trans;apply uJ
 · intro T V
   obtain⟨V,G⟩:=zH.mp V;refine zH.mpr ⟨V,?_⟩;exact G.mono_horizon (ub (uA C₀ 100) (AY s).le)
 · intro T _ _
   exact (A8 (E5 s) (by linarith:0< I) T).le
lemma I1(C:R)(X s:N):∀p∈Bu C X s,p.Prime:=by
 intro p Y;rcases yw.mp Y with Y | Y
 · exact E5 s p Y
 · exact Jo C X s p Y
lemma I2{C:R}(Y:0<C)(X s:N):zm (Bv s) (BL C X s):=by
 apply So Y;intro p W;exact (As.mp W).2.2
lemma LF{C V e:R}{Y s:N}{B:zS}{T:D}:C9 (C*Ah s) V e B (Cg C Y s) (Ch C Y s) (T∩BL C Y s)↔C9 (C*Ah s) V e B (Cg C Y s) (Ch C Y s) T:=by
 have U (i:Fin Y):(T∩BL C Y s)∩Cg C Y s i=T∩Cg C Y s i:=by
  have X:Cg C Y s i⊆BL C Y s:=by
   intro p W;exact mem_union_left _ (yp.mpr ⟨i,zq _,W⟩)
  rw[inter_assoc,yB.mpr X]
 have S (j:Fin (Ae s)):(T∩BL C Y s)∩Ch C Y s j=T∩Ch C Y s j:=by
  have X:Ch C Y s j⊆BL C Y s:=by
   intro p W;exact mem_union_right _ (yp.mpr ⟨j,zq _,W⟩)
  rw[inter_assoc,yB.mpr X]
 simp only[C9,U,S]
lemma Qy{l c C X I q:R}(M:0<C)(L:X*C<=c)(K:0< I)(Y s:N)(J:∀B:zS,zC B->B⊆yJ 0 (C*Ah s)->X*(C*Ah s)<=zh.real B->q<=∑U∈(BL C Y s).powerset.filter (C9 (C*Ah s) X (32*Ad) B (Cg C Y s) (Ch C Y s)),Ab (BL C Y s) I U):q*(∑S∈(Bv s).powerset.filter (DS l s (Dq (o s)) (c*Ah s) (C*Ah s) (18*(o s:R))),Ab (Bv s) I S)<=
   ∑T∈(Bu C Y s).powerset.filter (Dn l c C X Y s),Ab (Bu C Y s) I T:=by
 let gQx:=DS l s (Dq (o s)) (c*Ah s) (C*Ah s) (18*(o s:R));let Step:=fun S U:D=>C9 (C*Ah s) X (32*Ad) (G0 C s S) (Cg C Y s) (Ch C Y s) U
 have H:∀S⊆Bv s,BL C Y s⊆Bu C Y s \ Bv s:=by
  intro S _ p O
  exact ys.mpr ⟨mem_union_right _ O,fun G=>
   disjoint_left.mp (I2 M Y s) G O⟩
 apply Kz (I1 C Y s) (subset_union_left:Bv s⊆Bu C Y s) K (fun _=>BL C Y s) H gQx Step (Dn l c C X Y s)
 · intro S _ P
   apply J (G0 C s S) (Nk C s S) Set.inter_subset_right;have E:=ub L (AY s).le;exact (show X*(C*Ah s)<=c*Ah s by nlinarith).trans P.2.1
 · intro T _ P F
   exact⟨P,LF.mp F⟩
lemma Qz{l I:R}(H:0<l)(G:l<=Z 2)(F:1< I*Z 2)(O:1<=I)(M:I<=2):∃c:R,0<c∧∃C:R,100<=C∧∃Y:R,0<Y∧Y<=1/2∧Y*C<=c∧∃X:N,(1-Y/32)^X<=1/(2:R)^10∧∀U:R,0<U->∀ᶠ s in zc,Q (-(AE I+U)*(o s:R))<=∑T∈(Bu C X s).powerset.filter (Dn l c C Y X s),Ab (Bu C X s) I T:=by
 obtain⟨c,L,C,E,d9⟩:=QD H G F O M;have S:0<C:=by linarith
 let Y:R:=min (c/C) (1/2);have P:0<Y:=lt_min (up L S) (by norm_num)
 have B:Y<=1/2:=xI _ _;have K:Y*C<=c:=(uh S).mp (xy _ _);obtain⟨X,A⟩:=Vw P;refine⟨c,L,C,E,Y,P,B,K,X,A,?_⟩;intro U z;have J:=xf z;filter_upwards[d9 (U/2) J,RQ S P O M J X] with s y x
 have w:=Qy S K (by linarith:0< I) X s x (l:=l)
 have v:=ua y (u1 (-(U/2)*(o s:R))).le;apply ur _ (v.trans w);rw[←u4];apply le_of_eq;congr 1;ring
def FD(s:N):R:=Dq (o s)+2*(((Ae s:R)+1)*(32*Ad))
structure Co (l C:R) (Y s:N) (T X:D)
  (q:Fin (Y+Ae s)->N):Prop where
 core_subset:X⊆T∩Bv s
 core_rate_subset:X⊆BV s
 core_proper:Bs l s X
 selected:∀i,q i∈T∩Be C Y s i.val
 count:T.card<=18*o s+2*(Y+Ae s)
 holes:zh.real (yJ (Bj Y s q+C*Ah s/8) (Bj Y s q+7*(C*Ah s)/8) \CV (∏p∈T,p) (FD s))<=C*Ah s/(2:R)^BO (Ae s)
lemma Sr{C:R}{Y s:N}{T:D}{q₀:Fin Y->N}{q₁:Fin (Ae s)->N}(X:∀i,q₀ i∈T∩Cg C Y s i)(W:∀j,q₁ j∈T∩Ch C Y s j):∀i,wq q₀ q₁ i∈T∩Be C Y s i.val:=by
 intro i;refine wT (fun j=>?_) (fun j=>?_) i
 · simpa only[Fin.append_left,Fin.val_castAdd,Cg] using X j
 · simpa only[Fin.append_right,Fin.val_natAdd,Ch] using W j
lemma Sc(Y s:N)(q₀:Fin Y->N)(q₁:Fin (Ae s)->N):Bj Y s (wq q₀ q₁)=(∑i,Z (q₀ i:R))+(∑j,Z (q₁ j:R))+((Ae s:R)+1)*(32*Ad):=by
 simp only[Bj,G1,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
lemma Dn.exists_certificate{l c C V:R}{Y s:N}{T:D}(X:0<C)(d9:V<=32)(B:(1-V/32)^Y<=1/(2:R)^10)(J:T⊆Bu C Y s)(P:Dn l c C V Y s T):∃O:D,∃q:Fin (Y+Ae s)->N,Co l C Y s T O q:=by
 let S:=T∩Bv s;let U:=T∩BL C Y s
 have M:S∪U=T:=by
  dsimp[S,U];rw[←yg];exact yA.mpr J
 have A:∀p∈T,p.Prime:=fun p L=>I1 C Y s p (J L);have z:zm S U:=(I2 X Y s).mono inter_subset_right inter_subset_right;have H:=LF.mpr P.2;have y:=H.card inter_subset_right (Jh X Y s) (Jj X Y s) (Jp X Y s);have x:S.card<=18*o s:=mod_cast P.1.2.2
 have w:T.card<=18*o s+2*(Y+Ae s):=by
  rw[←M,card_union_of_disjoint z];exact Nat.add_le_add x y.le
 have v:zm S (BL C Y s):=(I2 X Y s).mono_left inter_subset_right;have u:G0 C s S⊆Ag S (Dq (o s)):=jF
 obtain⟨q₀,q₁,G,F,W⟩:=H.divisor_support inter_subset_right (Nk C s S) u (uq X (AY s)) d9 (by positivity [BZ]:0<=32*Ad) B
  (Jh X Y s) (Jj X Y s)
  (Jp X Y s) v (by rwa [M])
 obtain⟨O,E,t⟩:=P.1.1;refine⟨O,wq q₀ q₁,E.trans inter_subset_left,E.trans inter_subset_right,t,?_,w,?_⟩
 · apply Sr
   · intro i
     exact yo.mpr ⟨(yo.mp (yo.mp (G i)).1).1,(yo.mp (G i)).2⟩
   · intro j
     exact yo.mpr ⟨(yo.mp (yo.mp (F j)).1).1,(yo.mp (F j)).2⟩
 · dsimp only at W
   change zh.real (yJ _ _ \ CV (∏p∈S∪U,p) _)<=_ at W;rw[M] at W;rw[Sc];have r:=fF (uq X (AY s)).le (Ae s);apply ur (L8 (dvd_refl _) (yz.mpr (fun p L=>(A p L).ne_zero)) (by linarith) (by linarith)) W
lemma R1(Y:N):zg (fun s=>((((Y+Ae s:N):R)+1)^2)/Ay (o s)) zc (𝓝 0):=by
 have X:=((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num:(1:R)<8)).comp El).const_mul (((Y:R)+9)^2)
 simp only[zl] at X;apply xA (fun _=>by positivity) (fun s=>?_) X
 have V:(1:R)<=Ac s:=mod_cast B6 s
 have W:((Y+Ae s:N):R)+1<=((Y:R)+9)*Ac s:=by
  simp only[Ae,yZ,yY,yT];nlinarith[yK (α:=R) Y]
 have U:(8:R)^Ac s<=Ay (o s):=by
  have h:=H3 s;simpa only[pow_mul,show (2:R)^3=8 by norm_num] using h
 have T:=ul (by positivity:
  0<=((Y+Ae s:N):R)+1) W 2
 calc
  _<=(((Y:R)+9)*Ac s)^2/(8:R)^Ac s:=by gcongr
  _=_:=by simp only[y4];ring
lemma Lr:∀ᶠ s in zc,AW (o s)<=Q (o s:R):=by
 have Y:zg (fun s=>Z (AW (o s))/(o s:R)) zc (𝓝 (Z 2)):=by
  have h:=Lt.mul_const (Z 2);simp only[zu] at h;apply h.congr'
  exact yX fun s=>by
   have X:Z (2:R)≠0:=(uU (by norm_num:(1:R)<2)).ne'
   simp only[xo,mul_div_mul_right _ _ X]
 filter_upwards[Y.eventually_lt_const (by linarith[log_two_lt_d9]:Z (2:R)<1)] with s W
 have V:(0:R)< o s:=mod_cast AH s;have U:0<AW (o s):=(by positivity:(0:R)<2^o s).trans_le (HU s)
 exact (u0 U).mp (by have h:=(ui V).mp W;linarith)
lemma R5{C:R}(T:100<=C)(Y:N):∀ᶠ s in zc,∀q:Fin (Y+Ae s)->N,(∀i,q i∈Be C Y s i.val)->2*Z (Ai s (o s))<=AR C Y s q∧AR C Y s q<=(Ay (o s):R)/16*Z (Ai s (o s))∧AR C Y s q<=Q (o s:R):=by
 have X:0<C:=by linarith
 have H:=Sb X;have V:=(R1 Y).const_mul (240*DC C);simp only[zl] at V;filter_upwards[V.eventually_lt_const (by norm_num:(0:R)<1),HZ X Y,Lr] with s S P O
 intro q W;have M:0<Z (Ai s (o s)):=(uU (Fx _ _));have G:0<=AX s:=by unfold AX;positivity
 have F:0<=C*Ah s:=ue X.le (AY s).le
 have U:AR C Y s q<=BR C Y s q+C*Ah s:=by
  unfold AR;linarith
 have L:(0:R)<Ay (o s):=by
  exact_mod_cast G3 (AH s)
 have K:15*DC C*((((Y+Ae s:N):R)+1)^2)<=(Ay (o s):R)/16:=by
  have h:=(ui L).mp (show 240*DC C*((((Y+Ae s:N):R)+1)^2)/Ay (o s)<1 by simpa only[ut] using S)
  nlinarith
 refine⟨(Gg T q W).1,?_,?_⟩
 · calc
    _<=DC C*((((Y+Ae s:N):R)+1)^2)*Ah s:=U.trans (LG X q W)
    _<=DC C*((((Y+Ae s:N):R)+1)^2)*(15*Z (Ai s (o s))):=by
     gcongr;exact (Jk s).2
    _<=_:=by nlinarith[ub K M.le]
 · apply (U.trans (P q W)).trans
   apply ur _ O;have E:(1:R)<=o s:=mod_cast AH s
   have J:(o s:R)<=(o s:R)^3:=by
    nlinarith[uk ((o s:R)-1)]
   exact ub J (AY s).le
lemma R6{C:R}(W:100<=C){Y s:N}(q:Fin (Y+Ae s)->N)(V:∀i,q i∈Be C Y s i.val):zm (Bv s∪BL C Y s) (Af (AR C Y s q) (BR C Y s q)):=by
 apply disjoint_left.mpr;intro p U T;have X:0<C:=by linarith
 have L:=(Gg W q V).2;have K:=(As.mp T).2.1;rcases yw.mp U with S | P
 · have O:=(As.mp S).2.2
   have M:=H0 X s (Y+Ae s);rw[Jl] at M;linarith
 · have O:=(H2 X P).2
   linarith
lemma R8{C:R}(S:100<=C)(Y:N):∀ᶠ s in zc,∀q:Fin (Y+Ae s)->N,(∀i,q i∈Be C Y s i.val)->BL C Y s∪ Af (AR C Y s q) (BR C Y s q)⊆A4 s:=by
 have W:0<C:=by linarith
 filter_upwards[HZ W Y] with s P
 intro q U p X;have M:=P q U;have L:0<=C*Ah s:=ue W.le (AY s).le
 have K:0<=AX s:=by
  unfold AX;exact un (uV (Fx _ _).le) (by norm_num)
 have J:(1:R)<=o s:=mod_cast AH s
 have T:(o s:R)*Ah s<=AW (o s):=by
  apply ub _ (AY s).le;nlinarith[uk ((o s:R)-1)]
 apply Ho.mpr;rcases yw.mp X with X | X
 · refine⟨Jo C Y s p X,?_⟩
   have V:=(H2 W X).2;have O:=(Gg S q U).2;unfold AR at O;exact (show Z (p:R)<=(o s:R)*Ah s by linarith).trans T
 · have V:=As.mp X
   exact⟨V.1,(show Z (p:R)<=(o s:R)*Ah s by linarith[V.2.2]).trans T⟩
lemma R9{C:R}(X:100<=C){Y s:N}(q:Fin (Y+Ae s)->N)(W:∀i,q i∈Be C Y s i.val):Z (AQ s (AR C Y s q):R)+(5/4:R)*Z (Ai s (o s))<=Bj Y s q+C*Ah s/2:=by
 have S:(1:R)<=o s:=mod_cast AH s;have V:(1:R)<=(2:R)^o s:=uo (by norm_num)
 have U:1<=Z (Ai s (o s)):=(show 1<=(o s:R)^2*(2:R)^o s by nlinarith).trans
   (E2 _ _)
 have T:=(HX U (Gg X q W).1).2.2;have P:=(Jk s).1;have O:1<=Ah s:=V.trans (Df s);have M:=ub X (AY s).le;unfold AR BR at T ⊢;nlinarith
lemma SI{k:N}(Y:0<k):Ay k<=k:=by
 apply Nat.ceil_le.mpr;exact rpow_le_self_of_one_le (by exact_mod_cast Y) (by norm_num:(3/4:R)<=1)
lemma Sx(Y:N):∀ᶠ s in zc,2*(Y+Ae s)<=o s:=by
 filter_upwards[(HY Y).eventually_lt_const (by norm_num:(0:R)<1)] with s X
 have W:(0:R)< o s:=mod_cast AH s;have h:=(ui W).mp X
 have V:2*(((Y+Ae s:N):R))<=o s:=by
  push_cast at h ⊢;nlinarith[uk ((Y:R)+Ae s)]
 exact_mod_cast V
lemma Ti(Y:N):∀ᶠ s in zc,18*o s+2*(Y+Ae s)+Ay (o s)<=20*o s:=by
 filter_upwards[Sx Y] with s X
 have W:=SI (AH s);omega
lemma UB{b n r:N}{S:D}(Y:0<b)(W:n≠0)(V:b*∏p∈S,p∣n)(U:b< r)(T:∀p∈S,p*b< r):EK b S⊆BE n r:=by
 intro d X
 have P:d∣n:=by
  obtain⟨i,_,rfl⟩:=yq.mp X;exact (Uz b S i).trans V
 refine zH.mpr ⟨y7.mpr ⟨P,W⟩,?_⟩;rcases bD.mp X with O | ⟨p,M,e,L,rfl⟩
 · exact (wx Y (y7.mp O).1).trans_lt U
 · exact (wP p (wx Y (y7.mp L).1)).trans_lt (T p M)
lemma L9{b n r:N}{S:D}(X:0<b)(W:n≠0)(V:∀p∈S,p.Prime)(U:∀p∈S,¬p∣b)(T:b∣n)(P:(∏p∈S,p)∣n)(O:b< r)(M:∀p∈S,p*b< r):EK b S⊆BE n r:=by
 have L:yP b (∏p∈S,p):=jO (fun p Y=>((V p Y).coprime_iff_not_dvd.mpr (U p Y)).symm);exact UB X W (L.mul_dvd_of_dvd_of_dvd T P) O M
lemma UC{b n r:N}{S:D}(V:0<b)(U:n≠0)(Y:∀p∈S,p.Prime)(T:S.Nonempty)(P:∀p∈S,¬p∣b)(O:b∣n)(M:(∏p∈S,p)∣n)(X:∀p∈S,p*b< r):EK b S⊆BE n r:=by
 obtain⟨p,W⟩:=T;have L:b< r:=(Nat.le_mul_of_pos_left b (Y p W).pos).trans_lt (X p W);exact L9 V U Y P O M L X
lemma BP.divisorCoinsBelow_localizes{T S:D}{n r:N}{Y U:R}(W:BP T Y U S)(V:∀p∈T,p.Prime)(P:∀p∈S,p.Prime)(O:∀p∈S,¬p∣∏q∈T,q)(G:0<U)(M:EK (∏p∈T,p) S⊆BE n r){jn:zi (1:R)}(L:Aw (fun q:BE n r=>q.val) jn<=1/Y^2):‖jn‖*Q (Z (U/2))<=1/2:=by
 have K:(∑q∈BE n r,‖q • jn‖^2)<=1/Y^2:=by
  rw[←xT (BE n r) (fun q:N=>‖q • jn‖^2)];exact L
 have J:(∑q∈EK (∏p∈T,p) S,‖q • jn‖^2)<=(1/Y)^2:=by
  simpa only[div_pow,z9] using (uJ M (fun _ _ _=>uk _)).trans K
 have H:=W.actual_star_localizes V P O J;rw[u3 (by positivity:0<U/2)]
 calc
  _<=(1/U)*(U/2):=ub H (by positivity)
  _=_:=by field_simp
lemma BP.divisorCoinsBelow_localizes_of_nonempty{T S:D}{n r:N}{Y U:R}(O:BP T Y U S)(X:∀p∈T,p.Prime)(W:∀p∈S,p.Prime)(M:S.Nonempty)(V:∀p∈S,¬p∣∏q∈T,q)(L:0<U)(K:n≠0)(J:(∏p∈T,p)∣n)(H:(∏p∈S,p)∣n)(G:∀p∈S,p*(∏q∈T,q)< r){jn:zi (1:R)}(F:Aw (fun q:BE n r=>q.val) jn<=1/Y^2):‖jn‖*Q (Z (U/2))<=1/2:=by
 exact O.divisorCoinsBelow_localizes X W V L (UC (uO fun p E=>(X p E).pos) K W M V J H G) F
def Gd(I:R)(s:N):R:=∑T∈(A4 s).powerset,Ab (A4 s) I T*BI (Dd s) (fun t=>1/(t:R)) T
lemma Q9{I:R}(T:1<=I)(S:∀X:R,0<X->∀ᶠ s:N in zc,Q (-(AE I+X)*(o s:R))<=Gd I s){q X:R}(P:1< q)(d9:0<X):∃ᶠ t:N in zc,-Z (AU t)/Z (Z (t:R))<=DR I q+X:=by
 have O:0< q:=by linarith
 have B:0< q-1:=by linarith
 have A:0<Z (2:R):=uU (by norm_num)
 let e₁:=X*(q-1)*Z 2/(4*q);let e₂:=X*(q-1)/4;have M:0<e₁:=by dsimp[e₁];positivity
 have L:0<e₂:=by dsimp[e₂];positivity
 have K:∀ᶠ s:N in zc,∃t∈Dd s,-Z (AU t)/Z (Z (t:R))<=DR I q+X:=by
  filter_upwards[S e₁ M,Rc T O.le L,Rh] with s V J H
  have G:Q (-((AE I+e₁)/Z 2)*((o s:R)*Z 2))<=Gd I s:=by
   convert V using 1;congr 1;field_simp
  obtain⟨t,W,U⟩:=ek (DW s) H (fun t W=>one_div_pos.mpr (by exact_mod_cast (FS.mp W).1))
   (yH.trans_le T) P (HV s)
   (fun _ W=>Ri W) G J
  refine⟨t,W,U.trans ?_⟩
  have F:(q*((AE I+e₁)/Z 2)+(I ^q-1-q*(I-1)+e₂))/(q-1)=DR I q+X/2:=by
   unfold DR AE GV;dsimp[e₁,e₂];field_simp;ring
  rw[F];linarith
 apply frequently_atTop.mpr;intro zN;obtain⟨s,V,E⟩:=(K.and (Rg zN)).exists;obtain⟨t,W,U⟩:=V;exact⟨t,E t W,U⟩
lemma Co.rough_holes{l C:R}{Y s:N}{T W H:D}{q:Fin (Y+Ae s)->N}(V:Co l C Y s T W q)(U:∀p∈T∪H,p.Prime):zh.real (yJ (Bj Y s q+C*Ah s/8) (Bj Y s q+7*(C*Ah s)/8) \CV (∏p∈T∪H,p) (FD s))<=C*Ah s/(2:R)^BO (Ae s):=by
 apply ur (L8 (xW T (T∪H) id subset_union_left) (yz.mpr (fun p S=>(U p S).ne_zero)) zo zo) V.holes
lemma SA(Y:N):∀ᶠ s:N in zc,∀l C:R,∀T W H:D,∀q:Fin (Y+Ae s)->N,Co l C Y s T W q->H.card<=Ay (o s)->(T∪H).card<=20*o s:=by
 filter_upwards[Ti Y] with s V
 intro l C T W H q U S;exact (card_union_le T H).trans ((Nat.add_le_add U.count S).trans V)
lemma Sy(Y:N):∀ᶠ s:N in zc,∀l C:R,∀T W H:D,∀q:Fin (Y+Ae s)->N,Co l C Y s T W q->(∀p∈T∪H,p.Prime)->H.card<=Ay (o s)->∀r:N,0< r->Z (2*(r:R))<=Q (2*(o s:R))->Bd r (Cp (o s):R)<=AD (o s)∧4*Bd r (Cp (o s):R)*∑a∈BE (∏p∈T∪H,p) r,a<=AD (o s)*r:=by
 filter_upwards[SA Y,B7.eventually (dZ (by norm_num:(0:R)<=2))]
  with s V U
 intro l C T W H q S P O r M L;exact U (T∪H) P (V l C T W H q S O) r M L
lemma Rb{s:N}{zR:D}{I a b c:R}(X:0< I)(gQx:D->Prop)(W:Q (-a*(o s:R))<=∑T∈(A4 s).powerset.filter (Eb s zR gQx),Ab (A4 s) I T)(V:∀T⊆A4 s,Eb s zR gQx T->Q (-b*(o s:R))<=BI (Dd s) (fun t=>1/(t:R)) T)(O:a+b<=c):Q (-c*(o s:R))<=Gd I s:=by
 have U:=eo (DW s) (fun _ _=>by positivity:
   ∀t∈Dd s,0<=1/(t:R)) X (Eb s zR gQx)
  (fun T S P=>V T (ym.mp S) P)
 calc
  _<=Q (-(a+b)*(o s:R)):=yk.mpr (by nlinarith[yK (α:=R) (o s)])
  _=Q (-b*(o s:R))*Q (-a*(o s:R)):=by
   rw[←u4];congr 1;ring
  _<=_:=(ua W (u1 _).le).trans U
lemma Q8{I rate:R}(S:1<=I)(zR:N->D)(gQx:N->D->Prop)(P:∀s,zR s⊆A4 s)(O:∀s,∀p∈zR s,Aj (o s)<Z (p:R))(W:∀Y:R,0<Y->∀ᶠ s:N in zc,Q (-(rate+Y)*(o s:R))<=∑T∈(zR s).powerset.filter (gQx s),Ab (zR s) I T)(V:∀Y:R,0<Y->∀ᶠ s:N in zc,∀T⊆A4 s,Eb s (zR s) (gQx s) T->Q (-Y*(o s:R))<=BI (Dd s) (fun t=>1/(t:R)) T):
  ∀Y:R,0<Y->∀ᶠ s:N in zc,Q (-(rate+Y)*(o s:R))<=Gd I s:=by
 intro Y K;have U:0<Y/3:=by positivity
 filter_upwards[Tq S U,W (Y/3) U,V (Y/3) U] with s M W V
 have L:Q (-(rate+Y/3+Y/3)*(o s:R))<=∑T∈(A4 s).powerset.filter (Eb s (zR s) (gQx s)),Ab (A4 s) I T:=by
  calc
   _=Q (-(Y/3)*(o s:R))*Q (-(rate+Y/3)*(o s:R)):=by
    rw[←u4];congr 1;ring
   _<=_:=(ua W (u1 _).le).trans (M (zR s) (P s) (O s) (gQx s))
 exact Rb (yH.trans_le S) (gQx s) L V (by linarith)
def Cw(s:N):D:=(A4 s).filter (fun p:N=>Aj (o s)<Z (p:R))
lemma Th(s:N):∀p∈Cw s,p.Prime:=fun p Y=>DW s p (zH.mp Y).1
lemma QB(s:N):Bv s⊆Cw s:=by
 intro p Y;exact zH.mpr ⟨QA s Y,(As.mp Y).2.1⟩
lemma Sj{C:R}(W:0<C)(Y:N):∀ᶠ s in zc,AL C s (Y+Ae s)<=AW (o s):=by
 have X:=(HY Y).const_mul (BB C);simp only[zl] at X;filter_upwards[X.eventually_lt_const (by norm_num:(0:R)<1)] with s V
 have U:(0:R)< o s:=mod_cast AH s
 have T:BB C*((Y:R)+(Ae s:R)+1)^2<=o s:=by
  have h:=(ui U).mp (show BB C*((Ae s+Y+1:N):R)^2/o s<1 by simpa only[ut] using V)
  push_cast at h;nlinarith
 have M:(1:R)<=(Y:R)+(Ae s:R)+1:=by
  linarith[yK (α:=R) Y,yK (α:=R) (Ae s)]
 have S:=ua (show (Y:R)+(Ae s:R)+1<=((Y:R)+(Ae s:R)+1)^2 by nlinarith)
  (DX W).le
 have P:(1:R)<=o s:=mod_cast AH s
 have O:(o s:R)<=(o s:R)^3:=by
  simpa only[pow_one] using um P (by norm_num:1<=(3:N))
 have h:=ub ((S.trans T).trans O) (AY s).le;simpa only[AL,AW,Jl,yZ] using h
lemma Sp{C:R}(X:0<C)(Y:N):∀ᶠ s in zc,BL C Y s⊆Cw s:=by
 filter_upwards[Sj X Y] with s V
 intro p W;obtain⟨U,T⟩:=H2 X W;exact zH.mpr ⟨Ho.mpr ⟨Jo C Y s p W,T.le.trans V⟩,(E4 _).trans_lt U⟩
lemma Qx{C:R}(X:0<C)(Y:N):∀ᶠ s in zc,Bu C Y s⊆Cw s:=by
 filter_upwards[Sp X Y] with s W
 exact union_subset (QB s) W
lemma R7{C:R}(X:100<=C)(Y:N):∀ᶠ s in zc,∀q:Fin (Y+Ae s)->N,(∀i,q i∈Be C Y s i.val)->Af (AR C Y s q) (BR C Y s q)⊆Cw s \ Bu C Y s:=by
 filter_upwards[R8 X Y] with s U
 intro q W p V;have T:0<C:=by linarith
 have S:=(Gg X q W).2;have P:=H0 T s (Y+Ae s);have O:=E4 (o s);have M:=(As.mp V).2.1;refine ys.mpr ⟨zH.mpr ⟨U q W (mem_union_right _ V),?_⟩,?_⟩
 · exact O.trans_lt (P.trans (S.trans M))
 · intro L
   exact disjoint_left.mp (R6 X q W) L V
def De(C:R)(Y s:N)(q:Fin (Y+Ae s)->N):D:=Af (AR C Y s q) (BR C Y s q)
def Fr(X:D)(C:R)(Y s:N)(q:Fin (Y+Ae s)->N)(U:D):Prop:=U.card=Ay (o s)∧BP X (Bf (o s)) (AQ s (AR C Y s q)) U
def F3(l c C W:R)(Y s:N)(T:D):Prop:=Dn l c C W Y s (T∩Bu C Y s)∧∃kZ:D,∃q:Fin (Y+Ae s)->N,Co l C Y s (T∩Bu C Y s) kZ q∧Fr kZ C Y s q (T∩De C Y s q)
lemma Rl(X:D)(C I:R)(Y s:N)(q:Fin (Y+Ae s)->N):HW X s I (AR C Y s q)=∑U∈(De C Y s q).powerset.filter (Fr X C Y s q),Ab (De C Y s q) I U:=by
 have V:AR C Y s q+AX s=BR C Y s q:=sub_add_cancel _ _;simp only[HW,D8,V,De,Fr];congr 1;ext U;simp only[zH,Fr]
lemma SE{l C I T:R}(S:100<=C)(P:(501/500:R)*Q l<5/4)(O:1<=I)(M:I<=2)(L:0<T)(Y:N):∀ᶠ s in zc,∀X:D,Bs l s X->∀q:Fin (Y+Ae s)->N,(∀i,q i∈Be C Y s i.val)->Q (-T*o s)<=∑U∈(De C Y s q).powerset.filter (Fr X C Y s q),Ab (De C Y s q) I U:=by
 filter_upwards[R5 S Y,Rm P O M L] with s K J
 intro X H q G;obtain⟨F,E,d9⟩:=K q G;simpa only[Rl] using J X H (AR C Y s q) F E d9
lemma SB{l c C P I a:R}(o9:100<=C)(F:P<=32){Y s:N}(E:(1-P/32)^Y<=1/(2:R)^10)(H:0< I)(d9:Bu C Y s⊆Cw s)(B:∀q:Fin (Y+Ae s)->N,(∀i,q i∈Be C Y s i.val)->De C Y s q⊆Cw s \ Bu C Y s)(A:∀kZ:D,Bs l s kZ->∀q:Fin (Y+Ae s)->N,(∀i,q i∈Be C Y s i.val)->a<=∑U∈(De C Y s q).powerset.filter (Fr kZ C Y s q),Ab (De C Y s q) I U):
  a*(∑S∈(Bu C Y s).powerset.filter (Dn l c C P Y s),Ab (Bu C Y s) I S)<=∑T∈(Cw s).powerset.filter (F3 l c C P Y s),Ab (Cw s) I T:=by
 have z:0<C:=by linarith
 have y (S:D) (V:S⊆Bu C Y s) (X:Dn l c C P Y s S):∃kZ:D,∃q:Fin (Y+Ae s)->N,Co l C Y s S kZ q:=X.exists_certificate z F E V;choose kZ q G using y
 let q9:=fun S:D=>
  if h:S⊆Bu C Y s∧Dn l c C P Y s S
  then De C Y s (q S h.1 h.2) else ∅
 let Step:=fun S U:D=>
  ∃kZ:D,∃q:Fin (Y+Ae s)->N,Co l C Y s S kZ q∧q9 S=De C Y s q∧Fr kZ C Y s q U
 have x:∀S⊆Bu C Y s,q9 S⊆Cw s \ Bu C Y s:=by
  intro S V;by_cases X:Dn l c C P Y s S
  · have M:q9 S=De C Y s (q S V X):=by
     simp only[q9,dif_pos (And.intro V X)]
    rw[M];exact B _ (fun i=>(yo.mp ((G S V X).selected i)).2)
  · have w:¬(S⊆Bu C Y s∧Dn l c C P Y s S):=fun h=>X h.2
    simp only[q9,dif_neg w,empty_subset]
 apply Kz (Th s) d9 H q9 x (Dn l c C P Y s) Step (F3 l c C P Y s)
 · intro S V X
   have M:q9 S=De C Y s (q S V X):=by
    simp only[q9,dif_pos (And.intro V X)]
   have L:=G S V X;rw[M];apply (A _ L.core_proper _ (fun i=>(yo.mp (L.selected i)).2)).trans;apply uJ
   · intro U K
     obtain⟨K,J⟩:=zH.mp K;exact zH.mpr ⟨K,kZ S V X,q S V X,L,M,J⟩
   · intro U _ _
     exact (A8 (fun p v=>(As.mp v).1) H U).le
 · intro T _ X u
   obtain⟨S,q,t,r,J⟩:=u;refine⟨X,S,q,t,?_⟩;simpa only[r] using J
lemma SD{l c C U I:R}(P:100<=C)(M:U<=32)(Y:N)(L:(1-U/32)^Y<=1/(2:R)^10)(K:(501/500:R)*Q l<5/4)(J:1<=I)(H:I<=2)(G:∀X:R,0<X->∀ᶠ s in zc,Q (-(AE I+X)*(o s:R))<=∑S∈(Bu C Y s).powerset.filter (Dn l c C U Y s),Ab (Bu C Y s) I S):∀X:R,0<X->∀ᶠ s in zc,Q (-(AE I+X)*(o s:R))<=∑T∈(Cw s).powerset.filter (F3 l c C U Y s),
     Ab (Cw s) I T:=by
 intro X F;have E:0<C:=by linarith
 have O:=xf F;filter_upwards[G (X/2) O,Qx E Y,R7 P Y,SE P K J H O Y] with s d9 B A z
 have y:=SB P M L (by linarith:0< I) B A z
  (l:=l) (c:=c)
 have x:=ua d9 (u1 (-(X/2)*o s)).le;apply ur _ (x.trans y);rw[←u4];apply le_of_eq;congr 1;ring
lemma SC{l I:R}(M:0<l)(L:l<=Z 2)(K:1< I*Z 2)(J:(501/500:R)*Q l<5/4)(U:1<=I)(S:I<=2):∃c:R,0<c∧∃C:R,100<=C∧∃Y:R,0<Y∧Y<=1/2∧Y*C<=c∧∃W:N,(1-Y/32)^W<=1/(2:R)^10∧∀wX:R,0<wX->∀ᶠ s in zc,Q (-(AE I+wX)*(o s:R))<=∑T∈(Cw s).powerset.filter (F3 l c C Y W s),Ab (Cw s) I T:=by
 obtain⟨c,H,C,P,Y,G,F,E,W,O,d9⟩:=Qz M L K U S;exact⟨c,H,C,P,Y,G,F,E,W,O,SD P (by linarith) W O J U S d9⟩
lemma SM{k:N}(Y:0<k):(1:R)<Bf k:=by
 have X:(0:R)<k:=mod_cast Y
 exact (one_lt_exp_iff.mpr (by positivity:(0:R)<(k:R)^3)).trans_le
  (y1 _)
lemma S6{l:R}(O:(501/500:R)*Q l<5/4):∀ᶠ s in zc,∀T:D,T⊆BV s->Bs l s T->Z (∏p∈T,p:N)< (5/4:R)*Z (Ai s (o s)):=by
 filter_upwards[LQ O] with s M
 intro T W L
 have K:BQ T s (AF s)=T:=by
  unfold BQ;rw[wJ (AF s)];exact yA.mpr W
 have V:=M T L (AF s) (H5 s) zo;rw[K,F9] at V;have J:∀p∈T,p.Prime:=fun p Y=>H8 s p (W Y)
 have S:(0:R)<(∏p∈T,p:N):=by
  exact_mod_cast uO (fun p Y=>(J p Y).pos)
 have H:(∏p∈T,p:N)<=∑U:A1 T,Av T U:=by
  rw[GP];exact prod_le_prod' fun p _=>Nat.le_add_left p 1
 have P:((∏p∈T,p:N):R)<=(∑U:A1 T,Av T U:N):=mod_cast H;have G:=S.trans_le P
 have F:((∏p∈T,p:N):R)<Ai s (o s)^(5/4:R):=by
  apply lt_of_le_of_lt P;exact (lt_mul_of_one_lt_left G (SM (AH s))).trans_le V
 have E:=log_lt_log S F;rwa [log_rpow (Dp _ _)] at E
lemma Co.high_mark_below_divisor{l C:R}{Y s:N}{T X S:D}{q:Fin (Y+Ae s)->N}(U:Co l C Y s T X q)(L:100<=C)(z:Z (∏p∈X,p:N)< (5/4:R)*Z (Ai s (o s)))(K:S⊆Af (AR C Y s q) (BR C Y s q)){r:N}(J:r∈(∏p∈T∪S,p).divisors)(y:Bj Y s q+C*Ah s/2<=Z (r:R)):∀p∈S,p*(∏t∈X,t)< r:=by
 have H:∀i,q i∈Be C Y s i.val:=fun i=>(yo.mp (U.selected i)).2;have G:∀p∈X,p.Prime:=fun p W=>E5 s p (yo.mp (U.core_subset W)).2
 have P:(0:R)<(∏p∈X,p:N):=by
  exact_mod_cast uO (fun p W=>(G p W).pos)
 have F:(0:R)< r:=mod_cast wE J;have x:=R9 L q H;intro p W;have O:=As.mp (K W);have V:(0:R)<p:=mod_cast O.1.pos
 have E:(p:R)<=AQ s (AR C Y s q):=by
  apply ((u0 V).mp O.2.2).trans;have d9:=y1 (Q (AR C Y s q+AX s));simpa only[AQ,AR,sub_add_cancel] using d9
 have w:=uX V E
 have B:Z ((p:R)*(∏t∈X,t:N))<Z (r:R):=by
  rw[uW V.ne' P.ne'];linarith
 have A:=(xR (uq V P) F).mp B;exact_mod_cast A
lemma Co.high_prime_fresh{l C:R}{X s:N}{T Y S:D}{q:Fin (X+Ae s)->N}(V:Co l C X s T Y q)(M:100<=C)(E:Z (∏p∈Y,p:N)< (5/4:R)*Z (Ai s (o s)))(L:S⊆Af (AR C X s q) (BR C X s q)):∀p∈S,¬p∣∏t∈Y,t:=by
 have K:∀i,q i∈Be C X s i.val:=fun i=>(yo.mp (V.selected i)).2;have J:∀p∈Y,p.Prime:=fun p W=>E5 s p (yo.mp (V.core_subset W)).2;have U:0<∏p∈Y,p:=uO (fun p W=>(J p W).pos);have H:(0:R)<(∏p∈Y,p:N):=mod_cast U;have d9:0<Z (Ai s (o s)):=uU (Fx _ _);have B:=(Gg M q K).1;intro p W;have P:=As.mp (L W);have G:(0:R)<p:=mod_cast P.1.pos;have F:=(xR H G).mp (show Z (∏t∈Y,t:N)<Z (p:R) by linarith[P.2.1])
 exact Nat.not_dvd_of_pos_of_lt U (by exact_mod_cast F)
lemma Co.divisor_phase_localizes{l C:R}{Y s:N}{T X S:D}{q:Fin (Y+Ae s)->N}(V:Co l C Y s T X q)(P:100<=C)(O:Z (∏p∈X,p:N)< (5/4:R)*Z (Ai s (o s)))(U:S⊆Af (AR C Y s q) (BR C Y s q))(J:S.Nonempty)(H:BP X (Bf (o s)) (AQ s (AR C Y s q)) S){r:N}(M:r∈(∏p∈T∪S,p).divisors)(G:Bj Y s q+C*Ah s/2<=Z (r:R)){jn:zi (1:R)}
  (F:Aw (fun d:BE (∏p∈T∪S,p) r=>d.val) jn<=1/(Bf (o s):R)^2):
  ‖jn‖*Q (Z ((AQ s (AR C Y s q):R)/2))<=1/2:=by
 have E:∀p∈X,p.Prime:=fun p W=>E5 s p (yo.mp (V.core_subset W)).2;have d9:∀p∈S,p.Prime:=fun p W=>(As.mp (U W)).1;have B:(0:R)<AQ s (AR C Y s q):=(u1 _).trans_le (y1 _);apply H.divisorCoinsBelow_localizes_of_nonempty E d9 J (V.high_prime_fresh P O U) B (y7.mp M).2 (xW X (T∪S) id (fun p W=>mem_union_left S (yo.mp (V.core_subset W)).1)) (xW S (T∪S) id subset_union_right) (V.high_mark_below_divisor P O U M G) F
lemma Sz{l C:R}(P:(501/500:R)*Q l<5/4)(O:100<=C)(Y:N):∀ᶠ s in zc,∀T X S:D,∀q:Fin (Y+Ae s)->N,Co l C Y s T X q->S⊆Af (AR C Y s q) (BR C Y s q)->S.Nonempty->BP X (Bf (o s)) (AQ s (AR C Y s q)) S->∀r∈(∏p∈T∪S,p).divisors,Bj Y s q+C*Ah s/2<=Z (r:R)->∀jn:zi (1:R),Aw (fun d:BE (∏p∈T∪S,p) r=>d.val) jn<=1/(Bf (o s):R)^2->
     ‖jn‖*Q (Z ((AQ s (AR C Y s q):R)/2))<=1/2:=by
 filter_upwards[S6 P] with s M
 intro T X S q V L K J r H G jn F;exact V.divisor_phase_localizes O (M X V.core_rate_subset V.core_proper) L K J H G F
def Ei(s:N):R:=(o s:R)^3/100
def Cf(s:N):R:=FD s+Ei s
lemma LJ(s:N):0<=FD s:=by
 unfold FD Dq Aj;positivity [BZ]
lemma LA(s:N):0<Ei s:=by
 unfold Ei;positivity [AH s]
lemma Rv(s:N):0<Cf s:=yb (LJ s) (LA s)
lemma Lz:∀ᶠ s in zc,Cf s<=(o s:R)^3/20:=by
 filter_upwards[RZ (by norm_num:(0:R)<1/1000)] with s W
 have Y:(1:R)<=Ae s:=mod_cast Jg s;have X:0<=32*Ad:=by positivity [BZ]
 have V:=ub Y X;unfold Cf Ei FD Dq Aj;nlinarith[show 0<=(o s:R)^3 by positivity]
lemma LB{C:R}(Y:100<=C){s:N}(U:Cf s<=(o s:R)^3/20):2<Cp (o s)∧2*(Cf s+Z 4)<=C*Ah s/4∧Q (2*Cf s)<=(Cp (o s):R)/2∧Ei s+Cf s+Z 2<=C*Ah s/8:=by
 have X:(1:R)<=o s:=mod_cast AH s;have T:1<=(o s:R)^3:=uo X;have S:10*(o s:R)^3<=Ah s:=E4 _;have P:=ub Y (AY s).le;have O:Z (2:R)<9/10:=by linarith[log_two_lt_d9]
 have M:Z (4:R)<=3:=by
  have h:=uT (by norm_num:(0:R)<4)
  norm_num at h;exact h
 have W:=(KY (o s)).1;refine⟨?_,?_,?_,?_⟩
 · have h:(2:R)<Q ((o s:R)^3):=(log_lt_iff_lt_exp (by norm_num:(0:R)<2)).mp (by linarith)
   exact_mod_cast h.trans_le W
 · nlinarith
 · have V:=yk.mpr (show 2*Cf s+Z 2<=(o s:R)^3 by
    nlinarith)
   rw[u4,u3 (by norm_num:(0:R)<2)] at V
   linarith
 · unfold Ei
   nlinarith
lemma Rz{C:R}(Y:0<=C):∀ᶠ s in zc,C*Ah s/(2:R)^BO (Ae s)<Ei s:=by
 filter_upwards[St Y] with s W
 have X:(0:R)< o s:=mod_cast AH s;unfold Ei;nlinarith[zB X 3]
lemma RB{C:R}(V:100<=C){Y s:N}(q:Fin (Y+Ae s)->N)(U:Cf s<=(o s:R)^3/20):Bj Y s q+C*Ah s/8+Ei s+Cf s<=Z ((AQ s (AR C Y s q):R)/2):=by
 have h:=(LB V U).2.2.2
 have X:Q (BR C Y s q)<=(AQ s (AR C Y s q):R):=by
  unfold AQ AR;simp only[sub_add_cancel];exact y1 _
 have T:=(u1 _).trans_le X;have W:=uX (u1 _) X;rw[zU] at W;rw[uY T.ne' (by norm_num:(2:R)≠0)]
 unfold BR at W;linarith
lemma LC{C:R}(U:100<=C){Y s r:N}(q:Fin (Y+Ae s)->N)(W:∀i,q i∈Be C Y s i.val)(V:Bj Y s q+C*Ah s/2<=Z (r:R)):0< r:=by
 have X:0<C:=by linarith
 have T:0<Bj Y s q:=(FE X s _).trans_le (Ji X q W);by_contra h;have:r=0:=by omega
 subst r;simp only[w0,log_zero] at V;have S:=uq X (AY s);linarith
lemma Ry{C:R}(V:100<=C)(Y:N):∀ᶠ s in zc,∀q:Fin (Y+Ae s)->N,(∀i,q i∈Be C Y s i.val)->∀r:N,Bj Y s q+C*Ah s/2<=Z (r:R)->Z (r:R)<=Bj Y s q+3*(C*Ah s)/4->Z (2*(r:R))<=Q (2*(o s:R)):=by
 have X:0<C:=by linarith
 filter_upwards[HZ X Y,Lr] with s U T
 intro q W r S J;have P:=LC V q W S;have O:(0:R)< r:=mod_cast P;have M:=U q W;have H:0<=C*Ah s:=ue X.le (AY s).le;have G:(1:R)<=o s:=mod_cast AH s
 have L:(o s:R)*Ah s<=AW (o s):=by
  apply ub _ (AY s).le;nlinarith[uk ((o s:R)-1)]
 have F:Z (r:R)<=Q (o s:R):=by
  unfold BR at M;exact (show Z (r:R)<=(o s:R)*Ah s by linarith).trans (L.trans T)
 have E:2<=Q (o s:R):=by
  have h:=xz (o s:R);linarith
 have K:Q (2*(o s:R))=Q (o s:R)^2:=by
  rw[show 2*(o s:R)=(o s:R)+o s by ring,u4,pow_two]
 rw[uW (by norm_num:(2:R)≠0) O.ne',K]
 nlinarith[log_two_lt_d9]
lemma RC{C:R}(V:100<=C)(Y:N):∀ᶠ s in zc,∀q:Fin (Y+Ae s)->N,(∀i,q i∈Be C Y s i.val)->∀r:N,Bj Y s q+C*Ah s/2<=Z (r:R)->Z (r:R)<=Bj Y s q+3*(C*Ah s)/4->4<=AD (o s)*r∧Dm (AD (o s)*r)⊆Dd s:=by
 have X:0<C:=by linarith
 filter_upwards[HZ X Y,B7.eventually_ge_atTop 6] with s O M
 intro q W r L z;have U:=LC V q W L;have T:(0:R)< r:=mod_cast U;have y:(2:R)<=o s:=mod_cast (show 2<=o s by omega)
 have S:4<=AD (o s):=by
  have h:=KZ M;omega
 have K:(0:R)<AD (o s):=by
  exact_mod_cast F6 (o s)
 have J:4<=AD (o s)*r:=by
  exact S.trans (Nat.le_mul_of_pos_right _ U)
 refine⟨J,?_⟩;intro t H;have x:=mem_Icc.mp H;have P:0<t:=by omega
 have G:(0:R)<t:=mod_cast P;have w:4*r<=AD (o s)*r:=wl r S;have F:r<=t:=by omega
 have E:t<=AD (o s)*r:=by omega
 have v:0<=Bj Y s q:=(FE X s _).le.trans (Ji X q W);have u:=ub V (AY s).le;have d9:=O q W;have p:=(O7 (o s)).2;have o9:10*(o s:R)^3<=Ah s:=E4 _
 have n:Z (AD (o s):R)<=Ah s:=by
  nlinarith[show 1<=(o s:R)^3 from uo (by linarith)]
 have B:=uX G (show (t:R)<=(AD (o s)*r:N) by exact_mod_cast E)
 rw[yY,uW K.ne' T.ne'] at B;apply FS.mpr;refine⟨P,?_,?_⟩
 · have m:=uX T (show (r:R)<=t by exact_mod_cast F)
   rw[←Jl];linarith
 · have A:((o s:R)+1)*Ah s<=AW (o s):=by
    apply ub _ (AY s).le;nlinarith[uk ((o s:R)-2)]
   unfold BR at d9;exact (show Z (t:R)<=((o s:R)+1)*Ah s by nlinarith).trans A
def Jb(C:R)(s:N):R:=(C*Ah s/4)/(8*(Cf s+Z 4)*(1+AW (o s)))
lemma Rx{C:R}(S:100<=C){s:N}(P:Cf s<=(o s:R)^3/20):1/(256*(o s:R)^6)<=Jb C s:=by
 have X:(1:R)<=o s:=mod_cast AH s;have W:(0:R)< o s:=by linarith
 have O:1<=(o s:R)^3:=uo X;have V:=AY s;have M:1<=Ah s:=(uo (by norm_num:(1:R)<=2)).trans (Df s)
 have U:0<Z (4:R):=uU (by norm_num)
 have L:Z (4:R)<=3:=by
  have h:=uT (by norm_num:(0:R)<4)
  norm_num at h;exact h
 have K:Cf s+Z 4<=4*(o s:R)^3:=by nlinarith
 have J:=add_pos (Rv s) U
 have H:1+AW (o s)<=2*(o s:R)^3*Ah s:=by
  change 1+(o s:R)^3*Ah s<=_;nlinarith
 have G:0<1+AW (o s):=by
  change 0<1+(o s:R)^3*Ah s;positivity
 have T:8*(Cf s+Z 4)*(1+AW (o s))<=64*(o s:R)^6*Ah s:=by
  calc
   _<=8*(4*(o s:R)^3)*(2*(o s:R)^3*Ah s):=by gcongr
   _=_:=by ring
 have Y:0<8*(Cf s+Z 4)*(1+AW (o s)):=by positivity
 calc
  _=(Ah s/4)/(64*(o s:R)^6*Ah s):=by
   field_simp[W.ne',V.ne'];norm_num
  _<=(Ah s/4)/(8*(Cf s+Z 4)*(1+AW (o s))):=ud (by positivity) Y T
  _<=_:=by
   unfold Jb;apply uc _ Y.le;nlinarith
lemma RA{Y:R}(W:0<Y):∀ᶠ s in zc,Q (-Y*(o s:R))<=1/(256*(o s:R)^6):=by
 have V:=isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Cv;have U:=Cv.const_div_atTop (Z (256:R));have X:=U.add (V.const_mul 6);simp only[zl,zO] at X;filter_upwards[X.eventually_lt_const W] with s T
 have S:(0:R)< o s:=mod_cast AH s
 have h:Z (256:R)+6*Z (o s:R)<Y*(o s:R):=by
  apply (ui S).mp;simpa only[y4,id_eq,add_div,ut] using T
 apply (xw (by positivity:(0:R)<1/(256*(o s:R)^6))).mp
 rw[zK,log_inv,uW (by norm_num:(256:R)≠0) (by positivity),uZ]
 norm_num only[yT];linarith
lemma Rw{C Y:R}(X:100<=C)(W:0<Y):∀ᶠ s in zc,Q (-Y*(o s:R))<=Jb C s:=by
 filter_upwards[Lz,RA W] with s V U
 exact U.trans (Rx X V)
lemma Ql{l C:R}(ll9:(501/500:R)*Q l<5/4)(M:100<=C)(X:N):∀ᶠ s in zc,∀T V L W:D,∀q:Fin (X+Ae s)->N,T⊆A4 s->V⊆Bu C X s->Co l C X s V L q->W⊆Af (AR C X s q) (BR C X s q)->W.card=Ay (o s)->BP L (Bf (o s)) (AQ s (AR C X s q)) W->∀jp:N,y8 jp->jp≠0->AD (o s)<=jp->yP jp (∏p∈V∪W,p)->jp*(∏p∈V∪W,p)∣∏p∈T,p->(C*Ah s/4)/
     (8*(Cf s+Z 4)*(1+AW (o s)))<=
     BI (Dd s) (fun t=>1/(t:R)) T:=by
 have x:0<=C:=by linarith
 filter_upwards[Lz,Rz x,Ry M X,RC M X,Sz ll9 M X,Sy X] with s w k j v g f
 intro T V L W q e Ab J u o9 Ac jp Ad Ag Ai Aj Ak;have Al:∀p∈T,p.Prime:=fun p S=>DW s p (e S)
 have F:∀p∈V∪W,p.Prime:=by
  intro p S;rcases yw.mp S with S | S
  · exact I1 C X s p (Ab S)
  · exact (As.mp (u S)).1
 have Am:(∏p∈V∪W,p)≠0:=yz.mpr (fun p S=>(F p S).ne_zero);have E:∀i,q i∈Be C X s i.val:=fun i=>(yo.mp (J.selected i)).2;have An:W.Nonempty:=card_pos.mp (by rw[o9];exact G3 (AH s))
 have d9:=LB M w;have hY:(2:R)<Cp (o s):=mod_cast d9.1;have Ar:0<=C*Ah s:=ue x (AY s).le;have m:(Bj X s q+3*(C*Ah s)/4) -(Bj X s q+C*Ah s/2)=C*Ah s/4:=by ring
 have Ap:=gC (T:=T) (H:=Dd s) (n:=∏p∈V∪W,p) (jp:=jp) (z90:=AD (o s)) Al Ad Ag Am Aj Ai Ak (A:=Bj X s q+C*Ah s/8) (B:=Bj X s q+7*(C*Ah s)/8) (a:=Bj X s q+C*Ah s/2) (b:=Bj X s q+3*(C*Ah s)/4) (d:=FD s) (h:=Ei s) (x₀:=Z ((AQ s (AR C X s q):R)/2)) (Y:=Cp (o s)) (U:=AW (o s)) (LJ s) (LA s) hY ((J.rough_holes F).trans_lt k)
  (by linarith) (by linarith)
  (by rw[m];exact d9.2.1)
  (RB M q w) d9.2.2.1
  (fun r z O _ c _ _ Aq=>
   g V L W q J u An Ac r z O _ Aq)
  (fun r z O K=>f l C V L W q J F o9.le r (wE z) (j q E r O K))
  (fun r _ O K=>(v q E r O K).1)
  (fun r _ O K=>(v q E r O K).2)
  ((by positivity:(0:R)<=2^o s).trans (HU s))
  (fun t y=>(FS.mp y).1)
  (fun t y=>(FS.mp y).2.2)
 simpa only[m,Cf] using Ap
lemma Qm{l C P:R}(M:(501/500:R)*Q l<5/4)(O:100<=C)(L:0<P)(Y:N):∀ᶠ s in zc,∀T V U X:D,∀q:Fin (Y+Ae s)->N,T⊆A4 s->V⊆Bu C Y s->Co l C Y s V U q->X⊆Af (AR C Y s q) (BR C Y s q)->X.card=Ay (o s)->BP U (Bf (o s)) (AQ s (AR C Y s q)) X->∀jp:N,y8 jp->jp≠0->AD (o s)<=jp->yP jp (∏p∈V∪X,p)->jp*(∏p∈V∪X,p)∣∏p∈T,p->Q (-P*(o s:R))<=
     BI (Dd s) (fun t=>1/(t:R)) T:=by
 filter_upwards[Ql M O Y,Rw O L] with s K J
 intro T V U X q H G F E d9 B jp A z y x w;exact J.trans (K T V U X q H G F E d9 B jp A z y x w)
lemma Tj{l c C J P:R}(H:(501/500:R)*Q l<5/4)(G:100<=C)(F:0<P)(Y:N):∀ᶠ s:N in zc,∀T⊆A4 s,Eb s (Cw s) (F3 l c C J Y s) T->Q (-P*(o s:R))<=BI (Dd s) (fun t=>1/(t:R)) T:=by
 filter_upwards[Qm H G F Y] with s E
 intro T d9 O;let U:=T∩Cw s;obtain⟨B,q,A,M⟩:=O.2.2;let X:=U∩Bu C Y s;let W:=U∩De C Y s q;have z:X∪W⊆U:=union_subset inter_subset_left inter_subset_left;have L:(∏p∈X∪W,p)∣∏p∈U,p:=xW _ _ id z;obtain⟨jp,y,K,_hseedhi,x,w⟩:=Tp (zV _ _) (fun _ v=>(zH.mp v).2) O.1;have u:jp≠0:=((F6 (o s)).trans_le K).ne';exact E T X B W q d9 inter_subset_right A inter_subset_right M.1 M.2 jp y u K (x.of_dvd_right L) ((Nat.mul_dvd_mul_left jp L).trans w)
lemma Ra{I:R}(W:By< I)(T:I<2):∀X:R,0<X->∀ᶠ s:N in zc,Q (-(AE I+X)*(o s:R))<=Gd I s:=by
 have V:1<=I:=(Nt.trans W).le;have S:1< I*Z 2:=(ui Fj).mp W;obtain⟨c,_hc,C,P,O,_hrho,_hrho2,_hrhoC,U,_hstart,M⟩:=SC HN.1 HN.2.1 S HN.2.2 V T.le;apply Q8 V Cw (fun s=>F3 (1/1000) c C O U s) (fun _=>zV _ _) (fun _ _ L=>(zH.mp L).2) M;intro X K;exact Tj HN.2.2 P K U
end V859
end
section
open Finset Filter Real Asymptotics
open scoped Topology Classical
namespace V859
def zPrime (rN:N):ze N:=(Ioc 0 rN).filter Nat.Prime
def zCost (rN:N)(T:ze N):R:=min (1+Z rN) (2*2^T.card)
def zPay (t d:N):R:=if d<=t then (d:R)/t^2 else 0
lemma zTwo (d rN:N):(∑ t∈Icc 1 rN,zPay t d)<=2:=by
 suffices ∀ n:N,d<=n+1->(∑ t∈Icc 1 n,zPay t d)<=2-2*d/((n:R)+1) by
  by_cases h:d<=rN+1
  · exact (this rN h).trans (sub_le_self _ (by positivity))
  rw[sum_eq_zero (f:=fun t=>zPay t d) (fun t ht=>zp (show ¬d<=t by have:=(mem_Icc.mp ht).2;omega):∀ t∈Icc 1 rN,zPay t d=0)]
  norm_num
 intro n;induction n with
 | zero=>intro h;interval_cases d <;> norm_num
 | succ n ih=>
  intro h;by_cases ll9:d<=n+1
  · rw[sum_Icc_succ_top (by omega),zPay,zn ll9]
    refine (add_le_add_left (ih ll9) _).trans ?_;push_cast;field_simp;nlinarith
  have e:d=n+2:=by omega
  rw[sum_eq_zero (f:=fun t=>zPay t d) (fun t ht=>zp (show ¬d<=t by have:=(mem_Icc.mp ht).2;omega):∀ t∈Icc 1 (n+1),zPay t d=0),e]
  push_cast;field_simp;linarith
def zHarm (t n:N):R:=(Erdos859.DivisorSumSet t).indicator (fun _=> (1:R)) n / t
lemma zPoint {rN:N}(hn:0< rN)(n:N):
 (∑ t∈Icc 1 rN,zHarm t n)<=
 ∑ r∈(Icc 1 rN).filter (fun r=>r^2∣n),zCost rN ((zPrime rN).filter (fun p=>p∣n/r^2)):=by
 let B:=(Icc 1 rN).filter (fun r=>r^2∣n);let T:=fun r:N=>(zPrime rN).filter (fun p=>p∣n/r^2);have hl:0<=Z rN:=uV (by exact_mod_cast hn)
 by_cases h:∃ r∈B,1+Z rN<=2*(2:R)^(T r).card
 · obtain⟨r,hr,h⟩:=h
   refine ur ?_ (xb (f:=fun r=>zCost rN (T r)) (fun i _=>le_min (by positivity) (by positivity)) hr)
   rw[zCost,min_eq_left h];refine ur ?_ (WK (Icc 1 rN) hl (fun _ ht=>(mem_Icc.mp ht).1) (fun t ht=>uX (by exact_mod_cast (mem_Icc.mp ht).1) (by exact_mod_cast (mem_Icc.mp ht).2)))
   apply uI;intro t _;unfold zHarm Set.indicator;split <;> simp
 push Not at h;let S:=B.sigma (fun r=>(T r).powerset);let d9:=fun z:Σ _:N,ze N=>z.1^2*∏p∈z.2,p
 calc
  _ <= ∑ t∈Icc 1 rN,∑ z∈S,zPay t (d9 z):=by
   apply uI;intro t ht;obtain⟨lo,hi⟩:=mem_Icc.mp ht;have hp:0<(t:R):=by exact_mod_cast lo
   have nn:∀ d,0<=zPay t d:=by intro d;unfold zPay;split <;> positivity
   unfold zHarm;by_cases ht':n∈Erdos859.DivisorSumSet t
   · rw[Set.indicator_of_mem ht']
     obtain⟨s,hs,eq⟩:=ht';have dt:∀ d∈s,d<=t:=fun d hd=>eq.symm ▸ xb (f:=id) (fun _ _=>Nat.zero_le _) hd
     have sub:s⊆S.image d9:=by
      intro d hd;have hd':=Nat.pos_of_mem_divisors (hs hd);have top:=(dt d hd).trans hi;obtain⟨a,r,ha,hr,e,sqf⟩:=Nat.sq_mul_squarefree_of_pos hd';have dv:r^2*a∣n:=e.symm ▸ (Nat.dvd_of_mem_divisors (hs hd));refine yq.mpr ⟨⟨r,a.primeFactors⟩,mem_sigma.mpr ⟨zH.mpr ⟨mem_Icc.mpr ⟨hr,?_⟩,dvd_of_mul_right_dvd dv⟩,ym.mpr ?_⟩,?_⟩
      · exact (Nat.le_of_dvd hd' (show r∣d by rw[←e,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans top
      · intro p hp
        obtain⟨pr,pa,_⟩:=Nat.mem_primeFactors.mp hp;have pd:p∣d:=by rw[←e];exact dvd_mul_of_dvd_right pa _
        exact zH.mpr ⟨zH.mpr ⟨mem_Ioc.mpr ⟨pr.pos,(Nat.le_of_dvd hd' pd).trans top⟩,pr⟩,pa.trans (Nat.dvd_div_of_mul_dvd dv)⟩
      · simp[d9,Nat.prod_primeFactors_of_squarefree sqf,e]
     refine ur ?_ (sum_image_le_of_nonneg (s:=S) (g:=d9) (f:=zPay t) (fun d _=>nn d));refine ur ?_ (uJ sub (fun d _ _=>nn d));rw[uH rfl (show ∀ d∈s,zPay t d=(d:R)/t^2 from fun d hd=>zn (dt d hd)),←zD,←Nat.cast_sum,←eq];exact le_of_eq (by field_simp)
   rw[Set.indicator_of_notMem ht',zero_div];exact uN fun _ _=>nn _
  _ <= ∑ _z∈S,(2:R):=by rw[zE];exact uI fun _ _=>zTwo _ _
  _ = _ :=by
   rw[show S=B.sigma (fun r=>(T r).powerset) from rfl,sum_sigma];apply uH rfl;intro r hr;change _ = zCost rN (T r);rw[zCost,min_eq_right (h r hr).le,zL,card_powerset,uy];push_cast;ring
lemma zPR {rN:N}:∀ p∈zPrime rN,p.Prime:=fun _ h=>(zH.mp h).2
def zMean (rN:N):R:=∑T∈(zPrime rN).powerset,Ak (zPrime rN) T*zCost rN T
lemma zAv {rN:N}(hn:0< rN):(∑t∈Icc 1 rN,AU t/t)<=KD*zMean rN:=by
 let ii9:=Icc 1 rN;let m:=rN.factorial^2;have hm:0< m:=zB (Nat.factorial_pos rN) _
 have grows {d:N}(hd:0<d):zg (fun j:N=>d*j) zc zc:=
  x2 (fun j=>Nat.le_mul_of_pos_left j hd) tendsto_id
 let F:=fun n:N=>zCost rN ((zPrime rN).filter (fun p=>p∣n));have lim:zg (fun j=> (∑ n∈zf j,F n)/(j:R)) zc (𝓝 (zMean rN)):=KK zPR _;have nn:0<=zMean rN:=ge_of_tendsto lim (Eventually.of_forall (fun j=>un (uN fun i _=>le_min (xc z8 (uV (by exact_mod_cast hn))) (by positivity)) (by positivity)))
 have L (t:N) (_:t∈ii9):zg (fun j=> (∑n∈zf (m*j),zHarm t n)/(m*j:N)) zc (𝓝 (AU t/t)):=by
  have H:=Ic t;change zg (fun k=>(Erdos859.DivisorSumSet t).partialDensity Set.univ k) zc (𝓝 (AU t)) at H;simp_rw[Fl] at H;convert (H.comp (grows hm)).div_const (t:R) using 1;funext j;simp only[Function.comp_apply,zHarm,←zD,div_right_comm]
 have Rr (r:N)(hr:r∈ii9):zg (fun j=>(∑ n∈zf (m*j),if r^2∣n then F (n/r^2) else 0)/(m*j:N)) zc (𝓝 (1/(r:R)^2*zMean rN)):=by
  obtain⟨lo,hi⟩:=mem_Icc.mp hr;obtain⟨q,hq⟩:=pow_dvd_pow_of_dvd (Nat.dvd_factorial lo hi) 2;change m=r^2*q at hq;have d:0< r^2:=by positivity
  have q0:0< q:=Nat.pos_of_ne_zero (by intro e;rw[e,zl] at hq;omega)
  convert (lim.comp (grows q0)).const_mul (1/(r:R)^2) using 1;funext j
  have E:(zf (m*j)).filter (fun n=>r^2∣n)=(zf (q*j)).image (fun i=>r^2*i):=by
   ext n;simp only[zH,yn,yq,hq,uw];constructor
   · rintro ⟨h,i,rfl⟩
     exact⟨i,(Nat.mul_lt_mul_left d).mp h,rfl⟩
   rintro ⟨i,h,rfl⟩;exact⟨(Nat.mul_lt_mul_left d).mpr h,dvd_mul_right _ _⟩
  rw[←uR,E,xk (fun i _ k _ e=>Nat.eq_of_mul_eq_mul_left d e)];simp only[Nat.mul_div_cancel_left _ d,Function.comp_apply,hq,Nat.cast_mul,Nat.cast_pow,uu,mul_inv_rev];ring
 refine ur ?_ (ub (g9 ii9) nn);rw[sum_mul];apply le_of_tendsto_of_tendsto (x4 ii9 L) (x4 ii9 Rr);filter_upwards with j
 rw[←zD,←zD,zE,zE (s:=ii9)];apply uc _ (by positivity)
 apply uI;intro n _;rw[←uR];exact zPoint hn n

def zzK:=1+Q (D3+Z 2)
lemma zPeel {rN:N}(hn:2<=rN)(k:N):
 (∑T∈(zPrime rN).powerset.filter (fun T=>T.card=k),CL T*zCost rN T)<=
 (2+zzK)*((D6 rN:R)+2)*D2 (D6 rN) k:=by
 let v:=D6 rN;let P:=zPrime rN;let b:=min (1+Z rN) (2*2^k);have ll9:0<Z rN:=uU (by exact_mod_cast (show 1<rN by omega))
 have c:0<=b:=le_min (by positivity) (by positivity)
 have d:0<=(v:R):=by positivity
 have fac:0<(k.factorial:R):=by positivity
 have a:(∑T∈P.powerset.filter (fun T=>T.card=k),CL T)<=(Z 2*v)^k/k.factorial:=by
  apply (uh fac).mpr;rw[uv];have H:=KH P k An (fun _=>1);simp only[zk] at H
  calc
   _ = (k.factorial:R)*∑T∈P.powerset.filter (fun T=>T.card=k),∏p∈T,An p:=by
    congr 1;apply uH rfl;intro T ht;exact uK rfl fun p hp=>(Il (zPR p ((ym.mp (zH.mp ht).1) hp))).symm
   _ = _ :=H.symm
   _ <= ∑ x:Fin k->P,∏ i,An (x i).val:=uJ (zV _ _) fun _ _ _=>uM fun _ _=>Ca _
   _ = A2 rN^k:=by
    rw[←Fintype.prod_sum (fun (_:Fin k)(p:P)=>An p.val),xu,card_univ,Fintype.card_fin,xT];rfl
   _ <= _:=ul (MN rN) (ML rN) _
 have e:Q (Z 2*((k:R)-v))=2^k/(2:R)^v:=by
  rw[mul_sub,exp_sub,uv (Z 2),u5,uv (Z 2),u5,u3 (by norm_num)]
 have j:1+Z rN<=zzK*2^v:=by
  unfold zzK;rw[add_mul,zu];apply uj (uo (by norm_num))
  have w:=(yE.mp (MM hn)).1;rw[←u3 ll9];rw[show (2:R)^v=Q (v*Z 2) by rw[u5,u3 (by norm_num)],←u4]
  apply yk.mpr;dsimp[v];rw[uv (D6 rN:R)];linarith
 have bb:b*(1+Q (Z 2*((k:R)-v)))<=(2+zzK)*2^k:=by
  rw[e,mul_add,zk,add_mul];apply uj (xI _ _);rw[←ut];apply (ug (by positivity)).mpr
  exact (ub ((xy _ _).trans j) (by positivity:(0:R)<=2^k)).trans_eq (by ring)
 have hk:(k:R)+1<=((v:R)+2)*(1+((k:R)-v)^2):=by
  nlinarith[uk ((k:R)-v-1),uk ((k:R)-v),ue d (uk ((k:R)-v))]
 calc
  _ = (∑T∈P.powerset.filter (fun T=>T.card=k),CL T)*b:=by
   rw[sum_mul];apply uH rfl;intro T ht;simp only[zCost,(zH.mp ht).2,b]
  _ <= (Z 2*v)^k/k.factorial*b:=ub a c
  _ = (Z 2*v)^k/((k+1).factorial:R)*b*(k+1:R):=by
   rw[Nat.factorial_succ];push_cast;field_simp
  _ <= _:=by
   change _ <= (2+zzK)*((v:R)+2)*D2 v k;rw[D2,←ut];apply (uh (by positivity)).mpr
   have logpos:0<Z (2:R):=uU (by norm_num)
   have zn:0<=zzK:=by unfold zzK;positivity
   have m:=ua (us bb hk (by positivity) (by positivity)) (show 0<=(Z 2*v)^k/((k+1).factorial:R) by positivity)
   unfold AI;rw[show 2*Z 2*(v:R)=2*(Z 2*v) by ring,z5 (2:R)]
   convert m using 1 <;> ring
def zzC:=KD*Q (D3+1)*(2+zzK)*500*Hi*4
lemma zBound {rN:N}(hn:2<=rN)(h:20+2*(D3+Z 2)<=Z (Z rN)):
 (∑t∈Icc 1 rN,AU t/t)*Z rN*(Z (Z rN))^(1/4:R)<=zzC*(Z rN)^AK:=by
 let P:=zPrime rN;let v:=D6 rN;let w:=Z (Z rN);let E:=Q (D3+1);have L:0<Z rN:=uU (by exact_mod_cast (show 1<rN by omega))
 have o9:0<w:=by unfold w;linarith[Xy,log_two_gt_d9]
 have k:0<=KD:=by simpa using g9 ∅
 have u:0<=zzK:=by unfold zzK;positivity
 have g:=yE.mp (MM hn)
 have ve:10<=v:=by
  by_contra! x;have X:(v:R)<10:=by exact_mod_cast x
  unfold v at *
  nlinarith[log_two_lt_d9,log_two_gt_d9,Xy]
 have ve':(v:R)+2<=4*w:=by
  unfold v w;nlinarith[log_two_gt_d9,Xy]
 have ae:Ak P ∅<=E/Z rN:=by
  refine (NK zPR).trans ?_;have f:=Ys rN;rw[B0,Nat.floor_natCast] at f;unfold E;rw[←u3 L,←exp_sub];apply yk.mpr;unfold zPrime;linarith[yE.mp (Yu hn)]
 have map:∀T∈P.powerset,T.card∈zf (P.card+1):=fun _ ht=>yn.mpr (Nat.lt_succ_of_le (xl (ym.mp ht)));have q:0<=E/Z rN:=by unfold E;positivity
 have est:zMean rN<=E/Z rN*((2+zzK)*((v:R)+2)*(500*AI v v)):=by
  calc
   _ = Ak P ∅*∑T∈P.powerset,CL T*zCost rN T:=by
    rw[uQ];apply uH rfl
    intro T ht;rw[NL zPR (ym.mp ht),uw]
   _ <= Ak P ∅* ((2+zzK)*((v:R)+2)*(500*AI v v)):=by
    apply ua _ (CM zPR _).le;rw[←sum_fiberwise_of_maps_to map];apply ur _ (ua (Xg ve (zf (P.card+1))) (by positivity))
    rw[uQ];exact uI fun n _=>zPeel hn n
   _ <= _:=ub ae (by have:=Gs v v;positivity)
 have ai:AI v v<=Hi*(Z rN)^AK/w^(5/4:R):=by
  refine ur ?_ (Yo hn (by linarith))
  have e:(1:R)<=v:=by exact_mod_cast (show 1<=v by omega)
  exact x3 (Gs v v) (Real.one_le_rpow e (by norm_num))
 have hh:=YT
 have t:((v:R)+2)*(500*AI v v)<=4*w*(500*(Hi*(Z rN)^AK/w^(5/4:R))):=
  us ve' (ua ai (by norm_num)) (by have:=Gs v v;positivity) (by positivity)
 rw[uw (2+zzK)] at est;have r:=(zAv (show 0<rN by omega)).trans (ua (est.trans (ua (ua t (by positivity)) q)) k)
 refine (ub (ub r L.le) (rpow_nonneg o9.le (1/4:R))).trans_eq ?_;rw[show (5/4:R)=1+1/4 by norm_num,rpow_add o9,rpow_one]
 unfold zzC E;field_simp

lemma zEnd
 (lower:∀{I:R},By< I->I<2->∀ X:R,0<X->∀ᶠ s:N in zc,Q (-(AE I+X)*(o s:R))<=Gd I s):
 ¬ (type_of% @Erdos859.erdos_859):=by
 rintro ⟨c,hc,p,hp,e,V,U⟩
 have T:AU=ᶠ[zc] e:=by
  filter_upwards [u9 0] with t S
  exact tendsto_nhds_unique (Ic t) (V t S)
 have P:AU ~[zc](fun t=>c/Z (t:R)^p):=U.congr_left T.symm;have ll9:zg (fun t:N=>Z t) zc zc:=xZ.comp uE;have m:zg (fun t:N=>Z (Z t)) zc zc:=xZ.comp ll9
 have pa:p<=Ax:=by
  by_contra! x;have h:0<(p-Ax)/3:=by linarith
  obtain⟨j,a,b,q,d,f⟩:=VA h
  obtain⟨t,u,v⟩:=((Q9 (Nt.trans a).le (lower a b) d h).and_eventually
   ((ik ll9 hc P).eventually_const_lt (show Ax+2*((p-Ax)/3)<p by linarith))).exists
  linarith
 obtain⟨k,hk⟩:=(eventually_atTop.1 ((iD ll9 P).eventually_const_lt (show c/2<c by linarith)))
 obtain⟨a,_,ha⟩:=exists_min_image (zf (k+1)) AU (nonempty_range_iff.mpr (by omega))
 let b:=min (AU a) (c/2);have hb:0<b:=lt_min (G7 a) (xf hc)
 obtain⟨n,h2,hl,hm,hw⟩:=((u8 (2:N)).and ((ll9.eventually_ge_atTop 1).and ((m.eventually_ge_atTop (20+2*(D3+Z 2))).and
  (((tendsto_rpow_atTop (show (0:R)<1/4 by norm_num)).comp m).eventually_gt_atTop (zzC/b))))).exists
 change zzC/b<(Z (Z n))^(1/4:R) at hw;change 1<=Z n at hl;have h:0<Z n:=by linarith
 have f:b*Z n<=(Z n)^Ax*∑t∈Icc 1 n,AU t/t:=by
  have a0:Z n<=∑t∈Icc 1 n,1/(t:R):=by
   have H:=log_le_harmonic_floor (n:R) (by positivity)
   simpa only[Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,zK] using H
  refine (ua a0 hb.le).trans ?_;rw[uQ,uQ];apply uI;intro t ht;rw[←ut,←ut,zk];apply uc _ (by positivity)
  by_cases htk:k<=t
  · have Y:=mem_Icc.mp ht
    have tt:(1:R)<=t:=by exact_mod_cast Y.1
    refine ur (xI _ _) ((hk t htk).le.trans (ub ?_ (G7 t).le));exact (xE (uV tt) (uX (by linarith) (by exact_mod_cast Y.2)) hp.le).trans (xS hl pa)
  exact ((xy _ _).trans (ha t (yn.mpr (by omega)))).trans (x3 (G7 t).le (one_le_rpow hl (hp.le.trans pa)))
 have w:0<=Z (Z n):=uV hl;have W:=ua (zBound h2 hm) (u2 h Ax).le;have z90:=ub (ub f h.le) (rpow_nonneg w (1/4:R))
 have E:(Z n)^Ax*(Z n)^AK=(Z n)^2:=by
  have y:A9=Ax:=Xz;unfold A9 at y;rw[←rpow_add h,show Ax+AK=2 by linarith,rpow_two]
 have J:=x7 ((ui hb).mp hw) (sq_pos_of_pos h);linarith only[W,z90,J,zy (fun z=>zzC*z) E]

end V859
theorem OMA.disproof : ¬ (type_of% @Erdos859.erdos_859) := V859.zEnd V859.Ra
end
end
/-
Third-party license for the adapted PNT+ Mertens proofs.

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

