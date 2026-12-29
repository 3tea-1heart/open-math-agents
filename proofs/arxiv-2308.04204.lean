import OMAStatements.S_arxiv_2308_04204
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Int.Star
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.ImplicitContDiff
open Set OMA.S_arxiv_2308_04204
open scoped BigOperators ContDiff Manifold
alias vn:=sq_nonneg
alias vo:=Complex.ext
alias vq:=mul_le_mul_of_nonneg_left
alias vr:=congrArg
alias vt:=continuous_const
alias vu:=contDiffOn_const
alias vw:=Filter.EventuallyEq.fderiv_eq
alias vx:=div_mul_cancel₀
alias vy:=mul_le_mul_of_nonneg_right
alias vz:=nonneg_of_mul_nonneg_right
alias vA:=Subtype.ext
alias vB:=mul_lt_mul_of_pos_left
alias vC:=Filter.eventuallyEq_of_mem
alias vD:=pow_le_pow_left₀
alias vE:=mul_eq_zero
alias vF:=mul_neg_of_pos_of_neg
alias vG:=Real.sqrt_pos
alias vH:=not_lt
alias vI:=Real.sq_sqrt
alias vJ:=div_div_div_cancel_right₀
alias vK:=contMDiffAt_iff_contDiffAt
alias vL:=isOpen_lt
alias vM:=Complex.ofReal_ne_zero
alias vN:=Int.units_eq_one_or
alias vO:=DifferentiableAt.comp
alias vP:=hasDerivAt_id
alias vQ:=mul_pow
alias vS:=LinearMap.det_comp
alias vT:=Complex.normSq_apply
alias vU:=Matrix.cons_val_zero
alias vV:=ContinuousLinearMap.comp_apply
alias vW:=Complex.tanh_eq_sinh_div_cosh
alias vX:=pow_two
alias vY:=not_le
alias vZ:=mul_div_cancel₀
alias v9:=mul_assoc
alias wa:=Subgroup.subset_closure
alias wb:=continuousOn_iff_continuous_domRestrict
alias wc:=mul_le_of_le_one_right
alias wd:=congrFun
alias wg:=mul_self_nonneg
alias wh:=Subgroup.closure_mono
alias wi:=div_pow
alias wj:=Complex.normSq_nonneg
alias wk:=Complex.normSq_pos
alias wl:=one_ne_zero
alias wo:=Set.mem_iUnion
alias wq:=Matrix.cons_val_one
alias wr:=div_le_iff₀
alias ws:=mul_le_mul
alias wt:=Matrix.mul_apply
alias wu:=DFunLike.congr_fun
alias wv:=mul_div_cancel_right₀
alias ww:=Complex.ofReal_div
alias wx:=le_div_iff₀
alias wy:=div_eq_iff
alias wA:=LinearMap.det_toMatrix'
alias wB:=mul_pos_iff_of_pos_left
alias wC:=neg_sq
alias wD:=inv_mul_cancel
alias wF:=mul_comm
alias wG:=HasFDerivAt.comp
alias wH:=div_eq_mul_inv
alias wI:=contDiff_const
alias wJ:=fderiv_comp
alias wK:=continuous_iff_continuousAt
alias wL:=Complex.normSq_div
alias wM:=abs_lt_of_sq_lt_sq
alias wN:=Real.cosh_sq
alias wO:=one_mul
alias wP:=mul_le_of_le_one_left
alias wQ:=Complex.normSq_ofReal
alias wR:=div_eq_zero_iff
alias wS:=inv_eq_of_mul_eq_one_left
alias wT:=div_lt_one
alias wU:=eq_div_iff
alias wV:=Complex.normSq_eq_norm_sq
alias wW:=div_eq_div_iff
alias wX:=le_of_sq_le_sq
alias wY:=mul_left_cancel₀
alias wZ:=Fin.zero_eta
alias w5:=Subgroup.closure_induction_left
alias w6:=mul_one
alias w7:=Matrix.det_fin_two
alias w8:=mul_nonpos_of_nonneg_of_nonpos
alias w9:=interior_subset
alias xa:=Fin.mk_one
alias xb:=differentiableAt_const
alias xc:=continuous_subtype_val
alias xd:=contMDiffOn_chart_symm
alias xe:=Filter.mem_of_superset
alias xf:=pow_ne_zero
alias xg:=two_ne_zero
alias xh:=contMDiffOn_chart
alias xi:=mul_right_cancel₀
alias xj:=le_rfl
alias xk:=le_of_mul_le_mul_left
alias xl:=image_le_of_deriv_right_lt_deriv_boundary
alias xm:=ContDiffAt.contDiffWithinAt
alias xo:=HasFDerivAt.comp_hasDerivAt
alias xp:=ContMDiffAt.comp
alias xq:=contDiffAt_const
alias xr:=map_div₀
alias xs:=mul_div_cancel_left₀
alias xt:=continuous_apply
alias xu:=pos_of_mul_pos_right
alias xv:=Real.sqrt_nonneg
alias xw:=Algebra.norm_complex_apply
alias xx:=contDiffOn_pi
alias xy:=Real.cosh_pos
alias xB:=Set.ncard_insert_of_notMem
alias xC:=LinearMap.toMatrix'_apply
alias xD:=le_iff_lt_or_eq
alias xE:=Int.units_mul_self
alias xF:=isManifold_of_contDiffOn
alias xG:=Matrix.det_succ_row_zero
alias xH:=mul_zero
alias xI:=sq_lt_one_iff_abs_lt_one
alias xJ:=zero_mul
alias xK:=le_or_gt
alias xL:=div_mul_eq_mul_div
alias xM:=one_div_mul_cancel
alias xN:=Real.mul_self_sqrt
alias xO:=mem_range_of_exists_le_of_exists_ge
alias xP:=isOpen_Ioo
alias xQ:=neg_div
alias xR:=Real.cos_pos_of_mem_Ioo
alias xS:=Complex.real_smul
alias xT:=if_neg
alias xU:=Complex.sinh_ofReal_re
alias xV:=QuotientGroup.eq
alias xW:=Subtype.coe_prop
alias xX:=mul_div_mul_left
alias xY:=hasDerivAt_const
alias xZ:=pow_pos
alias x3:=Subtype.val_injective
alias x5:=chart_source_mem_nhds
alias x6:=add_div
alias x7:=Complex.div_ofReal_im
alias x8:=lt_of_mul_lt_mul_left
alias ya:=contMDiffAt_iff
alias yb:=div_le_div_iff₀
alias yc:=convex_Ioo
alias yd:=Set.eq_empty_iff_forall_notMem
alias ye:=div_nonpos_of_nonpos_of_nonneg
alias yf:=LinearMap.det_restrictScalars
alias yg:=differentiableAt_id
alias yh:=isOpen_iff_mem_nhds
alias yi:=pos_of_mul_pos_left
alias yj:=div_pos
alias yk:=smul_eq_mul
alias yl:=mul_one_div
alias ym:=Real.pi_pos
alias yo:=if_pos
alias yp:=Fin.forall_fin_two
alias yq:=ContinuousLinearMap.coe_coe
alias yr:=Matrix.conjTranspose_apply
alias ys:=Function.comp_def
alias yt:=Complex.re_add_im
alias yu:=Complex.normSq_mk
alias yv:=Real.cosh_two_mul
alias yw:=strictMonoOn_of_deriv_pos
alias yx:=Subtype.preconnectedSpace
alias yy:=sq_eq_sq_iff_eq_or_eq_neg
alias yA:=or_iff_right
alias yB:=Subgroup.Normal.mem_comm
alias yC:=Complex.mul_conj
alias yD:=LinearMap.toMatrix_apply
alias yJ:=conj_eq_one_iff
alias yK:=mul_inv_rev
alias yL:=mul_ne_zero
alias yM:=one_sub_div
alias yN:=one_div_pos
alias yO:=lt_of_pow_lt_pow_left₀
alias yU:=Matrix.det_mul
alias yX:=Complex.add_re
alias yY:=contDiffOn_fst
alias y3:=Complex.mul_im
alias y5:=lt_min
alias y6:=hasFDerivAt_id
alias y7:=lt_of_le_of_ne
alias zd:=div_le_one
alias ze:=div_nonneg
alias zf:=le_total
open scoped ComplexConjugate
open Complex (normSq I)
open Real (sqrt)
noncomputable section
namespace OMA.aQ
def ec {X Γ:Type} (a:Γ→X→X) (zero:X→Prop) (Z:Finset X):Prop:=
 (∀x∈Z,zero x)∧(∀x,zero x→∃γ,a γ x∈Z)∧∀x∈Z,∀γ,a γ x∈Z→a γ x=x
def Jc (s:ℤˣ) (z:ℂ):ℂ:=if s=1 then z else conj z
lemma dM (z:ℂ):Jc 1 z=z:=by simp[Jc]
lemma fL (z:ℂ):Jc (-1) z=conj z:=by
 simp[Jc,show(-1:ℤˣ)≠1 by decide]
lemma iA (s t:ℤˣ) (z:ℂ):Jc (s*t) z=Jc s (Jc t z):=by
 rcases vN s with rfl | rfl<;>rcases vN t with rfl | rfl <;>
  simp[dM,fL]
lemma iz (s:ℤˣ) (z:ℂ):Jc s (Jc s z)=z:=by
 rw[←iA,xE,dM]
lemma iB (s:ℤˣ):∃J:ℂ →L[ℝ] ℂ,(∀t,J t=Jc s t) ∧
   LinearMap.det J.toLinearMap=((s:ℤ):ℝ)∧J 1=1 ∧
    ∃e:ℝ,e≠0∧J I=e•I:=by
 rcases vN s with rfl | rfl
 · exact⟨.id ℝ ℂ,by simp[dM],by simp,rfl,1,by simp⟩
 · exact⟨Complex.conjCLE.toContinuousLinearMap,fun t=>(fL t).symm,
    Complex.det_conjAe.trans (by simp),by simp,-1,by simp⟩
lemma jT (s:ℤˣ):ContDiff ℝ ∞ (Jc s):=by
 obtain⟨J,hJ,-⟩:=iB s
 exact funext hJ▸J.contDiff
lemma mi (s:ℤˣ):Continuous (Jc s):=(jT s).continuous
lemma mh (s:ℤˣ) {g:ℂ→ℂ} {ζ:ℂ} (hg:DifferentiableAt ℂ g (Jc s ζ)):
   DifferentiableAt ℂ (fun t=>Jc s (g (Jc s t))) ζ:=by
 rcases vN s with rfl | rfl
 · simpa[dM]using hg
 · simp only[fL]at hg ⊢
   simpa[ys]using hg.conj_conj
lemma ci:IsOpen complexBall:=vL (by fun_prop) vt
structure al (W:Type) [Group W] (ε:W →* ℤˣ) (ρ:W→ C₂→ C₂) (κ:Type) (V:κ→ Set C₂)
  (O:κ→ Set ℂ) (c D:κ→ C₂→ℂ) (φ:κ→ℂ→ C₂) (Ψ:κ→ℂ× ℂ→ C₂) (S:C₂→ C₂):
  Prop where
 bl:∀w,∀z∈complexBall,ρ w z∈complexBall
 ρ_one:∀z∈complexBall,ρ 1 z=z
 ρ_mul:∀w w',∀z∈complexBall,ρ (w*w') z=ρ w (ρ w' z)
 bV:∀w,ContDiffOn ℝ ∞ (ρ w) complexBall
 cw:∀k,IsOpen (V k)
 aO:∀k,V k⊆complexBall
 bQ:∀k,IsOpen (O k)
 de:∀k,ContDiffOn ℝ ∞ (c k) (V k)
 aY:∀k,∀z∈V k,c k z∈O k
 cH:∀k,ContDiffOn ℝ ∞ (φ k) (O k)
 be:∀k,∀ζ∈O k,φ k ζ∈V k
 bH:∀k,∀ζ∈O k,c k (φ k ζ)=ζ
 bR:∀k,∀z∈V k,S z=φ k (c k z)
 S_equiv:∀w,∀z∈complexBall,S (ρ w z)=ρ w (S z)
 jY:∀k,∀z∈complexBall,S z∈V k→z∈V k
 cover:∀z∈complexBall,∃w k,ρ w z∈V k
 trans:∀w k l,DifferentiableOn ℂ (fun ζ=>Jc (ε w) (c l (ρ w (φ k ζ))))
  {ζ | ζ∈O k∧ρ w (φ k ζ)∈V l}
 dI:∀k,ContDiffOn ℝ ∞ (D k) (V k)
 dH:∀k,∀z∈V k,D k z∈Metric.ball (0:ℂ) 1
 fF:∀k,ContDiffOn ℝ ∞ (Ψ k) (O k×ˢ Metric.ball (0:ℂ) 1)
 cP:∀k,∀ζ∈O k,∀d∈Metric.ball (0:ℂ) 1,Ψ k (ζ,d)∈V k
 eo:∀k,∀z∈V k,Ψ k (c k z,D k z)=z
 cS:∀k,∀ζ∈O k,∀d∈Metric.ball (0:ℂ) 1,c k (Ψ k (ζ,d))=ζ
 ep:∀k,∀ζ∈O k,∀d∈Metric.ball (0:ℂ) 1,D k (Ψ k (ζ,d))=d
def aj (S:C₂→ C₂):Type:={z:C₂ // z∈complexBall∧S z=z}
instance (S:C₂→ C₂):TopologicalSpace (aj S):=instTopologicalSpaceSubtype
instance (S:C₂→ C₂):T2Space (aj S):=inferInstanceAs (T2Space {z:C₂ // _})
instance (S:C₂→ C₂):SecondCountableTopology (aj S):=
 inferInstanceAs (SecondCountableTopology {z:C₂ // _})
lemma el (S:C₂→ C₂):Topology.IsInducing (fun x:aj S=>x.1):=
 Topology.IsInducing.subtypeVal
open Classical in
def gm {S:C₂→ C₂} (x0:aj S) (z:C₂):aj S:=
 if h:z∈complexBall∧S z=z then⟨z,h⟩else x0
lemma lO {S:C₂→ C₂} (x0:aj S) {z:C₂} (h:z∈complexBall∧S z=z):
  (gm x0 z).1=z:=by
 simp[gm,h]
section
variable {W:Type} [Group W] {ε:W →* ℤˣ} {ρ:W→ C₂→ C₂} {κ:Type} {V:κ→ Set C₂}
 {O:κ→ Set ℂ} {c D:κ→ C₂→ℂ} {φ:κ→ℂ→ C₂} {Ψ:κ→ℂ× ℂ→ C₂} {S:C₂→ C₂}
def al.N (_:al W ε ρ κ V O c D φ Ψ S) (w:W) (k:κ):Set C₂:=complexBall∩ρ w ⁻¹' V k
def al.T (_:al W ε ρ κ V O c D φ Ψ S) (w:W) (k:κ):Set ℂ:=Jc (ε w) ⁻¹' O k
def al.C (_:al W ε ρ κ V O c D φ Ψ S) (w:W) (k:κ) (z:C₂):ℂ:=
 Jc (ε w) (c k (ρ w z))
def al.Q (_:al W ε ρ κ V O c D φ Ψ S) (w:W) (k:κ) (t:ℂ):C₂:=
 ρ w⁻¹ (φ k (Jc (ε w) t))
variable (h:al W ε ρ κ V O c D φ Ψ S) (x0:aj S)
include h
lemma al.inv_left (w:W) {z:C₂} (hz:z∈complexBall):ρ w⁻¹ (ρ w z)=z:=by
 rw[←h.ρ_mul _ _ z hz,wD,h.ρ_one z hz]
lemma al.jZ {k:κ} {ζ:ℂ} (hζ:ζ∈O k):S (φ k ζ)=φ k ζ:=by
 rw[h.bR k _ (h.be k ζ hζ),h.bH k ζ hζ]
lemma al.ft {k:κ} {z:C₂} (hz:z∈V k):S z∈V k:=by
 rw[h.bR k z hz]
 exact h.be k _ (h.aY k z hz)
lemma al.iM {k:κ} {z:C₂} (hz:z∈V k):c k (S z)=c k z:=by
 rw[h.bR k z hz,h.bH k _ (h.aY k z hz)]
lemma al.gs {k:κ} {ζ:ℂ} (hζ:ζ∈O k):φ k ζ∈complexBall:=h.aO k (h.be k _ hζ)
variable {w w' γ:W} {k l:κ} {t:ℂ} {z:C₂}
lemma al.cY (ht:t∈h.T w k):h.Q w k t∈h.N w k∧S (h.Q w k t)=h.Q w k t ∧
  h.C w k (h.Q w k t)=t:=by
 have hp:=h.gs ht
 have e:=h.inv_left w⁻¹ hp
 rw[inv_inv]at e
 change ρ w (h.Q w k t)=_ at e
 exact⟨⟨h.bl _ _ hp,by rw[mem_preimage,e];exact h.be k _ ht⟩,
  by rw[al.Q,h.S_equiv _ _ hp,h.jZ ht],by rw[al.C,e,h.bH k _ ht,iz]⟩
lemma al.a9 (hz:z∈h.N w k):h.C w k z∈h.T w k∧h.Q w k (h.C w k z)=S z:=by
 refine⟨by rw[al.T,mem_preimage,al.C,iz];exact h.aY k _ hz.2,?_⟩
 rw[al.Q,al.C,iz,←h.bR k _ hz.2,←h.S_equiv _ _ (h.bl w z hz.1),
  h.inv_left w hz.1]
lemma al.cC (hz:z∈complexBall):∃p:W×κ,z∈h.N p.1 p.2:=
 let⟨w,k,hk⟩:=h.cover z hz
 ⟨(w,k),hz,hk⟩
lemma al.fN {z:C₂} (hz:z∈complexBall):S z∈complexBall∧S (S z)=S z:=by
 obtain⟨p,hp⟩:=h.cC hz
 have hq:=h.cY (h.a9 hp).1
 rw[(h.a9 hp).2]at hq
 exact⟨hq.1.1,hq.2.1⟩
lemma al.mo (hz:z∈complexBall) (hs:S z∈h.N w k):z∈h.N w k:=
 ⟨hz,h.jY _ _ (h.bl _ _ hz) (by rw[h.S_equiv _ _ hz];exact hs.2)⟩
lemma al.jN (hz:z∈h.N w k):h.C w k (S z)=h.C w k z:=by
 rw[al.C,←h.S_equiv _ _ hz.1,h.iM hz.2,al.C]
lemma al.cq:IsOpen (h.N w k):=
 (h.bV w).continuousOn.isOpen_inter_preimage ci (h.cw k)
lemma al.cQ:IsOpen (h.T w k):=(h.bQ k).preimage (mi _)
lemma al.gv (hz:z∈h.N w k):ContDiffAt ℝ ∞ (h.C w k) z:=
 ((
  jT _).comp_contDiffOn ((h.de k).comp ((h.bV w).mono inter_subset_left)
  fun _ hy=>hy.2)).contDiffAt (h.cq.mem_nhds hz)
lemma al.gD (ht:t∈h.T w k):ContDiffAt ℝ ∞ (h.Q w k) t:=
 ((
  h.bV _).comp ((h.cH k).comp (jT (ε w)).contDiffOn fun _ hy=>hy)
  fun _ hy=>h.gs hy).contDiffAt (h.cQ.mem_nhds ht)
lemma al.om (hγ:ε γ=1) (ht:t∈h.T w k) {f:ℂ→ C₂}
   (hf:∀s∈h.T w k,f s=ρ γ (h.Q w k s)) (hl:f t∈h.N w' l):
   ContDiffAt ℂ ω (fun s=>h.C w' l (f s)) t:=by
 have hu:∀s∈h.T w k,ρ w' (f s)=ρ (w'*γ*w⁻¹) (φ k (Jc (ε w) s)):=fun s hs=>by
   rw[hf s hs,h.ρ_mul _ _ _ (h.gs hs),h.ρ_mul _ _ _ (h.bl _ _ (h.gs hs))]
   rfl
 have hA:=((h.bV (w'*γ*w⁻¹)).continuousOn.comp (h.cH k).continuousOn
   fun _=>h.gs).isOpen_inter_preimage (h.bQ k) (h.cw l)
 have hB:=hA.preimage (mi (ε w))
 refine(DifferentiableOn.contDiffOn (fun s hs=>((mh (ε w)
   ((
    h.trans _ k l).differentiableAt (hA.mem_nhds hs))).congr_of_eventuallyEq
    ?_).differentiableWithinAt) hB).contDiffAt (hB.mem_nhds ⟨ht,?_⟩)
 · filter_upwards [hB.mem_nhds hs]with y hy
   rw[al.C,hu y hy.1,←iA,map_mul,map_mul,hγ,map_inv,w6,
    mul_inv_cancel_comm_assoc]
 · change ρ (w'*γ*w⁻¹) (φ k (Jc (ε w) t))∈V l
   rw[←hu t ht]
   exact hl.2
lemma al.jb (ht:t∈h.T w k) (hl:h.Q w k t∈h.N w' l):
  ContDiffAt ℂ ω (fun s=>h.C w' l (h.Q w k s)) t:=
 h.om (map_one ε) ht (fun _ hs=>(h.ρ_one _ (h.cY hs).1.1).symm) hl
lemma al.mP (w:W) (x:aj S):ρ w x.1∈complexBall∧S (ρ w x.1)=ρ w x.1:=
 ⟨h.bl _ _ x.2.1,by rw[h.S_equiv _ _ x.2.1,x.2.2]⟩
def al.aF (h:al W ε ρ κ V O c D φ Ψ S) (w:W) (x:aj S):aj S:=
 ⟨ρ w x.1,h.mP w x⟩
lemma al.eG (ht:t∈h.T w k):(gm x0 (h.Q w k t)).1=h.Q w k t:=
 lO x0 ⟨(h.cY ht).1.1,(h.cY ht).2.1⟩
def al.kF (h:al W ε ρ κ V O c D φ Ψ S) (x0:aj S) (w:W) (k:κ):
  OpenPartialHomeomorph (aj S) ℂ where
 toFun x:=h.C w k x.1
 invFun t:=gm x0 (h.Q w k t)
 source:=(fun x=>x.1) ⁻¹' h.N w k
 target:=h.T w k
 map_source' _ hx:=(h.a9 hx).1
 map_target' t ht:=by
  rw[mem_preimage,h.eG x0 ht]
  exact(h.cY ht).1
 left_inv' x hx:=vA (by rw[h.eG x0 (h.a9 hx).1,(h.a9 hx).2,x.2.2])
 right_inv' t ht:=by rw[h.eG x0 ht,(h.cY ht).2.2]
 open_source:=h.cq.preimage (el S).continuous
 open_target:=h.cQ
 continuousOn_toFun x hx:=((h.gv hx).continuousAt.comp
  (el S).continuous.continuousAt).continuousWithinAt
 continuousOn_invFun:=(el S).continuousOn_iff.2 (ContinuousOn.congr
  (fun t ht=>(h.gD ht).continuousAt.continuousWithinAt) fun t ht=>h.eG x0 ht)
def al.dw (h:al W ε ρ κ V O c D φ Ψ S) (x0:aj S):
  ChartedSpace ℂ (aj S) where
 atlas:=range fun p:W×κ=>h.kF x0 p.1 p.2
 chartAt x:=h.kF x0 (h.cC x.2.1).choose.1 (h.cC x.2.1).choose.2
 mem_chart_source x:=(h.cC x.2.1).choose_spec
 chart_mem_atlas x:=⟨_,rfl⟩
lemma al.ch (x:aj S):letI:=h.dw x0
  ∃w k,x.1∈h.N w k∧chartAt ℂ x=h.kF x0 w k:=
 ⟨_,_,(h.cC x.2.1).choose_spec,rfl⟩
lemma al.isManifold:letI:=h.dw x0
  IsManifold 𝓘(ℂ,ℂ) ω (aj S):=by
 letI:=h.dw x0
 refine xF _ _ _ ?_
 rintro _ _ ⟨⟨w,k⟩,rfl⟩ ⟨⟨w',l⟩,rfl⟩ t ht
 have h1:t∈h.T w k:=ht.1.1
 have h2:(gm x0 (h.Q w k t)).1∈h.N w' l:=ht.1.2
 rw[h.eG x0 h1]at h2
 refine((h.jb h1 h2).congr_of_eventuallyEq ?_).contDiffWithinAt
 filter_upwards [h.cQ.mem_nhds h1]with s hs
 exact vr (h.C w' l) (h.eG x0 hs)
lemma al.rb (γ:W) (hγ:ε γ=1):letI:=h.dw x0
  ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (h.aF γ):=by
 letI:=h.dw x0
 intro x
 obtain⟨w,k,hk,e⟩:=h.ch x0 x
 obtain⟨w',l,hl,e'⟩:=h.ch x0 (h.aF γ x)
 refine ya.2 ⟨((el S).continuous_iff.2 (show Continuous fun x:aj S=>
  ρ γ x.1 from(h.bV γ).continuousOn.comp_continuous (el S).continuous
   fun x=>x.2.1)).continuousAt,xm ?_⟩
 change ContDiffAt ℂ ω (fun t=>chartAt ℂ (h.aF γ x) (h.aF γ ((chartAt ℂ x).symm t)))
  (chartAt ℂ x x)
 rw[e,e']
 have h1:=(h.a9 hk).1
 refine(h.om hγ h1 (f:=fun t=>ρ γ (h.Q w k t)) (fun _ _=>rfl)
  (by rw[(h.a9 hk).2,x.2.2];exact hl)).congr_of_eventuallyEq ?_
 filter_upwards [h.cQ.mem_nhds h1]with s hs
 exact vr (fun z=>h.C w' l (ρ γ z)) (h.eG x0 hs)
lemma al.qc:letI:=h.dw x0
  ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,C₂) ∞ (fun x:aj S=>x.1):=by
 letI:=h.dw x0
 intro x
 obtain⟨w,k,hk,e⟩:=h.ch x0 x
 refine ya.2 ⟨(el S).continuous.continuousAt,
  xm ?_⟩
 change ContDiffAt ℝ ∞ (fun ζ=>((chartAt ℂ x).symm ζ).1) (chartAt ℂ x x)
 rw[e]
 have h1:=(h.a9 hk).1
 refine(h.gD h1).congr_of_eventuallyEq ?_
 filter_upwards [h.cQ.mem_nhds h1]with s hs using h.eG x0 hs
def bu {S:C₂→ C₂} (x0:aj S) (z:C₂):aj S:=gm x0 (S z)
lemma al.eh {z:C₂} (hz:z∈complexBall):(bu x0 z).1=S z:=
 lO x0 (h.fN hz)
omit h in
lemma eg (x:aj S):bu x0 x.1=x:=
 vA ((lO x0 (by rw[x.2.2];exact x.2)).trans x.2.2)
lemma al.jz (w:W) {z:C₂} (hz:z∈complexBall):
  bu x0 (ρ w z)=h.aF w (bu x0 z):=vA (by
 rw[h.eh x0 (h.bl w z hz),h.S_equiv w z hz,←h.eh x0 hz]
 rfl)
lemma al.fq:ContDiffOn ℝ ∞ S complexBall:=fun z hz=>by
 obtain⟨p,hp⟩:=h.cC hz
 refine(((h.gD (h.a9 hp).1).comp z (h.gv hp)).congr_of_eventuallyEq
  ?_).contDiffWithinAt
 filter_upwards [h.cq.mem_nhds hp]with y hy using(h.a9 hy).2.symm
lemma al.pv:letI:=h.dw x0
  ContMDiffOn 𝓘(ℝ,C₂) 𝓘(ℝ,ℂ) ∞ (bu x0) complexBall:=by
 letI:=h.dw x0
 intro z hz
 obtain⟨w,k,hk,e⟩:=h.ch x0 (bu x0 z)
 rw[h.eh x0 hz]at hk
 have hk:=h.mo hz hk
 refine(ya.2 ⟨ContinuousWithinAt.continuousAt ((el
  S).continuousOn_iff.2 (h.fq.continuousOn.congr fun y hy=>h.eh x0 hy) z hz)
   (ci.mem_nhds hz),xm ?_⟩).contMDiffWithinAt
 change ContDiffAt ℝ ∞ (fun y=>chartAt ℂ (bu x0 z) (bu x0 y)) z
 rw[e]
 refine(h.gv hk).congr_of_eventuallyEq ?_
 filter_upwards [h.cq.mem_nhds hk]with y hy
 exact(vr (h.C w k) (h.eh x0 hy.1)).trans (h.jN hy)
lemma al.uD (x:aj S):letI:=h.dw x0
   ∃U:Set (aj S),IsOpen U∧x∈U∧∃(E:C₂→ℂ) (Θ:aj S× ℂ→ C₂),
    (∀z∈complexBall,bu x0 z∈U→ ContDiffAt ℝ ∞ E z ∧
     E z∈Metric.ball (0:ℂ) 1∧Θ (bu x0 z,E z)=z) ∧
    ∀y∈U,∀d∈Metric.ball (0:ℂ) 1,
     ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,C₂) ∞ Θ (y,d) ∧
     Θ (y,d)∈complexBall∧bu x0 (Θ (y,d))=y∧E (Θ (y,d))=d:=by
 letI:=h.dw x0
 obtain⟨⟨w,k⟩,hk⟩:=h.cC x.2.1
 refine⟨(fun x=>x.1) ⁻¹' h.N w k,h.cq.preimage (el S).continuous,hk,
   fun z=>D k (ρ w z),fun q=>ρ w⁻¹ (Ψ k (c k (ρ w q.1.1),q.2)),fun z hz hy=>?_,
   fun y hy d hd=>?_⟩
 · rw[mem_preimage,h.eh x0 hz]at hy
   have hz':=h.mo hz hy
   refine⟨((h.dI k).comp ((h.bV w).mono inter_subset_left)
    fun _ hy=>hy.2).contDiffAt (h.cq.mem_nhds hz'),h.dH k _ hz'.2,?_⟩
   change ρ w⁻¹ (Ψ k (c k (ρ w (bu x0 z).1),D k (ρ w z)))=z
   rw[h.eh x0 hz,←h.S_equiv _ _ hz,h.iM hz'.2,h.eo k _ hz'.2,h.inv_left w hz]
 · have hO:=h.aY k _ hy.2
   have hV:=h.cP k _ hO d hd
   have hB:=h.aO k hV
   have e:ρ w (ρ w⁻¹ (Ψ k (c k (ρ w y.1),d)))=Ψ k (c k (ρ w y.1),d):=by
    simpa using h.inv_left w⁻¹ hB
   have h1:ContDiffOn ℝ ∞ (fun q:C₂× ℂ=>ρ w⁻¹ (Ψ k (c k (ρ w q.1),q.2)))
     (h.N w k×ˢ Metric.ball (0:ℂ) 1):=
    (h.bV w⁻¹).comp ((h.fF k).comp (((h.de k).comp ((h.bV w).comp
     contDiff_fst.contDiffOn fun q hq=>hq.1.1) fun q hq=>hq.1.2).prodMk
      contDiff_snd.contDiffOn) fun q hq=>⟨h.aY k _ hq.1.2,hq.2⟩)
     fun q hq=>h.aO k (h.cP k _ (h.aY k _ hq.1.2) _ hq.2)
   refine⟨xp (g:=fun q:C₂× ℂ=>ρ w⁻¹ (Ψ k (c k (ρ w q.1),q.2)))
    (f:=fun q:aj S× ℂ=>(q.1.1,q.2)) (y,d) (vK.2
     (h1.contDiffAt ((h.cq.prod Metric.isOpen_ball).mem_nhds ⟨hy,hd⟩)))
     (ContMDiffAt.prodMk_space ((h.qc x0 y).comp (y,d) contMDiffAt_fst)
      contMDiffAt_snd),h.bl _ _ hB,vA ?_,by
    change D k (ρ w (ρ w⁻¹ _))=d
    rw[e,h.ep k _ hO d hd]⟩
   rw[h.eh x0 (h.bl _ _ hB),h.S_equiv _ _ hB,h.bR k _ hV,h.cS k _ hO d hd,
    ←h.bR k _ hy.2,(h.mP w y).2,h.inv_left w y.2.1]
end
lemma eA:(ω:WithTop ℕ∞)≠0:=by simp
lemma bs:(∞:WithTop ℕ∞)≠0:=by simp
def bq (w:Fin 4→ C₂):Matrix (Fin 4) (Fin 4) ℝ:=fun i j=>realCoordinates (w j) i
lemma iR {A B:ℂ →L[ℝ] ℂ} {m α:ℂ} (hm:m≠0) (hα:α≠0)
  (h:∀t,A t=m*B (α*t)):
  ∃ϱ:ℝ,0<ϱ∧LinearMap.det A.toLinearMap=ϱ* LinearMap.det B.toLinearMap:=by
 have hn:∀c,LinearMap.det (LinearMap.mul ℝ ℂ c)=normSq c:=fun c=>by
  rw[←xw]
  exact(Algebra.norm_apply ℝ c).symm
 refine⟨_,mul_pos (wk.2 hm) (wk.2 hα),?_⟩
 rw[show A.toLinearMap= LinearMap.mul ℝ ℂ m ∘ₗ B.toLinearMap ∘ₗ LinearMap.mul ℝ ℂ α from
  LinearMap.ext h,vS,vS,hn,hn]
 ring
lemma tv {α:ℂ} (hα:α≠0) {A B A' B':ℂ →L[ℝ] C₂} (hA:∀t,A' t=A (α*t))
  (hB:∀t,B' t=B (α*t)):∃ϱ:ℝ,0<ϱ ∧
   (bq ![A' 1,A' I,B' 1,B' I]).det =
    ϱ*(bq ![A 1,A I,B 1,B I]).det:=by
 have h1:∀R:ℂ →L[ℝ] C₂,R (α*1)=α.re•R 1+α.im•R I:=fun R=>by
  rw[←map_smul,←map_smul,←map_add]
  congr 1
  apply vo<;>simp
 have h2:∀R:ℂ →L[ℝ] C₂,R (α*I)=(-α.im)•R 1+α.re•R I:=fun R=>by
  rw[←map_smul,←map_smul,←map_add]
  congr 1
  apply vo<;>simp
 refine⟨(α.re*α.re+α.im*α.im)^2,
  xZ (vT α▸wk.2 hα) 2,?_⟩
 have h3:bq ![A' 1,A' I,B' 1,B' I] =
   bq ![A 1,A I,B 1,B I] *
    !![α.re,-α.im,0,0;α.im,α.re,0,0;0,0,α.re,-α.im;0,0,α.im,α.re]:=by
  rw[hA,hA,hB,hB,h1,h1,h2,h2]
  ext i j
  rw[wt,Fin.sum_univ_four]
  fin_cases j<;>fin_cases i<;>simp[bq,realCoordinates]<;>ring
 rw[h3,yU,wF]
 congr 1
 simp[xG,Fin.sum_univ_succ,Fin.succAbove]
 ring
lemma jy {E G:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {K:ℂ→E →L[ℝ] G} {g:ℂ→E} {g':ℂ →L[ℝ] E} {f:ℂ→G} {p:ℂ}
  (hK:DifferentiableAt ℝ K p) (hg:HasFDerivAt g g' p) (h0:g p=0)
  (hf:∀ᶠ t in nhds p,f t=K t (g t)):fderiv ℝ f p=(K p).comp g':=by
 have h1:=hK.hasFDerivAt.clm_apply hg
 rw[h0,map_zero,add_zero]at h1
 exact(h1.congr_of_eventuallyEq hf).fderiv
def d8:C₂ ≃ₗ[ℝ] (Fin 4→ℝ) where
 toFun:=realCoordinates
 invFun f:=![⟨f 0,f 1⟩,⟨f 2,f 3⟩]
 map_add' x y:=by
  ext i
  fin_cases i<;>simp[realCoordinates]
 map_smul' t x:=by
  ext i
  fin_cases i<;>simp[realCoordinates]
 left_inv x:=by
  ext i
  fin_cases i<;>simp[realCoordinates]
 right_inv f:=by
  ext i
  fin_cases i<;>simp[realCoordinates]
lemma kx (A:C₂ →L[ℝ] C₂) (v:Fin 4→ C₂) (e:Fin 4→ℝ):
  (bq (fun j=>e j•A (v j))).det =
   LinearMap.det A.toLinearMap*(∏ j,e j)*(bq v).det:=by
 have h1:bq (fun j=>e j•A (v j)) =
   LinearMap.toMatrix' (d8.toLinearMap ∘ₗ A.toLinearMap ∘ₗ d8.symm.toLinearMap) *
    bq v*Matrix.diagonal e:=by
  ext i j
  rw[Matrix.mul_diagonal]
  have h2:=wd (LinearMap.toMatrix'_mulVec
   (d8.toLinearMap ∘ₗ A.toLinearMap ∘ₗ d8.symm.toLinearMap)
   (d8 (v j))) i
  have h3:(d8.toLinearMap ∘ₗ A.toLinearMap ∘ₗ d8.symm.toLinearMap)
    (d8 (v j))=d8 (A (v j)):=by simp
  rw[h3]at h2
  have h4:bq (fun j=>e j•A (v j)) i j=e j*d8 (A (v j)) i:=by
   change d8 (e j•A (v j)) i=_
   rw[map_smul]
   rfl
  rw[h4,←h2,wF]
  rfl
 rw[h1,yU,yU,Matrix.det_diagonal,wA,
  LinearMap.det_conj]
 ring
section
variable {W:Type} [Group W] {ε:W →* ℤˣ} {ρ:W→ C₂→ C₂} {κ:Type} {V:κ→ Set C₂}
 {O:κ→ Set ℂ} {c D:κ→ C₂→ℂ} {φ:κ→ℂ→ C₂} {Ψ:κ→ℂ× ℂ→ C₂} {S:C₂→ C₂}
def al.bN (h:al W ε ρ κ V O c D φ Ψ S) (_:aj S) (u:C₂→ C₂) (x:aj S):Prop:=
 let p:=(h.cC x.2.1).choose
 fderiv ℝ (h.C p.1 p.2) x.1 (u x.1)=0
def al.dk (h:al W ε ρ κ V O c D φ Ψ S) (_:aj S) (u:C₂→ C₂)
  (x:aj S):ℝ:=
 let p:=(h.cC x.2.1).choose
 LinearMap.det (fderiv ℝ (fun t=>fderiv ℝ (h.C p.1 p.2) (h.Q p.1 p.2 t) (u (h.Q p.1 p.2 t)))
  (h.C p.1 p.2 x.1)).toLinearMap
def al.cF (h:al W ε ρ κ V O c D φ Ψ S) (_:aj S) (N:C₂→ C₂)
  (x:aj S):ℝ:=
 let p:=(h.cC x.2.1).choose
 let A:=fderiv ℝ (h.Q p.1 p.2) (h.C p.1 p.2 x.1)
 let B:=fderiv ℝ (fun t=>N (h.Q p.1 p.2 t)) (h.C p.1 p.2 x.1)
 (bq ![A 1,A I,B 1,B I]).det
def al.bT (h:al W ε ρ κ V O c D φ Ψ S) (_:aj S) (F:C₂→ℂ)
  (x:aj S):ℝ:=
 let p:=(h.cC x.2.1).choose
 LinearMap.det (fderiv ℝ (fun t=>F (h.Q p.1 p.2 t)) (h.C p.1 p.2 x.1)).toLinearMap
variable (h:al W ε ρ κ V O c D φ Ψ S)
include h
lemma al.dC {w:W} {k:κ} {z:C₂} (hz:z∈h.N w k):
  HasFDerivAt (h.C w k) (fderiv ℝ (h.C w k) z) z:=
 ((h.gv hz).differentiableAt bs).hasFDerivAt
lemma al.dQ {w:W} {k:κ} {t:ℂ} (ht:t∈h.T w k):
  HasFDerivAt (h.Q w k) (fderiv ℝ (h.Q w k) t) t:=
 ((h.gD ht).differentiableAt bs).hasFDerivAt
lemma al.dT {w:W} {k:κ} {z:C₂} (hz:z∈h.N w k) {u:C₂→ C₂}
  (hu:ContDiffOn ℝ ∞ u complexBall):
  DifferentiableAt ℝ (fun y=>fderiv ℝ (h.C w k) y (u y)) z:=
 ((
  (h.gv hz).fderiv_right (m:=∞) xj).clm_apply
  (hu.contDiffAt (ci.mem_nhds hz.1))).differentiableAt bs
lemma al.cmp {w w':W} {k l:κ} {z:C₂} (hS:S z=z) (h0:z∈h.N w k)
   (h1:z∈h.N w' l):∃α:ℂ,α≠0 ∧
    (∀{G:Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g:C₂→G),
     DifferentiableAt ℝ g z→∀t,fderiv ℝ (fun s=>g (h.Q w k s)) (h.C w k z) t =
      fderiv ℝ (fun s=>g (h.Q w' l s)) (h.C w' l z) (α*t)) ∧
    ∃m:ℂ→ℂ,DifferentiableAt ℝ m (h.C w' l z)∧m (h.C w' l z)≠0∧∀ᶠ y in nhds z,
     ∀v,fderiv ℝ (h.C w k) y v=m (h.C w' l y)*fderiv ℝ (h.C w' l) y v:=by
 have t0:=(h.a9 h0).1
 have t1:=(h.a9 h1).1
 have q0:=(h.a9 h0).2.trans hS
 have q1:=(h.a9 h1).2.trans hS
 have hθ:=h.jb t0 (by rw[q0];exact h1)
 have hκ:=h.jb t1 (by rw[q1];exact h0)
 have hq:∀ᶠ s in nhds (h.C w k z),h.Q w k s=h.Q w' l (h.C w' l (h.Q w k s)):=by
   filter_upwards [h.cQ.mem_nhds t0,(h.gD t0).continuousAt.preimage_mem_nhds
    (h.cq.mem_nhds (by rw[q0];exact h1))]with s hs hs'
   rw[(h.a9 hs').2,(h.cY hs).2.1]
 have dθ:=(hθ.differentiableAt eA).hasDerivAt
 have dκ:=(hκ.differentiableAt eA).hasDerivAt
 have ha:=(HasDerivAt.comp (h₂:=fun s=>h.C w k (h.Q w' l s))
   (h:=fun s=>h.C w' l (h.Q w k s)) (h.C w k z) (by rw[q0];exact dκ) dθ).unique
    ((
     vP _).congr_of_eventuallyEq (by
     filter_upwards [hq,h.cQ.mem_nhds t0]with s hs hs'
     exact(vr (h.C w k) hs.symm).trans (h.cY hs').2.2))
 have h2:ContDiffAt ℂ ω (deriv fun s=>h.C w k (h.Q w' l s)) (h.C w' l z):=
   (hκ.fderiv_right (m:=ω) le_top).clm_apply xq
 refine⟨_,right_ne_zero_of_mul (ha▸wl),fun g hg t=>?_,_,
   (h2.restrict_scalars ℝ).differentiableAt eA,
   left_ne_zero_of_mul (ha▸wl),?_⟩
 · rw[((
      wG (g:=fun s=>g (h.Q w' l s)) (f:=fun s=>h.C w' l (h.Q w k s)) _
    (by
     rw[q0]
     exact(vO (g:=g) _ (by rw[q1];exact hg)
      (h.dQ t1).differentiableAt).hasFDerivAt)
    dθ.complexToReal_fderiv).congr_of_eventuallyEq (hq.mono fun s hs=>vr g hs)).fderiv]
   rfl
 · filter_upwards [h.cq.mem_nhds h0,h.cq.mem_nhds h1]with y hy hy' v
   rw[((
      wG (g:=fun s=>h.C w k (h.Q w' l s)) (f:=h.C w' l) y
    ((
     h.jb (h.a9 hy').1 (by
     rw[(h.a9 hy').2,←(h.a9 hy).2]
     exact(h.cY (h.a9 hy).1).1)).differentiableAt
      eA).hasDerivAt.complexToReal_fderiv (h.dC hy')).congr_of_eventuallyEq (by
     filter_upwards [h.cq.mem_nhds hy,h.cq.mem_nhds hy']with x hx hx'
     rw[Function.comp_apply,(h.a9 hx').2,h.jN hx])).fderiv]
   rfl
omit h in
lemma al.oF (h:al W ε ρ κ V O c D φ Ψ S) (x0:aj S) (w:W) (k:κ) {ζ:ℂ}
  (hζ:Jc (ε w) ζ∈O k) (x:aj S) {q:ℂ→ C₂}
  (hq:∀t,q t=ρ w⁻¹ (φ k (Jc (ε w) t))) {C:C₂→ℂ}
  (hC:∀z,C z=Jc (ε w) (c k (ρ w z))) (hx:x.1=q ζ) {u N:C₂→ C₂} {F:C₂→ℂ}
  (hu:ContDiffOn ℝ ∞ u complexBall) (hN:ContDiffOn ℝ ∞ N complexBall)
  (hF:ContDiffOn ℝ ∞ F complexBall):
  (h.bN x0 u x↔fderiv ℝ C (q ζ) (u (q ζ))=0) ∧
  (h.bN x0 u x→∃ϱ:ℝ,0<ϱ∧h.dk x0 u x =
   ϱ* LinearMap.det (fderiv ℝ (fun t=>fderiv ℝ C (q t) (u (q t))) ζ).toLinearMap) ∧
  (∃ϱ:ℝ,0<ϱ∧h.cF x0 N x=ϱ*Matrix.det (fun i j=>realCoordinates
   ((
    ![fderiv ℝ q ζ 1,fderiv ℝ q ζ I,fderiv ℝ (fun t=>N (q t)) ζ 1,
    fderiv ℝ (fun t=>N (q t)) ζ I]:Fin 4→ C₂) j) i:
     Matrix (Fin 4) (Fin 4) ℝ)) ∧
  (∃ϱ:ℝ,0<ϱ∧h.bT x0 F x =
   ϱ* LinearMap.det (fderiv ℝ (fun t=>F (q t)) ζ).toLinearMap):=by
 obtain rfl:q=h.Q w k:=funext hq
 obtain rfl:C=h.C w k:=funext hC
 have hm:=h.cY hζ
 have hz:h.C w k x.1=ζ:=by rw[hx,hm.2.2]
 rw[←hx]at hm ⊢
 have hb:=ci.mem_nhds x.2.1
 have hp:=(h.cC x.2.1).choose_spec
 obtain⟨α,hα,hg,m,hm1,hm0,he⟩:=h.cmp x.2.2 hp hm.1
 rw[hz]at hm1 hm0
 simp only[hz]at hg
 have h1:h.bN x0 u x↔fderiv ℝ (h.C w k) x.1 (u x.1)=0:=by
  change fderiv ℝ _ x.1 (u x.1)=0↔_
  rw[he.self_of_nhds,vE,hz]
  exact yA hm0
 refine⟨h1,fun h0=>iR hm0 hα fun t=>(hg _ (h.dT hp hu) t).trans ?_,
  tv hα (hg (fun z=>z) yg)
   (hg N ((hN.contDiffAt hb).differentiableAt bs)),
  iR wl hα fun t=>by
   rw[wO]
   exact hg F ((hF.contDiffAt hb).differentiableAt bs) t⟩
 have hQ:=h.dQ hζ
 rw[jy (K:=fun s=>ContinuousLinearMap.mul ℝ ℂ (m s))
  (g:=fun s=>fderiv ℝ (h.C w k) (h.Q w k s) (u (h.Q w k s)))
  ((ContinuousLinearMap.mul ℝ ℂ).differentiableAt.comp ζ hm1)
  (vO (g:=fun y=>fderiv ℝ (h.C w k) y (u y)) ζ
   (by rw[←hx];exact h.dT hm.1 hu) hQ.differentiableAt).hasFDerivAt
  (by
    rw[←hx];exact h1.1 h0) (by
   filter_upwards [hQ.continuousAt.eventually (by rw[←hx];exact he),
    h.cQ.mem_nhds hζ]with s hs hs'
   rw[hs,(h.cY hs').2.2]
   rfl)]
 rfl
def al.eC (x0:aj S) {w:W} {k:κ} {x:aj S} (hx:x.1∈h.N w k) {u N:C₂→ C₂}
  {F:C₂→ℂ} (hu:ContDiffOn ℝ ∞ u complexBall) (hN:ContDiffOn ℝ ∞ N complexBall)
  (hF:ContDiffOn ℝ ∞ F complexBall):=
 h.oF x0 w k (h.a9 hx).1 x (q:=h.Q w k) (fun _=>rfl) (C:=h.C w k)
  (fun _=>rfl) ((h.a9 hx).2.trans x.2.2).symm hu hN hF
lemma al.two {w0:W} {k:κ} (w:W) {z:C₂} (hz:z∈h.N w0 k):
  ρ w z∈h.N (w0*w⁻¹) k∧h.C (w0*w⁻¹) k (ρ w z)=Jc (ε w) (h.C w0 k z):=by
 have e:ρ (w0*w⁻¹) (ρ w z)=ρ w0 z:=by
  rw[h.ρ_mul _ _ _ (h.bl w z hz.1),h.inv_left w hz.1]
 exact⟨⟨h.bl _ _ hz.1,by rw[mem_preimage,e];exact hz.2⟩,by
  rw[al.C,e,al.C,map_mul,wF,map_inv,Int.units_inv_eq_self,iA]⟩
lemma al.lP {w0:W} {k:κ} {w:W} {t:ℂ} (ht:t∈h.T (w0*w⁻¹) k):
  Jc (ε w) t∈h.T w0 k∧h.Q (w0*w⁻¹) k t=ρ w (h.Q w0 k (Jc (ε w) t)):=by
 have e:Jc (ε (w0*w⁻¹)) t=Jc (ε w0) (Jc (ε w) t):=by
  rw[map_mul,map_inv,Int.units_inv_eq_self,iA]
 rw[al.T,mem_preimage,e]at ht
 exact⟨ht,by rw[al.Q,e,yK,inv_inv,h.ρ_mul _ _ _ (h.gs ht)];rfl⟩
lemma al.pX {w w0:W} {k:κ} {x:C₂} (hx:x∈h.N w0 k) (hS:S x=x) {J:ℂ →L[ℝ] ℂ}
  (hJ:∀t,J t=Jc (ε w) t):J (h.C (w0*w⁻¹) k (ρ w x))=h.C w0 k x ∧
   h.Q w0 k (h.C w0 k x)=x∧HasFDerivAt (fun s=>h.Q w0 k (J s))
    ((fderiv ℝ (h.Q w0 k) (h.C w0 k x)).comp J) (h.C (w0*w⁻¹) k (ρ w x)):=by
 have j:J (h.C (w0*w⁻¹) k (ρ w x))=h.C w0 k x:=by rw[hJ,(h.two w hx).2,iz]
 exact⟨j,(h.a9 hx).2.trans hS,wG (g:=h.Q w0 k) _
  (by rw[j];exact h.dQ (h.a9 hx).1) J.hasFDerivAt⟩
lemma al.tr {E G:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {w w0:W} {k:κ} {x:C₂} (hx:x∈h.N w0 k) (hS:S x=x)
  {J:ℂ →L[ℝ] ℂ} (hJ:∀t,J t=Jc (ε w) t) {K:C₂→E →L[ℝ] G} {f:C₂→E} {g:C₂→G}
  (hK:DifferentiableAt ℝ K x) (hf:DifferentiableAt ℝ f x) (h0:f x=0)
  (he:∀ᶠ y in nhds x,S y=y→ g (ρ w y)=K y (f y)):
  fderiv ℝ (fun s=>g (h.Q (w0*w⁻¹) k s)) (h.C (w0*w⁻¹) k (ρ w x)) =
   (K x).comp ((fderiv ℝ (fun s=>f (h.Q w0 k s)) (h.C w0 k x)).comp J):=by
 obtain⟨j,q,d⟩:=h.pX hx hS hJ
 have q':=(vr (h.Q w0 k) j).trans q
 rw[jy (K:=fun s=>K (h.Q w0 k (J s))) (g:=fun s=>f (h.Q w0 k (J s)))
  (vO (g:=K) _ (by rw[q'];exact hK) d.differentiableAt)
  (wG (g:=fun s=>f (h.Q w0 k s)) _ (by
   rw[j]
   exact(vO (g:=f) _ (by rw[q];exact hf)
    (h.dQ (h.a9 hx).1).differentiableAt).hasFDerivAt) J.hasFDerivAt)
  (by
    rw[q'];exact h0) (by
   filter_upwards [h.cQ.mem_nhds (h.a9 (h.two w hx).1).1,
    d.continuousAt.eventually (show ∀ᶠ y in nhds (h.Q w0 k (J _)),
     S y=y→ g (ρ w y)=K y (f y)by rw[q'];exact he)]with s hs hs'
   rw[(h.lP hs).2,←hJ,hs' (by rw[hJ];exact(h.cY (h.lP hs).1).2.1)]),q']
 rfl
omit h in
lemma al.o7 (h:al W ε ρ κ V O c D φ Ψ S) (x0:aj S) (w:W) (x:aj S)
  {N:C₂→ C₂} (hN:ContDiffOn ℝ ∞ N complexBall) {s:ℝ} (hs:s≠0)
  (hNe:∀y:aj S,N (ρ w y.1)=s•fderiv ℝ (ρ w) y.1 (N y.1)) (h0:N x.1=0)
  (hdet:0<LinearMap.det (fderiv ℝ (ρ w) x.1).toLinearMap):
  ∃ϱ:ℝ,0<ϱ∧h.cF x0 N (h.aF w x)=ϱ*h.cF x0 N x:=by
 obtain⟨⟨w0,k⟩,hk:x.1∈h.N w0 k⟩:=h.cC x.2.1
 obtain⟨J,hJ,-,hJ1,e,he,hJI⟩:=iB (ε w)
 have hk':(h.aF w x).1∈h.N (w0*w⁻¹) k:=(h.two w hk).1
 have h1:ContDiffOn ℝ ∞ (fun _:C₂=>(0:ℂ)) complexBall:=vu
 obtain⟨-,-,⟨ϱ1,oA,e1⟩,-⟩:=h.eC x0 hk hN hN h1
 obtain⟨-,-,⟨ϱ2,oD,e2⟩,-⟩:=h.eC x0 (x:=h.aF w x) hk' hN hN h1
 obtain⟨j,q,d⟩:=h.pX hk x.2.2 hJ
 have hb:=ci.mem_nhds x.2.1
 have hρ:=(h.bV w).contDiffAt hb
 have d1:fderiv ℝ (h.Q (w0*w⁻¹) k) (h.C (w0*w⁻¹) k (ρ w x.1))=(fderiv ℝ (ρ w) x.1).comp
   ((fderiv ℝ (h.Q w0 k) (h.C w0 k x.1)).comp J):=
  ((
   wG (g:=ρ w) _ (by
   rw[j,q]
   exact(hρ.differentiableAt bs).hasFDerivAt) d).congr_of_eventuallyEq (by
    filter_upwards [h.cQ.mem_nhds (h.a9 hk').1]with s hs
    rw[(h.lP hs).2,←hJ]
    rfl)).fderiv
 have d2:=h.tr hk x.2.2 hJ (K:=fun y=>s•fderiv ℝ (ρ w) y) (g:=N)
  (((hρ.fderiv_right (m:=∞) xj).differentiableAt bs).const_smul s)
  ((
   hN.contDiffAt hb).differentiableAt bs) h0 (by
   filter_upwards [hb]with y hy hS using hNe ⟨y,hy,hS⟩)
 have h6:(∏ j,(![1,e,s,s*e]:Fin 4→ℝ) j)=(s*e)^2:=by
  simp[Fin.prod_univ_four]
  ring
 have e3:∀A B A' B':ℂ →L[ℝ] C₂,A'=(fderiv ℝ (ρ w) x.1).comp (A.comp J) →
   B'=(s•fderiv ℝ (ρ w) x.1).comp (B.comp J) →
   (bq ![A' 1,A' I,B' 1,B' I]).det =
    LinearMap.det (fderiv ℝ (ρ w) x.1).toLinearMap*(s*e)^2 *
     (bq ![A 1,A I,B 1,B I]).det:=by
  rintro A B _ _ rfl rfl
  rw[←h6,←kx]
  congr 2
  funext j
  fin_cases j<;>simp[hJ1,hJI,smul_smul,wF,-Complex.real_smul]
 refine⟨ϱ2*(LinearMap.det (fderiv ℝ (ρ w) x.1).toLinearMap*(s*e)^2)/ϱ1,
  by positivity,?_⟩
 rw[e2.trans (vr (ϱ2*·) (e3 _ _ _ _ d1 d2)),e1]
 change _=_*(ϱ1*(bq _).det)
 field_simp
omit h in
lemma al.pS (h:al W ε ρ κ V O c D φ Ψ S) (x0:aj S) (w:W) (x:aj S)
  {u:C₂→ C₂} (hu:ContDiffOn ℝ ∞ u complexBall) {s:ℝ} (hs:s≠0)
  (hue:∀y:aj S,u (ρ w y.1)=s•fderiv ℝ (ρ w) y.1 (u y.1))
  (h0:h.bN x0 u x):h.bN x0 u (h.aF w x) ∧
   ∃ϱ:ℝ,0<ϱ∧h.dk x0 u (h.aF w x)=ϱ*h.dk x0 u x:=by
 obtain⟨⟨w0,k⟩,hk:x.1∈h.N w0 k⟩:=h.cC x.2.1
 obtain⟨J,hJ,hd,-⟩:=iB (ε w)
 have hk':(h.aF w x).1∈h.N (w0*w⁻¹) k:=(h.two w hk).1
 have h1:ContDiffOn ℝ ∞ (fun _:C₂=>(0:ℂ)) complexBall:=vu
 have q:=(h.a9 hk).2.trans x.2.2
 have q':=(h.a9 hk').2.trans (h.aF w x).2.2
 obtain⟨z1,i1,-⟩:=h.eC x0 hk hu hu h1
 obtain⟨z2,i2,-⟩:=h.eC x0 (x:=h.aF w x) hk' hu hu h1
 have he:∀ᶠ y in nhds x.1,S y=y→ fderiv ℝ (h.C (w0*w⁻¹) k) (ρ w y) (u (ρ w y)) =
   (s•J) (fderiv ℝ (h.C w0 k) y (u y)):=by
  filter_upwards [h.cq.mem_nhds hk]with y hy hS
  rw[hue ⟨y,hy.1,hS⟩,map_smul]
  exact vr (s•·) (wu (((h.dC (h.two w hy).1).comp y
   ((
    (h.bV w).contDiffAt (ci.mem_nhds hy.1)).differentiableAt
    bs).hasFDerivAt).unique ((J.hasFDerivAt.comp y (h.dC hy)).congr_of_eventuallyEq (by
     filter_upwards [h.cq.mem_nhds hy]with z hz
     exact(h.two w hz).2.trans (hJ _).symm))) (u y))
 have h2:=z1.1 h0
 rw[q]at h2
 have h3:h.bN x0 u (h.aF w x):=z2.2 (by
  rw[q']
  exact(he.self_of_nhds x.2.2).trans (by rw[h2,map_zero]))
 obtain⟨ϱ1,oA,e1⟩:=i1 h0
 obtain⟨ϱ2,oD,e2⟩:=i2 h3
 have hJ0:LinearMap.det J.toLinearMap≠0:=by
  rw[hd]
  exact_mod_cast (ε w).ne_zero
 have h4:=h.tr hk x.2.2 hJ (K:=fun _=>s•J)
  (g:=fun z=>fderiv ℝ (h.C (w0*w⁻¹) k) z (u z)) (xb _) (h.dT hk hu)
  h2 he
 refine⟨h3,ϱ2*(s^2* LinearMap.det J.toLinearMap^2)/ϱ1,by positivity,?_⟩
 rw[e2,e1,show(fderiv ℝ (fun t=>fderiv ℝ (h.C (w0*w⁻¹) k) (h.Q (w0*w⁻¹) k t)
  (u (
    h.Q (w0*w⁻¹) k t))) (h.C (w0*w⁻¹) k (h.aF w x).1)).toLinearMap=s•(J.toLinearMap ∘ₗ
   (fderiv ℝ (fun t=>fderiv ℝ (h.C w0 k) (h.Q w0 k t) (u (h.Q w0 k t)))
    (h.C w0 k x.1)).toLinearMap ∘ₗ J.toLinearMap)from vr _ h4,
  LinearMap.det_smul,Complex.finrank_real_complex,vS,vS]
 field_simp
omit h in
lemma al.ns (h:al W ε ρ κ V O c D φ Ψ S) (x0:aj S) (w:W) (x:aj S)
  {F m:C₂→ℂ} (hF:ContDiffOn ℝ ∞ F complexBall) (hm:DifferentiableAt ℝ m x.1)
  (hm0:m x.1≠0) (hFe:∀y:aj S,F (ρ w y.1)=m y.1*F y.1) (h0:F x.1=0):
  ∃ϱ:ℝ,0<ϱ ∧
   h.bT x0 F (h.aF w x)=ϱ*(((ε w:ℤˣ):ℤ):ℝ)*h.bT x0 F x:=by
 obtain⟨⟨w0,k⟩,hk:x.1∈h.N w0 k⟩:=h.cC x.2.1
 obtain⟨J,hJ,hd,-⟩:=iB (ε w)
 have hk':(h.aF w x).1∈h.N (w0*w⁻¹) k:=(h.two w hk).1
 have h1:ContDiffOn ℝ ∞ (fun _:C₂=>(0:C₂)) complexBall:=vu
 obtain⟨-,-,-,ϱ1,oA,e1⟩:=h.eC x0 hk h1 h1 hF
 obtain⟨-,-,-,ϱ2,oD,e2⟩:=h.eC x0 (x:=h.aF w x) hk' h1 h1 hF
 have hb:=ci.mem_nhds x.2.1
 have h4:=h.tr hk x.2.2 hJ (K:=fun y=>ContinuousLinearMap.mul ℝ ℂ (m y)) (g:=F)
  ((ContinuousLinearMap.mul ℝ ℂ).differentiableAt.comp _ hm)
  ((
   hF.contDiffAt hb).differentiableAt bs) h0 (by
   filter_upwards [hb]with y hy hS using hFe ⟨y,hy,hS⟩)
 obtain⟨ϱ,hϱ,e3⟩:=iR (A:=fderiv ℝ (fun s=>F (h.Q (w0*w⁻¹) k s))
  (h.C (w0*w⁻¹) k (ρ w x.1))) (B:=(fderiv ℝ (fun s=>F (h.Q w0 k s)) (h.C w0 k x.1)).comp J)
  hm0 wl fun t=>by rw[h4,wO];rfl
 refine⟨ϱ2*ϱ/ϱ1,by positivity,?_⟩
 rw[e2,e1]
 erw[e3,vS,hd]
 field_simp
end
universe u v
lemma convex_ball:Convex ℝ complexBall:=by
 intro x hx y hy a b ha hb hab
 have h:=fun i=>((convexOn_norm (E:=ℂ) convex_univ).pow (fun _ _=>norm_nonneg _) 2).2
  (mem_univ (x i)) (mem_univ (y i)) ha hb hab
 simp only[complexBall,mem_setOf_eq,Fin.sum_univ_two,Pi.pow_apply,yk,Pi.add_apply,
  Pi.smul_apply]at *
 have h0:=h 0
 have h1:=h 1
 rcases ha.eq_or_lt with rfl | ha<;>nlinarith
lemma nP {X Γ:Type} [Group Γ] {a:Γ→X→X} (vb:∀x,a 1 x=x)
   (q9:∀γ δ x,a (γ*δ) x=a γ (a δ x)) {zero:X→Prop} {A:Set X} (hA:A.Finite)
   (h1:∀x∈A,zero x) (h2:∀x,zero x→∃γ,a γ x∈A):∃Z,ec a zero Z:=by
 classical
 obtain⟨Z,hZA,hZ⟩:=exists_minimal_le_of_wellFoundedLT
   (fun Z:Finset X=>∀x,zero x→∃γ,a γ x∈Z) hA.toFinset (by simpa using h2)
 refine⟨Z,fun x hx=>h1 x (by simpa using hZA hx),hZ.prop,fun x hx γ hγ=>by_contra
   fun hn=>Finset.notMem_erase x Z (hZ.le_of_le (fun y hy=>?_) (Z.erase_subset x) hx)⟩
 obtain⟨δ,cD⟩:=hZ.prop y hy
 by_cases e:a δ y=x
 · exact⟨γ*δ,Finset.mem_erase.2 (by rw[q9,e];exact⟨hn,hγ⟩)⟩
 · exact⟨δ,Finset.mem_erase.2 ⟨e,cD⟩⟩
structure ix (E:Type) {X:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
  [ChartedSpace E X] (U:Set X) {Γ:Type} (a:Γ→X→X) {Q:Type*} [TopologicalSpace Q]
  [ChartedSpace E Q] (π:X→Q):Prop where
 cN:IsCoveringMap fun x:U=>π x
 bG:∀x∈U,ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω π x
 inv:∀x∈U,∃s:OpenPartialHomeomorph Q X,x∈s.target∧s.target⊆U ∧
  (∀y∈s.target,s.symm y=π y)∧∀q∈s.source,ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω s q
 ch:∀q,∃x∈U,π x=q∧(∀ᶠ y in nhds x,chartAt E q (π y)=chartAt E x y) ∧
  ∀ᶠ t in nhds (chartAt E x x),(chartAt E q).symm t=π ((chartAt E x).symm t)
 eq_iff:∀x∈U,∀y∈U,π x=π y↔∃γ,a γ x=y
lemma nO {E X:Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
   [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
   [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ω X] {U:Set X} (hU:IsOpen U) (hc:IsConnected U)
   {Γ:Type} [Group Γ] {a:Γ→X→X} (maps:∀γ,∀x∈U,a γ x∈U)
   (one:∀x∈U,a 1 x=x) (mul:∀γ δ,∀x∈U,a (γ*δ) x=a γ (a δ x))
   (bG:∀γ,ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ω (a γ) U) (free:∀γ,∀x∈U,a γ x=x→γ=1)
   (proper:∀K⊆U,IsCompact K→{γ | (a γ '' K∩K).Nonempty}.Finite):
   ∃(Q:Type u) (_:TopologicalSpace Q) (_:ChartedSpace E Q) (π:X→Q),
     T2Space Q∧SecondCountableTopology Q∧ConnectedSpace Q∧IsManifold 𝓘(ℂ,E) ω Q ∧
       ix E U a π:=by
 obtain⟨Q,tQ,π,k1,k2,k3,surj,cN,heq⟩:∃(Q:Type u) (_:TopologicalSpace Q)
     (π:X→Q),T2Space Q∧SecondCountableTopology Q∧ConnectedSpace Q ∧
     (∀q,∃x∈U,π x=q)∧IsCoveringMap (fun x:U=>π x) ∧
     ∀x∈U,∀y∈U,π x=π y↔∃γ,a γ x=y:=by
   letI:MulAction Γ U:=
     {
       smul:=fun γ z=>⟨a γ z.1,maps γ z.1 z.2⟩
       one_smul:=fun z=>vA (one z.1 z.2)
       mul_smul:=fun γ δ z=>vA (mul γ δ z.1 z.2) }
   haveI:ContinuousConstSMul Γ U:=⟨fun γ=>Continuous.subtype_mk
     (wb.1 (bG γ).continuousOn) _⟩
   haveI:IsCancelSMul Γ U:=isCancelSMul_iff_eq_one_of_smul_eq.2
     fun γ z hz=>free γ z.1 z.2 (vr Subtype.val hz)
   haveI:ProperSpace E:=FiniteDimensional.proper ℂ E
   haveI:LocallyCompactSpace X:=ChartedSpace.locallyCompactSpace E X
   haveI:=hU.locallyCompactSpace
   haveI:=isConnected_iff_connectedSpace.1 hc
   haveI:ProperlyDiscontinuousSMul Γ U:=⟨fun{K L} hK hL=>by
     refine(proper _ ?_ ((hK.union hL).image xc)).subset ?_
     · rintro _ ⟨x,_,rfl⟩
       exact x.2
     · rintro γ ⟨y,⟨x,hx,hxy⟩,hy⟩
       exact⟨y.1,⟨x.1,⟨x,Or.inl hx,rfl⟩,vr Subtype.val hxy⟩,⟨y,Or.inr hy,rfl⟩⟩⟩
   have hq:IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ U)) Γ:=
     isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
   have:=ContinuousConstSMul.secondCountableTopology (Γ:=Γ) (T:=U)
   have hc':=hq.isCoveringMap.homeomorph_comp Homeomorph.ulift.{u}.symm
   have hs:=Homeomorph.ulift.{u}.symm.surjective.comp hq.surjective
   obtain⟨z0,hz0⟩:=hc.nonempty
   let g:U→ULift.{u} (Quotient (MulAction.orbitRel Γ U)):=fun z=>⟨Quotient.mk _ z⟩
   have hπ:∀z:U,_=g z:=
     fun z=>x3.extend_apply g (fun _=>g ⟨z0,hz0⟩) z
   refine⟨_,inferInstance,_,inferInstance,Homeomorph.ulift.secondCountableTopology,
     hs.connectedSpace hc'.continuous,fun q=>?_,(by rw[funext hπ];exact hc'),fun x hx y hy=>
       (Eq.congr (hπ ⟨x,hx⟩) (hπ ⟨y,hy⟩)).trans (ULift.up_injective.eq_iff.trans
        (eq_comm.trans (hq.apply_eq_iff_mem_orbit.trans
         ⟨fun⟨γ,h⟩=>⟨γ,vr Subtype.val h⟩,fun⟨γ,h⟩=>⟨γ,vA h⟩⟩)))⟩
   obtain⟨x,hx⟩:=hs q
   exact⟨x.1,x.2,(hπ x).trans hx⟩
 have sec:∀x∈U,∃s:OpenPartialHomeomorph Q X,x∈s.target∧s.target⊆U ∧
     ∀y∈s.target,s.symm y=π y:=by
   intro x hx
   have:Nonempty U:=⟨⟨x,hx⟩⟩
   obtain⟨e,he,hfe⟩:=cN.isLocalHomeomorph ⟨x,hx⟩
   let ι:=hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
   have hι:∀z:U,ι.symm z.1=z:=fun z=>ι.left_inv (by simp[ι])
   have hT:ι.target=U:=by simp[ι]
   refine⟨e.symm.trans ι,?_,fun y hy=>hT▸hy.1,fun y hy=>?_⟩
   · rw[OpenPartialHomeomorph.trans_target]
     exact⟨hT.symm▸hx,by rw[mem_preimage,hι ⟨x,hx⟩];exact he⟩
   · exact(wd hfe _).symm.trans (vr (fun z:U=>π z) (hι ⟨y,hT▸hy.1⟩))
 have ha:∀γ,∀x∈U,ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω (a γ) x:=
   fun γ x hx=>(bG γ).contMDiffAt (hU.mem_nhds hx)
 have ey:∀s:OpenPartialHomeomorph Q X,s.target⊆U→(∀y∈s.target,s.symm y=π y) →
     ∀x∈U,π x∈s.source→∃γ,∀ᶠ y in nhds x,s (π y)=a γ y:=by
   intro s h1 h2 x hx hs
   have h3:=s.map_source hs
   obtain⟨γ,hγ⟩:=(heq x hx _ (h1 h3)).1 (by rw[←h2 _ h3,s.left_inv hs])
   refine⟨γ,?_⟩
   filter_upwards [hU.mem_nhds hx,(ha γ x hx).continuousAt.preimage_mem_nhds
     (s.open_target.mem_nhds (by rw[hγ];exact h3))]with y hy hy'
   rw[(heq y hy _ (maps γ y hy)).2 ⟨γ,rfl⟩,←h2 _ hy',s.right_inv hy']
 choose r hrU hr using surj
 choose S h1 h2 h3 using fun q=>sec (r q) (hrU q)
 have mS:∀q,q∈(S q).source:=fun q=>by
   simpa only[h3 q _ (h1 q),hr]using(S q).map_target (h1 q)
 have eS:∀q,S q q=r q:=fun q=>by
   simpa only[h3 q _ (h1 q),hr]using(S q).right_inv (h1 q)
 letI cs:ChartedSpace E Q:=
   {
     atlas:=range fun q=>(S q).trans (chartAt E (r q))
     chartAt:=fun q=>(S q).trans (chartAt E (r q))
     mem_chart_source:=fun q=>by
       rw[OpenPartialHomeomorph.trans_source]
       exact⟨mS q,by rw[mem_preimage,eS];exact mem_chart_source E _⟩
     chart_mem_atlas:=fun q=>⟨q,rfl⟩ }
 have man:IsManifold 𝓘(ℂ,E) ω Q:=by
   refine xF _ _ _ ?_
   rintro _ _ ⟨q,rfl⟩ ⟨q',rfl⟩ t ht
   obtain⟨⟨g1,g2⟩,g3,g4⟩:=ht.1
   have g2:(chartAt E (r q)).symm t∈(S q).target:=g2
   have g3:(S q).symm ((chartAt E (r q)).symm t)∈(S q').source:=g3
   have g4:S q' ((S q).symm ((chartAt E (r q)).symm t))∈(chartAt E (r q')).source:=g4
   rw[h3 q _ g2]at g3 g4
   have g0:=h2 q g2
   obtain⟨γ,hγ⟩:=ey (S q') (h2 q') (h3 q') _ g0 g3
   have g5:ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω (chartAt E (r q)).symm t:=
     xd.contMDiffAt ((chartAt E (r q)).open_target.mem_nhds g1)
   have g6:ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω (chartAt E (r q')) (a γ ((chartAt E (r q)).symm t)):=
     xh.contMDiffAt ((chartAt E (r q')).open_source.mem_nhds
       (by rw[←hγ.self_of_nhds];exact g4))
   refine((vK.1 (g6.comp t ((ha γ _ g0).comp t
     g5))).congr_of_eventuallyEq ?_).contDiffWithinAt
   filter_upwards [g5.continuousAt.eventually hγ,g5.continuousAt.preimage_mem_nhds
     ((S q).open_target.mem_nhds g2)]with v h7 h8
   exact vr (chartAt E (r q')) ((vr (S q') (h3 q _ h8)).trans h7)
 have sm:∀q,ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω (S q) q:=fun q=>by
   have g1:ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω (chartAt E (r q)).symm (chartAt E q q):=
     xd.contMDiffAt ((chartAt E (r q)).open_target.mem_nhds (by
       change chartAt E (r q) (S q q)∈_
       rw[eS]
       exact mem_chart_target E _))
   refine(g1.comp q (xh.contMDiffAt
     (x5 E q))).congr_of_eventuallyEq ?_
   filter_upwards [x5 E q]with y hy
     using((chartAt E (r q)).left_inv hy.2).symm
 refine⟨Q,tQ,cs,π,k1,k2,k3,man,cN,fun x hx=>?_,fun x hx=>?_,
   fun q=>⟨r q,hrU q,hr q,?_,?_⟩,heq⟩
 · obtain⟨γ,hγ⟩:=ey (S (π x)) (h2 _) (h3 _) x hx (mS _)
   have g1:ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω (chartAt E (r (π x))) (a γ x):=by
     rw[←hγ.self_of_nhds,eS]
     exact xh.contMDiffAt (x5 E _)
   exact contMDiffAt_iff_target.2 ⟨(wb.2
     cN.continuous).continuousAt (hU.mem_nhds hx),(g1.comp x (ha γ x hx)).congr_of_eventuallyEq
       (hγ.mono fun y hy=>vr (chartAt E (r (π x))) hy)⟩
 · obtain⟨s,s1,s2,s3⟩:=sec x hx
   refine⟨s,s1,s2,s3,fun q hq=>?_⟩
   obtain⟨γ,hγ⟩:=ey s s2 s3 (r q) (hrU q) (by rw[hr];exact hq)
   rw[←eS]at hγ
   refine(xp (g:=a γ) q (ha γ _ (by rw[eS];exact hrU q))
     (sm q)).congr_of_eventuallyEq ?_
   filter_upwards [(sm q).continuousAt.eventually hγ,(S q).open_source.mem_nhds (mS q)]
     with p g2 g3
   rwa[←h3 q _ ((S q).map_source g3),(S q).left_inv g3]at g2
 · filter_upwards [(S q).open_target.mem_nhds (h1 q)]with y hy
   have e:S q (π y)=y:=by rw[←h3 q y hy,(S q).right_inv hy]
   exact vr (chartAt E (r q)) e
 · filter_upwards [((chartAt E (r q)).continuousAt_symm (mem_chart_target E _)).preimage_mem_nhds
     ((
       S q).open_target.mem_nhds (by
       rw[(chartAt E (r q)).left_inv (mem_chart_source E _)]
       exact h1 q))]with t ht using h3 q _ ht
lemma real_of_complex {E F:Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {M N:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] {f:M→N} {x:M}
  (h:ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ω f x):ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x:=by
 rw[ya]at h ⊢
 exact⟨h.1,(h.2.restrict_scalars ℝ).of_le (le_top:(∞:WithTop ℕ∞)≤ω)⟩
lemma iQ {E X:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
  [ChartedSpace E X] {U:Set X} {Γ:Type} {a:Γ→X→X} {Q:Type*} [TopologicalSpace Q]
  [ChartedSpace E Q] {π:X→Q} (hq:ix E U a π) {E':Type} {M':Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
  {f:Q→M'} {g:X→M'} {x:X} (hx:x∈U) (hg:ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E') ∞ g x)
  (hfg:∀ᶠ y in nhds x,f (π y)=g y):ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E') ∞ f (π x):=by
 obtain⟨s,h1,-,h3,h4⟩:=hq.inv x hx
 have h5:s (π x)=x:=by rw[←h3 x h1,s.right_inv h1]
 have h6:π x∈s.source:=h3 x h1▸s.map_target h1
 have h7:=h4 _ h6
 rw[←h5]at hg hfg
 refine(hg.comp (π x) (real_of_complex h7)).congr_of_eventuallyEq ?_
 filter_upwards [h7.continuousAt.eventually hfg,s.open_source.mem_nhds h6]with q h8 h9
 rwa[←h3 _ (s.map_source h9),s.left_inv h9]at h8
lemma fv {𝕜 E F G:Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {k:E→G}
  {g:F→G} {f:E→F} {z:E} (h:∀ᶠ y in nhds z,k y=g (f y))
  (hg:DifferentiableAt 𝕜 g (f z)) (hf:DifferentiableAt 𝕜 f z):
  fderiv 𝕜 k z=(fderiv 𝕜 g (f z)).comp (fderiv 𝕜 f z):=
 (vw h).trans (wJ z hg hf)
lemma rM {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M:Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ω M]:IsManifold 𝓘(ℝ,E) ∞ M:=
 xF _ _ _ fun _ _ he he'=>((mem_groupoid_of_pregroupoid.1
  (HasGroupoid.compatible (G:=contDiffGroupoid ω 𝓘(ℂ,E)) he he')).1.restrict_scalars
   ℝ).of_le le_top
lemma tf {𝕜 E F:Type} [NontriviallyNormedField 𝕜] {n:WithTop ℕ∞} (hn:n≠0)
   [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {M:Type*}
   [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜,E) n M] {P:F→M} {z:F}
   (hP:ContMDiffAt 𝓘(𝕜,F) 𝓘(𝕜,E) n P z) {a:M} (ha:P z∈(chartAt E a).source):
   ContDiffAt 𝕜 n (fun y=>chartAt E a (P y)) z∧∀b,P z∈(chartAt E b).source →
    fderiv 𝕜 (fun y=>chartAt E b (P y)) z=(fderiv 𝕜 (fun t=>chartAt E b
     ((chartAt E a).symm t)) (chartAt E a (P z))).comp (fderiv 𝕜 (fun y=>chartAt E a (P y)) z):=by
 have h1:ContDiffAt 𝕜 n (fun y=>chartAt E a (P y)) z:=vK.1
   (xp (g:=chartAt E a) z (xh.contMDiffAt
    ((chartAt E a).open_source.mem_nhds ha)) hP)
 refine⟨h1,fun b hb=>fv ?_ (ContDiffAt.differentiableAt ?_ hn) (h1.differentiableAt hn)⟩
 · filter_upwards [hP.continuousAt.eventually ((chartAt E a).open_source.mem_nhds ha)]with y hy
   rw[(chartAt E a).left_inv hy]
 · have h2:ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) n (chartAt E b)
     ((chartAt E a).symm (chartAt E a (P z))):=by
    rw[(chartAt E a).left_inv ha]
    exact xh.contMDiffAt ((chartAt E b).open_source.mem_nhds hb)
   exact vK.1 (h2.comp _ (xd.contMDiffAt
    ((chartAt E a).open_target.mem_nhds ((chartAt E a).map_source ha))))
section
variable {E X:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
 [ChartedSpace E X] {Γ:Type} {a:Γ→X→X} {Q:Type*} [TopologicalSpace Q]
 [ChartedSpace E Q] {π:X→Q} (hq:ix E univ a π)
include hq
lemma nA {ι:Type*} {G:Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g:ι→X→G)
  {C:ι→ Set X} (hC:∀i,IsOpen (C i)) (hi:∀i γ,∀x∈C i,g i (a γ x)=g i x)
  (hg:∀i,∀x∈C i,ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ (g i) x):∃V:ι→Q→G,
   ∀i,∀x∈C i,V i (π x)=g i x∧ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ (V i) (π x):=by
 choose r _ hr _ using hq.ch
 have hV:∀i,∀x∈C i,g i (r (π x))=g i x:=fun i x hx=>by
  obtain⟨γ,hγ⟩:=(hq.eq_iff x trivial _ trivial).1 (hr (π x)).symm
  rw[←hγ,hi i γ x hx]
 exact⟨fun i q=>g i (r q),fun i x hx=>⟨hV i x hx,iQ hq trivial (hg i x hx)
  (xe ((hC i).mem_nhds hx) (hV i))⟩⟩
lemma idx {zero:X→Prop} {d:X→ℝ} {Zs:Set Q} {d':Q→ℝ} {Z:Finset X}
   (hz:∀x,zero x→∀γ,zero (a γ x)∧∃ϱ:ℝ,0<ϱ∧d (a γ x)=ϱ*d x)
   (hb:∀b,∃x,π x=b∧(b∈Zs↔zero x) ∧
     (zero x→∃ϱ:ℝ,0<ϱ∧d' b=ϱ*d x))
   (hZ:ec a zero Z) (hn:∀x∈Z,d x≠0):
   HasIndexSum Zs d' (∑ x∈Z,if 0<d x then 1 else -1):=by
 classical
 have key:∀x∈Z,π x∈Zs∧∃ϱ:ℝ,0<ϱ∧d' (π x)=ϱ*d x:=fun x hx=>by
   obtain⟨y,h1,h2,h3⟩:=hb (π x)
   obtain⟨γ,rfl⟩:=(hq.eq_iff x trivial y trivial).1 h1.symm
   obtain⟨h4,ϱ,h5,h6⟩:=hz x (hZ.1 x hx) γ
   obtain⟨ϱ',h7,h8⟩:=h3 h4
   exact⟨h2.2 h4,_,mul_pos h7 h5,by rw[h8,h6,v9]⟩
 refine⟨Z.image π,?_,?_,?_⟩
 · ext q
   simp only[Finset.coe_image,mem_image,Finset.mem_coe]
   refine⟨fun⟨x,hx,e⟩=>e▸(key x hx).1,fun h=>?_⟩
   obtain⟨y,rfl,h2,-⟩:=hb q
   obtain⟨γ,hγ⟩:=hZ.2.1 y (h2.1 h)
   exact⟨_,hγ,((hq.eq_iff y trivial _ trivial).2 ⟨γ,rfl⟩).symm⟩
 · intro q hq
   obtain⟨x,hx,rfl⟩:=Finset.mem_image.1 hq
   obtain⟨ϱ,h1,h2⟩:=(key x hx).2
   exact h2▸yL h1.ne' (hn x hx)
 · rw[Finset.sum_image fun x hx y hy hxy=>?_]
   · refine Finset.sum_congr rfl fun x hx=>?_
     obtain⟨ϱ,h1,h2⟩:=(key x hx).2
     simp only[h2,wB h1]
   · obtain⟨γ,rfl⟩:=(hq.eq_iff x trivial y trivial).1 hxy
     exact(hZ.2.2 x hx γ hy).symm
end
lemma fd {Γ:Type} {b:Γ→ C₂→ C₂} {S:C₂→ C₂} [ChartedSpace ℂ (aj S)]
   {a:Γ→ aj S→ aj S} (ha:∀γ x,(a γ x).1=b γ x.1) {Q:Type*} [TopologicalSpace Q]
   [ChartedSpace ℂ Q] {π:aj S→Q} (hB:ix ℂ univ a π)
   (vs:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,C₂) ∞ (fun x:aj S=>x.1))
   (mp:∀γ,∀z∈complexBall,b γ z∈complexBall)
   (dc:∀γ,∀z∈complexBall,DifferentiableAt ℂ (b γ) z) {M:Type*} [TopologicalSpace M]
   {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
   [IsManifold 𝓘(ℝ,E) ∞ M] (P:C₂→M)
   (hP:∀z∈complexBall,ContMDiffAt 𝓘(ℝ,C₂) 𝓘(ℝ,E) ∞ P z)
   (hb:∀γ,∀z∈complexBall,P (b γ z)=P z) (n:C₂→ C₂) (hn:ContDiffOn ℝ ∞ n complexBall)
   (he:∀γ,∀x:aj S,n (b γ x.1)=fderiv ℂ (b γ) x.1 (n x.1)):
   ∃V:M→Q→E,∀q,∀x:aj S,P x.1∈(chartAt E q).source →
    V q (π x)=fderiv ℝ (fun z=>chartAt E q (P z)) x.1 (n x.1) ∧
     ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ (V q) (π x):=by
 have nb:∀{z},z∈complexBall→ complexBall∈nhds z:=ci.mem_nhds
 refine nA hB (C:=fun q=>{x:aj S | P x.1∈(chartAt E q).source}) _ (fun q=>
   (chartAt E q).open_source.preimage (wK.2 fun x:aj S=>
    (hP _ x.2.1).continuousAt.comp (el S).continuous.continuousAt))
   (fun q γ x hx=>?_) fun q x hx=>?_
 · have g:=fv (𝕜:=ℝ) (k:=fun z=>chartAt E q (P z)) (g:=fun z=>chartAt E q (P z))
    (f:=b γ) (z:=x.1) (by filter_upwards [nb x.2.1]with y hy;rw[hb γ y hy])
    ((
     tf bs (hP _ (mp γ _ x.2.1)) (by
     rw[hb γ _ x.2.1];exact hx)).1.differentiableAt bs)
    ((dc γ _ x.2.1).restrictScalars ℝ)
   rw[ha,g,he,(dc γ _ x.2.1).fderiv_restrictScalars ℝ]
   rfl
 · exact ContMDiffAt.clm_apply ((vK.2 ((tf bs (hP _ x.2.1)
    hx).1.fderiv_right (m:=∞) xj)).comp x (vs x))
    ((vK.2 (hn.contDiffAt (nb x.2.1))).comp x (vs x))
section
variable {W:Type} [Group W] {ε:W →* ℤˣ} {ρ:W→ C₂→ C₂} {κ:Type} {V:κ→ Set C₂}
 {O:κ→ Set ℂ} {c D:κ→ C₂→ℂ} {φ:κ→ℂ→ C₂} {Ψ:κ→ℂ× ℂ→ C₂} {S:C₂→ C₂}
lemma rT (h:al W ε ρ κ V O c D φ Ψ S) (x0:aj S) (Γ:Subgroup W)
  [Γ.FiniteIndex] (hε:∀γ:Γ,ε γ.1=1)
  (bG:∀γ:Γ,ContDiffOn ℂ ω (ρ γ.1) complexBall)
  (free:∀γ:Γ,∀z∈complexBall,ρ γ.1 z=z→γ=1)
  (proper:∀K⊆complexBall,IsCompact K→{γ:Γ | (ρ γ.1 '' K∩K).Nonempty}.Finite)
  {K0:Set C₂} (hK:IsCompact K0) (hKs:K0⊆complexBall)
  (hcov:∀x:aj S,∃w,ρ w x.1∈K0) {u N:C₂→ C₂} {F:C₂→ℂ}
  (hu:ContDiffOn ℝ ∞ u complexBall) (hN:ContDiffOn ℝ ∞ N complexBall)
  (hF:ContDiffOn ℝ ∞ F complexBall)
  (p9:∀γ:Γ,∀x:aj S,u (ρ γ.1 x.1)=fderiv ℂ (ρ γ.1) x.1 (u x.1))
  (fM:∀γ:Γ,∀x:aj S,N (ρ γ.1 x.1)=fderiv ℂ (ρ γ.1) x.1 (N x.1))
  (jP:∀γ:Γ,∀x:aj S,
    F (ρ γ.1 x.1)= LinearMap.det (fderiv ℂ (ρ γ.1) x.1).toLinearMap*F x.1)
  (jW:∀x:aj S,fderiv ℝ S x.1 (N x.1)=0)
  {A:Set (aj S)} (hA:A.Finite) (hA_ne:A.Nonempty) (hA0:∀x∈A,h.bN x0 u x)
  (hA1:∀x,h.bN x0 u x→∃γ:Γ,h.aF γ.1 x∈A)
  (oh:∀x,h.bN x0 u x→h.dk x0 u x<0) {ZN ZF:Finset (aj S)}
  (hZN:ec (fun γ:Γ=>h.aF γ.1) (fun x:aj S=>N x.1=0) ZN)
  (hZF:ec (fun γ:Γ=>h.aF γ.1) (fun x:aj S=>F x.1=0) ZF)
  (q8:∀x∈ZN,h.cF x0 N x≠0) (q7:∀x∈ZF,h.bT x0 F x≠0)
  (hsN:(∑ x∈ZN,if 0<h.cF x0 N x then(1:ℤ)else -1)=0)
  (hsF:(∑ x∈ZF,if 0<h.bT x0 F x then(1:ℤ)else -1)=0):
  ¬(type_of% @OMA.S_arxiv_2308_04204.main.{u,v}):=by
 intro H
 letI:=h.dw x0
 haveI:=h.isManifold x0
 have vs:=h.qc x0
 have nb:∀{z},z∈complexBall→ complexBall∈nhds z:=ci.mem_nhds
 have sf:=(el S).continuous
 have one:∀x,h.aF ((1:Γ):W) x=x:=fun x=>vA (h.ρ_one _ x.2.1)
 have mul:∀(γ δ:Γ) x,h.aF ((γ*δ:Γ):W) x=h.aF γ.1 (h.aF δ.1 x):=
  fun γ δ x=>vA (h.ρ_mul _ _ _ x.2.1)
 obtain⟨Zu,hZu⟩:=nP (a:=fun γ:Γ=>h.aF γ.1) one mul hA hA0 hA1
 have cb:IsConnected complexBall:=convex_ball.isConnected ⟨0,by simp[complexBall]⟩
 have cu:=cb.image _ (h.pv x0).continuousOn
 rw[eq_univ_of_forall (s:=bu x0 '' complexBall)
  fun x=>⟨x.1,x.2.1,eg x0 x⟩]at cu
 obtain⟨Q,_,_,πB,_,_,_,_,hB⟩:=nO.{u} (E:=ℂ) isOpen_univ cu
  (a:=fun γ:Γ=>h.aF γ.1) (fun _ _ _=>trivial) (fun x _=>one x)
  (fun γ δ x _=>mul γ δ x) (fun γ=>(h.rb x0 γ.1 (hε γ)).contMDiffOn)
  (fun γ x _ hx=>free γ x.1 x.2.1 (vr Subtype.val hx)) (fun K _ hK=>
    (proper ((fun x=>x.1) '' K) (by rintro _ ⟨x,-,rfl⟩;exact x.2.1) (hK.image sf)).subset (by
      rintro γ ⟨_,⟨x,hx,rfl⟩,hy⟩
      exact⟨_,⟨x.1,⟨x,hx,rfl⟩,rfl⟩,⟨_,hy,rfl⟩⟩))
 obtain⟨L,_,_,πL,_,_,-,_,hL⟩:=nO.{v} (E:=C₂) ci cb
  (a:=fun γ:Γ=>ρ γ.1) (fun γ=>h.bl γ.1) h.ρ_one (fun γ δ=>h.ρ_mul γ.1 δ.1)
  (fun γ=>contMDiffOn_iff_contDiffOn.2 (bG γ)) free proper
 haveI:IsManifold 𝓘(ℝ,ℂ) ∞ Q:=rM
 haveI:IsManifold 𝓘(ℝ,C₂) ∞ L:=rM
 have bB:∀(γ:Γ) x,πB (h.aF γ.1 x)=πB x:=
  fun γ x=>((hB.eq_iff x trivial _ trivial).2 ⟨γ,rfl⟩).symm
 have bL:∀γ:Γ,∀z∈complexBall,πL (ρ γ.1 z)=πL z:=
  fun γ z hz=>((hL.eq_iff z hz _ (h.bl _ _ hz)).2 ⟨γ,rfl⟩).symm
 choose rB _ hrB cB cB' using hB.ch
 choose rL mL hrL cL _ using hL.ch
 obtain⟨p,hp⟩:∃p:L→Q,∀z∈complexBall,p (πL z)=πB (bu x0 z):=
  ⟨fun l=>πB (bu x0 (rL l)),fun z hz=>by
    obtain⟨γ,hγ⟩:=(hL.eq_iff z hz _ (mL _)).1 (hrL (πL z)).symm
    beta_reduce
    rw[←hγ,h.jz x0 _ hz,bB]⟩
 obtain⟨s,hs⟩:∃s:Q→ L,∀x,s (πB x)=πL x.1:=⟨fun b=>πL (rB b).1,fun x=>by
  obtain⟨γ,hγ⟩:=(hB.eq_iff x trivial _ trivial).1 (hrB (πB x)).symm
  beta_reduce
  rw[←hγ]
  exact bL γ _ x.2.1⟩
 have sB:∀x,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ πB x:=fun x=>real_of_complex (hB.bG x trivial)
 have sL:∀z∈complexBall,ContMDiffAt 𝓘(ℝ,C₂) 𝓘(ℝ,C₂) ∞ πL z:=
  fun z hz=>real_of_complex (hL.bG z hz)
 have sP:∀z∈complexBall,ContMDiffAt 𝓘(ℝ,C₂) 𝓘(ℝ,ℂ) ∞ (bu x0) z:=
  fun z hz=>(h.pv x0).contMDiffAt (nb hz)
 have sBP:∀z∈complexBall,ContMDiffAt 𝓘(ℝ,C₂) 𝓘(ℝ,ℂ) ∞ (fun z=>πB (bu x0 z)) z:=
  fun z hz=>(sB _).comp z (sP z hz)
 have sp:∀l,ContMDiffAt 𝓘(ℝ,C₂) 𝓘(ℝ,ℂ) ∞ p l:=fun l=>by
  have:=iQ hL (mL l) (f:=p) (sBP _ (mL l)) (by
    filter_upwards [nb (mL l)]with z hz using hp z hz)
  rwa[hrL l]at this
 have ss:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,C₂) ∞ s:=fun b=>by
  have:=iQ hB (x:=rB b) trivial (f:=s) (g:=fun x:aj S=>πL x.1)
    ((sL _ (rB b).2.1).comp _ (vs _)) (.of_forall hs)
  rwa[hrB b]at this
 haveI:CompactSpace Q:=⟨by
  rw[←eq_univ_of_forall (s:=⋃ q:W ⧸ Γ,
    (fun z=>πB (bu x0 (ρ (Quotient.out q)⁻¹ z))) '' K0) fun b=>?_]
  · exact isCompact_iUnion fun q=>hK.image_of_continuousOn fun z hz=>
      ((
       (sBP _ (h.bl _ _ (hKs hz))).continuousAt.comp ((h.bV
       _).continuousOn.continuousAt (nb (hKs hz)))).continuousWithinAt)
  · obtain⟨w,hw⟩:=hcov (rB b)
    refine mem_iUnion.2 ⟨(w:W ⧸ Γ),_,hw,?_⟩
    have h1:=xV.1 (Quotient.out_eq (w:W ⧸ Γ))
    change πB (bu x0 (ρ _ (ρ w (rB b).1)))=b
    rw[←h.ρ_mul _ _ _ (rB b).2.1]
    exact(vr πB (eg x0 (h.aF _ (rB b)))).trans ((bB ⟨_,h1⟩ _).trans (hrB b))⟩
 have fx:∀γ:Γ,∀z∈complexBall,DifferentiableAt ℂ (ρ γ.1) z:=
  fun γ z hz=>((bG γ).contDiffAt (nb hz)).differentiableAt eA
 have dR:∀γ:Γ,∀z∈complexBall,
    fderiv ℝ (ρ γ.1) z=(fderiv ℂ (ρ γ.1) z).restrictScalars ℝ:=
  fun γ z hz=>(fx γ z hz).fderiv_restrictScalars ℝ
 have m0:∀γ:Γ,∀z∈complexBall,LinearMap.det (fderiv ℂ (ρ γ.1) z).toLinearMap≠0:=
  fun γ z hz h0=>by
    have h1:=fv (𝕜:=ℂ) (k:=id) (g:=ρ (γ⁻¹:Γ).1) (f:=ρ γ.1) (z:=z) (by
      filter_upwards [nb hz]with y hy using(h.inv_left γ.1 hy).symm)
      (fx γ⁻¹ _ (h.bl _ _ hz)) (fx γ z hz)
    have h2:=vr (fun A:C₂ →L[ℂ] C₂=>LinearMap.det A.toLinearMap) h1
    rw[fderiv_id]at h2
    erw[LinearMap.det_id,vS,h0,xH]at h2
    exact wl h2
 have m1:∀γ:Γ,∀z∈complexBall,0<LinearMap.det (fderiv ℝ (ρ γ.1) z).toLinearMap:=
  fun γ z hz=>by
    rw[dR γ z hz]
    change 0<LinearMap.det ((fderiv ℂ (ρ γ.1) z).toLinearMap.restrictScalars ℝ)
    rw[yf,xw]
    exact wk.2 (m0 γ z hz)
 have dt:∀A:C₂ →L[ℂ] C₂,LinearMap.det A.toLinearMap=A (Pi.single 0 1) 0 *
    A (Pi.single 1 1) 1-A (Pi.single 1 1) 0*A (Pi.single 0 1) 1:=fun A=>by
  rw[←wA,w7]
  rfl
 have sD:∀{f:C₂→ C₂} {z},ContDiffAt ℂ ω f z →
    ContDiffAt ℝ ∞ (fun y=>LinearMap.det (fderiv ℂ f y).toLinearMap) z:=fun{f z} hf=>by
  have h1:ContDiffAt ℂ ω (fderiv ℂ f) z:=hf.fderiv_right le_top
  have h2:∀v i,ContDiffAt ℂ ω (fun y=>fderiv ℂ f y v i) z:=
    fun v i=>contDiffAt_pi.1 (h1.clm_apply xq) i
  simp only[dt]
  exact((((h2 _ _).mul (h2 _ _)).sub ((h2 _ _).mul (h2 _ _))).restrict_scalars ℝ).of_le le_top
 have cx:∀x:aj S,∃w k,x.1∈h.N w k∧(∀y:aj S,chartAt ℂ x y=h.C w k y.1) ∧
    (∀t∈h.T w k,((chartAt ℂ x).symm t).1=h.Q w k t)∧∀u N F,
    (h.bN x0 u x↔fderiv ℝ (h.C w k) x.1 (u x.1)=0) ∧
    h.dk x0 u x= LinearMap.det (fderiv ℝ (fun t=>fderiv ℝ (h.C w k) (h.Q w k t)
      (u (h.Q w k t))) (h.C w k x.1)).toLinearMap ∧
    h.cF x0 N x=(bq ![fderiv ℝ (h.Q w k) (h.C w k x.1) 1,
      fderiv ℝ (h.Q w k) (h.C w k x.1) I,fderiv ℝ (fun t=>N (h.Q w k t))
       (h.C w k x.1) 1,fderiv ℝ (fun t=>N (h.Q w k t)) (h.C w k x.1) I]).det ∧
    h.bT x0 F x =
      LinearMap.det (fderiv ℝ (fun t=>F (h.Q w k t)) (h.C w k x.1)).toLinearMap:=fun x=>
  ⟨_,_,(h.cC x.2.1).choose_spec,fun _=>rfl,fun _ ht=>h.eG x0 ht,
    fun _ _ _=>⟨Iff.rfl,rfl,rfl,rfl⟩⟩
 have cl:∀z∈complexBall,∃γ:Γ,∀ᶠ y in nhds z,chartAt C₂ (πL z) (πL y)=ρ γ.1 y:=
  fun z hz=>by
    obtain⟨γ,hγ⟩:=(hL.eq_iff z hz _ (mL _)).1 (hrL (πL z)).symm
    have h0:=cL (πL z)
    rw[←hγ]at h0
    refine⟨γ,?_⟩
    filter_upwards [(fx γ z hz).continuousAt.eventually h0,nb hz]with y h1 h2
    rw[←bL γ y h2]
    exact h1
 have cp:Continuous p:=wK.2 fun l=>(sp l).continuousAt
 have db:SmoothDiscBundle p:=fun b=>by
  obtain⟨U,hU,hxU,E,Θ,h1,h2⟩:=h.uD x0 (rB b)
  obtain⟨t,t1,-,t3,t4⟩:=hB.inv (rB b) trivial
  have oB:IsOpen (t.source∩t ⁻¹' U):=t.isOpen_inter_preimage hU
  generalize hBB:t.source∩t ⁻¹' U=B at oB
  have b1:∀q∈B,q∈t.source∧t q∈U:=fun q hq=>by rwa[←hBB]at hq
  have t5:∀q∈t.source,πB (t q)=q:=fun q hq=>by
    rw[←t3 _ (t.map_source hq),t.left_inv hq]
  have t6:∀x∈t.target,t (πB x)=x∧πB x∈t.source:=fun x hx=>
    ⟨by rw[←t3 x hx,t.right_inv hx],t3 x hx▸t.map_target hx⟩
  have lift:∀l,∃z,p l∈B→z∈complexBall∧πL z=l∧bu x0 z=t (p l):=fun l=>by
    by_cases hl:p l∈B
    · obtain⟨γ,hγ⟩:=(hB.eq_iff (bu x0 (rL l)) trivial (t (p l)) trivial).1
       (by rw[t5 _ (b1 _ hl).1,←hp _ (mL l),hrL])
      exact⟨ρ γ.1 (rL l),fun _=>⟨h.bl _ _ (mL l),(bL γ _ (mL l)).trans (hrL l),
       (h.jz x0 _ (mL l)).trans hγ⟩⟩
    · exact⟨0,fun h=>(hl h).elim⟩
  choose lam fR using lift
  have uq:∀z∈complexBall,p (πL z)∈B→bu x0 z∈t.target→lam (πL z)=z:=
    fun z hz hB' ht=>by
      obtain⟨g1,g2,g3⟩:=fR _ hB'
      obtain⟨γ,hγ⟩:=(hL.eq_iff z hz _ g1).1 g2.symm
      rw[hp z hz,(t6 _ ht).1,←hγ,h.jz x0 _ hz]at g3
      rw[←hγ,free γ _ (bu x0 z).2.1 (vr Subtype.val g3)]
      exact h.ρ_one z hz
  have hE:=fun l hl=>h1 _ (fR l hl).1 (by rw[(fR l hl).2.2];exact(b1 _ hl).2)
  have sG:∀l,p l∈B→ ContMDiffAt 𝓘(ℝ,C₂) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun l=>(p l,E (lam l))) l:=fun l hl=>by
    obtain⟨g1,g2,g3⟩:=fR l hl
    have:=iQ hL g1 (f:=fun l=>E (lam l)) (g:=E)
      (vK.2 (hE l hl).1) (by
       filter_upwards [nb g1,(sP _ g1).continuousAt.preimage_mem_nhds (t.open_target.mem_nhds
        (by rw[g3];exact t.map_source (b1 _ hl).1)),(sL _ g1).continuousAt.preimage_mem_nhds
         ((oB.preimage cp).mem_nhds (by rw[mem_preimage,g2];exact hl))]with y h3 h4 h5
       rw[uq y h3 h5 h4])
    rw[g2]at this
    exact(sp l).prodMk this
  have hF:=fun v (hv:v∈B×ˢ Metric.ball (0:ℂ) 1)=>h2 _ (b1 _ hv.1).2 _ hv.2
  have sF:∀v∈B×ˢ Metric.ball (0:ℂ) 1,ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,C₂) ∞
      (fun v:Q× ℂ=>πL (Θ (t v.1,v.2))) v:=fun v hv=>
    xp (g:=πL) v (sL _ (hF v hv).2.1) (xp (g:=Θ)
      (f:=fun v:Q× ℂ=>(t v.1,v.2)) v (hF v hv).1 (((real_of_complex
       (t4 _ (b1 _ hv.1).1)).comp v contMDiffAt_fst).prodMk contMDiffAt_snd))
  have g5:∀v∈B×ˢ Metric.ball (0:ℂ) 1,p (πL (Θ (t v.1,v.2)))=v.1:=fun v hv=>by
    rw[hp _ (hF v hv).2.1,(hF v hv).2.2.1,t5 _ (b1 _ hv.1).1]
  refine⟨B,oB,?_,
    {
      toFun:=fun l=>(p l,E (lam l))
      invFun:=fun v=>πL (Θ (t v.1,v.2))
      source:=p ⁻¹' B
      target:=B×ˢ Metric.ball (0:ℂ) 1
      map_source':=fun l hl=>⟨hl,(hE l hl).2.1⟩
      map_target':=fun v hv=>by rw[mem_preimage,g5 v hv];exact hv.1
      left_inv':=fun l hl=>by
       have g4:=(hE l hl).2.2
       rw[(fR l hl).2.2]at g4
       exact(vr πL g4).trans (fR l hl).2.1
      right_inv':=fun v hv=>Prod.ext (g5 v hv) (by
       change E (lam (πL _))=v.2
       rw[uq _ (hF v hv).2.1 (by rw[g5 v hv];exact hv.1)
        (by rw[(hF v hv).2.2.1];exact t.map_source (b1 _ hv.1).1),(hF v hv).2.2.2])
      open_source:=oB.preimage cp
      open_target:=oB.prod Metric.isOpen_ball
      continuousOn_toFun:=fun l hl=>(sG l hl).continuousAt.continuousWithinAt
      continuousOn_invFun:=fun v hv=>(sF v hv).continuousAt.continuousWithinAt },
    rfl,rfl,fun _ _=>rfl,fun l hl=>(sG l hl).contMDiffWithinAt,
    fun v hv=>(sF v hv).contMDiffWithinAt⟩
  have:=t6 _ t1
  rw[hrB]at this
  rw[←hBB]
  exact⟨this.2,by rw[mem_preimage,this.1];exact hxU⟩
 have c0:∀b,chartAt ℂ b b=chartAt ℂ (rB b) (rB b):=fun b=>by
  have:=(cB b).self_of_nhds
  rwa[hrB]at this
 have ev:∀b {A:Q→ aj S→Prop},(∀ᶠ y in nhds (rB b),A (πB y) y) →
    ∀ᶠ t in nhds (chartAt ℂ (rB b) (rB b)),A ((chartAt ℂ b).symm t)
      ((chartAt ℂ (rB b)).symm t):=fun b A hA=>by
  have g:=(chartAt ℂ (rB b)).continuousAt_symm (mem_chart_target ℂ _)
  rw[ContinuousAt,(chartAt ℂ (rB b)).left_inv (mem_chart_source ℂ _)]at g
  filter_upwards [cB' b,g.eventually hA]with t h1 h2
  rw[h1]
  exact h2
 have EC:EulerCharacteristic (S:=Q) (∑ x∈Zu,if 0<h.dk x0 u x then 1 else -1):=by
  obtain⟨V,hV⟩:=fd (b:=fun γ:Γ=>ρ γ.1) (fun _ _=>rfl) hB vs
    (fun γ=>h.bl γ.1) fx (fun z=>πB (bu x0 z)) sBP (fun γ z hz=>by
    rw[h.jz x0 _ hz,bB]) u hu p9
  simp only[eg]at hV
  refine⟨V,fun q b hb=>?_,fun q q' b hq hq'=>?_,idx hB (d:=h.dk x0 u)
    (fun x hx γ=>h.pS x0 γ.1 x hu wl (fun y=>by
      rw[p9,dR γ _ y.2.1,one_smul];rfl) hx) (fun b=>?_) hZu
       fun x hx=>(oh x (hZu.1 x hx)).ne⟩
  · rw[←hrB b]at hb ⊢
    exact(hV q _ hb).2.contMDiffWithinAt
  · rw[←hrB b]at hq hq' ⊢
    have:=(tf bs (sBP _ (rB b).2.1) (by rw[eg];exact hq)).2 q'
      (by rw[eg];exact hq')
    rw[eg]at this
    rw[(hV q _ hq).1,(hV q' _ hq').1,this]
    rfl
  · obtain⟨w,k,hk,e1,e2,e3⟩:=cx (rB b)
    have E1:∀ᶠ y in nhds (rB b),V b (πB y)=fderiv ℝ (h.C w k) y.1 (u y.1):=by
      filter_upwards [(sB _).continuousAt.preimage_mem_nhds ((chartAt ℂ b).open_source.mem_nhds
       (by rw[hrB];exact mem_chart_source ℂ b)),(cB b).eventually_nhds,
       sf.continuousAt.preimage_mem_nhds (h.cq.mem_nhds hk)]with y g1 g2 g3
      rw[(hV b y g1).1]
      congr 1
      apply vw
      have g4:=(sP _ y.2.1).continuousAt.tendsto
      rw[eg]at g4
      filter_upwards [g4.eventually g2,h.cq.mem_nhds g3]with z g5 g6
      exact g5.trans ((e1 _).trans ((vr (h.C w k) (h.eh x0 g6.1)).trans (h.jN g6)))
    refine⟨rB b,hrB b,?_,fun _=>⟨1,one_pos,?_⟩⟩
    · have:=E1.self_of_nhds
      rw[hrB]at this
      change V b b=0↔_
      rw[this]
      exact(e3 u u fun _=>0).1.symm
    · rw[wO,(e3 u u fun _=>0).2.1]
      have g:=ev b (A:=fun q y=>V b q=fderiv ℝ (h.C w k) y.1 (u y.1)) E1
      rw[c0,e1]at *
      congr 2
      apply vw
      filter_upwards [g,h.cQ.mem_nhds (h.a9 hk).1]with t g1 g2
      rw[g1,e2 t g2]
 have sb:∀b,s b=πL (rB b).1:=fun b=>by rw[←hs,hrB]
 have hm:∀(q:L) (x:aj S),πL x.1∈(chartAt C₂ q).source →
    ContMDiffAt 𝓘(ℂ,C₂) 𝓘(ℂ,C₂) ω (chartAt C₂ q).symm (chartAt C₂ q (πL x.1)):=fun q x hx=>
  xd.contMDiffAt ((chartAt C₂ q).open_target.mem_nhds
    ((chartAt C₂ q).map_source hx))
 have nL:∀(q:L) (x:aj S),πL x.1∈(chartAt C₂ q).source →
    ∀ᶠ y in nhds x,πL y.1∈(chartAt C₂ q).source:=fun q x hx=>
  ((
    sL _ x.2.1).continuousAt.comp sf.continuousAt).preimage_mem_nhds
    ((chartAt C₂ q).open_source.mem_nhds hx)
 have EN:EulerNumber p s (∑ x∈ZN,if 0<h.cF x0 N x then 1 else -1):=by
  obtain⟨V,hV⟩:=fd (b:=fun γ:Γ=>ρ γ.1) (fun _ _=>rfl) hB vs
    (fun γ=>h.bl γ.1) fx πL sL bL N hN fM
  refine⟨V,fun q b hb=>?_,fun q q' b hq hq'=>?_,fun q b hq=>?_,
    idx hB (d:=h.cF x0 N) (zero:=fun x=>N x.1=0) (fun x hx γ=>
      ⟨by
        change N (ρ γ.1 x.1)=0;rw[fM,hx,map_zero],
       h.o7 x0 γ.1 x hN wl (fun y=>by
        rw[fM,dR γ _ y.2.1,one_smul];rfl) hx (m1 γ _ x.2.1)⟩)
    (fun b=>?_) hZN q8⟩
  · rw[mem_preimage,sb]at hb
    have:=(hV q _ hb).2
    rw[hrB]at this
    exact this.contMDiffWithinAt
  · rw[sb]at hq hq' ⊢
    have g1:=(hV q _ hq).1
    have g2:=(hV q' _ hq').1
    rw[hrB]at g1 g2
    rw[g1,g2,(tf bs (sL _ (rB b).2.1) hq).2 q' hq',((tf eA (hm q _ hq) (a:=q')
      (by rw[(chartAt C₂ q).left_inv hq];exact hq')).1.differentiableAt
       eA).fderiv_restrictScalars ℝ]
    rfl
  · rw[sb]at hq ⊢
    have g1:=(hV q _ hq).1
    rw[hrB]at g1
    obtain⟨w,k,hk,e1,-⟩:=cx (rB b)
    have nx:=nb (rB b).2.1
    have g:=fv (𝕜:=ℝ) (k:=fun z=>chartAt ℂ b (πB (bu x0 z)))
      (g:=fun z=>chartAt ℂ b (p ((chartAt C₂ q).symm z))) (f:=fun y=>chartAt C₂ q (πL y))
      (z:=(rB b).1) (by
       filter_upwards [(sL _ (rB b).2.1).continuousAt.preimage_mem_nhds
        ((chartAt C₂ q).open_source.mem_nhds hq),nx]with y h1 h2
       rw[(chartAt C₂ q).left_inv h1,hp y h2])
      ((
       tf bs (P:=fun z=>p ((chartAt C₂ q).symm z)) (a:=b)
       ((
        sp _).comp _ (real_of_complex (hm q _ hq))) (by
        rw[(chartAt C₂ q).left_inv hq,hp _ (rB b).2.1,eg,hrB]
        exact mem_chart_source ℂ b)).1.differentiableAt bs)
      ((tf bs (sL _ (rB b).2.1) hq).1.differentiableAt bs)
    rw[g1]
    refine(wu g (N (rB b).1)).symm.trans ?_
    have g4:=(sP _ (rB b).2.1).continuousAt.tendsto
    rw[eg]at g4
    rw[fv (𝕜:=ℝ) (g:=h.C w k) (f:=S) (z:=(rB b).1) (by
      filter_upwards [g4.eventually (cB b),nx]with z g5 g6
      rw[g5,e1,h.eh x0 g6]) (by rw[(rB b).2.2];exact(h.dC hk).differentiableAt)
      ((h.fq.contDiffAt nx).differentiableAt bs)]
    change fderiv ℝ (h.C w k) _ (fderiv ℝ S _ (N _))=0
    rw[jW,map_zero]
  · obtain⟨w,k,hk,e1,e2,e3⟩:=cx (rB b)
    obtain⟨γ,hγ⟩:=cl _ (rB b).2.1
    have E1:∀ᶠ y in nhds (rB b),V (s b) (πB y)=N (ρ γ.1 y.1) ∧
       chartAt C₂ (s b) (s (πB y))=ρ γ.1 y.1:=by
      rw[sb]
      filter_upwards [nL _ _ (mem_chart_source C₂ _),sf.continuousAt.eventually
       hγ.eventually_nhds]with y h1 h2
      exact⟨by rw[(hV _ y h1).1,vw h2,fM,dR γ _ y.2.1];rfl,
       by rw[hs];exact h2.self_of_nhds⟩
    refine⟨rB b,hrB b,?_,fun h0=>⟨_,m1 γ _ (rB b).2.1,?_⟩⟩
    · change V (s b) b=0↔_
      have:=E1.self_of_nhds.1
      rw[hrB]at this
      rw[this,fM]
      exact(LinearMap.equivOfDetNeZero _ (m0 γ _ (rB b).2.1)).map_eq_zero_iff
    · have g:=ev b (A:=fun q y=>V (s b) q=N (ρ γ.1 y.1) ∧
       chartAt C₂ (s b) (s q)=ρ γ.1 y.1) E1
      have t0:=(h.a9 hk).1
      have q0:=(h.a9 hk).2.trans (rB b).2.2
      have hρ:ContDiffAt ℝ ∞ (ρ γ.1) (rB b).1:=(h.bV _).contDiffAt (nb (rB b).2.1)
      have dq:=(h.dQ t0).differentiableAt
      rw[e1]at g
      have d1:=fv (𝕜:=ℝ) (k:=fun z=>chartAt C₂ (s b) (s ((chartAt ℂ b).symm z)))
       (g:=ρ γ.1) (f:=h.Q w k) (z:=h.C w k (rB b).1) (by
        filter_upwards [g,h.cQ.mem_nhds t0]with t g1 g2
        rw[g1.2,e2 t g2]) (by rw[q0];exact hρ.differentiableAt bs) dq
      have d2:=jy (f:=fun z=>V (s b) ((chartAt ℂ b).symm z))
       (K:=fun t=>fderiv ℝ (ρ γ.1) (h.Q w k t)) (g:=fun t=>N (h.Q w k t))
       (p:=h.C w k (rB b).1) (vO (g:=fderiv ℝ (ρ γ.1)) _ (by
        rw[q0]
        exact(hρ.fderiv_right (m:=∞) xj).differentiableAt bs) dq)
       (vO (g:=N) _ (by
        rw[q0]
        exact(hN.contDiffAt (nb (rB b).2.1)).differentiableAt bs) dq).hasFDerivAt
       (by rw[q0];exact h0) (by
        filter_upwards [g,h.cQ.mem_nhds t0]with t g1 g2
        have hQ:=h.cY g2
        rw[g1.1,e2 t g2,dR γ _ hQ.1.1]
        exact fM γ ⟨_,hQ.1.1,hQ.2.1⟩)
      rw[q0]at d1 d2
      rw[(e3 N N fun _=>0).2.2.1]
      change(bq ![fderiv ℝ (fun z=>chartAt C₂ (s b) (s ((chartAt ℂ b).symm z)))
       (chartAt ℂ b b) 1,fderiv ℝ (fun z=>chartAt C₂ (s b) (s ((chartAt ℂ b).symm z)))
       (chartAt ℂ b b) I,fderiv ℝ (fun z=>V (s b) ((chartAt ℂ b).symm z))
       (chartAt ℂ b b) 1,fderiv ℝ (fun z=>V (s b) ((chartAt ℂ b).symm z))
       (chartAt ℂ b b) I]).det=_
      rw[c0,e1,d1,d2]
      have h5:=fun v=>kx (fderiv ℝ (ρ γ.1) (rB b).1) v fun _=>1
      simp only[Finset.prod_const_one,w6]at h5
      rw[←h5]
      congr 2
      funext j
      fin_cases j<;>exact(one_smul ℝ _).symm
 have DN:DeterminantChernNumber s (∑ x∈ZF,if 0<h.bT x0 F x then 1 else -1):=by
  have tL:=fun(q:L) (x:aj S) (hx:πL x.1∈(chartAt C₂ q).source)=>
    tf eA (hL.bG _ x.2.1) hx
  obtain⟨V,hV⟩:=nA hB (fun(q:L) (x:aj S)=>LinearMap.det
    (fderiv ℂ (fun y=>chartAt C₂ q (πL y)) x.1).toLinearMap*F x.1)
    (C:=fun q=>{x:aj S | πL x.1∈(chartAt C₂ q).source})
    (fun q=>yh.2 (nL q)) (fun q γ x hx=>by
      have hx':πL (h.aF γ.1 x).1∈(chartAt C₂ q).source:=by
       change πL (ρ γ.1 x.1)∈_
       rw[bL γ _ x.2.1]
       exact hx
      have g:=fv (𝕜:=ℂ) (k:=fun z=>chartAt C₂ q (πL z))
       (g:=fun z=>chartAt C₂ q (πL z)) (f:=ρ γ.1) (z:=x.1) (by
        filter_upwards [nb x.2.1]with y hy
        rw[bL γ y hy]) ((tL q _ hx').1.differentiableAt eA) (fx γ _ x.2.1)
      change LinearMap.det (fderiv ℂ _ (ρ γ.1 x.1)).toLinearMap*F (ρ γ.1 x.1)=_
      rw[g,jP,←v9]
      congr 1
      exact(vS _ _).symm) fun q x hx=>
    ((
      vK.2 ((sD (tL q x hx).1).mul (hF.contDiffAt (nb x.2.1)))).comp x
      (vs x))
  have hmF:∀γ:Γ,∀x:aj S,_:=fun γ x=>(sD ((bG γ).contDiffAt
    (nb x.2.1))).differentiableAt bs
  refine⟨V,fun q b hb=>?_,fun q q' b hq hq'=>?_,
    idx hB (d:=h.bT x0 F) (zero:=fun x=>F x.1=0) (fun x hx γ=>
      ⟨by change F (ρ γ.1 x.1)=0;rw[jP,hx,xH],by
       have:=h.ns x0 γ.1 x hF (hmF γ x) (m0 γ _ x.2.1) (jP γ) hx
       simpa[hε γ]using this⟩) (fun b=>?_) hZF q7⟩
  · rw[mem_preimage,sb]at hb
    have:=(hV q _ hb).2
    rw[hrB]at this
    exact this.contMDiffWithinAt
  · rw[sb]at hq hq' ⊢
    have g1:=(hV q _ hq).1
    have g2:=(hV q' _ hq').1
    rw[hrB]at g1 g2
    rw[g1,g2,(tL q _ hq).2 q' hq',←v9]
    congr 1
    exact vS _ _
  · obtain⟨w,k,hk,e1,e2,e3⟩:=cx (rB b)
    obtain⟨γ,hγ⟩:=cl _ (rB b).2.1
    have E1:∀ᶠ y in nhds (rB b),V (s b) (πB y) =
       LinearMap.det (fderiv ℂ (ρ γ.1) y.1).toLinearMap*F y.1:=by
      rw[sb]
      filter_upwards [nL _ _ (mem_chart_source C₂ _),sf.continuousAt.eventually
       hγ.eventually_nhds]with y h1 h2
      rw[(hV _ y h1).1,vw h2]
    have mx:=m0 γ _ (rB b).2.1
    refine⟨rB b,hrB b,?_,fun h0=>?_⟩
    · change V (s b) b=0↔_
      have:=E1.self_of_nhds
      rw[hrB]at this
      rw[this]
      exact vE.trans (yA mx)
    · have g:=ev b (A:=fun q y=>V (s b) q =
       LinearMap.det (fderiv ℂ (ρ γ.1) y.1).toLinearMap*F y.1) E1
      have t0:=(h.a9 hk).1
      have q0:=(h.a9 hk).2.trans (rB b).2.2
      have dq:=(h.dQ t0).differentiableAt
      rw[e1]at g
      have d2:=jy (f:=fun z=>V (s b) ((chartAt ℂ b).symm z))
       (K:=fun t=>ContinuousLinearMap.mul ℝ ℂ
        (LinearMap.det (fderiv ℂ (ρ γ.1) (h.Q w k t)).toLinearMap))
       (g:=fun t=>F (h.Q w k t)) (p:=h.C w k (rB b).1)
       ((
        ContinuousLinearMap.mul ℝ ℂ).differentiableAt.comp _ (vO
        (g:=fun z=>LinearMap.det (fderiv ℂ (ρ γ.1) z).toLinearMap) _
         (by rw[q0];exact hmF γ (rB b)) dq))
       (vO (g:=F) _ (by
        rw[q0]
        exact(hF.contDiffAt (nb (rB b).2.1)).differentiableAt bs) dq).hasFDerivAt
       (by rw[q0];exact h0) (by
        filter_upwards [g,h.cQ.mem_nhds t0]with t g1 g2
        rw[g1,e2 t g2]
        rfl)
      rw[q0]at d2
      rw[(e3 N N F).2.2.2,c0,e1]
      exact iR mx wl fun t=>by
       rw[wO]
       exact wu d2 t
 have neg:(∑ x∈Zu,if 0<h.dk x0 u x then(1:ℤ)else -1)<0:=by
  obtain⟨x,hx⟩:=hA_ne
  obtain⟨γ,hγ⟩:=hZu.2.1 x (hA0 x hx)
  refine Finset.sum_neg (fun x hx=>?_) ⟨_,hγ⟩
  rw[xT (oh x (hZu.1 x hx)).not_gt]
  norm_num
 have:=H Q L ⟨πL,fun l=>⟨⟨rL l,mL l⟩,hrL l⟩,hL.cN,
  fun z hz=>(hL.bG z hz).contMDiffWithinAt,fun z hz=>by
    obtain⟨γ,hγ⟩:=cl z hz
    rw[vw hγ]
    exact(LinearMap.equivOfDetNeZero _ (m0 γ z hz)).bijective⟩ p db s ss (fun b=>by
  rw[←hrB b,hs,hp _ (rB b).2.1,eg]) _ _ _ EC neg EN DN
 rw[hsN,hsF,abs_zero,neg_zero,zero_add]at this
 exact neg.ne' this
end
end OMA.aQ
namespace OMA.aQ
structure bw {ι W:Type} [Group W] (s:ι→ W) (ρ:W→ C₂→ C₂) (F:Set C₂)
  (Hb:ι→ Set C₂) {κ:Type} (I:κ→ Set ι) (V:κ→ Set C₂):Prop where
 eD:∀i,s i*s i=1
 bl:∀w,∀z∈complexBall,ρ w z∈complexBall
 ρ_one:∀z∈complexBall,ρ 1 z=z
 ρ_mul:∀w w',∀z∈complexBall,ρ (w*w') z=ρ w (ρ w' z)
 cN:∀z∈complexBall,∃w,ρ w z∈F
 fb:∀f∈F,∀w,ρ w f∈F→w∈Subgroup.closure (s '' {i | f∈Hb i})
 desc:∀k,∀z∈V k,∃w∈Subgroup.closure (s '' I k),ρ w z∈F
 fk:F⊆⋃ k,V k
 aO:∀k,V k⊆complexBall
 cZ:∀k,∀i∈I k,∀z∈V k,ρ (s i) z∈V k
 ka:∀k j,j∉I k→V k∩Hb j=∅
section
variable {ι W:Type} [Group W] {s:ι→ W} {ρ:W→ C₂→ C₂} {F:Set C₂}
 {Hb:ι→ Set C₂} {κ:Type} {I:κ→ Set ι} {V:κ→ Set C₂}
lemma kt (hs:∀i,s i*s i=1) (A:Set ι) {Q:W→Prop} (h1:Q 1)
  (hg:∀i∈A,Q (s i)) (hm:∀p q,Q p→Q q→Q (p*q)) p (hp:p∈Subgroup.closure (s '' A)):Q p:=
 Subgroup.closure_induction'' (p:=fun p _=>Q p) (by rintro _ ⟨i,hi,rfl⟩;exact hg i hi)
  (by rintro _ ⟨i,hi,rfl⟩;rw[wS (hs i)];exact hg i hi) h1 (fun x y _ _=>hm x y) hp
lemma bw.gH (h:bw s ρ F Hb I V) (k:κ):
  ∀p∈Subgroup.closure (s '' I k),∀z∈V k,ρ p z∈V k:=
 kt h.eD (I k) (fun z hz=>by rwa[h.ρ_one z (h.aO k hz)]) (h.cZ k)
  fun p q hp hq z hz=>by rw[h.ρ_mul p q z (h.aO k hz)];exact hp _ (hq z hz)
lemma bw.back (h:bw s ρ F Hb I V) (w:W) {z:C₂} (hz:z∈complexBall):
  ρ w⁻¹ (ρ w z)=z:=by
 rw[←h.ρ_mul _ _ z hz,wD,h.ρ_one z hz]
lemma bw.factor (h:bw s ρ F Hb I V) {k l:κ} {z:C₂} (hz:z∈V k) {w:W}
  (hw:ρ w z∈V l):∃p∈Subgroup.closure (s '' I k),∃q∈Subgroup.closure (s '' I l),
   w=q*p∧ρ p z∈V k∧ρ p z∈V l:=by
 have hB:=h.aO k hz
 obtain⟨v,hv,hvF⟩:=h.desc k z hz
 obtain⟨v',hv',sQ⟩:=h.desc l _ hw
 have h2:ρ (v'*w*v⁻¹)⁻¹ (ρ v' (ρ w z))=ρ v z:=by
  rw[←h.ρ_mul _ _ z hB,←h.ρ_mul _ _ z hB];congr 1;group
 have hV:=h.gH l v' hv' _ hw
 have h3:(v'*w*v⁻¹)⁻¹∈Subgroup.closure (s '' I l):=
  wh (Set.image_mono fun i hi=>by
   by_contra hn
   exact(h.ka l i hn).le ⟨hV,hi⟩) (h.fb _ sQ _ (by rwa[h2]))
 exact⟨v,hv,v'⁻¹*(v'*w*v⁻¹),mul_mem (inv_mem hv') (by simpa using inv_mem h3),by group,
  h.gH k v hv z hz,h2▸h.gH l _ h3 _ hV⟩
lemma bw.gh (h:bw s ρ F Hb I V) {z:C₂} (hz:z∈complexBall):
  ∃w k,ρ w z∈V k:=
 (h.cN z hz).imp fun _ hw=>wo.1 (h.fk hw)
lemma bw.glue (h:bw s ρ F Hb I V) {T:Type} (T0:Set T) (act:W→T→T)
   (rc:∀w,∀t∈T0,act w t∈T0) (er:∀t∈T0,act 1 t=t)
   (da:∀w w',∀t∈T0,act (w*w') t=act w (act w' t)) (G:κ→ C₂→T)
   (cX:∀k,∀z∈V k,G k z∈T0)
   (qz:∀k,∀i∈I k,∀z∈V k,G k (ρ (s i) z)=act (s i) (G k z))
   (G_eq:∀k l,∀z∈V k,z∈V l→G k z=G l z):
   ∃E:C₂→T,(∀w,∀z∈complexBall,E (ρ w z)=act w (E z)) ∧
     (∀k,∀z∈V k,E z=G k z)∧(∀z∈complexBall,E z∈T0) ∧
     ∀w k,∀z∈complexBall,ρ w z∈V k→E z=act w⁻¹ (G k (ρ w z)):=by
 have hcl:∀k,∀p∈Subgroup.closure (s '' I k),∀z∈V k,ρ p z∈V k∧G k (ρ p z)=act p (G k z):=
   fun k=>kt h.eD (I k)
     (fun z hz=>by rw[h.ρ_one z (h.aO k hz),er _ (cX k z hz)];exact⟨hz,rfl⟩)
     (fun i hi z hz=>⟨h.cZ k i hi z hz,qz k i hi z hz⟩) fun x y hx hy z hz=>by
      have hy:=hy z hz
      rw[h.ρ_mul x y z (h.aO k hz),da x y _ (cX k z hz),←hy.2]
      exact hx _ hy.1
 have hwd:∀z∈complexBall,∀w k w' l,ρ w z∈V k→ρ w' z∈V l →
     act w⁻¹ (G k (ρ w z))=act w'⁻¹ (G l (ρ w' z)):=by
   intro z hz w k w' l hk hl
   have hu:ρ (w'*w⁻¹) (ρ w z)=ρ w' z:=by rw[h.ρ_mul _ _ _ (h.bl w z hz),h.back w hz]
   obtain⟨p,hp,q,hq,hpq,hpk,hpl⟩:=h.factor hk (w:=w'*w⁻¹) (l:=l) (by rwa[hu])
   have hT:=cX k _ hk
   rw[←hu,hpq,h.ρ_mul _ _ _ (h.aO k hk),(hcl l q hq _ hpl).2,←G_eq k l _ hpk hpl,
     (hcl k p hp _ hk).2,←da q p _ hT,←hpq,←da _ _ _ hT]
   congr 1
   group
 have hreg:∀z:C₂,∃m:W×κ,z∈complexBall→ρ m.1 z∈V m.2:=fun z=>by
   by_cases hz:z∈complexBall
   · obtain⟨w,k,hk⟩:=h.gh hz
     exact⟨(w,k),fun _=>hk⟩
   · obtain⟨w,k,-⟩:=h.gh (z:=0) (by simp[complexBall])
     exact⟨(w,k),fun h1=>absurd h1 hz⟩
 choose m hm using hreg
 have hE:=fun w k z hz hk=>hwd z hz _ _ w k (hm z hz) hk
 refine⟨fun z=>act (m z).1⁻¹ (G (m z).2 (ρ (m z).1 z)),fun w z hz=>?_,fun k z hz=>?_,
   fun z hz=>rc _ _ (cX _ _ (hm z hz)),hE⟩
 · have hz':=h.bl w z hz
   have h1:ρ ((m z).1*w⁻¹) (ρ w z)=ρ (m z).1 z:=by rw[h.ρ_mul _ _ _ hz',h.back w hz]
   refine(hE ((m z).1*w⁻¹) (m z).2 (ρ w z) hz' (by rw[h1];exact hm z hz)).trans ?_
   rw[h1,←da _ _ _ (cX _ _ (hm z hz))]
   congr 1
   group
 · have hB:=h.aO k hz
   have h1:=h.ρ_one z hB
   refine(hE 1 k z hB (by rwa[h1])).trans ?_
   rw[h1,inv_one,er _ (cX k z hz)]
lemma bw.kR (h:bw s ρ F Hb I V)
   (bV:∀w,ContDiffOn ℝ ∞ (ρ w) complexBall) (cw:∀k,IsOpen (V k))
   {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ:W→ C₂→E→E)
   (u6:∀z∈complexBall,∀e,Λ 1 z e=e)
   (u5:∀w w',∀z∈complexBall,∀e,Λ (w*w') z e=Λ w (ρ w' z) (Λ w' z e))
   (u7:∀w,ContDiffOn ℝ ∞ (fun p:C₂×E=>Λ w p.1 p.2) (complexBall×ˢ Set.univ))
   (g:κ→ C₂→E) (g_smooth:∀k,ContDiffOn ℝ ∞ (g k) (V k))
   (sv:∀k,∀i∈I k,∀z∈V k,g k (ρ (s i) z)=Λ (s i) z (g k z))
   (g_eq:∀k l,∀z∈V k,z∈V l→ g k z=g l z):
   ∃f:C₂→E,ContDiffOn ℝ ∞ f complexBall∧(∀k,∀z∈V k,f z=g k z) ∧
    ∀w,∀z∈complexBall,f (ρ w z)=Λ w z (f z):=by
 obtain⟨Φ,h1,h2,-,h4⟩:=h.glue (T:=C₂×E) (complexBall×ˢ Set.univ)
   (fun w p=>(ρ w p.1,Λ w p.1 p.2)) (fun w p hp=>⟨h.bl w _ hp.1,trivial⟩)
   (fun p hp=>Prod.ext (h.ρ_one _ hp.1) (u6 _ hp.1 _))
   (fun w w' p hp=>Prod.ext (h.ρ_mul w w' _ hp.1) (u5 w w' _ hp.1 _))
   (fun k z=>(z,g k z)) (fun k z hz=>⟨h.aO k hz,trivial⟩)
   (fun k i hi z hz=>Prod.ext rfl (sv k i hi z hz))
   fun k l z hk hl=>Prod.ext rfl (g_eq k l z hk hl)
 refine⟨fun z=>(Φ z).2,fun z hz=>?_,fun k z hz=>vr Prod.snd (h2 k z hz),fun w z hz=>?_⟩ <;>
   obtain⟨v,k,hk⟩:=h.gh hz
 · have hN:=(bV v).continuousOn.isOpen_inter_preimage ci (cw k)
   have hS:=(bV v).mono (Set.inter_subset_left (t:=ρ v ⁻¹' V k))
   exact(((u7 v⁻¹).comp (hS.prodMk ((g_smooth k).comp hS fun y hy=>hy.2))
    fun y hy=>⟨h.bl v _ hy.1,trivial⟩).congr fun y hy=>
     vr Prod.snd (h4 v k y hy.1 hy.2)).contDiffAt (hN.mem_nhds ⟨hz,hk⟩) |>.contDiffWithinAt
 · have h5:(Φ z).1=z:=(vr Prod.fst (h4 v k z hz hk)).trans (h.back v hz)
   simp only[h1 w z hz,h5]
structure eb (s:ι→ W) (ρ:W→ C₂→ C₂) (I:κ→ Set ι) (V:κ→ Set C₂)
  (O:κ→ Set ℂ) (c D:κ→ C₂→ℂ) (φ:κ→ℂ→ C₂) (Ψ:κ→ℂ× ℂ→ C₂)
  (τ:κ→ι→ℂ→ℂ):Prop where
 bV:∀w,ContDiffOn ℝ ∞ (ρ w) complexBall
 cw:∀k,IsOpen (V k)
 bQ:∀k,IsOpen (O k)
 de:∀k,ContDiffOn ℝ ∞ (c k) (V k)
 aY:∀k,∀z∈V k,c k z∈O k
 cH:∀k,ContDiffOn ℝ ∞ (φ k) (O k)
 be:∀k,∀ζ∈O k,φ k ζ∈V k
 bH:∀k,∀ζ∈O k,c k (φ k ζ)=ζ
 dI:∀k,ContDiffOn ℝ ∞ (D k) (V k)
 dH:∀k,∀z∈V k,D k z∈Metric.ball (0:ℂ) 1
 fF:∀k,ContDiffOn ℝ ∞ (Ψ k) (O k×ˢ Metric.ball (0:ℂ) 1)
 cP:∀k,∀ζ∈O k,∀d∈Metric.ball (0:ℂ) 1,Ψ k (ζ,d)∈V k
 eo:∀k,∀z∈V k,Ψ k (c k z,D k z)=z
 cS:∀k,∀ζ∈O k,∀d∈Metric.ball (0:ℂ) 1,c k (Ψ k (ζ,d))=ζ
 ep:∀k,∀ζ∈O k,∀d∈Metric.ball (0:ℂ) 1,D k (Ψ k (ζ,d))=d
 fG:∀k,∀i∈I k,∀z∈V k,c k (ρ (s i) z)=τ k i (c k z)
 iq:∀k,∀i∈I k,∀ζ∈O k,φ k (τ k i ζ)=ρ (s i) (φ k ζ)
 u9:∀k,∀i∈I k,∀ζ∈O k,τ k i ζ∈O k
 jM:∀k,∀i∈I k,DifferentiableOn ℂ (fun ζ=>conj (τ k i ζ)) (O k)
 g9:∀k l,∀z∈V k,z∈V l→φ k (c k z)=φ l (c l z)
 ju:∀k l,DifferentiableOn ℂ (fun ζ=>c l (φ k ζ)) {ζ | ζ∈O k∧φ k ζ∈V l}
 jv:∀k l,∀z∈V k,φ k (c k z)∈V l→z∈V l
variable {O:κ→ Set ℂ} {c D:κ→ C₂→ℂ} {φ:κ→ℂ→ C₂} {Ψ:κ→ℂ× ℂ→ C₂}
 {τ:κ→ι→ℂ→ℂ}
lemma jU {a b:ℤˣ} (f g:ℂ→ℂ) {x:ℂ} (hf:DifferentiableAt ℂ (fun y=>Jc a (f y)) (g x))
  (hg:DifferentiableAt ℂ (fun y=>Jc b (g y)) x):DifferentiableAt ℂ (fun y=>Jc (a*b) (f (g y))) x:=by
 have hb:∀y,Jc b (Jc b y)=y:=fun y=>by
  rcases vN b with rfl | rfl<;>simp[dM,fL]
 refine(vO x (mh b (ζ:=Jc b (g x)) (by rwa[hb])) hg).congr_of_eventuallyEq
  (.of_forall fun y=>?_)
 change _=Jc b (Jc a (f (Jc b (Jc b (g y)))))
 rw[hb]
 rcases vN a with rfl | rfl<;>rcases vN b with rfl | rfl <;>
  simp[dM,fL]
lemma eb.coord (h:bw s ρ F Hb I V) (d:eb s ρ I V O c D φ Ψ τ)
   (ε:W →* ℤˣ) (hε:∀i,ε (s i)=-1) (k:κ):
   ∀p∈Subgroup.closure (s '' I k),(∀z∈V k,ρ p z∈V k∧φ k (c k (ρ p z))=ρ p (φ k (c k z))) ∧
    ∀ζ∈O k,DifferentiableAt ℂ (fun ζ=>Jc (ε p) (c k (ρ p (φ k ζ)))) ζ:=by
 have hO:=fun ζ hζ=>(d.bQ k).mem_nhds (x:=ζ) hζ
 refine kt h.eD (I k) ⟨fun z hz=>?_,fun ζ hζ=>?_⟩ (fun i hi=>⟨fun z hz=>?_,fun ζ hζ=>?_⟩)
   fun p q ⟨h1,h2⟩ ⟨h3,h4⟩=>⟨fun z hz=>?_,fun ζ hζ=>?_⟩
 · rw[h.ρ_one z (h.aO k hz),h.ρ_one _ (h.aO k (d.be k _ (d.aY k z hz)))]
   exact⟨hz,rfl⟩
 · refine yg.congr_of_eventuallyEq ?_
   filter_upwards [hO ζ hζ]with x hx
   rw[h.ρ_one _ (h.aO k (d.be k x hx)),d.bH k x hx,map_one,dM,id]
 · exact⟨h.cZ k i hi z hz,by rw[d.fG k i hi z hz,d.iq k i hi _ (d.aY k z hz)]⟩
 · refine((d.jM k i hi).differentiableAt (hO ζ hζ)).congr_of_eventuallyEq ?_
   filter_upwards [hO ζ hζ]with x hx
   rw[d.fG k i hi _ (d.be k x hx),d.bH k x hx,hε,fL]
 · have h3:=h3 z hz
   rw[h.ρ_mul p q z (h.aO k hz),h.ρ_mul p q _ (h.aO k (d.be k _ (d.aY k z hz))),←h3.2]
   exact h1 _ h3.1
 · refine(jU (fun x=>c k (ρ p (φ k x))) (fun x=>c k (ρ q (φ k x)))
    (h2 _ (d.aY k _ (h3 _ (d.be k ζ hζ)).1)) (h4 ζ hζ)).congr_of_eventuallyEq ?_
   filter_upwards [hO ζ hζ]with x hx
   have hx':=d.be k x hx
   rw[h.ρ_mul p q _ (h.aO k hx'),(h3 _ hx').2,d.bH k x hx,map_mul]
lemma eb.trans (h:bw s ρ F Hb I V) (d:eb s ρ I V O c D φ Ψ τ)
  (ε:W →* ℤˣ) (hε:∀i,ε (s i)=-1) (w:W) (k l:κ):
  DifferentiableOn ℂ (fun ζ=>Jc (ε w) (c l (ρ w (φ k ζ))))
   {ζ | ζ∈O k∧ρ w (φ k ζ)∈V l}:=by
 rintro ζ ⟨h0,h0'⟩
 have hφ:=d.be k
 obtain⟨p,hp,q,hq,rfl,hpk,hpl⟩:=h.factor (hφ ζ h0) h0'
 obtain⟨p1,p2⟩:=d.coord h ε hε k p hp
 have p3:∀x∈O k,φ k (c k (ρ p (φ k x)))=ρ p (φ k x):=fun x hx=>by
  rw[(p1 _ (hφ x hx)).2,d.bH k x hx]
 have hT:DifferentiableAt ℂ (fun ζ=>Jc 1 (c l (φ k ζ))) (c k (ρ p (φ k ζ))):=by
  simp only[dM]
  exact(d.ju k l).differentiableAt (((d.cH k).continuousOn.isOpen_inter_preimage
   (d.bQ k) (d.cw l)).mem_nhds ⟨d.aY k _ hpk,by rwa[Set.mem_preimage,p3 ζ h0]⟩)
 refine((jU (fun x=>c l (ρ q (φ l x))) (fun x=>c l (φ k (c k (ρ p (φ k x)))))
  ((d.coord h ε hε l q hq).2 _ (d.aY l _ (by rwa[p3 ζ h0])))
  (jU (fun x=>c l (φ k x)) (fun x=>c k (ρ p (φ k x))) hT (p2 ζ h0))).congr_of_eventuallyEq
   ?_).differentiableWithinAt
 filter_upwards [(((d.bV p).comp (d.cH k) fun x hx=>h.aO k (hφ x hx)).continuousOn.isOpen_inter_preimage
  (d.bQ k) (d.cw l)).mem_nhds ⟨h0,hpl⟩]with x ⟨hx,hx2⟩
 rw[h.ρ_mul q p _ (h.aO k (hφ x hx)),p3 x hx,←d.g9 k l _ (p1 _ (hφ x hx)).1 hx2,p3 x hx,map_mul,wO]
lemma uC (h:bw s ρ F Hb I V) (d:eb s ρ I V O c D φ Ψ τ)
  (ε:W →* ℤˣ) (hε:∀i,ε (s i)=-1):∃S,al W ε ρ κ V O c D φ Ψ S:=by
 obtain⟨S,S1,S2,S3,S4⟩:=h.glue complexBall ρ h.bl h.ρ_one h.ρ_mul
  (fun k z=>φ k (c k z)) (fun k z hz=>h.aO k (d.be k _ (d.aY k z hz)))
  (fun k i hi z hz=>by rw[d.fG k i hi z hz,d.iq k i hi _ (d.aY k z hz)]) d.g9
 refine⟨S,{ h,d with
  bR:=S2,S_equiv:=S1,jY:=fun k z hz hSz=>?_,cover:=fun z hz=>h.gh hz,trans:=d.trans h ε hε }⟩
 obtain⟨w,l,hl⟩:=h.gh hz
 obtain⟨p,hp,q,hq,rfl,hpk,hpl⟩:=h.factor (w:=w) (l:=l) hSz (by
  rw[←S1 w z hz,S2 l _ hl]
  exact d.be l _ (d.aY l _ hl))
 rw[h.ρ_mul q p z hz]at hl
 have e3:=h.gH l q⁻¹ (inv_mem hq) _ hl
 rw[h.back q (h.bl p z hz)]at e3
 have h1:=h.gH k p⁻¹ (inv_mem hp) _ (d.jv l k (ρ p z) e3 (by rwa[←S2 l _ e3,S1 p z hz]))
 rwa[h.back p hz]at h1
end
end OMA.aQ
namespace OMA.aQ
section Orbits
variable {W X:Type} [Group W] {act:W→X→X} {Γ:Subgroup W} {P:X→Prop} {Z:Finset X}
lemma nY (am:∀w w' x,act (w*w') x=act w (act w' x)) [Γ.Normal]
  [Γ.FiniteIndex] {T:Set X} (hT:T.Finite) (hP:∀w x,P x→P (act w x)) (hall:∀x,P x→∃w,act w x∈T):
  ∃A:Set X,A.Finite∧(∀x∈A,P x)∧∀x,P x→∃γ:Γ,act γ.1 x∈A:=by
 refine⟨{x | P x}∩⋃ q:W ⧸ Γ,act (Quotient.out q) '' T,
  (Set.finite_iUnion fun q=>hT.image _).subset Set.inter_subset_right,fun x hx=>hx.1,fun x hx=>?_⟩
 obtain⟨w,hw⟩:=hall x hx
 have h1:(Quotient.out ((w⁻¹:W):W ⧸ Γ))⁻¹*w⁻¹∈Γ:=xV.1 (Quotient.out_eq _)
 rw[←yK,inv_mem_iff]at h1
 exact⟨⟨_,yB inferInstance h1⟩,hP _ _ hx,wo.2 ⟨_,_,hw,(am _ _ _).symm⟩⟩
lemma nK (a1:∀x,act 1 x=x) (am:∀w w' x,act (w*w') x=act w (act w' x)) [Γ.Normal]
  [Γ.FiniteIndex] {T:Set X} (hT:T.Finite) (hP:∀w x,P x→P (act w x)) (hall:∀x,P x→∃w,act w x∈T):
  ∃Z,ec (fun γ:Γ=>act γ.1) P Z:=by
 obtain⟨A,hA,hA1,hA2⟩:=nY (Γ:=Γ) am hT hP hall
 exact nP (a:=fun γ:Γ=>act γ.1) a1 (fun γ δ x=>am γ.1 δ.1 x) hA hA1 hA2
open Classical in
lemma pe (a1:∀x,act 1 x=x) (am:∀w w' x,act (w*w') x=act w (act w' x))
  [Γ.Normal] {f:X} (hfree:∀g∈Γ,act g f=f→ g=1) (hf:∀w,P (act w f))
  (hZ:ec (fun γ:Γ=>act γ.1) P Z):
  (Z.filter (fun x=>∃w,act w f=x)).card*Nat.card {w // act w f=f}=Γ.index:=by
 choose hZm wz hwz using fun z:{x // x∈Z.filter (fun x=>∃w,act w f=x)}=>Finset.mem_filter.1 z.2
 have iv:∀{w x y},act w x=y→act w⁻¹ y=x:=fun e=>by rw[←e,←am,wD,a1]
 have hb:Function.Bijective (fun p:{x // x∈Z.filter (fun x=>∃w,act w f=x)} ×
    {w // act w f=f}=>((wz p.1*p.2.1:W):W ⧸ Γ)):=by
  constructor
  · rintro⟨z,σ⟩ ⟨z',σ'⟩ h
    have h1:(wz z*σ.1)⁻¹*(wz z'*σ'.1)∈Γ:=xV.1 h
    have h3:act ((wz z'*σ'.1)*(wz z*σ.1)⁻¹) z.1=z'.1:=by
     rw[am,iv (show act (wz z*σ.1) f=z.1 by rw[am,σ.2,hwz]),am,σ'.2,hwz]
    obtain rfl:z=z':=vA ((hZ.2.2 z.1 (hZm z) ⟨_,yB inferInstance h1⟩
     (h3.symm▸hZm z':act _ z.1∈Z)).symm.trans h3)
    rw[yK,v9,inv_mul_cancel_left]at h1
    rw[vA (inv_mul_eq_one.1 (hfree _ h1 (by rw[am,σ'.2,iv σ.2])))]
  · intro q
    obtain⟨w,rfl⟩:=QuotientGroup.mk_surjective q
    obtain⟨γ,hγ⟩:=hZ.2.1 _ (hf w)
    have hm:act γ.1 (act w f)∈Z.filter (fun x=>∃w,act w f=x):=
     Finset.mem_filter.2 ⟨hγ,γ.1*w,am _ _ _⟩
    refine⟨(⟨_,hm⟩,⟨(wz ⟨_,hm⟩)⁻¹*(γ.1*w),by rw[am,am];exact iv (hwz ⟨_,hm⟩)⟩),?_⟩
    change((wz ⟨_,hm⟩*((wz ⟨_,hm⟩)⁻¹*(γ.1*w)):W):W ⧸ Γ)=(w:W ⧸ Γ)
    rw[mul_inv_cancel_left]
    have h3:=(inferInstance:Γ.Normal).conj_mem γ.1⁻¹ (inv_mem γ.2) w⁻¹
    exact xV.2 (by rwa[inv_inv,←yK]at h3)
 have h1:=Nat.card_eq_of_bijective _ hb
 rwa[Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe]at h1
lemma uy (a1:∀x,act 1 x=x) (am:∀w w' x,act (w*w') x=act w (act w' x))
  [Γ.Normal] (hfree:∀g∈Γ,∀x,act g x=x→ g=1) {s:X→ℤ} {f g:X}
  (hf:∀w,P (act w f)∧s (act w f)=-1) (hg:∀w,P (act w g)∧s (act w g)=1)
  (hall:∀x,P x→(∃w,act w f=x)∨∃w,act w g=x) (cf:Nat.card {w // act w f=f}=4)
  (cg:Nat.card {w // act w g=g}=4) (hZ:ec (fun γ:Γ=>act γ.1) P Z):∑ x∈Z,s x=0:=by
 classical
 have h1:=pe a1 am (fun k hk=>hfree k hk f) (fun w=>(hf w).1) hZ
 have h2:=pe a1 am (fun k hk=>hfree k hk g) (fun w=>(hg w).1) hZ
 have h3:∑ x∈Z,s x=∑ x∈Z,((if ∃w,act w g=x then(1:ℤ)else 0)-if ∃w,act w f=x then 1 else 0):=by
  refine Finset.sum_congr rfl fun x hx=>?_
  rcases hall x (hZ.1 x hx)with⟨w,rfl⟩ | ⟨w,rfl⟩
  · have n:¬∃v,act v g=act w f:=by
     rintro⟨v,k⟩;have:=(hg v).2;rw[k,(hf w).2]at this;omega
    rw[(hf w).2,xT n,yo ⟨w,rfl⟩,zero_sub]
  · have n:¬∃v,act v f=act w g:=by
     rintro⟨v,k⟩;have:=(hf v).2;rw[k,(hg w).2]at this;omega
    rw[(hg w).2,xT n,yo ⟨w,rfl⟩,sub_zero]
 rw[h3,Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_boole]
 rw[cf]at h1
 rw[cg]at h2
 push_cast
 omega
lemma ux (a1:∀x,act 1 x=x) (am:∀w w' x,act (w*w') x=act w (act w' x)) [Γ.Normal]
   {μ:W} (hP:∀w x,P x→P (act w x)) (sg:X→ℤ)
   (hsg:∀g∈Γ,∀x,P x→sg (act g x)=sg x) (sK:∀x,P x→sg (act μ x)=-sg x)
   (hZ:ec (fun γ:Γ=>act γ.1) P Z):∑ x∈Z,sg x=0:=by
 rcases Z.eq_empty_or_nonempty with rfl | ⟨z0,hz0⟩
 · simp
 haveI:Nonempty X:=⟨z0⟩
 have hrep:∀z∈Z,∃y∈Z,∃g∈Γ,act g (act μ z)=y:=fun z hz=>
   (hZ.2.1 _ (hP μ z (hZ.1 z hz))).elim fun γ hγ=>⟨_,hγ,γ.1,γ.2,rfl⟩
 choose! e heZ g hg hge using hrep
 have inj:Set.InjOn e Z:=by
   intro z hz z' hz' hzz
   have h3:=(inferInstance:Γ.Normal).conj_mem _ (mul_mem (inv_mem (hg z' hz')) (hg z hz)) μ⁻¹
   have i:∀w y,act w⁻¹ (act w y)=y:=fun w y=>by rw[←am,wD,a1]
   have h5:act (μ⁻¹*((g z')⁻¹*g z)*μ⁻¹⁻¹) z=z':=by
    rw[inv_inv,am,am,am,hge z hz,hzz,←hge z' hz',i,i]
   exact(hZ.2.2 z hz ⟨_,h3⟩ (h5.symm▸hz':act _ z∈Z)).symm.trans h5
 have h1:∑ z∈Z,sg (e z)=∑ z∈Z,sg z:=
   Finset.sum_nbij e heZ inj (Finset.surjOn_of_injOn_of_card_le e heZ inj xj) fun _ _=>rfl
 have h2:∑ z∈Z,sg (e z)=-∑ z∈Z,sg z:=by
   rw[←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun z hz=>?_
   rw[←hge z hz,hsg _ (hg z hz) _ (hP _ z (hZ.1 z hz)),sK z (hZ.1 z hz)]
 omega
end Orbits
end OMA.aQ
namespace OMA.aL
def ei {ι:Type*} [DecidableEq ι] (adj:ι→ι→Prop) [DecidableRel adj]
  (hs:∀i j,adj i j→adj j i):CoxeterMatrix ι where
 M:=Matrix.of fun i j=>if i=j then 1 else if adj i j then 2 else 0
 isSymm:=by
  ext i j
  simp only[Matrix.transpose_apply,Matrix.of_apply,(⟨hs j i,hs i j⟩:adj j i↔adj i j),eq_comm]
 diagonal i:=by simp
 off_diagonal i j h:=by
  simp only[Matrix.of_apply,xT h]
  split_ifs<;>simp
lemma lx {ι:Type*} [DecidableEq ι] (adj:ι→ι→Prop) [DecidableRel adj]
  (hs:∀i j,adj i j→adj j i) (hi:∀i,¬adj i i) (i j:ι) (h:adj i j):
  ei adj hs i j=2:=by
 change(if i=j then 1 else if adj i j then 2 else 0)=2
 rw[xT (by rintro rfl;exact hi _ h),yo h]
lemma lJ {ι W:Type*} [Group W] {M:CoxeterMatrix ι} (cs:CoxeterSystem M W) {i j:ι}
  (h:M i j=2):cs.simple i*cs.simple j=cs.simple j*cs.simple i:=by
 have:=cs.simple_mul_simple_pow i j
 rw[h,vX]at this
 simpa using eq_inv_of_mul_eq_one_left this
abbrev bE (i j:Fin 7):Prop:=j=i+1∨i=j+1
abbrev bt (n:ℕ) (i j:Fin n):Prop:=i.val+1=j.val∨j.val+1=i.val
abbrev fX (n:ℕ) (_ _:Fin n):Prop:=False
lemma ew:∀i j,bE i j→bE j i:=fun _ _ h=>h.symm
lemma i7:∀i,¬bE i i:=by decide
lemma oi:∀i j k,bE i j→bE j k→bE i k→False:=by decide
def e1:Fin 5→Fin 7:=![0,6,5,4,3]
def e2:Fin 4→Fin 7:=![0,1,2,3]
def eE:Fin 2→Fin 7:=![0,3]
lemma rU:Function.Injective e1:=by decide
lemma nB:∀i j,bt 5 i j↔bE (e1 i) (e1 j):=by decide
lemma nD:∀i j,bt 4 i j↔bE (e2 i) (e2 j):=by decide
abbrev W7:Type:=(ei bE ew).Group
def r7:Fin 7→ W7:=(ei bE ew).toCoxeterSystem.simple
lemma dj (i:Fin 7):r7 i*r7 i=1:=CoxeterSystem.simple_mul_simple_self _ i
lemma lv (i w):r7 i*(r7 i*w)=w:=by rw[←v9,dj,wO]
lemma py {i j} (h:bE i j):r7 i*r7 j=r7 j*r7 i:=
 lJ _ (lx _ _ i7 _ _ h)
lemma kG {G:Type*} [Group G] (f:Fin 7→G) (f2:∀i,f i*f i=1)
  (fc:∀i,f i*f (i+1)=f (i+1)*f i):∃φ:W7 →* G,∀i,φ (r7 i)=f i:=by
 have hf:(ei bE ew).IsLiftable f:=fun i j=>by
  change(f i*f j)^(if i=j then 1 else if bE i j then 2 else 0)=1
  split_ifs with h h
  · rw[h,pow_one,f2]
  · have:Commute (f i) (f j):=by
     rcases h with rfl | rfl
     exacts[fc _,(fc _).symm]
    rw[this.mul_pow,vX,vX,f2,f2,wO]
  · exact pow_zero _
 exact⟨_,(ei bE ew).toCoxeterSystem.lift_apply_simple hf⟩
lemma ind {ι W:Type*} [Group W] {s:ι→ W} (eD:∀i,s i*s i=1) {J:Set ι} {p:W→Prop} (h1:p 1)
  (h:∀i∈J,∀y,p y→p (s i*y)):∀g∈Subgroup.closure (s '' J),p g:=fun _ hg=>
 w5 (p:=fun g _=>p g) h1 (by
   rintro _ ⟨i,hi,rfl⟩ y _
   exact h i hi y)
  (by
   rintro _ ⟨i,hi,rfl⟩ y _
   rw[wS (eD i)]
   exact h i hi y) hg
lemma closure_inv {ι W B:Type*} [Group W] [MulAction W B] {s:ι→ W} (eD:∀i,s i*s i=1)
  {J:Set ι} {A:Set B} (h:∀i∈J,∀z∈A,s i•z∈A):
  ∀g∈Subgroup.closure (s '' J),∀z∈A,g•z∈A:=
 ind eD (by simp) fun i hi y k z hz=>by
  rw[mul_smul]
  exact h i hi _ (k z hz)
structure eK (W:Type*) {ι B:Type*} [Group W] [MulAction W B] [TopologicalSpace B]
  (adj:ι→ι→Prop) (H K:ι→ Set B) (d:B→B→ℝ) (δ:ℝ):Prop where
 inv:∀(w:W) x y,d (w•x) (w•y)=d x y
 symm:∀x y,d x y=d y x
 ball:∀z,{y | d z y<δ}∈nhds z
 cross:∀i f y,f∉H i→y∈H i∨y∈K i→∃p∈K i,d p y≤d f y
 dA:∀i k p q,i≠k→¬adj i k→p∈H i∨p∈K i→ q∈H k∨q∈K k→δ≤d p q
def av {ι B:Type*} (H:ι→ Set B):Set B:={z | ∀i,z∉H i}
section
variable {W B:Type*} [Group W] [MulAction W B] [TopologicalSpace B] {G:Subgroup W}
lemma nj [PreconnectedSpace B] {d:B→B→ℝ} {δ:ℝ} (inv:∀(w:W) x y,d (w•x) (w•y)=d x y)
  (sy:∀x y,d x y=d y x) (ball:∀z,{y | d z y<δ}∈nhds z) {S:Set B} (hS:S.Nonempty)
  (ef:∀f∈S,∀y,d f y<δ→∃u∈G,u•y∈S) (z:B):∃w∈G,w•z∈S:=by
 have n:∀x y,d x y<δ→(∃w∈G,w•x∈S)→∃w∈G,w•y∈S:=fun x y hd ⟨w,hw,h⟩=>by
  obtain⟨u,hu,h'⟩:=ef _ h (w•y) (by rwa[inv])
  exact⟨u*w,mul_mem hu hw,by rwa[mul_smul]⟩
 obtain⟨f,hf⟩:=hS
 exact PreconnectedSpace.induction₂' (fun x y=>(∃w∈G,w•x∈S)→∃w∈G,w•y∈S)
  (fun x=>xe (ball x) fun y h=>⟨n _ _ h,n _ _ ((sy y x).trans_lt h)⟩)
  ⟨fun _ _ _ a b c=>b (a c)⟩ f z ⟨1,one_mem _,by rwa[one_smul]⟩
lemma prop (cont:∀w:W,Continuous fun z:B=>w•z) {Q:B→Prop}
  (ey:∀x:B,∃V:Set W,V.Finite∧V⊆G∧{y | ∃v∈V,Q (v•y)}∈nhds x)
  (k:∀C:Set B,IsCompact C →
   {u:W | u∈G∧((fun z=>u•z) '' C∩C).Nonempty∧∃x,Q x∧Q (u•x)}.Finite)
  {C:Set B} (hC:IsCompact C):{g:W | g∈G∧((fun z=>g•z) '' C∩C).Nonempty}.Finite:=by
 choose V f s l using ey
 obtain⟨t,-,ht⟩:=hC.elim_nhds_subcover _ fun x _=>l x
 have fV:(⋃ x∈t,V x).Finite:=t.finite_toSet.biUnion fun x _=>f x
 have hV:∀y∈C,∃v∈⋃ x∈t,V x,v∈G∧Q (v•y):=fun y hy=>by
  obtain⟨x,hx,v,hv,q⟩:=mem_iUnion₂.1 (ht hy)
  exact⟨v,mem_biUnion hx hv,s x hv,q⟩
 refine((fV.prod ((k _ (fV.isCompact_biUnion fun v _=>hC.image (cont v))).prod fV)).image
  fun t=>t.1⁻¹*t.2.1*t.2.2).subset ?_
 rintro w ⟨hw,_,⟨y,hy,rfl⟩,hy'⟩
 obtain⟨v,a,b,c⟩:=hV y hy
 obtain⟨v',a',b',c'⟩:=hV _ hy'
 have e:(v'*w*v⁻¹)•v•y=v'•w•y:=by simp[mul_smul]
 exact⟨(v',v'*w*v⁻¹,v),⟨a',⟨mul_mem (mul_mem b' hw) (inv_mem b),⟨_,⟨v•y,
  mem_biUnion a ⟨y,hy,rfl⟩,e⟩,mem_biUnion a' ⟨_,hy',rfl⟩⟩,_,c,e.symm▸c'⟩,a⟩,
  by simp[v9]⟩
end
abbrev Gp {ι0:Type*} (e:ι0→Fin 7):Subgroup W7:=Subgroup.closure (r7 '' range e)
structure eL {ι0 B:Type*} [MulAction W7 B] (adj:ι0→ι0→Prop) (e:ι0→Fin 7) (H K:ι0→ Set B):
  Prop where
 ad:∀i j,adj i j↔bE (e i) (e j)
 eP:∀i z,z∈H i→z∉K i
 fH:∀i z,r7 (e i)•z∈H i↔z∉H i∧z∉K i
 fK:∀i z,r7 (e i)•z∈K i↔z∈K i
 aH:∀i j,adj i j→∀z,r7 (e j)•z∈H i↔z∈H i
 aK:∀i j,adj i j→∀z,r7 (e j)•z∈K i↔z∈K i
 sep:∀i j,i≠j→¬adj i j→∀z,z∈H i∨z∈K i→¬(z∈H j∨z∈K j)
def Wd {ι0:Type*} (e:ι0→Fin 7):ℕ→ Set W7
 | 0=>{1}
 | n+1=>{w | ∃j,∃w'∈Wd e n,w=r7 (e j)*w'}
open Pointwise in
def S7:Set W7:=insert 1 (range r7)*insert 1 (range r7)
open Pointwise in
lemma mA:S7.Finite:=(toFinite _).mul (toFinite _)
section
variable {ι0 B:Type*} [MulAction W7 B] {adj:ι0→ι0→Prop} {e:ι0→Fin 7} {H K:ι0→ Set B}
def Sm (adj:ι0→ι0→Prop) (e:ι0→Fin 7) (K:ι0→ Set B) (z:B) (w:W7):Prop:=
 w=1∨(∃i,z∈K i∧w=r7 (e i))∨∃i j,adj i j∧z∈K i∧z∈K j∧w=r7 (e i)*r7 (e j)
lemma Sm.mem {z:B} {w} (h:Sm adj e K z w) {J:Set (Fin 7)} (hJ:∀i,z∈K i→e i∈J):
  w∈Subgroup.closure (r7 '' J):=by
 have k:∀i,z∈K i→ r7 (e i)∈Subgroup.closure (r7 '' J):=fun i hi=>
  wa ⟨_,hJ i hi,rfl⟩
 rcases h with rfl | ⟨i,hi,rfl⟩ | ⟨i,j,-,hi,hj,rfl⟩
 exacts[one_mem _,k i hi,mul_mem (k i hi) (k j hj)]
lemma Sm.fin {z:B} {w} (h:Sm adj e K z w):w∈S7:=by
 rcases h with rfl | ⟨i,hi,rfl⟩ | ⟨i,j,-,hi,hj,rfl⟩
 exacts[⟨1,.inl rfl,1,.inl rfl,w6 _⟩,⟨_,.inr ⟨_,rfl⟩,1,.inl rfl,w6 _⟩,
  ⟨_,.inr ⟨_,rfl⟩,_,.inr ⟨_,rfl⟩,rfl⟩]
variable (h:eL adj e H K)
include h
lemma uV:∀n,∀w∈Wd e n,(∀m<n,w∉Wd e m) →
  (∀i,(∀z∈av H,w•z∉H i)∨((∀z∈av H,w•z∈H i∨w•z∈K i) ∧
    ∃m<n,r7 (e i)*w∈Wd e m)) ∧
  ∀z∈av H,w•z∈av H→ Sm adj e K z w∧∀i,w•z∈K i↔z∈K i:=by
 intro n
 induction n with
 | zero=>
  rintro _ rfl -
  simp only[one_smul]
  exact⟨fun i=> .inl fun z hz=>hz i,fun z _ _=>⟨.inl rfl,by simp⟩⟩
 | succ n ih=>
  rintro _ ⟨j,w,hw,rfl⟩ hm
  obtain⟨s1,s2⟩:=ih w hw fun m h h'=>hm (m+1) (by omega) ⟨j,w,h',rfl⟩
  have hj:∀z∈av H,r7 (e j)•w•z∈H j∨r7 (e j)•w•z∈K j:=fun z hz=>by
    rcases s1 j with a | ⟨-,m,a,b⟩
    · grind[h.fH j (w•z),h.fK j (w•z),a z hz]
    · exact(hm m (by omega) b).elim
  simp only[mul_smul]
  refine⟨fun i=>?_,fun z hz hwz=>?_⟩
  · by_cases hij:i=j
    · subst hij
      exact .inr ⟨hj,n,by omega,by rwa[lv]⟩
    by_cases ha:adj i j
    · simp only[h.aH i j ha,h.aK i j ha]
      refine(s1 i).imp id fun⟨a,m,b,c⟩=>⟨a,m+1,by omega,j,_,c,?_⟩
      rw[←v9,py ((h.ad i j).1 ha),v9]
    · exact .inl fun z hz a=>h.sep i j hij ha _ (.inl a) (hj z hz)
  · have b:=(h.fK j _).1 ((hj z hz).resolve_left (hwz j))
    have c:∀i,(r7 (e j)•w•z∈K i↔w•z∈K i)∧w•z∉H i:=fun i=>by
      by_cases hij:i=j
      · subst hij
        exact⟨h.fK _ _,fun c=>h.eP _ _ c b⟩
      by_cases ha:adj i j
      · exact⟨h.aK i j ha _,fun c=>hwz i ((h.aH i j ha _).2 c)⟩
      · grind[h.sep i j hij ha (w•z),h.sep i j hij ha (r7 (e j)•w•z),h.fK j (w•z)]
    obtain⟨d,f⟩:=s2 z hz fun i=>(c i).2
    have g:=(f j).1 b
    have q:∀i,z∈K i→i≠j→adj j i:=fun i hi hn=>
      by_contra fun k=>h.sep j i hn.symm k z (.inr g) (.inr hi)
    refine⟨?_,fun i=>(c i).1.trans (f i)⟩
    rcases d with rfl | ⟨i,hi,rfl⟩ | ⟨i,k,ik,hi,hk,rfl⟩
    · exact .inr (.inl ⟨j,g,w6 _⟩)
    · by_cases u:i=j
      · exact .inl (u▸dj _)
      · exact .inr (.inr ⟨j,i,q i hi u,g,hi,rfl⟩)
    · by_cases u:i=j
      · exact .inr (.inl ⟨k,hk,u▸lv _ _⟩)
      by_cases v:k=j
      · exact .inr (.inl ⟨i,hi,by rw[←v,py ((h.ad i k).1 ik),lv]⟩)
      · exact(oi _ _ _ ((h.ad _ _).1 (q i hi u)) ((h.ad _ _).1 ik) ((h.ad _ _).1 (q k hk v))).elim
lemma go {f:B} (hf:f∈av H) {w} (hw:w∈Gp e)
  (hwf:w•f∈av H):Sm adj e K f w:=by
 classical
 have hex:∃n,w∈Wd e n:=ind dj (p:=fun w=>∃n,w∈Wd e n) ⟨0,rfl⟩ (by
  rintro _ ⟨j,rfl⟩ y ⟨n,h⟩
  exact⟨n+1,j,y,h,rfl⟩) w hw
 exact((uV h _ w (Nat.find_spec hex) fun m=>Nat.find_min hex).2 f hf hwf).1
variable [TopologicalSpace B] {d:B→B→ℝ} {δ:ℝ} (D:eK W7 adj H K d δ)
include D
lemma qh {f y:B} (hf:f∈av H) (hfy:d f y<δ):
   ∃u∈S7,u∈Gp e∧u•y∈av H:=by
 have gj:∀j,r7 (e j)∈Gp e:=fun j=>
   wa ⟨_,⟨j,rfl⟩,rfl⟩
 have sy:∀i j,adj i j→adj j i:=fun i j a=>(h.ad j i).2 ((h.ad i j).1 a).symm
 have bJ:∀i p y k,p∈K i→d p y<δ→i≠k→¬adj i k→ r7 (e i)•y∉H k:=
   fun i p y k hp hd hik ha a=>by
     have:=D.dA i k _ _ hik ha (.inr ((h.fK i p).2 hp)) (.inl a)
     rw[D.inv]at this
     linarith
 by_cases h0:y∈av H
 · exact⟨1,⟨1,.inl rfl,1,.inl rfl,w6 _⟩,one_mem _,by rwa[one_smul]⟩
 obtain⟨i,hi⟩:∃i,y∈H i:=by simpa[av]using h0
 obtain⟨p,hp,hpd⟩:=D.cross i f y (hf i) (.inl hi)
 have hyi:r7 (e i)•y∉H i:=fun a=>((h.fH i y).1 a).1 hi
 by_cases h1:r7 (e i)•y∈av H
 · exact⟨_,⟨_,.inr ⟨_,rfl⟩,1,.inl rfl,w6 _⟩,gj i,h1⟩
 obtain⟨j,hj⟩:∃j,r7 (e i)•y∈H j:=by simpa[av]using h1
 have aij:adj i j:=by_contra fun a=>bJ i p y j hp (by linarith) (by rintro rfl;exact hyi hj) a hj
 obtain⟨q,hq,hqd⟩:=D.cross j f y (hf j) (.inl ((h.aH j i (sy _ _ aij) y).1 hj))
 refine⟨_,⟨_,.inr ⟨_,rfl⟩,_,.inr ⟨_,rfl⟩,rfl⟩,mul_mem (gj j) (gj i),fun k hk=>?_⟩
 change(r7 (e j)*r7 (e i))•y∈_ at hk
 rw[mul_smul]at hk
 by_cases kj:k=j
 · subst kj
   exact((h.fH _ _).1 hk).1 hj
 by_cases a:adj k j
 · have hk':=(h.aH k j a _).1 hk
   by_cases ki:k=i
   · exact hyi (ki▸hk')
   by_cases b:adj i k
   · exact oi _ _ _ ((h.ad _ _).1 b) ((h.ad _ _).1 a) ((h.ad _ _).1 aij)
   · exact bJ i p y k hp (by linarith) (Ne.symm ki) b hk'
 · exact bJ j _ _ k ((h.aK j i (sy _ _ aij) q).2 hq) (by rw[D.inv];linarith) (Ne.symm kj) (mt (sy _ _) a) hk
variable [PreconnectedSpace B] (hF:(av H).Nonempty)
include hF
lemma gn:∀z:B,∃g∈Gp e,g•z∈av H:=
 nj D.inv D.symm D.ball hF fun f hf y hd=>(qh h D hf hd).imp fun _=>And.right
lemma qi (cont:∀w:W7,Continuous fun z:B=>w•z) {C:Set B} (hC:IsCompact C):
   {g:W7 | g∈Gp e∧((fun z=>g•z) '' C∩C).Nonempty}.Finite:=by
 refine prop cont (Q:=(· ∈av H)) (fun x=>?_) (fun C _=>mA.subset ?_) hC
 · obtain⟨w,hw,a⟩:=gn h D hF x
   refine⟨(· *w) '' S7∩Gp e,(mA.image _).inter_of_left _,
    inter_subset_right,xe (D.ball x) fun y hy=>?_⟩
   obtain⟨u,k,l,m⟩:=qh h D a (y:=w•y) (by rwa[D.inv])
   exact⟨u*w,⟨⟨u,k,rfl⟩,mul_mem l hw⟩,by rwa[mul_smul]⟩
 · rintro u ⟨a,_,x,b,c⟩
   exact(go h b a c).fin
lemma qg {G:Type} [Group G] (c:W7 →* G) (c1:∀i,c (r7 i)≠1)
   (c2:∀i j,bE i j→ c (r7 i*r7 j)≠1) {γ} (hg:γ∈Gp e)
   (hc:c γ=1) {z:B} (hz:γ•z=z):γ=1:=by
 obtain⟨w,hw,a⟩:=gn h D hF z
 have k:c (w*γ*w⁻¹)=1:=by simp[hc]
 rcases go h a (mul_mem (mul_mem hw hg) (inv_mem hw)) (by simpa[mul_smul,hz])with
   b | ⟨i,-,b⟩ | ⟨i,j,l,-,-,b⟩
 · exact yJ.1 b
 · exact(c1 _ (b▸k)).elim
 · exact(c2 _ _ ((h.ad _ _).1 l) (b▸k)).elim
end
end OMA.aL
namespace OMA.aL
def eB {B:Type*} (A1 A2:Set B):Set B:=(A1∪A2)ᶜ
def pu {W B:Type*} [Group W] [MulAction W B] (G:Subgroup W) (A:Set B):Set B:=
 {z | ∀g∈G,g•z∈A}
lemma fW {B:Type*} {A1 A2:Set B} {z:B} :
  z∈eB A1 A2↔z∉A1∧z∉A2:=by
 simp[eB]
def eU {B:Type*} (A1 A2 F1 F2 FE:Set B):Set B:=(F1∩A1)∪(FE∩eB A1 A2)∪(F2∩A2)
def og {W B:Type*} [Group W] [MulAction W B] (G1 G2:Subgroup W) (A1 A2:Set B):Set B:=
 eB A1 A2∪pu G1 A1∪pu G2 A2
def i6 {W B:Type*} [Group W] [MulAction W B] (G:Subgroup W) (A:Set B):Set B:=
 {z | ∀g∈G,g•z∉A}
def fQ {ι:Type} (J1 J2 JE:Set ι) (A1 A2 F1 F2 FE:Set complexBall)
  (K1 K2 KE:ι→ Set complexBall) (i:ι):Set C₂:=
 Subtype.val '' {z:complexBall | (i∈J1∧z∈F1∧z∈A1∧z∈K1 i) ∨
  (i∈J2∧z∈F2∧z∈A2∧z∈K2 i)∨(i∈JE∧z∈FE∧z∈eB A1 A2∧z∈KE i)}
section
variable {W B:Type*} [Group W] [MulAction W B] {G:Bool→ Subgroup W} {E:Subgroup W} {A:Bool→ Set B}
def Pc (G:Bool→ Subgroup W) (A:Bool→ Set B):Option Bool→ Set B
 | none=>{z | ∀i,z∉A i}
 | some i=>{z | ∀g∈G i,g•z∈A i}
inductive Rw (G:Bool→ Subgroup W) (E:Subgroup W) (a:Option Bool):Option Bool→ W→Prop
 | base w:w∈a.elim E G→Rw G E a a w
 | cons i b g w:g∈G i→ g∉E→ b≠some i→Rw G E a b w→Rw G E a (some i) (g*w)
lemma Rw.mN (le:∀i,E≤G i) {a b w} (h:Rw G E a b w) {x} (hx:x∈E):Rw G E a b (x*w):=by
 cases h with
 | base _ h=>exact .base _ (mul_mem (by cases a;exacts[hx,le _ hx]) h)
 | cons i b g w h1 h2 h3 h4=>
  rw[←v9]
  exact .cons i b _ w (mul_mem (le i hx) h1) (fun h=>h2 ((Subgroup.mul_mem_cancel_left E hx).1 h)) h3 h4
lemma Rw.step (le:∀i,E≤G i) {a b w} (h:Rw G E a b w) {j x} (hx:x∈G j):
   ∃b,Rw G E a b (x*w):=by
 by_cases e:x∈E
 · exact⟨_,h.mN le e⟩
 by_cases hb:b=some j
 · subst hb
   cases h with
   | base _ h=>exact⟨_,.base _ (mul_mem hx h)⟩
   | cons i b g w h1 h2 h3 h4=>
    rw[←v9]
    by_cases k:x*g∈E
    · exact⟨b,h4.mN le k⟩
    · exact⟨_,.cons _ b _ w (mul_mem hx h1) k h3 h4⟩
 · exact⟨_,.cons j b x w hx e hb h⟩
structure Gl [TopologicalSpace B] (G:Bool→ Subgroup W) (E:Subgroup W) (A:Bool→ Set B)
  (d:B→B→ℝ) (δ:ℝ):Prop where
 le:∀i,E≤G i
 top:∀w,w∈Subgroup.closure {x | ∃i,x∈G i}
 eP:∀i k y,y∈A i→y∈A k→i=k
 pp:∀i,∀g∈G i,g∉E→∀z,z∉A i→ g•z∈A i
 inv:∀i,∀e∈E,∀z∈A i,e•z∈A i
 di:∀(w:W) x y,d (w•x) (w•y)=d x y
 ds:∀x y,d x y=d y x
 ball:∀z,{y | d z y<δ}∈nhds z
 dA:∀i k,i≠k→∀p∈A i,∀q∈A k,∀m,d p m<δ→δ≤d q m
 ne:(Pc G A none).Nonempty
namespace Gl
variable [TopologicalSpace B] {d:B→B→ℝ} {δ:ℝ} (P:Gl G E A d δ)
include P
lemma dZ {e} (he:e∈E) {z} (hz:z∈Pc G A none):e•z∈Pc G A none:=fun i h=>
 hz i (by simpa using P.inv i _ (inv_mem he) _ h)
lemma key {a b w z} (hz:z∈Pc G A a) (hw:w•z∈Pc G A b):a=b∧w∈a.elim E G:=by
 have sub:∀{i z},z∈Pc G A (some i)→z∈A i:=fun h=>by simpa using h 1 (one_mem _)
 have push:∀{b w},Rw G E a b w→(b=a∧w∈a.elim E G) ∨
     ∃i,b=some i∧w•z∈A i∧w•z∉Pc G A (some i):=by
   intro b w h
   induction h with
   | base w h=>exact .inl ⟨rfl,h⟩
   | cons i b g w h1 h2 h3 h4 ih=>
     have:w•z∉A i:=fun h=>by
      rcases ih with⟨rfl,k⟩ | ⟨k,rfl,l,-⟩
      · rcases b with _ | j
        · exact P.dZ k hz i h
        · exact h3 (vr some (P.eP j i _ (hz w k) h))
      · exact h3 (vr some (P.eP k i _ l h))
     rw[mul_smul]
     exact .inr ⟨i,rfl,P.pp i g h1 h2 _ this,fun h=>this (by simpa using h g⁻¹ (inv_mem h1))⟩
 obtain⟨c,hc⟩:∃b,Rw G E a b w:=
   w5 (p:=fun w _=>∃b,Rw G E a b w) ⟨a,.base _ (one_mem _)⟩
     (by
      rintro x ⟨j,hx⟩ y _ ⟨b,h⟩
      exact h.step P.le hx)
     (by
      rintro x ⟨j,hx⟩ y _ ⟨b,h⟩
      exact h.step P.le (inv_mem hx)) (P.top w)
 rcases push hc with⟨-,h⟩ | ⟨i,-,h1,h2⟩
 · refine⟨?_,h⟩
   rcases a with _ | i<;>rcases b with _ | j
   · rfl
   · exact(P.dZ h hz j (sub hw)).elim
   · exact(hw i (hz w h)).elim
   · exact vr some (P.eP i j _ (hz w h) (sub hw))
 · rcases b with _ | j
   · exact(hw i h1).elim
   · exact(h2 (P.eP i j _ h1 (sub hw)▸hw)).elim
lemma kw {a f x} (hf:f∈Pc G A a) (hd:d f x<δ):∃i,x∈Pc G A (some i) ∨
   ∃g∈G i,g•x∈Pc G A none∧(g∈E∨∃p∈A i,d p (g•x)<δ):=by
 by_cases h:∃i,x∈A i
 · obtain⟨i,hi⟩:=h
   refine⟨i,or_iff_not_imp_left.2 fun hV=>?_⟩
   obtain⟨g,hg,hx⟩:∃g∈G i,g•x∉A i:=by simpa[Pc]using hV
   have dA:∀i k,i≠k→∀p∈A i,∀q∈A k,d p q<δ→False:=fun i k ik p hp q hq h=>by
     have:=P.dA i k ik p hp q hq q h
     have:=mem_setOf.1 (mem_of_mem_nhds (P.ball q))
     linarith
   have gf:g•f∈A i:=by
     rcases a with _ | k
     · exact P.pp i g hg (fun h=>hx (P.inv i g h x hi)) f (hf i)
     · by_cases ik:k=i
       · subst ik
         exact hf g hg
       · exact(dA k i ik f (by simpa using hf 1 (one_mem _)) x hi hd).elim
   rw[←P.di g]at hd
   refine⟨g,hg,fun k hk=>?_,.inr ⟨_,gf,hd⟩⟩
   by_cases ik:i=k
   · exact hx (ik▸hk)
   · exact dA i k ik _ gf _ hk hd
 · exact⟨true,.inr ⟨1,one_mem _,by simpa[Pc]using h,.inl (one_mem _)⟩⟩
lemma pair {a b f f' x} {u:W} (hf:f∈Pc G A a) (hf':f'∈Pc G A b) (h1:d f x<δ)
   (h2:d f' (u•x)<δ):∃i,u∈G i:=by
 obtain⟨i,h⟩:=P.kw hf h1
 obtain⟨j,h'⟩:=P.kw hf' h2
 rcases h with h | ⟨g,hg,hN,h⟩<;>rcases h' with h' | ⟨g',hg',hN',h'⟩
 · exact⟨i,(P.key h h').2⟩
 · exact nomatch (P.key (b:=none) h (w:=g'*u) (by rwa[mul_smul])).1
 · exact nomatch (P.key (b:=some j) hN (w:=u*g⁻¹) (by simpa[mul_smul]using h')).1
 · have he:=(P.key hN (w:=g'*u*g⁻¹) (b:=none) (by simpa[mul_smul]using hN')).2
   have un:∀i,g∈G i→ g'∈G i→u∈G i:=fun i a b=>by
     simpa[v9]using mul_mem (mul_mem (inv_mem b) (P.le i he)) a
   by_cases ij:i=j
   · exact⟨i,un _ hg (ij▸hg')⟩
   rcases h with h | ⟨p,hp,hd⟩
   · exact⟨j,un _ (P.le j h) hg'⟩
   rcases h' with h' | ⟨q,hq,hd'⟩
   · exact⟨i,un _ hg (P.le i h')⟩
   have:=P.dA i j ij p hp _ (P.inv j _ (inv_mem he) q hq) _ hd
   rw[←P.di (g'*u*g⁻¹)]at this
   simp[mul_smul]at this
   linarith
lemma cover [PreconnectedSpace B] (z:B):∃w:W,∃a,w•z∈Pc G A a:=by
 obtain⟨w,-,h⟩:=nj (G:=⊤) P.di P.ds P.ball (S:={z | ∃a,z∈Pc G A a}) (P.ne.imp fun _ h=>⟨_,h⟩)
  (fun f ⟨a,hf⟩ y hd=>by
   obtain⟨i,h | ⟨g,-,h,-⟩⟩:=P.kw hf hd
   exacts[⟨1,trivial,some i,by simpa⟩,⟨g,trivial,none,h⟩]) z
 exact⟨w,h⟩
end Gl
end
def ea:Subgroup W7:=Subgroup.closure (r7 '' range e1)
def dL:Subgroup W7:=Subgroup.closure (r7 '' range e2)
def dv:Subgroup W7:=Subgroup.closure (r7 '' range eE)
abbrev GG (b:Bool):=cond b ea dL
abbrev AA {B:Type*} (A1 A2:Set B) (b:Bool):=cond b A1 A2
structure ap {B:Type*} [TopologicalSpace B] [MulAction W7 B] (H1 K1:Fin 5→ Set B)
  (H2 K2:Fin 4→ Set B) (HE KE:Fin 2→ Set B)
  (A1 A2:Set B) (d:B→B→ℝ) (δ1 δ2 δE δ:ℝ):Prop where
 w1:eL (bt 5) e1 H1 K1
 w2:eL (bt 4) e2 H2 K2
 wE:eL (fX 2) eE HE KE
 m1:eK W7 (bt 5) H1 K1 d δ1
 m2:eK W7 (bt 4) H2 K2 d δ2
 mE:eK W7 (fX 2) HE KE d δE
 n1:(av H1).Nonempty
 n2:(av H2).Nonempty
 nE:(av HE).Nonempty
 dZ:(eB A1 A2).Nonempty
 rQ:Disjoint A1 A2
 pr:∀g∈ea,g∉dv→∀z,z∉A1→ g•z∈A1
 ps:∀g∈dL,g∉dv→∀z,z∉A2→ g•z∈A2
 sY:∀i,∀z∈A1,r7 (eE i)•z∈A1
 sZ:∀i,∀z∈A2,r7 (eE i)•z∈A2
 v1:∀z∈av H1,z∈A1→∀g∈ea,g•z∈A1
 v2:∀z∈av H2,z∈A2→∀g∈dL,g•z∈A2
 ball:∀z,{y | d z y<δ}∈nhds z
 od:∀p∈A1,∀q∈A2,∀m,d p m<δ→δ≤d q m
lemma nF:range eE⊆range e1:=
 range_subset_iff.2 (by decide:∀i,∃j,e1 j=eE i)
lemma nG:range eE⊆range e2:=
 range_subset_iff.2 (by decide:∀i,∃j,e2 j=eE i)
section
variable {B:Type*} [TopologicalSpace B] [MulAction W7 B] {H1 K1:Fin 5→ Set B}
 {H2 K2:Fin 4→ Set B} {HE KE:Fin 2→ Set B}
 {A1 A2:Set B} {d:B→B→ℝ} {δ1 δ2 δE δ:ℝ}
lemma eX {z}:z∈eB A1 A2↔z∈Pc GG (AA A1 A2) none:=by
 simp[fW,Pc,and_comm]
lemma ap.gl (h:ap H1 K1 H2 K2 HE KE A1 A2 d δ1 δ2 δE δ):
  Gl GG dv (AA A1 A2) d δ where
 le:=by
  rintro(_ | _)
  exacts[wh (image_mono nG),wh (image_mono nF)]
 top w:=wh (by
   rintro _ ⟨i,rfl⟩
   rcases(by decide:∀i,(∃j,e1 j=i)∨∃j,e2 j=i) i with h | h
   exacts[⟨true,wa ⟨i,h,rfl⟩⟩,⟨false,wa ⟨i,h,rfl⟩⟩])
  ((ei bE ew).toCoxeterSystem.subgroup_closure_range_simple.symm▸Subgroup.mem_top w)
 eP:=by
  have:=disjoint_left.1 h.rQ
  rintro(_ | _) (_ | _) y a b
  exacts[rfl,(this b a).elim,(this a b).elim,rfl]
 pp:=by
  rintro(_ | _)
  exacts[h.ps,h.pr]
 inv:=by
  rintro(_ | _)<;>refine closure_inv dj ?_<;>rintro _ ⟨i,rfl⟩
  exacts[h.sZ i,h.sY i]
 di:=h.m1.inv
 ds:=h.m1.symm
 ball:=h.ball
 dA:=by
  rintro(_ | _) (_ | _) a p hp q hq m hm
  exacts[(a rfl).elim,vH.1 fun k=>absurd hm (vH.2 (h.od q hq p hp m k)),h.od p hp q hq m hm,
   (a rfl).elim]
 ne:=h.dZ.imp fun _=>eX.1
variable [PreconnectedSpace B] (h:ap H1 K1 H2 K2 HE KE A1 A2 d δ1 δ2 δE δ)
include h
lemma ap.proper (cont:∀w:W7,Continuous fun z:B=>w•z) (C:Set B) (hC:IsCompact C):
  {w:W7 | ((fun z=>w•z) '' C∩C).Nonempty}.Finite:=by
 have P:=h.gl
 have:=prop cont (G:=⊤) (Q:=fun x=>∃a,∃f∈Pc GG (AA A1 A2) a,d f x<δ)
  (fun x=>by
   obtain⟨w,a,ha⟩:=P.cover x
   exact⟨{w},toFinite _,by simp,xe (P.ball x) fun y hy=>
    ⟨w,rfl,a,_,ha,by rwa[P.di]⟩⟩)
  (fun C hC=>((qi h.w1 h.m1 h.n1 cont hC).union (qi h.w2 h.m2 h.n2 cont hC)).subset (by
   rintro u ⟨_,a,x,⟨_,f,hf,b⟩,_,f',hf',c⟩
   obtain⟨_ | _,k⟩:=P.pair hf hf' b c
   exacts[.inr ⟨k,a⟩,.inl ⟨k,a⟩])) hC
 simpa using this
lemma ap.free {G:Type} [Group G]
  (c:W7 →* G) (c1:∀i,c (r7 i)≠1) (c2:∀i j,bE i j→ c (r7 i*r7 j)≠1)
  {γ:W7} (hγ:c γ=1) {z:B} (hz:γ•z=z):γ=1:=by
 obtain⟨w,a,hw⟩:=h.gl.cover z
 have e:(w*γ*w⁻¹)•w•z=w•z:=by simp[mul_smul,hz]
 have b:=mem_setOf.1 (mem_of_mem_nhds (h.ball (w•z)))
 have k:c (w*γ*w⁻¹)=1:=by simp[hγ]
 obtain⟨_ | _,hi⟩:=h.gl.pair hw hw b (u:=w*γ*w⁻¹) (by rwa[e])
 exacts[yJ.1 (qg h.w2 h.m2 h.n2 c c1 c2 hi k e),
  yJ.1 (qg h.w1 h.m1 h.n1 c c1 c2 hi k e)]
end
def b9 {ι0 ι B:Type*} (e:ι0→ι) (K:ι0→ Set B) (i:ι):Set B:=
 {z:B | ∃j,e j=i∧z∈K j}
lemma ap.sn [PreconnectedSpace complexBall] [MulAction W7 complexBall]
  {H1 K1:Fin 5→ Set complexBall} {H2 K2:Fin 4→ Set complexBall}
  {HE KE:Fin 2→ Set complexBall} {A1 A2:Set complexBall}
  {d:complexBall→ complexBall→ℝ} {δ1 δ2 δE δ:ℝ}
  (h:ap H1 K1 H2 K2 HE KE A1 A2 d δ1 δ2 δE δ) {ρ:W7→ C₂→ C₂}
  (hρ:∀w (z:complexBall),ρ w z.val=(w•z).val)
  {κ:Type} {I:κ→ Set (Fin 7)} {V:κ→ Set C₂} (aO:∀k,V k⊆complexBall)
  (cZ:∀k,∀i∈I k,∀z∈V k,ρ (r7 i) z∈V k)
  (q5:∀z∈og ea dL A1 A2,∃k,z.val∈V k)
  (hV:∀k,(I k=range e1∧∀z:complexBall,z.val∈V k→z∈i6 ea A2) ∨
    (I k=range e2∧∀z:complexBall,z.val∈V k→z∈i6 dL A1) ∨
    (I k=range eE∧∀z:complexBall,z.val∈V k→z∈eB A1 A2)):
  OMA.aQ.bw r7 ρ
    (Subtype.val '' eU A1 A2 (av H1) (av H2) (av HE))
    (fQ (range e1) (range e2) (range eE) A1 A2 (av H1) (av H2) (av HE)
     (b9 e1 K1) (b9 e2 K2) (b9 eE KE)) I V:=by
 have P:=h.gl
 set Z:=eU A1 A2 (av H1) (av H2) (av HE)
 set G:=GG
 set A:=AA A1 A2
 let F:=fun b=>cond b (av H1) (av H2)
 have E0:=gn h.wE h.mE h.nE
 have r:∀w z (hz:z∈complexBall),ρ w z=(w•(⟨z,hz⟩:complexBall)).1:=fun w z hz=>hρ w ⟨z,hz⟩
 have hm:∀{w z} (hz:z∈complexBall),w•(⟨z,hz⟩:complexBall)∈Z →
  ρ w z∈Subtype.val '' Z:=fun hz h=>⟨_,h,(r _ _ hz).symm⟩
 have cv:∀i z,∃g∈G i,g•z∈F i:=by
  rintro(_ | _)
  exacts[gn h.w2 h.m2 h.n2,gn h.w1 h.m1 h.n1]
 have st:∀i z,(∀g∈G i,∀k≠i,g•z∉A k)→∃w∈G i,w•z∈Z:=
  fun i z hz=>by
  by_cases c:z∈Pc G A (some i)
  · obtain⟨g,hg,a⟩:=cv i z
    refine⟨g,hg,?_⟩
    have:=c g hg
    cases i
    exacts[.inr ⟨a,this⟩,.inl (.inl ⟨a,this⟩)]
  · obtain⟨g,hg,a⟩:∃g∈G i,g•z∉A i:=by simpa[Pc]using c
    obtain⟨e,he,b⟩:=E0 (g•z)
    refine⟨e*g,mul_mem (P.le i he) hg,.inl (.inr ?_)⟩
    rw[mul_smul]
    refine⟨b,eX.2 (P.dZ he fun k=>?_)⟩
    by_cases ki:k=i
    exacts[ki▸a,hz g hg k ki]
 have gl:∀f∈Z,∃a,f∈Pc G A a∧f∈a.elim (av HE) F:=by
  rintro f ((⟨a,b⟩ | ⟨a,b⟩) | ⟨a,b⟩)
  exacts[⟨some true,h.v1 f a b,a⟩,⟨none,eX.1 b,a⟩,⟨some false,h.v2 f a b,a⟩]
 exact
  {
    eD:=dj
    bl:=fun w z hz=>by
     rw[r _ _ hz]
     exact xW _
    ρ_one:=fun z hz=>by rw[r _ _ hz,one_smul]
    ρ_mul:=fun w w' z hz=>by rw[r _ _ hz,r w' _ hz,hρ,mul_smul]
    cN:=fun z hz=>by
     obtain⟨w,_ | i,ha⟩:=P.cover ⟨z,hz⟩
     · obtain⟨e,he,b⟩:=E0 (w•⟨z,hz⟩)
       exact⟨e*w,hm hz (by rw[mul_smul];exact .inl (.inr ⟨b,eX.2 (P.dZ he ha)⟩))⟩
     · obtain⟨g,-,b⟩:=st i _ fun g hg k hk c=>hk (P.eP k i _ c (ha g hg))
       exact⟨g*w,hm hz (by rwa[mul_smul])⟩
    fb:=by
     rintro _ ⟨f,hf,rfl⟩ w hw
     rw[hρ]at hw
     obtain⟨y,hy,e⟩:=hw
     rw[x3 e]at hy
     obtain⟨a,p,q⟩:=gl f hf
     obtain⟨b,p',q'⟩:=gl _ hy
     obtain⟨rfl,k⟩:=P.key p p'
     rcases a with _ | _ | _
     exacts[(go h.wE q k q').mem fun i hi=>⟨f,.inr (.inr ⟨⟨i,rfl⟩,q,eX.2 p,i,rfl,hi⟩),rfl⟩,
       (go h.w2 q k q').mem fun i hi=>⟨f,.inr (.inl ⟨⟨i,rfl⟩,q,by simpa[A]using p 1 (one_mem _),i,rfl,hi⟩),rfl⟩,
       (go h.w1 q k q').mem fun i hi=>⟨f,.inl ⟨⟨i,rfl⟩,q,by simpa[A]using p 1 (one_mem _),i,rfl,hi⟩,rfl⟩]
    desc:=fun k z hz=>by
     rcases hV k with⟨hI,c⟩ | ⟨hI,c⟩ | ⟨hI,c⟩<;>rw[hI]
     · exact(st true ⟨z,aO k hz⟩ fun g hg=>by
        rintro(_ | _) l
        exacts[c _ hz g hg,(l rfl).elim]).imp fun _=> .imp_right (hm _)
     · exact(st false ⟨z,aO k hz⟩ fun g hg=>by
        rintro(_ | _) l
        exacts[(l rfl).elim,c _ hz g hg]).imp fun _=> .imp_right (hm _)
     · obtain⟨w,a,b⟩:=E0 ⟨z,aO k hz⟩
       exact⟨w,a,hm _ (.inl (.inr ⟨b,eX.2 (P.dZ a (eX.1 (c _ hz)))⟩))⟩
    fk:=by
     rintro _ ⟨f,hf,rfl⟩
     obtain⟨_ | _ | _,p,-⟩:=gl f hf
     all_goals refine mem_iUnion.2 (q5 f ?_)
     exacts[.inl (.inl (eX.2 p)),.inr p,.inl (.inr p)]
    aO:=aO
    cZ:=cZ
    ka:=fun k j hj=>by
     refine eq_empty_of_forall_notMem ?_
     rintro _ ⟨hz,z,hw,rfl⟩
     change _∨_∨_ at hw
     have s1:=@nF j
     have s2:=@nG j
     rcases hV k with⟨hI,c⟩ | ⟨hI,c⟩ | ⟨hI,c⟩<;>rw[hI]at hj<;>have c:=c z hz
     iterate 2
       have:=c 1 (one_mem _)
       rw[one_smul]at this
       tauto
     rw[fW]at c
     tauto }
end OMA.aL
namespace OMA.aL
lemma gQ (f:Fin 7→ℤˣ):∃χ:W7 →* ℤˣ,∀i,χ (r7 i)=f i:=
 kG f (fun i=>xE (f i)) (fun _=>wF _ _)
lemma nM:∃c:W7 →* (Fin 7→ℤˣ),∀i,c (r7 i)=fun j=>if j=i then -1 else 1:=
 kG _ (fun _=>funext fun _=>xE _) (fun _=>wF _ _)
def c7:W7 →* (Fin 7→ℤˣ):=nM.choose
lemma gO (i:Fin 7):c7 (r7 i)=fun j=>if j=i then -1 else 1:=nM.choose_spec i
def ck:Subgroup W7:=c7.ker
instance vi:ck.Normal:=MonoidHom.normal_ker c7
instance vh:ck.FiniteIndex:=Subgroup.finiteIndex_ker c7
lemma nc {γ:W7} (h:γ∈ck):c7 γ=1:=h
lemma m9 (i:Fin 7):c7 (r7 i)≠1:=by
 rw[gO]
 revert i
 decide
lemma m8 {i j:Fin 7} (hij:i≠j):c7 (r7 i*r7 j)≠1:=by
 rw[map_mul,gO,gO]
 revert i j
 decide
lemma eM (χ:W7 →* ℤˣ) {γ:W7} (hγ:γ∈ck):χ γ=1:=by
 let ψ:(Fin 7→ℤˣ) →* ℤˣ:=
  {
   toFun:=fun v=>∏ i,if χ (r7 i)=-1 then v i else 1
   map_one':=by simp
   map_mul':=fun x y=>by
    rw[←Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _=>?_
    split_ifs<;>simp }
 have h1:χ=ψ.comp c7:=by
  refine(ei bE ew).toCoxeterSystem.ext_simple fun j=>?_
  change χ (r7 j)=∏ i,if χ (r7 i)=-1 then c7 (r7 j) i else 1
  rw[gO,Finset.prod_eq_single j (fun i _ h=>by simp[h]) (by simp)]
  rcases vN (χ (r7 j))with h | h<;>simp[h]
 rw[h1,MonoidHom.comp_apply,nc hγ,map_one]
end OMA.aL
namespace OMA.ap
open Matrix
open scoped ComplexConjugate
open Complex (normSq normSq_apply normSq_nonneg normSq_pos normSq_mk normSq_eq_norm_sq re_ofReal_mul mul_conj mul_conj')
abbrev M3:=Matrix (Fin 3) (Fin 3) ℂ
def cj (M:M3):M3:=M.map conj
def H:M3:=!![1,0,0;0,1,0;0,0,-1]
def s1:M3:=!![⟨85/13,185/104⟩,0,⟨0,-(697/104)⟩;0,-1,0;⟨0,697/104⟩,0,⟨85/13,-(185/104)⟩]
def s2:M3:=!![⟨41/9,0⟩,0,⟨0,-(40/9)⟩;0,⟨0,1⟩,0;⟨0,40/9⟩,0,⟨41/9,0⟩]
def s3:M3:=!![⟨85/13,-(185/104)⟩,0,⟨0,-(697/104)⟩;0,-1,0;⟨0,697/104⟩,0,⟨85/13,185/104⟩]
def num (M:M3) (i:Fin 3) (z:C₂):ℂ:=M i 0*z 0+M i 1*z 1+M i 2
def proj (M:M3) (z:C₂):C₂:=![num M 0 z/num M 2 z,num M 1 z/num M 2 z]
def pre (par:Bool) (z:C₂):C₂:=if par then(fun i=>conj (z i))else z
def cK (par:Bool) (M:M3):M3:=if par then cj M else M
def aE (M:M3) (par:Bool) (z:C₂):C₂:=proj M (pre par z)
lemma dE:ContDiff ℝ ∞ Complex.re:=Complex.reCLM.contDiff
lemma dP:ContDiff ℝ ∞ Complex.im:=Complex.imCLM.contDiff
lemma f7:ContDiff ℝ ∞ Complex.ofReal:=Complex.ofRealCLM.contDiff
lemma mem_ball_iff (z:C₂):z∈complexBall↔normSq (z 0)+normSq (z 1)<1:=by
 simp[complexBall,Fin.sum_univ_two,normSq_eq_norm_sq]
lemma isOpen_ball:IsOpen complexBall:=
 vL (f:=fun z:C₂=>∑ i:Fin 2,‖z i‖^2) (by fun_prop) vt
lemma e9 (M:M3) (z:C₂) (i:Fin 2):proj M z i=num M i.castSucc z/num M 2 z:=by
 fin_cases i<;>rfl
lemma e8 (par:Bool) {z:C₂} (hz:z∈complexBall):pre par z∈complexBall:=by
 rw[mem_ball_iff]at *
 cases par<;>simpa[pre]using hz
lemma kQ {M:M3} (hM:Mᴴ*H*M=H) (z:C₂):
  normSq (num M 0 z)+normSq (num M 1 z)-normSq (num M 2 z)
   = normSq (z 0)+normSq (z 1)-1:=by
 have e i j:conj (M 0 i)*M 0 j+conj (M 1 i)*M 1 j-conj (M 2 i)*M 2 j=H i j:=by
  rw[←hM]
  simp[mul_apply,Fin.sum_univ_three,H]
  ring
 apply Complex.ofReal_injective
 push_cast
 simp only[←mul_conj,num,map_add,map_mul]
 linear_combination (norm:=(simp[H];ring)) conj (z 0)*z 0*e 0 0+conj (z 0)*z 1*e 0 1
  + conj (z 0)*e 0 2+conj (z 1)*z 0*e 1 0+conj (z 1)*z 1*e 1 1+conj (z 1)*e 1 2
  + z 0*e 2 0+z 1*e 2 1+e 2 2
lemma eY {M:M3} (hM:Mᴴ*H*M=H) {z:C₂} (hz:z∈complexBall):num M 2 z≠0:=by
 intro h
 have h1:=kQ hM z
 rw[mem_ball_iff]at hz
 rw[h,map_zero]at h1
 linarith[normSq_nonneg (num M 0 z),normSq_nonneg (num M 1 z)]
lemma mX {M:M3} (hM:Mᴴ*H*M=H) (par:Bool) {z:C₂} (hz:z∈complexBall):
  aE M par z∈complexBall:=by
 have hz:=e8 par hz
 have h1:=kQ hM (pre par z)
 have h2:=normSq_pos.mpr (eY hM hz)
 rw[mem_ball_iff]at *
 simp only[aE,e9,wL]
 rw[←x6,wT h2]
 linarith!
lemma tZ (M:M3) {N:M3} {z:C₂} (h:num N 2 z≠0):
  proj (M*N) z=proj M (proj N z):=by
 have k i:num M i (proj N z)=num (M*N) i z/num N 2 z:=by
  change M i 0*(num N 0 z/num N 2 z)+M i 1*(num N 1 z/num N 2 z)+M i 2=_
  field_simp
  simp[num,mul_apply,Fin.sum_univ_three]
  ring
 ext i
 simp only[e9,k,vJ h]
lemma pa (M:M3) (i:Fin 3) (z:C₂):conj (num M i z)=num (cj M) i (pre true z):=by
 simp[num,cj,pre]
lemma tY (par:Bool) (N:M3) (z:C₂):pre par (proj N z)=proj (cK par N) (pre par z):=by
 cases par
 · rfl
 · ext i
   change conj _=_
   rw[e9,xr,pa,pa,←e9]
   rfl
lemma kr (par:Bool) {N:M3} (hN:Nᴴ*H*N=H):
   (cK par N)ᴴ*H*cK par N=H:=by
 cases par
 · exact hN
 · have h:=vr cj hN
   have hH:cj H=H:=by
    ext i j
    fin_cases i<;>fin_cases j<;>simp[cj,H]
   simp only[cj,Matrix.map_mul]at h hH
   rw[hH]at h
   exact h
lemma iJ (M:M3) {N:M3} (hN:Nᴴ*H*N=H) (p q:Bool) {z:C₂}
  (hz:z∈complexBall):
  aE M p (aE N q z)=aE (M*cK p N) (xor p q) z:=by
 have e:pre p (pre q z)=pre (xor p q) z:=by cases p<;>cases q<;>simp[pre]
 unfold aE
 rw[tY,e,←tZ]
 exact eY (kr p hN) (e8 _ hz)
lemma kl (M:M3) {k:ℂ} (hk:k≠0) (par:Bool) (z:C₂):
  aE (k•M) par z=aE M par z:=by
 simp[aE,proj,num,v9,←mul_add,xX _ _ hk]
lemma mY (z:C₂):aE 1 false z=z:=by
 ext i
 fin_cases i<;>simp[aE,proj,num,pre]
lemma jA {M:M3} (hM:Mᴴ*H*M=H):ContDiffOn ℂ ω (proj M) complexBall:=by
 refine xx.2 fun i=>?_
 simp only[e9,num]
 exact .div (by fun_prop) (by fun_prop) fun z=>eY hM
lemma rn {M:M3} (hM:Mᴴ*H*M=H):
 ContDiffOn ℂ ω (aE M false) complexBall:=jA hM
lemma mZ {M:M3} (hM:Mᴴ*H*M=H) (par:Bool):
   ContDiffOn ℝ ∞ (aE M par) complexBall:=by
 refine(((jA hM).restrict_scalars ℝ).of_le le_top).comp ?_ fun z=>e8 par
 cases par
 · exact contDiffOn_id
 · exact(contDiff_pi.2 fun i=>Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i)).contDiffOn
def lz (q v:Fin 3→ℝ):ℝ:=q 0*v 0+q 1*v 1-q 2*v 2
def hom (q v:Fin 3→ℝ) (i:Fin 3):ℂ:=⟨q i,v i⟩
def aJ (q v:Fin 3→ℝ):C₂:=![hom q v 0/hom q v 2,hom q v 1/hom q v 2]
def QQ (z:C₂):ℂ:=1-z 0^2-z 1^2
def hx (z:C₂):Fin 3→ℂ:=![z 0,z 1,1]
def mu (z:C₂) (i:Fin 3):ℝ:=(hx z i*conj (QQ z)).re+‖QQ z‖*(hx z i).re
def ak (z:C₂) (i:Fin 3):ℝ:=mu z i/sqrt (mu z 2^2-mu z 0^2-mu z 1^2)
lemma jc {q:Fin 3→ℝ} (h:0<q 2) (v):hom q v 2≠0:=
 fun e=>h.ne' (vr Complex.re e)
lemma oI {q v:Fin 3→ℝ} (h1:lz q q=-1) (h3:lz v v<1) (hq:0<q 2):
  aJ q v∈complexBall:=by
 rw[mem_ball_iff]
 simp only[aJ,cons_val_zero,cons_val_one,wL]
 rw[←x6,wT (normSq_pos.mpr (jc hq v))]
 simp only[hom,normSq_mk,lz]at *
 linarith
lemma eR {z:C₂} (hz:z∈complexBall):
   ∃q v:Fin 3→ℝ,lz q q=-1∧lz q v=0∧0≤lz v v∧lz v v<1∧0<q 2∧aJ q v=z:=by
 rw[mem_ball_iff]at hz
 set D:=1-(normSq (z 0)+normSq (z 1))with hD
 have D0:0<D:=by linarith
 have hn:D≤‖QQ z‖:=by
   have:=norm_sub_norm_le (1-z 0^2) (z 1^2)
   have:=norm_sub_norm_le 1 (z 0^2)
   simp only[norm_pow,norm_one,←normSq_eq_norm_sq]at *
   unfold QQ
   linarith
 have hQ:‖QQ z‖^2=(QQ z).re^2+(QQ z).im^2:=by
   rw[←normSq_eq_norm_sq,normSq_apply]
   ring
 have hre:0<(QQ z).re:=by
   simp only[normSq_apply]at hz
   simp[QQ,vX]
   nlinarith[wg (z 0).im,wg (z 1).im]
 set n:=‖QQ z‖
 have n0:0<n:=D0.trans_le hn
 obtain⟨t,t0,h2⟩:∃t,0<t∧t*n*(n+D)=2:=⟨2/(n*(n+D)),by positivity,by field_simp⟩
 obtain⟨k,hk,k0⟩:∃k:ℂ,k^2=t*conj (QQ z)∧0<k.re:=by
   obtain⟨k,hk⟩:=IsAlgClosed.exists_pow_nat_eq (t*conj (QQ z)) two_pos
   have h:=vr Complex.re hk
   simp[vX]at h
   rcases lt_trichotomy k.re 0 with h1 | h1 | h1
   · exact⟨-k,by rw[wC,hk],by simpa⟩
   · nlinarith[mul_pos t0 hre,wg k.im]
   · exact⟨k,hk,h1⟩
 have r:=vr Complex.re hk
 have i:=vr Complex.im hk
 have hN:k.re^2+k.im^2=t*n:=by
   refine(sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
   simp[vX]at r i
   linear_combination (k.re^2-k.im^2+t*(QQ z).re)*r+(2*k.re*k.im-t*(QQ z).im)*i-t^2*hQ
 have a:k.re^2-k.im^2=t*(QQ z).re:=by simpa[vX]using r
 have b:2*k.re*k.im=-(t*(QQ z).im):=by
   simp[vX]at i
   linarith
 have c:(k.re^2-k.im^2)*(QQ z).re-2*k.re*k.im*(QQ z).im=t*n^2:=by
   rw[a,b,hQ]
   ring
 have d:(k.re^2-k.im^2)*(QQ z).im+2*k.re*k.im*(QQ z).re=0:=by
   rw[a,b]
   ring
 have e:(k.re^2+k.im^2)*(1-(normSq (z 0)+normSq (z 1)))=t*n*D:=by rw[hN]
 simp only[normSq_apply]at e
 simp[QQ,vX]at c d
 refine⟨fun i=>(k*hx z i).re,fun i=>(k*hx z i).im,?_,?_,?_,?_,by simpa[hx],?_⟩
 · simp[lz,hx]
   linarith only [c,e,h2]
 · simp[lz,hx]
   linear_combination -d/2
 · have:0≤t*n*(n-D):=by
     have:=sub_nonneg.2 hn
     positivity
   simp[lz,hx]
   linarith only [this,c,e]
 · have:0<t*n*D:=by positivity
   simp[lz,hx]
   linarith only [this,c,e,h2]
 · have hk0:k≠0:=by
     rintro rfl
     simp at k0
   ext i
   fin_cases i
   · exact(xX _ _ hk0).trans (div_one _)
   · exact(xX _ _ hk0).trans (div_one _)
def aD (n q:Fin 3→ℝ):Fin 3→ℝ:=fun i=>q i-2*lz n q*n i
lemma ed {n:Fin 3→ℝ} (hn:lz n n=1) (n' q:Fin 3→ℝ):
  lz n' (aD n q)=lz n' q-2*lz n n'*lz n q:=by
 simp only[lz,aD]
 ring
lemma cU {n:Fin 3→ℝ} (hn:lz n n=1) (q v:Fin 3→ℝ):
  lz (aD n q) (aD n v)=lz q v:=by
 simp only[lz,aD]at *
 linear_combination (4*(n 0*q 0+n 1*q 1-n 2*q 2)*(n 0*v 0+n 1*v 1-n 2*v 2))*hn
def ao (n:Fin 3→ℝ):M3:=
 !![(1-2*n 0*n 0:ℝ),(-2*n 0*n 1:ℝ),(2*n 0*n 2:ℝ);
  (-2*n 1*n 0:ℝ),(1-2*n 1*n 1:ℝ),(2*n 1*n 2:ℝ);
  (-2*n 2*n 0:ℝ),(-2*n 2*n 1:ℝ),(1+2*n 2*n 2:ℝ)]
lemma pb (n q v:Fin 3→ℝ) (i:Fin 3) (z:C₂) (k:ℂ) (h0:hom q v 0=k*z 0)
  (h1:hom q v 1=k*z 1) (h2:hom q v 2=k):
  k*num (ao n) i z=hom (aD n q) (aD n v) i:=by
 have e':hom (aD n q) (aD n v) i=hom q v i
   - 2*(n 0*hom q v 0+n 1*hom q v 1-n 2*hom q v 2)*n i:=by
  apply vo<;>simp[hom,aD,lz]<;>ring
 rw[e']
 fin_cases i<;>simp[num,ao,h0,h1,h2]<;>ring
lemma ro {n q v:Fin 3→ℝ} (hq:hom q v 2≠0) (par:Bool):
  aE (ao n) par (aJ q v)=aJ (aD n q) (aD n (if par then -v else v)):=by
 set v':=if par then -v else v with hv'
 have hc i:hom q v' i=if par then conj (hom q v i)else hom q v i:=by
  cases par<;>simp[hv',hom,Complex.ext_iff]
 have hq':hom q v' 2≠0:=by
  rw[hc]
  cases par<;>simpa
 have hp (i:Fin 2):hom q v' i.castSucc=hom q v' 2*pre par (aJ q v) i:=by
  rw[wF,←wy hq',hc,hc]
  cases par<;>fin_cases i<;>simp[pre,aJ]
 have k i:=pb n q v' i _ _ (hp 0) (hp 1) rfl
 ext i
 rw[aE,e9,←xX _ _ hq',k,k]
 fin_cases i<;>rfl
lemma ld (z:C₂) (i:Fin 3):mu z i=(hx z i*(conj (QQ z)+‖QQ z‖)).re:=by
 rw[mu,mul_add,yX,wF (hx z i) ‖QQ z‖,re_ofReal_mul]
lemma kV {q v:Fin 3→ℝ} (h1:lz q q=-1) (h2:lz q v=0) (h3:0≤lz v v)
  (hq:0<q 2):∃c:ℝ,0<c∧(∀i,hx (aJ q v) i*(conj (QQ (aJ q v))+‖QQ (aJ q v)‖) =
     c*hom q v i)∧mu (aJ q v) 2^2-mu (aJ q v) 0^2-mu (aJ q v) 1^2=c^2:=by
 have hk:=jc hq v
 set k:=hom q v 2 with hkd
 have hx' i:hom q v i=hx (aJ q v) i*k:=by
  fin_cases i
  · exact(vx _ hk).symm
  · exact(vx _ hk).symm
  · exact(wO k).symm
 have hR:0<1+lz v v:=by linarith
 have hQ:QQ (aJ q v)=(1+lz v v:ℝ)/k^2:=by
  rw[wU (xf 2 hk)]
  have e:QQ (aJ q v)*k^2=k^2-hom q v 0^2-hom q v 1^2:=by
    rw[hx' 0,hx' 1,QQ]
    simp[hx]
    ring
  rw[e,hkd]
  unfold lz at *
  apply vo<;>simp[hom,vX]<;>linarith
 have hkr:k+conj k=(2*q 2:ℝ):=by
  rw[Complex.add_conj]
  rfl
 have hkc:conj k≠0:=by simpa
 have hc:0<2*(1+lz v v)*q 2/‖k‖^4:=by positivity
 have h i:hx (aJ q v) i*(conj (QQ (aJ q v))+‖QQ (aJ q v)‖) =
    (2*(1+lz v v)*q 2/‖k‖^4:ℝ)*hom q v i:=by
  have e:(‖k‖:ℂ)^4=(k*conj k)^2:=by
    rw[mul_conj']
    ring
  rw[hQ,hx' i,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le,xr,map_pow,
    Complex.conj_ofReal]
  push_cast at *
  rw[e,←mul_conj']
  field_simp
  linear_combination hx (aJ q v) i*(1+(lz v v:ℂ))*hkr
 refine⟨_,hc,h,?_⟩
 simp only[ld,h,re_ofReal_mul]
 unfold lz at h1
 simp only[hom]
 linear_combination -(2*(1+lz v v)*q 2/‖k‖^4)^2*h1
lemma dD {q v:Fin 3→ℝ} (h1:lz q q=-1) (h2:lz q v=0) (h3:0≤lz v v) (hq:0<q 2):
  ak (aJ q v)=q:=by
 obtain⟨c,hc,h,e⟩:=kV h1 h2 h3 hq
 funext i
 rw[ak,e,Real.sqrt_sq hc.le,ld,h,re_ofReal_mul]
 exact xs _ hc.ne'
end OMA.ap
namespace OMA.af
open OMA.ap
open Real Metric Matrix
open scoped ComplexConjugate
open Complex (normSq normSq_apply mk_eq_add_mul_I normSq_nonneg normSq_pos normSq_mk normSq_eq_norm_sq normSq_mul normSq_conj normSq_ofReal conj_conj conj_ofReal mul_re mul_im)
structure af (V:Set C₂) (O:Set ℂ) (c D:C₂→ℂ) (φ:ℂ→ C₂) (Ψ:ℂ× ℂ→ C₂):Prop where
 cw:IsOpen V
 aO:V⊆complexBall
 bQ:IsOpen O
 de:ContDiffOn ℝ ∞ c V
 aY:∀z∈V,c z∈O
 cH:ContDiffOn ℝ ∞ φ O
 be:∀ζ∈O,φ ζ∈V
 bH:∀ζ∈O,c (φ ζ)=ζ
 dI:ContDiffOn ℝ ∞ D V
 dH:∀z∈V,D z∈ball (0:ℂ) 1
 fF:ContDiffOn ℝ ∞ Ψ (O×ˢ ball (0:ℂ) 1)
 cP:∀ζ∈O,∀d∈ball (0:ℂ) 1,Ψ (ζ,d)∈V
 eo:∀z∈V,Ψ (c z,D z)=z
 cS:∀ζ∈O,∀d∈ball (0:ℂ) 1,c (Ψ (ζ,d))=ζ
 ep:∀ζ∈O,∀d∈ball (0:ℂ) 1,D (Ψ (ζ,d))=d
lemma af.mk' {V:Set C₂} {O:Set ℂ} {c D:C₂→ℂ} {φ:ℂ→ C₂} {Ψ:ℂ× ℂ→ C₂}
  (h1:IsOpen V) (h2:V⊆complexBall) (h3:IsOpen O) (h4:ContDiffOn ℝ ∞ c V)
  (h5:∀z∈V,c z∈O) (h6:ContDiffOn ℝ ∞ D V)
  (h7:∀z∈V,D z∈ball (0:ℂ) 1)
  (h8:ContDiffOn ℝ ∞ Ψ (O×ˢ ball (0:ℂ) 1))
  (h9:∀ζ∈O,∀d∈ball (0:ℂ) 1,Ψ (ζ,d)∈V)
  (h10:∀z∈V,Ψ (c z,D z)=z)
  (h11:∀ζ∈O,∀d∈ball (0:ℂ) 1,c (Ψ (ζ,d))=ζ)
  (h12:∀ζ∈O,∀d∈ball (0:ℂ) 1,D (Ψ (ζ,d))=d)
  (h13:∀ζ,φ ζ=Ψ (ζ,0)):af V O c D φ Ψ:=by
 have h0:(0:ℂ)∈ball (0:ℂ) 1:=Metric.mem_ball_self one_pos
 obtain rfl:φ=fun ζ=>Ψ (ζ,0):=funext h13
 exact⟨h1,h2,h3,h4,h5,h8.comp (by fun_prop) fun ζ hζ=>⟨hζ,h0⟩,fun ζ hζ=>h9 ζ hζ 0 h0,
  fun ζ hζ=>h11 ζ hζ 0 h0,h6,h7,h8,h9,h10,h11,h12⟩
lemma dU {ζ:ℂ}:ζ∈ball (0:ℂ) 1↔normSq ζ<1:=by
 rw[mem_ball_zero_iff,normSq_eq_norm_sq,sq_lt_one_iff₀ (norm_nonneg ζ)]
def DC (z:C₂):ℂ:=((√(1-normSq (z 0)))⁻¹:ℝ)•z 1
def bO (p:ℂ× ℂ):C₂:=![p.1,√(1-normSq p.1)•p.2]
lemma pm {O:Set ℂ} (hO:IsOpen O) (hO1:∀ζ∈O,normSq ζ<1):
   af {z | z∈complexBall∧z 0∈O} O (fun z=>z 0) DC (fun ζ=>bO (ζ,0)) bO:=by
 have p ζ (hζ:ζ∈O):0<1-normSq ζ:=sub_pos.2 (hO1 ζ hζ)
 have q ζ (hζ:ζ∈O):=(sqrt_pos.2 (p ζ hζ)).ne'
 have:=dE
 have:=dP
 have hs:ContDiffOn ℝ ∞ (fun ζ:ℂ=>√(1-normSq ζ)) O:=by
   simp only[normSq_apply]at *
   exact .sqrt (by fun_prop) fun ζ hζ=>(p ζ hζ).ne'
 refine af.mk' (isOpen_ball.inter (hO.preimage (xt 0))) (fun z hz=>hz.1) hO
   (by fun_prop) (fun z hz=>hz.2) ?_ ?_ (xx.2 (yp.2 ⟨contDiff_fst.contDiffOn,
     (hs.comp (yY (s:=O×ˢ ball 0 1)) fun p hp=>hp.1).smul contDiffOn_snd⟩)) ?_ ?_ (fun ζ _ d _=>rfl) ?_ (fun ζ=>rfl)
 · exact((hs.comp (f:=fun z:C₂=>z 0) (by fun_prop) fun z hz=>hz.2).inv fun z hz=>q _ hz.2).smul (by fun_prop)
 · intro z hz
   have h1:=(mem_ball_iff z).1 hz.1
   have h2:=p _ hz.2
   rw[dU,DC,xS,normSq_mul,normSq_ofReal,←mul_inv,
     mul_self_sqrt h2.le,inv_mul_lt_one₀ h2]
   linarith
 · intro ζ hζ d hd
   have h2:=p _ hζ
   refine⟨(mem_ball_iff _).2 ?_,hζ⟩
   change normSq ζ+normSq (√(1-normSq ζ)•d)<1
   rw[xS,normSq_mul,normSq_ofReal,mul_self_sqrt h2.le]
   nlinarith[dU.1 hd]
 · intro z hz
   funext i
   fin_cases i
   · rfl
   · exact smul_inv_smul₀ (q _ hz.2) _
 · exact fun ζ hζ d _=>inv_smul_smul₀ (q _ hζ) _
def aa (w:ℂ):Fin 3→ℝ:=
 ![2*w.re/(1-normSq w),2*w.im/(1-normSq w),
  (1+normSq w)/(1-normSq w)]
def bM (q:Fin 3→ℝ):ℂ:=⟨q 0/(1+q 2),q 1/(1+q 2)⟩
def bi (q:Fin 3→ℝ) (e:ℂ):Fin 3→ℝ:=
 ![e.re+(q 0*e.re+q 1*e.im)/(1+q 2)*q 0,
  e.im+(q 0*e.re+q 1*e.im)/(1+q 2)*q 1,q 0*e.re+q 1*e.im]
def io (q v:Fin 3→ℝ):ℂ:=
 ⟨v 0-v 2/(1+q 2)*q 0,v 1-v 2/(1+q 2)*q 1⟩
lemma gN {q:Fin 3→ℝ} (h1:lz q q=-1) (hq:0<q 2) (e:ℂ):lz q (bi q e)=0 ∧
   lz (bi q e) (bi q e)=normSq e:=by
 have h:1+q 2≠0:=by linarith
 unfold lz at h1
 constructor<;>simp only[lz,bi,cons_val_zero,cons_val_one,cons_val,normSq_apply]
   <;> field_simp
 · linear_combination (q 0*e.re+q 1*e.im)*h1
 · linear_combination (q 0*e.re+q 1*e.im)^2*h1
lemma m7 {q v:Fin 3→ℝ} (h1:lz q q=-1) (h2:lz q v=0) (hq:0<q 2):
  bi q (io q v)=v:=by
 have h:1+q 2≠0:=by linarith
 unfold lz at h1 h2
 have h3:q 0*(v 0-v 2/(1+q 2)*q 0)+q 1*(v 1-v 2/(1+q 2)*q 1)=v 2:=by
  field_simp
  linear_combination (1+q 2)*h2-v 2*h1
 funext i
 fin_cases i<;>simp[bi,io,h3]
lemma bz {w:ℂ} (hw:normSq w<1):lz (aa w) (aa w)=-1:=by
 have h:(1-normSq w)≠0:=by linarith
 simp only[lz,aa,cons_val_zero,cons_val_one,cons_val]
 field_simp
 rw[normSq_apply];ring
lemma bC {w:ℂ} (hw:normSq w<1):0<aa w 2:=by
 simp only[aa,cons_val]
 exact yj (by linarith[normSq_nonneg w]) (by linarith)
lemma fD {w:ℂ} (hw:normSq w<1):bM (aa w)=w:=by
 have h:(1-normSq w)≠0:=by linarith
 have h1:1+(1+normSq w)/(1-normSq w)=2/(1-normSq w):=by
   field_simp;ring
 apply vo
 · simp only[bM,aa,cons_val_zero,cons_val]
   rw[h1];field_simp
 · simp only[bM,aa,cons_val_one,cons_val]
   rw[h1];field_simp
lemma lk {q:Fin 3→ℝ} (h1:lz q q=-1) (hq:0<q 2):
  normSq (bM q)=(q 2-1)/(1+q 2):=by
 have h:1+q 2≠0:=by linarith
 unfold lz at h1
 simp only[bM,normSq_mk]
 field_simp
 linear_combination h1
lemma jB {q:Fin 3→ℝ} (h1:lz q q=-1) (hq:0<q 2):normSq (bM q)<1:=by
 rw[lk h1 hq,wT]<;>linarith
lemma dN {q:Fin 3→ℝ} (h1:lz q q=-1) (hq:0<q 2):aa (bM q)=q:=by
 have h:1+q 2≠0:=by linarith
 have h2:1-normSq (bM q)=2/(1+q 2):=by
   rw[lk h1 hq];field_simp;ring
 have h3:1+normSq (bM q)=2*q 2/(1+q 2):=by
   rw[lk h1 hq];field_simp;ring
 funext i
 fin_cases i
 · change 2*(q 0/(1+q 2))/(1-normSq (bM q))=q 0
   rw[h2];field_simp
 · change 2*(q 1/(1+q 2))/(1-normSq (bM q))=q 1
   rw[h2];field_simp
 · change(1+normSq (bM q))/(1-normSq (bM q))=q 2
   rw[h2,h3];field_simp
def vR (z:C₂) (i:Fin 3):ℝ:=
 (hx z i*(conj (QQ z)+(‖QQ z‖:ℂ))).im /
  √(mu z 2^2-mu z 0^2-mu z 1^2)
lemma qb {q v:Fin 3→ℝ} (h1:lz q q=-1) (h2:lz q v=0) (h3:0≤lz v v)
  (hq:0<q 2):vR (aJ q v)=v:=by
 obtain⟨c,hc,h,e⟩:=kV h1 h2 h3 hq
 funext i
 rw[vR,e,sqrt_sq hc.le,h,Complex.im_ofReal_mul]
 exact xs _ hc.ne'
lemma jC {z:C₂} (hz:z∈complexBall):
  0<mu z 2^2-mu z 0^2-mu z 1^2∧QQ z≠0:=by
 obtain⟨q,v,h1,h2,h3,h4,h5,rfl⟩:=eR hz
 obtain⟨c,hc,-,e⟩:=kV h1 h2 h3 h5
 have:0<c^2:=by positivity
 exact⟨by rwa[e],fun h=>by simp[mu,h]at e;linarith⟩
lemma mM (i:Fin 3):ContDiffOn ℝ ∞
  (fun z:C₂=>hx z i*(conj (QQ z)+(‖QQ z‖:ℂ))) complexBall:=by
 have hQ:ContDiff ℝ ∞ QQ:=by
  unfold QQ
  fun_prop
 have hh:ContDiff ℝ ∞ (fun z:C₂=>hx z i):=by
  fin_cases i<;>simp[hx]<;>fun_prop
 exact hh.contDiffOn.mul ((Complex.conjCLE.contDiff.comp hQ).contDiffOn.add
  (f7.comp_contDiffOn (hQ.contDiffOn.norm ℝ fun z hz=>(jC hz).2)))
lemma jm (i:Fin 3):ContDiffOn ℝ ∞ (fun z:C₂=>mu z i) complexBall:=
 (dE.comp_contDiffOn (mM i)).congr fun z _=>ld z i
lemma pz:ContDiffOn ℝ ∞
  (fun z:C₂=>√(mu z 2^2-mu z 0^2-mu z 1^2)) complexBall:=
 ((
  ((jm 2).pow 2).sub ((jm 0).pow 2)).sub ((jm 1).pow 2)).sqrt
  fun z hz=>(jC hz).1.ne'
lemma d7 (i:Fin 3):ContDiffOn ℝ ∞ (fun z:C₂=>ak z i) complexBall:=
 (jm i).div pz (fun z hz=>(sqrt_pos.2 (jC hz).1).ne')
lemma jF (i:Fin 3):ContDiffOn ℝ ∞ (fun z:C₂=>vR z i) complexBall:=
 (Complex.imCLM.contDiff.comp_contDiffOn (mM i)).div pz
  (fun z hz=>(sqrt_pos.2 (jC hz).1).ne')
def cR (z:C₂):ℂ:=bM (ak z)
def DR (z:C₂):ℂ:=io (ak z) (vR z)
def aw (p:ℂ× ℂ):C₂:=aJ (aa p.1) (bi (aa p.1) p.2)
lemma dW {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s:Set E} {f g:E→ℝ}
  (hf:ContDiffOn ℝ ∞ f s) (hg:ContDiffOn ℝ ∞ g s):
  ContDiffOn ℝ ∞ (fun x=>(⟨f x,g x⟩:ℂ)) s:=by
 have:=f7
 simp only[mk_eq_add_mul_I]
 fun_prop
lemma cT {z:C₂} (hz:z∈complexBall):
  lz (ak z) (ak z)=-1∧lz (ak z) (vR z)=0∧0<ak z 2∧lz (vR z) (vR z)<1 ∧
   aJ (ak z) (vR z)=z:=by
 obtain⟨q,v,h1,h2,h3,h4,h5,rfl⟩:=eR hz
 rw[dD h1 h2 h3 h5,qb h1 h2 h3 h5]
 exact⟨h1,h2,h5,h4,rfl⟩
lemma po {O:Set ℂ} (hO:IsOpen O) (hO1:∀ζ∈O,normSq ζ<1):
   af {z | z∈complexBall∧cR z∈O} O cR DR (fun ζ=>aw (ζ,0)) aw:=by
 have hd:∀z∈complexBall,1+ak z 2≠0:=fun z hz=>by
   linarith[(cT hz).2.2.1]
 have hcs:ContDiffOn ℝ ∞ cR complexBall:=
   dW ((d7 0).div (vu.add (d7 2)) hd)
     ((d7 1).div (vu.add (d7 2)) hd)
 have hDs:ContDiffOn ℝ ∞ DR complexBall:=
   dW ((jF 0).sub (((jF 2).div (vu.add (d7 2)) hd).mul
      (d7 0)))
     ((
      jF 1).sub (((jF 2).div (vu.add (d7 2)) hd).mul
      (d7 1)))
 have hball:=isOpen_ball
 have hsub:{z | z∈complexBall∧cR z∈O}⊆complexBall:=fun z hz=>hz.1
 have key:∀ζ∈O,∀d∈ball (0:ℂ) 1,ak (aw (ζ,d))=aa ζ ∧
     vR (aw (ζ,d))=bi (aa ζ) d∧aw (ζ,d)∈complexBall:=by
   intro ζ hζ d hd
   have h1:=bz (hO1 ζ hζ)
   have h2:=bC (hO1 ζ hζ)
   have h3:0≤lz (bi (aa ζ) d) (bi (aa ζ) d):=by
     rw[(gN h1 h2 d).2];exact normSq_nonneg d
   refine⟨dD h1 (gN h1 h2 d).1 h3 h2,qb h1 (gN h1 h2 d).1 h3 h2,
     oI h1 ?_ h2⟩
   rw[(gN h1 h2 d).2];exact dU.1 hd
 refine af.mk' (hcs.continuousOn.isOpen_inter_preimage hball hO) hsub hO (hcs.mono hsub)
   (fun z hz=>hz.2) (hDs.mono hsub) ?_ ?_ ?_ ?_ ?_ ?_ (fun ζ=>rfl)
 · intro z hz
   obtain⟨h1,h2,h3,h4,h5⟩:=cT hz.1
   rw[dU,←(gN h1 h3 (DR z)).2,DR,m7 h1 h2 h3]
   exact h4
 · have hw:∀p∈O×ˢ ball (0:ℂ) 1,1-normSq p.1≠0:=fun p hp=>by
     linarith[hO1 _ hp.1]
   have:=dE
   have:=dP
   simp only[normSq_apply]at hw
   have r3:ContDiff ℝ ∞ (fun p:ℂ× ℂ=>p.2.re):=by fun_prop
   have r4:ContDiff ℝ ∞ (fun p:ℂ× ℂ=>p.2.im):=by fun_prop
   have qs i:ContDiffOn ℝ ∞ (fun p:ℂ× ℂ=>aa p.1 i) (O×ˢ ball (0:ℂ) 1):=by
     simp only[aa,normSq_apply]
     fin_cases i<;>exact .div (by fun_prop) (by fun_prop) hw
   have q0:=qs 0
   have q1:=qs 1
   have q2:=qs 2
   have hp2:∀p∈O×ˢ ball (0:ℂ) 1,1+aa p.1 2≠0:=fun p hp=>by
     linarith[bC (hO1 _ hp.1)]
   have s2:ContDiffOn ℝ ∞ (fun p:ℂ× ℂ=>bi (aa p.1) p.2 2)
      (O×ˢ ball (0:ℂ) 1):=(q0.mul r3.contDiffOn).add (q1.mul r4.contDiffOn)
   have s0:ContDiffOn ℝ ∞ (fun p:ℂ× ℂ=>bi (aa p.1) p.2 0)
      (O×ˢ ball (0:ℂ) 1):=
     r3.contDiffOn.add ((s2.div (vu.add q2) hp2).mul q0)
   have s1:ContDiffOn ℝ ∞ (fun p:ℂ× ℂ=>bi (aa p.1) p.2 1)
      (O×ˢ ball (0:ℂ) 1):=
     r4.contDiffOn.add ((s2.div (vu.add q2) hp2).mul q1)
   have hne:∀p∈O×ˢ ball (0:ℂ) 1,hom (aa p.1) (bi (aa p.1) p.2) 2≠0:=
     fun p hp h=>(bC (hO1 _ hp.1)).ne' (vr Complex.re h)
   refine xx.2 (fun i=>?_)
   fin_cases i
   · exact((dW q0 s0).mul ((dW q2 s2).inv hne)).congr (fun p _=>wH _ _)
   · exact((dW q1 s1).mul ((dW q2 s2).inv hne)).congr (fun p _=>wH _ _)
 · intro ζ hζ d hd
   obtain⟨h1,-,h3⟩:=key ζ hζ d hd
   refine⟨h3,?_⟩
   rw[cR,h1,fD (hO1 ζ hζ)];exact hζ
 · intro z hz
   obtain⟨h1,h2,h3,h4,h5⟩:=cT hz.1
   change aJ (aa (bM (ak z))) (bi (aa (bM (ak z))) (io (ak z) (vR z)))=z
   rw[dN h1 h3,m7 h1 h2 h3,h5]
 · intro ζ hζ d hd
   rw[cR,(key ζ hζ d hd).1,fD (hO1 ζ hζ)]
 · intro ζ hζ d hd
   rw[DR,(key ζ hζ d hd).1,(key ζ hζ d hd).2.1]
   apply vo<;>simp[io,bi]
end OMA.af
namespace OMA.aQ
section
variable {ι W:Type} [Group W] {κ:Type}
lemma tW {s:ι→ W} {ρ:W→ C₂→ C₂} {I:κ→ Set ι} {V:κ→ Set C₂}
  {O:κ→ Set ℂ} {c D:κ→ C₂→ℂ} {φ:κ→ℂ→ C₂} {Ψ:κ→ℂ× ℂ→ C₂}
  {τ:κ→ι→ℂ→ℂ} (bV:∀w,ContDiffOn ℝ ∞ (ρ w) complexBall)
  (hP:∀k,OMA.af.af (V k) (O k) (c k) (D k) (φ k) (Ψ k))
  (cZ:∀k,∀i∈I k,∀z∈V k,ρ (s i) z∈V k)
  (fG:∀k,∀i∈I k,∀z∈V k,c k (ρ (s i) z)=τ k i (c k z))
  (iq:∀k,∀i∈I k,∀ζ∈O k,φ k (τ k i ζ)=ρ (s i) (φ k ζ))
  (jM:∀k,∀i∈I k,DifferentiableOn ℂ (fun ζ=>conj (τ k i ζ)) (O k))
  (g9:∀k l,k≠l→∀z∈V k,z∈V l→φ k (c k z)=φ l (c l z))
  (ju:∀k l,k≠l →
    DifferentiableOn ℂ (fun ζ=>c l (φ k ζ)) {ζ | ζ∈O k∧φ k ζ∈V l})
  (jv:∀k l,k≠l→∀z∈V k,φ k (c k z)∈V l→z∈V l):
  eb s ρ I V O c D φ Ψ τ where
 bV:=bV
 cw k:=(hP k).cw
 bQ k:=(hP k).bQ
 de k:=(hP k).de
 aY k:=(hP k).aY
 cH k:=(hP k).cH
 be k:=(hP k).be
 bH k:=(hP k).bH
 dI k:=(hP k).dI
 dH k:=(hP k).dH
 fF k:=(hP k).fF
 cP k:=(hP k).cP
 eo k:=(hP k).eo
 cS k:=(hP k).cS
 ep k:=(hP k).ep
 fG:=fG
 iq:=iq
 u9 k i hi ζ hζ:=by
  have h1:=(hP k).be ζ hζ
  have h2:=fG k i hi _ h1
  rw[(hP k).bH ζ hζ]at h2
  rw[←h2]
  exact(hP k).aY _ (cZ k i hi _ h1)
 jM:=jM
 g9 k l z hk hl:=by
  by_cases h:k=l
  · subst h
    rfl
  · exact g9 k l h z hk hl
 ju k l:=by
  by_cases h:k=l
  · subst h
    exact differentiableOn_id.congr fun ζ hζ=>(hP k).bH ζ hζ.1
  · exact ju k l h
 jv k l z hk hl:=by
  by_cases h:k=l
  · subst h
    exact hk
  · exact jv k l h z hk hl
end
end OMA.aQ
namespace OMA.af
open OMA.ap
open Real Metric Matrix
open scoped ComplexConjugate
open Complex (normSq normSq_apply mk_eq_add_mul_I normSq_nonneg normSq_pos normSq_mk normSq_eq_norm_sq normSq_mul normSq_conj normSq_ofReal conj_conj conj_ofReal mul_re mul_im)
def aN (M:M3) (ζ:ℂ):ℂ:=
 (M 0 0*conj ζ+M 0 2)/(M 2 0*conj ζ+M 2 2)
lemma iO {M:M3} (h01:M 0 1=0) (h21:M 2 1=0) (z:C₂):
  aE M true z 0=aN M (z 0):=by
 change num M 0 (pre true z)/num M 2 (pre true z)=_
 simp[num,pre,h01,h21,aN]
lemma rF {M:M3} (h10:M 1 0=0) (h12:M 1 2=0) (ζ:ℂ):
   bO (aN M ζ,0)=aE M true (bO (ζ,0)):=by
 funext i
 fin_cases i
 · change aN M ζ=num M 0 (pre true (bO (ζ,0)))/num M 2 (pre true (bO (ζ,0)))
   simp[num,pre,bO,aN]
 · change √(1-normSq (aN M ζ))•(0:ℂ) =
    num M 1 (pre true (bO (ζ,0)))/num M 2 (pre true (bO (ζ,0)))
   simp[num,pre,bO,h10,h12]
lemma rD {M:M3} (hM:Mᴴ*H*M=H):
  DifferentiableOn ℂ (fun ζ=>conj (aN M ζ)) {ζ | normSq ζ<1}:=by
 have h:(fun ζ=>conj (aN M ζ))=fun ζ=>
   (conj (M 0 0)*ζ+conj (M 0 2)) /
    (conj (M 2 0)*ζ+conj (M 2 2)):=by
  funext ζ
  simp[aN,xr]
 rw[h]
 refine DifferentiableOn.div (by fun_prop) (by fun_prop) ?_
 intro ζ hζ h0
 have hz:(![conj ζ,0]:C₂)∈complexBall:=by
  rw[mem_ball_iff]
  simpa using hζ
 apply eY hM hz
 have h1:=vr conj h0
 simpa[num]using h1
lemma ej {n q:Fin 3→ℝ} (hn:lz n n=1) (h1:lz q q=-1) (hq:0<q 2):
  0<aD n q 2:=by
 have h2:lz (aD n q) (aD n q)=-1:=by rw[cU hn,h1]
 have h3:lz q (aD n q)=-1-2*lz n q^2:=by
  rw[ed hn,h1];ring
 by_contra hneg
 have sM:aD n q 2≤0:=vH.1 hneg
 set p:=aD n q with hp
 have h4:(q 0*p 0+q 1*p 1)^2≤(q 2*p 2)^2:=by
  unfold lz at h1 h2
  have e1:q 2^2=1+q 0^2+q 1^2:=by linarith
  have e2:p 2^2=1+p 0^2+p 1^2:=by linarith
  rw[vQ,e1,e2]
  nlinarith[vn (q 0*p 1-q 1*p 0),vn (q 0),vn (q 1),
   vn (p 0),vn (p 1)]
 have h5:=sq_le_sq.1 h4
 have h6:q 2*p 2≤0:=w8 hq.le sM
 rw[abs_of_nonpos h6]at h5
 have h7:=neg_abs_le (q 0*p 0+q 1*p 1)
 have h8:0≤lz q p:=by unfold lz;linarith
 rw[h3]at h8
 nlinarith[vn (lz n q)]
def aV (n:Fin 3→ℝ) (w:ℂ):ℂ:=bM (aD n (aa w))
lemma eH {n:Fin 3→ℝ} (hn:lz n n=1) {w:ℂ} (hw:normSq w<1):
  aV n w=((⟨n 0,n 1⟩:ℂ)*conj w-n 2) /
    (n 2*conj w-conj (⟨n 0,n 1⟩:ℂ)) ∧
  (n 2*conj w-conj (⟨n 0,n 1⟩:ℂ))≠0:=by
 set N:ℂ:=⟨n 0,n 1⟩with hN
 have hA:(1-normSq w)≠0:=by linarith
 set L:ℝ:=2*(n 0*w.re+n 1*w.im)-n 2*(1+normSq w)with hL
 have hnl:lz n (aa w)= L/(1-normSq w):=by
  simp only[lz,aa,cons_val_zero,cons_val_one,cons_val]
  rw[hL];field_simp
 have hnC:N*conj N-(n 2:ℂ)^2=1:=by
  rw[yC,hN,normSq_mk]
  unfold lz at hn
  rw[←Complex.ofReal_pow,←Complex.ofReal_sub,←Complex.ofReal_one]
  congr 1
  linarith
 have hLC:(L:ℂ)=conj N*w+N*conj w-n 2*(1+w*conj w):=by
  rw[yC,hL,hN]
  apply vo
  · simp;ring
  · simp;ring
 have hden:(n 2*conj w-conj N)≠0:=by
  intro h
  have h1:(n 2:ℂ)*conj w=conj N:=sub_eq_zero.1 h
  have h2:=vr normSq h1
  have h3:normSq N=n 0*n 0+n 1*n 1:=normSq_mk _ _
  rw[normSq_mul,normSq_conj,normSq_conj,normSq_ofReal,h3]at h2
  unfold lz at hn
  nlinarith[wg (n 2)]
 have hE:((1-L*n 2:ℝ):ℂ) =
    (n 2*conj w-conj N)*conj (n 2*conj w-conj N):=by
  push_cast
  rw[hLC,map_sub,map_mul,conj_conj,conj_conj,conj_ofReal]
  linear_combination -hnC
 have hE0:(1-L*n 2)≠0:=by
  intro h
  rw[h,Complex.ofReal_zero]at hE
  rcases vE.1 hE.symm with h1 | h1
  · exact hden h1
  · exact hden ((map_eq_zero _).1 h1)
 have h2:1+aD n (aa w) 2=2*(1-L*n 2)/(1-normSq w):=by
  rw[aD,hnl]
  simp only[aa,cons_val]
  field_simp;ring
 have h3:aV n w=(w-L*N)/((1-L*n 2:ℝ):ℂ):=by
  have h4:(w-L*N)=⟨w.re-L*n 0,w.im-L*n 1⟩:=by
    apply vo<;>simp[hN]
  rw[h4]
  apply vo
  · rw[Complex.div_ofReal_re]
    change aD n (aa w) 0/(1+aD n (aa w) 2)=_
    rw[h2,aD,hnl]
    simp only[aa,cons_val_zero]
    field_simp
  · rw[x7]
    change aD n (aa w) 1/(1+aD n (aa w) 2)=_
    rw[h2,aD,hnl]
    simp only[aa,cons_val_one,cons_val_zero]
    field_simp
 refine⟨?_,hden⟩
 have sA:((1-L*n 2:ℝ):ℂ)≠0:=by exact_mod_cast hE0
 rw[h3,wW sA hden]
 push_cast
 linear_combination (N*conj N-(n 2:ℂ)^2)*hLC +
  (-w*(n 2*conj w-conj N)+(N*conj w-n 2))*hnC
lemma pE {n:Fin 3→ℝ} (hn:lz n n=1):
  DifferentiableOn ℂ (fun w=>conj (aV n w)) {w | normSq w<1}:=by
 have h:∀w∈{w:ℂ | normSq w<1},conj (aV n w) =
   (conj (⟨n 0,n 1⟩:ℂ)*w-n 2)/(n 2*w-(⟨n 0,n 1⟩:ℂ)):=by
  intro w hw
  rw[(eH hn hw).1,xr,map_sub,map_sub,map_mul,map_mul,conj_conj,
   conj_conj,conj_ofReal]
 refine DifferentiableOn.congr (DifferentiableOn.div (by fun_prop) (by fun_prop) ?_) h
 intro w hw h0
 apply(eH hn hw).2
 have h1:=vr conj h0
 rwa[map_sub,map_mul,conj_ofReal,map_zero]at h1
lemma lA {n:Fin 3→ℝ} (hn:lz n n=1) (par:Bool) {q v:Fin 3→ℝ}
  (h1:lz q q=-1) (hq:0<q 2):
  aE (ao n) par (aJ q v)=aJ (aD n q) (aD n (if par then -v else v)):=
 ro (jc hq v) par
lemma pD {n:Fin 3→ℝ} (hn:lz n n=1) (par:Bool) {z:C₂}
  (hz:z∈complexBall):cR (aE (ao n) par z)=aV n (cR z):=by
 obtain⟨q,v,h1,h2,h3,h4,h5,rfl⟩:=eR hz
 have hs1:lz q (if par then -v else v)=0:=by
  cases par
  · simpa using h2
  · simp only[if_true,lz,Pi.neg_apply];unfold lz at h2;linarith
 have hs2:0≤lz (if par then -v else v) (if par then -v else v):=by
  cases par
  · simpa using h3
  · simp only[if_true,lz,Pi.neg_apply];unfold lz at h3;linarith
 rw[lA hn par h1 h5,cR,cR,dD (by rw[cU hn,h1])
  (by rw[cU hn,hs1]) (by rw[cU hn];exact hs2) (ej hn h1 h5),
  dD h1 h2 h3 h5,aV,dN h1 h5]
lemma pF {n:Fin 3→ℝ} (hn:lz n n=1) (par:Bool) {w:ℂ}
  (hw:normSq w<1):aw (aV n w,0)=aE (ao n) par (aw (w,0)):=by
 have h0:∀q,bi q 0=0:=by
  intro q;funext i;fin_cases i<;>simp[bi]
 have h1:=bz hw
 have h2:=bC hw
 have h3:aD n (if par then -(0:Fin 3→ℝ)else 0)=0:=by
  funext i;cases par<;>simp[aD,lz]
 change aJ (aa (aV n w)) (bi (aa (aV n w)) 0)=aE (ao n) par (aJ (aa w) (bi (aa w) 0))
 rw[h0,h0,lA hn par h1 h2,h3,aV,
  dN (by rw[cU hn,h1]) (ej hn h1 h2)]
lemma qu {n:Fin 3→ℝ} (hn:lz n n=1) {w:ℂ} (hw:normSq w<1):
  normSq (aV n w)<1:=
 jB (by rw[cU hn,bz hw]) (ej hn (bz hw) (bC hw))
end OMA.af
namespace OMA.af
open Complex (normSq)
lemma lK (x θ:ℝ):Complex.sinh (x+θ*I) =
  ⟨Real.sinh x*Real.cos θ,Real.cosh x*Real.sin θ⟩:=by
 rw[Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,Complex.mk_eq_add_mul_I]
 push_cast
 ring
lemma eN (x θ:ℝ):Complex.cosh (x+θ*I) =
  ⟨Real.cosh x*Real.cos θ,Real.sinh x*Real.sin θ⟩:=by
 rw[Complex.cosh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,Complex.mk_eq_add_mul_I]
 push_cast
 ring
lemma kz {x θ:ℝ} (h:0<Real.cos θ):Complex.cosh (x+θ*I)≠0:=by
 rw[eN]
 exact fun h0=>(mul_pos (xy x) h).ne' (vr Complex.re h0)
lemma ky (x α:ℝ):
  (⟨Real.sinh x,α*Real.cosh x⟩:ℂ)/⟨Real.cosh x,α*Real.sinh x⟩ =
   Complex.tanh (x+Real.arctan α*I):=by
 have hc:=Real.cos_arctan_pos α
 have hs:Real.sin (Real.arctan α)=α*Real.cos (Real.arctan α):=by
  rw[←Real.tan_mul_cos hc.ne',Real.tan_arctan]
 have hd:(⟨Real.cosh x,α*Real.sinh x⟩:ℂ)≠0:=fun h=>
  (xy x).ne' (vr Complex.re h)
 rw[vW,wW hd (kz hc),lK,eN,hs]
 apply vo<;>simp only[Complex.mul_re,y3]<;>ring
def Λ (w:ℂ):ℂ:=Complex.log ((1+w)/(1-w))/2
lemma np {s:ℂ} (h1:-(Real.pi/2)<s.im) (h2:s.im<Real.pi/2):Complex.cosh s≠0:=by
 rw[←yt s]
 exact kz (xR ⟨h1,h2⟩)
lemma qn {s:ℂ} (h1:-(Real.pi/2)<s.im) (h2:s.im<Real.pi/2):
  Λ (Complex.tanh s)=s:=by
 have hc:=np h1 h2
 have e:(1+Complex.tanh s)/(1-Complex.tanh s)=Complex.exp (2*s):=by
  rw[vW,one_add_div hc,yM hc,Complex.cosh_add_sinh,
   Complex.cosh_sub_sinh,vJ hc,←Complex.exp_sub]
  ring_nf
 rw[Λ,e,Complex.log_exp,xs _ xg]<;>simp<;>linarith
lemma ly {w:ℂ} (hw:normSq w<1):1-w≠0∧0<((1+w)/(1-w)).re:=by
 have hne:1-w≠0:=fun h=>by simp[←sub_eq_zero.1 h]at hw
 refine⟨hne,?_⟩
 have h2:((1+w)/(1-w)).re=(1-normSq w)/normSq (1-w):=by
  rw[Complex.div_re,vT w,←x6]
  simp
  ring
 rw[h2]
 exact yj (by linarith) (wk.2 hne)
lemma qm:DifferentiableOn ℂ Λ {w | normSq w<1}:=fun w hw=>by
 have h:DifferentiableAt ℂ (fun w:ℂ=>(1+w)/(1-w)) w:=by fun_prop (disch:=exact(ly hw).1)
 exact((h.clog (.inl (ly hw).2)).div_const 2).differentiableWithinAt
lemma pT:DifferentiableOn ℂ Complex.tanh {s | -(Real.pi/2)<s.im∧s.im<Real.pi/2}:=by
 rw[funext vW]
 exact .div (by fun_prop) (by fun_prop) fun s hs=>np hs.1 hs.2
end OMA.af
namespace OMA.ap
open Matrix Real Metric
open scoped ComplexConjugate Topology
open Complex (normSq normSq_apply mk_eq_add_mul_I normSq_nonneg normSq_pos normSq_mk normSq_eq_norm_sq ofReal_sinh ofReal_cosh mul_re mul_im)
lemma rN {M:M3} {z:C₂} (h:num M 2 z≠0):
  LinearMap.det (fderiv ℂ (proj M) z).toLinearMap=M.det/num M 2 z^3:=by
 have n i:HasFDerivAt (num M i) (M i 0• .proj 0+M i 1• .proj 1:C₂ →L[ℂ] ℂ) z:=
  (((hasFDerivAt_apply 0 z).const_mul _).add ((hasFDerivAt_apply 1 z).const_mul _)).add_const _
 have e:proj M=fun w (i:Fin 2)=>(num M i.castSucc*(fun y=>y⁻¹)∘num M 2) w:=by
  ext w i
  exact(e9 M w i).trans (wH _ _)
 rw[e,(hasFDerivAt_pi.2 fun i:Fin 2=>
  (n i.castSucc).mul ((hasDerivAt_inv h).comp_hasFDerivAt z (n 2))).fderiv,←wA,
  det_fin_two,det_fin_three]
 simp[xC]
 field_simp
 simp[num]
 ring
def aq (x α:ℝ):ℂ:=⟨cosh x,α*sinh x⟩
def aS (x α:ℝ):ℂ:=⟨sinh x,α*cosh x⟩
def aT (x α:ℝ) (l:ℂ):C₂:=![aS x α/aq x α,l/aq x α]
def nx (z:C₂):ℝ:=log (normSq (1+z 0)/normSq (1-z 0))/4
def ah (z:C₂):ℝ:=2*(z 0).im/(‖1-z 0^2‖+(1-normSq (z 0)))
def nl (z:C₂):ℂ:=z 1*aq (nx z) (ah z)
lemma bY (x α:ℝ):aq x α≠0:=by
 intro h
 have:=vr Complex.re h
 exact(cosh_pos x).ne' this
lemma iN (x α:ℝ):
  normSq (aq x α)-normSq (aS x α)=1-α^2:=by
 simp only[aq,aS,normSq_mk]
 linear_combination (1-α^2)*cosh_sq x
lemma jp {x α:ℝ} {l:ℂ}:aT x α l∈complexBall↔α^2+normSq l<1:=by
 rw[mem_ball_iff]
 simp only[aT,cons_val_zero,cons_val_one,wL]
 rw[←x6,wT (normSq_pos.mpr (bY x α))]
 constructor<;>intro<;>linarith[iN x α]
lemma eZ (x α:ℝ) (l:ℂ):nx (aT x α l)=x:=by
 have h:=bY x α
 have h3:=normSq_pos.mpr h
 have h1:normSq (1+aS x α/aq x α)=exp x^2*(1+α^2)/normSq (aq x α):=by
  rw[one_add_div h,xr,←cosh_add_sinh]
  congr 1
  simp only[normSq_apply,aq,aS,yX,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring
 have h2:normSq (1-aS x α/aq x α)=exp (-x)^2*(1+α^2)/normSq (aq x α):=by
  rw[yM h,xr,←cosh_sub_sinh]
  congr 1
  simp only[normSq_apply,aq,aS,yX,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring
 change log (normSq (1+aS x α/aq x α)/normSq (1-aS x α/aq x α))/4=x
 rw[h1,h2,vJ h3.ne',mul_div_mul_right _ _ (by positivity),←wi,←exp_sub,
  log_pow,log_exp]
 push_cast
 ring
lemma gX {x α:ℝ} (hα:α^2<1) (l:ℂ):ah (aT x α l)=α:=by
 have h:=bY x α
 have h3:=normSq_pos.mpr h
 have h2:=iN x α
 have c:=cosh_sq x
 have him:(aS x α/aq x α).im=α/normSq (aq x α):=by
  rw[Complex.div_im,←sub_div]
  congr 1
  simp only[aS,aq]
  linear_combination α*c
 have hK:aq x α^2-aS x α^2=(1+α^2:ℝ):=by
  apply vo<;>simp[aq,aS,vX]
  · linear_combination (1+α^2)*c
  · ring
 change 2*(aS x α/aq x α).im/(‖1-(aS x α/aq x α)^2‖+(1-normSq (aS x α/aq x α)))=α
 rw[him,wi,yM (xf 2 h),hK,norm_div,norm_pow,←normSq_eq_norm_sq,
  Complex.norm_real,norm_of_nonneg (by positivity),xr,yM h3.ne',h2]
 field_simp
 ring
lemma o5 {x α:ℝ} (hα:α^2<1) (l:ℂ):nl (aT x α l)=l:=by
 rw[nl,eZ,gX hα]
 exact vx l (bY x α)
lemma li {z:C₂} (hz:z∈complexBall):aS (nx z) (ah z)=z 0*aq (nx z) (ah z):=by
 have hw:=(mem_ball_iff z).1 hz
 have hw:normSq (z 0)<1:=by linarith[normSq_nonneg (z 1)]
 obtain⟨hv,hr⟩:=OMA.af.ly hw
 set c:=OMA.af.Λ (z 0)with hc
 have e:Complex.exp c*Complex.exp c*(1-z 0)=1+z 0:=by
  rw[←Complex.exp_add,hc,OMA.af.Λ,add_halves,Complex.exp_log,vx _ hv]
  rintro h
  simp[h]at hr
 have e:Complex.sinh c=z 0*Complex.cosh c:=by
  rw[Complex.sinh,Complex.cosh,Complex.exp_neg]
  field_simp
  linear_combination e
 have hθ:0<cos c.im:=by
  have:=abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hr))
  have:c.im=Complex.arg ((1+z 0)/(1-z 0))/2:=by simp[hc,OMA.af.Λ,Complex.log_im]
  apply cos_pos_of_mem_Ioo
  constructor<;>linarith
 rw[←yt c,OMA.af.lK,OMA.af.eN]at e
 have k:aS c.re (tan c.im)=z 0*aq c.re (tan c.im):=by
  rw[Complex.ext_iff]at *
  simp only[aS,aq,mul_re,mul_im,tan_eq_sin_div_cos]at *
  constructor<;>field_simp<;>linarith
 have hd:=bY c.re (tan c.im)
 have hα:tan c.im^2<1:=by
  have:=iN c.re (tan c.im)
  rw[k,map_mul]at this
  nlinarith[normSq_pos.2 hd]
 have:aT c.re (tan c.im) (z 1*aq c.re (tan c.im))=z:=by
  ext i
  fin_cases i
  · exact(wy hd).2 k
  · exact wv _ hd
 rw[←this,eZ,gX hα,this,k]
lemma cE {z:C₂} (hz:z∈complexBall):aT (nx z) (ah z) (nl z)=z:=by
 have h:=bY (nx z) (ah z)
 ext i
 fin_cases i
 · exact(wy h).2 (li hz)
 · exact wv _ h
lemma kg {z:C₂} (hz:z∈complexBall):0<1-normSq (z 0)∧1-z 0^2≠0:=by
 rw[mem_ball_iff]at hz
 have:=normSq_nonneg (z 1)
 refine⟨by linarith,fun h=>?_⟩
 have h:=vr normSq (sub_eq_zero.1 h)
 simp at h
 nlinarith[normSq_nonneg (z 0)]
lemma ll:ContDiffOn ℝ ∞ nx complexBall:=by
 have:=dE
 have:=dP
 have p z (hz:z∈complexBall):normSq (1+z 0)≠0∧normSq (1-z 0)≠0:=by
  simp only[ne_eq,map_eq_zero]
  refine not_or.1 fun h=>(kg hz).2 ?_
  linear_combination vE.2 h
 have h:=fun z hz=>div_ne_zero (p z hz).1 (p z hz).2
 simp only[normSq_apply]at h p
 unfold nx
 simp only[normSq_apply]
 exact .div_const (.log (.div (by fun_prop) (by fun_prop) fun z hz=>(p z hz).2) h) _
lemma gY:ContDiffOn ℝ ∞ ah complexBall:=by
 have:=dE
 have:=dP
 have hK:ContDiffOn ℝ ∞ (fun z:C₂=>‖1-z 0^2‖) complexBall:=
  .norm ℝ (by fun_prop) fun z hz=>(kg hz).2
 have p z (hz:z∈complexBall):‖1-z 0^2‖+(1-normSq (z 0))≠0:=by
  have:=(kg hz).1
  positivity
 unfold ah
 simp only[normSq_apply]at *
 exact .div (by fun_prop) (by fun_prop) p
lemma jr:ContDiffOn ℝ ∞ nl complexBall:=by
 have:=ll
 have:=gY
 have:=f7
 unfold nl
 simp only[aq,mk_eq_add_mul_I]
 fun_prop
lemma nf:ContDiff ℝ ∞ (fun q:ℝ×ℝ× ℂ=>aq q.1 q.2.1):=by
 have:=f7
 simp only[aq,mk_eq_add_mul_I]
 fun_prop
lemma tg:ContDiff ℝ ∞ (fun q:ℝ×ℝ× ℂ=>aT q.1 q.2.1 q.2.2):=by
 have:=f7
 have h:=nf.inv fun q=>bY _ _
 refine contDiff_pi.2 (yp.2 ⟨?_,?_⟩)
 · refine .mul (?_:ContDiff ℝ ∞ fun q:ℝ×ℝ× ℂ=>aS q.1 q.2.1) h
   simp only[aS,mk_eq_add_mul_I]
   fun_prop
 · exact .mul (by fun_prop) h
lemma eu {z:C₂} (hz:z∈complexBall):ah z^2+normSq (nl z)<1:=by
 rwa[←jp (x:=nx z),cE hz]
def uu (a b l:ℝ):ℝ:=
 ((1+a^2+b^2)+√((1+a^2+b^2)^2+4*b^2*(l^2/(1-l^2))))/2
def gg (a b l:ℝ):ℝ:=
 (uu a b l-b^2)/√(uu a b l^2-a^2*b^2*l^2)
section
variable {a b l l':ℝ}
lemma ip (h0:0≤l) (h1:l<1):1+a^2+b^2≤uu a b l:=by
 have h2:0<1-l^2:=by nlinarith
 have:=le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity):
  (1+a^2+b^2)^2≤(1+a^2+b^2)^2+4*b^2*(l^2/(1-l^2)))
 unfold uu
 linarith
lemma fy (h0:0≤l) (h1:l<1):0<uu a b l^2-a^2*b^2*l^2:=by
 have h2:=ip (a:=a) (b:=b) h0 h1
 have:=wc (by positivity:0≤a^2*b^2) (by nlinarith:l^2≤1)
 nlinarith[vn a,vn b,vD (by positivity) h2 2]
lemma sx (hr:a^2+b^2≤1) (h0:0≤l) (h:l≤l') (h1:l'<1):gg a b l≤gg a b l':=by
 have p:=fy (a:=a) (b:=b) h0 (h.trans_lt h1)
 have p':=fy (a:=a) (b:=b) (h0.trans h) h1
 have hu:=ip (a:=a) (b:=b) h0 (h.trans_lt h1)
 have hl:l^2≤l'^2:=by gcongr
 have huu:uu a b l≤uu a b l':=by
  have:0<1-l'^2:=by nlinarith
  unfold uu
  gcongr
 unfold gg
 set u:=uu a b l
 set u':=uu a b l'
 have ha:=vn a
 have hb:=vn b
 rw[yb (sqrt_pos.2 p) (sqrt_pos.2 p'),←sq_le_sq₀ (mul_nonneg (by linarith) (sqrt_nonneg _))
  (mul_nonneg (by linarith) (sqrt_nonneg _)),vQ,vQ,sq_sqrt p.le,sq_sqrt p'.le]
 have hB:0≤(2*u*u'-b^2*(u+u'))-a^2*l^2*(u+u'-2*b^2):=by
  have q1:a^2*l^2≤a^2:=wc ha (by nlinarith)
  nlinarith[vy q1 (by linarith:0≤u+u'-2*b^2),mul_nonneg ha hb,
   vy hr (by linarith:0≤u+u'),
   mul_nonneg (by linarith:0≤u-1) (by linarith:0≤u'-1)]
 linarith[mul_nonneg (mul_nonneg hb (sub_nonneg.2 huu)) hB,
  mul_nonneg (mul_nonneg (mul_nonneg ha hb) (vn (u-b^2))) (sub_nonneg.2 hl)]
lemma fP (hr:a^2+b^2≤1) (h0:0≤l) (h1:l<1):gg a b l≤1:=by
 have hu:=ip (a:=a) (b:=b) h0 h1
 have hb:=vn b
 have:=vn a
 refine(zd (sqrt_pos.2 (fy h0 h1))).2 (le_sqrt_of_sq_le ?_)
 have q1:a^2*l^2≤a^2:=wc (vn a) (by nlinarith)
 nlinarith[vq q1 hb,
  mul_nonneg hb (by linarith:0≤2*uu a b l-b^2-a^2)]
lemma ja (hr:a^2+b^2≤1) (h0:0≤l) (h1:l<1):1/2≤gg a b l:=by
 have hu:=ip (a:=a) (b:=b) h0 h1
 have:=vn a
 have:=vn b
 have h2:√(uu a b l^2-a^2*b^2*l^2)≤uu a b l:=
  sqrt_le_iff.2 ⟨by linarith,sub_le_self _ (by positivity)⟩
 rw[gg,yb two_pos (sqrt_pos.2 (fy h0 h1))]
 linarith
def aZ (χ:ℝ→ℝ) (a b l:ℝ):ℝ:=l+χ l*(l*gg a b l-l)
lemma lI {χ:ℝ→ℝ} {κ:ℝ} (hr:a^2+b^2≤1) (h0:0≤l) (h:l≤l')
  (h1:l'<1) (hκ:0≤κ) (hχ:0≤χ l') (hs:l'*χ l'-l*χ l≤κ*(l'-l)):
  (1-κ/2)*(l'-l)≤aZ χ a b l'-aZ χ a b l:=by
 have g2:=fP hr h0 (h.trans_lt h1)
 have g3:=ja hr h0 (h.trans_lt h1)
 unfold aZ
 linarith[mul_nonneg (mul_nonneg (h0.trans h) hχ) (sub_nonneg.2 (sx hr h0 h h1)),
  vy hs (sub_nonneg.2 g2),
  mul_nonneg (mul_nonneg hκ (sub_nonneg.2 h)) (sub_nonneg.2 g3)]
end
def F1 (p r ε:ℝ) (θ:ℝ→ℝ) (α l s:ℝ):ℝ:=
 cos (θ s)*(α+p)+sin (θ s)*(l-r)-ε*s+ε/2
lemma uS {f f':ℝ→ℝ} (hf:∀s,HasDerivAt f (f' s) s) (hn:∀s,f s=0→ f' s<0)
   {s t:ℝ} (hs:f s=0) (ht:f t=0):s=t:=by
 wlog h:s<t
 · obtain h | h:=(vH.1 h).eq_or_lt
   exacts[h.symm,(this hf hn ht hs h).symm]
 have hc:Continuous f:=wK.2 fun x=>(hf x).continuousAt
 have a:=xl (b:=t) hc.continuousOn (fun x _=>(hf x).hasDerivWithinAt)
   hs.le (fun x=>xY x 0) fun x _=>hn x
 have b:=xl (f:=fun x=>-f (-x)) (f':=fun x=>f' (-x)) (a:=-t)
   (b:=-s) (by fun_prop) (fun x _=>(((hf (-x)).comp x (hasDerivAt_neg x)).neg.congr_deriv (by simp)).hasDerivWithinAt)
   (by simp[ht]) (fun x=>xY x 0) fun x _ e=>hn _ (neg_eq_zero.1 e)
 obtain⟨c,⟨h1,h2⟩,e⟩:=exists_hasDerivAt_eq_zero h hc.continuousOn (hs.trans ht.symm) fun x _=>hf x
 have:=b ⟨neg_le_neg h2.le,neg_le_neg h1.le⟩
 simp at this
 exact((hn c ((a ⟨h1.le,h2.le⟩).antisymm this)).ne e).elim
set_option maxHeartbeats 1000000 in
lemma j5 {x α l m K:ℝ} {q v:Fin 3→ℝ} (hK:0<K) (hK2:K^2=1-l^2) (h0:0≤l)
   (h1:l<1) (hq:lz q q=-1) (hqv:lz q v=0) (hv0:0≤lz v v) (hv:lz v v<1)
   (hq2:0<q 2) (hz:aJ q v=aT x α ⟨l,m⟩):
   q 1/√(q 2^2-q 0^2)=l*gg (α/K) (m/K) l ∧
    q 0*(cosh x-α/K*(m/K)*l/uu (α/K) (m/K) l*sinh x)
     = q 2*(sinh x-α/K*(m/K)*l/uu (α/K) (m/K) l*cosh x):=by
 have hc:=bY x α
 have hh:=jc hq2 v
 have hα:α^2<1:=by
   have hb:=oI hq hv hq2
   rw[hz,jp]at hb
   linarith[normSq_nonneg ⟨l,m⟩]
 obtain⟨⟨A,B⟩,hk⟩:∃k,k*aq x α=hom q v 2:=⟨_,vx _ hc⟩
 have e i w (h:hom q v i/hom q v 2=w/aq x α):hom q v i=⟨A,B⟩*w:=by
   rw[wW hh hc,←hk]at h
   exact xi hc (by linear_combination h)
 have e0:=e 0 (aS x α) (wd hz 0)
 have e1:=e 1 ⟨l,m⟩ (wd hz 1)
 simp only[Complex.ext_iff,hom,aq,aS,mul_re,mul_im]at e0 e1 hk
 obtain⟨q0,v0⟩:=e0
 obtain⟨q1,v1⟩:=e1
 obtain⟨q2,v2⟩:=hk
 have hcs:=cosh_sq x
 have E1:(A^2-B^2)*(1+α^2-l^2+m^2)+4*A*B*l*m=1+lz v v:=by
   have h:lz q q-lz v v=-1-lz v v:=by rw[hq]
   unfold lz at *
   rw[q0,q1,←q2,v0,v1,←v2]at h
   rw[v0,v1,←v2]
   linear_combination -h-((A^2-B^2)*(1+α^2))*hcs
 have E2:A*B*(1+α^2-l^2+m^2)=(A^2-B^2)*l*m:=by
   unfold lz at hqv
   rw[q0,q1,←q2,v0,v1,←v2]at hqv
   linear_combination -hqv-(A*B*(1+α^2))*hcs
 have hW:0<1+α^2-l^2+m^2:=by nlinarith[vn α,vn m,xZ hK 2]
 have hBA:0<A^2-B^2:=by
   refine yi (b:=(1+α^2-l^2+m^2)^2+4*(l*m)^2) ?_ (by positivity)
   have:=mul_pos hW (by linarith:0<1+lz v v)
   rw[←E1]at this
   linear_combination this+4*l*m*E2
 have hAp:0<A:=by
   have h:0<q 2*(A*cosh x+B*(α*sinh x)):=by
    rw[←q2]
    nlinarith[mul_nonneg (vn (sinh x)) hBA.le,vn B,
     mul_nonneg (vn (B*sinh x)) (sub_nonneg.2 hα.le)]
   have h:=xu h hq2.le
   refine yi (b:=cosh x) ?_ (cosh_pos x).le
   linarith
 obtain⟨t,rfl⟩:∃t,B=t*A:=⟨_,(vx _ hAp.ne').symm⟩
 obtain⟨a,rfl⟩:∃a,α=a*K:=⟨_,(vx _ hK.ne').symm⟩
 obtain⟨b,rfl⟩:∃b,m=b*K:=⟨_,(vx _ hK.ne').symm⟩
 rw[wv _ hK.ne',wv _ hK.ne']
 have ht:0<1-t^2:=by
   refine xu (a:=A^2) ?_ (by positivity)
   linarith
 have E4:t*K*(1+a^2+b^2)=(1-t^2)*l*b:=by
   refine wY (by positivity:A^2*K≠0) ?_
   linear_combination E2+A^2*t*hK2
 have hu:uu a b l=(1+a^2+b^2)/(1-t^2):=by
   have h:(1+a^2+b^2)^2+4*b^2*(l^2/(1-l^2))
     = ((1+a^2+b^2)*(1+t^2)/(1-t^2))^2:=by
    rw[←hK2]
    field_simp
    linear_combination -4*(t*K*(1+a^2+b^2)+(1-t^2)*l*b)*E4
   rw[uu,h,sqrt_sq (by positivity)]
   field_simp
   ring
 have hgp:=fy (a:=a) (b:=b) h0 h1
 have hup:0<uu a b l:=by rw[hu];positivity
 have E5:t*K*uu a b l=l*b:=by
   rw[hu]
   field_simp
   linear_combination E4
 unfold gg
 set u:=uu a b l
 have f1:q 1=A*(l*(u-b^2))/u:=by
   rw[q1,wU hup.ne']
   linear_combination -(A*b)*E5
 have f2:q 2^2-q 0^2=(A/u)^2*(u^2-a^2*b^2*l^2):=by
   rw[←q2,q0]
   field_simp
   linear_combination u^2*(1-a^2*K^2*t^2)*hcs-a^2*(t*K*u+l*b)*E5
 constructor
 · rw[f1,f2,sqrt_mul (by positivity),sqrt_sq (by positivity)]
   have hs:=(sqrt_pos.mpr hgp).ne'
   field_simp
 · have hτ:a*b*l/u=t*(a*K):=by
    rw[wy hup.ne']
    linear_combination -a*E5
   rw[hτ,q0,←q2]
   ring
lemma kX {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F:E×ℝ→ℝ} {σ:E→ℝ} {p:E} {d:ℝ} (hF:ContDiffAt ℝ ∞ F (p,σ p)) (hz:F (p,σ p)=0)
  (hu:∀ᶠ y in 𝓝 (p,σ p),F y=0→y.2=σ y.1)
  (h:HasDerivAt (fun s=>F (p,s)) d (σ p)) (hd:d≠0):ContDiffAt ℝ ∞ σ p:=by
 have hn:(∞:WithTop ℕ∞)≠0:=by simp
 have hD:fderiv ℝ F (p,σ p) (0,1)=d:=
  ((
   hF.differentiableAt hn).hasFDerivAt.comp_hasDerivAt (σ p)
   ((xY _ p).prodMk (vP _))).unique h
 have hi:(fderiv ℝ F (p,σ p) ∘L .inr ℝ E ℝ).IsInvertible:=
  ⟨.unitsEquivAut ℝ (.mk0 d hd),by ext;simp[hD]⟩
 have hg:=hF.contDiffAt_implicitFunction hn hi
 refine hg.congr_of_eventuallyEq ?_
 have ht:=(continuousAt_id.prodMk hg.continuousAt).tendsto
 simp only[hF.implicitFunction_apply_self hn hi,id]at ht
 filter_upwards [ht.eventually hu,hF.eventually_apply_implicitFunction hn hi]with q a b
 exact(a (b.trans hz)).symm
def ax (s:ℝ):ℝ:=π/2*smoothTransition s
lemma qt:ContDiff ℝ ∞ ax:=by unfold ax;fun_prop
lemma gr (s:ℝ):0≤ax s:=mul_nonneg (by positivity) (smoothTransition.nonneg s)
lemma gq (s:ℝ):ax s≤π/2:=
 wc (by positivity) (smoothTransition.le_one s)
lemma jK {s:ℝ} (h:s≤0):ax s=0:=by simp[ax,smoothTransition.zero_of_nonpos h]
lemma jL {s:ℝ} (h:1≤s):ax s=π/2:=by simp[ax,smoothTransition.one_of_one_le h]
lemma l7 {s:ℝ} (h:s∉Icc (0:ℝ) 1):deriv ax s=0:=by
 obtain h | h:s<0∨1<s:=by grind
 · exact(vC (Iio_mem_nhds h) fun x hx=>jK hx.le).deriv_eq.trans
    (deriv_const _ _)
 · exact(vC (Ioi_mem_nhds h) fun x hx=>jL hx.le).deriv_eq.trans
    (deriv_const _ _)
lemma me {p r ε α l:ℝ} (hp:0<p) (hr:0<r) (hε:0<ε)
   (hP:1+ε*(p+r)≤p^2+r^2) (hd:α^2+l^2<1) (s:ℝ) (hz:F1 p r ε ax α l s=0):
   deriv ax s*(-sin (ax s)*(α+p)+cos (ax s)*(l-r))-ε<0:=by
 by_cases hs:s∈Icc (0:ℝ) 1
 swap
 · rw[l7 hs]
   linarith
 have m:0≤deriv ax s:=
   (smoothTransition.monotone.const_mul (by positivity:0≤π/2)).deriv_nonneg
 have C0:=cos_nonneg_of_mem_Icc ⟨by linarith[gr s,pi_pos],gq s⟩
 have S0:=sin_nonneg_of_nonneg_of_le_pi (gr s) (by linarith[gq s,pi_pos])
 have hCS:=cos_sq_add_sin_sq (ax s)
 have C1:=cos_le_one (ax s)
 have S1:=sin_le_one (ax s)
 unfold F1 at hz
 set C:=cos (ax s)
 set S:=sin (ax s)
 suffices -S*(α+p)+C*(l-r)≤0 by linarith[mul_nonneg m (neg_nonneg.2 this)]
 by_contra! h
 obtain⟨A,hA⟩:∃A,A=C*(α+p)+S*(l-r):=⟨_,rfl⟩
 set B:=-S*(α+p)+C*(l-r)with hB
 have e:α^2+l^2=p^2+r^2+(A^2+B^2)+2*A*(r*S-p*C)+2*B*(p*S+r*C):=by
   rw[hA,hB]
   linear_combination -((α+p)^2+(l-r)^2-2*p*(α+p)+2*r*(l-r))*hCS
 have a1:0≤ε/2-A:=by nlinarith[hs.2]
 have a2:0≤ε/2+A:=by nlinarith[hs.1]
 nlinarith[mul_nonneg a1 (by nlinarith:0≤p+r-(r*S-p*C)),
   mul_nonneg a2 (by nlinarith:0≤p+r+(r*S-p*C)),vn A,vn B,
   mul_nonneg h.le (by positivity:0≤p*S+r*C)]
lemma uY {p r ε:ℝ} (hp:0<p) (hr:0<r) (hε:0<ε)
   (hP:1+ε*(p+r)≤p^2+r^2):
   ∃σ:ℝ×ℝ→ℝ,ContDiffOn ℝ ∞ σ {q | q.1^2+q.2^2<1} ∧
     ∀q:ℝ×ℝ,q.1^2+q.2^2<1→∀s,F1 p r ε ax q.1 q.2 s=0↔s=σ q:=by
 have hθ:=qt
 have hd (q:ℝ×ℝ) s:HasDerivAt (F1 p r ε ax q.1 q.2)
     (deriv ax s*(-sin (ax s)*(q.1+p)+cos (ax s)*(q.2-r))-ε) s:=by
   have hθ:=(hθ.differentiable (by simp) s).hasDerivAt
   exact((((hθ.cos.mul_const (q.1+p)).add (hθ.sin.mul_const (q.2-r))).sub
     ((vP s).const_mul ε)).add_const (ε/2)).congr_deriv (by ring)
 have hex (q:ℝ×ℝ) (hq:q.1^2+q.2^2<1):∃s,F1 p r ε ax q.1 q.2 s=0:=by
   have b1:-1<q.1:=by nlinarith[vn q.2]
   have b2:q.2<1:=by nlinarith[vn q.1]
   have i:0<1/ε:=by positivity
   have i2:ε*(1/ε)=1:=by field_simp
   refine xO
     (wK.2 fun s=>(hd q s).continuousAt) ⟨1+1/ε,?_⟩ ⟨-(1/ε),?_⟩
   · rw[F1,jL (by linarith),cos_pi_div_two,sin_pi_div_two]
     linarith
   · rw[F1,jK (by linarith),cos_zero,sin_zero]
     linarith
 choose! σ hσ using hex
 have hun (q:ℝ×ℝ) (hq:q.1^2+q.2^2<1) s (hs:F1 p r ε ax q.1 q.2 s=0):=uS (hd q) (me hp hr hε hP hq) hs (hσ q hq)
 refine⟨σ,fun q hq=>(kX (F:=fun x:(ℝ×ℝ)×ℝ=>F1 p r ε ax x.1.1 x.1.2 x.2) ?_ (hσ q hq) ?_ (hd q _)
   (me hp hr hε hP hq _ (hσ q hq)).ne).contDiffWithinAt,fun q hq s=>⟨hun q hq s,fun h=>h▸hσ q hq⟩⟩
 · unfold F1
   fun_prop
 · filter_upwards [(vL (f:=fun x:(ℝ×ℝ)×ℝ=>x.1.1^2+x.1.2^2) (by fun_prop)
     vt).mem_nhds hq]with x hx using hun x.1 hx x.2
lemma rY {e2:ℝ} (h2:0<e2):∃e1:ℝ,0<e1∧e1<e2∧∃χ:ℝ→ℝ,
   ContDiff ℝ ∞ χ∧(∀l≤e1,χ l=0)∧(∀l,e2≤l→χ l=1)∧(∀l,0≤χ l∧χ l≤1) ∧
   ∀l l',0<l→l≤l'→l'*χ l'-l*χ l≤3/2*(l'-l):=by
 have hst:ContDiff ℝ ∞ smoothTransition:=smoothTransition.contDiff
 obtain⟨C,hC⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
   (hst.continuous_deriv (by simp)).continuousOn
 have hb y:deriv smoothTransition y≤ |C| +1:=by
   by_cases hy:y∈Icc (0:ℝ) 1
   · linarith[(le_abs_self _).trans (hC y hy),le_abs_self C]
   · have h3:=l7 hy
     have h4:deriv ax y=π/2*deriv smoothTransition y:=
      deriv_const_mul _ (hst.differentiable (by simp) y)
     rw[(vE.1 (h4.symm.trans h3)).resolve_left (by positivity)]
     positivity
 set L:=2*(|C| +1)with hL
 have hLp:0<L:=by positivity
 let g (l:ℝ):=1+(log l-log e2)/L
 let χ (l:ℝ):=if l≤0 then 0 else smoothTransition (g l)
 have p {l} (h:0<l):χ l=smoothTransition (g l):=xT h.not_ge
 have hχ l:0≤χ l∧χ l≤1:=by
   by_cases h:0<l
   · rw[p h]
     exact⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
   · simp[χ,vH.1 h]
 have z:∀l≤e2*exp (-L),χ l=0:=by
   intro l hl
   by_cases h:0<l
   · rw[p h]
     refine smoothTransition.zero_of_nonpos ?_
     have h3:=log_le_log h hl
     rw[log_mul h2.ne' (exp_pos _).ne',log_exp]at h3
     have:=(wr hLp).2 (by linarith:log l-log e2≤-1* L)
     linarith
   · simp[χ,vH.1 h]
 have d {l} (h:0<l):HasDerivAt χ (deriv smoothTransition (g l)*(l⁻¹/L)) l:=by
   refine(((hst.differentiable (by simp) (g l)).hasDerivAt).comp l
     ((((hasDerivAt_log h.ne').sub_const _).div_const L).const_add 1)).congr_of_eventuallyEq ?_
   filter_upwards [lt_mem_nhds h]with x hx using p hx
 refine⟨e2*exp (-L),by positivity,mul_lt_of_lt_one_right h2 (by simpa),χ,?_,z,?_,hχ,?_⟩
 · refine contDiff_iff_contDiffAt.2 fun l=>?_
   obtain h | h:=lt_or_ge l (e2*exp (-L))
   · exact xq.congr_of_eventuallyEq (vC (Iio_mem_nhds h) fun x hx=>z x hx.le)
   · have hl:0<l:=h.trans_lt' (by positivity)
     refine ContDiffAt.congr_of_eventuallyEq ?_ (vC (Ioi_mem_nhds hl) fun x hx=>p hx)
     exact hst.contDiffAt.comp l (xq.add (((contDiffAt_log.2 hl.ne').sub xq).div_const L))
 · intro l hl
   rw[p (h2.trans_le hl)]
   refine smoothTransition.one_of_one_le (le_add_of_nonneg_right (ze ?_ hLp.le))
   linarith[log_le_log h2 hl]
 · intro l l' hl hll
   have hm x (hx:0<x):=(vP x).mul (d hx)
   refine(convex_Ioi 0).image_sub_le_mul_sub_of_deriv_le (f:=id*χ)
     (fun x hx=>(hm x hx).continuousAt.continuousWithinAt)
     (fun x hx=>(hm x (w9 hx)).differentiableAt.differentiableWithinAt)
     (fun x hx=>?_) l hl l' (hl.trans_le hll) hll
   have hx:0<x:=w9 hx
   rw[(hm x hx).deriv]
   have e:x*(deriv smoothTransition (g x)*(x⁻¹/L))=deriv smoothTransition (g x)/L:=by field_simp
   have h3:deriv smoothTransition (g x)/L≤1/2:=by
     rw[wr hLp]
     linarith[hb (g x)]
   simp only[id,e]
   linarith[(hχ x).2]
lemma lV:ContDiffOn ℝ ∞ (fun p:ℝ×ℝ×ℝ=>uu p.1 p.2.1 p.2.2)
  {p | 0<p.2.2∧p.2.2<1}:=by
 have h (p:ℝ×ℝ×ℝ) (hp:0<p.2.2∧p.2.2<1):0<1-p.2.2^2:=by nlinarith
 refine .div_const (.add (by fun_prop) (.sqrt (.add (by fun_prop) (.mul (by fun_prop)
  (.div (by fun_prop) (by fun_prop) fun p hp=>(h p hp).ne'))) fun p hp=>
  (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by positivity) (ze (vn _)
   (h p hp).le))).ne')) _
lemma pP {χ:ℝ→ℝ} (hχ:ContDiff ℝ ∞ χ):
  ContDiffOn ℝ ∞ (fun p:ℝ×ℝ×ℝ=>aZ χ p.1 p.2.1 p.2.2) {p | 0<p.2.2∧p.2.2<1} :=
 .add (by fun_prop) (.mul (by fun_prop) (.sub (.mul (by fun_prop) (.div (lV.sub (by fun_prop))
  (.sqrt ((lV.pow 2).sub (by fun_prop)) fun p hp=>(fy hp.1.le hp.2).ne')
  fun p hp=>(sqrt_pos.2 (fy hp.1.le hp.2)).ne')) (by fun_prop)))
lemma jq (xA x α:ℝ) (l:ℂ):
   aE (ao ![cosh xA,0,sinh xA]) true (aT x α l)
    = aT (2*xA-x) α (conj l):=by
 have hc:conj (aq x α)≠0:=by simpa using bY x α
 have hA:=cosh_sq xA
 set M:=ao ![cosh xA,0,sinh xA]with hM
 have e i:num M i (pre true (aT x α l)) =
    (M i 0*conj (aS x α)+M i 1*conj l+M i 2*conj (aq x α))/conj (aq x α):=by
   simp[num,pre,aT]
   field_simp
 have a:M 0 0*conj (aS x α)+M 0 1*conj l+M 0 2*conj (aq x α)=aS (2*xA-x) α:=by
   apply vo<;>simp[hM,ao,aS,aq,cosh_sub,sinh_sub,cosh_two_mul,sinh_two_mul,
    -ofReal_sinh,-ofReal_cosh]<;>grind
 have b:M 2 0*conj (aS x α)+M 2 1*conj l+M 2 2*conj (aq x α)=aq (2*xA-x) α:=by
   apply vo<;>simp[hM,ao,aS,aq,cosh_sub,sinh_sub,cosh_two_mul,sinh_two_mul,
    -ofReal_sinh,-ofReal_cosh]<;>grind
 ext i
 rw[aE,e9,e,e,vJ hc,b]
 fin_cases i
 · exact vr (· /_) a
 · refine vr (· /_) ?_
   simp[hM,ao]
def dd (p r ε s:ℝ):ℝ:=-(cos (ax s)*p)+sin (ax s)*r+ε*s-ε/2
lemma iu {p r ε α l s:ℝ} :
  F1 p r ε ax α l s=0↔cos (ax s)*α+sin (ax s)*l=dd p r ε s:=by
 unfold F1 dd
 constructor<;>intro<;>linarith
lemma uZ {χ:ℝ→ℝ} (hχs:ContDiff ℝ ∞ χ) (hχ:∀l,0≤χ l∧χ l≤1)
   (hs:∀l l',0<l→l≤l'→l'*χ l'-l*χ l≤3/2*(l'-l)):
   ∃L:ℝ×ℝ×ℝ→ℝ,
     ContDiffOn ℝ ∞ L {p | p.1^2+p.2.1^2<1∧0<p.2.2∧p.2.2<1/2} ∧
     ∀p:ℝ×ℝ×ℝ,p.1^2+p.2.1^2<1→0<p.2.2→p.2.2<1/2 →
      (0<L p∧L p<1)∧∀l,0<l→l<1→(aZ χ p.1 p.2.1 l=p.2.2↔l= L p):=by
 have ho:IsOpen {p:ℝ×ℝ×ℝ | 0<p.2.2∧p.2.2<1}:=by
   simp only[Set.setOf_and]
   exact(vL (by fun_prop) (by fun_prop)).inter (vL (by fun_prop) (by fun_prop))
 have hcd {a b l} (h0:0<l) (h1:l<1):=(pP hχs).contDiffAt (x:=(a,b,l))
   (ho.mem_nhds ⟨h0,h1⟩)
 have hda {a b l} (h0:0<l) (h1:l<1):DifferentiableAt ℝ (aZ χ a b) l:=
   ((hcd h0 h1).differentiableAt (by simp)).comp l (f:=fun y=>(a,b,y)) (by fun_prop)
 have hm {a b l l'} (hr:a^2+b^2<1) (h0:0<l) (h:l≤l') (h1:l'<1):
     1/4*(l'-l)≤aZ χ a b l'-aZ χ a b l:=by
   linarith[lI hr.le h0.le h h1 (by norm_num) (hχ l').1 (hs l l' h0 h)]
 have hinj {a b l l'} (hr:a^2+b^2<1) (h0:0<l) (h1:l<1) (h0':0<l') (h1':l'<1)
     (he:aZ χ a b l=aZ χ a b l'):l=l':=by
   rcases zf l l' with h | h
   · linarith[hm hr h0 h h1']
   · linarith[hm hr h0' h h1]
 have hex (
         p:ℝ×ℝ×ℝ) (h:p.1^2+p.2.1^2<1∧0<p.2.2∧p.2.2<1/2):
     ∃l,(0<l∧l<1)∧aZ χ p.1 p.2.1 l=p.2.2:=by
   obtain⟨a,b,s⟩:=p
   obtain⟨hr,h0,h1⟩:=h
   dsimp only at *
   have g1:=fP hr.le h0.le (by linarith)
   have g2:=ja hr.le (by linarith:0≤2*s) (by linarith)
   have g3:=fP hr.le (by linarith:0≤2*s) (by linarith)
   obtain⟨l,hl,e⟩:=intermediate_value_Icc (by linarith:s≤2*s) (f:=aZ χ a b)
     (fun l hl=>(hda (by linarith[hl.1]) (by linarith[hl.2])).continuousAt.continuousWithinAt)
     (show s∈_ by
      unfold aZ
      constructor
      · linarith[mul_nonneg (mul_nonneg (hχ s).1 h0.le) (sub_nonneg.2 g1)]
      · linarith[mul_nonneg h0.le (mul_nonneg (sub_nonneg.2 (hχ (2*s)).2) (sub_nonneg.2 g3)),
         mul_nonneg h0.le (sub_nonneg.2 g2)])
   exact⟨l,⟨by linarith[hl.1],by linarith[hl.2]⟩,e⟩
 choose! L hL using hex
 refine⟨L,fun p h=>?_,fun p h1 h2 h3=>?_⟩
 · obtain⟨⟨q0,q1⟩,q⟩:=hL p h
   have hd:HasDerivAt (aZ χ p.1 p.2.1) _ (L p):=(hda q0 q1).hasDerivAt
   have hd':HasDerivAt (fun l=>aZ χ p.1 p.2.1 l-p.2.2) _ (L p):=hd.sub_const _
   refine(kX (F:=fun y:(ℝ×ℝ×ℝ)×ℝ=>aZ χ y.1.1 y.1.2.1 y.2-y.1.2.2) ?_ (sub_eq_zero.2 q) ?_
     hd' ?_).contDiffWithinAt
   · exact((hcd (a:=p.1) (b:=p.2.1) q0 q1).comp (p,L p) (f:=fun y:(ℝ×ℝ×ℝ)×ℝ=>(y.1.1,y.1.2.1,y.2)) (by fun_prop)).sub
      (by fun_prop)
   · have o:IsOpen {y:(ℝ×ℝ×ℝ)×ℝ | (y.1.1^2+y.1.2.1^2<1∧0<y.1.2.2∧y.1.2.2<1/2) ∧
        0<y.2∧y.2<1}:=by
      simp only[Set.setOf_and]
      refine .inter (.inter ?_ (.inter ?_ ?_)) (.inter ?_ ?_)<;>exact vL (by fun_prop) (by fun_prop)
     filter_upwards [o.mem_nhds ⟨h,q0,q1⟩]with y hy e
     obtain⟨⟨r0,r1⟩,r⟩:=hL y.1 hy.1
     exact hinj hy.1.1 hy.2.1 hy.2.2 r0 r1 (by linarith)
   · have:=MonotoneOn.derivWithin_nonneg (g:=fun l=>aZ χ p.1 p.2.1 l-l/4) (s:=Ioo 0 1) (x:=L p)
      fun x hx y hy h'=>by linarith[hm h.1 hx.1 h' hy.2]
     have hd2:HasDerivAt (fun l=>aZ χ p.1 p.2.1 l-l/4) _ (L p):=hd.sub ((vP _).div_const 4)
     rw[derivWithin_of_isOpen xP ⟨q0,q1⟩,hd2.deriv]at this
     linarith
 · obtain⟨⟨r0,r1⟩,r⟩:=hL p ⟨h1,h2,h3⟩
   exact⟨⟨r0,r1⟩,fun l h4 h5=>⟨fun e=>hinj h1 h4 h5 r0 r1 (e.trans r.symm),fun e=>e▸r⟩⟩
structure af (V:Set C₂) (O:Set ℂ) (c D:C₂→ℂ) (Ψ:ℂ× ℂ→ C₂):Prop where
 aO:V⊆complexBall
 cw:IsOpen V
 bQ:IsOpen O
 de:ContDiffOn ℝ ∞ c V
 aY:∀z∈V,c z∈O
 dI:ContDiffOn ℝ ∞ D V
 dH:∀z∈V,D z∈ball (0:ℂ) 1
 fF:ContDiffOn ℝ ∞ Ψ (O×ˢ ball (0:ℂ) 1)
 cP:∀ζ∈O,∀d∈ball (0:ℂ) 1,Ψ (ζ,d)∈V
 eo:∀z∈V,Ψ (c z,D z)=z
 cS:∀ζ∈O,∀d∈ball (0:ℂ) 1,c (Ψ (ζ,d))=ζ
 ep:∀ζ∈O,∀d∈ball (0:ℂ) 1,D (Ψ (ζ,d))=d
def co (z:C₂):ℝ×ℝ×ℝ:=(ah z,(nl z).re,(nl z).im)
structure bc (U:Set (ℝ×ℝ×ℝ)) (J:Set ℝ) (y h:ℝ×ℝ×ℝ→ℝ) (D:ℝ×ℝ×ℝ→ℂ)
  (G:ℝ× ℂ→ℝ×ℝ×ℝ):Prop where
 gF:∀p∈U,p.1^2+p.2.1^2+p.2.2^2<1
 j8:IsOpen U
 jS:IsOpen J
 y_smooth:ContDiffOn ℝ ∞ y U
 i8:ContDiffOn ℝ ∞ h U
 dI:ContDiffOn ℝ ∞ D U
 jQ:ContDiffOn ℝ ∞ G (J×ˢ ball (0:ℂ) 1)
 jI:∀p∈U,y p∈J
 dH:∀p∈U,D p∈ball (0:ℂ) 1
 cX:∀s∈J,∀d∈ball (0:ℂ) 1,G (s,d)∈U
 gB:∀p∈U,G (y p,D p)=p
 jH:∀s∈J,∀d∈ball (0:ℂ) 1,y (G (s,d))=s
 ir:∀s∈J,∀d∈ball (0:ℂ) 1,D (G (s,d))=d
 sym:∀α l m,(α,l,m)∈U→(α,l,-m)∈U∧y (α,l,-m)=y (α,l,m) ∧
  h (α,l,-m)=-h (α,l,m)∧D (α,l,-m)=conj (D (α,l,m))
def pV (U:Set (ℝ×ℝ×ℝ)):Set C₂:={z | z∈complexBall∧co z∈U}
def pc (y h:ℝ×ℝ×ℝ→ℝ) (z:C₂):ℂ:=⟨nx z+h (co z),y (co z)⟩
def aP (h:ℝ×ℝ×ℝ→ℝ) (G:ℝ× ℂ→ℝ×ℝ×ℝ) (q:ℂ× ℂ):C₂:=
 aT (q.1.re-h (G (q.1.im,q.2))) (G (q.1.im,q.2)).1 ⟨(G (q.1.im,q.2)).2.1,(G (q.1.im,q.2)).2.2⟩
lemma fw {x α l m:ℝ} (h:α^2+l^2+m^2<1):co (aT x α ⟨l,m⟩)=(α,l,m):=by
 have hα:α^2<1:=by nlinarith
 rw[co,gX hα,o5 hα]
lemma oT {x α l m:ℝ} (h:α^2+l^2+m^2<1):aT x α ⟨l,m⟩∈complexBall:=by
 rw[jp,normSq_mk]
 linarith
lemma dW {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g:E→ℝ} {S:Set E}
  (hf:ContDiffOn ℝ ∞ f S) (hg:ContDiffOn ℝ ∞ g S):ContDiffOn ℝ ∞ (fun p=>(⟨f p,g p⟩:ℂ)) S:=by
 have:=f7
 simp only[mk_eq_add_mul_I]
 fun_prop
lemma dU {d:ℂ}:d∈ball (0:ℂ) 1↔d.re^2+d.im^2<1:=by
 rw[mem_ball_zero_iff,←sq_lt_one_iff₀ (norm_nonneg _),Complex.sq_norm,normSq_apply,sq,sq]
section
variable {U:Set (ℝ×ℝ×ℝ)} {J:Set ℝ} {y h:ℝ×ℝ×ℝ→ℝ} {D:ℝ×ℝ×ℝ→ℂ} {G:ℝ× ℂ→ℝ×ℝ×ℝ}
lemma bc.bK (L:bc U J y h D G):
   af (pV U) {ζ | ζ.im∈J} (pc y h) (fun z=>D (co z)) (aP h G):=by
 have hr:=dE
 have hi:=dP
 have hs:pV U⊆complexBall:=fun z hz=>hz.1
 have hc:ContDiffOn ℝ ∞ co complexBall:=
   gY.prodMk ((hr.comp_contDiffOn jr).prodMk (hi.comp_contDiffOn jr))
 have hco:=hc.mono hs
 have hm:MapsTo co (pV U) U:=fun z hz=>hz.2
 have key:∀ζ:ℂ,ζ.im∈J→∀d∈ball (0:ℂ) 1,
     aP h G (ζ,d)∈complexBall∧co (aP h G (ζ,d))=G (ζ.im,d) ∧
     nx (aP h G (ζ,d))=ζ.re-h (G (ζ.im,d)):=by
   intro ζ hζ d hd
   have h1:=L.gF _ (L.cX _ hζ d hd)
   exact⟨oT h1,fw h1,eZ _ _ _⟩
 refine⟨hs,?_,L.jS.preimage Complex.continuous_im,?_,fun z hz=>L.jI _ hz.2,
   L.dI.comp hco hm,fun z hz=>L.dH _ hz.2,?_,?_,?_,?_,?_⟩
 · exact hc.continuousOn.isOpen_inter_preimage isOpen_ball L.j8
 · exact dW ((ll.mono hs).add (L.i8.comp hco hm)) (L.y_smooth.comp hco hm)
 · have g:ContDiffOn ℝ ∞ (fun q:ℂ× ℂ=>G (q.1.im,q.2)) ({ζ:ℂ | ζ.im∈J}×ˢ ball 0 1):=
     L.jQ.comp (f:=fun q:ℂ× ℂ=>(q.1.im,q.2)) (by fun_prop) fun q hq=>hq
   have g':ContDiffOn ℝ ∞ (fun q:ℂ× ℂ=>((q.1.re-h (G (q.1.im,q.2)),(G (q.1.im,q.2)).1,
      ⟨(G (q.1.im,q.2)).2.1,(G (q.1.im,q.2)).2.2⟩):ℝ×ℝ× ℂ)) ({ζ:ℂ | ζ.im∈J}×ˢ ball 0 1):=
     .prodMk (.sub (by fun_prop) (L.i8.comp g fun q hq=>L.cX _ hq.1 _ hq.2))
      (g.fst.prodMk (dW g.snd.fst g.snd.snd))
   have h6:=ContDiff.comp_contDiffOn (g:=fun q:ℝ×ℝ× ℂ=>aT q.1 q.2.1 q.2.2) tg g'
   rw[ys]at h6
   unfold aP
   exact h6
 · intro ζ hζ d hd
   obtain⟨k1,k2,k3⟩:=key ζ hζ d hd
   exact⟨k1,by rw[k2];exact L.cX _ hζ d hd⟩
 · intro z hz
   have e:G ((pc y h z).im,D (co z))=co z:=L.gB _ hz.2
   have e2:(pc y h z).re=nx z+h (co z):=rfl
   change aT ((pc y h z).re-h (G ((pc y h z).im,D (co z)))) (G ((pc y h z).im,D (co z))).1
     ⟨(G ((pc y h z).im,D (co z))).2.1,(G ((pc y h z).im,D (co z))).2.2⟩=z
   rw[e,e2,add_sub_cancel_right]
   exact cE hz.1
 · intro ζ hζ d hd
   obtain⟨k1,k2,k3⟩:=key ζ hζ d hd
   apply vo
   · change nx (aP h G (ζ,d))+h (co (aP h G (ζ,d)))=ζ.re
     rw[k2,k3,sub_add_cancel]
   · change y (co (aP h G (ζ,d)))=ζ.im
     rw[k2]
     exact L.jH _ hζ d hd
 · intro ζ hζ d hd
   obtain⟨k1,k2,k3⟩:=key ζ hζ d hd
   change D (co (aP h G (ζ,d)))=d
   rw[k2]
   exact L.ir _ hζ d hd
lemma bc.mirror (L:bc U J y h D G) (xA:ℝ) {z:C₂} (hz:z∈pV U):
  let z':=aE (ao ![cosh xA,0,sinh xA]) true z
  z'∈pV U∧pc y h z'=2*xA-conj (pc y h z)∧D (co z')=conj (D (co z)):=by
 intro z'
 have e:z'=aT (2*xA-nx z) (ah z) ⟨(nl z).re,-(nl z).im⟩:=by
  have h1:=jq xA (nx z) (ah z) (nl z)
  rwa[cE hz.1]at h1
 have hb:ah z^2+(nl z).re^2+(-(nl z).im)^2<1:=by
  rw[wC]
  exact L.gF _ hz.2
 obtain⟨s1,s2,s3,s4⟩:=L.sym _ _ _ hz.2
 have e2:co z'=(ah z,(nl z).re,-(nl z).im):=by rw[e,fw hb]
 refine⟨⟨e▸oT hb,by rwa[e2]⟩,?_,by rwa[e2]⟩
 rw[pc,e2,s2,s3,e,eZ]
 apply vo<;>simp[pc,co]
 ring
lemma bc.te (L:bc U J y h D G) (xA:ℝ) {ζ:ℂ} (hζ:ζ.im∈J):
  aP h G (2*xA-conj ζ,0)
   = aE (ao ![cosh xA,0,sinh xA]) true (aP h G (ζ,0)):=by
 have P:=L.bK
 have h0:(0:ℂ)∈ball (0:ℂ) 1:=by simp
 obtain⟨m1,m2,m3⟩:=L.mirror xA (P.cP ζ hζ 0 h0)
 have e4:D (co (aP h G (ζ,0)))=0:=P.ep ζ hζ 0 h0
 simpa only[m2,m3,e4,P.cS ζ hζ 0 h0,map_zero]using P.eo _ m1
lemma bc.relabel (L:bc U J y h D G) (hJ:Convex ℝ J) {T T':ℝ→ℝ}
   (hT:∀s∈J,ContDiffAt ℝ ∞ T s) (hd:∀s∈J,HasDerivAt T (T' s) s∧0<T' s):
   bc U (T '' J) (fun p=>T (y p)) h D (fun q=>G (Function.invFunOn T J q.1,q.2)):=by
 have hmono:StrictMonoOn T J:=by
   refine yw hJ (fun s hs=>(hT s hs).continuousAt.continuousWithinAt) fun s hs=>?_
   rw[(hd s (w9 hs)).1.deriv]
   exact(hd s (w9 hs)).2
 have hinv s (hs:s∈J):Function.invFunOn T J (T s)=s:=hmono.injOn.leftInvOn_invFunOn hs
 have hsm:ContDiffOn ℝ ∞ (Function.invFunOn T J) (T '' J):=by
   rintro _ ⟨s,hs,rfl⟩
   have e:=hinv s hs
   refine(kX (F:=fun q:ℝ×ℝ=>T q.2-q.1) (d:=T' s) ?_ (by simp[e]) ?_ ?_
     (hd s hs).2.ne').contDiffWithinAt
   · rw[e]
     exact(ContDiffAt.comp (f:=fun q:ℝ×ℝ=>q.2) (T s,s) (hT s hs) contDiffAt_snd).sub contDiffAt_fst
   · filter_upwards [(L.jS.preimage continuous_snd).mem_nhds (by simpa[e])]with q hq h0
     rw[←sub_eq_zero.1 h0,hinv _ hq]
   · rw[e]
     exact(hd s hs).1.sub_const _
 have hmem:∀t∈T '' J,Function.invFunOn T J t∈J∧T (Function.invFunOn T J t)=t:=by
   rintro _ ⟨s,hs,rfl⟩
   rw[hinv s hs]
   exact⟨hs,rfl⟩
 refine⟨L.gF,L.j8,yh.2 ?_,
   fun p hp=>(hT _ (L.jI p hp)).comp_contDiffWithinAt p (L.y_smooth p hp),L.i8,L.dI,
   L.jQ.comp ((hsm.comp yY fun q hq=>hq.1).prodMk contDiffOn_snd) fun q hq=>
     ⟨(hmem _ hq.1).1,hq.2⟩,fun p hp=>⟨_,L.jI p hp,rfl⟩,
   L.dH,fun t ht=>L.cX _ (hmem t ht).1,fun p hp=>?_,fun t ht d hd=>?_,
   fun t ht=>L.ir _ (hmem t ht).1,fun α l m hp=>?_⟩
 · rintro _ ⟨s,hs,rfl⟩
   rw[←((hT s hs).hasStrictDerivAt' (hd s hs).1 (by simp)).map_nhds_eq (hd s hs).2.ne']
   exact Filter.image_mem_map (L.jS.mem_nhds hs)
 · simp only[hinv _ (L.jI p hp),L.gB p hp]
 · simp only[L.jH _ (hmem t ht).1 d hd,(hmem t ht).2]
 · obtain⟨s1,s2,s3⟩:=L.sym α l m hp
   exact⟨s1,vr T s2,s3⟩
lemma bc.restrict (L:bc U J y h D G) {J':Set ℝ} (hJ:J'⊆J) (ho:IsOpen J'):
  bc {p | p∈U∧y p∈J'} J' y h D G:=by
 have hs:{p | p∈U∧y p∈J'}⊆U:=fun p hp=>hp.1
 refine⟨fun p hp=>L.gF p hp.1,L.y_smooth.continuousOn.isOpen_inter_preimage L.j8 ho,ho,
  L.y_smooth.mono hs,L.i8.mono hs,L.dI.mono hs,
  L.jQ.mono (Set.prod_mono hJ xj),fun p hp=>hp.2,fun p hp=>L.dH p hp.1,
  fun s h1 d hd=>⟨L.cX s (hJ h1) d hd,by rwa[L.jH s (hJ h1) d hd]⟩,
  fun p hp=>L.gB p hp.1,fun s h1=>L.jH s (hJ h1),fun s h1=>L.ir s (hJ h1),fun α l m hp=>?_⟩
 obtain⟨s1,s2,s3⟩:=L.sym α l m hp.1
 exact⟨⟨s1,by rw[s2];exact hp.2⟩,s2,s3⟩
end
def kk (p r ε s:ℝ):ℝ:=√(1-dd p r ε s^2)
def D1 (p r ε:ℝ) (σ:ℝ×ℝ×ℝ→ℝ) (q:ℝ×ℝ×ℝ):ℂ:=
 ⟨(-sin (ax (σ q))*q.1+cos (ax (σ q))*q.2.1)/kk p r ε (σ q),q.2.2/kk p r ε (σ q)⟩
def G1 (p r ε:ℝ) (q:ℝ× ℂ):ℝ×ℝ×ℝ:=
 (cos (ax q.1)*dd p r ε q.1-sin (ax q.1)*(kk p r ε q.1*q.2.re),
  sin (ax q.1)*dd p r ε q.1+cos (ax q.1)*(kk p r ε q.1*q.2.re),kk p r ε q.1*q.2.im)
lemma kA {p r ε lo hi s:ℝ} (hp:0<p) (hr:0<r) (hε:0<ε)
  (bZ:p+ε*(1/2-lo)≤1) (bj:r+ε*(hi-1/2)≤1) (hs:s∈Ioo lo hi):
  dd p r ε s^2<1:=by
 have c0:=cos_nonneg_of_mem_Icc ⟨by linarith[gr s,pi_pos],gq s⟩
 have s0:=sin_nonneg_of_nonneg_of_le_pi (gr s) (by linarith[gq s,pi_pos])
 have a1:=wP hp.le (cos_le_one (ax s))
 have a2:=wP hr.le (sin_le_one (ax s))
 have a5:=vB hs.1 hε
 have a6:=vB hs.2 hε
 rw[xI,abs_lt]
 unfold dd
 constructor<;>linarith[mul_nonneg c0 hp.le,mul_nonneg s0 hr.le]
lemma jf {p r ε s:ℝ} (h:dd p r ε s^2<1):0<kk p r ε s:=sqrt_pos.2 (by linarith)
lemma ql {p r ε lo hi:ℝ} (hp:0<p) (hr:0<r) (hε:0<ε)
   (hP:1+ε*(p+r)≤p^2+r^2)
   (bZ:p+ε*(1/2-lo)≤1) (bj:r+ε*(hi-1/2)≤1):
   ∃σ:ℝ×ℝ×ℝ→ℝ,
     (∀α l m,α^2+l^2+m^2<1→∀s,F1 p r ε ax α l s=0↔s=σ (α,l,m)) ∧
     bc {q | q.1^2+q.2.1^2+q.2.2^2<1∧σ q∈Ioo lo hi} (Ioo lo hi) σ (fun _=>0)
      (D1 p r ε σ) (G1 p r ε):=by
 obtain⟨σ0,sU,hσ⟩:=uY hp hr hε hP
 obtain⟨σ,oy,sy,hz⟩:∃σ:ℝ×ℝ×ℝ→ℝ,ContDiffOn ℝ ∞ σ {q | q.1^2+q.2.1^2+q.2.2^2<1} ∧
     (∀α l m,σ (α,l,-m)=σ (α,l,m)) ∧
     ∀α l m,α^2+l^2+m^2<1→∀s,F1 p r ε ax α l s=0↔s=σ (α,l,m):=
   ⟨fun q=>σ0 (q.1,q.2.1),sU.comp (f:=fun q:ℝ×ℝ×ℝ=>(q.1,q.2.1)) (by fun_prop) fun q hq=>
     show q.1^2+q.2.1^2<1 from(le_add_of_nonneg_right (vn q.2.2)).trans_lt hq,fun _ _ _=>rfl,fun α l m hb=>
     hσ (α,l) ((le_add_of_nonneg_right (vn _)).trans_lt hb)⟩
 have:=dE
 have:=dP
 have:=qt
 have hds:ContDiff ℝ ∞ (dd p r ε):=by
   unfold dd
   fun_prop
 have hks:ContDiffOn ℝ ∞ (kk p r ε) {s | dd p r ε s^2<1} :=
   .sqrt (by fun_prop) fun s hs=>(sub_pos.2 hs).ne'
 have hd s (hs:s∈Ioo lo hi):=kA hp hr hε bZ bj hs
 have k2 s (hs:s∈Ioo lo hi):kk p r ε s^2=1-dd p r ε s^2:=sq_sqrt (by linarith[hd s hs])
 set U:Set (ℝ×ℝ×ℝ):={q | q.1^2+q.2.1^2+q.2.2^2<1∧σ q∈Ioo lo hi}
 have oz:ContDiffOn ℝ ∞ σ U:=oy.mono fun q hq=>hq.1
 have hk:=hks.comp oz fun q hq=>hd _ hq.2
 have hk0 q (hq:q∈U):=(jf (hd _ hq.2)).ne'
 have hc s:=cos_sq_add_sin_sq (ax s)
 have key s (hs:s∈Ioo lo hi) d (hd':d∈ball (0:ℂ) 1):G1 p r ε (s,d)∈U ∧
     σ (G1 p r ε (s,d))=s∧D1 p r ε σ (G1 p r ε (s,d))=d:=by
   have hk:=jf (hd s hs)
   have i:(G1 p r ε (s,d)).1^2+(G1 p r ε (s,d)).2.1^2+(G1 p r ε (s,d)).2.2^2<1:=by
     simp only[G1]
     linear_combination kk p r ε s^2*dU.1 hd'+k2 s hs
      + (dd p r ε s^2+(kk p r ε s*d.re)^2)*hc s
   have e:σ (G1 p r ε (s,d))=s:=((hz _ _ _ i s).1 (iu.2 (by
     simp only[G1]
     linear_combination dd p r ε s*hc s))).symm
   refine⟨⟨i,by rwa[e]⟩,e,?_⟩
   rw[D1,e]
   apply vo<;>simp only[G1]
   · rw[wy hk.ne']
     linear_combination kk p r ε s*d.re*hc s
   · exact xs _ hk.ne'
 refine⟨σ,hz,fun q hq=>hq.1,oy.continuousOn.isOpen_inter_preimage
   (vL (by fun_prop) vt) xP,xP,oz,vu,
   dW (.div (by fun_prop) hk hk0) (.div (by fun_prop) hk hk0),?_,fun q hq=>hq.2,?_,
   fun s hs d hd=>(key s hs d hd).1,?_,fun s hs d hd=>(key s hs d hd).2.1,
   fun s hs d hd=>(key s hs d hd).2.2,fun α l m hq=>⟨⟨by simpa only[wC]using hq.1,?_⟩,sy _ _ _,by simp,?_⟩⟩
 · have:=hks.comp (yY (s:=Ioo lo hi×ˢ ball (0:ℂ) 1)) fun q hq=>hd _ hq.1
   simp only[ys]at this
   unfold G1
   fun_prop
 · rintro⟨α,l,m⟩ hq
   have h1:=iu.1 ((hz α l m hq.1 _).2 rfl)
   have h3:=k2 _ hq.2
   have:=jf (hd _ hq.2)
   rw[dU]
   simp only[D1]
   rw[wi,wi,←x6,wT (by positivity),h3,←h1]
   linear_combination hq.1+(α^2+l^2)*hc (σ (α,l,m))
 · rintro⟨α,l,m⟩ hq
   have h1:=iu.1 ((hz α l m hq.1 _).2 rfl)
   simp only[G1,D1]
   rw[vZ _ (hk0 _ hq),vZ _ (hk0 _ hq),←h1]
   refine Prod.ext ?_ (Prod.ext ?_ rfl)
   · linear_combination α*hc (σ (α,l,m))
   · linear_combination l*hc (σ (α,l,m))
 · rw[sy]
   exact hq.2
 · simp only[D1,sy]
   exact vo rfl (xQ _ _)
def bS (τ:ℝ):ℝ:=(log (1+τ)-log (1-τ))/2
lemma rg (τ:ℝ):bS (-τ)=-bS τ:=by
 unfold bS
 rw[←sub_eq_add_neg,sub_neg_eq_add]
 ring
lemma ri:bS 0=0:=by simp[bS]
lemma rh:ContDiffOn ℝ ∞ bS (Ioo (-1) 1):=by
 unfold bS
 refine .div_const (.sub (.log (by fun_prop) fun x hx=>?_) (.log (by fun_prop) fun x hx=>?_)) _<;>grind
lemma pQ {τ:ℝ} (h1:-1<τ) (h2:τ<1):sinh (bS τ)=τ*cosh (bS τ):=by
 have h:bS τ=artanh τ:=by
  rw[artanh_eq_half_log ⟨h1.le,h2.le⟩,log_div (by linarith) (by linarith),bS]
  ring
 rw[h,←wy (cosh_pos _).ne',←tanh_eq_sinh_div_cosh,tanh_artanh ⟨h1,h2⟩]
def K2 (q:ℝ×ℝ×ℝ):ℝ:=√(1-q.2.1^2)
def dl (q:ℝ×ℝ×ℝ):ℝ:=
 q.1/K2 q*(q.2.2/K2 q)*q.2.1/uu (q.1/K2 q) (q.2.2/K2 q) q.2.1
def y2 (χ:ℝ→ℝ) (q:ℝ×ℝ×ℝ):ℝ:=aZ χ (q.1/K2 q) (q.2.2/K2 q) q.2.1
def h2 (χ:ℝ→ℝ) (q:ℝ×ℝ×ℝ):ℝ:=-(χ q.2.1*bS (dl q))
def D2 (q:ℝ×ℝ×ℝ):ℂ:=⟨q.1/K2 q,q.2.2/K2 q⟩
lemma qa (a b l:ℝ):uu a (-b) l=uu a b l:=by simp only[uu,wC]
lemma oe (a b l:ℝ):gg a (-b) l=gg a b l:=by simp only[gg,qa,wC]
lemma lM {a b l:ℝ} (h0:0<l) (h1:l<1):
  0<uu a b l∧a*b*l/uu a b l∈Ioo (-1) 1:=by
 have h:=ip (a:=a) (b:=b) h0.le h1
 have hu:0<uu a b l:=by linarith[vn a,vn b]
 have g3:0<1+a^2+b^2:=by positivity
 refine⟨hu,(lt_div_iff₀ hu).2 ?_,(wT hu).2 ?_⟩ <;>
  nlinarith[vn (a-b),vn (a+b),vn a,vn b]
lemma eQ {q:ℝ×ℝ×ℝ} (hq:q.1^2+q.2.1^2+q.2.2^2<1):
  (q.1/K2 q)^2+(q.2.2/K2 q)^2<1:=by
 have h:0<1-q.2.1^2:=by linarith[vn q.1,vn q.2.2]
 rw[wi,wi,←x6,K2,sq_sqrt h.le,wT h]
 linarith
lemma fU {q:ℝ×ℝ×ℝ} (hq:q.1^2+q.2.1^2+q.2.2^2<1):q.2.1<1:=by
 nlinarith[vn q.1,vn q.2.2]
def G2 (L:ℝ×ℝ×ℝ→ℝ) (q:ℝ× ℂ):ℝ×ℝ×ℝ:=
 (q.2.re*√(1-L (q.2.re,q.2.im,q.1)^2),L (q.2.re,q.2.im,q.1),
  q.2.im*√(1-L (q.2.re,q.2.im,q.1)^2))
lemma qk {χ:ℝ→ℝ} (hχs:ContDiff ℝ ∞ χ) (hχ:∀l,0≤χ l∧χ l≤1)
   (hs:∀l l',0<l→l≤l'→l'*χ l'-l*χ l≤3/2*(l'-l)):
   ∃L:ℝ×ℝ×ℝ→ℝ,
     (∀a b s,a^2+b^2<1→0<s→s<1/2→∀l,0<l→l<1 →
      (aZ χ a b l=s↔l= L (a,b,s))) ∧
     bc {q | (q.1^2+q.2.1^2+q.2.2^2<1∧0<q.2.1)∧y2 χ q∈Ioo 0 (1/2)}
      (Ioo 0 (1/2)) (y2 χ) (h2 χ) D2 (G2 L):=by
 obtain⟨L,hLs,hL⟩:=uZ hχs hχ hs
 set W:Set (ℝ×ℝ×ℝ):={q | q.1^2+q.2.1^2+q.2.2^2<1∧0<q.2.1}
 have hWo:IsOpen W:=by
   simp only[W,Set.setOf_and]
   exact(vL (by fun_prop) (by fun_prop)).inter (vL (by fun_prop) (by fun_prop))
 have hW1 q (hq:q∈W):0<1-q.2.1^2:=by linarith[hq.1,vn q.1,vn q.2.2]
 have hW2 q (hq:q∈W):q.2.1<1:=fU hq.1
 have hK0 q (hq:q∈W):K2 q≠0:=(sqrt_pos.2 (hW1 q hq)).ne'
 have hKs:ContDiffOn ℝ ∞ K2 W:= .sqrt (by fun_prop) fun q hq=>(hW1 q hq).ne'
 have ha:ContDiffOn ℝ ∞ (fun q=>q.1/K2 q) W:= .div (by fun_prop) hKs hK0
 have hb:ContDiffOn ℝ ∞ (fun q=>q.2.2/K2 q) W:= .div (by fun_prop) hKs hK0
 have hab:ContDiffOn ℝ ∞ (fun q=>((q.1/K2 q,q.2.2/K2 q,q.2.1):ℝ×ℝ×ℝ)) W:=
   ha.prodMk (hb.prodMk (by fun_prop))
 have hmaps:MapsTo (fun q=>((q.1/K2 q,q.2.2/K2 q,q.2.1):ℝ×ℝ×ℝ)) W
     {p | 0<p.2.2∧p.2.2<1}:=fun q hq=>⟨hq.2,hW2 q hq⟩
 have hy:ContDiffOn ℝ ∞ (y2 χ) W:=(pP hχs).comp hab hmaps
 have ht:ContDiffOn ℝ ∞ dl W:= .div ((ha.mul hb).mul (by fun_prop)) (lV.comp hab hmaps)
   fun q hq=>(lM hq.2 (hW2 q hq)).1.ne'
 have hh:ContDiffOn ℝ ∞ (h2 χ) W:=
   ((hχs.comp_contDiffOn (by fun_prop)).mul (rh.comp ht fun q hq=>(lM hq.2 (hW2 q hq)).2)).neg
 have key s (hs1:s∈Ioo (0:ℝ) (1/2)) d (hd:d∈ball (0:ℂ) 1):
     G2 L (s,d)∈W∧y2 χ (G2 L (s,d))=s∧D2 (G2 L (s,d))=d:=by
   have hd1:=dU.1 hd
   obtain⟨⟨l0,l1⟩,l2⟩:=hL (d.re,d.im,s) hd1 hs1.1 hs1.2
   have p1:0<1-L (d.re,d.im,s)^2:=by nlinarith
   have e1:(G2 L (s,d)).1/K2 (G2 L (s,d))=d.re:=wv _ (sqrt_pos.2 p1).ne'
   have e2:(G2 L (s,d)).2.2/K2 (G2 L (s,d))=d.im:=wv _ (sqrt_pos.2 p1).ne'
   refine⟨⟨?_,l0⟩,?_,vo e1 e2⟩
   · simp only[G2]
     rw[vQ,vQ,sq_sqrt p1.le]
     nlinarith
   · rw[y2,e1,e2]
     exact(l2 _ l0 l1).2 rfl
 have hUW:{q | q∈W∧y2 χ q∈Ioo (0:ℝ) (1/2)}⊆W:=fun q hq=>hq.1
 refine⟨L,fun a b s h1 h2 h3=>(hL (a,b,s) h1 h2 h3).2,fun q hq=>hq.1.1,
   hy.continuousOn.isOpen_inter_preimage hWo xP,xP,hy.mono hUW,hh.mono hUW,
   (dW ha hb).mono hUW,?_,fun q hq=>hq.2,fun q hq=>dU.2 (eQ hq.1.1),
   fun s hs1 d hd=>⟨(key s hs1 d hd).1,by rwa[(key s hs1 d hd).2.1]⟩,?_,
   fun s hs1 d hd=>(key s hs1 d hd).2.1,fun s hs1 d hd=>(key s hs1 d hd).2.2,?_⟩
 · have:=dE
   have:=dP
   have k8:ContDiffOn ℝ ∞ (fun q:ℝ× ℂ=>L (q.2.re,q.2.im,q.1))
      ((Ioo (0:ℝ) (1/2))×ˢ ball (0:ℂ) 1):=
     hLs.comp (f:=fun q:ℝ× ℂ=>(q.2.re,q.2.im,q.1)) (by fun_prop)
      fun q hq=>⟨dU.1 hq.2,hq.1.1,hq.1.2⟩
   have k9:=(vu (c:=(1:ℝ)).sub (k8.pow 2)).sqrt fun q hq=>by
     obtain⟨⟨l0,l1⟩,-⟩:=hL (q.2.re,q.2.im,q.1) (dU.1 hq.2) hq.1.1 hq.1.2
     exact(by nlinarith:0<1-L (q.2.re,q.2.im,q.1)^2).ne'
   exact .prodMk (.mul (by fun_prop) k9) (k8.prodMk (.mul (by fun_prop) k9))
 · rintro⟨α,l,m⟩ hq
   have e:L (α/K2 (α,l,m),m/K2 (α,l,m),y2 χ (α,l,m))=l:=
     ((
      (hL (α/K2 (α,l,m),m/K2 (α,l,m),y2 χ (α,l,m)) (eQ hq.1.1) hq.2.1 hq.2.2).2 l hq.1.2
      (hW2 _ hq.1)).1 rfl).symm
   have hk:=hK0 _ hq.1
   simp only[G2,D2,e]
   exact Prod.ext (vx _ hk) (Prod.ext rfl (vx _ hk))
 · intro α l m hq
   have e1:y2 χ (α,l,-m)=y2 χ (α,l,m):=by simp only[y2,K2,aZ,xQ,oe]
   have e2:dl (α,l,-m)=-dl (α,l,m):=by
     simp only[dl,K2,xQ,qa]
     ring
   refine⟨⟨⟨by simpa only[wC]using hq.1.1,hq.1.2⟩,by rw[e1];exact hq.2⟩,e1,?_,
     vo rfl (xQ _ _)⟩
   simp only[h2,e2,rg]
   ring
def A1 (p ε s:ℝ):ℝ:=arctan (-p+ε*(s-1/2))
def B1 (r ε s:ℝ):ℝ:=arcsin (r+ε*(s-1/2))
def T1 (p r ε s:ℝ):ℝ:=A1 p ε s+smoothTransition s*(B1 r ε s-A1 p ε s)
def j3 (p r ε s:ℝ):ℝ:=
 1/(1+(-p+ε*(s-1/2))^2)*ε+(deriv smoothTransition s*(B1 r ε s-A1 p ε s)
  + smoothTransition s*(1/√(1-(r+ε*(s-1/2))^2)*ε
   - 1/(1+(-p+ε*(s-1/2))^2)*ε))
lemma mB {p r ε s:ℝ} (h:s≤0):T1 p r ε s=arctan (-p+ε*(s-1/2)):=by
 rw[T1,smoothTransition.zero_of_nonpos h,xJ,add_zero,A1]
lemma qS {p r ε s:ℝ} (h:1≤s):T1 p r ε s=arcsin (r+ε*(s-1/2)):=by
 rw[T1,smoothTransition.one_of_one_le h,wO,add_sub_cancel,B1]
lemma j4 {p r ε lo hi s:ℝ} (hr:0<r) (hε:0<ε) (hp2:ε/2<p) (hr2:ε/2≤r)
   (bZ:p+ε*(1/2-lo)≤1) (bj:r+ε*(hi-1/2)≤1) (hs:s∈Ioo lo hi):
   ContDiffAt ℝ ∞ (T1 p r ε) s∧HasDerivAt (T1 p r ε) (j3 p r ε s) s∧0<j3 p r ε s:=by
 have a5:=vB hs.1 hε
 have a6:=vB hs.2 hε
 have b1:-1<r+ε*(s-1/2):=by linarith
 have b2:r+ε*(s-1/2)<1:=by linarith
 have hw (c:ℝ):HasDerivAt (fun s:ℝ=>c+ε*(s-1/2)) ε s:=by
   simpa using(((vP s).sub_const (1/2:ℝ)).const_mul ε).const_add c
 have cχ:ContDiff ℝ ∞ smoothTransition:=smoothTransition.contDiff
 have hχ:=(cχ.differentiable (by simp) s).hasDerivAt
 have hA:HasDerivAt (A1 p ε) (1/(1+(-p+ε*(s-1/2))^2)*ε) s:=
   (hasDerivAt_arctan _).comp s (hw (-p))
 have hB:HasDerivAt (B1 r ε) (1/√(1-(r+ε*(s-1/2))^2)*ε) s:=
   (hasDerivAt_arcsin b1.ne' b2.ne).comp s (hw r)
 have cA:ContDiffAt ℝ ∞ (A1 p ε) s:=(contDiff_arctan.comp (f:=fun s=>-p+ε*(s-1/2)) (by fun_prop)).contDiffAt
 have cB:ContDiffAt ℝ ∞ (B1 r ε) s:=
   ContDiffAt.comp (g:=arcsin) (f:=fun s:ℝ=>r+ε*(s-1/2)) s
     (contDiffAt_arcsin b1.ne' b2.ne) (by fun_prop)
 refine⟨cA.add (cχ.contDiffAt.mul (cB.sub cA)),hA.add (hχ.mul (hB.sub hA)),?_⟩
 have pA:0<1/(1+(-p+ε*(s-1/2))^2)*ε:=by positivity
 have pB:0<1/√(1-(r+ε*(s-1/2))^2)*ε:=
   mul_pos (yN.2 (sqrt_pos.2 (by nlinarith))) hε
 have pχ:0≤deriv smoothTransition s*(B1 r ε s-A1 p ε s):=by
   by_cases hy:s∈Icc (0:ℝ) 1
   · have f1:0≤B1 r ε s:=arcsin_nonneg.2 (by nlinarith[hy.1])
     have f2:A1 p ε s≤0:=(arctan_strictMono.monotone (by nlinarith[hy.2]:_≤(0:ℝ))).trans_eq arctan_zero
     exact mul_nonneg smoothTransition.monotone.deriv_nonneg (by linarith)
   · have h4:deriv ax s=π/2*deriv smoothTransition s:=(hχ.const_mul _).deriv
     rw[(vE.1 (h4.symm.trans (l7 hy))).resolve_left (by positivity),xJ]
 unfold j3
 obtain h | h:=(smoothTransition.nonneg s).eq_or_lt
 · rw[←h]
   linarith
 · linarith[mul_pos h pB,mul_nonneg (sub_nonneg.2 (smoothTransition.le_one s)) pA.le]
lemma bc.jw {U1 U2:Set (ℝ×ℝ×ℝ)} {J1 J2:Set ℝ} {y1 y2 h1 h2:ℝ×ℝ×ℝ→ℝ}
  {D1 D2:ℝ×ℝ×ℝ→ℂ} {G1 G2:ℝ× ℂ→ℝ×ℝ×ℝ} (L1:bc U1 J1 y1 h1 D1 G1)
  (L2:bc U2 J2 y2 h2 D2 G2)
  (H:∀q∈U1,q∈U2→y1 q=y2 q∧h1 q=h2 q∧∃q0∈U1,q0∈U2∧y1 q0=y1 q∧y2 q0=y2 q ∧
   D1 q0=0∧D2 q0=0∧h1 q0=h2 q0) {z:C₂} (hz1:z∈pV U1) (hz2:z∈pV U2):
  pc y1 h1 z=pc y2 h2 z∧aP h1 G1 (pc y1 h1 z,0)=aP h2 G2 (pc y2 h2 z,0):=by
 obtain⟨e1,e2,q0,m1,m2,e3,e4,e5,e6,e7⟩:=H _ hz1.2 hz2.2
 have g1:G1 (y1 (co z),0)=q0:=by
  rw[←e3,←e5]
  exact L1.gB _ m1
 have g2:G2 (y2 (co z),0)=q0:=by
  rw[←e4,←e6]
  exact L2.gB _ m2
 refine⟨by unfold pc;rw[e1,e2],?_⟩
 simp only[aP,pc]
 rw[g1,g2,e2,e7]
lemma bc.transition {U1 U2:Set (ℝ×ℝ×ℝ)} {J1 J2:Set ℝ} {y1 y2 h1 h2:ℝ×ℝ×ℝ→ℝ}
  {D1 D2:ℝ×ℝ×ℝ→ℂ} {G1 G2:ℝ× ℂ→ℝ×ℝ×ℝ} (L1:bc U1 J1 y1 h1 D1 G1)
  (H:∀q∈U1,q∈U2→y1 q=y2 q∧h1 q=h2 q) {ζ:ℂ} (h1':ζ.im∈J1)
  (hz2:aP h1 G1 (ζ,0)∈pV U2):pc y2 h2 (aP h1 G1 (ζ,0))=ζ:=by
 have h0:(0:ℂ)∈ball (0:ℂ) 1:=by simp
 obtain⟨e1,e2⟩:=H _ (L1.bK.cP ζ h1' 0 h0).2 hz2.2
 refine Eq.trans ?_ (L1.bK.cS ζ h1' 0 h0)
 rw[pc,pc,e1,e2]
lemma gy {p r ε α l s:ℝ} (h:1≤s):F1 p r ε ax α l s=l-r-ε*(s-1/2):=by
 rw[F1,jL h,cos_pi_div_two,sin_pi_div_two]
 ring
lemma fJ {p r ε α l s:ℝ} (h:s≤0):F1 p r ε ax α l s=α+p-ε*(s-1/2):=by
 rw[F1,jK h,cos_zero,sin_zero]
 ring
def N1 (σ:ℝ×ℝ×ℝ→ℝ) (lo hi:ℝ):Set (ℝ×ℝ×ℝ):=
 {q | q.1^2+q.2.1^2+q.2.2^2<1∧σ q∈Ioo lo hi}
def N2 (χ:ℝ→ℝ) (lo2:ℝ):Set (ℝ×ℝ×ℝ):=
 {q | q∈{q:ℝ×ℝ×ℝ | (q.1^2+q.2.1^2+q.2.2^2<1∧0<q.2.1)∧y2 χ q∈Ioo 0 (1/2)} ∧
  y2 χ q∈Ioo lo2 (1/2)}
lemma jG {χ:ℝ→ℝ} (hχ:∀l,0≤χ l∧χ l≤1) {q:ℝ×ℝ×ℝ}
  (hq:q.1^2+q.2.1^2+q.2.2^2<1) (h0:0<q.2.1):y2 χ q≤q.2.1:=by
 have g1:=fP (eQ hq).le h0.le (fU hq)
 have g2:χ q.2.1*(q.2.1*gg (q.1/K2 q) (q.2.2/K2 q) q.2.1-q.2.1)≤0:=
  w8 (hχ _).1 (by nlinarith)
 unfold y2 aZ
 linarith
section dZ
variable {χ:ℝ→ℝ} {e1 p r ε lo hi s0:ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
lemma f9 (b7:∀l≤e1,χ l=0) (he1:e1≤1/2) (hr:0<r) (hε:0<ε) (hs0:1≤s0)
  (bj:r+ε*(hi-1/2)≤e1)
  (hz:∀α l m,α^2+l^2+m^2<1→∀s,F1 p r ε ax α l s=0↔s=σ (α,l,m))
  {q:ℝ×ℝ×ℝ} (hq:q∈N1 σ lo hi) (hs:s0<σ q):
  q.2.1=r+ε*(σ q-1/2)∧y2 χ q=q.2.1∧h2 χ q=0∧q∈N2 χ (r+ε*(s0-1/2)):=by
 obtain⟨α,l,m⟩:=q
 obtain⟨hb,h1,h2'⟩:=hq
 have h3:=(hz α l m hb _).2 rfl
 rw[gy (by linarith)]at h3
 have h4:l=r+ε*(σ (α,l,m)-1/2):=by linarith
 have h5:=vB h2' hε
 have h6:=vB hs hε
 have h7:=vq hs0 hε.le
 have h8:=b7 l (by linarith)
 have h9:y2 χ (α,l,m)=l:=by simp[y2,aZ,h8]
 have l0:0<l:=by linarith
 refine⟨h4,h9,by simp[h2,h8],⟨⟨hb,l0⟩,?_⟩,?_⟩<;>rw[h9]<;>constructor<;>linarith
lemma lm (hε:0<ε) (hs0:1≤s0)
  (hz:∀α l m,α^2+l^2+m^2<1→∀s,F1 p r ε ax α l s=0↔s=σ (α,l,m))
  {q:ℝ×ℝ×ℝ} (hb:q.1^2+q.2.1^2+q.2.2^2<1) (hl:r+ε*(s0-1/2)<q.2.1):
  s0<σ q∧q.2.1=r+ε*(σ q-1/2):=by
 obtain⟨α,l,m⟩:=q
 have h1:s0-1/2<(l-r)/ε:=by
  rw[lt_div_iff₀ hε]
  simp only at hl
  linarith
 have h2:ε*((l-r)/ε)=l-r:=vZ _ hε.ne'
 have h3:F1 p r ε ax α l ((l-r)/ε+1/2)=0:=by
  rw[gy (by linarith)]
  linarith
 have h4:=(hz α l m hb _).mp h3
 rw[←h4]
 refine⟨by linarith,?_⟩
 simp only
 linarith
lemma g8 (hχ:∀l,0≤χ l∧χ l≤1) (hε:0<ε) (hs0:1≤s0)
  (hz:∀α l m,α^2+l^2+m^2<1→∀s,F1 p r ε ax α l s=0↔s=σ (α,l,m))
  {q:ℝ×ℝ×ℝ} (hq:q∈N2 χ (r+ε*(s0-1/2))):s0<σ q:=
 (lm hε hs0 hz hq.1.1.1 (hq.2.1.trans_le (jG hχ hq.1.1.1 hq.1.1.2))).1
lemma pk (b7:∀l≤e1,χ l=0) (hε:0<ε) (hs0:1≤s0) (ol:lo≤s0)
  (bj:r+ε*(hi-1/2)≤e1)
  (hz:∀α l m,α^2+l^2+m^2<1→∀s,F1 p r ε ax α l s=0↔s=σ (α,l,m))
  {L:ℝ×ℝ×ℝ→ℝ}
  (hL:∀a b s,a^2+b^2<1→0<s→s<1/2→∀l,0<l→l<1 →
   (aZ χ a b l=s↔l= L (a,b,s)))
  {q:ℝ×ℝ×ℝ} (hq:q∈N2 χ (r+ε*(s0-1/2))) (hy:y2 χ q<r+ε*(hi-1/2)):
  q∈N1 σ lo hi:=by
 obtain⟨⟨⟨hb,l0⟩,y0,y1⟩,hy2,-⟩:=hq
 have hu:=hL _ _ (y2 χ q) (eQ hb) y0 y1
 have e1':q.2.1= L (q.1/K2 q,q.2.2/K2 q,y2 χ q):=(hu _ l0 (fU hb)).mp rfl
 have e2':y2 χ q= L (q.1/K2 q,q.2.2/K2 q,y2 χ q):=by
  refine(hu _ y0 (by linarith)).mp ?_
  unfold aZ
  rw[b7 (y2 χ q) (by linarith),xJ,add_zero]
 have e3:q.2.1=y2 χ q:=e1'.trans e2'.symm
 obtain⟨h1,h2'⟩:=lm hε hs0 hz hb (by rw[e3];exact hy2)
 refine⟨hb,by linarith,?_⟩
 have h3:ε*σ q<ε*hi:=by linarith
 exact x8 h3 hε.le
lemma pj (hχ:∀l,0≤χ l∧χ l≤1) (b7:∀l≤e1,χ l=0) (he1:e1≤1/2) (hr:0<r)
   (hε:0<ε) (hs0:1≤s0) (bj:r+ε*(hi-1/2)≤e1)
   (hz:∀α l m,α^2+l^2+m^2<1→∀s,F1 p r ε ax α l s=0↔s=σ (α,l,m)):
   ∀q∈N1 σ lo hi,q∈N2 χ (r+ε*(s0-1/2)) →
    T1 p r ε (σ q)=arcsin (y2 χ q)∧(0:ℝ)=h2 χ q ∧
    ∃q0∈N1 σ lo hi,q0∈N2 χ (r+ε*(s0-1/2))∧T1 p r ε (σ q0)=T1 p r ε (σ q) ∧
     arcsin (y2 χ q0)=arcsin (y2 χ q)∧D1 p r ε σ q0=0∧D2 q0=0∧(0:ℝ)=h2 χ q0:=by
 intro q h1 h2'
 have hs:=g8 hχ hε hs0 hz h2'
 obtain⟨a1,a2,a3,a4⟩:=f9 (lo:=lo) b7 he1 hr hε hs0 bj hz h1 hs
 have hs1:1≤σ q:=by linarith
 have hb0:(0:ℝ)^2+q.2.1^2+0^2<1:=by
   have:=h1.1
   linarith[vn q.1,vn q.2.2]
 have es:σ q=σ (0,q.2.1,0):=by
   refine(hz 0 q.2.1 0 hb0 _).mp ?_
   rw[gy hs1]
   linarith
 have m1:((0,q.2.1,0):ℝ×ℝ×ℝ)∈N1 σ lo hi:=⟨hb0,by rw[←es];exact h1.2⟩
 obtain⟨b1,b2,b3,b4⟩:=f9 (lo:=lo) b7 he1 hr hε hs0 bj hz m1 (by rw[←es];exact hs)
 refine⟨by rw[qS hs1,a2,a1],a3.symm,_,m1,b4,by rw[←es],by rw[a2,b2],?_,?_,b3.symm⟩
 · unfold D1
   rw[←es,jL hs1]
   apply vo<;>simp
 · apply vo<;>simp[D2]
lemma vf (hχs:ContDiff ℝ ∞ χ) (hχ:∀l,0≤χ l∧χ l≤1)
   (hsl:∀l l',0<l→l≤l'→l'*χ l'-l*χ l≤3/2*(l'-l))
   (b7:∀l≤e1,χ l=0) (he1:e1≤1/2) (hp:0<p) (hr:0<r) (hε:0<ε)
   (hP:1+ε*(p+r)≤p^2+r^2) (hp2:ε/2<p) (hr2:ε/2≤r)
   (bZ:p+ε*(1/2-lo)≤1) (bj:r+ε*(hi-1/2)≤e1) (hs0:1≤s0) (hs1:s0<hi)
   (ol:lo≤0):
   ∃(σ:ℝ×ℝ×ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ),
     bc (N1 σ lo hi) (T1 p r ε '' Ioo lo hi) (fun q=>T1 p r ε (σ q)) (fun _=>0) (D1 p r ε σ) g1 ∧
     bc (N2 χ (r+ε*(s0-1/2))) (arcsin '' Ioo (r+ε*(s0-1/2)) (1/2))
      (fun q=>arcsin (y2 χ q)) (h2 χ) D2 g2 ∧
     (∀q∈N1 σ lo hi,q∈N2 χ (r+ε*(s0-1/2)) →
      T1 p r ε (σ q)=arcsin (y2 χ q)∧(0:ℝ)=h2 χ q ∧
      ∃q0∈N1 σ lo hi,q0∈N2 χ (r+ε*(s0-1/2))∧T1 p r ε (σ q0)=T1 p r ε (σ q) ∧
       arcsin (y2 χ q0)=arcsin (y2 χ q)∧D1 p r ε σ q0=0∧D2 q0=0 ∧
       (0:ℝ)=h2 χ q0) ∧
     (∀q∈N1 σ lo hi,(q∈N2 χ (r+ε*(s0-1/2))↔s0<σ q)) ∧
     (∀q∈N2 χ (r+ε*(s0-1/2)),(q∈N1 σ lo hi↔y2 χ q<r+ε*(hi-1/2))) ∧
     (∀q:ℝ×ℝ×ℝ,q.1^2+q.2.1^2+q.2.2^2<1→∀s≤0,(s<σ q↔-p+ε*(s-1/2)<q.1)) ∧
     (∀q:ℝ×ℝ×ℝ,q.1^2+q.2.1^2+q.2.2^2<1→σ q≤0 →
      q.1=-p+ε*(σ q-1/2)∧T1 p r ε (σ q)=arctan q.1) ∧
     (∀q:ℝ×ℝ×ℝ,q.1^2+q.2.1^2+q.2.2^2<1→lo<σ q→y2 χ q<1/2 →
      q∈N1 σ lo hi∨q∈N2 χ (r+ε*(s0-1/2))):=by
 have m1:ε*1≤ε*s0:=vq hs0 hε.le
 have m2:ε*s0<ε*hi:=vB hs1 hε
 obtain⟨σ,hz,L1⟩:=ql hp hr hε hP bZ (by linarith:r+ε*(hi-1/2)≤1)
 obtain⟨L,hL,L2⟩:=qk hχs hχ hsl
 have hT:=fun s (hs:s∈Ioo lo hi)=>
   j4 hr hε hp2 hr2 bZ (by linarith:r+ε*(hi-1/2)≤1) hs
 have M1:=L1.relabel (yc lo hi) (fun s hs=>(hT s hs).1) (fun s hs=>(hT s hs).2)
 have l2:0<r+ε*(s0-1/2):=by linarith
 have L3:=L2.restrict (J':=Ioo (r+ε*(s0-1/2)) (1/2))
   (fun x hx=>⟨l2.trans hx.1,hx.2⟩) xP
 have b s (hs:s∈Ioo (r+ε*(s0-1/2)) (1/2:ℝ)):s≠-1∧s≠1∧0<1-s^2:=
   ⟨(by linarith[hs.1]:-1<s).ne',(by linarith[hs.2]:s<1).ne,by nlinarith[hs.1,hs.2]⟩
 have M2:=L3.relabel (yc _ _) (fun s hs=>contDiffAt_arcsin (b s hs).1 (b s hs).2.1) fun s hs=>
   ⟨hasDerivAt_arcsin (b s hs).1 (b s hs).2.1,yN.2 (sqrt_pos.2 (b s hs).2.2)⟩
 refine⟨σ,_,_,M1,M2,pj hχ b7 he1 hr hε hs0 bj hz,fun q hq=>⟨g8 hχ hε hs0 hz,fun h=>
   (f9 (lo:=lo) b7 he1 hr hε hs0 bj hz hq h).2.2.2⟩,fun q hq=>⟨fun h=>?_,fun h=>
   pk b7 hε hs0 (by linarith) bj hz hL hq h⟩,?_,?_,?_⟩
 · obtain⟨a1,a2,-,-⟩:=f9 (lo:=lo) b7 he1 hr hε hs0 bj hz h (g8 hχ hε hs0 hz hq)
   have:=vB h.2.2 hε
   rw[a2,a1]
   linarith
 · rintro⟨α,l,m⟩ hb s hs
   have h0:=(hz α l m hb _).mpr rfl
   constructor
   · intro h
     by_contra hn
     have hn':α≤-p+ε*(s-1/2):=vH.mp hn
     have h1:(α+p)/ε≤s-1/2:=by
      rw[wr hε]
      linarith
     have h2':ε*((α+p)/ε)=α+p:=vZ _ hε.ne'
     have h3:F1 p r ε ax α l ((α+p)/ε+1/2)=0:=by
      rw[fJ (by linarith)]
      linarith
     have h4:=(hz α l m hb _).mp h3
     linarith
   · intro h
     by_contra hn
     have hn':σ (α,l,m)≤s:=vH.mp hn
     rw[fJ (hn'.trans hs)]at h0
     have:=vq hn' hε.le
     simp only at h
     linarith
 · rintro⟨α,l,m⟩ hb hs
   have h0:=(hz α l m hb _).mpr rfl
   rw[fJ hs]at h0
   have h1:α=-p+ε*(σ (α,l,m)-1/2):=by linarith
   refine⟨h1,?_⟩
   rw[mB hs,←h1]
 · intro q hb hs hy
   by_cases h:σ q<hi
   · exact Or.inl ⟨hb,hs,h⟩
   · right
     have h1:hi≤σ q:=vH.mp h
     have h0:F1 p r ε ax q.1 q.2.1 (σ q)=0:=(hz q.1 q.2.1 q.2.2 hb _).mpr rfl
     rw[gy (by linarith)]at h0
     have h2':=vq h1 hε.le
     have h3:r+ε*(hi-1/2)≤q.2.1:=by linarith
     have h4:0<r+ε*(hi-1/2):=by linarith
     have h5:=lI (χ:=χ) (eQ hb).le h4.le h3 (fU hb) (by norm_num) (hχ _).1 (hsl _ _ h4 h3)
     have h6:aZ χ (q.1/K2 q) (q.2.2/K2 q) (r+ε*(hi-1/2))=r+ε*(hi-1/2):=by
      unfold aZ
      rw[b7 _ bj,xJ,add_zero]
     have h7:r+ε*(hi-1/2)≤y2 χ q:=by
      unfold y2
      rw[h6]at h5
      linarith
     exact⟨⟨⟨hb,by linarith⟩,by linarith,hy⟩,by linarith,hy⟩
end dZ
lemma oV {e1 r p ε:ℝ} (h1:0<e1) (h2:e1<1/4) (hr:r=e1/4)
  (hp:p=√(1-r^2/2)) (hε:ε=r^2/8):
  e1≤1/2∧0<p∧0<r∧0<ε∧1+ε*(p+r)≤p^2+r^2∧ε/2<p∧ε/2≤r ∧
   p+ε*(1/2-(-1))≤1∧r+ε*(2-1/2)≤e1:=by
 have r0:0<r:=by linarith
 have r1:r<1/16:=by linarith
 have r2:r^2<1/16*r:=by nlinarith
 have r3:0<r^2:=by positivity
 have p2:p^2=1-r^2/2:=by rw[hp];exact sq_sqrt (by linarith)
 have p0:0≤p:=by rw[hp];exact sqrt_nonneg _
 have p3:p≤1-r^2/4:=by
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  rw[p2]
  nlinarith
 have p4:1/2<p:=by
  by_contra h
  have:=vH.mp h
  nlinarith
 have e0:0<ε:=by linarith
 refine⟨by linarith,by linarith,r0,e0,?_,by linarith,by linarith,by linarith,by linarith⟩
 rw[p2]
 have:ε*(p+r)≤ε*2:=vq (by linarith) e0.le
 linarith
lemma ky (x α:ℝ) (l:ℂ):aT x α l 0=Complex.tanh ⟨x,arctan α⟩:=by
 rw[mk_eq_add_mul_I]
 exact OMA.af.ky x α
lemma uf {χ:ℝ→ℝ} {x α l m:ℝ} {q v:Fin 3→ℝ} (h0:0<l) (hb:α^2+l^2+m^2<1)
   (jd:χ l=1) (hq:lz q q=-1) (hqv:lz q v=0) (hv0:0≤lz v v) (hv:lz v v<1) (hq2:0<q 2)
   (hz:aJ q v=aT x α ⟨l,m⟩):
   y2 χ (α,l,m)=q 1/√(q 2^2-q 0^2) ∧
    q 0*cosh (x+h2 χ (α,l,m))=q 2*sinh (x+h2 χ (α,l,m)):=by
 have hl1:l<1:=fU (q:=(α,l,m)) hb
 have hK2:0<1-l^2:=by nlinarith
 obtain⟨t1,t2⟩:=j5 (K:=K2 (α,l,m)) (sqrt_pos.2 hK2) (sq_sqrt hK2.le) h0.le hl1 hq hqv hv0 hv hq2 hz
 have b:=(lM (a:=α/K2 (α,l,m)) (b:=m/K2 (α,l,m)) h0 hl1).2
 constructor
 · rw[t1]
   simp only[y2,aZ,jd]
   ring
 · have hs:sinh (bS (dl (α,l,m)))=dl (α,l,m)*cosh (bS (dl (α,l,m))):=pQ b.1 b.2
   have t2:q 0*(cosh x-dl (α,l,m)*sinh x)=q 2*(sinh x-dl (α,l,m)*cosh x):=t2
   have e:h2 χ (α,l,m)=-bS (dl (α,l,m)):=by simp only[h2,jd,wO]
   rw[e,cosh_add,sinh_add,cosh_neg,sinh_neg,hs]
   linear_combination cosh (bS (dl (α,l,m)))*t2
lemma bc.pY {U1 U2:Set (ℝ×ℝ×ℝ)} {J1 J2:Set ℝ} {y1 y2 h1 h2:ℝ×ℝ×ℝ→ℝ}
  {D1:ℝ×ℝ×ℝ→ℂ} {G1:ℝ× ℂ→ℝ×ℝ×ℝ} (L1:bc U1 J1 y1 h1 D1 G1)
  (H:∀q∈U1,q∈U2→y1 q=y2 q∧h1 q=h2 q):
  DifferentiableOn ℂ (fun ζ:ℂ=>pc y2 h2 (aP h1 G1 (ζ,0)))
   {ζ:ℂ | ζ.im∈J1∧aP h1 G1 (ζ,0)∈pV U2} :=
 differentiableOn_id.congr fun _ h=>L1.transition (J2:=J2) (D2:=D1) (G2:=G1) H h.1 h.2
lemma bc.ek {U U2:Set (ℝ×ℝ×ℝ)} {J:Set ℝ} {y h:ℝ×ℝ×ℝ→ℝ} {D:ℝ×ℝ×ℝ→ℂ}
  {G:ℝ× ℂ→ℝ×ℝ×ℝ} (L:bc U J y h D G) {P:ℝ→Prop} (H:∀q∈U,(q∈U2↔P (y q)))
  {z:C₂} (hz:z∈pV U) (h2:aP h G (pc y h z,0)∈pV U2):z∈pV U2:=by
 have h0:(0:ℂ)∈ball (0:ℂ) 1:=by simp
 have hc:=L.bK.aY z hz
 have e4:y (co (aP h G (pc y h z,0)))=y (co z):=vr Complex.im (L.bK.cS _ hc 0 h0)
 exact⟨hz.1,(H _ hz.2).2 (e4▸(H _ (L.bK.cP _ hc 0 h0).2).1 h2.2)⟩
lemma mC {p r ε lo hi:ℝ} (hr:0<r) (hε:0<ε) (hp2:ε/2<p) (hr2:ε/2≤r)
  (bZ:p+ε*(1/2-lo)≤1) (bj:r+ε*(hi-1/2)≤1):
  StrictMonoOn (T1 p r ε) (Ioo lo hi):=by
 have hT:=fun s (hs:s∈Ioo lo hi)=>j4 hr hε hp2 hr2 bZ bj hs
 refine yw (yc lo hi)
  (fun s hs=>(hT s hs).1.continuousAt.continuousWithinAt) ?_
 intro s hs
 rw[(hT s (w9 hs)).2.1.deriv]
 exact(hT s (w9 hs)).2.2
lemma qR {p r ε lo hi s:ℝ} (hr:0<r) (hε:0<ε) (bZ:p+ε*(1/2-lo)≤1)
  (bj:r+ε*(hi-1/2)≤1) (hs:s∈Ioo lo hi) (hp:0<p):
  -(π/2)<T1 p r ε s∧T1 p r ε s<π/2:=by
 have a5:=vB hs.1 hε
 have a6:=vB hs.2 hε
 have b:B1 r ε s∈Ioo (-(π/2)) (π/2):=
  ⟨neg_pi_div_two_lt_arcsin.2 (by linarith),arcsin_lt_pi_div_two.2 (by linarith)⟩
 have c:A1 p ε s∈Ioo (-(π/2)) (π/2):=⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
 exact(yc _ _).add_smul_sub_mem c b ⟨smoothTransition.nonneg s,smoothTransition.le_one s⟩
lemma tj {p r ε lo hi s0:ℝ} {σ h:ℝ×ℝ×ℝ→ℝ} {D:ℝ×ℝ×ℝ→ℂ} {G:ℝ× ℂ→ℝ×ℝ×ℝ}
   {U2:Set (ℝ×ℝ×ℝ)} (hm:StrictMonoOn (T1 p r ε) (Ioo lo hi))
   (L:bc (N1 σ lo hi) (T1 p r ε '' Ioo lo hi) (fun q=>T1 p r ε (σ q)) h D G)
   (H:∀q∈N1 σ lo hi,(q∈U2↔s0<σ q)) {z:C₂} (hz:z∈pV (N1 σ lo hi))
   (h2:aP h G (pc (fun q=>T1 p r ε (σ q)) h z,0)∈pV U2):z∈pV U2:=by
 refine L.ek (P:=fun t=>∃s∈Ioo lo hi,s0<s∧T1 p r ε s=t) ?_ hz h2
 intro q hq
 rw[H q hq]
 constructor
 · intro h
   exact⟨σ q,hq.2,h,rfl⟩
 · rintro⟨s,hs,h3,h4⟩
   rw[←hm.injOn hs hq.2 h4]
   exact h3
lemma tk {χ:ℝ→ℝ} {lo2 c:ℝ} {h:ℝ×ℝ×ℝ→ℝ} {D:ℝ×ℝ×ℝ→ℂ} {G:ℝ× ℂ→ℝ×ℝ×ℝ}
  {J:Set ℝ} {U1:Set (ℝ×ℝ×ℝ)}
  (L:bc (N2 χ lo2) J (fun q=>arcsin (y2 χ q)) h D G)
  (H:∀q∈N2 χ lo2,(q∈U1↔y2 χ q<c)) {z:C₂} (hz:z∈pV (N2 χ lo2))
  (h2:aP h G (pc (fun q=>arcsin (y2 χ q)) h z,0)∈pV U1):z∈pV U1:=by
 refine L.ek (P:=fun t=>sin t<c) ?_ hz h2
 intro q hq
 have h1:=hq.1.2
 rw[H q hq,sin_arcsin (by linarith[h1.1]) (by linarith[h1.2])]
lemma oY:∃(e1 r p ε:ℝ) (χ:ℝ→ℝ),0<e1∧e1<1/4∧r=e1/4 ∧
  p=√(1-r^2/2)∧ε=r^2/8∧ContDiff ℝ ∞ χ∧(∀l≤e1,χ l=0) ∧
  (∀l,1/4≤l→χ l=1)∧(∀l,0≤χ l∧χ l≤1) ∧
  ∀l l',0<l→l≤l'→l'*χ l'-l*χ l≤3/2*(l'-l):=by
 obtain⟨e1,a1,a2,χ,b1,b2,b3,b4,b5⟩:=rY (by norm_num:(0:ℝ)<1/4)
 exact⟨e1,_,_,_,χ,a1,a2,rfl,rfl,rfl,b1,b2,b3,b4,b5⟩
lemma nV {a1 T b R:ℝ} (h0:0≤a1) (h1:a1<1) (hT:4*a1^2<(1+a1^2)^2*(1-T^2))
   (hb:b≤a1) (hR:0<R) (hR2:1-T^2≤R^2):2*b<(1+b^2)*R:=by
 have e2:2*a1<(1+a1^2)*R:=by
   refine yO 2 (by positivity) ?_
   nlinarith[vq hR2 (vn (1+a1^2))]
 rcases xK b 0 with h | h
 · exact(by linarith:2*b≤0).trans_lt (by positivity)
 · refine x8 (a:=1+a1^2) ?_ (by positivity)
   nlinarith[mul_nonneg (sub_nonneg.2 hb) (by nlinarith:0≤1-a1*b),
    vB e2 (by positivity:0<1+b^2)]
lemma lX (a b k x α:ℝ) (l:ℂ):
  (2*a*(aT x α l 0).re+2*b*(aT x α l 0).im-k*(1+normSq (aT x α l 0)))
   * normSq (aq x α)
   = (1+α^2)*(a*sinh (2*x)-k*cosh (2*x))+2*b*α:=by
 have hd:=(normSq_pos.2 (bY x α)).ne'
 have e:aT x α l 0=aS x α/aq x α:=rfl
 have hc:=cosh_sq x
 rw[e,Complex.div_re,Complex.div_im,wL,sinh_two_mul,cosh_two_mul]
 field_simp
 simp only[aS,aq,normSq_mk]
 linear_combination 2*b*α*hc
lemma sa {a1 T β x α:ℝ} (h0:0≤a1) (h1:a1<1)
  (hT:4*a1^2<(1+a1^2)^2*(1-T^2)) (hT1:T^2<1) (hβ:0<β)
  (h2:β^2=1-T^2/2) (hα:-a1≤α):
  (1+α^2)*(T*sinh (2*x)-cosh (2*x))+2*(-β)*α<0 ∧
    (1+α^2)*(-T*sinh (2*x)-cosh (2*x))+2*(-β)*α<0 ∧
    (1+α^2)*(0*sinh (2*x)-β*cosh (2*x))+2*(-1)*α<0:=by
 have c:=cosh_sq (2*x)
 have c1:=one_le_cosh (2*x)
 have b1:β≤1:=by nlinarith[vn T]
 set S:=sinh (2*x)
 set C:=cosh (2*x)
 have key:∀T':ℝ,T'^2=T^2→2*-α*β<(1+α^2)*(C-T'*S):=by
  intro T' hT'
  have r1:1-T^2≤(C-T'*S)^2:=by nlinarith[vn (S-T'*C)]
  have r2:0<C-T'*S:=by
    have:(T'*S)^2<C^2:=by
     rw[vQ,hT']
     nlinarith[vn S]
    linarith[(abs_lt.mp (wM this (by linarith))).2]
  have r3:=nV (b:=-α) h0 h1 hT (by linarith) r2 r1
  rw[wC]at r3
  rcases xK α 0 with h | h
  · have:-α*β≤-α*1:=vq b1 (by linarith)
    linarith
  · have:0<(1+α^2)*(C-T'*S):=by positivity
    have:=mul_pos h hβ
    linarith
 have k1:=key T rfl
 have k2:=key (-T) (wC T)
 have r1:1-T^2≤(β*C)^2:=by
  rw[vQ,h2]
  nlinarith[vn T,vn S]
 have k3:=nV (b:=-α) h0 h1 hT (by linarith) (by positivity) r1
 rw[wC]at k3
 refine⟨by linarith,by linarith,by linarith⟩
lemma se {t:ℝ} {q:Fin 3→ℝ} (h0:0<t) (ht:t≤1/2) (hq:q 0^2<q 2^2) (hq2:0<q 2)
  (hT:q 1/√(q 2^2-q 0^2)<1/2):
  lz ![t,1,1] q<0∧lz ![-t,1+t^2,1] q<0:=by
 have hρ:0<√(q 2^2-q 0^2):=sqrt_pos.mpr (by linarith)
 have kW:√(q 2^2-q 0^2)^2=q 2^2-q 0^2:=sq_sqrt (by linarith)
 rw[div_lt_iff₀ hρ]at hT
 set ρ:=√(q 2^2-q 0^2)
 have key:∀t':ℝ,t'^2=t^2→5/8*ρ<q 2-t'*q 0:=by
  intro t' h
  have ht2:t^2≤1/4:=by nlinarith
  have r2:0≤q 2-t'*q 0:=by
   have:(t'*q 0)^2<q 2^2:=by
    rw[vQ,h]
    nlinarith[vn (q 0)]
   linarith[(abs_lt.mp (wM this hq2.le)).2]
  refine yO 2 r2 ?_
  have e:(q 2-t'*q 0)^2=(1-t^2)*ρ^2+(q 0-t'*q 2)^2:=by
   rw[kW,←h]
   ring
  rw[e]
  nlinarith[vn (q 0-t'*q 2),xZ hρ 2]
 have k1:=key t rfl
 have k2:=key (-t) (wC t)
 have k3:(1+t^2)*q 1≤5/8*ρ:=by
  have a1:(1+t^2)*q 1≤(1+t^2)*(1/2*ρ):=vq hT.le (by positivity)
  have a2:(1+t^2)*(1/2*ρ)≤(5/4)*(1/2*ρ):=
   vy (by nlinarith) (by positivity)
  linarith
 simp only[lz,vU,wq,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
 constructor<;>linarith
lemma nQ {a1:ℝ} (h0:0≤a1) (h1:a1<1):∃t0:ℝ,0<t0∧t0≤1/2∧∀t,0<t→t≤t0 →
  4*a1^2<(1+a1^2)^2*(1-(2*t/(1+t^2))^2)∧(2*t/(1+t^2))^2<1:=by
 have g0:0<1-a1^2:=by nlinarith
 have g:0<(1-a1^2)^2:=by positivity
 have g1:(1-a1^2)^2≤1:=pow_le_one₀ g0.le (by linarith[vn a1])
 refine⟨(1-a1^2)^2/8,by positivity,by linarith,fun t ht0 ht=>?_⟩
 have hX:(2*t/(1+t^2))^2≤t/2:=
  (vD (by positivity) (div_le_self (by positivity) (by nlinarith)) 2).trans (by nlinarith)
 have a3:(1+a1^2)^2≤4:=by nlinarith[vn a1]
 have:=ws a3 hX (vn _) (by norm_num)
 constructor<;>linarith
lemma eN (a b:ℝ):Complex.cosh ⟨a,b⟩=⟨cosh a*cos b,sinh a*sin b⟩:=by
 rw[mk_eq_add_mul_I]
 exact OMA.af.eN a b
lemma pU {a b:ℝ} (hd:cosh (2*a)+cos (2*b)≠0):
   Complex.tanh ⟨a,b⟩=⟨sinh (2*a)/(cosh (2*a)+cos (2*b)),
    sin (2*b)/(cosh (2*a)+cos (2*b))⟩:=by
 have hc:=cosh_sq a
 have hs:=sin_sq_add_cos_sq b
 rw[cosh_two_mul,cos_two_mul]at *
 have hne:Complex.cosh ⟨a,b⟩≠0:=by
   rw[eN]
   intro h
   have h1:cosh a*cos b=0:=vr Complex.re h
   have h2:sinh a*sin b=0:=vr Complex.im h
   apply hd
   linear_combination (1-2*cos b^2)*hc+(-2*sinh a^2)*hs
    + 2*cosh a*cos b*h1+2*sinh a*sin b*h2
 rw[Complex.tanh,wy hne,eN,mk_eq_add_mul_I a b,OMA.af.lK,sinh_two_mul,sin_two_mul]
 apply vo
 · simp only[mul_re]
   rw[xL,xL,←sub_div,wU hd]
   linear_combination sinh a*cos b*(2*hs-hc)
 · simp only[mul_im]
   rw[xL,xL,←x6,wU hd]
   linear_combination cosh a*sin b*hc
lemma ui {q:Fin 3→ℝ} {X T:ℝ} (hq:lz q q=-1) (hq2:0<q 2)
   (hT:T=q 1/√(q 2^2-q 0^2)) (hX:q 0*cosh X=q 2*sinh X):
   (⟨q 0/(1+q 2),q 1/(1+q 2)⟩:ℂ)=Complex.tanh ((⟨X,arcsin T⟩:ℂ)/2):=by
 have hC:=cosh_pos X
 obtain⟨κ,e2⟩:∃κ,q 2=κ*cosh X:=⟨_,(vx _ hC.ne').symm⟩
 have k0:0<κ:=yi (by rwa[←e2]) hC.le
 have e0:q 0=κ*sinh X:=xi hC.ne' (by rw[hX,e2];ring)
 have hρ:q 2^2-q 0^2=κ^2:=by
   rw[e2,e0]
   linear_combination κ^2*cosh_sq X
 rw[hρ,sqrt_sq k0.le]at hT
 have e1:q 1=κ*T:=by rw[hT,vZ _ k0.ne']
 have hq1:κ^2*(1-T^2)=1:=by
   rw[lz,e1]at hq
   linear_combination -hq-hρ
 have hT3:0<1-T^2:=xu (by rw[hq1];exact one_pos) (vn κ)
 have hT4:=abs_lt.1 ((xI T).1 (by linarith))
 have hsin:=sin_arcsin hT4.1.le hT4.2.le
 have hcos:κ*cos (arcsin T)=1:=by
   rw[cos_arcsin,←sq_eq_sq₀ (by positivity) one_pos.le,vQ,sq_sqrt hT3.le,hq1,one_pow]
 have hcp:0<cos (arcsin T):=xu (by rw[hcos];exact one_pos) k0.le
 have e:((⟨X,arcsin T⟩:ℂ)/2)=⟨X/2,arcsin T/2⟩:=by
   apply vo
   · exact Complex.div_ofNat_re _ 2
   · exact Complex.div_ofNat_im _ 2
 have a1:2*(X/2)=X:=by ring
 have a2:2*(arcsin T/2)=arcsin T:=by ring
 have hd:cosh X+cos (arcsin T)≠0:=by positivity
 have hd2:1+q 2≠0:=by positivity
 rw[e,pU (by rw[a1,a2];exact hd),a1,a2,hsin]
 apply vo
 · change q 0/(1+q 2)=sinh X/(cosh X+cos (arcsin T))
   rw[wW hd2 hd,e0,e2]
   linear_combination sinh X*hcos
 · change q 1/(1+q 2)=T/(cosh X+cos (arcsin T))
   rw[wW hd2 hd,e1,e2]
   linear_combination T*hcos
lemma ug {χ:ℝ→ℝ} {z:C₂} (hz:z∈complexBall) (h0:0<(nl z).re) (jd:χ (nl z).re=1):
  (⟨ak z 0/(1+ak z 2),ak z 1/(1+ak z 2)⟩:ℂ)
   = Complex.tanh (pc (fun q=>arcsin (y2 χ q)) (h2 χ) z/2):=by
 obtain⟨q,v,b1,b2,b3,b4,b5,b6⟩:=eR hz
 have hp:ak z=q:=by rw[←b6];exact dD b1 b2 b3 b5
 have hb:ah z^2+(nl z).re^2+(nl z).im^2<1:=by
  have:=eu hz
  rw[normSq_apply]at this
  nlinarith
 obtain⟨c1,c2⟩:=uf (x:=nx z) h0 hb jd b1 b2 b3 b4 b5 (b6.trans (cE hz).symm)
 rw[hp]
 exact ui b1 b5 c1 c2
end OMA.ap
namespace OMA.T7
open OMA.ap
lemma ib {v q:Fin 3→ℝ} {k:ℝ} (hk:0≤k) (hv:lz v v≤-k^2) (hv2:0<v 2)
  (hq:lz q q=-1) (hq2:0<q 2):k≤-lz v q:=by
 unfold lz at hv hq ⊢
 have a2:q 0^2+q 1^2=q 2^2-1:=by linarith
 have a5:=vy (by linarith:v 0^2+v 1^2≤v 2^2-k^2)
  (by positivity:0≤q 0^2+q 1^2)
 have k1:k≤v 2:=by nlinarith[vn (v 0),vn (v 1)]
 have q1:1≤q 2:=by nlinarith[vn (q 0),vn (q 1)]
 have a7:(v 0*q 0+v 1*q 1)^2≤(v 2*q 2-k)^2:=by
  have:(v 0*q 0+v 1*q 1)^2≤(v 0^2+v 1^2)*(q 0^2+q 1^2):=by
   nlinarith[vn (v 0*q 1-v 1*q 0)]
  rw[a2]at this a5
  nlinarith[vn (v 2-k*q 2)]
 linarith[(abs_le.1 (abs_le_of_sq_le_sq a7 (by nlinarith))).2]
end OMA.T7
namespace OMA.aL
open OMA.ap OMA.af Complex ComplexConjugate
lemma nq {A B a b K s X:ℝ} (ha:0≤a) (hb:0≤b) (haA:a<A) (hbB:b<B)
  (hK:0≤K) (hKAB:A*B≤K^2) (hs:0≤s) (hs2:s^2=a*b) (hX:K-s≤X):
  K^2/(A*B)≤X^2/((A-a)*(B-b)):=by
 have hA:=ha.trans_lt haA
 have hB:=hb.trans_lt hbB
 have hAB:=mul_pos hA hB
 obtain⟨r,hr,hr2⟩:∃r:ℝ,0≤r∧r^2=A*B:=⟨_,xv _,vI hAB.le⟩
 have hrK:r≤K:=wX (hr2.trans_le hKAB) hK
 have hsr:s≤r:=wX (by rw[hr2,hs2];gcongr) hr
 have h1:2*(r*s)≤A*b+a*B:=wX (by
  have:(2*(r*s))^2=4*((A*B)*(a*b)):=by rw[←hr2,←hs2];ring
  nlinarith[vn (A*b-a*B)]) (by positivity)
 rw[yb hAB (mul_pos (sub_pos.2 haA) (sub_pos.2 hbB))]
 have h4:=vD (mul_nonneg hK (sub_nonneg.2 hsr)) (by
  nlinarith[vq hX hr,mul_nonneg hs (sub_nonneg.2 hrK)]:K*(r-s)≤r*X) 2
 have h5:=vq (by nlinarith:(A-a)*(B-b)≤(r-s)^2) (vn K)
 rw[vQ,vQ,hr2]at h4
 linarith
def aG (z z':C₂):ℝ:=
 normSq (z 0*conj (z' 0)+z 1*conj (z' 1)-1) /
  ((
   1-normSq (z 0)-normSq (z 1)) *
   (1-normSq (z' 0)-normSq (z' 1)))-1
lemma rm (z z':C₂):aG z z'=aG z' z:=by
 unfold aG
 rw[←normSq_conj (z 0*_+_-1)]
 simp only[map_sub,map_add,map_mul,conj_conj,map_one,wF]
abbrev qq (z:C₂):ℝ:=1-normSq (z 0)-normSq (z 1)
lemma dO {z:C₂} (hz:z∈complexBall):
  0<qq z:=by
 linarith[(mem_ball_iff z).1 hz]
lemma pM (y:C₂):normSq (y 0*conj (y 0)+y 1*conj (y 1)-1) =
  qq y*qq y:=by
 rw[mul_conj,mul_conj,←ofReal_add,←ofReal_one,←ofReal_sub,
  normSq_ofReal]
 ring
lemma iI {δ:ℝ} (cD:0<δ) (z:complexBall):
  {y:complexBall | aG z.val y.val<δ}∈nhds z:=by
 have h0:=(mul_pos (dO z.2) (dO z.2)).ne'
 have hc:ContinuousAt (fun y:complexBall=>aG z.val y.val) z:=by
  unfold aG
  have c:=fun i=>(xt i).comp (xc (p:=(· ∈complexBall)))
  have n:=fun i=>continuous_normSq.comp (c i)
  have j:=fun i=>continuous_conj.comp (c i)
  exact .sub (.div (continuous_normSq.comp (((vt.mul (j 0)).add
   (vt.mul (j 1))).sub vt)).continuousAt (vt.mul
   ((vt.sub (n 0)).sub (n 1))).continuousAt h0) continuousAt_const
 refine hc.eventually_lt continuousAt_const ?_
 rwa[aG,pM,div_self h0,sub_self]
lemma kh {a0 a1 a2 b0 b1 b2:ℂ} (ha:a2≠0) (hb:b2≠0):
  aG ![a0/a2,a1/a2] ![b0/b2,b1/b2] =
   normSq (a0*conj b0+a1*conj b1-a2*conj b2) /
    ((
     normSq a2-normSq a0-normSq a1) *
     (normSq b2-normSq b0-normSq b1))-1:=by
 have hb':conj b2≠0:=(map_ne_zero _).2 hb
 have na:=(normSq_pos.2 ha).ne'
 have nb:=(normSq_pos.2 hb).ne'
 have e1:a0/a2*conj (b0/b2)+a1/a2*conj (b1/b2)-1 =
   (a0*conj b0+a1*conj b1-a2*conj b2) /
    (a2*conj b2):=by
  rw[xr,xr]
  field_simp
 have e2:∀{a b c:ℂ},normSq c≠0→1-normSq (a/c)-normSq (b/c) =
   (normSq c-normSq a-normSq b)/normSq c:=fun h=>by
  rw[normSq_div,normSq_div,sub_div,sub_div,div_self h]
 simp only[aG,vU,wq]
 rw[e1,e2 na,e2 nb,normSq_div,normSq_mul,normSq_conj,div_mul_div_comm,
  vJ (yL na nb)]
open Matrix in
lemma rj {M:M3} (hM:Mᴴ*H*M=H) (par:Bool) {z z':C₂}
   (hz:z∈complexBall) (hz':z'∈complexBall):
   aG (aE M par z) (aE M par z')=aG z z':=by
 have key:∀{z z':C₂},z∈complexBall→z'∈complexBall→ aG (proj M z) (proj M z')=aG z z':=by
   intro z z' hz hz'
   have p:num M 0 z*conj (num M 0 z')+num M 1 z*conj (num M 1 z')-num M 2 z*conj (num M 2 z') =
     z 0*conj (z' 0)+z 1*conj (z' 1)-1:=by
    have e:=fun i j=>wd (wd hM i) j
    simp[Fin.forall_fin_succ,wt,Fin.sum_univ_three,H]at e
    obtain⟨⟨h00,h01,h02⟩,⟨h10,h11,h12⟩,h20,h21,h22⟩:=e
    simp only[num,map_add,map_mul]
    linear_combination (conj (z' 0)*z 0)*h00+(conj (z' 0)*z 1)*h01
     + (conj (z' 0))*h02+(conj (z' 1)*z 0)*h10
     + (conj (z' 1)*z 1)*h11+(conj (z' 1))*h12+z 0*h20+z 1*h21+h22
   have k:∀y:C₂,normSq (num M 2 y)-normSq (num M 0 y) -
    normSq (num M 1 y)=qq y:=fun y=>by
    linarith[kQ hM y]
   unfold proj
   rw[kh (eY hM hz) (eY hM hz'),p,k,k]
   rfl
 refine(key (e8 par hz) (e8 par hz')).trans ?_
 cases par
 · rfl
 · change aG (fun i=>conj (z i)) (fun i=>conj (z' i))=_
   have:conj (z 0)*conj (conj (z' 0))+conj (z 1)*conj (conj (z' 1))-1 =
    conj (z 0*conj (z' 0)+z 1*conj (z' 1)-1):=by simp
   simp only[aG,this,normSq_conj]
def gb (x α:ℝ) (l:ℂ):C₂:=
 ![(⟨Real.sinh x,α*Real.cosh x⟩:ℂ)/⟨Real.cosh x,α*Real.sinh x⟩,
  l/⟨Real.cosh x,α*Real.sinh x⟩]
lemma mV {x α x' α':ℝ} {l l':ℂ} (h:α^2+normSq l<1)
  (h':α'^2+normSq l'<1):
  (α-α')^2≤aG (gb x α l) (gb x' α' l'):=by
 have hc:∀y β,(⟨Real.cosh y,β*Real.sinh y⟩:ℂ)≠0:=bY
 have hN:∀(y β:ℝ) (m:ℂ),normSq (⟨Real.cosh y,β*Real.sinh y⟩:ℂ) -
   normSq (⟨Real.sinh y,β*Real.cosh y⟩:ℂ)-normSq m =
   1-β^2-‖m‖^2:=by
  intro y β m
  rw[normSq_mk,normSq_mk,normSq_eq_norm_sq]
  linear_combination (1-β^2)*wN y
 rw[normSq_eq_norm_sq]at h h'
 unfold gb
 rw[kh (hc x α) (hc x' α'),hN,hN,normSq_eq_norm_sq]
 set T:ℂ:=(⟨Real.sinh x,α*Real.cosh x⟩:ℂ) *
   conj (⟨Real.sinh x',α'*Real.cosh x'⟩:ℂ)+l*conj l' -
   (⟨Real.cosh x,α*Real.sinh x⟩:ℂ) *
    conj (⟨Real.cosh x',α'*Real.sinh x'⟩:ℂ)with hT
 have hre:(T-l*conj l').re=-((1-α*α')*Real.cosh (x-x')):=by
  rw[Real.cosh_sub,hT]
  simp only[sub_re,add_re,mul_re,conj_re,conj_im]
  ring
 have l0:=vn ‖l‖
 have l0':=vn ‖l'‖
 have hP0:0<1-α*α':=by nlinarith[vn (α-α')]
 have h2:=abs_re_le_norm (T-l*conj l')
 rw[hre,abs_neg,abs_of_pos (mul_pos hP0 (xy _))]at h2
 have h3:=norm_sub_le T (l*conj l')
 rw[norm_mul,norm_conj]at h3
 have k:=nq l0 l0' (by linarith:_<1-α^2) (by linarith:_<1-α'^2) hP0.le
  (by nlinarith[vn (α-α')]) (mul_nonneg (norm_nonneg l) (norm_nonneg l')) (vQ _ _ 2) (X:=‖T‖)
  (by nlinarith[Real.one_le_cosh (x-x')])
 have hA:0<1-α^2:=by linarith
 have hB:0<1-α'^2:=by linarith
 have:1+(α-α')^2≤(1-α*α')^2/((1-α^2)*(1-α'^2)):=by
  rw[wx (mul_pos hA hB)]
  have:(1-α^2)*(1-α'^2)≤1:=mul_le_one₀ (by nlinarith) hB.le (by nlinarith)
  nlinarith[mul_nonneg (sub_nonneg.2 this) (vn (α-α'))]
 linarith
lemma sw {B:Type*} {d:B→B→ℝ} {f:B→ℝ}
  (hf:∀x y,(f x-f y)^2≤d x y) {a b δ:ℝ} (hab:b<a) (cD:δ≤(a-b)^2)
  {p q:B} (hp:f p≤-a) (hq:-b≤f q):δ≤d p q:=by
 nlinarith[hf p q]
lemma oK {z w:C₂} (hz:z∈complexBall) (hw:w∈complexBall):
  -lz (aa (z 0)) (aa (w 0))≤1+2*aG z w:=by
 have a0:=normSq_nonneg (z 1)
 have b0:=normSq_nonneg (w 1)
 have hz:=dO hz
 have hw:=dO hw
 have hA:0<1-normSq (z 0):=by linarith
 have hB:0<1-normSq (w 0):=by linarith
 have key:=nq a0 b0 (sub_pos.1 hz) (sub_pos.1 hw) (norm_nonneg (z 0*conj (w 0)-1)) (by
   rw[←normSq_eq_norm_sq]
   simp[normSq_apply]
   nlinarith[vn ((z 0).re-(w 0).re),vn ((z 0).im-(w 0).im)]) (norm_nonneg (z 1*conj (w 1)))
  (by rw[←normSq_eq_norm_sq,normSq_mul,normSq_conj])
  (X:=‖z 0*conj (w 0)+z 1*conj (w 1)-1‖) (by
   have h:=norm_sub_norm_le (z 0*conj (w 0)-1) (-(z 1*conj (w 1)))
   rw[norm_neg]at h
   refine h.trans_eq ?_
   congr 1
   ring)
 rw[←normSq_eq_norm_sq,←normSq_eq_norm_sq]at key
 have e:-lz (aa (z 0)) (aa (w 0))=1+2*(normSq (z 0*conj (w 0)-1) /
   ((1-normSq (z 0))*(1-normSq (w 0)))-1):=by
  have hA':=hA.ne'
  have hB':=hB.ne'
  simp only[lz,aa,Matrix.cons_val]
  field_simp
  simp[normSq_apply]
  ring
 unfold aG
 linarith
lemma mU {z w:C₂} (hz:z∈complexBall) (hw:w∈complexBall):
  0≤aG z w:=by
 have b:∀{z:C₂},z∈complexBall→normSq (z 0)<1:=fun{z} h=>by
  linarith[dO h,normSq_nonneg (z 1)]
 linarith[oK hz hw,OMA.T7.ib zero_le_one (by rw[bz (b hz)];norm_num) (bC (b hz)) (bz (b hw))
  (bC (b hw))]
lemma lj {t:ℝ} (h0:0≤t) (h1:t≤1) (u v:ℂ):
  normSq ((t:ℂ)*u+((1-t:ℝ):ℂ)*v) ≤
   t*normSq u+(1-t)*normSq v:=by
 have h3:=mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (normSq_nonneg (u-v))
 simp only[normSq_apply,add_re,add_im,re_ofReal_mul,
  im_ofReal_mul,sub_re,sub_im]at h3 ⊢
 linarith
def dF (f y:C₂) (t:ℝ):C₂:=
 fun i=>(t:ℂ)*f i+((1-t:ℝ):ℂ)*y i
lemma pL {f y:C₂} {t:ℝ} (h0:0≤t) (h1:t≤1):
  t*qq f +
   (1-t)*qq y ≤
   qq (dF f y t):=by
 unfold dF
 linarith[lj h0 h1 (f 0) (y 0),lj h0 h1 (f 1) (y 1)]
lemma jE {f y:C₂} (hf:f∈complexBall) (hy:y∈complexBall) {t:ℝ} (h0:0≤t)
   (h1:t≤1):dF f y t∈complexBall:=by
 have h2:=pL (f:=f) (y:=y) h0 h1
 rw[mem_ball_iff]
 rcases h0.eq_or_lt with rfl | h
 · linarith[dO hy]
 · linarith[mul_pos h (dO hf),mul_nonneg (sub_nonneg.2 h1) (dO hy).le]
lemma rl {f y:C₂} (hf:f∈complexBall) (hy:y∈complexBall) {t:ℝ}
  (h0:0≤t) (h1:t≤1):aG (dF f y t) y≤aG f y:=by
 have hr:=mU hf hy
 have qy:=dO hy
 have hq:=pL (f:=f) (y:=y) h0 h1
 have e1:normSq (f 0*conj (y 0)+f 1*conj (y 1)-1) =
    (1+aG f y)*(qq f *
     qq y):=by
  unfold aG
  rw[add_sub_cancel,vx _ (mul_pos (dO hf) qy).ne']
 have h3:=lj h0 h1 (f 0*conj (y 0)+f 1*conj (y 1)-1) (y 0*conj (y 0)+y 1*conj (y 1)-1)
 rw[e1,pM]at h3
 have e:aG (dF f y t) y+1≤1+aG f y:=by
  conv_lhs=>unfold aG
  rw[sub_add_cancel,wr (mul_pos (dO (jE hf hy h0 h1)) qy)]
  refine(le_of_eq_of_le (vr _ ?_) h3).trans ?_
  · unfold dF
    push_cast
    ring
  · nlinarith[vq hq (mul_nonneg (by linarith:0≤1+aG f y) qy.le),
     mul_nonneg hr (mul_nonneg (sub_nonneg.2 h1) (mul_nonneg qy.le qy.le))]
 linarith
lemma rK {g:complexBall→ℝ} (hg:Continuous g)
  (f y:complexBall) (hf:0≤g f) (hy:g y≤0):
  ∃p,g p=0∧aG p.val y.val≤aG f.val y.val:=by
 have hγ:Continuous fun t:unitInterval=>
   (⟨dF f.1 y.1 t.1,jE f.2 y.2 t.2.1 t.2.2⟩:complexBall):=by
  refine Continuous.subtype_mk ?_ _
  unfold dF
  fun_prop
 obtain⟨t,ht⟩:=xO (hg.comp hγ)
  ⟨0,hy.trans_eq' (vr g (vA (by funext j;simp[dF])))⟩
  ⟨1,hf.trans_eq (vr g (vA (by funext j;simp[dF])))⟩
 exact⟨_,ht,rl f.2 y.2 t.2.1 t.2.2⟩
end OMA.aL
namespace OMA.T7
open OMA.ap OMA.aL
def TT (t:ℝ):ℝ:=2*t/(1+t^2)
def aB (t:ℝ):ℝ:=sqrt (1-TT t^2/2)
def nC (t:ℝ):Fin 5→Fin 3→ℝ:=
 ![![-((1+t^2)/(1-t^2)),0,-(2*t/(1-t^2))],
  ![-sqrt 2,sqrt 2*aB t/TT t,-(sqrt 2/TT t)],
  ![0,sqrt 2/TT t,-(sqrt 2*aB t/TT t)],
  ![sqrt 2,sqrt 2*aB t/TT t,-(sqrt 2/TT t)],
  ![(1+t^2)/(1-t^2),0,-(2*t/(1-t^2))]]
def nR (t:ℝ):Fin 4→Fin 3→ℝ:=
 ![![-(1/sqrt (1-t^2)),0,-(t/sqrt (1-t^2))],
  ![-1,-(1/t),-(1/t)],
  ![t/sqrt (3*t^2+t^4),-((1+t^2)/sqrt (3*t^2+t^4)),
   -(1/sqrt (3*t^2+t^4))],
  ![1/sqrt (1-t^2),0,-(t/sqrt (1-t^2))]]
def cM (n:Fin 3→ℝ) (o:ℂ):M3:=
 !![(⟨n 0,n 1⟩:ℂ),0,-(n 2:ℂ);0,o,0;(n 2:ℂ),0,-(conj (⟨n 0,n 1⟩:ℂ))]
def gM (t:ℝ):Fin 7→M3:=
 ![ao (nR t 0),ao (nR t 1),ao (nR t 2),ao (nR t 3),
  cM (nC t 3) I,cM (nC t 2) 1,cM (nC t 1) I]
def gp:Fin 7→Bool:=![true,false,true,true,true,true,true]
def aI (t:ℝ) [MulAction W7 complexBall]:Prop:=
 ∀(i:Fin 7) (z:complexBall),(r7 i•z).1=aE (gM t i) (gp i) z.1
def Tw (q:Fin 3→ℝ):ℝ:=q 1/sqrt (q 2^2-q 0^2)
def H1 (t:ℝ) (i:Fin 5):Set complexBall:={z | lz (nC t i) (OMA.af.aa (z.1 0))<0}
def K1 (t:ℝ) (i:Fin 5):Set complexBall:={z | lz (nC t i) (OMA.af.aa (z.1 0))=0}
def H2 (t:ℝ) (i:Fin 4):Set complexBall:={z | lz (nR t i) (ak z.1)<0}
def K2 (t:ℝ) (i:Fin 4):Set complexBall:={z | lz (nR t i) (ak z.1)=0}
def HE (t:ℝ) (i:Fin 2):Set complexBall:=H1 t (![0,4] i)
def KE (t:ℝ) (i:Fin 2):Set complexBall:=K1 t (![0,4] i)
def bn (a:ℝ):Set complexBall:={z | ah z.1≤-a}
def bo:Set complexBall:={z | 1/2≤Tw (ak z.1)}
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af
lemma dg (a b:Fin 3→ℝ):lz a b=lz b a:=by unfold lz;ring
lemma td (a b c x y z:ℝ):lz ![a,b,c] ![x,y,z]=a*x+b*y-c*z:=rfl
variable {t:ℝ} (h0:0<t) (h1:t≤1/2)
include h0 h1
lemma j6:0<TT t∧TT t<1:=by
 unfold TT
 exact⟨by positivity,(wT (by positivity)).2 (by nlinarith)⟩
lemma m5:
  0<aB t∧aB t^2=1-TT t^2/2:=by
 obtain⟨a,b⟩:=j6 h0 h1
 have h:0<1-TT t^2/2:=by nlinarith
 exact⟨vG.2 h,vI h.le⟩
lemma fY:
   ∃c s r p k:ℝ,nC t=![![-c,0,-s],![-r,p,-k],![0,k,-p],![r,p,-k],![c,0,-s]] ∧
    0<c∧0<s∧0<r∧0<p∧0<k∧c^2-s^2=1∧r^2=2∧k^2-p^2=1 ∧
    s*k=c*r:=by
 obtain⟨T0,T1⟩:=j6 h0 h1
 obtain⟨b0,b1⟩:=m5 h0 h1
 have d:0<1-t^2:=by nlinarith
 have r2:√2^2=2:=vI (by norm_num)
 refine⟨_,_,_,_,_,rfl,by positivity,by positivity,by positivity,by positivity,by positivity,?_,r2,?_,?_⟩
 · have:=d.ne'
   field_simp
   ring
 · rw[wi,wi,vQ,r2,b1]
   field_simp
   ring
 · have:=d.ne'
   unfold TT
   field_simp
lemma fZ (i:Fin 5):nC t i 2<0:=by
 obtain⟨c,s,r,p,k,e,c0,s0,r0,p0,k0,-⟩:=fY h0 h1
 rw[e]
 fin_cases i<;>simp[*]
lemma bk (i:Fin 5):lz (nC t i) (nC t i)=1:=by
 obtain⟨c,s,r,p,k,e,c0,s0,r0,p0,k0,a1,a2,a3,a4⟩:=fY h0 h1
 rw[e]
 fin_cases i<;>simp[lz]<;>linarith
lemma ee:
  ∀i j,bt 5 i j→lz (nC t j) (nC t i)=0:=by
 obtain⟨c,s,r,p,k,e,c0,s0,r0,p0,k0,a1,a2,a3,a4⟩:=fY h0 h1
 rw[e]
 intro i j h
 fin_cases i<;>fin_cases j<;>simp[bt]at h<;>simp[lz]<;>linarith
lemma fC:
  ∀i j,i≠j→¬bt 5 i j→lz (nC t i) (nC t j)< -1:=by
 obtain⟨c,s,r,p,k,e,c0,s0,r0,p0,k0,a1,a2,a3,a4⟩:=fY h0 h1
 have s2:=xZ s0 2
 have sp:1<s*p:=by
  have:(s*p)^2=2+s^2:=by
   linear_combination -s^2*a3+(s*k+c*r)*a4+c^2*a2+2*a1
  nlinarith[mul_pos s0 p0]
 have cr:1<c*r:=by
  have:(c*r)^2=2+2*s^2:=by linear_combination c^2*a2+2*a1
  nlinarith[mul_pos c0 r0]
 rw[e]
 intro i j hi h
 fin_cases i<;>fin_cases j<;>simp[bt]at h hi<;>simp[lz]<;>linarith
lemma dY:
   ∃u j e:ℝ,nR t=![![-u,0,-(t*u)],![-1,-j,-j],![t*e,-((1+t^2)*e),-e],
     ![u,0,-(t*u)]] ∧
    0<u∧0<j∧0<e∧u^2*(1-t^2)=1∧j*t=1∧e^2*(3*t^2+t^4)=1:=by
 have d:0<1-t^2:=by nlinarith
 have d2:0<3*t^2+t^4:=by positivity
 refine⟨1/√(1-t^2),1/t,1/√(3*t^2+t^4),by simp only[yl];rfl,
   by positivity,by positivity,by positivity,?_,xM h0.ne',?_⟩
 · rw[wi,vI d.le,one_pow,xM d.ne']
 · rw[wi,vI d2.le,one_pow,xM d2.ne']
lemma jo (i:Fin 4):nR t i 2<0:=by
 obtain⟨u,j,e,he,u0,j0,e0,-⟩:=dY h0 h1
 rw[he]
 fin_cases i<;>simp[*]
lemma bA (i:Fin 4):lz (nR t i) (nR t i)=1:=by
 obtain⟨u,j,e,he,u0,j0,e0,a1,a2,a3⟩:=dY h0 h1
 rw[he]
 fin_cases i<;>simp[lz]<;>linarith
lemma f6:
  ∀i j,bt 4 i j→lz (nR t j) (nR t i)=0:=by
 obtain⟨u,j,e,he,u0,j0,e0,a1,a2,a3⟩:=dY h0 h1
 have b:t*u*j=u:=by linear_combination u*a2
 have b':j*t^2*e=t*e:=by linear_combination t*e*a2
 rw[he]
 intro i j h
 fin_cases i<;>fin_cases j<;>simp[bt]at h<;>simp[lz]<;>linarith
lemma gT:
  ∀i j,i≠j→¬bt 4 i j→lz (nR t i) (nR t j)< -1:=by
 obtain⟨u,j,e,he,u0,j0,e0,a1,a2,a3⟩:=dY h0 h1
 have b:t*u*j=u:=by linear_combination u*a2
 have u2:0<t^2*u^2:=by positivity
 have u1:1<u:=by nlinarith
 have x0:0<t*u*e:=by positivity
 have x1:1<2*(t*u*e):=by
  have e1:(t*u*e)^2*((1-t^2)*(3+t^2))=1:=by
   linear_combination (e^2*(3*t^2+t^4))*a1+a3
  have:=vq (by nlinarith:(1-t^2)*(3+t^2)≤3) (vn (t*u*e))
  nlinarith
 rw[he]
 intro i j hi h
 fin_cases i<;>fin_cases j<;>simp[bt]at h hi<;>simp[lz]<;>linarith
end OMA.T7
namespace OMA.T7
open Complex ComplexConjugate
open OMA.ap OMA.aL Matrix
lemma k7 {n n':Fin 3→ℝ} {r:ℝ} (h:lz n n'=r):(n 0:ℂ)*n' 0+n 1*n' 1-n 2*n' 2=r:=by
 exact_mod_cast h
lemma gd {n:Fin 3→ℝ} (hn:lz n n=1):(ao n)ᴴ*H*ao n=H:=by
 have h:=k7 hn
 push_cast at h
 ext i j
 simp only[wt,Fin.sum_univ_three,yr]
 fin_cases i<;>fin_cases j<;>simp[ao,H,-mul_eq_zero]<;>grind
lemma pC (n:Fin 3→ℝ):cj (ao n)=ao n:=by
 have h2:conj (2:ℂ)=2:=map_ofNat _ 2
 ext i j
 fin_cases i<;>fin_cases j<;>simp[cj,ao,h2]
lemma ue {n:Fin 3→ℝ} (hn:lz n n=1) (p:Bool):ao n*cK p (ao n)=1:=by
 have h:=k7 hn
 push_cast at h
 have:ao n*ao n=1:=by
  ext i j
  simp only[wt,Fin.sum_univ_three]
  fin_cases i<;>fin_cases j<;>simp[ao,-mul_eq_zero]<;>grind
 cases p<;>simpa[cK,pC]
lemma ub {n n':Fin 3→ℝ} (hn:lz n' n=0) (p q:Bool):
  ao n*cK p (ao n')=ao n'*cK q (ao n):=by
 have h:=k7 hn
 push_cast at h
 have:ao n*ao n'=ao n'*ao n:=by
  ext i j
  simp only[wt,Fin.sum_univ_three]
  fin_cases i<;>fin_cases j<;>simp[ao,-mul_eq_zero]<;>grind
 cases p<;>cases q<;>simpa[cK,pC]
lemma iL {n:Fin 3→ℝ} {o:ℂ} (hn:lz n n=1) (ho:conj o*o=1):
  (cM n o)ᴴ*H*cM n o=H:=by
 unfold lz at hn
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[cM,H,wt,Fin.sum_univ_three,yr,ho] <;>
  (apply vo<;>simp<;>linarith)
lemma ko {n:Fin 3→ℝ} {o:ℂ} (hn:lz n n=1) (ho:o*conj o=1):
  cM n o*cj (cM n o)=1:=by
 unfold lz at hn
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[cM,cj,wt,Fin.sum_univ_three,ho] <;>
  (apply vo<;>simp<;>linarith)
lemma rp {n n':Fin 3→ℝ} {o o':ℂ} (hn:lz n n'=0)
  (ho:o*conj o'=-(o'*conj o)):
  cM n o*cj (cM n' o')=(-1:ℂ)•(cM n' o'*cj (cM n o)):=by
 unfold lz at hn
 ext i j
 simp only[cj,wt,Fin.sum_univ_three,Matrix.map_apply,Matrix.smul_apply]
 fin_cases i<;>fin_cases j<;>simp[cM,ho] <;>
  (apply vo<;>simp<;>linarith)
section group
variable {t:ℝ} (h0:0<t) (h1:t≤1/2)
include h0 h1
lemma oQ:∃u:ℝ,u^2*(1-t^2)=1∧nR t 0=![-u,0,-(t*u)] ∧
  nR t 3=![u,0,-(t*u)]∧nC t 0=![-(2*u^2-1),0,-(2*t*u^2)] ∧
  nC t 4=![2*u^2-1,0,-(2*t*u^2)]:=by
 have d:0<1-t^2:=by nlinarith
 have d':=d.ne'
 have hu:(1/√(1-t^2))^2=1/(1-t^2):=by rw[wi,vI d.le,one_pow]
 have e:2*(1/(1-t^2))-1=(1+t^2)/(1-t^2):=by
  field_simp
  ring
 exact⟨1/√(1-t^2),by rw[hu,xM d'],by rw[yl];rfl,
  by rw[yl];rfl,by rw[hu,e,yl];rfl,by rw[hu,e,yl];rfl⟩
lemma la:ao (nR t 0)=cM (nC t 0) 1:=by
 obtain⟨u,hu,e1,-,e2,-⟩:=oQ h0 h1
 rw[e1,e2]
 ext i j
 fin_cases i<;>fin_cases j<;>apply vo<;>simp[ao,cM,←ofReal_pow]<;>linarith
lemma lb:ao (nR t 3)=-cM (nC t 4) (-1):=by
 obtain⟨u,hu,-,e1,-,e2⟩:=oQ h0 h1
 rw[e1,e2]
 ext i j
 fin_cases i<;>fin_cases j<;>apply vo<;>simp[ao,cM,←ofReal_pow]<;>linarith
lemma i5 (i:Fin 7):(gM t i)ᴴ*H*gM t i=H:=by
 have hI:conj I*I=1:=by simp
 have r:=fun i=>gd (bA h0 h1 i)
 fin_cases i
 exacts[r 0,r 1,r 2,r 3,iL (bk h0 h1 3) hI,iL (bk h0 h1 2) (by simp),
  iL (bk h0 h1 1) hI]
lemma su (i:Fin 7):gM t i*cK (gp i) (gM t i)=1:=by
 have hI:I*conj I=1:=by simp
 have r:=fun i=>ue (bA h0 h1 i)
 fin_cases i
 exacts[r 0 true,r 1 false,r 2 true,r 3 true,ko (bk h0 h1 3) hI,
  ko (bk h0 h1 2) (by simp),ko (bk h0 h1 1) hI]
lemma sr (i:Fin 7):∃k:ℂ,k≠0 ∧
   gM t i*cK (gp i) (gM t (i+1))=k•(gM t (i+1)*cK (gp (i+1)) (gM t i)):=by
 have m1:(-1:ℂ)≠0:=by norm_num
 have r:=fun i j a p q=>(ub (f6 h0 h1 i j a) p q).trans (one_smul ℂ _).symm
 have c:=fun i j a o o'=>rp (o:=o) (o':=o') (ee h0 h1 i j a)
 fin_cases i
 · exact⟨1,wl,r 0 1 (.inl rfl) true false⟩
 · exact⟨1,wl,r 1 2 (.inl rfl) false true⟩
 · exact⟨1,wl,r 2 3 (.inl rfl) true true⟩
 · refine⟨-1,m1,?_⟩
   change ao (nR t 3)*cj (cM (nC t 3) I)=(-1:ℂ)•(cM (nC t 3) I*cj (ao (nR t 3)))
   have:cj (-cM (nC t 4) (-1))=-cj (cM (nC t 4) (-1)):=by
    ext
    simp[cj]
   rw[lb h0 h1,this,neg_mul,mul_neg,c 3 4 (.inl rfl) _ _ (by simp),smul_neg]
 · exact⟨-1,m1,c 2 3 (.inl rfl) _ _ (by simp)⟩
 · exact⟨-1,m1,c 1 2 (.inl rfl) _ _ (by simp)⟩
 · refine⟨-1,m1,?_⟩
   change cM (nC t 1) I*cj (ao (nR t 0))=(-1:ℂ)•(ao (nR t 0)*cj (cM (nC t 1) I))
   rw[la h0 h1]
   exact c 0 1 (.inl rfl) _ _ (by simp)
lemma r6:
  ∃A:MulAction W7 complexBall,@aI t A:=by
 have u:=i5 h0 h1
 let g (i:Fin 7):Equiv.Perm complexBall:=Function.Involutive.toPerm
  (fun z=>⟨aE (gM t i) (gp i) z.1,mX (u i) _ z.2⟩) fun z=>vA (by
   change aE _ _ (aE _ _ z.1)=z.1
   rw[iJ _ (u i) _ _ z.2,su h0 h1,Bool.xor_self,mY])
 obtain⟨ψ,h⟩:=kG g (fun i=>Equiv.ext fun z=>(g i).left_inv z) (fun i=>Equiv.ext fun z=>
  vA (by
   change aE _ _ (aE _ _ z.1)=aE _ _ (aE _ _ z.1)
   obtain⟨k,hk,h⟩:=sr h0 h1 i
   rw[iJ _ (u _) _ _ z.2,iJ _ (u _) _ _ z.2,h,kl _ hk,Bool.xor_comm]))
 exact⟨MulAction.compHom complexBall ψ,fun i z=>vr (fun f:Equiv.Perm complexBall=>(f z).1) (h i)⟩
end group
def dB:W7 →* ℤˣ:=(gQ fun i=>if i=1 then 1 else -1).choose
lemma ln (i:Fin 7):dB (r7 i)=if i=1 then 1 else -1:=
 (gQ fun i=>if i=1 then 1 else -1).choose_spec i
lemma sz:∀(i:Fin 7) (p:Bool) (x:ℤˣ),(p=true↔x=-1) →
 (xor (gp i) p=true↔(if i=1 then 1 else -1)*x=-1):=by decide
section act
variable {t:ℝ} [MulAction W7 complexBall]
open Classical in
def ai (w:W7) (z:C₂):C₂:=
 if h:z∈complexBall then(w•(⟨z,h⟩:complexBall)).1 else z
lemma b8 (w:W7) {z:C₂} (hz:z∈complexBall):ai w z=(w•(⟨z,hz⟩:complexBall)).1:=
 dif_pos hz
lemma ic:∀w,∀z∈complexBall,ai w z∈complexBall:=fun w z hz=>by
 rw[b8 w hz]
 exact xW _
lemma ii:∀z∈complexBall,ai 1 z=z:=fun z hz=>by rw[b8 1 hz,one_smul]
lemma ig:∀w w',∀z∈complexBall,ai (w*w') z=ai w (ai w' z):=fun w w' z hz=>by
 rw[b8 _ hz,b8 w' hz,b8 w (xW _),mul_smul]
lemma lD (ag:aI t) (i:Fin 7) {z:C₂} (hz:z∈complexBall):
  ai (r7 i) z=aE (gM t i) (gp i) z:=by
 rw[b8 _ hz,ag]
variable (h0:0<t) (h1:t≤1/2) (ag:aI t)
include h0 h1 ag
lemma ie (w:W7):∃(M:M3) (par:Bool),Mᴴ*H*M=H ∧
   (par=true↔dB w=-1)∧∀z∈complexBall,ai w z=aE M par z:=by
 refine(ei bE ew).toCoxeterSystem.simple_induction_left
   (p:=fun w=>∃(M:M3) (par:Bool),Mᴴ*H*M=H∧(par=true↔dB w=-1) ∧
     ∀z∈complexBall,ai w z=aE M par z) w ?_ ?_
 · exact⟨1,false,by simp,by rw[map_one];decide,fun z hz=>by rw[ii z hz,mY]⟩
 · rintro w i ⟨M,par,hM,hpar,h⟩
   refine⟨gM t i*cK (gp i) M,xor (gp i) par,?_,?_,fun z hz=>?_⟩
   · have:=vr (fun X=>(cK (gp i) M)ᴴ*X*cK (gp i) M) (i5 h0 h1 i)
     simpa only[conjTranspose_mul,Matrix.mul_assoc,kr (gp i) hM]using this.trans (kr (gp i) hM)
   · have:=sz i par _ hpar
     rwa[←ln,←map_mul]at this
   · have:=ig (r7 i) w z hz
     rw[h z hz,lD ag i (mX hM _ hz),iJ _ hM _ _ hz]at this
     exact this
lemma fa (w:W7):ContDiffOn ℝ ∞ (ai w) complexBall:=by
 obtain⟨M,par,g1,-,h3⟩:=ie h0 h1 ag w
 exact(mZ g1 par).congr h3
lemma pJ {w:W7} (hw:dB w=1):ContDiffOn ℂ ω (ai w) complexBall:=by
 obtain⟨M,_ | _,g1,h2,h3⟩:=ie h0 h1 ag w
 · exact(rn g1).congr h3
 · exact absurd (hw.symm.trans (h2.1 rfl)) (by decide)
lemma uo {γ:W7} (hγ:γ∈ck):ContDiffOn ℂ ω (ai γ) complexBall:=
 pJ h0 h1 ag (eM dB hγ)
end act
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af
lemma rr {v q:Fin 3→ℝ} (hv:lz v v≤0) (hv2:v 2<0) (hq:lz q q=-1)
  (hq2:0<q 2):0<lz v q:=by
 unfold lz at hv hq ⊢
 have h1:(v 0*q 0+v 1*q 1)^2<(-v 2*q 2)^2:=by
  have a2:q 2^2=q 0^2+q 1^2+1:=by linarith
  rw[vQ,a2]
  nlinarith[vn (v 0*q 1-v 1*q 0),mul_nonneg (sub_nonneg.2 (by linarith:v 0^2+v 1^2≤v 2^2))
   (by positivity:0≤q 0^2+q 1^2),xZ (neg_pos.2 hv2) 2]
 linarith[(abs_lt.1 (wM h1 (by nlinarith))).1]
structure Nm {ι0:Type*} [MulAction W7 complexBall] (adj:ι0→ι0→Prop) (e:ι0→Fin 7) (n:ι0→Fin 3→ℝ)
  (p:complexBall→Fin 3→ℝ):Prop where
 ad:∀i j,adj i j↔bE (e i) (e j)
 hn:∀i,lz (n i) (n i)=1
 hp:∀z,lz (p z) (p z)=-1∧0<p z 2
 heq:∀i z,p (r7 (e i)•z)=aD (n i) (p z)
 f8:∀i j,adj i j→lz (n j) (n i)=0
 neg:∀i,n i 2<0
 bJ:∀i j,i≠j→¬adj i j→lz (n i) (n j)< -1
def Hf {ι0:Type*} (n:ι0→Fin 3→ℝ) (p:complexBall→Fin 3→ℝ) (i:ι0):Set complexBall:=
 {z | lz (n i) (p z)<0}
def Kf {ι0:Type*} (n:ι0→Fin 3→ℝ) (p:complexBall→Fin 3→ℝ) (i:ι0):Set complexBall:=
 {z | lz (n i) (p z)=0}
lemma Nm.lZ {ι0:Type*} [MulAction W7 complexBall] {adj:ι0→ι0→Prop} {e:ι0→Fin 7} {n p} (N:Nm adj e n p):
   eL adj e (Hf n p) (Kf n p):=by
 obtain⟨ad,hn,hp,heq,f8,neg,bJ⟩:=N
 have self:∀i z,lz (n i) (p (r7 (e i)•z))=-lz (n i) (p z):=by
   intro i z
   rw[heq,ed (hn i),hn i]
   ring
 have other:∀i j,adj i j→∀z,lz (n i) (p (r7 (e j)•z))=lz (n i) (p z):=by
   intro i j h z
   rw[heq,ed (hn j),f8 i j h]
   ring
 refine⟨ad,fun i z h=>ne_of_lt h,fun i z=>?_,fun i z=>?_,fun i j h z=>?_,fun i j h z=>?_,?_⟩
 · simp only[Hf,Kf,mem_setOf_eq,self,neg_lt_zero,vH]
   exact lt_iff_le_and_ne.trans (and_congr_right' ne_comm)
 · simp[Kf,self]
 · simp[Hf,other i j h]
 · simp[Kf,other i j h]
 · intro i j hij h z h1 h2
   have:=rr (v:=n i+n j) (by
    have:=bJ i j hij h
    have:=hn i
    have:=hn j
    simp only[lz,Pi.add_apply]at *
    linarith) (add_neg (neg i) (neg j)) (hp z).1 (hp z).2
   have h6:lz (n i) (p z)≤0:=xD.2 h1
   have h7:lz (n j) (p z)≤0:=xD.2 h2
   simp only[lz,Pi.add_apply]at *
   linarith
lemma et {z:C₂} (hz:z∈complexBall):normSq (z 0)<1:=by
 linarith[(mem_ball_iff z).1 hz,wj (z 1)]
lemma tV {n:Fin 3→ℝ} (hn:lz n n=1) (par:Bool) {z:C₂}
  (hz:z∈complexBall):ak (aE (ao n) par z)=aD n (ak z):=by
 obtain⟨q,v,h1,h2,h3,h4,h5,rfl⟩:=eR hz
 rw[lA hn par h1 h5,dD (by rw[cU hn,h1]) ?_ ?_ (ej hn h1 h5),
  dD h1 h2 h3 h5]<;>rw[cU hn]<;>unfold lz at *<;>cases par<;>simp<;>linarith
lemma rq {n:Fin 3→ℝ} {o:ℂ} (hn:lz n n=1) {z:C₂} (hz:z∈complexBall):
  aa (aE (cM n o) true z 0)=aD n (aa (z 0)):=by
 have hw:=et hz
 have h1:aN (cM n o) (z 0)=aV n (z 0):=by
  rw[(eH hn hw).1]
  simp[aN,cM,sub_eq_add_neg]
 rw[iO (by rfl) (by rfl),h1,aV,dN (by rw[cU hn,bz hw])
  (ej hn (bz hw) (bC hw))]
section act
variable {t:ℝ} [MulAction W7 complexBall] (h0:0<t) (h1:t≤1/2) (ag:aI t)
include h0 h1 ag
lemma kd (i:Fin 5) (z:complexBall):
   aa ((r7 (e1 i)•z).1 0)=aD (nC t i) (aa (z.1 0)):=by
 have c:=fun i o=>rq (o:=o) (bk h0 h1 i) z.2
 rw[ag]
 fin_cases i
 · change aa (aE (ao (nR t 0)) true z.1 0)=_
   rw[la h0 h1]
   exact c 0 _
 · exact c 1 _
 · exact c 2 _
 · exact c 3 _
 · change aa (aE (ao (nR t 3)) true z.1 0)=_
   rw[lb h0 h1,←neg_one_smul ℂ,kl _ (by norm_num)]
   exact c 4 _
lemma iH (i:Fin 4) (z:complexBall):
  ak (r7 (e2 i)•z).1=aD (nR t i) (ak z.1):=by
 have c:=fun i p=>tV (bA h0 h1 i) p z.2
 rw[ag]
 fin_cases i
 exacts[c 0 true,c 1 false,c 2 true,c 3 true]
end act
lemma ms (z:complexBall):lz (aa (z.1 0)) (aa (z.1 0))=-1∧0<aa (z.1 0) 2:=
 ⟨bz (et z.2),bC (et z.2)⟩
lemma lr (z:complexBall):lz (ak z.1) (ak z.1)=-1∧0<ak z.1 2:=
 ⟨(cT z.2).1,(cT z.2).2.2.1⟩
lemma kE:∀a:Fin 2,eE a=e1 (![0,4] a):=by decide
lemma iX:∀a:Fin 2,eE a=e2 (![0,3] a):=by decide
end OMA.T7
namespace OMA.T7
open Complex ComplexConjugate
open OMA.ap OMA.aL OMA.af
lemma pq {n n' q q':Fin 3→ℝ} {c:ℝ} (hc:1≤c) (hn:lz n n=1) (hn':lz n' n'=1)
  (hnn:lz n n'≤-c) (n2:n 2<0) (n2':n' 2<0) (hq:lz q q=-1) (hq2:0<q 2)
  (hq':lz q' q'=-1) (sN:0<q' 2) (h:lz n q≤0) (h':lz n' q'≤0):
  c≤-lz q q':=by
 obtain⟨c',hc'⟩:∃c',c'=-lz n n':=⟨_,rfl⟩
 have c1:c≤c':=by linarith
 have c0:0<c':=by linarith
 have ss:=vI (by nlinarith:0≤c'^2-1)
 have s0:=xv (c'^2-1)
 have k1:=ib (v:=fun i=>-(n i+c'*n' i)) s0 (by
  rw[ss]
  unfold lz at hn hn' hc' ⊢
  linear_combination hn+c'^2*hn'+2*c'*hc') (by nlinarith) hq' sN
 have k2:-lz (fun i=>-(n i+c'*n' i)) q'=lz n q'+c'*lz n' q':=by
  unfold lz
  ring
 have b0:√(c'^2-1)≤lz n q':=by nlinarith
 obtain⟨b,hb⟩:∃b,b=lz n q':=⟨_,rfl⟩
 rw[←hb]at b0
 have k4:=ib (v:=fun i=>q' i-b*n i) c0.le (by
  have e:lz (fun i=>q' i-b*n i) (fun i=>q' i-b*n i)=-1-b^2:=by
   unfold lz at hn hq' hb ⊢
   linear_combination hq'+b^2*hn+2*b*hb
  rw[e]
  nlinarith) (by nlinarith[s0.trans b0]) hq hq2
 have k5:lz (fun i=>q' i-b*n i) q=lz q q'-b*lz n q:=by
  unfold lz
  ring
 nlinarith[w8 (s0.trans b0) h]
lemma uv {c a b a' b':ℝ} (hc:1≤c) (h:a^2+b^2<1) (h':a'^2+b'^2<1):
  c^2*((1-(a^2+b^2))*(1-(a'^2+b'^2))) ≤
   (-c+(c*(a*a')+b*b'))^2+(c^2-1)*(a+a')^2:=by
 have a0:=vn a
 have b0:=vn b
 have a0':=vn a'
 have b0':=vn b'
 have p1:a^2*b'^2≤a^2:=wc a0 (by linarith)
 have p2:b^2*a'^2≤a'^2:=wP a0' (by linarith)
 have p3:b^2*b'^2≤b^2:=wc b0 (by linarith)
 have p4:b^2*b'^2≤b'^2:=wP b0' (by linarith)
 have P1:(1-a*a')*(b*b')≤2*a^2+2*a'^2+b^2+b'^2-a^2*b'^2-b^2*a'^2 -
   b^2*b'^2:=by
  nlinarith[vn (b-b'),vn (a*b'+b*a')]
 have g1:0≤(1-a*a'-b*b')^2-(1-(a^2+b^2))*(1-(a'^2+b'^2)):=by
  linarith[vn (a*(a'-a)+b*(b'-b)),
   wP (by positivity:0≤(a-a')^2+(b-b')^2) h.le]
 nlinarith[mul_nonneg (sub_nonneg.2 hc) (by nlinarith:0≤(c+1)*(2*a^2+2*a'^2+b^2+b'^2 -
  a^2*b'^2-b^2*a'^2-b^2*b'^2)-2*((1-a*a')*(b*b')))]
def dt (q r v:Fin 3→ℝ):ℝ:=
 q 0*(r 1*v 2-r 2*v 1)-q 1*(r 0*v 2-r 2*v 0)+q 2*(r 0*v 1-r 1*v 0)
lemma gram (q r v w:Fin 3→ℝ):
  lz q q*(lz r r*lz v w-lz r w*lz r v)-lz q r*(lz q r*lz v w-lz r w*lz q v) +
   lz q w*(lz q r*lz r v-lz r r*lz q v)=-(dt q r v*dt q r w):=by
 unfold lz dt
 ring
lemma tb {q v q' v':Fin 3→ℝ} (h1:lz q q=-1) (h2:lz q v=0) (h3:lz v v<1)
  (h1':lz q' q'=-1) (h2':lz q' v'=0) (h3':lz v' v'<1) (hne:1< -lz q q'):
  lz q q'^2*((1-lz v v)*(1-lz v' v')) ≤
   (lz q q'+lz v v')^2+(lz v q'-lz q v')^2:=by
 obtain⟨c,hc⟩:∃c,lz q q'=-c:=⟨_,(neg_neg _).symm⟩
 have c1:1<c:=by linarith
 have c0:0<c^2-1:=by nlinarith
 have ss:=vI c0.le
 have s0:=(vG.2 c0).ne'
 generalize √(c^2-1)=s at *
 have g1:=gram q q' v v
 have g2:=gram q q' v' v'
 have g3:=gram q q' v v'
 rw[dg v q',hc]
 simp only[h1,h1',h2,h2',hc]at g1 g2 g3
 generalize dt q q' v=d at *
 generalize dt q q' v'=d' at *
 generalize lz q' v=x at *
 generalize lz q v'=y at *
 generalize lz v v=ν at *
 generalize lz v' v'=ν' at *
 generalize lz v v'=w at *
 obtain⟨x,rfl⟩:∃a,x=s*a:=⟨x/s,by field_simp⟩
 obtain⟨y,rfl⟩:∃a,y=-(s*a):=⟨-y/s,by field_simp⟩
 obtain⟨d,rfl⟩:∃a,d=s*a:=⟨d/s,by field_simp⟩
 obtain⟨d',rfl⟩:∃a,d'=s*a:=⟨d'/s,by field_simp⟩
 have s2:=xf 2 s0
 have r1:x^2+d^2=ν:=wY s2 (by linear_combination g1+(-ν)*ss)
 have r2:y^2+d'^2=ν':=wY s2 (by linear_combination g2+(-ν')*ss)
 have r3:c*(x*y)+d*d'=w:=wY s2 (by linear_combination g3+(-w)*ss)
 have:=uv (c:=c) c1.le (r1▸h3) (r2▸h3')
 rw[r1,r2,r3,←ss]at this
 linarith
lemma rk {q v q' v':Fin 3→ℝ} (h1:lz q q=-1) (hq:0<q 2) (h1':lz q' q'=-1)
  (hq':0<q' 2):aG (aJ q v) (aJ q' v') =
   ((lz q q'+lz v v')^2+(lz v q'-lz q v')^2)/((1-lz v v)*(1-lz v' v'))-1:=by
 have ne:∀(q v:Fin 3→ℝ),0<q 2→hom q v 2≠0:=fun q v h e=>h.ne' (vr re e)
 have e1:∀q v:Fin 3→ℝ,lz q q=-1→normSq (hom q v 2)-normSq (hom q v 0) -
   normSq (hom q v 1)=1-lz v v:=by
  intro q v h
  unfold lz at h ⊢
  simp only[normSq_apply,hom]
  linarith
 unfold aJ
 rw[kh (ne q v hq) (ne q' v' hq'),e1 q v h1,e1 q' v' h1',normSq_apply]
 congr 2
 simp only[hom,lz,sub_re,add_re,mul_re,conj_re,conj_im,
  sub_im,add_im,mul_im]
 ring
lemma oL {z z':C₂} (hz:z∈complexBall) (hz':z'∈complexBall):
   lz (ak z) (ak z')^2≤1+aG z z':=by
 obtain⟨a1,a2,a3,a4,a5⟩:=cT hz
 obtain⟨b1,b2,b3,b4,b5⟩:=cT hz'
 rcases(ib zero_le_one (by rw[a1];norm_num) a3 b1 b3).eq_or_lt with h | h
 · rw[←wC,←h]
   linarith[mU hz hz']
 · have k3:=rk (v:=vR z) (v':=vR z') a1 a3 b1 b3
   rw[a5,b5]at k3
   rw[k3,add_sub_cancel,wx (mul_pos (by linarith) (by linarith))]
   exact tb a1 a2 a4 b1 b2 b4 h
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af
section metric
variable {t:ℝ} [MulAction W7 complexBall]
lemma mW (h0:0<t) (h1:t≤1/2) (ag:aI t) (w:W7) (z z':complexBall):
  aG (w•z).1 (w•z').1=aG z.1 z'.1:=by
 obtain⟨M,par,g,-,h⟩:=ie h0 h1 ag w
 rw[←b8 w z.2,←b8 w z'.2,h _ z.2,h _ z'.2,rj g par z.2 z'.2]
lemma exists_bound {ι0:Type*} [Finite ι0] [Nonempty ι0] (P:ι0→ι0→Prop) (f:ι0→ι0→ℝ)
   (h:∀i j,P i j→ f i j< -1):∃c:ℝ,1<c∧∀i j,P i j→ f i j≤-c:=by
 classical
 obtain⟨x,hx⟩:=Finite.exists_min (fun p:ι0×ι0=>if P p.1 p.2 then -f p.1 p.2 else 2)
 refine⟨_,?_,fun i j hij=>le_neg_of_le_neg (by simpa only[yo hij]using hx (i,j))⟩
 split_ifs with hP
 · linarith[h _ _ hP]
 · norm_num
abbrev bD (z z':complexBall):ℝ:=aG z.1 z'.1
lemma pN {ι0:Type*} [Finite ι0] [Nonempty ι0] {adj:ι0→ι0→Prop} {e:ι0→Fin 7} {n p} (N:Nm adj e n p)
  (hinv:∀(w:W7) (z z':complexBall),aG (w•z).1 (w•z').1=aG z.1 z'.1)
  (hc:∀j,Continuous fun z=>p z j)
  (hD:∀c:ℝ,1<c→∃δ:ℝ,0<δ∧∀z z',c≤-lz (p z) (p z')→δ≤aG z.1 z'.1)
  (j:Fin 2→ι0) (hj:∀a,eE a=e (j a)) (hn2:∀a b,a≠b→j a≠j b∧¬adj (j a) (j b)):
  eL (fX 2) eE (Hf (n∘j) p) (Kf (n∘j) p) ∧
  ∃δ:ℝ,0<δ∧eK W7 adj (Hf n p) (Kf n p) bD δ ∧
    eK W7 (fX 2) (Hf (n∘j) p) (Kf (n∘j) p) bD δ:=by
 obtain⟨c,c1,hcc⟩:=exists_bound (fun i j=>i≠j∧¬adj i j) _ fun i j h=>N.bJ i j h.1 h.2
 obtain⟨δ,aA,cD⟩:=hD c c1
 have D:eK W7 adj (Hf n p) (Kf n p) bD δ:=by
  refine⟨hinv,fun x y=>rm _ _,fun z=>iI aA z,fun i f y hf hy=>?_,?_⟩
  · refine rK (g:=fun z=>lz (n i) (p z)) ?_ f y (vH.1 hf) (xD.2 hy)
    unfold lz
    fun_prop
  · intro i k x y hik hadj hx hy
    exact cD x y (pq c1.le (N.hn i) (N.hn k) (hcc i k ⟨hik,hadj⟩) (N.neg i) (N.neg k) (N.hp x).1
     (N.hp x).2 (N.hp y).1 (N.hp y).2 (xD.2 hx) (xD.2 hy))
 exact⟨Nm.lZ ⟨by decide,fun _=>N.hn _,N.hp,fun i z=>hj i▸N.heq _ z,fun _ _ h=>h.elim,
  fun _=>N.neg _,fun a b h _=>N.bJ _ _ (hn2 a b h).1 (hn2 a b h).2⟩,δ,aA,D,
  D.inv,D.symm,D.ball,fun a=>D.cross (j a),
  fun a b p q h _=>D.dA _ _ p q (hn2 a b h).1 (hn2 a b h).2⟩
lemma mr (j:Fin 3):Continuous fun z:complexBall=>aa (z.1 0) j:=by
 have h2:∀z:complexBall,1-normSq (z.1 0)≠0:=fun z=>(sub_pos.2 (et z.2)).ne'
 have h0:Continuous fun z:complexBall=>z.1 0:=(xt 0).comp xc
 have h1:=Complex.continuous_normSq.comp h0
 have h3:=(vt (y:=(1:ℝ))).sub h1
 fin_cases j
 exacts[(vt.mul (Complex.continuous_re.comp h0)).div h3 h2,
  (vt.mul (Complex.continuous_im.comp h0)).div h3 h2,(vt.add h1).div h3 h2]
lemma pl (j:Fin 3):Continuous fun z:complexBall=>ak z.1 j:=
 continuousOn_iff_continuous_restrict.1 (d7 j).continuousOn
end metric
end OMA.T7
namespace OMA.T7
open Complex ComplexConjugate
open OMA.ap OMA.aL OMA.af
lemma rG {z:C₂} (hz:z∈complexBall):ah z^2<1:=by
 linarith[eu hz,normSq_nonneg (nl z)]
lemma oP {n:Fin 3→ℝ} (hn:lz n n=1) (h1:n 1=0) {z:C₂} (hz:z∈complexBall):
  ah (aE (ao n) true z)=ah z:=by
 have h:1+n 2^2=n 0^2:=by
  unfold lz at hn
  rw[h1]at hn
  linarith
 obtain⟨x,e⟩:∃x:ℝ,ao n=ao ![Real.cosh x,0,Real.sinh x]:=by
  rcases zf 0 (n 0)with h0 | h0
  · refine⟨Real.arsinh (n 2),?_⟩
    rw[Real.sinh_arsinh,Real.cosh_arsinh,h,Real.sqrt_sq h0]
    simp[ao,h1]
  · refine⟨Real.arsinh (-n 2),?_⟩
    rw[Real.sinh_arsinh,Real.cosh_arsinh,wC,h,Real.sqrt_sq_eq_abs,abs_of_nonpos h0]
    simp[ao,h1]
 have h:=jq x (nx z) (ah z) (nl z)
 rw[cE hz]at h
 rw[e,h,gX (rG hz)]
lemma pd (z z':complexBall):(ah z.1-ah z'.1)^2≤aG z.1 z'.1:=by
 have h:=mV (x:=nx z.1) (x':=nx z'.1) (eu z.2) (eu z'.2)
 have e:∀z:complexBall,gb (nx z.1) (ah z.1) (nl z.1)=z.1:=fun z=>cE z.2
 rwa[e,e]at h
lemma qW {n q:Fin 3→ℝ} (hn:lz n n=1) (h1:n 1=0):Tw (aD n q)=Tw q:=by
 have e1:aD n q 1=q 1:=by simp[aD,h1]
 have h:=cU hn q q
 unfold lz at h
 rw[e1]at h
 unfold Tw
 rw[e1,(by linarith:aD n q 2^2-aD n q 0^2=q 2^2-q 0^2)]
lemma mD {x α l m:ℝ} {q v:Fin 3→ℝ} (h0:0≤l) (hb:α^2+l^2+m^2<1)
  (hq:lz q q=-1) (hqv:lz q v=0) (hv0:0≤lz v v) (hv:lz v v<1) (hq2:0<q 2)
  (hz:aJ q v=aT x α ⟨l,m⟩):∃g:ℝ,0≤g∧g≤1∧Tw q=l*g:=by
 have k:0<1-l^2:=by linarith[vn α,vn m]
 have h1:l<1:=by nlinarith
 have K2:=vI k.le
 have hr:(α/√(1-l^2))^2+(m/√(1-l^2))^2≤1:=by
  rw[wi,wi,K2,←x6,zd k]
  linarith
 exact⟨_,by linarith[ja hr h0 h1],fP hr h0 h1,
  (j5 (vG.2 k) K2 h0 h1 hq hqv hv0 hv hq2 hz).1⟩
lemma sH {z:C₂} (hz:z∈complexBall) (h:1/2≤Tw (ak z)):1/2≤(nl z).re:=by
 obtain⟨q,v,h1,h2,h3,h4,h5,rfl⟩:=eR hz
 rw[dD h1 h2 h3 h5]at h
 have hc:=eu hz
 rw[normSq_apply]at hc
 have hk:=(cE hz).symm
 generalize nx (aJ q v)=x at *
 generalize ah (aJ q v)=α at *
 generalize nl (aJ q v)=l at *
 rcases zf 0 l.re with h0 | h0
 · obtain⟨g,g1,g2,g3⟩:=mD (m:=l.im) h0 (by linarith) h1 h2 h3 h4 h5 hk
   nlinarith
 · exfalso
   have f0:∀q v:Fin 3→ℝ,lz ![q 0,-q 1,q 2] ![v 0,-v 1,v 2]=lz q v:=by simp[lz]
   have f4:aJ ![q 0,-q 1,q 2] ![v 0,-v 1,v 2]=aT x α ⟨-l.re,-l.im⟩:=by
    have m1:hom ![q 0,-q 1,q 2] ![v 0,-v 1,v 2] 1=-hom q v 1:=by
      apply vo<;>rfl
    have m2:(⟨-l.re,-l.im⟩:ℂ)=-l:=by
      apply vo<;>rfl
    funext i
    fin_cases i
    · exact wd hk 0
    · change hom ![q 0,-q 1,q 2] ![v 0,-v 1,v 2] 1/hom q v 2=(⟨-l.re,-l.im⟩:ℂ)/aq x α
      rw[m1,m2,xQ,xQ]
      exact vr Neg.neg (wd hk 1)
   obtain⟨g,g1,g2,g3⟩:=mD (by linarith) (by linarith) ((f0 q q).trans h1) ((f0 q v).trans h2)
    (h3.trans_eq (f0 v v).symm) ((f0 v v).trans_lt h4) h5 f4
   have g4:Tw ![q 0,-q 1,q 2]=-Tw q:=xQ _ _
   nlinarith
lemma gu {z:C₂} (hz:z∈complexBall) (h:1/2≤Tw (ak z)):-(7/8)≤ah z:=by
 have:=eu hz
 rw[normSq_apply]at this
 nlinarith[sH hz h,wg (nl z).im]
lemma lY {a b k m:ℝ} {n:Fin 3→ℝ} (hm:0<m) (n0:n 0=-(m*a)) (n1:n 1=-(m*b))
  (n2:n 2=-(m*k)) {z:C₂} (hz:z∈complexBall)
  (h:(1+ah z^2)*(a*Real.sinh (2*nx z)-k*Real.cosh (2*nx z))+2*b*ah z<0):
  0<lz n (aa (z 0)):=by
 have w:=lX a b k (nx z) (ah z) (nl z)
 rw[cE hz]at w
 rw[←w]at h
 have hS:=neg_of_mul_neg_left h (normSq_nonneg _)
 have hN:0<1-normSq (z 0):=sub_pos.2 (et hz)
 have e:lz n (aa (z 0)) =
   m*-(2*a*(z 0).re+2*b*(z 0).im-k*(1+normSq (z 0))) /
    (1-normSq (z 0)):=by
  simp only[lz,aa,Matrix.cons_val,n0,n1,n2]
  field_simp
  ring
 rw[e]
 exact yj (mul_pos hm (by linarith)) hN
lemma kH {t a:ℝ} (h0:0<t) (h1:t≤1/2) (ha0:0≤a) (ha1:a<1)
   (hT:4*a^2<(1+a^2)^2*(1-TT t^2)) {z:C₂} (hz:z∈complexBall)
   (h:-a≤ah z):∀i:Fin 5,i≠0→i≠4→0<lz (nC t i) (aa (z 0)):=by
 obtain⟨T0,T1⟩:=j6 h0 h1
 obtain⟨b0,b1⟩:=m5 h0 h1
 obtain⟨f1,f2,f3⟩:=sa (x:=nx z) ha0 ha1 hT (by nlinarith) b0 b1 h
 have m0:0<√2/TT t:=by positivity
 rw[←wO (Real.cosh _)]at f1 f2
 intro i i0 i4
 fin_cases i
 · exact absurd rfl i0
 · refine lY m0 ?_ ?_ ?_ hz f1<;>simp[nC]<;>field_simp
 · refine lY m0 ?_ ?_ ?_ hz f3<;>simp[nC]<;>field_simp
 · refine lY m0 ?_ ?_ ?_ hz f2<;>simp[nC]<;>field_simp
 · exact absurd rfl i4
lemma kI {t:ℝ} (h0:0<t) (h1:t≤1/2) {z:C₂} (hz:z∈complexBall)
   (h:Tw (ak z)<1/2):∀i:Fin 4,i≠0→i≠3→0<lz (nR t i) (ak z):=by
 obtain⟨a1,-,a3,-⟩:=cT hz
 have hq:ak z 0^2<ak z 2^2:=by
   unfold lz at a1
   nlinarith[vn (ak z 1)]
 obtain⟨f1,f2⟩:=se h0 h1 hq a3 h
 have D0:0<1/√(3*t^2+t^4):=by positivity
 intro i i0 i3
 fin_cases i
 · exact absurd rfl i0
 · refine(mul_pos (yN.2 h0) (neg_pos.2 f1)).trans_eq ?_
   simp[lz,nR]
   field_simp
   ring
 · refine(mul_pos D0 (neg_pos.2 f2)).trans_eq ?_
   simp[lz,nR]
   ring
 · exact absurd rfl i3
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af
instance vc:PreconnectedSpace complexBall:=
 yx (Convex.isPreconnected fun x hx y hy a b ha hb hab=>by
  obtain rfl:b=1-a:=by linarith
  convert jE hx hy ha (by linarith)using 1
  funext i
  simp[dF])
lemma pO {ι0:Type*} [MulAction W7 complexBall] {adj:ι0→ι0→Prop} {e:ι0→Fin 7}
   {H K:ι0→ Set complexBall} {A:Set complexBall} {d:complexBall→ complexBall→ℝ} {δ:ℝ} (w:eL adj e H K)
   (j:Fin 2→ι0) (hj:∀a,eE a=e (j a))
   (wE:eL (fX 2) eE (fun a=>H (j a)) (fun a=>K (j a)))
   (mE:eK W7 (fX 2) (fun a=>H (j a)) (fun a=>K (j a)) d δ) (o:(av H).Nonempty)
   (bJ:∀z,z∉A→∀i,(∀a,i≠j a)→z∉H i∧z∉K i)
   (inv:∀i z,r7 (eE i)•z∈A↔z∈A):
   (∀g∈Gp e,g∉dv→∀z,z∉A→ g•z∈A) ∧
     (∀z∈av H,z∈A→∀g∈Gp e,g•z∈A):=by
 have hle:∀{g},g∈dv→ g∈Gp e:=fun h=>
   wh (image_mono (by
     rintro _ ⟨a,rfl⟩
     exact⟨j a,(hj a).symm⟩)) h
 have hinv:∀g∈dv,∀z,z∉A→ g•z∉A:=
   closure_inv (A:=Aᶜ) dj (by
     rintro _ ⟨i,rfl⟩ z hz h
     exact hz ((inv i z).1 h))
 have edge:∀z,z∉A→∃g∈dv,g•z∈av H:=fun z hz=>by
   obtain⟨g,hg,h⟩:=gn wE mE (o.imp fun _ h a=>h (j a)) z
   refine⟨g,hg,fun i hi=>?_⟩
   by_cases hc:∃a,i=j a
   · obtain⟨a,rfl⟩:=hc
     exact h a hi
   · exact(bJ _ (hinv g hg z hz) i (fun a ha=>hc ⟨a,ha⟩)).1 hi
 have fb:∀f∈av H,f∉A→∀g∈Gp e,g•f∈av H→ g∈dv:=
   fun f hf hfA g hg hgf=>(go w hf hg hgf).mem fun i hi=>by
     by_cases hc:∃a,i=j a
     · obtain⟨a,rfl⟩:=hc
       exact⟨a,hj a⟩
     · exact absurd hi (bJ _ hfA i (fun a ha=>hc ⟨a,ha⟩)).2
 constructor
 · intro g hg hge z hz
   by_contra h
   obtain⟨e,he,h1⟩:=edge z hz
   obtain⟨e',he',h2⟩:=edge _ h
   have h4:=fb _ h1 (hinv e he z hz) (e'*g*e⁻¹) (mul_mem (mul_mem (hle he') hg) (inv_mem (hle he)))
     (by simpa[mul_smul]using h2)
   exact hge (by simpa[v9]using mul_mem (mul_mem (inv_mem he') h4) he)
 · intro z hzF hzA g hg
   by_contra h
   obtain⟨e,he,h1⟩:=edge _ h
   have h3:(e*g)⁻¹•(e•g•z)=z:=by simp[mul_smul]
   have h4:=fb _ h1 (hinv e he _ h) (e*g)⁻¹ (inv_mem (mul_mem (hle he) hg)) (h3.symm▸hzF)
   exact hinv _ h4 _ (hinv e he _ h) (h3.symm▸hzA)
def org:complexBall:=⟨0,(mem_ball_iff 0).2 (by simp)⟩
lemma pf:ak org.1=![0,0,1]:=by
 have h:=dD (q:=![0,0,1]) (v:=0) (by simp[lz]) (by simp[lz]) (by simp[lz]) (by simp)
 rwa[(by
  funext i
  have z0:(⟨0,0⟩:ℂ)=0:=rfl
  fin_cases i<;>simp[aJ,hom,org,z0]:aJ ![0,0,1] 0= org.1)]at h
section final
variable {t:ℝ} [MulAction W7 complexBall]
lemma ok {a:ℝ} (h0:0<t) (h1:t≤1/2) (ha:9/10<a) (ha1:a<1)
  (hT:4*a^2<(1+a^2)^2*(1-TT t^2)) (ag:aI t):
  ∃δ1 δ2 δE δ:ℝ,0<δ1∧0<δ2∧0<δE∧0<δ ∧
   ap (H1 t) (K1 t) (H2 t) (K2 t) (HE t) (KE t) (bn a) bo
    (fun z z':complexBall=>aG z.1 z'.1) δ1 δ2 δE δ:=by
 have N1:Nm (bt 5) e1 (nC t) fun z=>aa (z.1 0):=⟨nB,bk h0 h1,ms,kd h0 h1 ag,
  ee h0 h1,fZ h0 h1,fC h0 h1⟩
 have N2:Nm (bt 4) e2 (nR t) fun z=>ak z.1:=⟨nD,bA h0 h1,lr,iH h0 h1 ag,
  f6 h0 h1,jo h0 h1,gT h0 h1⟩
 have w1:=N1.lZ
 have w2:=N2.lZ
 obtain⟨wE,δ1,p1,m1,mE⟩:=pN N1 (mW h0 h1 ag) mr
  (fun c hc=>⟨(c-1)/2,by linarith,fun z z' h=>by linarith[oK z.2 z'.2]⟩) ![0,4] kE (by decide)
 obtain⟨wE2,δ2,p2,m2,mE2⟩:=pN N2 (mW h0 h1 ag) pl
  (fun c hc=>⟨c^2-1,by nlinarith,fun z z' h=>by nlinarith[oL z.2 z'.2]⟩) ![0,3] iX (by decide)
 have o1:org∈av (H1 t):=fun i hi=>by
  have hi:lz (nC t i) (aa 0)<0:=hi
  simp[aa,lz]at hi
  linarith[fZ h0 h1 i]
 have o2:org∈av (H2 t):=fun i hi=>by
  have hi:lz (nR t i) (ak org.1)<0:=hi
  simp[pf,lz]at hi
  linarith[jo h0 h1 i]
 have i1:∀i (z:complexBall),r7 (eE i)•z∈bn a↔z∈bn a:=fun i z=>by
  change ah (r7 (eE i)•z).1≤-a↔ah z.1≤-a
  rw[ag]
  fin_cases i
  exacts[iff_of_eq (vr (· ≤-a) (oP (bA h0 h1 0) rfl z.2)),
   iff_of_eq (vr (· ≤-a) (oP (bA h0 h1 3) rfl z.2))]
 have i2:∀i (z:complexBall),r7 (eE i)•z∈bo↔z∈bo:=fun i z=>by
  change 1/2≤Tw (ak (r7 (eE i)•z).1)↔1/2≤Tw (ak z.1)
  rw[iX,iH h0 h1 ag,qW (bA h0 h1 _) (by fin_cases i<;>rfl)]
 have s1:=pO (A:=bn a) w1 ![0,4] kE wE mE ⟨org,o1⟩ (fun z hz i hi=>by
  have k:=kH h0 h1 (by linarith) ha1 hT z.2 (le_of_lt (vY.1 hz)) i (hi 0) (hi 1)
  exact⟨lt_asymm k,k.ne'⟩) i1
 have s2:=pO (A:=bo) w2 ![0,3] iX wE2 mE2 ⟨org,o2⟩ (fun z hz i hi=>by
  have k:=kI h0 h1 z.2 (vY.1 hz) i (hi 0) (hi 1)
  exact⟨lt_asymm k,k.ne'⟩) i2
 have a0:0<a-7/8:=by linarith
 have aA:0<(a-7/8)^2/4:=by positivity
 exact⟨δ1,δ2,δ1,_,p1,p2,p1,aA,
  w1,w2,wE,m1,m2,mE,⟨org,o1⟩,⟨org,o2⟩,⟨org,fun i=>o1 (![0,4] i)⟩,⟨org,by
    rintro(h | h)
    · have h:ah 0≤-a:=h
      simp[ah]at h
      linarith
    · have h:1/2≤Tw (ak org.1):=h
      norm_num[pf,Tw]at h⟩,(disjoint_left.2 fun z hz1 hz2=>by
    have h1:ah z.1≤-a:=hz1
    linarith[gu z.2 hz2]),s1.1,s2.1,(fun i z=>(i1 i z).2),(fun i z=>(i2 i z).2),s1.2,s2.2,(fun z=>iI aA z),fun p hp q hq m hm=>by
    have hp:ah p.1≤-a:=hp
    have hq:=gu q.2 hq
    by_contra hc
    nlinarith[pd p m,pd q m,vn ((ah q.1-ah m.1)+(ah p.1-ah m.1)),vY.1 hc]⟩
end final
lemma vd:∀a:ℝ,9/10<a→a<1→∃t:ℝ,0<t∧t≤1/2 ∧
  (∀z∈complexBall,-a≤ah z→∀i:Fin 5,i≠0→i≠4→0<lz (nC t i) (aa (z 0))) ∧
  (∀z∈complexBall,Tw (ak z)<1/2→∀i:Fin 4,i≠0→i≠3→0<lz (nR t i) (ak z)) ∧
  ∀ [MulAction W7 complexBall],aI t→∃δ1 δ2 δE δ:ℝ,0<δ1∧0<δ2∧0<δE∧0<δ ∧
   ap (H1 t) (K1 t) (H2 t) (K2 t) (HE t) (KE t) (bn a) bo
    (fun z z':complexBall=>aG z.1 z'.1) δ1 δ2 δE δ:=by
 intro a ha ha1
 obtain⟨t,p0,p1,h⟩:=nQ (by linarith:(0:ℝ)≤a) ha1
 obtain⟨hT,-⟩:=h t p0 xj
 exact⟨t,p0,p1,fun z hz=>kH p0 p1 (by linarith) ha1 hT hz,fun z hz=>kI p0 p1 hz,
  fun ag=>ok p0 p1 ha ha1 hT ag⟩
end OMA.T7
namespace OMA.ap
section dZ
variable {χ:ℝ→ℝ} {e1 p r ε lo hi s0:ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
lemma oZ (hχs:ContDiff ℝ ∞ χ) (hχ:∀l,0≤χ l∧χ l≤1)
   (hsl:∀l l',0<l→l≤l'→l'*χ l'-l*χ l≤3/2*(l'-l))
   (b7:∀l≤e1,χ l=0) (he1:e1≤1/2) (hp:0<p) (hr:0<r) (hε:0<ε)
   (hP:1+ε*(p+r)≤p^2+r^2) (hp2:ε/2<p) (hr2:ε/2≤r)
   (bZ:p+ε*(1/2-lo)≤1) (bj:r+ε*(hi-1/2)≤e1) (hs0:1≤s0) (hs1:s0<hi)
   (ol:lo≤0):
   ∃(σ:ℝ×ℝ×ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ),
     (∀α l m,α^2+l^2+m^2<1→∀s,F1 p r ε ax α l s=0↔s=σ (α,l,m)) ∧
     bc (N1 σ lo hi) (T1 p r ε '' Set.Ioo lo hi) (fun q=>T1 p r ε (σ q)) (fun _=>0) (D1 p r ε σ) g1 ∧
     bc (N2 χ (r+ε*(s0-1/2))) (Real.arcsin '' Set.Ioo (r+ε*(s0-1/2)) (1/2))
      (fun q=>Real.arcsin (y2 χ q)) (h2 χ) D2 g2 ∧
     (∀q∈N1 σ lo hi,q∈N2 χ (r+ε*(s0-1/2)) →
      T1 p r ε (σ q)=Real.arcsin (y2 χ q)∧(0:ℝ)=h2 χ q ∧
      ∃q0∈N1 σ lo hi,q0∈N2 χ (r+ε*(s0-1/2))∧T1 p r ε (σ q0)=T1 p r ε (σ q) ∧
       Real.arcsin (y2 χ q0)=Real.arcsin (y2 χ q)∧D1 p r ε σ q0=0∧D2 q0=0 ∧
       (0:ℝ)=h2 χ q0) ∧
     (∀q∈N1 σ lo hi,(q∈N2 χ (r+ε*(s0-1/2))↔s0<σ q)) ∧
     (∀q∈N2 χ (r+ε*(s0-1/2)),(q∈N1 σ lo hi↔y2 χ q<r+ε*(hi-1/2))) ∧
     (∀q:ℝ×ℝ×ℝ,q.1^2+q.2.1^2+q.2.2^2<1→∀s≤0,(s<σ q↔-p+ε*(s-1/2)<q.1)) ∧
     (∀q:ℝ×ℝ×ℝ,q.1^2+q.2.1^2+q.2.2^2<1→σ q≤0 →
      q.1=-p+ε*(σ q-1/2)∧T1 p r ε (σ q)=Real.arctan q.1) ∧
     (∀q:ℝ×ℝ×ℝ,q.1^2+q.2.1^2+q.2.2^2<1→lo<σ q→y2 χ q<1/2 →
      q∈N1 σ lo hi∨q∈N2 χ (r+ε*(s0-1/2))):=by
 have m1:ε*1≤ε*s0:=vq hs0 hε.le
 have m2:ε*s0<ε*hi:=vB hs1 hε
 obtain⟨σ,hz,L1⟩:=ql hp hr hε hP bZ (by linarith:r+ε*(hi-1/2)≤1)
 obtain⟨L,hL,L2⟩:=qk hχs hχ hsl
 have hT:=fun s (hs:s∈Set.Ioo lo hi)=>
   j4 hr hε hp2 hr2 bZ (by linarith:r+ε*(hi-1/2)≤1) hs
 have M1:=L1.relabel (yc lo hi) (fun s hs=>(hT s hs).1) (fun s hs=>(hT s hs).2)
 have l2:0<r+ε*(s0-1/2):=by linarith
 have L3:=L2.restrict (J':=Set.Ioo (r+ε*(s0-1/2)) (1/2))
   (fun x hx=>⟨l2.trans hx.1,hx.2⟩) xP
 have hA:∀s∈Set.Ioo (r+ε*(s0-1/2)) (1/2:ℝ),ContDiffAt ℝ ∞ Real.arcsin s ∧
     HasDerivAt Real.arcsin (1/sqrt (1-s^2)) s∧0<1/sqrt (1-s^2):=by
   intro s hs
   have b1:-1<s:=by linarith[hs.1]
   have b2:s<1:=by linarith[hs.2]
   refine⟨Real.contDiffAt_arcsin b1.ne' b2.ne,Real.hasDerivAt_arcsin b1.ne' b2.ne,?_⟩
   exact yN.mpr (vG.mpr (by nlinarith))
 have M2:=L3.relabel (yc _ _) (fun s hs=>(hA s hs).1) (fun s hs=>(hA s hs).2)
 refine⟨σ,_,_,hz,M1,M2,pj hχ b7 he1 hr hε hs0 bj hz,fun q hq=>⟨g8 hχ hε hs0 hz,fun h=>
   (f9 (lo:=lo) b7 he1 hr hε hs0 bj hz hq h).2.2.2⟩,fun q hq=>⟨fun h=>?_,fun h=>
   pk b7 hε hs0 (by linarith) bj hz hL hq h⟩,?_,?_,?_⟩
 · obtain⟨a1,a2,-,-⟩:=f9 (lo:=lo) b7 he1 hr hε hs0 bj hz h (g8 hχ hε hs0 hz hq)
   have:=vB h.2.2 hε
   rw[a2,a1]
   linarith
 · rintro⟨α,l,m⟩ hb s hs
   have h0:=(hz α l m hb _).mpr rfl
   refine⟨fun h=>vY.mp fun(hn:α≤-p+ε*(s-1/2))=>?_,fun h=>vY.mp fun hn=>?_⟩
   · have h1:(α+p)/ε≤s-1/2:=by
      rw[wr hε]
      linarith
     have h2':=vZ (α+p) hε.ne'
     have h4:=(hz α l m hb ((α+p)/ε+1/2)).mp (by rw[fJ (by linarith)];linarith)
     linarith
   · rw[fJ (hn.trans hs)]at h0
     simp only at h
     linarith[vq hn hε.le]
 · rintro⟨α,l,m⟩ hb hs
   have h0:=(hz α l m hb _).mpr rfl
   rw[fJ hs]at h0
   have h1:α=-p+ε*(σ (α,l,m)-1/2):=by linarith
   exact⟨h1,by rw[mB hs,←h1]⟩
 · intro q hb hs hy
   by_cases h:σ q<hi
   · exact Or.inl ⟨hb,hs,h⟩
   · right
     have h1:hi≤σ q:=vH.mp h
     have h0:F1 p r ε ax q.1 q.2.1 (σ q)=0:=(hz q.1 q.2.1 q.2.2 hb _).mpr rfl
     rw[gy (by linarith)]at h0
     have h2':=vq h1 hε.le
     have h3:r+ε*(hi-1/2)≤q.2.1:=by linarith
     have h4:0<r+ε*(hi-1/2):=by linarith
     have h5:=lI (χ:=χ) (eQ hb).le h4.le h3 (fU hb) (by norm_num) (hχ _).1 (hsl _ _ h4 h3)
     have h7:r+ε*(hi-1/2)≤y2 χ q:=by
      rw[show aZ χ (q.1/K2 q) (q.2.2/K2 q) (r+ε*(hi-1/2))=r+ε*(hi-1/2)by
       rw[aZ,b7 _ bj,xJ,add_zero]]at h5
      rw[y2]
      linarith
     exact⟨⟨⟨hb,by linarith⟩,by linarith,hy⟩,by linarith,hy⟩
end dZ
end OMA.ap
namespace OMA.T7
open OMA.ap
structure au (e1 r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ):Prop where
 e0:0<e1
 e4:e1<1/4
 r0:0<r
 p0:0<p
 br:0<ε
 p2:p^2=1-r^2/2
 lu:r<1/16
 os:ε/2≤r
 ot:ε/2<p
 bZ:p+ε*(1/2-(-1))≤1
 bj:r+ε*(2-1/2)≤e1
 vl:ContDiff ℝ ∞ χ
 va:∀l≤e1,χ l=0
 ma:∀l,1/4≤l→χ l=1
 l9:∀l,0≤χ l∧χ l≤1
 hz:∀α l m,α^2+l^2+m^2<1→∀s,F1 p r ε ax α l s=0↔s=σ (α,l,m)
 L1:bc (N1 σ (-1) 2) (T1 p r ε '' Set.Ioo (-1) 2) (fun q=>T1 p r ε (σ q)) (fun _=>0) (D1 p r ε σ) g1
 L2:bc (N2 χ (r+ε*(1-1/2))) (Real.arcsin '' Set.Ioo (r+ε*(1-1/2)) (1/2))
  (fun q=>Real.arcsin (y2 χ q)) (h2 χ) D2 g2
 ov:∀q∈N1 σ (-1) 2,q∈N2 χ (r+ε*(1-1/2)) →
  T1 p r ε (σ q)=Real.arcsin (y2 χ q)∧(0:ℝ)=h2 χ q ∧
  ∃q0∈N1 σ (-1) 2,q0∈N2 χ (r+ε*(1-1/2))∧T1 p r ε (σ q0)=T1 p r ε (σ q) ∧
   Real.arcsin (y2 χ q0)=Real.arcsin (y2 χ q)∧D1 p r ε σ q0=0∧D2 q0=0 ∧
   (0:ℝ)=h2 χ q0
 sW:∀q∈N1 σ (-1) 2,(q∈N2 χ (r+ε*(1-1/2))↔1<σ q)
 sX:∀q∈N2 χ (r+ε*(1-1/2)),(q∈N1 σ (-1) 2↔y2 χ q<r+ε*(2-1/2))
 left:∀q:ℝ×ℝ×ℝ,q.1^2+q.2.1^2+q.2.2^2<1→∀s≤0,(s<σ q↔-p+ε*(s-1/2)<q.1)
 jh:∀q:ℝ×ℝ×ℝ,q.1^2+q.2.1^2+q.2.2^2<1→σ q≤0 →
  q.1=-p+ε*(σ q-1/2)∧T1 p r ε (σ q)=Real.arctan q.1
 cN:∀q:ℝ×ℝ×ℝ,q.1^2+q.2.1^2+q.2.2^2<1→-1<σ q→y2 χ q<1/2 →
  q∈N1 σ (-1) 2∨q∈N2 χ (r+ε*(1-1/2))
lemma ve:∃(e1 r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ),
  au e1 r p ε χ σ g1 g2:=by
 obtain⟨e1,r,p,ε,χ,a1,a2,a3,a4,a5,b1,b2,b3,b4,b5⟩:=oY
 obtain⟨c1,c2,c3,c4,c5,c6,c7,c8,c9⟩:=oV a1 a2 a3 a4 a5
 obtain⟨σ,g1,g2,hz,L1,L2,d1,d2,d3,d4,d5,d6⟩:=oZ (lo:=-1) (hi:=2) (s0:=1)
  b1 b4 b5 b2 c1 c2 c3 c4 c5 c6 c7 c8 c9 xj (by norm_num) (by norm_num)
 have r1:r<1/16:=by linarith
 refine⟨e1,r,p,ε,χ,σ,g1,g2,a1,a2,c3,c2,c4,?_,r1,c7,c6,c8,c9,b1,b2,b3,b4,hz,L1,
  L2,d1,d2,d3,d4,d5,d6⟩
 rw[a4]
 exact vI (by nlinarith)
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL
section tJ
variable {W B:Type*} [Group W] [MulAction W B] [TopologicalSpace B]
lemma oG {G E:Subgroup W} {A Q:Set B} {d:B→B→ℝ} {δ:ℝ}
   (cont:∀w:W,Continuous fun z:B=>w•z) (inv:∀(w:W) x y,d (w•x) (w•y)=d x y)
   (ball:∀z,{y | d z y<δ}∈nhds z) (hQ:IsOpen Q) (hE:∀e∈E,∀z∈Q,e•z∈Q)
   (pp:∀g∈G,g∉E→∀z,z∉A→ g•z∈A) (dA:∀p∈A,∀q,q∉Q→δ≤d p q):
   IsOpen {z:B | ∀g∈G,g•z∈Q}:=by
 refine yh.mpr fun z0 hz0=>?_
 by_cases h:∀g∈G,g•z0∈A
 · filter_upwards [ball z0]with y hy g hg
   by_contra hn
   exact((inv g z0 y)▸dA _ (h g hg) _ hn).not_gt hy
 · push Not at h
   obtain⟨g1,hg1,h1⟩:=h
   filter_upwards [ball z0,(hQ.preimage (cont g1)).mem_nhds (hz0 g1 hg1)]with y hy hy2 g hg
   have e:∀x:B,g•x=(g*g1⁻¹)•(g1•x):=fun x=>by rw[smul_smul,inv_mul_cancel_right]
   by_cases he:g*g1⁻¹∈E
   · rw[e]
     exact hE _ he _ hy2
   · by_contra hn
     have h3:=pp _ (G.mul_mem hg (G.inv_mem hg1)) he _ h1
     rw[←e]at h3
     exact((inv g z0 y)▸dA _ h3 _ hn).not_gt hy
end tJ
section uk
variable [MulAction W7 complexBall]
def fp (G:Subgroup W7) (f:C₂→ℂ) (P:ℂ→Prop):Set ℂ:=
 {ζ | ∃z:complexBall,f z.1=ζ∧∀g∈G,P (f (g•z).1)}
def mz (G:Subgroup W7) (f:C₂→ℂ) (P:ℂ→Prop):Set C₂:=
 {z | z∈complexBall∧f z∈fp G f P}
lemma eO {J:Set (Fin 7)} {f:C₂→ℂ} {τ:Fin 7→ℂ→ℂ}
  (hτ:∀i∈J,∀z:complexBall,f (r7 i•z).1=τ i (f z.1)):
  ∀g∈Subgroup.closure (r7 '' J),∀z z':complexBall,f z.1=f z'.1→ f (g•z).1=f (g•z').1:=by
 intro g hg z z' h
 exact closure_inv (B:=complexBall×complexBall) (s:=r7) dj (J:=J)
  (A:={p | f p.1.1=f p.2.1}) (fun i hi p hp=>by
   change f (r7 i•p.1).1=f (r7 i•p.2).1
   rw[hτ i hi,hτ i hi,show f p.1.1=f p.2.1 from hp]) g hg (z,z') h
lemma fB {G:Subgroup W7} {f:C₂→ℂ} {P:ℂ→Prop}
  (dep:∀g∈G,∀z z':complexBall,f z.1=f z'.1→ f (g•z).1=f (g•z').1) (z:complexBall):
  f z.1∈fp G f P↔∀g∈G,P (f (g•z).1):=by
 refine⟨?_,fun h=>⟨z,rfl,h⟩⟩
 rintro⟨z',h1,h2⟩ g hg
 rw[←dep g hg z' z h1]
 exact h2 g hg
lemma pG {G:Subgroup W7} {f:C₂→ℂ} {P:ℂ→Prop}
  (dep:∀g∈G,∀z z':complexBall,f z.1=f z'.1→ f (g•z).1=f (g•z').1) {g:W7} (hg:g∈G)
  {z:complexBall} (hz:z.1∈mz G f P):(g•z).1∈mz G f P:=by
 refine⟨(g•z).2,(fB dep _).mpr fun g' hg'=>?_⟩
 rw[smul_smul]
 exact(fB dep z).mp hz.2 _ (G.mul_mem hg' hg)
lemma oH {G:Subgroup W7} {f:C₂→ℂ} {P:ℂ→Prop}
   (dep:∀g∈G,∀z z':complexBall,f z.1=f z'.1→ f (g•z).1=f (g•z').1)
   (ho:IsOpen {z:complexBall | ∀g∈G,P (f (g•z).1)}) {φ:ℂ→ C₂} {Ω:Set ℂ} (hΩ:IsOpen Ω)
   (hφ:ContinuousOn φ Ω) (hφm:∀ζ∈Ω,φ ζ∈complexBall) (hfφ:∀ζ∈Ω,f (φ ζ)=ζ)
   (hf:∀z∈complexBall,f z∈Ω):IsOpen (fp G f P):=by
 obtain⟨U,hU,hUe⟩:=isOpen_induced_iff.mp ho
 rw[show fp G f P=Ω∩φ ⁻¹' U from Set.ext fun ζ=>?_]
 · exact hφ.isOpen_inter_preimage hΩ hU
 have k (hζ:ζ∈Ω):ζ∈fp G f P↔φ ζ∈U:=by
   have h:=fB (P:=P) dep ⟨φ ζ,hφm ζ hζ⟩
   simp only[hfφ ζ hζ]at h
   exact h.trans (Set.ext_iff.mp hUe ⟨φ ζ,hφm ζ hζ⟩).symm
 refine⟨fun h=>?_,fun h=>(k h.1).mpr h.2⟩
 obtain⟨z,h1,-⟩:=id h
 have hζ:ζ∈Ω:=h1▸hf _ z.2
 exact⟨hζ,(k hζ).mp h⟩
end uk
end OMA.T7
namespace OMA.T7
open OMA.ap
variable {e1 r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ} {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {z:C₂}
lemma bI (hz:z∈complexBall):(co z).1^2+(co z).2.1^2+(co z).2.2^2<1:=by
 have h:=eu hz
 rw[vT]at h
 simp only[co]
 nlinarith
lemma fT (hz:z∈complexBall):(nl z).re<1∧0<1-(nl z).re^2:=by
 have h:=bI hz
 simp only[co]at h
 constructor<;>nlinarith[vn (ah z),vn (nl z).im]
lemma j7 (hz:z∈complexBall) (h0:0≤(nl z).re):
  Tw (ak z)=(nl z).re*gg (ah z/OMA.ap.K2 (co z)) ((nl z).im/OMA.ap.K2 (co z)) (nl z).re:=by
 obtain⟨q,v,h1,h2,h3,h4,h5,h6⟩:=eR hz
 obtain⟨hl,hK⟩:=fT hz
 rw[show ak z=q by rw[←h6];exact dD h1 h2 h3 h5]
 exact(j5 (vG.mpr hK) (vI hK.le) h0 hl h1 h2 h3 h4 h5
  (h6.trans (cE hz).symm)).1
lemma mF {z:C₂} (hz:z∈complexBall) (h0:(nl z).re≤0):Tw (ak z)≤0:=by
 obtain⟨q,v,h1,h2,h3,h4,h5,h6⟩:=eR hz
 have k6:aJ ![q 0,-q 1,q 2] ![v 0,-v 1,v 2]=![z 0,-z 1]:=by
  rw[←h6]
  have a:∀i,hom ![q 0,-q 1,q 2] ![v 0,-v 1,v 2] i=![hom q v 0,-hom q v 1,hom q v 2] i:=by
   intro i
   fin_cases i<;>apply vo<;>simp[hom]
  simp[aJ,a,xQ]
 have hz':(![z 0,-z 1]:C₂)∈complexBall:=by
  rw[mem_ball_iff]at hz ⊢
  simpa using hz
 have e':=dD (q:=![q 0,-q 1,q 2]) (v:=![v 0,-v 1,v 2]) (by rw[←h1];simp[lz])
  (by rw[←h2];simp[lz]) (by simpa[lz]using h3) (by simpa using h5)
 have hl:nl ![z 0,-z 1]=-nl z:=by simp[nl,nx,ah]
 have h0':0≤(nl ![z 0,-z 1]).re:=by rw[hl,Complex.neg_re];linarith
 have h:=ja (eQ (bI hz')).le h0' (fT hz').1
 simp only[co]at h
 have h7:0≤Tw (ak ![z 0,-z 1]):=by
  rw[j7 hz' h0']
  exact mul_nonneg h0' (by simp only[co];linarith)
 rw[←k6,e']at h7
 rw[show ak z=q by rw[←h6];exact dD h1 h2 h3 h5]
 simp[Tw,xQ]at h7 ⊢
 exact h7
lemma iG (hz:z∈complexBall) (h:0<Tw (ak z)):0<(nl z).re∧Tw (ak z)≤(nl z).re:=by
 have h0:0<(nl z).re:=vY.mp fun hn=>(mF hz hn).not_gt h
 refine⟨h0,?_⟩
 rw[j7 hz h0.le]
 exact wc h0.le (fP (eQ (bI hz)).le h0.le (fT hz).1)
lemma l4 (hz:z∈complexBall) (h0:0≤(nl z).re) (h:χ (nl z).re=1):y2 χ (co z)=Tw (ak z):=by
 rw[j7 hz h0]
 simp only[y2,aZ,co,h]
 ring
lemma au.kS (N:au e1 r p ε χ σ g1 g2) (hz:z∈complexBall):
  -(p+3*ε/2)<ah z↔-1<σ (co z):=by
 rw[N.left (co z) (bI hz) (-1) (by norm_num),show -p+ε*(-1-1/2)=-(p+3*ε/2)by ring]
 rfl
lemma au.eV (N:au e1 r p ε χ σ g1 g2) {z:C₂} (hz:z∈complexBall)
  (h:ah z< -(p+ε)):σ (co z)≤-1/2:=by
 by_contra hn
 have h1:_<ah z:=(N.left (co z) (bI hz) (-1/2) (by norm_num)).mp (vY.mp hn)
 linarith
lemma au.eW (N:au e1 r p ε χ σ g1 g2) {z:C₂} (hz:z∈pV (N1 σ (-1) 2)):
  -(p+3*ε/2)<ah z∧(nl z).re≤e1:=
 ⟨(
  N.kS hz.1).mpr hz.2.2.1,vH.mp fun hn=>(lm (s0:=2) N.br (by norm_num) N.hz (bI hz.1)
  (N.bj.trans_lt hn)).1.not_gt hz.2.2.2⟩
lemma au.jl (N:au e1 r p ε χ σ g1 g2) {z:C₂} (hz:z∈pV (N1 σ (-1) 2)):
  Tw (ak z)<1/4:=by
 by_contra hn
 linarith[(iG hz.1 (by linarith)).2,(N.eW hz).2,N.e4]
lemma au.oM (N:au e1 r p ε χ σ g1 g2) {z:C₂} (hz:z∈complexBall)
  (h:ah z< -(p+ε)):z∈pV (N1 σ (-1) 2)↔-(p+3*ε/2)<ah z:=
 ⟨fun h1=>(N.eW h1).1,fun h1=>⟨hz,bI hz,(N.kS hz).mp h1,by linarith[N.eV hz h]⟩⟩
lemma au.gS (N:au e1 r p ε χ σ g1 g2) {z:C₂}
  (hz:z∈pV (N2 χ (r+ε*(1-1/2)))) (h:3/8<y2 χ (co z)∨3/8<Tw (ak z)):
  χ (nl z).re=1∧y2 χ (co z)=Tw (ak z):=by
 have h0:0<(nl z).re:=hz.2.1.1.2
 have h3:y2 χ (co z)≤(nl z).re:=jG N.l9 (bI hz.1) h0
 have h4:=N.ma (nl z).re (by
  rcases h with h | h
  · linarith
  · linarith[(iG hz.1 (by linarith)).2])
 exact⟨h4,l4 hz.1 h0.le h4⟩
lemma au.ez (N:au e1 r p ε χ σ g1 g2) {z:C₂}
  (hz:z∈pV (N2 χ (r+ε*(1-1/2)))):
  r<(nl z).re∧-p<ah z∧Tw (ak z)<1/2:=by
 have h1:r+ε*(1-1/2)<y2 χ (co z):=hz.2.2.1
 have h2:y2 χ (co z)<1/2:=hz.2.2.2
 have h3:y2 χ (co z)≤(nl z).re:=jG N.l9 (bI hz.1) hz.2.1.1.2
 have h4:r<(nl z).re:=by linarith[N.br]
 have hb:=bI hz.1
 simp only[co]at hb
 refine⟨h4,(abs_lt_of_sq_lt_sq' (by nlinarith[N.p2,N.r0,vn (nl z).im]) N.p0.le).1,?_⟩
 by_contra hn
 rw[(N.gS hz (Or.inr (by linarith))).2]at h2
 exact hn h2
lemma au.oN (N:au e1 r p ε χ σ g1 g2) {z:C₂} (hz:z∈complexBall)
  (h1:3/8<Tw (ak z)) (h2:Tw (ak z)<1/2):z∈pV (N2 χ (r+ε*(1-1/2))):=by
 have h3:=iG hz (by linarith)
 have h4:=l4 hz h3.1.le (N.ma _ (by linarith))
 rw[←h4]at h1 h2
 exact⟨hz,⟨⟨bI hz,h3.1⟩,by linarith,h2⟩,by linarith[N.bj,N.e4,N.br],h2⟩
lemma au.gW (N:au e1 r p ε χ σ g1 g2) {z:C₂} (hz:z∈complexBall)
  (h:ah z< -(p+ε)):Tw (ak z)<3/8:=by
 by_contra hn
 have h3:=iG hz (by linarith)
 have hb:=bI hz
 simp only[co]at hb
 have h4:3/8≤(nl z).re:=by linarith
 have h5:p^2≤ah z^2:=by nlinarith[N.p0,N.br]
 nlinarith[vn (nl z).im,N.p2,N.r0,N.lu]
lemma au.tx (N:au e1 r p ε χ σ g1 g2) {z:C₂} (h:ah z< -(p+ε)):
 z∉pV (N2 χ (r+ε*(1-1/2))):=fun hz=>by linarith[(N.ez hz).2.1,N.br]
lemma au.rJ (N:au e1 r p ε χ σ g1 g2) {z:C₂} (hz:z∈complexBall)
   (h1:-(p+3*ε/2)<ah z) (h2:Tw (ak z)<1/2):
   z∈pV (N1 σ (-1) 2)∨z∈pV (N2 χ (r+ε*(1-1/2))):=by
 refine(N.cN (co z) (bI hz) ((N.kS hz).mp h1) ?_).imp (⟨hz,·⟩) (⟨hz,·⟩)
 rcases xK (nl z).re 0 with h | h
 · simp only[y2,aZ,co,N.va _ (h.trans N.e0.le)]
   linarith
 · rcases lt_or_ge (nl z).re (1/2)with h4 | h4
   · exact(jG N.l9 (bI hz) h).trans_lt h4
   · rwa[l4 hz h.le (N.ma _ (by linarith))]
end OMA.T7
namespace OMA.T7
open OMA.ap
open OMA.af (aa cR aw bO Λ)
structure Ov (V:Set C₂) (O:Set ℂ) (c:C₂→ℂ) (φ:ℂ→ C₂) (V':Set C₂) (c':C₂→ℂ)
  (φ':ℂ→ C₂):Prop where
 eq:∀z∈V,z∈V'→φ (c z)=φ' (c' z)
 bG:DifferentiableOn ℂ (fun ζ=>c' (φ ζ)) {ζ | ζ∈O∧φ ζ∈V'}
 ek:∀z∈V,φ (c z)∈V'→z∈V'
lemma Ov.tF {V:Set C₂} {O:Set ℂ} {c:C₂→ℂ} {φ:ℂ→ C₂} {V':Set C₂} {c':C₂→ℂ}
  {φ':ℂ→ C₂} (hφ:∀ζ∈O,φ ζ∈V) (hc:∀z∈V,c z∈O) (h:∀z∈V,z∉V'):
  Ov V O c φ V' c' φ' :=
 ⟨fun z h1 h2=>absurd h2 (h z h1),fun ζ h1=>absurd h1.2 (h _ (hφ ζ h1.1)),
  fun z h1 h2=>absurd h2 (h _ (hφ _ (hc z h1)))⟩
def gZ (ζ:ℂ):ℝ:=2*ζ.im/(‖1-ζ^2‖+(1-normSq ζ))
lemma d9 (ζ:ℂ):OMA.af.bO (ζ,0)=![ζ,0]:=by simp[OMA.af.bO]
lemma iZ {ζ:ℂ} (h:normSq ζ<1):(![ζ,0]:C₂)∈complexBall:=by
 rw[mem_ball_iff]
 simpa using h
lemma kP (ζ:ℂ):nl ![ζ,0]=0:=by simp[nl]
lemma sj (z:C₂):ah ![z 0,0]=ah z:=rfl
lemma n7 (z:C₂):nx ![z 0,0]=nx z:=rfl
lemma gV {z:C₂} (hz:z∈complexBall):normSq (z 0)<1:=by
 rw[mem_ball_iff]at hz
 linarith[wj (z 1)]
lemma bg {z:C₂} (hz:z∈complexBall):OMA.af.aa (OMA.af.cR z)=ak z:=
 have h:=OMA.af.cT hz
 OMA.af.dN h.1 h.2.2.1
lemma gU {z:C₂} (hz:z∈complexBall):normSq (OMA.af.cR z)<1:=
 have h:=OMA.af.cT hz
 OMA.af.jB h.1 h.2.2.1
lemma gP:OMA.af.af {z | z∈complexBall∧cR z∈{ζ:ℂ | normSq ζ<1}} {ζ:ℂ | normSq ζ<1}
  cR OMA.af.DR (fun ζ=>aw (ζ,0)) aw:=OMA.af.po
 (vL Complex.continuous_normSq vt) (fun _ h=>h)
lemma iT:OMA.af.af {z | z∈complexBall∧z 0∈{ζ:ℂ | normSq ζ<1}} {ζ:ℂ | normSq ζ<1}
  (fun z=>z 0) OMA.af.DC (fun ζ=>bO (ζ,0)) bO:=OMA.af.pm
 (vL Complex.continuous_normSq vt) (fun _ h=>h)
lemma dm {w:ℂ} (hw:normSq w<1):
  OMA.af.aw (w,0)∈complexBall∧OMA.af.cR (OMA.af.aw (w,0))=w:=
 ⟨(gP.be w hw).1,gP.bH w hw⟩
lemma qo {w:ℂ}:ah (OMA.af.aw (w,0))=0∧(nl (OMA.af.aw (w,0))).im=0:=by
 have h1:∀i,hom (aa w) ![0,0,0] i=((aa w i:ℝ):ℂ):=by
  intro i
  fin_cases i<;>apply vo<;>simp[hom]
 have h2:aw (w,0)=![((aa w 0/aa w 2:ℝ):ℂ),((aa w 1/aa w 2:ℝ):ℂ)]:=by
  simp only[aw,aJ,show OMA.af.bi (aa w) 0=![0,0,0]by simp[OMA.af.bi],h1,ww]
 have h3:ah (aw (w,0))=0:=by
  rw[h2]
  simp only[ah,vU,Complex.ofReal_im,xH,zero_div]
 refine⟨h3,?_⟩
 rw[nl,h3,h2]
 simp[aq,y3]
section
variable {e1 r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ} {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ}
def bF (p r ε:ℝ) (σ:ℝ×ℝ×ℝ→ℝ):C₂→ℂ:=pc (fun q=>T1 p r ε (σ q)) (fun _=>0)
def aU (χ:ℝ→ℝ):C₂→ℂ:=pc (fun q=>Real.arcsin (y2 χ q)) (h2 χ)
lemma au.gR (N:au e1 r p ε χ σ g1 g2):r+ε*(2-1/2)≤1:=by
 linarith[N.bj,N.e4]
lemma au.oE (N:au e1 r p ε χ σ g1 g2) {s:ℝ} (hs:s∈T1 p r ε '' Set.Ioo (-1) 2):
  -(Real.pi/2)<s∧s<Real.pi/2:=by
 obtain⟨x,hx,rfl⟩:=hs
 exact qR N.r0 N.br N.bZ N.gR hx N.p0
lemma au.fO (N:au e1 r p ε χ σ g1 g2) {z:C₂} (hz:z∈complexBall)
  (h:σ (co z)≤0):Complex.tanh (bF p r ε σ z)=z 0:=by
 have h1:=OMA.ap.ky (nx z) (ah z) (nl z)
 rw[cE hz]at h1
 rw[h1]
 simp only[bF,pc,(N.jh (co z) (bI hz) h).2,add_zero]
 rfl
lemma au.pg (N:au e1 r p ε χ σ g1 g2) {O0:Set ℂ}
  (hO:∀ζ∈O0,gZ ζ< -(p+ε)∧normSq ζ<1):
  Ov {z | z∈complexBall∧z 0∈O0} O0 (fun z=>z 0) (fun ζ=>OMA.af.bO (ζ,0))
   (pV (N1 σ (-1) 2)) (bF p r ε σ) (fun ζ=>aP (fun _=>0) g1 (ζ,0)) where
 eq:=fun z ⟨hz,h⟩ h1=>by
  have h:ah z<_:=(hO _ h).1
  have hw:=iZ (gV hz)
  have s2:=N.eV hw h
  have a4:σ (co ![z 0,0])=σ (co z):=wY N.br.ne' (by
   linarith[(N.jh (co z) (bI hz) (by linarith[N.eV hz h])).1,
    (N.jh (co ![z 0,0]) (bI hw) (by linarith)).1,show(co ![z 0,0]).1=(co z).1 from rfl])
  have d:D1 p r ε σ (co ![z 0,0])=0:=by
   rw[D1,jK (by linarith:σ (co ![z 0,0])≤0)]
   simp[co,kP]
   rfl
  have e:=N.L1.bK.eo _ ((N.oM hw h).mpr (N.eW h1).1)
  rw[d]at e
  simp only[d9]
  rw[show bF p r ε σ z=bF p r ε σ ![z 0,0]by simp only[bF,pc,a4,n7]]
  exact e.symm
 bG:=by
  refine(OMA.af.qm.mono fun ζ h=>(hO ζ h.1).2).congr ?_
  rintro ζ ⟨h1,h2⟩
  simp only[d9]at h2 ⊢
  have h5:=N.oE (N.L1.bK.aY _ h2)
  have h6:=OMA.af.qn (s:=bF p r ε σ ![ζ,0]) h5.1 h5.2
  rw[N.fO h2.1 (by linarith[N.eV h2.1 (hO ζ h1).1])]at h6
  exact h6.symm
 ek:=fun z h h1=>by
  simp only[d9]at h1
  exact(N.oM h.1 (hO _ h.2).1).mpr (N.eW h1).1
lemma au.tK (N:au e1 r p ε χ σ g1 g2) {O0:Set ℂ}
  (hO:∀ζ∈O0,gZ ζ< -(p+ε)∧normSq ζ<1):
  Ov (pV (N1 σ (-1) 2)) {ζ | ζ.im∈T1 p r ε '' Set.Ioo (-1) 2} (bF p r ε σ)
   (fun ζ=>aP (fun _=>0) g1 (ζ,0))
   {z | z∈complexBall∧z 0∈O0} (fun z=>z 0) (fun ζ=>OMA.af.bO (ζ,0)) where
 eq:=fun z h h1=>((N.pg hO).eq z h1 h).symm
 bG:=by
  refine(OMA.af.pT.mono fun ζ h=>N.oE h.1).congr ?_
  rintro ζ ⟨h1,h2⟩
  have h4:=N.fO h2.1 (by linarith[N.eV h2.1 (hO _ h2.2).1])
  rw[show bF p r ε σ (aP (fun _=>0) g1 (ζ,0))=ζ from N.L1.bK.cS ζ h1 0 (by simp)]at h4
  exact h4.symm
 ek:=fun z h h1=>by
  have m:=N.L1.bK.aY _ h
  have h4:=N.eV h1.1 (hO _ h1.2).1
  have h5:bF p r ε σ (aP (fun _=>0) g1 (bF p r ε σ z,0))=bF p r ε σ z:=N.L1.bK.cS _ m 0 (by simp)
  have h7:σ (co (aP (fun _=>0) g1 (bF p r ε σ z,0)))=σ (co z):=
   (mC N.r0 N.br N.ot N.os N.bZ N.gR).injOn (N.L1.bK.cP _ m 0 (by simp)).2.2 h.2.2
    (vr Complex.im h5)
  refine⟨h.1,?_⟩
  rw[←N.fO h.1 (by rw[←h7];linarith),←h5,N.fO h1.1 (by linarith)]
  exact h1.2
lemma au.tM (N:au e1 r p ε χ σ g1 g2):
  Ov (pV (N1 σ (-1) 2)) {ζ | ζ.im∈T1 p r ε '' Set.Ioo (-1) 2} (bF p r ε σ)
   (fun ζ=>aP (fun _=>0) g1 (ζ,0))
   (pV (N2 χ (r+ε*(1-1/2)))) (aU χ) (fun ζ=>aP (h2 χ) g2 (ζ,0)) where
 eq:=fun _ h1 h2=>(N.L1.jw N.L2 N.ov h1 h2).2
 bG:=N.L1.pY (J2:=Set.univ) fun q h1 h2=>⟨(N.ov q h1 h2).1,(N.ov q h1 h2).2.1⟩
 ek:=fun _ h1 h2=>
  tj (mC N.r0 N.br N.ot N.os N.bZ N.gR) N.L1 N.sW h1 h2
lemma au.tN (N:au e1 r p ε χ σ g1 g2):
  Ov (pV (N2 χ (r+ε*(1-1/2))))
   {ζ | ζ.im∈Real.arcsin '' Set.Ioo (r+ε*(1-1/2)) (1/2)} (aU χ)
   (fun ζ=>aP (h2 χ) g2 (ζ,0))
   (pV (N1 σ (-1) 2)) (bF p r ε σ) (fun ζ=>aP (fun _=>0) g1 (ζ,0)) where
 eq:=fun _ h1 h2=>(N.L1.jw N.L2 N.ov h2 h1).2.symm
 bG:=N.L2.pY (J2:=Set.univ) fun q h1 h2=>⟨(N.ov q h2 h1).1.symm,(N.ov q h2 h1).2.1.symm⟩
 ek:=fun _ h1 h2=>tk N.L2 N.sX h1 h2
lemma i9 (χ:ℝ→ℝ) (z:C₂):
  -(Real.pi/2)<(aU χ z/2).im∧(aU χ z/2).im<Real.pi/2:=by
 rw[show(aU χ z/2).im=Real.arcsin (y2 χ (co z))/2 by
  rw[show(2:ℂ)=((2:ℝ):ℂ)by norm_num,x7]
  rfl]
 constructor<;>linarith[Real.neg_pi_div_two_le_arcsin (y2 χ (co z)),Real.arcsin_le_pi_div_two (y2 χ (co z)),
  ym]
lemma kn {χ:ℝ→ℝ} {z:C₂} (hz:z∈complexBall) (h0:0<(nl z).re) (h:χ (nl z).re=1):
 OMA.af.cR z=Complex.tanh (aU χ z/2):=ug hz h0 h
lemma au.c2 (N:au e1 r p ε χ σ g1 g2) {z:C₂} (h:z∈pV (N2 χ (r+ε*(1-1/2))))
  (t:3/8<Tw (aa (cR z))):cR z=Complex.tanh (aU χ z/2)∧aU χ z=2*Λ (cR z):=by
 rw[bg h.1]at t
 have:=kn h.1 h.2.1.1.2 (N.gS h (Or.inr t)).1
 refine⟨this,?_⟩
 rw[this,OMA.af.qn (i9 χ z).1 (i9 χ z).2]
 ring
lemma au.ph (N:au e1 r p ε χ σ g1 g2) {O3:Set ℂ}
  (hO:∀w∈O3,3/8<Tw (OMA.af.aa w)∧normSq w<1):
  Ov {z | z∈complexBall∧OMA.af.cR z∈O3} O3 OMA.af.cR (fun ζ=>OMA.af.aw (ζ,0))
   (pV (N2 χ (r+ε*(1-1/2)))) (aU χ) (fun ζ=>aP (h2 χ) g2 (ζ,0)) where
 eq:=fun z h h1=>by
  obtain⟨m1,m2⟩:=dm (hO _ h.2).2
  have t1:=(hO _ h.2).1
  have t3:=(N.ez h1).2.2
  have w1:=N.oN m1 (by rwa[←bg m1,m2]) (by rwa[←bg m1,m2,bg h.1])
  have e:=N.L2.bK.eo _ w1
  have b:=qo (w:=cR z)
  simp only[show D2 (co (aw (cR z,0)))=0 by simp only[D2,co,b.1,b.2,zero_div];rfl]at e
  change _=aP (h2 χ) g2 (aU χ z,0)
  rw[(N.c2 h1 t1).2]
  nth_rw 2 [←m2]
  rw[←(N.c2 w1 (by rwa[m2])).2]
  exact e.symm
 bG:=by
  refine((OMA.af.qm.const_mul 2).mono fun ζ h=>(hO ζ h.1).2).congr ?_
  rintro ζ ⟨h1,h2⟩
  obtain⟨m1,m2⟩:=dm (hO _ h1).2
  have:=(N.c2 h2 (by rw[m2];exact(hO _ h1).1)).2
  rwa[m2]at this
 ek:=fun z h h1=>by
  obtain⟨m1,m2⟩:=dm (hO _ h.2).2
  have t3:=(N.ez h1).2.2
  rw[←bg m1,m2,bg h.1]at t3
  exact N.oN h.1 (by rw[←bg h.1];exact(hO _ h.2).1) t3
lemma au.tO (N:au e1 r p ε χ σ g1 g2) {O3:Set ℂ}
  (hO:∀w∈O3,3/8<Tw (OMA.af.aa w)∧normSq w<1):
  Ov (pV (N2 χ (r+ε*(1-1/2))))
    {ζ | ζ.im∈Real.arcsin '' Set.Ioo (r+ε*(1-1/2)) (1/2)} (aU χ)
    (fun ζ=>aP (h2 χ) g2 (ζ,0))
    {z | z∈complexBall∧OMA.af.cR z∈O3} OMA.af.cR (fun ζ=>OMA.af.aw (ζ,0)) where
 eq:=fun z h h1=>((N.ph hO).eq z h1 h).symm
 bG:=by
  have h0:DifferentiableOn ℂ (fun s:ℂ=>Complex.tanh (s/2))
     {s | -(Real.pi/2)<(s/2).im∧(s/2).im<Real.pi/2} :=
    OMA.af.pT.comp (differentiable_id.div_const 2).differentiableOn fun s h=>h
  have c:∀ζ:ℂ,ζ.im∈Real.arcsin '' Set.Ioo (r+ε*(1-1/2)) (1/2) →
    aU χ (aP (h2 χ) g2 (ζ,0))=ζ:=fun ζ h1=>N.L2.bK.cS ζ h1 0 (by simp)
  refine(h0.mono fun ζ h=>?_).congr fun ζ h=>?_
  · have:=i9 χ (aP (h2 χ) g2 (ζ,0))
    rwa[c ζ h.1]at this
  · have:=(N.c2 (N.L2.bK.cP ζ h.1 0 (by simp)) (hO _ h.2.2).1).1
    rwa[c ζ h.1]at this
 ek:=fun z h h1=>by
  have m:=N.L2.bK.aY _ h
  have w1:aP (h2 χ) g2 (aU χ z,0)∈pV (N2 χ (r+ε*(1-1/2))):=N.L2.bK.cP _ m 0 (by simp)
  have h5:aU χ (aP (h2 χ) g2 (aU χ z,0))=aU χ z:=N.L2.bK.cS _ m 0 (by simp)
  have t1:=(hO _ h1.2).1
  have lo:0<r+ε*(1-1/2):=by linarith[N.r0,N.br]
  have i:∀y∈pV (N2 χ (r+ε*(1-1/2))),y2 χ (co y)∈Set.Icc (-1:ℝ) 1:=fun y h=>
    ⟨by linarith[h.2.2.1],by linarith[h.2.2.2]⟩
  have h7:=Real.injOn_arcsin (i _ w1) (i _ h) (vr Complex.im h5)
  refine⟨h.1,?_⟩
  rw[kn h.1 h.2.1.1.2 (N.gS h (Or.inl (by
    rwa[←h7,(N.gS w1 (Or.inr (by rwa[←bg h1.1]))).2,←bg h1.1]))).1,←h5,←(N.c2 w1 t1).1]
  exact h1.2
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL
def bf (t:ℝ) (j:Fin 7):ℝ:=if j=0 then bS t else -bS t
def f5 (t:ℝ):Fin 7→Fin 3→ℝ:=![nR t 0,nR t 1,nR t 2,nR t 3,0,0,0]
lemma ob {t:ℝ} (h0:0<t) (h1:t<1) (i:Fin 2):
   gM t (eE i)=ao ![Real.cosh (bf t (eE i)),0,Real.sinh (bf t (eE i))]∧gp (eE i)=true:=by
 have hs:0<1-t^2:=by nlinarith
 have h2:=pQ (by linarith:-1<t) h1
 have h6:=vG.mpr hs
 have hc:Real.cosh (bS t)=1/sqrt (1-t^2):=by
   rw[wU h6.ne']
   refine(pow_eq_one_iff_of_nonneg (mul_pos (xy _) h6).le xg).mp ?_
   have h3:=wN (bS t)
   rw[h2]at h3
   rw[vQ,vI hs.le]
   linarith
 rw[hc]at h2
 fin_cases i
 · refine⟨?_,rfl⟩
   change ao (nR t 0)=ao ![Real.cosh (bf t 0),0,Real.sinh (bf t 0)]
   rw[bf,yo rfl,hc,h2]
   ext i j
   fin_cases i<;>fin_cases j<;>simp[ao,nR,wH]
 · refine⟨?_,rfl⟩
   change ao (nR t 3)=ao ![Real.cosh (bf t 3),0,Real.sinh (bf t 3)]
   rw[bf,xT (by decide),Real.cosh_neg,Real.sinh_neg,hc,h2]
   simp[nR,wH]
lemma oa (t:ℝ) (i:Fin 5):gM t (e1 i) 0 1=0∧gM t (e1 i) 2 1=0∧gM t (e1 i) 1 0=0 ∧
  gM t (e1 i) 1 2=0∧gp (e1 i)=true:=by
 fin_cases i<;>simp[gM,e1,gp,ao,nR,cM]
lemma eT (t:ℝ) (i:Fin 4):gM t (e2 i)=ao (f5 t (e2 i))∧f5 t (e2 i)=nR t i:=by
 fin_cases i<;>exact⟨rfl,rfl⟩
lemma gE {q:Fin 3→ℝ} (h:lz q q=-1):Tw q=q 1/sqrt (1+q 1^2):=by
 unfold lz at h
 rw[Tw,show q 2^2-q 0^2=1+q 1^2 by linarith]
variable [MulAction W7 complexBall] {t:ℝ}
lemma gI (ag:aI t):∀i∈Set.range e1,∀z:complexBall,
  (r7 i•z).1 0= OMA.af.aN (gM t i) (z.1 0):=by
 rintro _ ⟨i,rfl⟩ z
 obtain⟨h1,h2,-,-,h5⟩:=oa t i
 rw[ag,h5]
 exact OMA.af.iO h1 h2 z.1
lemma mQ (ag:aI t) {i:Fin 7} (hi:i∈Set.range e1) {ζ:ℂ} (z:complexBall)
  (hz:z.1= OMA.af.bO (ζ,0)):OMA.af.bO (OMA.af.aN (gM t i) ζ,0)=(r7 i•z).1:=by
 obtain⟨i,rfl⟩:=hi
 obtain⟨-,-,h3,h4,h5⟩:=oa t i
 rw[ag,h5,hz]
 exact OMA.af.rF h3 h4 ζ
lemma fu (ag:aI t) (hn:∀i,lz (nR t i) (nR t i)=1):∀i∈Set.range e2,∀z:complexBall,
  OMA.af.cR (r7 i•z).1= OMA.af.aV (f5 t i) (OMA.af.cR z.1):=by
 rintro _ ⟨i,rfl⟩ z
 rw[ag,(eT t i).1]
 exact OMA.af.pD (by rw[(eT t i).2];exact hn i) _ z.2
lemma mR (ag:aI t) (hn:∀i,lz (nR t i) (nR t i)=1) {i:Fin 7} (hi:i∈Set.range e2)
  {w:ℂ} (hw:normSq w<1) (z:complexBall) (hz:z.1= OMA.af.aw (w,0)):
  OMA.af.aw (OMA.af.aV (f5 t i) w,0)=(r7 i•z).1:=by
 obtain⟨i,rfl⟩:=hi
 rw[ag,(eT t i).1,hz]
 exact OMA.af.pF (by rw[(eT t i).2];exact hn i) _ hw
lemma gJ (ag:aI t) (h0:0<t) (h1:t<1) {i:Fin 7} (hi:i∈Set.range eE)
  (z:complexBall):
  (r7 i•z).1=aE (ao ![Real.cosh (bf t i),0,Real.sinh (bf t i)]) true z.1:=by
 obtain⟨i,rfl⟩:=hi
 rw[ag,(ob h0 h1 i).1,(ob h0 h1 i).2]
lemma rd (ag:aI t) (h0:0<t) (h1:t<1) {i:Fin 7} (hi:i∈Set.range eE)
  (z:complexBall):ah (r7 i•z).1=ah z.1:=by
 have h:=bI z.2
 simp only[co]at h
 have h1:=jq (bf t i) (nx z.1) (ah z.1) (nl z.1)
 rw[cE z.2]at h1
 rw[gJ ag h0 ‹_› hi,h1]
 exact vr Prod.fst (fw (x:=2*bf t i-nx z.1) (l:=(nl z.1).re) (m:=-(nl z.1).im)
  (by rwa[wC]))
lemma ra (ag:aI t) (hn:∀i,lz (nR t i) (nR t i)=1) {i:Fin 7} (hi:i∈Set.range eE)
   (z:complexBall):Tw (ak (r7 i•z).1)=Tw (ak z.1):=by
 have key:∀j:Fin 4,nR t j 1=0→Tw (ak (r7 (e2 j)•z).1)=Tw (ak z.1):=by
   intro j hj
   obtain⟨h1,-,h2,-⟩:=OMA.af.cT z.2
   have h5:lz (aD (nR t j) (ak z.1)) (aD (nR t j) (ak z.1))=-1:=by rw[cU (hn j),h1]
   rw[←bg (r7 (e2 j)•z).2,fu ag hn (e2 j) ⟨j,rfl⟩ z,(eT t j).2,OMA.af.aV,bg z.2,
    OMA.af.dN h5 (OMA.af.ej (hn j) h1 h2),gE h5,gE h1]
   simp[aD,hj]
 obtain⟨i,rfl⟩:=hi
 fin_cases i
 · exact key 0 (by simp[nR])
 · exact key 3 (by simp[nR])
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL
lemma pn {V:Set C₂} {O:Set ℂ} {c D:C₂→ℂ} {Ψ:ℂ× ℂ→ C₂} (P:OMA.ap.af V O c D Ψ):
  OMA.af.af V O c D (fun ζ=>Ψ (ζ,0)) Ψ:=
 OMA.af.af.mk' P.cw P.aO P.bQ P.de P.aY P.dI P.dH P.fF P.cP
  P.eo P.cS P.ep (fun _=>rfl)
lemma qT:Continuous fun z:complexBall=>Tw (ak z.1):=by
 have h1:Continuous fun z:complexBall=>ak z.1 1:=(OMA.af.d7 1).continuousOn.domRestrict
 simp only[fun z:complexBall=>gE (OMA.af.cT z.2).1]
 refine h1.div (Real.continuous_sqrt.comp (vt.add (h1.pow 2))) fun z=>?_
 exact(vG.mpr (by positivity)).ne'
lemma tE:Continuous fun z:complexBall=>ah z.1:=gY.continuousOn.domRestrict
section four
variable [MulAction W7 complexBall]
def O0 (p ε:ℝ):Set ℂ:=fp ea (fun z=>z 0) (fun ζ=>gZ ζ< -(p+ε))
def O3:Set ℂ:=fp dL OMA.af.cR (fun w=>3/8<Tw (OMA.af.aa w))
def V4 (r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ):Fin 4→ Set C₂:=
 ![{z | z∈complexBall∧z 0∈O0 p ε},pV (N1 σ (-1) 2),pV (N2 χ (r+ε*(1-1/2))),
  {z | z∈complexBall∧OMA.af.cR z∈O3}]
def O4 (r p ε:ℝ):Fin 4→ Set ℂ:=
 ![O0 p ε,{ζ | ζ.im∈T1 p r ε '' Set.Ioo (-1) 2},
  {ζ | ζ.im∈Real.arcsin '' Set.Ioo (r+ε*(1-1/2)) (1/2)},O3]
end four
def c4 (r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ):Fin 4→ C₂→ℂ:=
 ![fun z=>z 0,bF p r ε σ,aU χ,OMA.af.cR]
def D4 (r p ε:ℝ) (σ:ℝ×ℝ×ℝ→ℝ):Fin 4→ C₂→ℂ:=
 ![OMA.af.DC,fun z=>D1 p r ε σ (co z),fun z=>D2 (co z),OMA.af.DR]
def bm (χ:ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ):Fin 4→ℂ× ℂ→ C₂:=
 ![OMA.af.bO,aP (fun _=>0) g1,aP (h2 χ) g2,OMA.af.aw]
def ar (χ:ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ):Fin 4→ℂ→ C₂:=
 ![fun ζ=>OMA.af.bO (ζ,0),fun ζ=>aP (fun _=>0) g1 (ζ,0),fun ζ=>aP (h2 χ) g2 (ζ,0),
  fun ζ=>OMA.af.aw (ζ,0)]
def ff (t:ℝ):Fin 4→Fin 7→ℂ→ℂ:=
 ![fun j=>OMA.af.aN (gM t j),fun j ζ=>2*(bf t j:ℂ)-conj ζ,
  fun j ζ=>2*(bf t j:ℂ)-conj ζ,fun j=>OMA.af.aV (f5 t j)]
def I4:Fin 4→ Set (Fin 7):=![Set.range e1,Set.range eE,Set.range eE,Set.range e2]
section
variable [MulAction W7 complexBall] {t:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ}
lemma ct:∀ζ∈O0 p ε,gZ ζ< -(p+ε)∧normSq ζ<1:=by
 rintro ζ ⟨z,rfl,h⟩
 have h1:=h 1 (Subgroup.one_mem _)
 rw[one_smul]at h1
 exact⟨h1,gV z.2⟩
lemma bP:∀w∈O3,3/8<Tw (OMA.af.aa w)∧normSq w<1:=by
 rintro ζ ⟨z,rfl,h⟩
 have h1:=h 1 (Subgroup.one_mem _)
 rw[one_smul]at h1
 exact⟨h1,gU z.2⟩
lemma qL (ag:aI t) (h0:0<t) (h1:t<1) (hε:0<ε)
  (cont:∀w:W7,Continuous fun z:complexBall=>w•z)
  (inv:∀(w:W7) (x y:complexBall),aG (w•x).1 (w•y).1=aG x.1 y.1)
  (pp:∀g∈ea,g∉dv→∀z,z∉bn (p+3*ε/2)→ g•z∈bn (p+3*ε/2)):
  IsOpen (O0 p ε):=by
 have ho:IsOpen {z:complexBall | ∀g∈ea,g•z∈{z:complexBall | ah z.1< -(p+ε)}}:=by
  refine oG (E:=dv) (A:=bn (p+3*ε/2)) (d:=fun x y=>aG x.1 y.1)
    (δ:=(ε/2)^2) cont inv (fun z=>iI (by positivity) z)
    (vL tE vt) ?_ pp ?_
  · exact closure_inv (B:=complexBall) dj fun i hi z hz=>by
     change ah (r7 i•z).1<_
     rw[rd ag h0 h1 hi]
     exact hz
  · refine fun x hx y hy=>sw (d:=fun x y:complexBall=>aG x.1 y.1) (f:=fun z=>ah z.1)
     (fun x y=>?_) (a:=p+3*ε/2) (b:=p+ε) (by linarith) (by rw[show p+3*ε/2-(p+ε)=ε/2 by ring]) hx (vH.mp hy)
    have hb:=mV (x:=nx x.1) (x':=nx y.1) (eu x.2) (eu y.2)
    rwa[show gb (nx x.1) _ _=x.1 from cE x.2,show gb (nx y.1) _ _=y.1 from cE y.2]at hb
 exact oH (f:=fun z=>z 0) (P:=fun ζ=>gZ ζ< -(p+ε))
  (eO (f:=fun z=>z 0) (gI ag)) ho
  (vL Complex.continuous_normSq vt) iT.cH.continuousOn
  (fun ζ h=>(iT.be ζ h).1) iT.bH (fun z hz=>gV hz)
lemma qM (ag:aI t) (hn:∀i,lz (nR t i) (nR t i)=1)
  (cont:∀w:W7,Continuous fun z:complexBall=>w•z)
  (inv:∀(w:W7) (x y:complexBall),aG (w•x).1 (w•y).1=aG x.1 y.1)
  (pp:∀g∈dL,g∉dv→∀z,z∉bo→ g•z∈bo)
  (kU:∃δ':ℝ,0<δ'∧∀z z':complexBall,1/2≤Tw (ak z.1)→Tw (ak z'.1)≤3/8 →
   δ'≤aG z.1 z'.1):IsOpen O3:=by
 obtain⟨δ',cD,hg⟩:=kU
 have ho:IsOpen {z:complexBall | ∀g∈dL,g•z∈{z:complexBall | 3/8<Tw (ak z.1)}}:=by
  refine oG (E:=dv) (A:=bo) (d:=fun x y=>aG x.1 y.1)
   (δ:=δ') cont inv (fun z=>iI cD z)
   (vL vt qT) ?_ pp (fun x hx y hy=>hg x y hx (vH.mp hy))
  exact closure_inv (B:=complexBall) dj fun i hi z hz=>by
   change _<Tw (ak (r7 i•z).1)
   rw[ra ag hn hi]
   exact hz
 have ho':IsOpen {z:complexBall | ∀g∈dL,3/8<Tw (OMA.af.aa (OMA.af.cR (g•z).1))}:=by
  simp only[bg (xW _)]
  exact ho
 exact oH (eO (fu ag hn)) ho'
  (vL Complex.continuous_normSq vt) gP.cH.continuousOn
  (fun ζ h=>(gP.be ζ h).1) gP.bH (fun z hz=>gU hz)
lemma mH (N:au e1' r p ε χ σ g1 g2) (h0:IsOpen (O0 p ε)) (h3:IsOpen O3) (k:Fin 4):
  OMA.af.af (V4 r p ε χ σ k) (O4 r p ε k) (c4 r p ε χ σ k) (D4 r p ε σ k) (ar χ g1 g2 k) (bm χ g1 g2 k):=
 match k with
 | 0=>OMA.af.pm h0 fun ζ h=>(ct ζ h).2
 | 1=>pn N.L1.bK
 | 2=>pn N.L2.bK
 | 3=>OMA.af.po h3 fun ζ h=>(bP ζ h).2
lemma iV (N:au e1' r p ε χ σ g1 g2) {z:C₂} (h:z∈V4 r p ε χ σ 0):z∉V4 r p ε χ σ 3:=fun h1=>by
 have a:=N.gW h.1 (ct _ h.2).1
 have b:=(bP _ h1.2).1
 rw[bg h.1]at b
 linarith
lemma iU (N:au e1' r p ε χ σ g1 g2) {z:C₂} (h:z∈V4 r p ε χ σ 0):z∉V4 r p ε χ σ 2:=
 N.tx (ct _ h.2).1
lemma iW (N:au e1' r p ε χ σ g1 g2) {z:C₂} (h:z∈V4 r p ε χ σ 1):z∉V4 r p ε χ σ 3:=fun h1=>by
 have a:=N.jl h
 have b:=(bP _ h1.2).1
 rw[bg h.1]at b
 linarith
lemma j9 (N:au e1' r p ε χ σ g1 g2) (h0:IsOpen (O0 p ε)) (h3:IsOpen O3) (k l:Fin 4) (hkl:k≠l):
  Ov (V4 r p ε χ σ k) (O4 r p ε k) (c4 r p ε χ σ k) (ar χ g1 g2 k) (V4 r p ε χ σ l) (c4 r p ε χ σ l)
   (ar χ g1 g2 l):=by
 have P:=mH N h0 h3
 have D:=fun k l h=>Ov.tF (V':=V4 r p ε χ σ l) (c':=c4 r p ε χ σ l) (φ':=ar χ g1 g2 l)
  (P k).be (P k).aY h
 match k,l,hkl with
 | 0,0,h | 1,1,h | 2,2,h | 3,3,h=>exact absurd rfl h
 | 0,1,_=>exact N.pg ct
 | 1,0,_=>exact N.tK ct
 | 1,2,_=>exact N.tM
 | 2,1,_=>exact N.tN
 | 2,3,_=>exact N.tO bP
 | 3,2,_=>exact N.ph bP
 | 0,2,_=>exact D 0 2 fun z h=>iU N h
 | 2,0,_=>exact D 2 0 fun z h h'=>iU N h' h
 | 0,3,_=>exact D 0 3 fun z h=>iV N h
 | 3,0,_=>exact D 3 0 fun z h h'=>iV N h' h
 | 1,3,_=>exact D 1 3 fun z h=>iW N h
 | 3,1,_=>exact D 3 1 fun z h h'=>iW N h' h
structure cI (r7':Fin 7→ C₂→ C₂) (I:Set (Fin 7)) (V:Set C₂) (O:Set ℂ) (c:C₂→ℂ) (φ:ℂ→ C₂)
  (τ:Fin 7→ℂ→ℂ):Prop where
 inv:∀i∈I,∀z∈V,r7' i z∈V
 kp:∀i∈I,∀z∈V,c (r7' i z)=τ i (c z)
 φ_eq:∀i∈I,∀ζ∈O,φ (τ i ζ)=r7' i (φ ζ)
 bG:∀i∈I,DifferentiableOn ℂ (fun ζ=>conj (τ i ζ)) O
lemma oO (ag:aI t) (h0:0<t) (h1:t<1) {ρ:W7→ C₂→ C₂}
  (hρ:∀w (z:complexBall),ρ w z.val=(w•z).val) {U:Set (ℝ×ℝ×ℝ)} {J:Set ℝ}
  {y h:ℝ×ℝ×ℝ→ℝ} {D:ℝ×ℝ×ℝ→ℂ} {G:ℝ× ℂ→ℝ×ℝ×ℝ} (L:bc U J y h D G):
  cI (fun i=>ρ (r7 i)) (Set.range eE) (pV U) {ζ | ζ.im∈J} (pc y h) (fun ζ=>aP h G (ζ,0))
   (fun j ζ=>2*(bf t j:ℂ)-conj ζ) where
 inv:=fun i hi z hz=>by
  rw[(hρ (r7 i) ⟨z,hz.1⟩).trans (gJ ag h0 h1 hi _)]
  exact(L.mirror (bf t i) hz).1
 kp:=fun i hi z hz=>by
  rw[(hρ (r7 i) ⟨z,hz.1⟩).trans (gJ ag h0 h1 hi _)]
  exact(L.mirror (bf t i) hz).2.1
 φ_eq:=fun i hi ζ hζ=>by
  rw[(hρ (r7 i) ⟨aP h G (ζ,0),(L.bK.cP ζ hζ 0 (by simp)).1⟩).trans (gJ ag h0 h1 hi _)]
  exact L.te (bf t i) hζ
 bG:=fun i _=>by
  simp only[map_sub,Complex.conj_conj]
  fun_prop
open Matrix in
lemma mG (ag:aI t) (h0:0<t) (h1:t<1) (hn:∀i,lz (nR t i) (nR t i)=1)
  (hU:∀i,(gM t i)ᴴ*H*gM t i=H) {ρ:W7→ C₂→ C₂}
  (hρ:∀w (z:complexBall),ρ w z.val=(w•z).val) (N:au e1' r p ε χ σ g1 g2) (k:Fin 4):
  cI (fun i=>ρ (r7 i)) (I4 k) (V4 r p ε χ σ k) (O4 r p ε k) (c4 r p ε χ σ k) (ar χ g1 g2 k) (ff t k):=by
 match k with
 | 0=>
  refine⟨fun i hi z hz=>?_,fun i hi z hz=>?_,fun i hi ζ hζ=>?_,fun i hi=>
    (OMA.af.rD (hU i)).mono fun ζ h=>(ct ζ h).2⟩
  · rw[hρ (r7 i) ⟨z,hz.1⟩]
    exact pG (f:=fun z=>z 0) (eO (f:=fun z=>z 0) (gI ag))
     (wa ⟨i,hi,rfl⟩) (z:=⟨z,hz.1⟩) hz
  · rw[hρ (r7 i) ⟨z,hz.1⟩]
    exact gI ag i hi ⟨z,hz.1⟩
  · have m:=(iT.be ζ (ct ζ hζ).2).1
    exact(mQ ag hi ⟨_,m⟩ rfl).trans (hρ (r7 i) ⟨_,m⟩).symm
 | 1=>exact oO ag h0 h1 hρ N.L1
 | 2=>exact oO ag h0 h1 hρ N.L2
 | 3=>
  refine⟨fun i hi z hz=>?_,fun i hi z hz=>?_,fun i hi ζ hζ=>?_,?_⟩
  · rw[hρ (r7 i) ⟨z,hz.1⟩]
    exact pG (eO (fu ag hn)) (wa ⟨i,hi,rfl⟩) (z:=⟨z,hz.1⟩) hz
  · rw[hρ (r7 i) ⟨z,hz.1⟩]
    exact fu ag hn i hi ⟨z,hz.1⟩
  · have m:=(dm (bP ζ hζ).2).1
    exact(mR ag hn hi (bP ζ hζ).2 ⟨_,m⟩ rfl).trans (hρ (r7 i) ⟨_,m⟩).symm
  · rintro _ ⟨i,rfl⟩
    exact(OMA.af.pE (by rw[(eT t i).2];exact hn i)).mono fun ζ h=>(bP ζ h).2
lemma qX (ag:aI t) (hn:∀i,lz (nR t i) (nR t i)=1) (N:au e1' r p ε χ σ g1 g2):
   ∀z∈og ea dL (bn (p+3*ε/2)) bo,∃k,z.val∈V4 r p ε χ σ k:=by
 rintro z ((h | h) | h)
 · rcases N.rJ z.2 (vY.mp fun h'=>h (Or.inl h')) (vY.mp fun h'=>h (Or.inr h'))with h3 | h3
   · exact⟨1,h3⟩
   · exact⟨2,h3⟩
 · refine⟨0,z.2,(fB (f:=fun z=>z 0) (eO (f:=fun z=>z 0) (gI ag)) z).mpr fun g hg=>?_⟩
   exact lt_of_le_of_lt (h g hg:ah (g•z).1≤_) (by linarith[N.br])
 · refine⟨3,z.2,(fB (eO (fu ag hn)) z).mpr fun g hg=>?_⟩
   rw[bg (g•z).2]
   linarith[show 1/2≤Tw (ak (g•z).1)from h g hg]
lemma qY (ag:aI t) (hn:∀i,lz (nR t i) (nR t i)=1) (N:au e1' r p ε χ σ g1 g2) (k:Fin 4):
  (I4 k=Set.range e1∧∀z:complexBall,z.val∈V4 r p ε χ σ k→z∈i6 ea bo) ∨
  (I4 k=Set.range e2∧∀z:complexBall,z.val∈V4 r p ε χ σ k→z∈i6 dL (bn (p+3*ε/2))) ∨
  (I4 k=Set.range eE∧∀z:complexBall,z.val∈V4 r p ε χ σ k→z∈eB (bn (p+3*ε/2)) bo):=by
 match k with
 | 0=>
  refine Or.inl ⟨rfl,fun z hz g hg h=>?_⟩
  linarith[N.gW (g•z).2 ((fB (f:=fun z=>z 0) (eO (f:=fun z=>z 0) (gI ag)) z).mp
   hz.2 g hg),show 1/2≤Tw (ak (g•z).1)from h]
 | 1=>
  refine Or.inr (Or.inr ⟨rfl,fun z hz h=>h.elim (vY.mpr (N.eW hz).1) fun h=>?_⟩)
  linarith[N.jl hz,show 1/2≤Tw (ak z.1)from h]
 | 2=>
  refine Or.inr (Or.inr ⟨rfl,fun z hz h=>h.elim (fun h=>?_) (vY.mpr (N.ez hz).2.2)⟩)
  linarith[(N.ez hz).2.1,N.br,show ah z.1≤-(p+3*ε/2)from h]
 | 3=>
  refine Or.inr (Or.inl ⟨rfl,fun z hz g hg h=>?_⟩)
  have h1:=(fB (eO (fu ag hn)) z).mp hz.2 g hg
  rw[bg (g•z).2]at h1
  linarith[N.gW (g•z).2 (by linarith[N.br,show ah (g•z).1≤-(p+3*ε/2)from h])]
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL
lemma qV {q q':Fin 3→ℝ} (h1:lz q q=-1) (hq:0<q 2) (h1':lz q' q'=-1) (hq':0<q' 2):
  (Tw q-Tw q')^2≤lz q q'^2-1:=by
 rw[gE h1,gE h1']
 have s0:0<1+q 1^2:=by positivity
 have s0':0<1+q' 1^2:=by positivity
 have s1:=vG.mpr s0
 have s1':=vG.mpr s0'
 have s2:=vI s0.le
 have s2':=vI s0'.le
 set s:=sqrt (1+q 1^2)
 set s':=sqrt (1+q' 1^2)
 unfold lz at h1 h1' ⊢
 generalize q 0=a at *
 generalize q 1=u at *
 generalize q 2=c at *
 generalize q' 0=a' at *
 generalize q' 1=u' at *
 generalize q' 2=c' at *
 have p1:0<s*s':=mul_pos s1 s1'
 have ab:∀{x y s s':ℝ},x^2<s^2→y^2<s'^2→0<s→0<s'→x*y<s*s':=fun h1 h2 h3 h4=>
  (le_abs_self _).trans_lt (by
   rw[abs_mul]
   exact mul_lt_mul'' (wM h1 h3.le) (wM h2 h4.le) (abs_nonneg _) (abs_nonneg _))
 have k0:=ab (by nlinarith:a^2<c^2) (by nlinarith:a'^2<c'^2) hq hq'
 have k2:=ab (by linarith:u^2<s^2) (by linarith:u'^2<s'^2) s1 s1'
 have k1:s*s'≤c*c'-a*a':=by
  refine wX ?_ (by linarith)
  have e:(c*c'-a*a')^2-(s*s')^2=(a*c'-c*a')^2:=by
   rw[vQ,s2,s2',show u^2=c^2-a^2-1 by linarith,show u'^2=c'^2-a'^2-1 by linarith]
   ring
  nlinarith[vn (a*c'-c*a')]
 have k3:=vD (by linarith) (by linarith:s*s'-u*u'≤c*c'-a*a'-u*u') 2
 have k4:(s*s'-u*u')^2-(u*s'-s*u')^2=(s^2-u^2)*(s'^2-u'^2):=by ring
 rw[s2,s2']at k4
 have k5:1≤(s*s')^2:=by
  rw[vQ,s2,s2']
  nlinarith[vn u,vn u',mul_nonneg (vn u) (vn u')]
 have k6:(u/s-u'/s')^2≤(u*s'-s*u')^2:=by
  rw[div_sub_div _ _ s1.ne' s1'.ne',wi,wr (by positivity)]
  exact le_mul_of_one_le_right (vn _) k5
 nlinarith
lemma qU:∃δ':ℝ,0<δ'∧∀z z':complexBall,1/2≤Tw (ak z.1)→Tw (ak z'.1)≤3/8 →
  δ'≤aG z.1 z'.1:=by
 refine⟨1/64,by norm_num,fun z z' h h'=>?_⟩
 obtain⟨a1,-,a2,-⟩:=OMA.af.cT z.2
 obtain⟨b1,-,b2,-⟩:=OMA.af.cT z'.2
 have h1:=qV a1 a2 b1 b2
 have h2:=oL z.2 z'.2
 nlinarith
lemma rs:PreconnectedSpace complexBall:=
 yx (Convex.isPreconnected fun x hx y hy a b ha hb hab=>by
  obtain rfl:b=1-a:=by linarith
  convert jE hx hy ha (by linarith)using 1
  ext i
  simp[dF])
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL Matrix
lemma uB [PreconnectedSpace complexBall] [MulAction W7 complexBall] {t:ℝ} (h0:0<t) (h1:t<1)
  {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ} {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ}
  (N:au e1' r p ε χ σ g1 g2) (ag:aI t)
  {d:complexBall→ complexBall→ℝ} {δ1 δ2 δE δ:ℝ} (hd:∀z z',d z z'=aG z.1 z'.1)
  (hH:ap (H1 t) (K1 t) (H2 t) (K2 t) (HE t) (KE t) (bn (p+3*ε/2)) bo d δ1 δ2 δE δ)
  {ρ:W7→ C₂→ C₂} (hρ:∀w (z:complexBall),ρ w z.val=(w•z).val)
  (ox:∀w,ContDiffOn ℝ ∞ (ρ w) complexBall)
  (hn:∀i,lz (nR t i) (nR t i)=1) (hU:∀i,(gM t i)ᴴ*H*gM t i=H)
  (kU:∃δ':ℝ,0<δ'∧∀z z':complexBall,1/2≤Tw (ak z.1)→Tw (ak z'.1)≤3/8 →
   δ'≤aG z.1 z'.1)
  (εc:W7 →* ℤˣ) (hε:∀i,εc (r7 i)=-1):
  OMA.aQ.bw r7 ρ
   (Subtype.val '' eU (bn (p+3*ε/2)) bo (av (H1 t)) (av (H2 t)) (av (HE t)))
   (fQ (Set.range e1) (Set.range e2) (Set.range eE) (bn (p+3*ε/2)) bo (av (H1 t))
    (av (H2 t)) (av (HE t)) (b9 e1 (K1 t)) (b9 e2 (K2 t)) (b9 eE (KE t))) I4
   (V4 r p ε χ σ) ∧
  OMA.aQ.eb r7 ρ I4 (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) (ff t) ∧
  ∃S,OMA.aQ.al W7 εc ρ (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S:=by
 have cont:∀w:W7,Continuous fun z:complexBall=>w•z:=fun w=>by
  refine continuous_induced_rng.mpr ((ox w).continuousOn.domRestrict.congr fun z=>?_)
  exact hρ w z
 have inv:∀(w:W7) (x y:complexBall),aG (w•x).1 (w•y).1=aG x.1 y.1:=fun w x y=>by
  rw[←hd,←hd]
  exact hH.m1.inv w x y
 have o0:IsOpen (O0 p ε):=qL ag h0 h1 N.br cont inv hH.pr
 have o3:IsOpen O3:=qM ag hn cont inv hH.ps kU
 have P:=mH N o0 o3
 have M:=mG ag h0 h1 hn hU hρ N
 have F:=hH.sn hρ (I:=I4) (V:=V4 r p ε χ σ) (fun k=>(P k).aO) (fun k=>(M k).inv)
  (qX ag hn N) (qY ag hn N)
 have Q:OMA.aQ.eb r7 ρ I4 (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) (ff t):=
  OMA.aQ.tW ox P (fun k=>(M k).inv) (fun k=>(M k).kp) (fun k=>(M k).φ_eq)
   (fun k=>(M k).bG) (fun k l h=>(j9 N o0 o3 k l h).eq) (fun k l h=>(j9 N o0 o3 k l h).bG)
   (fun k l h=>(j9 N o0 o3 k l h).ek)
 exact⟨F,Q,OMA.aQ.uC F Q εc hε⟩
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL
lemma pW [MulAction W7 complexBall] {t:ℝ} (h0:0<t) (h1:t≤1/2) (ag:aI t)
  {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ} {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ}
  (N:au e1' r p ε χ σ g1 g2)
  {d:complexBall→ complexBall→ℝ} {δ1 δ2 δE δ:ℝ} (hd:∀z z',d z z'=aG z.1 z'.1)
  (hH:ap (H1 t) (K1 t) (H2 t) (K2 t) (HE t) (KE t) (bn (p+3*ε/2)) bo d δ1 δ2 δE δ)
  (εc:W7 →* ℤˣ) (hε:∀i,εc (r7 i)=-1):
  OMA.aQ.bw r7 ai
   (Subtype.val '' eU (bn (p+3*ε/2)) bo (av (H1 t)) (av (H2 t)) (av (HE t)))
   (fQ (Set.range e1) (Set.range e2) (Set.range eE) (bn (p+3*ε/2)) bo (av (H1 t))
    (av (H2 t)) (av (HE t)) (b9 e1 (K1 t)) (b9 e2 (K2 t)) (b9 eE (KE t))) I4
   (V4 r p ε χ σ) ∧
  OMA.aQ.eb r7 ai I4 (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) (ff t) ∧
  ∃S,OMA.aQ.al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S:=by
 haveI:=rs
 exact uB h0 (by linarith) N ag hd hH (fun w z=>b8 w z.2) (fun w=>fa h0 h1 ag w)
  (bA h0 h1) (i5 h0 h1) qU εc hε
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ
noncomputable section
def cO:Fin 7→ℤˣ:=![1,-1,-1,1,-1,-1,-1]
def cV:Fin 7→ℤˣ:=![-1,-1,1,-1,-1,-1,1]
def dG:Fin 7→ℤˣ:=![-1,-1,-1,-1,1,1,-1]
def dx (a b:C₂):ℂ:=a 0*b 1-a 1*b 0
def J2 (L:C₂ →L[ℝ] C₂) (e:ℂ):ℂ:=dx (L ![e,0]) (L ![0,1])
def sR (s:ℤˣ):ℝ:=((s:ℤ):ℝ)
def uh (uc uR:ℂ→ℂ):Fin 4→ℂ→ℂ:=![uc,fun _=>-I,fun _=>-I,uR]
structure iw [MulAction W7 complexBall] (t:ℝ) (Fd:Set C₂) (V:Fin 4→ Set C₂) (O:Fin 4→ Set ℂ)
  (φ:Fin 4→ℂ→ C₂) (S:C₂→ C₂) (χu χN χF:W7 →* ℤˣ) (uc nu uR:ℂ→ℂ)
  (u N:C₂→ C₂) (F:C₂→ℂ):Prop where
 vm:∀i,χu (r7 i)=cO i
 vk:∀i,χN (r7 i)=cV i
 vj:∀i,χF (r7 i)=dG i
 u_smooth:ContDiffOn ℝ ∞ u complexBall
 gC:ContDiffOn ℝ ∞ N complexBall
 gA:ContDiffOn ℝ ∞ F complexBall
 u_eq:∀w,∀z∈complexBall,S z=z→u (ai w z)=sR (χu w)•fderiv ℝ (ai w) z (u z)
 jV:∀w,∀z∈complexBall,S z=z→N (ai w z)=sR (χN w)•fderiv ℝ (ai w) z (N z)
 jO:∀w,∀z∈complexBall,S z=z→F (ai w z)=(sR (χF w):ℂ)*J2 (fderiv ℝ (ai w) z) (F z)
 jW:∀z∈complexBall,S z=z→ fderiv ℝ S z (N z)=0
 lS:∀k,∀ζ∈O k,φ k ζ∈Fd→∀ᶠ ξ in nhds ζ,u (φ k ξ)=fderiv ℝ (φ k) ξ (uh uc uR k ξ)
 qJ:∀ζ∈O 0,φ 0 ζ∈Fd→∀ᶠ ξ in nhds ζ,N (φ 0 ξ)=![0,nu ξ]
 qv:∀ζ∈O 0,φ 0 ζ∈Fd→∀ᶠ ξ in nhds ζ,F (φ 0 ξ)=uc ξ*nu ξ
 qK:∀ζ∈O 3,φ 3 ζ∈Fd→∀ᶠ ξ in nhds ζ,N (φ 3 ξ)=-I•fderiv ℝ (φ 3) ξ (uR ξ)
 qw:∀ζ∈O 3,φ 3 ζ∈Fd→F (φ 3 ζ)≠0
 qH:∀k,k=1∨k=2→∀ζ∈O k,φ k ζ∈Fd→N (φ k ζ)≠0∧F (φ k ζ)≠0
structure dr (t a:ℝ) (uc nu:ℂ→ℂ):Prop where
 o9:ContDiffOn ℝ ∞ nu {ζ | normSq ζ<1}
 lT:ContDiffOn ℝ ∞ uc {ζ | normSq ζ<1}
 tC:∀(i:Fin 5) (ζ:ℂ),normSq ζ<1→ |lz (nC t i) (OMA.af.aa ζ)| ≤1/20 →
  nu (
    OMA.af.aN (cM (nC t i) (![1,I,1,I,-1] i)) ζ) =
   ![-1,1,-1,-1,-1] i*![1,I,1,I,-1] i*conj (nu ζ) /
    ((nC t i 2:ℂ)*conj ζ-conj (⟨nC t i 0,nC t i 1⟩:ℂ))
 uO:∀(i:Fin 5) (ζ:ℂ),normSq ζ<1→ |lz (nC t i) (OMA.af.aa ζ)| ≤1/20 →
  uc (
    OMA.af.aN (cM (nC t i) (![1,I,1,I,-1] i)) ζ) =
   ![1,-1,-1,-1,1] i*(-conj (uc ζ) /
    ((nC t i 2:ℂ)*conj ζ-conj (⟨nC t i 0,nC t i 1⟩:ℂ))^2)
 tD:∀z∈complexBall,-a≤ah z→0≤lz (nC t 0) (OMA.af.aa (z 0))→0≤lz (nC t 4) (OMA.af.aa (z 0)) →
  nu (z 0)=(sqrt (1+ah z^2):ℂ)*(I/aq (nx z) (ah z))
 uQ:∀z∈complexBall,-a≤ah z→0≤lz (nC t 0) (OMA.af.aa (z 0))→0≤lz (nC t 4) (OMA.af.aa (z 0)) →
  uc (z 0)=-((1+ah z^2:ℝ):ℂ)*(I/aq (nx z) (ah z)^2)
 jt:∀ζ:ℂ,normSq ζ<1→(∀i,0≤lz (nC t i) (OMA.af.aa ζ)) →
  (nu ζ=0↔lz (nC t 0) (OMA.af.aa ζ)=0∧lz (nC t 1) (OMA.af.aa ζ)=0) ∧
  (nu ζ=0→ LinearMap.det (fderiv ℝ nu ζ).toLinearMap<0)
 lU:∀ζ:ℂ,normSq ζ<1→(∀i,0≤lz (nC t i) (OMA.af.aa ζ)) →
  (uc ζ=0↔lz (nC t 2) (OMA.af.aa ζ)=0 ∧
   (lz (nC t 1) (OMA.af.aa ζ)=0∨lz (nC t 3) (OMA.af.aa ζ)=0)) ∧
  (uc ζ=0→ LinearMap.det (fderiv ℝ uc ζ).toLinearMap<0)
structure cW (t δ:ℝ) (uR:ℂ→ℂ):Prop where
 aA:0<δ
 s:ContDiffOn ℝ ∞ uR {w | normSq w<1}
 m:∀(i:Fin 4) (w:ℂ),normSq w<1→ |lz (nR t i) (OMA.af.aa w)| ≤δ →
  (∀j,0≤lz (nR t j) (OMA.af.aa w)∨ |lz (nR t j) (OMA.af.aa w)| ≤δ) →
  uR (OMA.af.aV (nR t i) w)=(![1,-1,-1,1] i:ℝ)•fderiv ℝ (OMA.af.aV (nR t i)) w (uR w)
 n:∀w:ℂ,normSq w<1→0≤Tw (OMA.af.aa w)→Tw (OMA.af.aa w)≤1/2 →
  uR w=-I*((1-w^2)/2)
 z:∀w:ℂ,normSq w<1→0≤Tw (OMA.af.aa w)→(∀i,0≤lz (nR t i) (OMA.af.aa w)) →
  (uR w=0↔lz (nR t 1) (OMA.af.aa w)=0∧lz (nR t 2) (OMA.af.aa w)=0) ∧
  (uR w=0→ LinearMap.det (fderiv ℝ uR w).toLinearMap<0)
end
end OMA.T7
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
noncomputable section
def S0 (t:ℝ):ℝ:=(1+t^2)/(1-t^2)
def ay (t:ℝ):ℝ:=(1+aB t)/TT t
def cJ (t:ℝ):ℝ:=aB t/(2*aB t-1)
def bp (t:ℝ):ℝ:=1/(sqrt 2*S0 t*(2*aB t-1))
def bx (t:ℝ):ℝ:=(1-aB t)/(2*aB t-1)
def Vs (t:ℝ) (a p ζ:ℂ):ℂ:=a*(ay t*(ζ+I)-conj p*(1+I*ζ))
def V1 (t:ℝ):ℂ→ℂ:=
 Vs t ⟨-(sqrt 2*bx t),-(1+sqrt 2*bp t)⟩ ⟨cJ t,bp t⟩
def fr (t:ℝ):ℂ→ℂ:=Vs t ⟨sqrt 2/2,-(1+sqrt 2/2)⟩ ⟨1/2,1/2⟩
def fs (t:ℝ):ℂ→ℂ:=Vs t ⟨sqrt 2/2,-(1-sqrt 2/2)⟩ ⟨-1/2,1/2⟩
def V3 (t:ℝ):ℂ→ℂ:=
 Vs t ⟨1+sqrt 2*bp t,sqrt 2*bx t⟩ ⟨-cJ t,bp t⟩
def dn (n:Fin 3→ℝ) (ζ:ℂ):ℂ:=n 2*conj ζ-conj (⟨n 0,n 1⟩:ℂ)
def cI (t:ℝ) (i:Fin 5) (o χ:ℂ) (f:ℂ→ℂ):=∀ζ,dn (nC t i) ζ≠0 →
 f (aN (cM (nC t i) o) ζ)=χ*o*conj (f ζ)/dn (nC t i) ζ
lemma dh {t:ℝ} (h0:0<t) (h1:t≤1/10):
   0<TT t∧TT t≤1/5∧aB t^2=1-TT t^2/2∧49/50≤aB t∧aB t<1 ∧
    1≤S0 t∧S0 t^2*(1-TT t^2)=1∧2*t/(1-t^2)=S0 t*TT t:=by
 have h2:0<1-t^2:=by nlinarith
 have h3:0<1+t^2:=by positivity
 have hT:0<TT t:=by unfold TT;positivity
 have hT2:TT t≤1/5:=by
   unfold TT;rw[wr h3];nlinarith
 have hb:aB t^2=1-TT t^2/2:=by
   unfold aB;rw[vI];nlinarith
 have hb0:0≤aB t:=xv _
 refine⟨hT,hT2,hb,?_,?_,?_,?_,?_⟩
 · by_contra hc;push Not at hc;nlinarith
 · by_contra hc;push Not at hc;nlinarith[mul_pos hT hT]
 · unfold S0;rw[wx h2];nlinarith
 · unfold S0 TT;field_simp;ring
 · unfold S0 TT;field_simp
lemma kb {t:ℝ} {i:Fin 5} {o χ a p:ℂ}
  (h1:a*(ay t-I*conj p)*⟨nC t i 0,nC t i 1⟩+a*(I*ay t-conj p)*nC t i 2
   = χ*o*(conj a*(ay t+I*p)))
  (h2:-(a*(ay t-I*conj p)*nC t i 2)-a*(I*ay t-conj p)*conj ⟨nC t i 0,nC t i 1⟩
   = χ*o*(conj a*(-(I*ay t)-p))):cI t i o χ (Vs t a p):=by
 intro ζ hd
 have e:aN (cM (nC t i) o) ζ*dn (nC t i) ζ=⟨nC t i 0,nC t i 1⟩*conj ζ-nC t i 2:=by
  rw[←vx (_-_) hd];simp[aN,cM,dn,sub_eq_add_neg]
 have e4:dn (nC t i) ζ=nC t i 2*conj ζ-conj ⟨nC t i 0,nC t i 1⟩:=rfl
 rw[wU hd]
 simp only[Vs,map_mul,map_sub,map_add,conj_I,conj_ofReal,conj_conj,map_one]
 linear_combination a*(ay t-I*conj p)*e+a*(I*ay t-conj p)*e4+conj ζ*h1+h2
lemma dX {t:ℝ} (h0:0<t) (h1:t≤1/10):
  nC t 0=![-S0 t,0,-(S0 t*TT t)] ∧
  nC t 1=![-sqrt 2,sqrt 2*(aB t/TT t),-(sqrt 2*(1/TT t))] ∧
  nC t 2=![0,sqrt 2*(1/TT t),-(sqrt 2*(aB t/TT t))] ∧
  nC t 3=![sqrt 2,sqrt 2*(aB t/TT t),-(sqrt 2*(1/TT t))] ∧
  nC t 4=![S0 t,0,-(S0 t*TT t)]:=by
 have h:=(dh h0 h1).2.2.2.2.2.2.2
 refine⟨?_,?_,?_,?_,?_⟩<;>ext i<;>fin_cases i <;>
  simp[nC,S0,wH,v9]
 all_goals (simp only[S0,wH]at h;linear_combination h)
section
variable {t:ℝ} (h0:0<t) (h1:t≤1/10)
include h0 h1
lemma je:ay t=aB t/TT t+1/TT t ∧
  (1/TT t-aB t/TT t)*(1/TT t+aB t/TT t)=1/2 ∧
  TT t=2*(1-aB t)*ay t∧2*(1-aB t)*ay t^2=1+aB t:=by
 obtain⟨hT,_,hb,_⟩:=dh h0 h1
 unfold ay
 refine⟨by ring,?_,?_,?_⟩<;>field_simp<;>nlinarith
lemma nd:0<bp t∧cJ t=1+bx t∧bx t^2+bp t^2=1/2∧0≤bx t∧bx t≤1/40 ∧
   S0 t*(1-2*(1-aB t)*cJ t)=sqrt 2*bp t ∧
   S0 t*(2*(1-aB t)*bp t)=sqrt 2*bx t∧cJ t*(2*aB t-1)=aB t:=by
 obtain⟨hT,hT5,hb,hb1,hb2,hs,hs2,_⟩:=dh h0 h1
 have hm:0<2*aB t-1:=by linarith
 have h2:(0:ℝ)<sqrt 2:=by positivity
 have h22:sqrt 2^2=2:=vI (by norm_num)
 have hs0:0<S0 t:=by linarith
 have:S0 t^2*(2*aB t^2-1)=1:=by rw[hb];linarith
 unfold cJ bp bx
 refine⟨by positivity,by rw[wy hm.ne',add_mul,vx _ hm.ne'];ring,?_,ze (by linarith) hm.le,?_,?_,?_,vx _ hm.ne'⟩
 · rw[wi,wi,vQ,vQ,h22,div_add_div _ _ (by positivity) (by positivity),
    wW (by positivity) (by positivity)]
   linear_combination (-2*(2*aB t-1)^2)*this
 · rw[wr hm];linarith
 · field_simp;linear_combination this
 · field_simp;rw[h22];ring
omit h0 h1 in
lemma mK {i:Fin 5} {a p χ:ℂ} {u v r σ:ℝ} (hσ:σ=1∨σ=-1) (hk:ay t=u+v)
  (huv:(v-u)*(v+u)=1/2) (e0:nC t i 0=r*σ) (e1:nC t i 1=r*u) (e2:nC t i 2=-(r*v))
  (h:a*r*(conj p+σ)=χ*I*conj a) (hp:p*conj p+σ*(p+conj p)+1/2=0):
  cI t i I χ (Vs t a p):=by
 have huv:((v:ℂ)-u)*(v+u)=1/2:=by have:=vr ofReal huv;push_cast at this;exact this
 have hN:(⟨nC t i 0,nC t i 1⟩:ℂ)=r*σ+r*u*I:=by rw[e0,e1];apply vo<;>simp
 have hc:conj (r*σ+r*u*I:ℂ)=r*σ-r*u*I:=by simp;ring
 refine kb ?_ ?_<;>simp only[hN,hc,e2,hk]<;>push_cast<;>rcases hσ with rfl | rfl<;>push_cast at *
 iterate 2 linear_combination (I*p+u+v)*h+(-I*a*r)*hp+(-I*a*r)*huv+(-a*conj p*r*u)*I_sq
 iterate 2 linear_combination (-I*u-I*v-p)*h+(a*r)*hp+(a*r)*huv+(a*r*u^2+a*r*u*v)*I_sq
omit h0 h1 in
lemma mI {a p χ:ℂ} {u v r:ℝ} (hk:ay t=u+v)
   (huv:(v-u)*(v+u)=1/2) (e:nC t 2=![0,r*v,-(r*u)])
   (h:a*r*conj p=χ*conj a) (hp:p*conj p-1/2=0):cI t 2 1 χ (Vs t a p):=by
 have huv:((v:ℂ)-u)*(v+u)=1/2:=by have:=vr ofReal huv;push_cast at this;exact this
 have hN:(⟨nC t 2 0,nC t 2 1⟩:ℂ)=r*v*I:=by rw[e];apply vo<;>simp
 have hc:conj (r*v*I:ℂ)=-(r*v*I):=by simp
 have e2:nC t 2 2=-(r*u):=by rw[e];rfl
 refine kb ?_ ?_<;>simp only[hN,hc,e2,hk]<;>push_cast
 · linear_combination (I*p+u+v)*h+(-I*a*r)*hp+(I*a*r)*huv+(-a*conj p*r*v)*I_sq
 · linear_combination (-I*u-I*v-p)*h+(a*r)*hp+(-a*r)*huv+(a*r*u*v+a*r*v^2)*I_sq
omit h0 h1 in
lemma mJ {i:Fin 5} {a p χ:ℂ} {s θ k σ:ℝ} (hσ:σ=1∨σ=-1) (hk:ay t=k)
   (e:nC t i=![-(σ*s),0,-(s*(θ*k))]) (h:a*s*(1-σ*θ*conj p)=-(χ*conj a))
   (hp:p+conj p-σ*θ*k^2-σ*θ*(p*conj p)=0):cI t i σ χ (Vs t a p):=by
 have hN:(⟨nC t i 0,nC t i 1⟩:ℂ)=-(σ*s):=by rw[e];apply vo<;>simp
 have hc:conj (-(σ*s):ℂ)=-(σ*s):=by simp
 have e2:nC t i 2=-(s*(θ*k)):=by rw[e];rfl
 refine kb ?_ ?_<;>simp only[hN,hc,e2,hk]<;>push_cast<;>rcases hσ with rfl | rfl<;>push_cast at *
 · linear_combination (I*p+k)*(-1)*h+(I*a*s)*hp
 · linear_combination (I*p+k)*h+(-I*a*s)*hp
 · linear_combination (-I*k-p)*(-1)*h+(-a*s)*hp
 · linear_combination (-I*k-p)*h+(a*s)*hp
set_option maxHeartbeats 1000000 in
lemma q6:cI t 1 I 1 (V1 t)∧cI t 0 1 1 (V1 t)∧cI t 1 I 1 (fr t)∧cI t 2 1 (-1) (fr t) ∧
  cI t 2 1 (-1) (fs t)∧cI t 3 I (-1) (fs t)∧cI t 3 I (-1) (V3 t)∧cI t 4 (-1) (-1) (V3 t):=by
 obtain⟨n0,n1,n2,n3,n4⟩:=dX h0 h1
 obtain⟨k1,k2,k3,k4⟩:=je h0 h1
 obtain⟨-,c1,c2,-,-,c5,c6,c7⟩:=nd h0 h1
 have h22:sqrt 2*sqrt 2=2:=xN (by norm_num)
 have m0:nC t 0=![-(1*S0 t),0,-(S0 t*(2*(1-aB t)*ay t))]:=by rw[←k3,n0,wO]
 have m4:nC t 4=![-(-1*S0 t),0,-(S0 t*(2*(1-aB t)*ay t))]:=by rw[←k3,n4];simp
 have hr:2*cJ t-2*(1-aB t)*ay t^2-2*(1-aB t)*(cJ t^2+bp t^2)=0:=by
  rw[k4];linear_combination 2*c7-2*(1-aB t)*c2-2*(1-aB t)*(cJ t-1+bx t)*c1
 have s1:=fun a p χ=>mK (i:=1) (r:=sqrt 2) (σ:=-1) (a:=a) (p:=p) (χ:=χ) (.inr rfl) k1 k2 (by simp[n1]) (by rw[n1];rfl) (by rw[n1];rfl)
 have s3:=fun a p χ=>mK (i:=3) (r:=sqrt 2) (σ:=1) (a:=a) (p:=p) (χ:=χ) (.inl rfl) k1 k2 (by simp[n3]) (by rw[n3];rfl) (by rw[n3];rfl)
 generalize 2*(1-aB t)=θ at *
 refine⟨s1 _ _ _ ?a1 ?a2,ofReal_one▸mJ (.inl rfl) rfl m0 ?a3 ?a4,s1 _ _ _ ?_ ?_,mI k1 k2 n2 ?_ ?_,
  mI k1 k2 n2 ?_ ?_,s3 _ _ _ ?_ ?_,s3 _ _ _ ?a5 ?a6,
  (by simp:((-1:ℝ):ℂ)=-1)▸mJ (.inr rfl) rfl m4 ?a7 ?a8⟩
 case a1=>
  apply vo<;>simp
  · linear_combination (-(bx t)*(cJ t-1)-bp t^2)*h22-2*bx t*c1-2*c2
  · linear_combination (bx t*bp t-bp t*(cJ t-1))*h22-(sqrt 2+2*bp t)*c1
 case a5=>
  apply vo<;>simp
  · linear_combination (bx t*bp t-bp t*(cJ t-1))*h22-(sqrt 2+2*bp t)*c1
  · linear_combination (-(bx t)*(cJ t-1)-bp t^2)*h22-2*bx t*c1-2*c2
 case a3=>
  apply vo<;>simp
  · linear_combination (-(sqrt 2*bx t))*c5+(1+sqrt 2*bp t)*c6
  · linear_combination (-(sqrt 2*bx t))*c6-(1+sqrt 2*bp t)*c5
     - (bx t^2+bp t^2)*h22-2*c2
 case a7=>
  apply vo<;>simp
  · linear_combination (sqrt 2*bx t)*c6+(1+sqrt 2*bp t)*c5
     + (bx t^2+bp t^2)*h22+2*c2
  · linear_combination (sqrt 2*bx t)*c5-(1+sqrt 2*bp t)*c6
 case a2 | a6=>
  apply vo<;>simp
  · linear_combination (cJ t-1+bx t)*c1+c2
  · ring
 case a4=>
  apply vo<;>simp[vX]
  · linear_combination hr
  · right;ring
 case a8=>
  apply vo<;>simp[vX]
  · linear_combination -hr
  · right;ring
 all_goals apply vo<;>simp<;>first | linarith[h22] | nlinarith[h22]
end
end
end OMA.T7.bd
namespace OMA.T7.bd
lemma ul {ε x y:ℝ} (e0:0≤ε) (e1:ε≤1/50) (hy:0<y)
  (hA:0≤ε*(x^2+y^2)-x+1-ε/2) (hB:0≤ε*(x^2+y^2)+x+1-ε/2)
  (h:x^2+y^2-2*x+1/2<3/20*y∨x^2+y^2-1/2<3/20*y ∨
   x^2+y^2+2*x+1/2<3/20*y):y<1∧-(11/10)≤x∧x≤11/10:=by
 have hy1:y<1:=by rcases h with h | h | h<;>nlinarith[vn (x-1),vn (x+1)]
 have hx2:x^2≤4:=by
  apply sq_le_sq' (a:=x) (b:=2) .. |>.trans (by norm_num)<;>rcases h with h | h | h<;>nlinarith
 have h3:ε*(x^2+y^2)≤1/50*5:=ws e1 (by nlinarith) (by positivity) (by norm_num)
 exact⟨hy1,by linarith,by linarith⟩
lemma mq {Y k x y c cy:ℝ} (hY:9/10≤Y) (k0:0≤k) (k1:k≤1/20)
  (hc:1≤c) (hcy:7/10-1/100≤cy) (hy:0<y) (hx:x≤11/10):
  0<(1+Y-k)*(y+cy)+(1+Y+k)*(c-x):=by
 nlinarith[mul_nonneg (show 0≤1+Y-k-9/5 by linarith) (show 0≤y+cy by linarith),
  mul_nonneg (show 0≤1+Y+k by linarith) (show 0≤c-x+1/10 by linarith)]
lemma qN {Y k x y c cy:ℝ} (hY:9/10≤Y) (k0:0≤k)
  (hc:1≤c) (hc1:c≤41/40) (hcy:7/10-1/100≤cy) (hy:0<y) (hy1:y<1)
  (hx:x≤11/10) (h1:x^2+y^2-2*x+1/2<3/20*y) (h2:0≤x^2+y^2-1/2):
  0<(1+Y+k)*(y+cy)+(1+Y-k)*(x-c):=by
 nlinarith[mul_pos (show 0<1+Y by linarith) (show 0<y+cy+(x-c)by linarith),
  mul_nonneg k0 (show 0≤y+cy-(x-c)by linarith)]
lemma nT {ε x y s l:ℝ} (e0:0≤ε) (e1:ε≤1/50) (hs:1≤s) (hy:0<y)
   (hl:l=s*(ε*(x^2+y^2)-x+1-ε/2)/y) (h:l≤1/20):
   3/20*y≤x^2+y^2-1/2∧3/20*y≤x^2+y^2+2*x+1/2:=by
 rw[hl,wr hy]at h
 have h1:ε*(x^2+y^2)-x+1-ε/2≤y/20:=by
   by_contra hc;push Not at hc
   nlinarith
 have h2:99/100-y/20≤x:=by nlinarith[mul_nonneg e0 (add_nonneg (vn x) (vn y))]
 constructor
 · by_cases h3:0≤99/100-y/20
   · nlinarith[mul_self_le_mul_self h3 h2,vn (y-1/8)]
   · nlinarith[vn x]
 · nlinarith[vn (x+1),vn (y-1/10)]
lemma rf {b n H a α:ℝ} (a0:0≤a) (a1:a<1) (hn:n<1) (hb:b^2≤n) (hH:0≤H)
   (hH2:H^2=(1-n)^2+4*b^2) (hα:α=2*b/(H+(1-n))) (h:-a≤α):
   -((1-((1-a^2)/(1+a^2))^2/2)*(1+n))≤2*b:=by
 have hn0:=(vn b).trans hb
 have ha2:a^2<1:=by nlinarith only [a0,a1]
 have ou:0<(1-a^2)/(1+a^2):=yj (by linarith) (by positivity)
 have ow:(1-a^2)/(1+a^2)≤1:=by rw[zd (by positivity)];nlinarith only [vn a]
 have kW:(1-a^2)/(1+a^2)*(1+a^2)=1-a^2:=by field_simp
 generalize(1-a^2)/(1+a^2)=ρ at *
 have sT:ρ^2≤1:=by nlinarith only [ou,ow]
 have hq:0≤(1-ρ^2/2)*(1+n):=mul_nonneg (by linarith) (by linarith)
 rcases zf 0 b with hb0 | hb0
 · linarith
 rw[hα,wx (by linarith)]at h
 have g1:=vD (by linarith) (show -(2*b)≤a*(H+(1-n))by linarith) 2
 have g2:H-(1-n)≤a^2*(H+(1-n)):=
   le_of_mul_le_mul_right (by linarith:_≤_*(H+(1-n))) (by linarith)
 have g3:ρ*H≤1-n:=le_of_mul_le_mul_right (by linear_combination g2+H*kW) (by positivity:0<1+a^2)
 have g4:H≤1+n:=wX (by linarith) (by linarith)
 refine(abs_le_of_sq_le_sq' ?_ hq).1
 have g5:=vD (by positivity) g3 2
 have g6:=vq (vD hH g4 2) (sub_nonneg.2 sT)
 nlinarith only [g5,g6,hH2,mul_nonneg (vn (ρ^2)) (vn (1+n))]
lemma ti {c T β x b n:ℝ} (hc0:0<c) (hc1:c≤1/2) (hT:0<T) (hTc:T≤c/5)
  (hb:β^2=1-T^2/2) (sS:49/50≤β) (oq:β<1) (hn:0≤n) (w0:2*x≤T*(1+n))
  (w4:-(2*x)≤T*(1+n)) (hB:-((1-c)*(1+n))≤2*b):
  c/2≤-(T*(2*x))+2*β*b+(1+n)∧c/2≤2*b+β*(1+n) ∧
   c/2≤T*(2*x)+2*β*b+(1+n):=by
 have hTT:T*T≤c/25:=by nlinarith only [ws hTc hTc hT.le (by linarith),hc0,hc1]
 have hβ:1-T*T≤β:=by nlinarith only [hb,sS,oq,wg T]
 have hn1:0≤1+n:=by linarith
 have m0:=vy hTT hn1
 have m1:=vq w0 hT.le
 have m2:=vq w4 hT.le
 have m3:=vq hB (show 0≤β by linarith)
 have m3':=mul_nonneg (sub_nonneg.2 oq.le) (mul_nonneg (show 0≤1-c by linarith) hn1)
 have m4:=vy (show 1-c/25≤β by linarith) hn1
 have m6:=mul_nonneg hc0.le hn
 refine⟨?_,?_,?_⟩<;>linarith
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
def lC (t:ℝ) (i:Fin 5) (ζ:ℂ):ℝ:=lz (nC t i) (aa ζ)
section
variable {t:ℝ} (h0:0<t) (h1:t≤1/10)
include h0 h1
lemma bk:∀i,lz (nC t i) (nC t i)=1:=by
 obtain⟨n0,n1,n2,n3,n4⟩:=dX h0 h1
 have hs2:=(dh h0 h1).2.2.2.2.2.2.1
 have k2:=(je h0 h1).2.1
 have h22:sqrt 2*sqrt 2=2:=xN (by norm_num)
 intro i
 fin_cases i<;>simp only[wZ,xa,Fin.reduceFinMk,n0,n1,n2,n3,n4,lz,Matrix.cons_val]
 on_goal 3=>linear_combination (-(aB t/TT t)^2+(1/TT t)^2)*h22+2*k2
 on_goal 1=>linear_combination hs2
 on_goal 3=>linear_combination hs2
 all_goals linear_combination (1+(aB t/TT t)^2-(1/TT t)^2)*h22-2*k2
lemma ee:lz (nC t 0) (nC t 1)=0∧lz (nC t 1) (nC t 2)=0∧lz (nC t 2) (nC t 3)=0 ∧
  lz (nC t 3) (nC t 4)=0:=by
 obtain⟨n0,n1,n2,n3,n4⟩:=dX h0 h1
 have hT:=(dh h0 h1).1
 rw[n0,n1,n2,n3,n4]
 refine⟨?_,?_,?_,?_⟩<;>simp only[lz,Matrix.cons_val]<;>field_simp<;>ring
lemma kC (i:Fin 5) {ζ:ℂ} (hζ:normSq ζ<1):dn (nC t i) ζ≠0:=
 (eH (bk h0 h1 i) hζ).2
lemma l8 (i:Fin 5) (o:ℂ) {ζ:ℂ} (hζ:normSq ζ<1):
  aN (cM (nC t i) o) ζ=aV (nC t i) ζ∧normSq (aN (cM (nC t i) o) ζ)<1:=by
 have e:aN (cM (nC t i) o) ζ=aV (nC t i) ζ:=by
  rw[(eH (bk h0 h1 i) hζ).1];simp[aN,cM,sub_eq_add_neg]
 exact⟨e,e▸qu (bk h0 h1 i) hζ⟩
lemma ta (i j:Fin 5) (o:ℂ) {ζ:ℂ} (hζ:normSq ζ<1):
   lC t j (aN (cM (nC t i) o) ζ)=lC t j ζ-2*lz (nC t i) (nC t j)*lC t i ζ:=by
 have hn:=bk h0 h1 i
 rw[(l8 h0 h1 i o hζ).1,lC,aV,dN _ (ej hn (bz hζ) (bC hζ)),ed hn]
 · rfl
 · rw[cU hn,bz hζ]
lemma qf {ζ:ℂ} (hζ:normSq ζ<1):∃x y:ℝ,0<y∧1+I*ζ≠0 ∧
   ay t*(ζ+I)=(1+I*ζ)*⟨x,y⟩ ∧
   lC t 0 ζ=S0 t*((1-aB t)*(x^2+y^2)-x+1-(1-aB t)/2)/y ∧
   lC t 1 ζ=(x^2+y^2-2*x+1/2)/(sqrt 2*y) ∧
   lC t 2 ζ=(x^2+y^2-1/2)/(sqrt 2*y) ∧
   lC t 3 ζ=(x^2+y^2+2*x+1/2)/(sqrt 2*y) ∧
   lC t 4 ζ=S0 t*((1-aB t)*(x^2+y^2)+x+1-(1-aB t)/2)/y:=by
 obtain⟨n0,n1,n2,n3,n4⟩:=dX h0 h1
 obtain⟨hT,hT5,hb,hb1,hb2,hs,hs2,_⟩:=dh h0 h1
 obtain⟨k1,k2,k3,k4⟩:=je h0 h1
 have h22:sqrt 2*sqrt 2=2:=xN (by norm_num)
 have h2:0<sqrt 2:=by positivity
 have hk:TT t*ay t=1+aB t:=by unfold ay;field_simp
 have hk0:0<ay t:=yj (by linarith) hT
 obtain⟨a,b⟩:=ζ
 have hζ':a*a+b*b<1:=by simpa[normSq_apply]using hζ
 have hD:0<1-(a*a+b*b):=by linarith
 have hM:0<a^2+(1-b)^2:=by nlinarith[vn (1-b)]
 have hx:2*ay t*a/(a^2+(1-b)^2)*(a^2+(1-b)^2)=2*ay t*a:=vx _ hM.ne'
 have hy:ay t*(1-(a*a+b*b))/(a^2+(1-b)^2)*(a^2+(1-b)^2)
     = ay t*(1-(a*a+b*b)):=vx _ hM.ne'
 have hy0:0<ay t*(1-(a*a+b*b))/(a^2+(1-b)^2):=by positivity
 refine⟨2*ay t*a/(a^2+(1-b)^2),_,hy0,?_⟩
 generalize 2*ay t*a/(a^2+(1-b)^2)=x at *
 generalize ay t*(1-(a*a+b*b))/(a^2+(1-b)^2)=y at *
 have hxy:(x^2+y^2)*(a^2+(1-b)^2)=ay t^2*(a^2+(1+b)^2):=by
   apply xi hM.ne'
   linear_combination (x*(a^2+(1-b)^2)+2*ay t*a)*hx
     + (y*(a^2+(1-b)^2)+ay t*(1-(a*a+b*b)))*hy
 have ku:2*ay t*(aB t/TT t)=ay t^2-1/2:=by rw[k1];linear_combination (-1:ℝ)*k2
 have kv:2*ay t*(1/TT t)=ay t^2+1/2:=by rw[k1];linear_combination k2
 have L:∀(n:Fin 3→ℝ) (P R:ℝ),0<R→(2*n 0*a+2*n 1*b-n 2*(1+(a*a+b*b))) *
     (R*(a^2+(1-b)^2))=P*(a^2+(1-b)^2)*(1-(a*a+b*b)) →
     lz n (aa ⟨a,b⟩)=P/R:=by
   intro n P R hR h
   rw[show lz n (aa (⟨a,b⟩:ℂ)) =
     (2*n 0*a+2*n 1*b-n 2*(1+(a*a+b*b)))/(1-(a*a+b*b))by
      simp only[lz,aa,normSq_apply,Matrix.cons_val];ring,wW hD.ne' hR.ne']
   exact xi hM.ne' (by linear_combination h)
 refine⟨fun h=>?_,?_,L _ _ _ hy0 ?_,L _ _ _ (by positivity) ?_,L _ _ _ (by positivity) ?_,
   L _ _ _ (by positivity) ?_,L _ _ _ hy0 ?_⟩
 · have h3:=vr re h
   simp at h3
   nlinarith
 · apply vo<;>simp<;>apply xi hM.ne'
   · linear_combination (-(1-b))*hx+a*hy
   · linear_combination (-a)*hx-(1-b)*hy
 all_goals simp only[n0,n1,n2,n3,n4,Matrix.cons_val]
 · linear_combination (S0 t*(-2*a+TT t*(1+(a*a+b*b))))*hy
     - S0 t*(1-(a*a+b*b))*((1-aB t)*hxy-hx)
     + S0 t*(1-(a*a+b*b))*((1+(a*a+b*b))*hk-(1+(a*a+b*b)+2*b)/2*k4)
 · linear_combination (sqrt 2*sqrt 2*(-2*a+2*(aB t/TT t)*b+(1/TT t)*(1+(a*a+b*b))))*hy
     - (1-(a*a+b*b))*hxy+(2*(1-(a*a+b*b)))*hx+(ay t*(1-(a*a+b*b))
      * (-2*a+2*(aB t/TT t)*b+(1/TT t)*(1+(a*a+b*b))))*h22
     + (1-(a*a+b*b))*(2*b*ku+(1+(a*a+b*b))*kv)
 · linear_combination (sqrt 2*sqrt 2*(0*a+2*(1/TT t)*b+(aB t/TT t)*(1+(a*a+b*b))))*hy
     - (1-(a*a+b*b))*hxy+(0*(1-(a*a+b*b)))*hx+(ay t*(1-(a*a+b*b))
      * (0*a+2*(1/TT t)*b+(aB t/TT t)*(1+(a*a+b*b))))*h22
     + (1-(a*a+b*b))*(2*b*kv+(1+(a*a+b*b))*ku)
 · linear_combination (sqrt 2*sqrt 2*(2*a+2*(aB t/TT t)*b+(1/TT t)*(1+(a*a+b*b))))*hy
     - (1-(a*a+b*b))*hxy+(-2*(1-(a*a+b*b)))*hx+(ay t*(1-(a*a+b*b))
      * (2*a+2*(aB t/TT t)*b+(1/TT t)*(1+(a*a+b*b))))*h22
     + (1-(a*a+b*b))*(2*b*ku+(1+(a*a+b*b))*kv)
 · linear_combination (S0 t*(2*a+TT t*(1+(a*a+b*b))))*hy
     - S0 t*(1-(a*a+b*b))*((1-aB t)*hxy+hx)
     + S0 t*(1-(a*a+b*b))*((1+(a*a+b*b))*hk-(1+(a*a+b*b)+2*b)/2*k4)
end
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
def rE (ζ:ℂ):ℂ:=exp (log (1-ζ^2)/2)
lemma g7 {ζ:ℂ} (hζ:normSq ζ<1):0<(1-ζ^2).re:=by
 rw[normSq_apply]at hζ
 simp[vX];nlinarith[wg ζ.im]
lemma ia {ζ:ℂ} (hζ:normSq ζ<1):rE ζ^2=1-ζ^2:=by
 rw[rE,←exp_nat_mul,Nat.cast_ofNat,vZ _ xg,exp_log]
 intro h;have:=g7 hζ;simp[h]at this
lemma ga {ζ:ℂ} (hζ:normSq ζ<1):0<(rE ζ).re:=by
 have h1:=abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (g7 hζ)))
 rw[rE,exp_re,div_ofNat_im,log_im]
 exact mul_pos (Real.exp_pos _) (xR ⟨by linarith[ym],by linarith[ym]⟩)
lemma lw {ζ:ℂ} (hζ:normSq ζ<1): |(rE ζ).im| <(rE ζ).re:=by
 have h2:=g7 hζ
 rw[←ia hζ]at h2
 simp[vX]at h2
 exact wM (by nlinarith) (ga hζ).le
def bb (x:ℝ):ℝ:=Real.smoothTransition (2-20*x)
lemma bh {x:ℝ} (h:x≤1/20):bb x=1:=Real.smoothTransition.one_of_one_le (by linarith)
lemma aM {x:ℝ} (h:1/10≤x):bb x=0:=Real.smoothTransition.zero_of_nonpos (by linarith)
lemma km (x:ℝ):0≤bb x:=Real.smoothTransition.nonneg _
lemma iK (x:ℝ):bb x≤1:=Real.smoothTransition.le_one _
lemma gK:ContDiff ℝ ∞ bb:=by
 unfold bb;exact Real.smoothTransition.contDiff.comp (by fun_prop)
def bX (t:ℝ) (ζ:ℂ):ℂ:=
 (1-bb (lC t 1 ζ))*(1-bb (lC t 2 ζ))*(1-bb (lC t 3 ζ))*(I*rE ζ)
  + bb (lC t 1 ζ)*(1-bb (lC t 2 ζ))*((lC t 0 ζ+I*lC t 1 ζ)*V1 t ζ)
  + bb (lC t 2 ζ)*(1-bb (lC t 3 ζ))*fr t ζ
  + bb (lC t 2 ζ)*(1-bb (lC t 1 ζ))*fs t ζ
  + bb (lC t 3 ζ)*(1-bb (lC t 2 ζ))*V3 t ζ
set_option maxHeartbeats 1000000 in
lemma ua {t:ℝ} (h0:0<t) (h1:t≤1/10):∀ζ,normSq ζ<1 →
  rE (aN (cM (nC t 0) 1) ζ)=conj (rE ζ)/dn (nC t 0) ζ ∧
  rE (aN (cM (nC t 4) (-1)) ζ)=-(conj (rE ζ)/dn (nC t 4) ζ):=by
 intro ζ hζ
 obtain⟨n0,-,-,-,n4⟩:=dX h0 h1
 obtain⟨hT,hT5,hb,hb1,hb2,hs,hs2,_⟩:=dh h0 h1
 have sO:(S0 t:ℂ)^2*(1-(TT t:ℂ)^2)=1:=by exact_mod_cast hs2
 have hr:=ga hζ
 have hi:=abs_lt.1 (lw hζ)
 have ha:=abs_le.1 (abs_re_le_norm ζ)
 have ha':=abs_le.1 (abs_im_le_norm ζ)
 have hn:‖ζ‖<1:=by rw[normSq_eq_norm_sq]at hζ;nlinarith[norm_nonneg ζ]
 have key:∀(σ:ℝ) (i:Fin 5) (o:ℂ),(σ=1∨σ=-1)→nC t i 0=-(σ*S0 t)→nC t i 1=0 →
   nC t i 2=-(S0 t*TT t)→ rE (aN (cM (nC t i) o) ζ)=σ*(conj (rE ζ)/dn (nC t i) ζ):=by
  intro σ i o hσ e0 e1 e2
  have d0:dn (nC t i) ζ=S0 t*(σ-TT t*conj ζ):=by
   rw[dn,e0,e1,e2];apply vo<;>simp<;>ring
  have hd:=kC h0 h1 i hζ
  have hτ:=(l8 h0 h1 i o hζ).2
  have hσ2:(σ:ℂ)^2=1:=by rcases hσ with h | h<;>simp[h]
  have sq:rE (aN (cM (nC t i) o) ζ)^2=(σ*(conj (rE ζ)/dn (nC t i) ζ))^2:=by
   have e:aN (cM (nC t i) o) ζ=(-(σ*S0 t)*conj ζ+S0 t*TT t)/dn (nC t i) ζ:=by
    simp only[aN,cM,dn,e0,e1,e2]
    congr 1<;>apply vo<;>simp
   rw[ia hτ,vQ,wi,←map_pow,ia hζ,e,wi,hσ2]
   field_simp
   rw[d0];simp only[map_sub,map_one,map_pow]
   linear_combination (S0 t^2-S0 t^2*conj ζ^2)*hσ2+(1-conj ζ^2)*sO
  refine(yy.1 sq).resolve_right fun h=>?_
  have h5:rE (aN (cM (nC t i) o) ζ)*(S0 t*(1-σ*TT t*conj ζ))=-conj (rE ζ):=by
   rw[h,show(S0 t*(1-σ*TT t*conj ζ):ℂ)=σ*dn (nC t i) ζ by rw[d0];linear_combination (-(S0 t:ℂ))*hσ2]
   linear_combination (-(σ:ℂ)^2)*vx (conj (rE ζ)) hd-conj (rE ζ)*hσ2
  have h6:=vr re h5
  have z1:=ga hτ
  have z2:=abs_lt.1 (lw hτ)
  generalize rE (aN (cM (nC t i) o) ζ)=z at *
  have B:∀x,-‖ζ‖≤x∧x≤‖ζ‖→-(1/5)≤σ*TT t*x∧σ*TT t*x≤1/5:=by
   rintro x ⟨u,v⟩
   rcases hσ with h | h<;>subst h<;>constructor<;>nlinarith
  have b1:=B _ ha
  have b2:=B _ ha'
  simp at h6
  have:0<z.re*(1-σ*TT t*ζ.re)-z.im*(σ*TT t*ζ.im):=by
   linarith[mul_nonneg (sub_nonneg.2 z2.2.le) (sub_nonneg.2 b2.1),mul_nonneg (sub_nonneg.2 z2.1.le) (sub_nonneg.2 b2.2),
    mul_nonneg z1.le (sub_nonneg.2 b1.2)]
  nlinarith[mul_pos (show 0<S0 t by linarith) this]
 exact⟨by simpa using key 1 0 1 (.inl rfl) (by simp[n0]) (by simp[n0]) (by simp[n0]),
  by simpa using key (-1) 4 (-1) (.inr rfl) (by simp[n4]) (by simp[n4]) (by simp[n4])⟩
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
lemma lL:7/5≤sqrt 2∧sqrt 2≤3/2:=
 ⟨Real.le_sqrt_of_sq_le (by norm_num),Real.sqrt_le_iff.2 (by norm_num)⟩
lemma fS {L y:ℝ} (hy:0<y) (h:3/20*y≤ L):1/10≤ L/(sqrt 2*y):=by
 rw[wx (by positivity)];nlinarith[lL.2]
lemma jg {L y:ℝ} (hy:0<y) (h:L/(sqrt 2*y)<1/10):L<3/20*y:=
 vY.1 fun hc=>h.not_ge (fS hy hc)
lemma dg (a b:Fin 3→ℝ):lz a b=lz b a:=by unfold lz;ring
section
variable {t:ℝ} (h0:0<t) (h1:t≤1/10)
include h0 h1
lemma dz {ζ:ℂ} (hζ:normSq ζ<1):
   (lC t 0 ζ≤1/20→1/10≤lC t 2 ζ∧1/10≤lC t 3 ζ) ∧
   (lC t 4 ζ≤1/20→1/10≤lC t 2 ζ∧1/10≤lC t 1 ζ) ∧
   (lC t 1 ζ<1/10→1/10≤lC t 3 ζ):=by
 obtain⟨hT,hT5,hb,hb1,hb2,hs,hs2,_⟩:=dh h0 h1
 obtain⟨x,y,hy,-,-,e0,e1,e2,e3,e4⟩:=qf h0 h1 hζ
 refine⟨fun h=>?_,fun h=>?_,fun h=>?_⟩
 · have:=nT (by linarith) (by linarith) hs hy e0 h
   rw[e2,e3];exact⟨fS hy this.1,fS hy this.2⟩
 · have:=nT (x:=-x) (ε:=1-aB t) (l:=lC t 4 ζ) (by linarith) (by linarith) hs hy (by rw[e4];ring) h
   rw[e2,e1]
   exact⟨fS hy (by linarith[this.1,wC x]),fS hy (by linarith[this.2,wC x])⟩
 · rw[e1]at h;rw[e3]
   exact fS hy (by nlinarith[jg hy h,vn x,vn (y-1/10)])
lemma pR (i:Fin 5) (o:ℂ) {ζ:ℂ} (hζ:normSq ζ<1) (hw: |lC t i ζ| ≤1/20):
  let l:=fun j=>lC t j ζ
  let l':=fun j=>lC t j (aN (cM (nC t i) o) ζ)
  ![1/10≤l 2∧1/10≤l 3∧1/10≤l' 2∧1/10≤l' 3∧l' 0=-l 0∧l' 1=l 1,
   1/10≤l 3∧1/10≤l' 3∧l' 0=l 0∧l' 1=-l 1∧l' 2=l 2,
   l' 1=l 1∧l' 2=-l 2∧l' 3=l 3,
   1/10≤l 1∧1/10≤l' 1∧l' 2=l 2∧l' 3=-l 3,
   1/10≤l 2∧1/10≤l 1∧1/10≤l' 2∧1/10≤l' 1∧l' 3=l 3] i:=by
 intro l l'
 obtain⟨o1,o2,o3,o4⟩:=ee h0 h1
 have U:=bk h0 h1 i
 have L:∀j,l' j=l j-2*lz (nC t i) (nC t j)*l i:=fun j=>ta h0 h1 i j o hζ
 have F:(l 0≤1/20→1/10≤l 2∧1/10≤l 3)∧(l 4≤1/20→1/10≤l 2∧1/10≤l 1) ∧
  (l 1<1/10→1/10≤l 3):=dz h0 h1 hζ
 have F':(l' 0≤1/20→1/10≤l' 2∧1/10≤l' 3)∧(l' 4≤1/20→1/10≤l' 2∧1/10≤l' 1) ∧
  (l' 1<1/10→1/10≤l' 3):=dz h0 h1 (l8 h0 h1 i o hζ).2
 have hw: |l i| ≤1/20:=hw
 clear_value l l'
 have hw:=abs_le.1 hw
 have L0:=L 0
 have L1:=L 1
 have L2:=L 2
 have L3:=L 3
 have L4:=L 4
 clear L
 fin_cases i<;>simp only[wZ,xa,Fin.reduceFinMk,Matrix.cons_val,dg (nC t 1) (nC t 0),
  dg (nC t 2) (nC t 1),dg (nC t 3) (nC t 2),dg (nC t 4) (nC t 3),o1,o2,o3,o4]at*<;>
  simp only[U]at *<;>grind
lemma tz (i:Fin 5) {ζ:ℂ} (hζ:normSq ζ<1) (hw: |lC t i ζ| ≤1/20):
   bX t (aN (cM (nC t i) (![1,I,1,I,-1] i)) ζ) =
    ![-1,1,-1,-1,-1] i*![1,I,1,I,-1] i*conj (bX t ζ)/dn (nC t i) ζ:=by
 have s:=pR h0 h1 i (![1,I,1,I,-1] i) hζ hw
 have d:=kC h0 h1 i hζ
 obtain⟨u,v⟩:=abs_le'.1 hw
 obtain⟨v1,v2,v3,v4,v5,v6,v7,v8⟩:=q6 h0 h1
 have r:=ua h0 h1 ζ hζ
 fin_cases i<;>simp only[wZ,xa,Fin.reduceFinMk,Matrix.cons_val]at *
 · obtain⟨a,b,c,e,f,g⟩:=s
   simp only[bX,aM a,aM b,aM c,aM e,f,g,v2 _ d,r.1]
   simp;ring
 · obtain⟨a,b,c,e,f⟩:=s
   simp only[bX,aM a,aM b,bh u,c,e,f,bh v,v1 _ d,v3 _ d]
   simp;ring
 · obtain⟨a,b,c⟩:=s
   simp only[bX,a,b,c,bh u,bh v,v4 _ d,v5 _ d]
   simp;ring
 · obtain⟨a,b,c,e⟩:=s
   simp only[bX,aM a,aM b,c,e,bh u,bh v,v6 _ d,v7 _ d]
   simp;ring
 · obtain⟨a,b,c,e,f⟩:=s
   simp only[bX,aM a,aM b,aM c,aM e,f,v8 _ d,r.2]
   simp;ring
end
lemma o8 {t:ℝ} {ζ:ℂ} (f1:1/10≤lC t 1 ζ) (f2:1/10≤lC t 2 ζ) (f3:1/10≤lC t 3 ζ):
  bX t ζ=I*rE ζ:=by
 simp[bX,aM f1,aM f2,aM f3]
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
def Pf (z:ℂ):ℝ:=z.re+z.im
lemma qO (z w:ℂ):Pf (z+w)=Pf z+Pf w:=by simp[Pf];ring
lemma qP (k:ℝ) (z:ℂ):Pf (k*z)=k*Pf z:=by simp[Pf];ring
section
variable {t:ℝ} (h0:0<t) (h1:t≤1/10)
include h0 h1
lemma eC {ζ:ℂ} (hζ:normSq ζ<1) (hQ:∀i,0≤lC t i ζ)
   (h:lC t 1 ζ<1/10∨lC t 2 ζ<1/10∨lC t 3 ζ<1/10):∃x y X Y:ℝ,0<y∧y<1 ∧
   -(11/10)≤x∧x≤11/10∧1+I*ζ≠0∧ay t*(ζ+I)=(1+I*ζ)*⟨x,y⟩ ∧
   0≤x^2+y^2-2*x+1/2∧0≤x^2+y^2-1/2∧0≤x^2+y^2+2*x+1/2 ∧
   (lC t 1 ζ<1/10→x^2+y^2-2*x+1/2<3/20*y) ∧
   (lC t 2 ζ<1/10→x^2+y^2-1/2<3/20*y) ∧
   (lC t 3 ζ<1/10→x^2+y^2+2*x+1/2<3/20*y)∧ay t*X=x∧ay t*Y=y ∧
   ζ+I=(1+I*ζ)*⟨X,Y⟩∧-(1/2)≤X∧X≤1/2∧0<Y∧0<ay t:=by
 obtain⟨hT,hT5,hb,hb1,hb2,hs,hs2,_⟩:=dh h0 h1
 obtain⟨x,y,hy,hz,hw,e0,e1,e2,e3,e4⟩:=qf h0 h1 hζ
 have hr0:0<sqrt 2*y:=by positivity
 have hs0:0<S0 t:=by linarith
 have N:∀{P R:ℝ},0<R→0≤P/R→0≤P:=fun hR h=>by simpa using(wx hR).1 h
 have l1:=jg (L:=x^2+y^2-2*x+1/2) hy
 have l2:=jg (L:=x^2+y^2-1/2) hy
 have l3:=jg (L:=x^2+y^2+2*x+1/2) hy
 have q0:=hQ 0
 have q1:=hQ 1
 have q2:=hQ 2
 have q3:=hQ 3
 have q4:=hQ 4
 rw[e0]at q0
 rw[e1]at q1
 rw[e2]at q2
 rw[e3]at q3
 rw[e4]at q4
 rw[←e1]at l1
 rw[←e2]at l2
 rw[←e3]at l3
 obtain⟨hy1,hx1,hx2⟩:=ul (by linarith) (by linarith) hy
   (vz (N hy q0) hs0) (vz (N hy q4) hs0)
   (h.imp l1 (Or.imp l2 l3))
 have hk:9≤ay t:=by unfold ay;rw[wx hT];linarith
 have hk0:0<ay t:=by linarith
 have hk':ay t≠0:=hk0.ne'
 refine⟨x,y,x/ay t,y/ay t,hy,hy1,hx1,hx2,hz,hw,N hr0 (q1),N hr0 (q2),
   N hr0 (q3),l1,l2,l3,by field_simp,by field_simp,?_,?_,?_,by positivity,hk0⟩
 · apply wY (ofReal_ne_zero.2 hk')
   rw[hw,show(⟨x,y⟩:ℂ)=ay t*⟨x/ay t,y/ay t⟩by apply vo<;>simp<;>field_simp];ring
 · rw[wx hk0];linarith
 · rw[wr hk0];linarith
lemma o6 {ζ:ℂ} (hζ:normSq ζ<1) (hQ:∀i,0≤lC t i ζ)
   (h:lC t 1 ζ<1/10∨lC t 2 ζ<1/10∨lC t 3 ζ<1/10):
   0<Pf (I*(rE ζ/(1+I*ζ)))∧0<Pf (V1 t ζ/(1+I*ζ)) ∧
   (lC t 1 ζ<1/10→0<Pf (I*(V1 t ζ/(1+I*ζ)))) ∧
   0<Pf (fr t ζ/(1+I*ζ))∧0<Pf (fs t ζ/(1+I*ζ))∧0<Pf (V3 t ζ/(1+I*ζ)):=by
 obtain⟨x,y,X,Y,hy,hy1,hx1,hx2,hz,hw,-,g2,-,l1,-,-,-,-,hW,hX1,hX2,hY0,-⟩:=eC h0 h1 hζ hQ h
 obtain⟨c0,c1,c2,c3,c4,-⟩:=nd h0 h1
 obtain⟨r1,r2⟩:=lL
 have h22:sqrt 2*sqrt 2=2:=xN (by norm_num)
 have hcy:7/10-1/100≤bp t:=by
   by_contra h;push Not at h
   nlinarith[vD c0.le h.le 2,vD c3 c4 2]
 have hY:9/10≤sqrt 2*bp t:=by nlinarith[ws r1 hcy (by norm_num) (by linarith)]
 have hk0:0≤sqrt 2*bx t:=by positivity
 have hk1:sqrt 2*bx t≤1/20:=by nlinarith[ws r2 c4 c3 (by norm_num)]
 have hc:1≤cJ t:=by linarith
 have hq:∀a p,Vs t a p ζ/(1+I*ζ)=a*((⟨x,y⟩:ℂ)-conj p):=by
   intro a p;rw[wy hz,Vs,hw];ring
 simp only[V1,fr,fs,V3,hq]
 refine⟨?_,?_,fun hl=>?_,?_,?_,?_⟩
 · have e1:rE ζ/(1+I*ζ)=(1/2:ℝ)*(rE ζ*(1-I*(⟨X,Y⟩:ℂ))):=by
    rw[wy hz];push_cast
    linear_combination (-(rE ζ)/2)*(I*hW-I_sq)
   have e2:2*(rE ζ/(1+I*ζ))^2=1-(⟨X,Y⟩:ℂ)^2:=by
    rw[wi,ia hζ,mul_div_assoc',wy (xf 2 hz)]
    linear_combination (-(ζ+I+(1+I*ζ)*(⟨X,Y⟩:ℂ)))*hW+(1-ζ^2)*I_sq
   have hr:=ga hζ
   have hi:=abs_lt.1 (lw hζ)
   have e3:0<(rE ζ/(1+I*ζ)).re:=by
    rw[e1,re_ofReal_mul]
    simp
    nlinarith[mul_pos hr hY0,mul_nonneg (sub_nonneg.2 hi.1.le) (show 0≤X+1/2 by linarith),
     mul_nonneg (sub_nonneg.2 hi.2.le) (show 0≤1/2-X by linarith),
     mul_nonneg (sub_nonneg.2 hi.1.le) (show 0≤1/2-X by linarith),
     mul_nonneg (sub_nonneg.2 hi.2.le) (show 0≤X+1/2 by linarith)]
   have e4:=vr re e2
   simp only[Pf]
   generalize rE ζ/(1+I*ζ)=e at *
   simp[vX]at e4 ⊢
   by_contra hc;push Not at hc
   nlinarith
 · have:=mq hY hk0 hk1 hc hcy hy hx2
   simp[Pf];linarith
 · have:=qN hY hk0 hc (by linarith) hcy hy hy1 hx2 (l1 hl) g2
   simp[Pf];linarith
 · simp[Pf];nlinarith[mul_pos (show 0<sqrt 2 by positivity) hy]
 · simp[Pf];nlinarith[mul_nonneg (show 0≤sqrt 2-1 by linarith) (show 0≤x+11/10 by linarith),
    mul_pos (show 0<sqrt 2 by positivity) hy]
 · have:=mq (x:=-x) hY hk0 hk1 hc hcy hy (by linarith)
   simp[Pf];linarith
omit h0 h1 in
lemma mT {B1 C1 B2 C2 l0 l1 p0 p1 q1 p2 p3:ℝ} (b1:0≤B1) (c1:0≤C1) (b2:0≤B2) (c2:0≤C2)
  (e1:B1+C1=1) (e2:B2+C2=1) (hl0:0≤l0) (hl1:0≤l1) (h0:0<p0) (h1:0<p1) (h1':0<q1)
  (h2:0<p2) (h3:0<p3) (h:C1*C2*p0+B1*C2*(l0*p1+l1*q1)+B2*p2+B2*C1*p3=0):
  l0=0∧l1=0:=by
 have t0:0≤C1*C2*p0:=by positivity
 have t1:0≤B1*C2*(l0*p1+l1*q1):=by positivity
 have t2:0≤B2*p2:=by positivity
 have t3:0≤B2*C1*p3:=by positivity
 obtain rfl:B2=0:=(vE.1 (by linarith:B2*p2=0)).resolve_right h2.ne'
 obtain rfl:C2=1:=by linarith
 obtain rfl:C1=0:=(vE.1 (by linarith:C1*p0=0)).resolve_right h0.ne'
 obtain rfl:B1=1:=by linarith
 have:=mul_nonneg hl0 h1.le
 have:=mul_nonneg hl1 h1'.le
 exact⟨(vE.1 (by linarith:l0*p1=0)).resolve_right h1.ne',
  (vE.1 (by linarith:l1*q1=0)).resolve_right h1'.ne'⟩
lemma tB {ζ:ℂ} (hζ:normSq ζ<1) (hQ:∀i,0≤lC t i ζ):
   bX t ζ=0↔lC t 0 ζ=0∧lC t 1 ζ=0:=by
 have hf:=(dz h0 h1 hζ).2.2
 constructor
 swap
 · rintro⟨a0,a1⟩
   simp[bX,aM (hf (by rw[a1];norm_num)),aM ((dz h0 h1 hζ).1 (by rw[a0];norm_num)).1,a0,a1,bh (show(0:ℝ)≤1/20 by norm_num)]
 intro hn
 by_cases hh:lC t 1 ζ<1/10∨lC t 2 ζ<1/10∨lC t 3 ζ<1/10
 swap
 · push Not at hh
   have:=ga hζ
   rw[o8 hh.1 hh.2.1 hh.2.2]at hn
   simp_all
 obtain⟨p0,p1,p1',p2,p3,p4⟩:=o6 h0 h1 hζ hQ hh
 have b:=fun i=>km (lC t i ζ)
 have c:=fun i=>sub_nonneg.2 (iK (lC t i ζ))
 have hS:(1-bb (lC t 1 ζ))*(1-bb (lC t 2 ζ))*(1-bb (lC t 3 ζ))*Pf (I*(rE ζ/(1+I*ζ)))
    + bb (lC t 1 ζ)*(1-bb (lC t 2 ζ))*(lC t 0 ζ*Pf (V1 t ζ/(1+I*ζ))
     + lC t 1 ζ*Pf (I*(V1 t ζ/(1+I*ζ))))
    + bb (lC t 2 ζ)*(1-bb (lC t 3 ζ))*Pf (fr t ζ/(1+I*ζ))
    + bb (lC t 2 ζ)*(1-bb (lC t 1 ζ))*Pf (fs t ζ/(1+I*ζ))
    + bb (lC t 3 ζ)*(1-bb (lC t 2 ζ))*Pf (V3 t ζ/(1+I*ζ))=0:=by
   have:Pf (bX t ζ/(1+I*ζ))=0:=by rw[hn];simp[Pf]
   rw[←this]
   simp only[←qP,←qO]
   congr 1
   unfold bX;push_cast;ring
 by_cases hl:lC t 1 ζ<1/10
 · rw[aM (hf hl)]at hS
   exact mT (b 1) (c 1) (b 2) (c 2) (by ring) (by ring) (hQ 0) (hQ 1) p0 p1 (p1' hl) p2 p3 (by linear_combination hS)
 · rw[aM (vH.1 hl)]at hS
   exact absurd (mT (l0:=1) (l1:=0) (b 3) (c 3) (b 2) (c 2) (by ring) (by ring) one_pos.le xj p0 p4 one_pos p3 p2
    (by linear_combination hS)).1 wl
end
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
lemma fz (n:Fin 3→ℝ) (ζ:ℂ):lz n (aa ζ) =
  (1-normSq ζ)⁻¹*(2*n 0*ζ.re+2*n 1*ζ.im-n 2*(1+normSq ζ)):=by
 simp only[lz,aa,Matrix.cons_val];ring
lemma num_zero {n:Fin 3→ℝ} {ζ:ℂ} (hζ:normSq ζ<1) (h:lz n (aa ζ)=0):
  2*n 0*ζ.re+2*n 1*ζ.im-n 2*(1+normSq ζ)=0:=by
 rw[fz]at h
 exact(vE.1 h).resolve_left (inv_ne_zero (sub_pos.2 hζ).ne')
lemma jk (n:Fin 3→ℝ):ContDiffOn ℝ ∞ (fun w=>lz n (aa w)) {ζ | normSq ζ<1}:=by
 have dE:ContDiff ℝ ∞ (fun ζ:ℂ=>ζ.re):=reCLM.contDiff
 have dP:ContDiff ℝ ∞ (fun ζ:ℂ=>ζ.im):=imCLM.contDiff
 have n_s:ContDiff ℝ ∞ (fun ζ:ℂ=>normSq ζ):=by
  simp only[normSq_apply];exact(dE.mul dE).add (dP.mul dP)
 simp only[fz]
 exact((wI.sub n_s).contDiffOn.inv fun ζ hζ h=>by have:normSq ζ<1:=hζ;linarith).mul
  ((
   (wI.mul dE).add (wI.mul dP)).sub
   (wI.mul (wI.add n_s))).contDiffOn
lemma ef {n:Fin 3→ℝ} {ζ:ℂ} (hζ:normSq ζ<1) (h:lz n (aa ζ)=0):
  ∀ᶠ z in nhds ζ,normSq z<1∧lz n (aa z)<1/20:=by
 have o:=(vL continuous_normSq vt).mem_nhds hζ
 exact Filter.Eventually.and o (((jk n).continuousOn.continuousAt o).eventually_lt_const (by simp[h]))
lemma tA (t:ℝ):ContDiffOn ℝ ∞ (bX t) {ζ | normSq ζ<1}:=by
 have hl:∀i,ContDiffOn ℝ ∞ (fun ζ=>(lC t i ζ:ℂ)) {ζ | normSq ζ<1}:=fun i=>
  ofRealCLM.contDiff.comp_contDiffOn (jk (nC t i))
 have hb:∀i,ContDiffOn ℝ ∞ (fun ζ=>(bb (lC t i ζ):ℂ)) {ζ | normSq ζ<1}:=fun i=>
  ofRealCLM.contDiff.comp_contDiffOn (gK.comp_contDiffOn (jk (nC t i)))
 have hb':=fun i=>(vu (c:=(1:ℂ))).sub (hb i)
 have hV:∀a p,ContDiffOn ℝ ∞ (Vs t a p) {ζ | normSq ζ<1}:=fun a p=>by unfold Vs;fun_prop
 have hE:ContDiffOn ℝ ∞ rE {ζ | normSq ζ<1}:=fun ζ hζ=>by
  have h:ContDiffAt ℂ ∞ (fun ζ:ℂ=>1-ζ^2) ζ:=by fun_prop
  exact(((contDiffAt_log (Or.inl (g7 hζ))).comp ζ h).div_const 2).cexp.restrict_scalars ℝ |>.contDiffWithinAt
 unfold bX V1 fr fs V3
 exact(((((((hb' 1).mul (hb' 2)).mul (hb' 3)).mul (vu.mul hE)).add
  (((hb 1).mul (hb' 2)).mul (((hl 0).add (vu.mul (hl 1))).mul (hV _ _)))).add
  (((hb 2).mul (hb' 3)).mul (hV _ _))).add (((hb 2).mul (hb' 1)).mul (hV _ _))).add
  (((hb 3).mul (hb' 2)).mul (hV _ _))
lemma nt (L:ℂ →L[ℝ] ℂ):LinearMap.det L.toLinearMap=(L 1).re*(L I).im-(L I).re*(L 1).im:=by
 rw[←LinearMap.det_toMatrix basisOneI,w7]
 simp[yD,coe_basisOneI,coe_basisOneI_repr]
lemma jn {A:Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {g f:ℂ→ A} {f':ℂ →L[ℝ] A} {z:ℂ}
  (hg:DifferentiableAt ℝ g z) (hf:HasFDerivAt f f' z) (h:f z=0):
  HasFDerivAt (fun x=>g x*f x) (g z•f') z:=by
 exact(hg.hasFDerivAt.mul hf).congr_fderiv (ContinuousLinearMap.ext fun x=>by simp[h])
lemma jj {n:Fin 3→ℝ} {ζ:ℂ} (hζ:normSq ζ<1) (h:lz n (aa ζ)=0):
  HasFDerivAt (fun w=>(lz n (aa w):ℂ)) (ofRealCLM.comp ((1-normSq ζ)⁻¹ •
   ((2*(n 0-n 2*ζ.re))•reCLM+(2*(n 1-n 2*ζ.im))•imCLM))) ζ:=by
 refine wG (f:=fun w=>lz n (aa w)) ζ ofRealCLM.hasFDerivAt ?_
 have hz:=num_zero hζ h
 have hre:HasFDerivAt (fun ζ:ℂ=>ζ.re) reCLM ζ:=reCLM.hasFDerivAt
 have him:HasFDerivAt (fun ζ:ℂ=>ζ.im) imCLM ζ:=imCLM.hasFDerivAt
 have hn:HasFDerivAt (fun ζ:ℂ=>normSq ζ) (ζ.re•reCLM+ζ.re•reCLM+(ζ.im•imCLM+ζ.im•imCLM)) ζ:=by
  simp only[normSq_apply];exact(hre.mul hre).add (him.mul him)
 have hg:DifferentiableAt ℝ (fun ζ:ℂ=>(1-normSq ζ)⁻¹) ζ:=
  (hn.differentiableAt.const_sub 1).inv (sub_pos.2 hζ).ne'
 have hf:=((hre.const_mul (2*n 0)).add (him.const_mul (2*n 1))).sub ((hn.const_add 1).const_mul (n 2))
 simp only[fz]
 refine(jn (f:=fun ζ:ℂ=>2*n 0*ζ.re+2*n 1*ζ.im-n 2*(1+normSq ζ)) hg hf hz).congr_fderiv ?_
 refine ContinuousLinearMap.ext fun h=>?_
 simp;ring
lemma cross {n m:Fin 3→ℝ} {ζ:ℂ} (hζ:normSq ζ<1) (h:lz n (aa ζ)=0) (h':lz m (aa ζ)=0):
  ((
   n 0-n 2*ζ.re)*(m 1-m 2*ζ.im)-(n 1-n 2*ζ.im)*(m 0-m 2*ζ.re))*(1+normSq ζ) =
   (n 1*m 0-n 0*m 1)*(normSq ζ-1):=by
 have a:=num_zero hζ h
 have b:=num_zero hζ h'
 rw[normSq_apply]at *
 linear_combination (ζ.re*m 1-ζ.im*m 0)*a+(ζ.im*n 0-ζ.re*n 1)*b
lemma ty {t:ℝ} (h0:0<t) (h1:t≤1/10) {ζ:ℂ} (hζ:normSq ζ<1) (hQ:∀i,0≤lC t i ζ)
  (a0:lC t 0 ζ=0) (a1:lC t 1 ζ=0):LinearMap.det (fderiv ℝ (bX t) ζ).toLinearMap<0:=by
 have ev:bX t =ᶠ[nhds ζ] fun ζ=>V1 t ζ*(lz (nC t 0) (aa ζ)+I*lz (nC t 1) (aa ζ)):=by
  filter_upwards [ef hζ a0,ef hζ a1]with z ⟨gz,g0⟩ ⟨_,g1⟩
  have q3:=(dz h0 h1 gz).2.2 (by unfold lC;linarith)
  have q2:=((dz h0 h1 gz).1 g0.le).1
  simp only[bX,aM q3,aM q2,bh (show lC t 1 z≤1/20 from g1.le)]
  simp[lC];ring
 have dV:DifferentiableAt ℝ (V1 t) ζ:=by unfold V1 Vs;fun_prop
 have hm:HasFDerivAt (fun ζ=>V1 t ζ*(lz (nC t 0) (aa ζ)+I*lz (nC t 1) (aa ζ))) _ ζ:=jn dV ((jj hζ a0).add ((jj hζ a1).const_mul I))
  (by simp[show lz _ _=0 from a0,show lz _ _=0 from a1])
 have hV0:0<normSq (V1 t ζ):=normSq_pos.2 fun h=>by
  have:=(o6 h0 h1 hζ hQ (Or.inl (by rw[a1];norm_num))).2.1
  simp[h,Pf]at this
 have hs:=cross hζ a0 a1
 obtain⟨n0,n1,-⟩:=dX h0 h1
 obtain⟨hT,-,-,hb,-,hS,-⟩:=dh h0 h1
 have hD:0<nC t 0 1*nC t 1 0-nC t 0 0*nC t 1 1:=by
  have:0<S0 t:=by linarith
  have:0<aB t:=by linarith
  rw[n0,n1];simp;positivity
 have hE:=neg_of_mul_neg_left (hs.trans_lt (vF hD (by linarith)))
  (add_nonneg one_pos.le (normSq_nonneg ζ))
 have hg:0<((1-normSq ζ)⁻¹)^2:=xZ (inv_pos.2 (by linarith)) 2
 rw[ev.fderiv_eq,HasFDerivAt.fderiv hm,nt]
 refine lt_of_eq_of_lt ?_ (vF (mul_pos hV0 (mul_pos four_pos hg)) hE)
 rw[normSq_apply (V1 t ζ)]
 generalize(1-normSq ζ)⁻¹=g
 generalize V1 t ζ=V
 simp
 ring
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
lemma qj {z:C₂} (hz:z∈complexBall):normSq (z 0)<1:=by
 linarith[(mem_ball_iff z).1 hz,normSq_nonneg (z 1)]
lemma ng {z:C₂} (hz:z∈complexBall):
  aq (nx z) (ah z)^2*(1-z 0^2)=((1+ah z^2:ℝ):ℂ):=by
 have k:=li hz
 have hc:aq (nx z) (ah z)^2-aS (nx z) (ah z)^2=((1+ah z^2:ℝ):ℂ):=by
  have:=wN (nx z)
  apply vo<;>simp[aq,aS,vX]
  · nlinarith
  · ring
 rw[←hc,k];ring
lemma t9 {z:C₂} (hz:z∈complexBall):
  rE (z 0)*aq (nx z) (ah z)=(sqrt (1+ah z^2):ℂ):=by
 have hζ:=qj hz
 have sI:0<(aq (nx z) (ah z)).re:=xy _
 have hr:=ga hζ
 have hR:0<sqrt (1+ah z^2):=vG.2 (by positivity)
 have h2:(rE (z 0)*aq (nx z) (ah z))^2=(sqrt (1+ah z^2):ℂ)^2:=by
  rw[←ofReal_pow,vI (by positivity),←ng hz,vQ,ia hζ];ring
 refine(yy.1 h2).resolve_right fun h=>?_
 generalize aq (nx z) (ah z)=c at *
 generalize sqrt (1+ah z^2)=R at *
 have h3:=vr re h
 have h4:=vr im h
 simp at h3 h4
 have:(rE (z 0)).re*(c.re^2+c.im^2)=-(R*c.re):=by linear_combination c.re*h3+c.im*h4
 nlinarith[mul_pos hR sI,mul_pos hr (show 0<c.re^2+c.im^2 by positivity)]
lemma oW {a:ℝ} (a0:0≤a) (a1:a<1):∃t1:ℝ,0<t1∧t1≤1/10∧∀t,0<t→t≤t1 →
   ∀z∈complexBall,-a≤ah z→0≤lC t 0 (z 0)→0≤lC t 4 (z 0) →
    1/10≤lC t 1 (z 0)∧1/10≤lC t 2 (z 0)∧1/10≤lC t 3 (z 0):=by
 obtain⟨c,hc⟩:∃c:ℝ,c=((1-a^2)/(1+a^2))^2/2:=⟨_,rfl⟩
 have ou:0<(1-a^2)/(1+a^2):=yj (by nlinarith) (by positivity)
 have ow:(1-a^2)/(1+a^2)≤1:=by rw[zd (by positivity)];nlinarith
 have hc0:0<c:=by rw[hc];positivity
 have hc1:c≤1/2:=by rw[hc];nlinarith
 refine⟨c/10,by positivity,by linarith,fun t h0 ht z hz hα w0 w4=>?_⟩
 have h1:t≤1/10:=by linarith
 obtain⟨n0,n1,n2,n3,n4⟩:=dX h0 h1
 obtain⟨hT,hT5,hb,hb1,hb2,hs,hs2,_⟩:=dh h0 h1
 have hTc:TT t≤c/5:=by
   unfold TT;rw[wr (by positivity)];nlinarith[mul_pos hc0 (xZ h0 2)]
 have hζ:=qj hz
 have hB:=rf (b:=(z 0).im) (n:=normSq (z 0)) (H:=‖1-z 0^2‖) (α:=ah z) a0 a1 hζ
   (by rw[normSq_apply];nlinarith[wg (z 0).re]) (norm_nonneg _)
   (by rw[←normSq_eq_norm_sq,normSq_apply,normSq_apply];simp[vX];ring) rfl hα
 rw[←hc]at hB
 have hD:0<1-normSq (z 0):=by linarith
 have hn:=normSq_nonneg (z 0)
 have hu:TT t*(aB t/TT t)=aB t:=by field_simp
 have hv:TT t*(1/TT t)=1:=by field_simp
 have hs0:0<S0 t:=by linarith
 rw[lC,fz]at w0 w4
 have w0:=vz w0 (inv_pos.2 hD)
 have w4:=vz w4 (inv_pos.2 hD)
 rw[n0]at w0
 rw[n4]at w4
 simp only[Matrix.cons_val]at w0 w4
 have st:=ti (x:=(z 0).re) hc0 hc1 hT hTc hb hb1 hb2 hn
   (sub_nonneg.1 (vz (by linear_combination w0) hs0))
   (sub_nonneg.1 (vz (by linear_combination w4) hs0)) hB
 have fin:∀i E,c/2≤E→TT t*(2*nC t i 0*(z 0).re+2*nC t i 1*(z 0).im
    - nC t i 2*(1+normSq (z 0)))=sqrt 2*E→1/10≤lC t i (z 0):=by
   intro i E hE e
   rw[lC,fz,←div_eq_inv_mul,wx hD]
   refine xk ?_ hT
   rw[e]
   nlinarith[ws lL.1 hE (by positivity) (by positivity),mul_nonneg hT.le hn]
 refine⟨fin _ _ st.1 ?_,fin _ _ st.2.1 ?_,fin _ _ st.2.2 ?_⟩<;>simp only[n1,n2,n3,Matrix.cons_val]
 · linear_combination 2*sqrt 2*(z 0).im*hu+sqrt 2*(1+normSq (z 0))*hv
 · linear_combination 2*sqrt 2*(z 0).im*hv+sqrt 2*(1+normSq (z 0))*hu
 · linear_combination 2*sqrt 2*(z 0).im*hu+sqrt 2*(1+normSq (z 0))*hv
lemma r8 {a:ℝ} (a0:0≤a) (a1:a<1):∃t1:ℝ,0<t1∧∀t,0<t→t≤t1→∃ν:ℂ→ℂ,
   ContDiffOn ℝ ∞ ν {ζ | normSq ζ<1} ∧
   (∀(
     i:Fin 5) (ζ:ℂ),normSq ζ<1→ |lz (nC t i) (aa ζ)| ≤1/20 →
    ν (aN (cM (nC t i) (![1,I,1,I,-1] i)) ζ) =
     ![-1,1,-1,-1,-1] i*![1,I,1,I,-1] i*conj (ν ζ) /
      ((nC t i 2:ℂ)*conj ζ-conj (⟨nC t i 0,nC t i 1⟩:ℂ))) ∧
   (∀z∈complexBall,-a≤ah z→0≤lz (nC t 0) (aa (z 0))→0≤lz (nC t 4) (aa (z 0)) →
    ν (z 0)=(sqrt (1+ah z^2):ℂ)*(I/aq (nx z) (ah z))) ∧
   (∀ζ:ℂ,normSq ζ<1→(∀i,0≤lz (nC t i) (aa ζ)) →
    (ν ζ=0↔lz (nC t 0) (aa ζ)=0∧lz (nC t 1) (aa ζ)=0) ∧
    (ν ζ=0→ LinearMap.det (fderiv ℝ ν ζ).toLinearMap<0)):=by
 obtain⟨t1,h2,h3,h4⟩:=oW a0 a1
 refine⟨t1,h2,fun t h0 ht=>?_⟩
 have h1:=ht.trans h3
 refine⟨bX t,tA t,fun i ζ=>tz h0 h1 i,fun z hz hα w0 w4=>?_,fun ζ hζ hQ=>?_⟩
 · obtain⟨f1,f2,f3⟩:=h4 t h0 ht z hz hα w0 w4
   rw[o8 f1 f2 f3,←t9 hz]
   have:=bY (nx z) (ah z)
   field_simp
 · have:=tB h0 h1 hζ hQ
   exact⟨this,fun h=>ty h0 h1 hζ hQ (this.1 h).1 (this.1 h).2⟩
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
def Qn (n:Fin 3→ℝ) (ζ:ℂ):ℂ:=⟨n 0,n 1⟩-2*n 2*ζ+conj ⟨n 0,n 1⟩*ζ^2
lemma mv {n:Fin 3→ℝ} (hn:lz n n=1) (m:Fin 3→ℝ) (o:ℂ) {ζ:ℂ} (hd:dn n ζ≠0):
  Qn m (aN (cM n o) ζ)=-(conj (Qn m ζ)-2*lz n m*conj (Qn n ζ))/dn n ζ^2:=by
 have e3:aN (cM n o) ζ*dn n ζ=⟨n 0,n 1⟩*conj ζ-n 2:=by
  rw[←vx (_-_) hd];simp[aN,cM,dn,sub_eq_add_neg]
 have r1:(⟨n 0,n 1⟩:ℂ)*conj ⟨n 0,n 1⟩-(n 2:ℂ)^2-1=0:=by
  have:n 0*n 0+n 1*n 1-n 2*n 2=1:=hn
  apply vo<;>simp[vX]<;>linarith
 have r2:2*(lz n m:ℂ)=conj ⟨n 0,n 1⟩*⟨m 0,m 1⟩+⟨n 0,n 1⟩*conj ⟨m 0,m 1⟩-2*n 2*m 2:=by
  apply vo<;>simp[lz]<;>ring
 rw[r2,wU (xf 2 hd),show Qn m (aN (cM n o) ζ)*dn n ζ^2=⟨m 0,m 1⟩*dn n ζ^2
  - 2*m 2*(aN (cM n o) ζ*dn n ζ)*dn n ζ+conj ⟨m 0,m 1⟩*(aN (cM n o) ζ*dn n ζ)^2 by
   unfold Qn;ring,e3]
 simp only[Qn,dn,map_add,map_sub,map_mul,map_pow,conj_conj,conj_ofReal,map_ofNat]
 generalize(⟨n 0,n 1⟩:ℂ)=N at *
 generalize(⟨m 0,m 1⟩:ℂ)=M at *
 linear_combination (-(M*conj ζ^2)+2*m 2*conj ζ-conj M)*r1
def qq (x:ℝ):ℝ:=x*bb x+(1-bb x)
lemma bU {x:ℝ} (h:x≤1/20):qq x=x:=by simp[qq,bh h]
lemma cG {x:ℝ} (h:1/10≤x):qq x=1:=by simp[qq,aM h]
lemma pw {x:ℝ} (h:0<x):0<qq x:=by
 by_cases h2:x≤1/20
 · rwa[bU h2]
 · unfold qq;nlinarith[km x,iK x]
lemma t7 {x:ℝ} (h:0≤x):0≤qq x:=by
 rcases h.eq_or_lt with h | h
 · rw[←h,bU (by norm_num)]
 · exact(pw h).le
lemma t8 {x:ℝ} (h:0≤x) (h0:qq x=0):x=0:=
 (h.eq_or_lt.resolve_right fun h=>(pw h).ne' h0).symm
lemma px:ContDiff ℝ ∞ qq:=by
 unfold qq;exact(contDiff_id.mul gK).add (wI.sub gK)
def uH (t:ℝ) (ζ:ℂ):ℂ:=
 (1-bb (lC t 1 ζ))*(1-bb (lC t 2 ζ))*(1-bb (lC t 3 ζ))*Qn ![0,-1,0] ζ
  - bb (lC t 1 ζ)*qq (lC t 2 ζ)*Qn (nC t 1) ζ
  - bb (lC t 2 ζ)*(qq (lC t 1 ζ)*qq (lC t 3 ζ))*Qn (nC t 2) ζ
  - bb (lC t 3 ζ)*qq (lC t 2 ζ)*Qn (nC t 3) ζ
lemma uF {t:ℝ} (h0:0<t) (h1:t≤1/10) (i:Fin 5) {ζ:ℂ} (hζ:normSq ζ<1)
   (hw: |lC t i ζ| ≤1/20):uH t (aN (cM (nC t i) (![1,I,1,I,-1] i)) ζ) =
    ![1,-1,-1,-1,1] i*(-conj (uH t ζ)/dn (nC t i) ζ^2):=by
 have s:=pR h0 h1 i (![1,I,1,I,-1] i) hζ hw
 have Q:=fun m=>mv (bk h0 h1 i) m (![1,I,1,I,-1] i) (kC h0 h1 i hζ)
 obtain⟨u,v⟩:=abs_le'.1 hw
 obtain⟨o1,o2,o3,o4⟩:=ee h0 h1
 obtain⟨n0,-,-,-,n4⟩:=dX h0 h1
 have x0:lz (nC t 0) ![0,-1,0]=0:=by rw[n0];simp[lz]
 have x4:lz (nC t 4) ![0,-1,0]=0:=by rw[n4];simp[lz]
 have U:=bk h0 h1
 have o2':=dg (nC t 2) (nC t 1)▸o2
 have o3':=dg (nC t 3) (nC t 2)▸o3
 have o4':=dg (nC t 4) (nC t 3)▸o4
 clear n0 n4 hw
 fin_cases i<;>simp only[wZ,xa,Fin.reduceFinMk,Matrix.cons_val]at *
 · obtain⟨a,b,c,e,f,g⟩:=s
   simp only[uH,aM a,aM b,aM c,aM e,cG a,cG c,g,Q,x0,o1]
   simp;ring
 · obtain⟨a,b,c,e,f⟩:=s
   simp only[uH,aM a,aM b,cG a,cG b,bh u,bU u,e,f,bh v,bU v,Q,U,o2]
   simp;ring
 · obtain⟨a,b,c⟩:=s
   simp only[uH,a,b,c,bh u,bh v,bU u,bU v,Q,U,o2',o3]
   simp;ring
 · obtain⟨a,b,c,e⟩:=s
   simp only[uH,aM a,aM b,cG a,cG b,c,e,bh u,bh v,bU u,bU v,Q,U,o3']
   simp;ring
 · obtain⟨a,b,c,e,f⟩:=s
   simp only[uH,aM a,aM b,aM c,aM e,cG a,cG c,f,Q,x4,o4']
   simp;ring
lemma mw (ζ:ℂ):Qn ![0,-1,0] ζ=-(I*(1-ζ^2)):=by
 have:(⟨0,-1⟩:ℂ)=-I:=by apply vo<;>simp
 simp[Qn,this];ring
lemma p8 {t:ℝ} {ζ:ℂ} (f1:1/10≤lC t 1 ζ) (f2:1/10≤lC t 2 ζ) (f3:1/10≤lC t 3 ζ):
  uH t ζ=-(I*(1-ζ^2)):=by
 simp[uH,aM f1,aM f2,aM f3,mw]
lemma iP {f:ℝ→ℝ} (hf:ContDiff ℝ ∞ f) (n:Fin 3→ℝ):
  ContDiffOn ℝ ∞ (fun ζ=>(f (lz n (aa ζ)):ℂ)) {ζ | normSq ζ<1} :=
 ofRealCLM.contDiff.comp_contDiffOn (hf.comp_contDiffOn (jk n))
lemma fo (n:Fin 3→ℝ):ContDiffOn ℝ ∞ (Qn n) {ζ | normSq ζ<1}:=by
 apply ContDiff.contDiffOn;unfold Qn;fun_prop
lemma uI (t:ℝ):ContDiffOn ℝ ∞ (uH t) {ζ | normSq ζ<1}:=by
 have hb:=fun i=>iP gK (nC t i)
 have hq:=fun i=>iP px (nC t i)
 have hb':=fun i=>(vu (c:=(1:ℂ))).sub (hb i)
 exact(((((hb' 1).mul (hb' 2)).mul (hb' 3)).mul (fo _)).sub (((hb 1).mul (hq 2)).mul (fo _))).sub
  (((hb 2).mul ((hq 1).mul (hq 3))).mul (fo _)) |>.sub (((hb 3).mul (hq 2)).mul (fo _))
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
lemma qQ (n:Fin 3→ℝ) {ζ W:ℂ} (hz:1+I*ζ≠0) (hW:ζ+I=(1+I*ζ)*W):
  Qn n ζ/(1+I*ζ)^2=I/2*(n 1*(1-W^2)-2*n 0*W+n 2*(1+W^2)):=by
 have e1:(⟨n 0,n 1⟩:ℂ)=n 0+n 1*I:=by apply vo<;>simp
 have e2:conj (⟨n 0,n 1⟩:ℂ)=n 0-n 1*I:=by apply vo<;>simp
 rw[wy (xf 2 hz),show I/2*(n 1*(1-W^2)-2*n 0*W+n 2*(1+W^2))*(1+I*ζ)^2
  = I/2*(n 1*((1+I*ζ)^2-((1+I*ζ)*W)^2)-2*n 0*((1+I*ζ)*((1+I*ζ)*W))
   + n 2*((1+I*ζ)^2+((1+I*ζ)*W)^2))by ring,←hW,Qn,e2,e1]
 linear_combination (I*n 0*ζ-I*n 1*ζ^2/2+I*n 1/2-I*n 2*ζ^2/2
  - I*n 2/2+n 0*ζ^2+n 0-2*n 2*ζ)*I_sq
section
variable {t:ℝ} (h0:0<t) (h1:t≤1/10)
include h0 h1
lemma tq {ζ:ℂ} (hζ:normSq ζ<1) (hQ:∀i,0≤lC t i ζ)
   (h:lC t 1 ζ<1/10∨lC t 2 ζ<1/10∨lC t 3 ζ<1/10):
   0< -(Qn ![0,-1,0] ζ/(1+I*ζ)^2).im ∧
   (lC t 1 ζ<1/10→0<(Qn (nC t 1) ζ/(1+I*ζ)^2).im) ∧
   (lC t 2 ζ<1/10→0<(Qn (nC t 2) ζ/(1+I*ζ)^2).im) ∧
   (lC t 3 ζ<1/10→0<(Qn (nC t 3) ζ/(1+I*ζ)^2).im):=by
 obtain⟨-,n1,n2,n3,-⟩:=dX h0 h1
 obtain⟨k1,k2,-⟩:=je h0 h1
 obtain⟨x,y,X,Y,hy,hy1,hx1,hx2,hz,hw,g1,g2,g3,l1,l2,l3,hX',hY',hW,hX1,hX2,hY0,hk⟩:=
   eC h0 h1 hζ hQ h
 have im:∀n:Fin 3→ℝ,2*(Qn n ζ/(1+I*ζ)^2).im =
    n 1*(1-(X^2-Y^2))-2*n 0*X+n 2*(1+(X^2-Y^2)):=by
   intro n
   rw[qQ n hz hW,show ∀z:ℂ,I/2*z=(1/2:ℝ)*(I*z)by intro z;push_cast;ring,im_ofReal_mul]
   simp[vX]
 have k3:ay t*(aB t/TT t-1/TT t)=-(1/2):=by rw[k1];linear_combination (-1:ℝ)*k2
 have k4:ay t*(aB t/TT t+1/TT t)*(X^2-Y^2)=x^2-y^2:=by rw[←k1,←hX',←hY'];ring
 have i0:=im ![0,-1,0]
 have i1:=im (nC t 1)
 have i2:=im (nC t 2)
 have i3:=im (nC t 3)
 simp only[n1,n2,n3,Matrix.cons_val]at i0 i1 i2 i3 ⊢
 refine⟨by nlinarith only [i0,hX1,hX2,vn Y],fun hl=>?_,fun hl=>?_,fun hl=>?_⟩
 · have:=l1 hl
   refine(wB (by positivity:0<2*ay t)).1 ?_
   rw[show 2*ay t*_=sqrt 2*(y^2+1/2-(x-1)^2)by
    linear_combination ay t*i1+sqrt 2*k3-sqrt 2*k4+2*sqrt 2*hX']
   exact mul_pos (by positivity) (by nlinarith)
 · have:=l2 hl
   refine(wB (by positivity:0<2*ay t)).1 ?_
   rw[show 2*ay t*_=sqrt 2*(y^2+1/2-x^2)by
    linear_combination ay t*i2-sqrt 2*k3-sqrt 2*k4]
   exact mul_pos (by positivity) (by nlinarith)
 · have:=l3 hl
   refine(wB (by positivity:0<2*ay t)).1 ?_
   rw[show 2*ay t*_=sqrt 2*(y^2+1/2-(x+1)^2)by
    linear_combination ay t*i3+sqrt 2*k3-sqrt 2*k4-2*sqrt 2*hX']
   exact mul_pos (by positivity) (by nlinarith)
omit h0 h1 in
lemma two {l1 l2 n0 n1 n2:ℝ} (q1:0≤l1) (q2:0≤l2) (p0:0<n0) (p1:l1<1/10→0<n1)
   (p2:l2<1/10→0<n2)
   (h:(1-bb l1)*(1-bb l2)*n0+bb l1*qq l2*n1+bb l2*qq l1*n2=0):l1=0∧l2=0:=by
 have T:∀{l l' n},0≤l'→(l<1/10→0<n)→0≤bb l*qq l'*n:=fun{l l' n} a p=>by
   rcases lt_or_ge l (1/10)with h | h
   · exact mul_nonneg (mul_nonneg (km _) (t7 a)) (p h).le
   · simp[aM h]
 have W:∀{l l' n},0≤l'→(l<1/10→0<n)→ bb l*qq l'*n=0→ bb l≠0→l'=0:=
   fun{l l' n} a p e h=>by
     have hl:=(p (vY.1 fun hc=>h (aM hc))).ne'
     exact t8 a (by simpa[h,hl]using e)
 have t0:=mul_nonneg (mul_nonneg (sub_nonneg.2 (iK l1)) (sub_nonneg.2 (iK l2))) p0.le
 have t1:=T q2 p1
 have t2:=T q1 p2
 have w1:=W q2 p1 (by linarith)
 have w2:=W q1 p2 (by linarith)
 have b0:bb 0=1:=bh (by norm_num)
 rcases vE.1 ((vE.1 (by linarith:(1-bb l1)*(1-bb l2)*n0=0)).resolve_right p0.ne')with h | h
 · have k:=w1 fun h'=>by simp[h']at h
   exact⟨w2 (by simp[k,b0]),k⟩
 · have k:=w2 fun h'=>by simp[h']at h
   exact⟨k,w1 (by simp[k,b0])⟩
lemma uJ {ζ:ℂ} (hζ:normSq ζ<1) (hQ:∀i,0≤lC t i ζ):
   uH t ζ=0↔lC t 2 ζ=0∧(lC t 1 ζ=0∨lC t 3 ζ=0):=by
 constructor
 swap
 · have q0:qq 0=0:=bU (by norm_num)
   have b0:bb 0=1:=bh (by norm_num)
   rintro⟨a2,a | a⟩<;>simp[uH,a2,a,q0,b0]
 intro hn
 by_cases hh:lC t 1 ζ<1/10∨lC t 2 ζ<1/10∨lC t 3 ζ<1/10
 swap
 · push Not at hh
   have:=g7 hζ
   rw[p8 hh.1 hh.2.1 hh.2.2,neg_eq_zero,vE,yA I_ne_zero]at hn
   simp[hn]at this
 obtain⟨p0,p1,p2,p3⟩:=tq h0 h1 hζ hQ hh
 have h:(uH t ζ/(1+I*ζ)^2).im=0:=by simp[hn]
 rw[show uH t ζ/(1+I*ζ)^2 =
    ((1-bb (lC t 1 ζ))*(1-bb (lC t 2 ζ))*(1-bb (lC t 3 ζ)):ℝ)*(Qn ![0,-1,0] ζ/(1+I*ζ)^2)
    - (bb (lC t 1 ζ)*qq (lC t 2 ζ):ℝ)*(Qn (nC t 1) ζ/(1+I*ζ)^2)
    - (bb (lC t 2 ζ)*(qq (lC t 1 ζ)*qq (lC t 3 ζ)):ℝ)*(Qn (nC t 2) ζ/(1+I*ζ)^2)
    - (bb (lC t 3 ζ)*qq (lC t 2 ζ):ℝ)*(Qn (nC t 3) ζ/(1+I*ζ)^2)by unfold uH;push_cast;ring,
   sub_im,sub_im,sub_im,im_ofReal_mul,im_ofReal_mul,im_ofReal_mul,im_ofReal_mul]at h
 by_cases hl:lC t 1 ζ<1/10
 · have f:=(dz h0 h1 hζ).2.2 hl
   rw[aM f,cG f]at h
   have:=two (hQ 1) (hQ 2) p0 p1 p2 (by linear_combination -h)
   exact⟨this.2,.inl this.1⟩
 · rw[aM (vH.1 hl),cG (vH.1 hl)]at h
   have:=two (hQ 3) (hQ 2) p0 p3 p2 (by linear_combination -h)
   exact⟨this.2,.inr this.1⟩
end
lemma my {n:Fin 3→ℝ} {ζ:ℂ} (hζ:normSq ζ<1) (h:lz n (aa ζ)=0):
   Qn n ζ=(1-normSq ζ:ℝ)*⟨n 0-n 2*ζ.re,n 1-n 2*ζ.im⟩:=by
 have h:=num_zero hζ h
 rw[normSq_apply]at *
 apply vo<;>simp[Qn,vX]
 · linear_combination ζ.re*h
 · linear_combination ζ.im*h
lemma lH {n m:Fin 3→ℝ} {c:ℝ} (hc:c≠0) (hD:n 1*m 0-n 0*m 1≠0) {ζ:ℂ} (hζ:normSq ζ<1)
  (an:lz n (aa ζ)=0) (am:lz m (aa ζ)=0):LinearMap.det (fderiv ℝ (fun ζ=>
   (c:ℂ)*(Qn n ζ*lz m (aa ζ)+Qn m ζ*lz n (aa ζ))) ζ).toLinearMap<0:=by
 have dQ:∀n,DifferentiableAt ℝ (Qn n) ζ:=fun n=>by unfold Qn;fun_prop
 have hm:HasFDerivAt (fun ζ=>(c:ℂ)*(Qn n ζ*lz m (aa ζ)+Qn m ζ*lz n (aa ζ))) _ ζ:=
  ((jn (dQ n) (jj hζ am) (by simp[am])).add
  (jn (dQ m) (jj hζ an) (by simp[an]))).const_mul _
 have hg:(1-normSq ζ)⁻¹*(1-normSq ζ)=1:=inv_mul_cancel₀ (sub_pos.2 hζ).ne'
 have hE:(n 0-n 2*ζ.re)*(m 1-m 2*ζ.im)-(n 1-n 2*ζ.im)*(m 0-m 2*ζ.re)≠0:=fun h=>by
  have:=cross hζ an am
  rw[h,xJ,eq_comm,vE,yA hD]at this
  linarith
 rw[HasFDerivAt.fderiv hm,nt,my hζ an,my hζ am]
 refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos four_pos (sq_pos_of_ne_zero (yL hc hE))))
 simp only[neg_apply,add_apply,smul_apply,vV,ofRealCLM_apply,reCLM_apply,
  imCLM_apply,yk,one_re,one_im,I_re,I_im,neg_re,neg_im,add_re,add_im,mul_re,mul_im,ofReal_re,
  ofReal_im]
 generalize(1-normSq ζ)⁻¹=g at *
 generalize normSq ζ=k at *
 generalize n 0-n 2*ζ.re=a at *
 generalize n 1-n 2*ζ.im=b at *
 generalize m 0-m 2*ζ.re=p at *
 generalize m 1-m 2*ζ.im=d at *
 linear_combination (-4*c^2*(a*d-b*p)^2*(g*(1-k)+1))*hg
lemma uE {t:ℝ} (h0:0<t) (h1:t≤1/10) {ζ:ℂ} (hζ:normSq ζ<1)
   (a2:lC t 2 ζ=0) (h:lC t 1 ζ=0∨lC t 3 ζ=0):LinearMap.det (fderiv ℝ (uH t) ζ).toLinearMap<0:=by
 obtain⟨-,n1,n2,n3,-⟩:=dX h0 h1
 have hT:=(dh h0 h1).1.ne'
 rcases h with a | a
 · rw[vw (f:=fun ζ=>((-1:ℝ):ℂ)*(Qn (nC t 1) ζ*lz (nC t 2) (aa ζ)
     + Qn (nC t 2) ζ*lz (nC t 1) (aa ζ))) ?_]
   · exact lH (by norm_num) (by rw[n1,n2];simp[hT]) hζ a a2
   filter_upwards [ef hζ a2,ef hζ a]with z ⟨gz,g2⟩ ⟨_,g1⟩
   have q:=(dz h0 h1 gz).2.2 (by unfold lC;linarith)
   unfold uH;rw[aM q,cG q]
   simp only[lC,bh g1.le,bh g2.le,bU g1.le,bU g2.le]
   push_cast;ring
 · rw[vw (f:=fun ζ=>((-1:ℝ):ℂ)*(Qn (nC t 2) ζ*lz (nC t 3) (aa ζ)
     + Qn (nC t 3) ζ*lz (nC t 2) (aa ζ))) ?_]
   · exact lH (by norm_num) (by rw[n2,n3];simp[hT]) hζ a2 a
   filter_upwards [ef hζ a2,ef hζ a]with z ⟨gz,g2⟩ ⟨_,g3⟩
   have q:1/10≤lC t 1 z:=vH.1 fun hc=>by
     have:=(dz h0 h1 gz).2.2 hc
     unfold lC at this;linarith
   unfold uH;rw[aM q,cG q]
   simp only[lC,bh g3.le,bh g2.le,bU g3.le,bU g2.le]
   push_cast;ring
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
lemma r9 {a:ℝ} (a0:0≤a) (a1:a<1):∃t1:ℝ,0<t1∧∀t,0<t→t≤t1→∃u:ℂ→ℂ,
   ContDiffOn ℝ ∞ u {ζ | normSq ζ<1} ∧
   (∀(i:Fin 5) (ζ:ℂ),normSq ζ<1→ |lz (nC t i) (aa ζ)| ≤1/20 →
    u (aN (cM (nC t i) (![1,I,1,I,-1] i)) ζ)=![1,-1,-1,-1,1] i*(-conj (u ζ) /
     ((nC t i 2:ℂ)*conj ζ-conj (⟨nC t i 0,nC t i 1⟩:ℂ))^2)) ∧
   (∀z∈complexBall,-a≤ah z→0≤lz (nC t 0) (aa (z 0))→0≤lz (nC t 4) (aa (z 0)) →
    u (z 0)=-((1+ah z^2:ℝ):ℂ)*(I/aq (nx z) (ah z)^2)) ∧
   (∀ζ:ℂ,normSq ζ<1→(∀i,0≤lz (nC t i) (aa ζ)) →
    (u ζ=0↔lz (nC t 2) (aa ζ)=0∧(lz (nC t 1) (aa ζ)=0∨lz (nC t 3) (aa ζ)=0)) ∧
    (u ζ=0→ LinearMap.det (fderiv ℝ u ζ).toLinearMap<0)):=by
 obtain⟨t1,h2,h3,h4⟩:=oW a0 a1
 refine⟨t1,h2,fun t h0 ht=>?_⟩
 have h1:=ht.trans h3
 refine⟨uH t,uI t,fun i ζ=>uF h0 h1 i,fun z hz hα w0 w4=>?_,fun ζ hζ hQ=>?_⟩
 · obtain⟨f1,f2,f3⟩:=h4 t h0 ht z hz hα w0 w4
   rw[p8 f1 f2 f3,←ng hz]
   have:=bY (nx z) (ah z)
   field_simp
 · have:=uJ h0 h1 hζ hQ
   exact⟨this,fun h=>uE h0 h1 hζ (this.1 h).1 (this.1 h).2⟩
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af
lemma rI {t:ℝ} (h0:0<t) (h1:t≤1/10):
   (∃ζ:ℂ,normSq ζ<1∧(∀i,0≤lC t i ζ)∧lC t 0 ζ=0∧lC t 1 ζ=0) ∧
   (∃ζ:ℂ,normSq ζ<1∧(∀i,0≤lC t i ζ)∧lC t 1 ζ=0∧lC t 2 ζ=0) ∧
   (∃ζ:ℂ,normSq ζ<1∧(∀i,0≤lC t i ζ)∧lC t 2 ζ=0∧lC t 3 ζ=0):=by
 obtain⟨n0,n1,n2,n3,-⟩:=dX h0 h1
 obtain⟨hT,hT5,hb,hb1,hb2,hs,hs2,_⟩:=dh h0 h1
 obtain⟨o1,o2,o3,-⟩:=ee h0 h1
 have hs0:0<S0 t:=by linarith
 have hb0:0<aB t:=by linarith
 have ex:∀i j:Fin 5,lz (nC t i) (nC t j)=0→0< -(nC t i 0*nC t j 1-nC t i 1*nC t j 0) →
    ∃ζ:ℂ,normSq ζ<1∧lC t i ζ=0∧lC t j ζ=0:=by
   intro i j h hp
   have hn:=bk h0 h1 i
   have hm:=bk h0 h1 j
   unfold lC
   generalize nC t i=n at *
   generalize nC t j=m at *
   have a:lz ![n 1*m 2-n 2*m 1,n 2*m 0-n 0*m 2,-(n 0*m 1-n 1*m 0)]
     ![n 1*m 2-n 2*m 1,n 2*m 0-n 0*m 2,-(n 0*m 1-n 1*m 0)]=-1:=by
    simp only[lz,Matrix.cons_val]at *
    linear_combination (-(m 0*m 0+m 1*m 1-m 2*m 2))*hn-hm+(n 0*m 0+n 1*m 1-n 2*m 2)*h
   refine⟨bM _,jB a hp,?_⟩
   rw[dN a hp]
   simp only[lz,Matrix.cons_val]
   constructor<;>ring
 obtain⟨x,hx,a,b⟩:=ex 0 1 o1 (by rw[n0,n1];simp;positivity)
 obtain⟨y,hy,c,d⟩:=ex 1 2 o2 (by rw[n1,n2];simp;positivity)
 obtain⟨z,hz,e,f⟩:=ex 2 3 o3 (by rw[n2,n3];simp;positivity)
 refine⟨⟨x,hx,?_,a,b⟩,⟨y,hy,?_,c,d⟩,⟨z,hz,?_,e,f⟩⟩<;>intro i
 · obtain⟨u,v,w⟩:=dz h0 h1 hx
   fin_cases i<;>simp only[wZ,xa,Fin.reduceFinMk]<;>grind
 · obtain⟨u,v,w⟩:=dz h0 h1 hy
   fin_cases i<;>simp only[wZ,xa,Fin.reduceFinMk]<;>grind
 · obtain⟨u,v,w⟩:=dz h0 h1 hz
   fin_cases i<;>simp only[wZ,xa,Fin.reduceFinMk]<;>grind
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af
lemma rZ:∀a:ℝ,0≤a→a<1→∃t1:ℝ,0<t1∧∀t,0<t→t≤t1 →
  ∃uc nu:ℂ→ℂ,dr t a uc nu:=by
 intro a a0 a1
 obtain⟨t1,h1,H1⟩:=r8 a0 a1
 obtain⟨t2,h2,H2⟩:=r9 a0 a1
 refine⟨min t1 t2,y5 h1 h2,fun t h0 ht=>?_⟩
 obtain⟨nu,n1,n2,n3,n4⟩:=H1 t h0 (ht.trans (min_le_left _ _))
 obtain⟨uc,u1,u2,u3,u4⟩:=H2 t h0 (ht.trans (min_le_right _ _))
 exact⟨uc,nu,⟨n1,u1,n2,u2,n3,u3,n4,u4⟩⟩
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
lemma jX (n m:Fin 3→ℝ) {w:ℂ} (hw:normSq w<1):
  (conj (Qn n w)*Qn m w).re=(1-normSq w)^2*(lz n m+lz n (aa w)*lz m (aa w)):=by
 have hD:1-normSq w≠0:=(sub_pos.2 hw).ne'
 rw[fz,fz]
 field_simp
 simp[Qn,lz,vX,normSq_apply]
 ring
lemma tc {n:Fin 3→ℝ} (hn:lz n n=1) (m:Fin 3→ℝ) {w:ℂ} (hw:normSq w<1):
  lz m (aa (aV n w))=lz m (aa w)-2*lz n m*lz n (aa w):=by
 rw[aV,dN _ (ej hn (bz hw) (bC hw)),ed hn]
 rw[cU hn,bz hw]
lemma QR {n:Fin 3→ℝ} (hn:lz n n=1) (m:Fin 3→ℝ) {w:ℂ} (hw:normSq w<1):
  Qn m (aV n w)=-(conj (Qn m w)-2*lz n m*conj (Qn n w))/dn n w^2:=by
 rw[←mv hn m 1 (eH hn hw).2,(eH hn hw).1];simp[aN,cM,sub_eq_add_neg]
lemma u8 {n:Fin 3→ℝ} (hn:lz n n=1) {w:ℂ} (hw:normSq w<1) (h:ℂ):
  fderiv ℝ (aV n) w h=-conj h/dn n w^2:=by
 have hd:=(eH hn hw).2
 have ev:aV n =ᶠ[nhds w] fun z=>(fun x:ℂ=>((⟨n 0,n 1⟩:ℂ)*x-n 2) /
   (n 2*x-conj (⟨n 0,n 1⟩:ℂ))) (conjCLE z):=by
  filter_upwards [(vL continuous_normSq vt).mem_nhds hw]with z hz
  exact(eH hn hz).1
 have r1:(⟨n 0,n 1⟩:ℂ)*conj (⟨n 0,n 1⟩:ℂ)-(n 2:ℂ)^2-1=0:=by
  have:n 0*n 0+n 1*n 1-n 2*n 2=1:=hn
  apply vo<;>simp[vX]<;>linarith
 have d:∀a b:ℂ,HasDerivAt (fun x:ℂ=>a*x-b) a (conj w):=fun a b=>by
  simpa using((vP (conj w)).const_mul a).sub_const b
 have d5:HasFDerivAt (fun z=>(fun x:ℂ=>((⟨n 0,n 1⟩:ℂ)*x-n 2) /
   (n 2*x-conj (⟨n 0,n 1⟩:ℂ))) (conjCLE z)) _ w:=
  wG w (((d _ _).div (d _ _) hd).hasFDerivAt.restrictScalars ℝ) conjCLE.hasFDerivAt
 rw[ev.fderiv_eq,d5.fderiv,dn]
 simp only[vV,ContinuousLinearMap.coe_restrictScalars',
  ContinuousLinearMap.toSpanSingleton_apply,yk,ContinuousLinearEquiv.coe_coe,conjCLE_apply]
 rw[mul_div_assoc']
 congr 1
 linear_combination (-(conj h))*r1
lemma nW {n m q:Fin 3→ℝ} (hn:lz n n=1) (hm:lz m m=1) (h:lz n m≤-(9/8)) (h2:n 2+m 2<0)
  (hq:lz q q=-1) (hq2:0<q 2):1/2≤lz n q+lz m q:=by
 have:=ib (v:=fun i=>-(n i+m i)) (q:=q) (k:=1/2) (by norm_num)
  (by simp only[lz]at *;linarith) (by show 0< -(n 2+m 2);linarith) hq hq2
 simp only[lz]at *
 linarith
end OMA.T7.bd
namespace OMA.T7.bd
open OMA.T7 OMA.ap OMA.af Complex ComplexConjugate
lemma lq {t Y X D:ℝ} (h0:0<t) (h1:t≤1/10) (hY:0≤Y) (e:2*Y*D+(t*D)^2=1+X^2)
   (a1:X≤D) (a2:Y-X≤D) (a3:X≤Y+t*(t*D)) (a4:-X≤Y+t*(t*D)):Y≤2:=by
 by_contra hc;push Not at hc
 have hD:0≤D:=by linarith
 have hYD:0≤Y*D:=mul_nonneg hY hD
 have hZ:0≤ |X| :=abs_nonneg X
 have hZ2: |X| ^2=X^2:=sq_abs X
 have b1:t*D≤1+ |X| :=by
   apply wX _ (by linarith)
   nlinarith only [e,hYD,hZ,hZ2]
 have b2:t*(t*D)≤1/10*(1+ |X|):=ws h1 b1 (by positivity) (by norm_num)
 have b3: |X| ≤(10*Y+1)/9:=by
   have: |X| ≤Y+1/10*(1+ |X|):=abs_le.2 ⟨by linarith,by linarith⟩
   linarith
 have b4:=abs_le.1 b3
 have b5:2*Y*D≤1+X^2:=by nlinarith only [e,vn (t*D)]
 by_cases h:Y/2≤X
 · have c1:Y*X≤Y*D:=vq a1 hY
   nlinarith only [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 b4.2),
    mul_nonneg (sub_nonneg.2 h) (show 0≤3/2*Y-(10*Y+1)/9+1 by linarith),b5,c1,hc,h]
 · push Not at h
   have c1:Y*(Y-X)≤Y*D:=vq a2 hY
   nlinarith only [mul_nonneg (show 0≤X+(10*Y+1)/9 by linarith) (sub_nonneg.2 h.le),
    mul_nonneg (sub_nonneg.2 h.le) (show 0≤5/2*Y-(10*Y+1)/9 by linarith),b5,c1,hc,h]
def lR (t:ℝ) (i:Fin 4) (w:ℂ):ℝ:=lz (nR t i) (aa w)
def uP (t:ℝ) (w:ℂ):ℂ:=
 (1/2:ℝ)*((1-bb (lR t 1 w))*(1-bb (lR t 2 w))*Qn ![0,-1,0] w
  + bb (lR t 1 w)*qq (lR t 2 w)*Qn (nR t 1) w+bb (lR t 2 w)*qq (lR t 1 w)*Qn (nR t 2) w)
section
variable {t:ℝ} (h0:0<t) (h1:t≤1/10)
include h0 h1
lemma oS:lz (nR t 0) (nR t 1)=0∧lz (nR t 1) (nR t 2)=0∧lz (nR t 2) (nR t 3)=0 ∧
   lz (nR t 0) ![0,-1,0]=0∧lz (nR t 3) ![0,-1,0]=0 ∧
   (lz (nR t 0) (nR t 2)≤-(9/8)∧nR t 0 2+nR t 2 2<0) ∧
   (lz (nR t 3) (nR t 1)≤-(9/8)∧nR t 3 2+nR t 1 2<0):=by
 obtain⟨u,j,e,hn,hu,hj,he,r1,r2,r3⟩:=dY h0 (by linarith)
 rw[hn]
 simp only[lz,Matrix.cons_val]
 have p1:0<t*u:=mul_pos h0 hu
 have p2:0<t*u*e:=mul_pos p1 he
 have p3:(t*u*e)^2*((1-t^2)*(3+t^2))=1:=by
   linear_combination (e^2*(3*t^2+t^4))*r1+r3
 have p4:0<1-t^2:=by nlinarith only [h0,h1]
 have p5:9/16≤t*u*e:=by
   by_contra hc;push Not at hc
   have g1:=vD p2.le hc.le 2
   have g2:(1-t^2)*(3+t^2)≤3:=by nlinarith only [vn t,vn (t^2)]
   have g3:=ws g1 g2 (by positivity) (by norm_num)
   norm_num at g3;linarith
 have p6:1≤u:=by
   by_contra hc;push Not at hc
   nlinarith only [r1,hc,hu,p4,vn (t*u)]
 refine⟨?_,?_,by ring,by ring,by ring,⟨?_,?_⟩,⟨?_,?_⟩⟩
 · linear_combination (-u)*r2
 · linear_combination (t*e)*r2
 · linarith
 · linarith
 · linarith[show t*u*j=u by linear_combination u*r2]
 · linarith
lemma nU {w:ℂ} (hw:normSq w<1):
  (lR t 0 w≤1/20→1/10≤lR t 2 w)∧(lR t 3 w≤1/20→1/10≤lR t 1 w):=by
 obtain⟨-,-,-,-,-,⟨a1,a2⟩,⟨b1,b2⟩⟩:=oS h0 h1
 have h2:t≤1/2:=by linarith
 have c1:=nW (bA h0 h2 0) (bA h0 h2 2) a1 a2 (bz hw) (bC hw)
 have c2:=nW (bA h0 h2 3) (bA h0 h2 1) b1 b2 (bz hw) (bC hw)
 unfold lR
 constructor<;>intro h<;>linarith
lemma uL (i:Fin 4) {w:ℂ} (hw:normSq w<1) (hl: |lR t i w| ≤1/20):
   uP t (aV (nR t i) w)=![1,-1,-1,1] i*(-conj (uP t w)/dn (nR t i) w^2):=by
 have U:=bA h0 (by linarith:t≤1/2)
 obtain⟨r01,r12,r23,r0,r3,-⟩:=oS h0 h1
 have r21:=dg (nR t 2) (nR t 1)▸r12
 have r32:=dg (nR t 3) (nR t 2)▸r23
 have F:=nU h0 h1 hw
 have F':=nU h0 h1 (qu (U i) hw)
 have R:=fun m=>QR (U i) m hw
 have L:∀j,lR t j (aV (nR t i) w)=lR t j w-2*lz (nR t i) (nR t j)*lR t i w:=
   fun j=>tc (U i) _ hw
 have S:lR t i (aV (nR t i) w)=-lR t i w:=by rw[L,U];ring
 obtain⟨u,v⟩:=abs_le'.1 hl
 clear hl
 have c2:conj (2:ℂ)=2:=map_ofNat _ 2
 fin_cases i<;>simp only[wZ,xa,Fin.reduceFinMk,Matrix.cons_val]at *
 · have f:=F.1 u
   have g:=F'.1 (by rw[S];exact v)
   simp only[uP,aM f,aM g,cG f,cG g,L 1,R,r0,r01]
   simp[c2];ring
 · simp only[uP,S,L 2,r12,xH,xJ,sub_zero,bh u,bh v,bU u,bU v,R,U]
   simp[c2];ring
 · simp only[uP,S,L 1,r21,xH,xJ,sub_zero,bh u,bh v,bU u,bU v,R,U]
   simp[c2];ring
 · have f:=F.2 u
   have g:=F'.2 (by rw[S];exact v)
   simp only[uP,aM f,aM g,cG f,cG g,L 2,R,r3,r32]
   simp[c2];ring
lemma th {w:ℂ} (hw:normSq w<1) (a:0≤Tw (aa w)) (b:Tw (aa w)≤1/2):
   1/10≤lR t 1 w∧1/10≤lR t 2 w:=by
 obtain⟨u,j,e,hn,hu,hj,he,r1,r2,r3⟩:=dY h0 (by linarith)
 have hq:=bz hw
 have hq2:=bC hw
 unfold lR
 rw[hn]
 generalize aa w=q at *
 simp only[lz,Matrix.cons_val]at *
 have s0:0<q 2^2-q 0^2:=by nlinarith only [hq,vn (q 1)]
 have s1:=vG.2 s0
 have s2:sqrt (q 2^2-q 0^2)≤q 2:=Real.sqrt_le_iff.2 ⟨hq2.le,by linarith[vn (q 0)]⟩
 have s3:q 1≤1/2*q 2:=by
   rw[Tw,wr s1]at b;linarith
 have s4:0≤q 1:=by
   rw[Tw,wx s1]at a;linarith
 have s5: |q 0| ≤q 2:=abs_le_of_sq_le_sq (by linarith) hq2.le
 have s6:=abs_le.1 s5
 have s7:1≤q 2:=by
   by_contra hc;push Not at hc
   nlinarith only [hq,hq2,hc,wg (q 0),wg (q 1)]
 have s8:t* |q 0| ≤1/10*q 2:=ws h1 s5 (abs_nonneg _) (by norm_num)
 have s9: |t*q 0| ≤1/10*q 2:=by rw[abs_mul,abs_of_pos h0];exact s8
 have s9:=abs_le.1 s9
 have hj1:1≤j:=by nlinarith only [r2,h0,h1,hj]
 have t2:t^2≤1/100:=by nlinarith only [h0,h1]
 have he1:1≤e:=by
   by_contra hc;push Not at hc
   have:e^2≤1:=by nlinarith only [hc,he]
   have h4:3*t^2+t^4≤1/10:=by nlinarith only [t2,vn t]
   have:=ws this h4 (by positivity) (by norm_num)
   linarith
 constructor
 · have e1:-1*q 0+-j*q 1- -j*q 2=j*(q 2-q 1-t*q 0):=by linear_combination q 0*r2
   rw[e1]
   have:=ws hj1 (show 4/10≤q 2-q 1-t*q 0 by linarith) (by norm_num) hj.le
   linarith
 · have e1:t*e*q 0+-((1+t^2)*e)*q 1- -e*q 2=e*(t*q 0-(1+t^2)*q 1+q 2):=by ring
   rw[e1]
   have g1:t^2*q 1≤1/100*(1/2*q 2):=ws t2 s3 s4 (by norm_num)
   have:=ws he1 (show 1/10≤t*q 0-(1+t^2)*q 1+q 2 by linarith) (by norm_num) he.le
   linarith
lemma tp {w:ℂ} (hw:normSq w<1) (a:0≤Tw (aa w)) (hQ:∀i,0≤lR t i w):
   0<(conj (Qn ![0,-1,0] w)*Qn ![0,-1,0] w).re ∧
   (lR t 1 w<1/10→0<(conj (Qn ![0,-1,0] w)*Qn (nR t 1) w).re) ∧
   (lR t 2 w<1/10→0<(conj (Qn ![0,-1,0] w)*Qn (nR t 2) w).re):=by
 obtain⟨u,j,e,hn,hu,hj,he,r1,r2,r3⟩:=dY h0 (by linarith)
 have hD:0<(1-normSq w)^2:=by apply xZ;linarith
 rw[jX _ _ hw,jX _ _ hw,jX _ _ hw]
 have hq:=bz hw
 have hq2:=bC hw
 have b0:=hQ 0
 have b1:=hQ 1
 have b2:=hQ 2
 have b3:=hQ 3
 unfold lR at *
 rw[hn]at *
 generalize aa w=q at *
 simp only[lz,Matrix.cons_val]at *
 have s0:0<q 2^2-q 0^2:=by nlinarith only [hq,vn (q 1)]
 have s4:0≤q 1:=by
   rw[Tw,wx (vG.2 s0)]at a;linarith
 have c0:q 0≤t*q 2:=by
   have:0≤u*(t*q 2-q 0):=by linarith
   linarith[vz this hu]
 have c3:-q 0≤t*q 2:=by
   have:0≤u*(t*q 2+q 0):=by linarith
   linarith[vz this hu]
 have c2:0≤t*q 0-(1+t^2)*q 1+q 2:=by
   have:0≤e*(t*q 0-(1+t^2)*q 1+q 2):=by linarith
   exact vz this he
 have hY:t*q 1≤2:=by
   have d1:t*(j*(q 2-q 1))=q 2-q 1:=by linear_combination (q 2-q 1)*r2
   apply lq (X:=q 0) (D:=j*(q 2-q 1)) h0 h1 (by positivity)
   · rw[d1];linear_combination (-1:ℝ)*hq+2*q 1*d1
   · linarith
   · have:0≤j*(t*q 0-(1+t^2)*q 1+q 2):=mul_nonneg hj.le c2
     linarith[show j*(t*q 0-(1+t^2)*q 1+q 2)=q 0-t*q 1+j*(q 2-q 1)by
      linear_combination (q 0-t*q 1)*r2]
   · rw[d1];linarith
   · rw[d1];linarith
 have hq1:q 1≤2*j:=by
   have:=vq hY hj.le
   linarith[show j*(t*q 1)=q 1 by linear_combination q 1*r2]
 have hej:1/2*j≤e:=by
   by_contra hc;push Not at hc
   have g1:=vD he.le hc.le 2
   have g2:=vy g1 (show 0≤3*t^2+t^4 by positivity)
   have g3:(1/2*j)^2*(3*t^2+t^4)=(3+t^2)/4:=by
     linear_combination ((3+t^2)/4*(j*t+1))*r2
   nlinarith only [g2,g3,r3,h0,h1]
 refine⟨mul_pos hD ?_,fun hl=>mul_pos hD ?_,fun hl=>mul_pos hD ?_⟩
 · nlinarith only [vn (q 1)]
 · have:=vq hl.le s4
   linarith
 · have:=vq hl.le s4
   have h5:0≤t^2*e:=by positivity
   linarith
lemma uN {w:ℂ} (hw:normSq w<1) (a:0≤Tw (aa w)) (hQ:∀i,0≤lR t i w):
   uP t w=0↔lR t 1 w=0∧lR t 2 w=0:=by
 constructor
 swap
 · rintro⟨a1,a2⟩
   simp[uP,a1,a2,bU (show(0:ℝ)≤1/20 by norm_num),bh (show(0:ℝ)≤1/20 by norm_num)]
 intro hn
 obtain⟨p0,p1,p2⟩:=tp h0 h1 hw a hQ
 have h:((2:ℝ)*(conj (Qn ![0,-1,0] w)*uP t w)).re=0:=by simp[hn]
 rw[show(2:ℝ)*(conj (Qn ![0,-1,0] w)*uP t w) =
    ((1-bb (lR t 1 w))*(1-bb (lR t 2 w)):ℝ)*(conj (Qn ![0,-1,0] w)*Qn ![0,-1,0] w)
    + (bb (lR t 1 w)*qq (lR t 2 w):ℝ)*(conj (Qn ![0,-1,0] w)*Qn (nR t 1) w)
    + (bb (lR t 2 w)*qq (lR t 1 w):ℝ)*(conj (Qn ![0,-1,0] w)*Qn (nR t 2) w)by
    unfold uP;push_cast;ring,add_re,add_re,re_ofReal_mul,re_ofReal_mul,re_ofReal_mul]at h
 exact two (hQ 1) (hQ 2) p0 p1 p2 h
lemma uK {w:ℂ} (hw:normSq w<1) (a1:lR t 1 w=0) (a2:lR t 2 w=0):
   LinearMap.det (fderiv ℝ (uP t) w).toLinearMap<0:=by
 rw[vw (f:=fun ζ=>((1/2:ℝ):ℂ)*(Qn (nR t 1) ζ*lz (nR t 2) (aa ζ)
    + Qn (nR t 2) ζ*lz (nR t 1) (aa ζ))) ?_]
 · refine lH (by norm_num) ?_ hw a1 a2
   obtain⟨u,j,e,hn,hu,hj,he,-⟩:=dY h0 (by linarith)
   rw[hn]
   simp only[Matrix.cons_val]
   have:0<j*(t*e)+(1+t^2)*e:=by positivity
   refine ne_of_lt ?_
   linarith
 · filter_upwards [ef hw a1,ef hw a2]with z ⟨_,g1⟩ ⟨_,g2⟩
   simp only[uP,lR,bh g1.le,bh g2.le,bU g1.le,bU g2.le]
   push_cast;ring
lemma rP:cW t (1/20) (uP t):=by
 refine⟨by norm_num,?_,fun i w hw hl _=>?_,fun w hw a b=>?_,fun w hw a hQ=>?_⟩
 · have hb:=fun i=>iP gK (nR t i)
   have hq:=fun i=>iP px (nR t i)
   have hb':=fun i=>(vu (c:=(1:ℂ))).sub (hb i)
   exact vu.mul (((((hb' 1).mul (hb' 2)).mul (fo _)).add
    (((hb 1).mul (hq 2)).mul (fo _))).add (((hb 2).mul (hq 1)).mul (fo _)))
 · rw[u8 (bA h0 (by linarith) i) hw,uL h0 h1 i hw hl]
   fin_cases i<;>simp
 · obtain⟨f1,f2⟩:=th h0 h1 hw a b
   simp only[uP,aM f1,aM f2,mw];push_cast;ring
 · have hz:=uN h0 h1 hw a hQ
   exact⟨hz,fun h=>uK h0 h1 hw (hz.1 h).1 (hz.1 h).2⟩
end
lemma r5:∃t1:ℝ,0<t1∧∀t,0<t→t≤t1→∃(δ:ℝ) (uR:ℂ→ℂ),cW t δ uR:=
 ⟨1/10,by norm_num,fun t h0 h1=>⟨1/20,uP t,rP h0 h1⟩⟩
end OMA.T7.bd
namespace OMA.T7
open OMA.ap OMA.aL
section rv
variable {m:ℕ} {nn:Fin m→Fin 3→ℝ} {aA:ℝ} {J:Finset (Fin m)} {q:Fin 3→ℝ}
def Ch (nn:Fin m→Fin 3→ℝ) (aA:ℝ) (J:Finset (Fin m)):Set (Fin 3→ℝ):=
 {q | (∀i∈J,|lz (nn i) q| <aA)∧(∀i∈J,∀k∈J,i≠k→lz (nn i) (nn k)=0) ∧
  ∀j,j∉J→0<lz (nn j) q+∑ i∈J,lz (nn i) (nn j)*(|lz (nn i) q| -lz (nn i) q)}
lemma md (J:Finset (Fin m)):IsOpen (Ch nn aA J):=by
 have ji:∀n,Continuous (lz n):=fun n=>by unfold lz;fun_prop
 have h1:IsOpen {q:Fin 3→ℝ | ∀i∈J,|lz (nn i) q| <aA}:=by
  simp only[Set.setOf_forall]
  exact isOpen_biInter_finset fun i _=>vL (ji _).abs vt
 have h2:IsOpen {q:Fin 3→ℝ | ∀i∈J,∀k∈J,i≠k→lz (nn i) (nn k)=0}:=isOpen_const
 have h3:IsOpen {q:Fin 3→ℝ | ∀j,j∉J →
   0<lz (nn j) q+∑ i∈J,lz (nn i) (nn j)*(|lz (nn i) q| -lz (nn i) q)}:=by
  simp only[Set.setOf_forall]
  refine isOpen_iInter_of_finite fun j=>isOpen_iInter_of_finite fun _=>?_
  refine vL vt ((ji _).add (continuous_finset_sum _ fun i _=>?_))
  exact vt.mul ((ji _).abs.sub (ji _))
 exact h1.inter (h2.inter h3)
lemma fh (hle:∀i j,i≠j→lz (nn i) (nn j)≤0) (h:q∈Ch nn aA J) {j:Fin m} (hj:j∉J):
  0<lz (nn j) q:=by
 linarith[h.2.2 j hj,Finset.sum_nonpos fun i hi=>mul_nonpos_of_nonpos_of_nonneg
  (hle i j fun e=>hj (e▸hi)) (sub_nonneg.mpr (le_abs_self (lz (nn i) q)))]
lemma gw (hn:∀i,lz (nn i) (nn i)=1) (h:q∈Ch nn aA J) {i:Fin m} (hi:i∈J):
   aD (nn i) q∈Ch nn aA J:=by
 have e0:lz (nn i) (aD (nn i) q)=-lz (nn i) q:=by
   rw[ed (hn i),hn i]
   ring
 have e1:∀k∈J,k≠i→lz (nn k) (aD (nn i) q)=lz (nn k) q:=fun k hk hki=>by
   rw[ed (hn i),h.2.1 i hi k hk hki.symm]
   ring
 refine⟨fun k hk=>?_,h.2.1,fun j hj=>?_⟩
 · by_cases hki:k=i
   · rw[hki,e0,abs_neg]
     exact h.1 i hi
   · rw[e1 k hk hki]
     exact h.1 k hk
 · have h1:=h.2.2 j hj
   rw[←Finset.add_sum_erase _ _ hi]at h1 ⊢
   rw[e0,abs_neg,ed (hn i),Finset.sum_congr rfl fun k hk=>by
     rw[e1 k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)]]
   linarith
lemma mb (h0:∀i,0≤lz (nn i) q)
   (sep:∀i k,i≠k→lz (nn i) (nn k)≠0→¬(lz (nn i) q<aA∧lz (nn k) q<aA)) (cD:0<aA):
   ∃J,q∈Ch nn aA J:=by
 classical
 refine⟨Finset.univ.filter fun i=>lz (nn i) q<aA,?_,?_,fun j hj=>?_⟩
 · simp +contextual [abs_of_nonneg (h0 _)]
 · simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   exact fun i hi k hk hik=>by_contra fun hn=>sep i k hik hn ⟨hi,hk⟩
 · simp[abs_of_nonneg (h0 _)]at hj ⊢
   linarith
lemma mc [MulAction W7 complexBall] (hn:∀i,lz (nn i) (nn i)=1)
  (hle:∀i j,i≠j→lz (nn i) (nn j)≤0) {e:Fin m→Fin 7} {V:Set C₂} (hV:V⊆complexBall)
  (f:C₂→Fin 3→ℝ)
  (st:∀i,∀z∈V,ai (r7 (e i)) z∈V∧f (ai (r7 (e i)) z)=aD (nn i) (f z)) {z:C₂}
  (hz:z∈V) (h:f z∈Ch nn aA J):
  ∃w∈Subgroup.closure (r7 '' (e '' (J:Set (Fin m)))),ai w z∈V∧∀i,0≤lz (nn i) (f (ai w z)):=by
 classical
 suffices h:∀J0⊆J,∃w∈Subgroup.closure (r7 '' (e '' (J:Set (Fin m)))),ai w z∈V ∧
    f (ai w z)∈Ch nn aA J∧∀i∈J0,0≤lz (nn i) (f (ai w z))by
  obtain⟨w,a,b,c,d⟩:=h J subset_rfl
  exact⟨w,a,b,fun i=>if hi:i∈J then d i hi else(fh hle c hi).le⟩
 intro J0
 induction J0 using Finset.induction_on with
 | empty=>exact fun _=>⟨1,one_mem _,by rw[ii z (hV hz)];exact⟨hz,h,by simp⟩⟩
 | insert i J1 hi ih=>
  intro hs
  rw[Finset.insert_subset_iff]at hs
  obtain⟨w,h0,h1,h2,h3⟩:=ih hs.2
  rcases xK 0 (lz (nn i) (f (ai w z)))with h | h
  · exact⟨w,h0,h1,h2,fun k hk=>(Finset.mem_insert.mp hk).elim (fun e=>e▸h) (h3 k)⟩
  · obtain⟨a,b⟩:=st i _ h1
    refine⟨r7 (e i)*w,mul_mem (wa ⟨_,⟨i,hs.1,rfl⟩,rfl⟩) h0,?_⟩
    rw[ig _ _ z (hV hz),b]
    refine⟨a,gw hn h2 hs.1,fun k hk=>?_⟩
    rw[ed (hn i)]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw[hn k]
      linarith
    · rw[h2.2.1 i hs.1 k (hs.2 hk) fun e=>hi (e▸hk)]
      linarith[h3 k hk]
end rv
inductive eJ:Type
 | n1 | n2
 | c (J:Finset (Fin 5))
 | r (J:Finset (Fin 4))
def eJ.pc:eJ→Fin 4
 | .n1=>1
 | .n2=>2
 | .c _=>0
 | .r _=>3
def IK:eJ→ Set (Fin 7)
 | .n1=>Set.range eE
 | .n2=>Set.range eE
 | .c J=>e1 '' (J:Set (Fin 5))
 | .r J=>e2 '' (J:Set (Fin 4))
def VK (t aA:ℝ) (V:Fin 4→ Set C₂):eJ→ Set C₂
 | .n1=>V 1
 | .n2=>V 2
 | .c J=>V 0∩{z | OMA.af.aa (z 0)∈Ch (nC t) aA J}
 | .r J=>V 3∩{z | ak z∈Ch (nR t) aA J}
lemma gG {t aA:ℝ} {V:Fin 4→ Set C₂}:∀k:eJ,VK t aA V k⊆V k.pc
 | .n1 | .n2=>fun _ h=>h
 | .c _ | .r _=>fun _ h=>h.1
lemma js {m:ℕ} {nn:Fin m→Fin 3→ℝ} (f8:∀i j,bt m i j→lz (nn j) (nn i)=0)
   (bJ:∀i j,i≠j→¬bt m i j→lz (nn i) (nn j)< -1) (i j:Fin m) (h:i≠j):
   lz (nn i) (nn j)≤0:=by
 by_cases ha:bt m i j
 · rw[dg,f8 i j ha]
 · linarith[bJ i j h ha]
lemma nS [MulAction W7 complexBall] {m:ℕ} [NeZero m] {nn:Fin m→Fin 3→ℝ} (hn:∀i,lz (nn i) (nn i)=1)
  (f8:∀i j,bt m i j→lz (nn j) (nn i)=0)
  (bJ:∀i j,i≠j→¬bt m i j→lz (nn i) (nn j)< -1) {b:ℝ} (hb:0<b):
  ∃w:ℝ,0<w∧w≤b∧∀δ,0<δ→δ≤w→∀q,lz q q=-1→(∀i,0≤lz (nn i) q) →
   ∀i k,i≠k→lz (nn i) (nn k)≠0→¬(lz (nn i) q<δ∧lz (nn k) q<δ):=by
 obtain⟨c,hc,h⟩:=exists_bound (fun i j:Fin m=>i≠j∧¬bt m i j) (fun i j=>lz (nn i) (nn j))
  (fun i j h=>bJ i j h.1 h.2)
 refine⟨min b (min 1 ((c-1)/2)),y5 hb (y5 one_pos (by linarith)),min_le_left _ _,fun δ d0 d1 q hq h0 i k hik hne ⟨a1,b1⟩=>?_⟩
 obtain⟨d2,d3⟩:=le_min_iff.mp (d1.trans (min_le_right _ _))
 have hnn:=h i k ⟨hik,fun ha=>hne (by rw[dg];exact f8 i k ha)⟩
 have a0:=h0 i
 have b0:=h0 k
 have hn':=hn k
 have hn:=hn i
 generalize nn i=n at *
 generalize nn k=n' at *
 have g:lz q q*(lz n n*lz n' n'-lz n n'^2) -
   (lz n' n'*lz n q^2+lz n n*lz n' q^2-2*lz n n'*(lz n q*lz n' q)) =
   -(q 0*(n 1*n' 2-n 2*n' 1)-q 1*(n 0*n' 2-n 2*n' 0)+q 2*(n 0*n' 1-n 1*n' 0))^2:=by
  unfold lz
  ring
 have g:=g.trans_le (neg_nonpos.mpr (vn _))
 rw[hq,hn,hn']at g
 generalize lz n n'=k at *
 have s1:=vD a0 a1.le 2
 have s2:=vD b0 b1.le 2
 have s3:lz n q*lz n' q<δ^2:=by nlinarith
 have s4:=vB s3 (by linarith:0< -k)
 have s9:(1-k)*(-k-1)<(1-k)*(2*δ^2):=by nlinarith
 have:=x8 s9 (by linarith)
 nlinarith
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ
open OMA.af (aa cR aw)
def eI (t p ε:ℝ):Set C₂:=
 Subtype.val '' eU (bn (p+3*ε/2)) bo (av (H1 t)) (av (H2 t)) (av (HE t))
def jR (t p ε:ℝ):Fin 7→ Set C₂:=
 fQ (Set.range e1) (Set.range e2) (Set.range eE) (bn (p+3*ε/2)) bo (av (H1 t))
  (av (H2 t)) (av (HE t)) (b9 e1 (K1 t)) (b9 e2 (K2 t)) (b9 eE (KE t))
lemma uU {t:ℝ} (h0:0<t) (h1:t≤1/2) {w:ℂ} (hw:normSq w<1) (a:Fin 2):
   ∃k,0<k∧lz (nC t (![0,4] a)) (aa (aw (w,0) 0))=k*lz (nR t (![0,3] a)) (ak (aw (w,0))):=by
 obtain⟨m1,m2⟩:=dm hw
 have q2:=OMA.af.bC hw
 have h2:aw (w,0) 0=((aa w 0/aa w 2:ℝ):ℂ):=by
   rw[ww]
   simp only[aw,aJ,show OMA.af.bi (aa w) 0=![0,0,0]by simp[OMA.af.bi]]
   change hom (aa w) ![0,0,0] 0/hom (aa w) ![0,0,0] 2=_
   congr 1<;>apply vo<;>simp[hom]
 have hx:=gV m1
 rw[←bg m1,m2]
 rw[h2]at hx ⊢
 obtain⟨x,hx0⟩:∃x,x=aa w 0/aa w 2:=⟨_,rfl⟩
 have hq0:aa w 0=x*aa w 2:=by rw[hx0,vx _ q2.ne']
 rw[←hx0]at hx ⊢
 rw[wQ]at hx
 obtain⟨u,j,e,hR,u0,-,-,-⟩:=dY h0 h1
 have c0:0<1-t^2:=by nlinarith
 have key:∀s:ℝ,s=1∨s=-1→∃k,0<k ∧
    lz ![s*((1+t^2)/(1-t^2)),0,-(2*t/(1-t^2))] (aa (x:ℂ)) =
     k*lz ![s*u,0,-(t*u)] (aa w):=by
   intro s hs
   have d1:0<1-x*x:=by linarith
   have d2:0<1+s*t*x:=by rcases hs with rfl | rfl<;>nlinarith
   refine⟨2*(1+s*t*x)/((1-t^2)*(1-x*x))/(u*aa w 2),by positivity,?_⟩
   have hs2:s^2=1:=by rcases hs with rfl | rfl<;>norm_num
   have e:lz ![s*u,0,-(t*u)] (aa w)=u*aa w 2*(s*x+t):=by
    simp only[lz,vU,wq,Matrix.cons_val,hq0]
    ring
   rw[e,←v9,vx _ (by positivity),show lz ![s*((1+t^2)/(1-t^2)),0,-(2*t/(1-t^2))]
    (aa (x:ℂ))=s*((1+t^2)/(1-t^2))*(2*x/(1-x*x)) +
     2*t/(1-t^2)*((1+x*x)/(1-x*x))by simp[lz,aa,wQ]]
   field_simp
   linear_combination (-(t*x^2*(1-x^2)⁻¹))*hs2
 fin_cases a
 · simpa[nC,hR]using key (-1) (Or.inr rfl)
 · simpa[nC,hR]using key 1 (Or.inl rfl)
variable [MulAction W7 complexBall]
structure Cx (t aA e1' r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ)
  (εc:W7 →* ℤˣ) (S:C₂→ C₂):Prop where
 h0:0<t
 h1:t≤1/2
 ag:aI t
 N:au e1' r p ε χ σ g1 g2
 aW:∀z∈complexBall,-(p+3*ε/2)≤ah z→∀i:Fin 5,i≠0→i≠4→0<lz (nC t i) (aa (z 0))
 aX:∀z∈complexBall,Tw (ak z)<1/2→∀i:Fin 4,i≠0→i≠3→0<lz (nR t i) (ak z)
 Fo:bw r7 ai (eI t p ε) (jR t p ε) I4 (V4 r p ε χ σ)
 T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2) (bm χ g1 g2) S
 cD:0<aA
 sC:∀q,lz q q=-1→(∀i,0≤lz (nC t i) q)→∀i k,i≠k→lz (nC t i) (nC t k)≠0 →
  ¬(lz (nC t i) q<aA∧lz (nC t k) q<aA)
 lE:∀q,lz q q=-1→(∀i,0≤lz (nR t i) q)→∀i k,i≠k→lz (nR t i) (nR t k)≠0 →
  ¬(lz (nR t i) q<aA∧lz (nR t k) q<aA)
variable {t aA e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ} {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {εc:W7 →* ℤˣ}
 {S:C₂→ C₂} (X:Cx t aA e1' r p ε χ σ g1 g2 εc S) {z:C₂}
include X
lemma Cx.qd (hz:z∈V4 r p ε χ σ 3) (a:Fin 2):
  ∃k,0<k∧lz (nC t (![0,4] a)) (aa (S z 0))=k*lz (nR t (![0,3] a)) (ak (S z)):=by
 rw[show S z=aw (cR z,0)from X.T.bR 3 z hz]
 exact uU X.h0 X.h1 (bP _ hz.2).2 a
lemma Cx.S0 (hz:z∈V4 r p ε χ σ 0):S z 0=z 0:=X.T.iM (k:=0) hz
lemma Cx.S3 (hz:z∈V4 r p ε χ σ 3):ak (S z)=ak z:=by
 rw[←bg (X.T.fN hz.1).1,show cR (S z)=cR z from X.T.iM (k:=3) hz,bg hz.1]
lemma Cx.lf (hz:z∈V4 r p ε χ σ 3):¬ah z≤-(p+3*ε/2):=fun h=>by
 have:=(bP _ hz.2).1
 rw[bg hz.1]at this
 linarith[X.N.gW hz.1 (by linarith[X.N.br])]
lemma Cx.lg (hz:z∈V4 r p ε χ σ 0):¬1/2≤Tw (ak z):=fun h=>by
 linarith[X.N.gW hz.1 (ct _ hz.2).1]
lemma Cx.mf (hz:z∈V4 r p ε χ σ 0):S z∈eI t p ε↔∀i,0≤lz (nC t i) (aa (z 0)):=by
 have hs:=X.T.ft (k:=0) hz
 rw[←X.S0 hz]
 constructor
 · rintro⟨⟨s,hsb⟩,(⟨h2,-⟩ | ⟨h2,h3⟩) | ⟨-,h3⟩,rfl⟩ i
   · exact vH.mp (h2 i)
   · rcases eq_or_ne i 0 with rfl | i0
     · exact vH.mp (h2 0)
     rcases eq_or_ne i 4 with rfl | i4
     · exact vH.mp (h2 1)
     exact(X.aW _ hsb (vY.mp fun h=>h3 (Or.inl h)).le i i0 i4).le
   · exact absurd h3 (X.lg hs)
 · intro hl
   refine⟨⟨S z,hs.1⟩,?_,rfl⟩
   rcases xK (ah (S z)) (-(p+3*ε/2))with h | h
   · exact Or.inl (Or.inl ⟨fun i=>vH.mpr (hl i),h⟩)
   · exact Or.inl (Or.inr ⟨fun i=>vH.mpr (hl _),fun h'=>h'.elim (vY.mpr h) (X.lg hs)⟩)
lemma Cx.mg (hz:z∈V4 r p ε χ σ 3):S z∈eI t p ε↔∀i,0≤lz (nR t i) (ak z):=by
 have hs:=X.T.ft (k:=3) hz
 have w:=X.qd hz
 rw[←X.S3 hz]
 constructor
 · rintro⟨⟨s,hsb⟩,(⟨-,h3⟩ | ⟨h2,h3⟩) | ⟨h2,-⟩,rfl⟩ i
   · exact absurd h3 (X.lf hs)
   · have g:∀a:Fin 2,0≤lz (nR t (![0,3] a)) (ak (S z)):=fun a=>by
       obtain⟨k,k0,h⟩:=w a
       have h6:0≤lz (nC t (![0,4] a)) (aa (S z 0)):=vH.mp (h2 a)
       rw[h]at h6
       exact vz h6 k0
     rcases eq_or_ne i 0 with rfl | i0
     · exact g 0
     rcases eq_or_ne i 3 with rfl | i3
     · exact g 1
     exact(X.aX _ hsb (vY.mp fun h=>h3 (Or.inr h)) i i0 i3).le
   · exact vH.mp (h2 i)
 · intro hl
   refine⟨⟨S z,hs.1⟩,?_,rfl⟩
   rcases xK (1/2) (Tw (ak (S z)))with h | h
   · exact Or.inr ⟨fun i=>vH.mpr (hl i),h⟩
   · refine Or.inl (Or.inr ⟨fun i hi=>?_,fun h'=>h'.elim (X.lf hs) (vY.mpr h)⟩)
     obtain⟨k,k0,h⟩:=w i
     exact absurd hi (vH.mpr ((mul_nonneg k0.le (hl _)).trans_eq h.symm))
lemma Cx.cover:∀l,∀z∈V4 r p ε χ σ l,S z∈eI t p ε →
  ∃k:eJ,k.pc=l∧z∈VK t aA (V4 r p ε χ σ) k
 | 0,z,hz,h=>by
  have hl:=(X.mf hz).mp h
  obtain⟨J,hJ⟩:=mb hl (X.sC _ (ms ⟨z,hz.1⟩).1 hl) X.cD
  exact⟨.c J,rfl,hz,hJ⟩
 | 1,z,hz,h=>⟨.n1,rfl,hz⟩
 | 2,z,hz,h=>⟨.n2,rfl,hz⟩
 | 3,z,hz,h=>by
  have hl:=(X.mg hz).mp h
  obtain⟨J,hJ⟩:=mb hl (X.lE _ (lr ⟨z,hz.1⟩).1 hl) X.cD
  exact⟨.r J,rfl,hz,hJ⟩
lemma Cx.aC (i:Fin 5) (z) (hz:z∈V4 r p ε χ σ 0):ai (r7 (e1 i)) z∈V4 r p ε χ σ 0 ∧
  aa (ai (r7 (e1 i)) z 0)=aD (nC t i) (aa (z 0)):=
 ⟨X.Fo.cZ 0 _ ⟨i,rfl⟩ z hz,by rw[b8 _ hz.1];exact kd X.h0 X.h1 X.ag i ⟨z,hz.1⟩⟩
lemma Cx.aR (i:Fin 4) (z) (hz:z∈V4 r p ε χ σ 3):ai (r7 (e2 i)) z∈V4 r p ε χ σ 3 ∧
  ak (ai (r7 (e2 i)) z)=aD (nR t i) (ak z):=
 ⟨X.Fo.cZ 3 _ ⟨i,rfl⟩ z hz,by rw[b8 _ hz.1];exact iH X.h0 X.h1 X.ag i ⟨z,hz.1⟩⟩
lemma Cx.fold:bw r7 ai {z | z∈complexBall∧S z∈eI t p ε} (fun i=>{z | S z∈jR t p ε i}) IK
   (VK t aA (V4 r p ε χ σ)):=by
 have Fo:=X.Fo
 have T:=X.T
 have hnC:=bk X.h0 X.h1
 have hnR:=bA X.h0 X.h1
 have leC:=js (ee X.h0 X.h1) (fC X.h0 X.h1)
 have leR:=js (f6 X.h0 X.h1) (gT X.h0 X.h1)
 have d:∀l,∀z∈V4 r p ε χ σ l,∃w∈Subgroup.closure (r7 '' I4 l),
     ai w z∈{z | z∈complexBall∧S z∈eI t p ε}:=fun l z hz=>by
   obtain⟨w,hw,h⟩:=Fo.desc l (S z) (T.ft hz)
   exact⟨w,hw,Fo.bl w z (Fo.aO l hz),by rw[T.S_equiv w z (Fo.aO l hz)];exact h⟩
 refine⟨Fo.eD,Fo.bl,Fo.ρ_one,Fo.ρ_mul,fun z hz=>?_,?_,?_,?_,
   fun k=>(gG k).trans (Fo.aO _),?_,?_⟩
 · obtain⟨w,hw⟩:=Fo.cN (S z) (T.fN hz).1
   exact⟨w,Fo.bl w z hz,by rw[T.S_equiv w z hz];exact hw⟩
 · rintro f ⟨hf,hf'⟩ w ⟨-,hw⟩
   rw[T.S_equiv w f hf]at hw
   exact Fo.fb _ hf' w hw
 · rintro(_ | _ | J | J) z hz
   · exact d 1 z hz
   · exact d 2 z hz
   · obtain⟨w,hw,a,b⟩:=mc hnC leC (Fo.aO 0) (fun z=>aa (z 0)) X.aC hz.1 hz.2
     exact⟨w,hw,a.1,(X.mf a).mpr b⟩
   · obtain⟨w,hw,a,b⟩:=mc hnR leR (Fo.aO 3) ak X.aR hz.1 hz.2
     exact⟨w,hw,a.1,(X.mg a).mpr b⟩
 · rintro z ⟨hz,hs⟩
   obtain⟨l,hl⟩:=wo.mp (Fo.fk hs)
   obtain⟨k,-,h⟩:=X.cover l z (T.jY l z hz hl) hs
   exact wo.mpr ⟨k,h⟩
 · rintro(_ | _ | J | J) i hi z hz
   · exact Fo.cZ 1 i hi z hz
   · exact Fo.cZ 2 i hi z hz
   · obtain⟨i,hi,rfl⟩:=hi
     obtain⟨a,b⟩:=X.aC i z hz.1
     exact⟨a,by change aa (ai (r7 (e1 i)) z 0)∈Ch (nC t) aA J;rw[b];exact gw hnC hz.2 hi⟩
   · obtain⟨i,hi,rfl⟩:=hi
     obtain⟨a,b⟩:=X.aR i z hz.1
     exact⟨a,by change ak (ai (r7 (e2 i)) z)∈Ch (nR t) aA J;rw[b];exact gw hnR hz.2 hi⟩
 · refine fun k j hj=>yd.mpr ?_
   rintro z ⟨hz,hzb⟩
   have old:∀l:Fin 4,z∈V4 r p ε χ σ l→j∉I4 l→False:=fun l hl hj' =>
     yd.mp (Fo.ka l j hj') (S z) ⟨T.ft hl,hzb⟩
   rcases k with _ | _ | J | J
   · exact old 1 hz hj
   · exact old 2 hz hj
   · obtain⟨⟨s,hsb⟩,hsF,he⟩:=hzb
     obtain rfl:s=S z:=he
     have pos:∀i,e1 i=j→0<lz (nC t i) (aa (S z 0)):=fun i hi=>by
       rw[X.S0 hz.1]
       exact fh leC hz.2 fun h=>hj ⟨i,h,hi⟩
     rcases hsF with⟨-,-,-,i,hi,hK⟩ | ⟨-,-,h2,-⟩ | ⟨-,-,-,i,hi,hK⟩
     · exact(pos i hi).ne' hK
     · exact X.lg (T.ft (k:=0) hz.1) h2
     · exact(pos (![0,4] i) (by rw[←kE,hi])).ne' hK
   · obtain⟨⟨s,hsb⟩,hsF,he⟩:=hzb
     obtain rfl:s=S z:=he
     have pos:∀i,e2 i=j→0<lz (nR t i) (ak (S z)):=fun i hi=>by
       rw[X.S3 hz.1]
       exact fh leR hz.2 fun h=>hj ⟨i,h,hi⟩
     rcases hsF with⟨-,-,h2,-⟩ | ⟨-,-,-,i,hi,hK⟩ | ⟨-,-,-,i,hi,hK⟩
     · exact X.lf (T.ft (k:=3) hz.1) h2
     · exact(pos i hi).ne' hK
     · obtain⟨k,k0,h⟩:=X.qd hz.1 i
       exact((mul_pos k0 (pos (![0,3] i) (by rw[←iX,hi]))).trans_eq h.symm).ne' hK
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ Matrix
lemma jD (a b:ℤˣ):sR (a*b)=sR a*sR b:=by simp[sR]
lemma gk:sR 1=1:=by simp[sR]
lemma ur (a:ℤˣ):sR a*sR a=1:=by rw[←jD,xE,gk]
lemma qD {L:C₂ →L[ℝ] C₂} (s:ℝ) (e:ℂ):J2 L ((s:ℂ)*e)=(s:ℂ)*J2 L e:=by
 rw[J2,show(![(s:ℂ)*e,0]:C₂)=s•![e,0]by ext i;fin_cases i<;>simp,map_smul]
 simp[J2,dx]
 ring
def df:C₂ →L[ℝ] C₂:=
 ContinuousLinearMap.pi fun i=>(Complex.conjCLE:ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)
lemma kq (z:C₂):df z=pre true z:=by
 ext i
 simp[df,pre]
lemma kK {f g:C₂→ C₂} (h:∀y∈complexBall,f y=g y) {z:C₂} (hz:z∈complexBall):
  fderiv ℝ f z=fderiv ℝ g z:=
 (vC (isOpen_ball.mem_nhds hz) h).fderiv_eq
lemma gL {M:M3} (hM:Mᴴ*H*M=H) (par:Bool) {z:C₂} (hz:z∈complexBall) (v:C₂):
  fderiv ℝ (aE M par) z v=fderiv ℂ (proj M) (pre par z) (pre par v):=by
 have hd:DifferentiableAt ℂ (proj M) (pre par z):=
  ((jA hM).differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds (e8 par hz))
 obtain⟨P,hP⟩:∃P:C₂ →L[ℝ] C₂,⇑P=pre par:=by
  cases par
  · exact⟨.id ℝ C₂,by ext;simp[pre]⟩
  · exact⟨df,funext kq⟩
 rw[show aE M par=proj M∘P by rw[hP];rfl]
 rw[←hP]at hd ⊢
 rw[wJ z (hd.restrictScalars ℝ) P.differentiableAt,P.fderiv,hd.fderiv_restrictScalars ℝ]
 rfl
lemma qB {L L':C₂ →L[ℝ] C₂} {G:C₂ →L[ℂ] C₂} {par:Bool} (h:∀v,L v=G (pre par v)) (e:ℂ):
  J2 (L.comp L') e=J2 L (J2 L' e):=by
 have k:∀v,G v=v 0•G ![1,0]+v 1•G ![0,1]:=fun v=>by
  rw[←map_smul,←map_smul,←map_add]
  congr 1
  ext i
  fin_cases i<;>simp
 simp only[J2,vV,h]
 generalize L' ![e,0]=a
 generalize L' ![0,1]=b
 rw[k (pre par a),k (pre par b),k (pre par ![dx a b,0]),k (pre par ![0,1])]
 cases par<;>simp[dx,pre]<;>ring
section
variable [MulAction W7 complexBall] {t:ℝ}
lemma fE (h0:0<t) (h1:t≤1/2) (ag:aI t) (w:W7) {z:C₂} (hz:z∈complexBall):
  DifferentiableAt ℝ (ai w) z:=
 ((fa h0 h1 ag w).differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)
lemma kO {z:C₂} (hz:z∈complexBall):fderiv ℝ (ai (1:W7)) z=ContinuousLinearMap.id ℝ C₂:=by
 rw[kK (g:=id) ii hz,fderiv_id]
lemma kN (h0:0<t) (h1:t≤1/2) (ag:aI t) (w w':W7) {z:C₂} (hz:z∈complexBall):
  fderiv ℝ (ai (w*w')) z=(fderiv ℝ (ai w) (ai w' z)).comp (fderiv ℝ (ai w') z):=by
 rw[kK (g:=ai w∘ ai w') (ig w w') hz,
  wJ z (fE h0 h1 ag w (ic w' z hz)) (fE h0 h1 ag w' hz)]
def LV (ch:W7 →* ℤˣ) (S:C₂→ C₂) (w:W7) (z e:C₂):C₂:=
 sR (ch w)•fderiv ℝ (ai w) (S z) e
def LF (ch:W7 →* ℤˣ) (S:C₂→ C₂) (w:W7) (z:C₂) (e:ℂ):ℂ:=
 (sR (ch w):ℂ)*J2 (fderiv ℝ (ai w) (S z)) e
variable {S:C₂→ C₂} (ch:W7 →* ℤˣ)
lemma iD (hS:∀z∈complexBall,S z∈complexBall):∀z∈complexBall,∀e,LV ch S 1 z e=e:=by
 intro z hz e
 simp[LV,kO (hS z hz),gk]
lemma ml (hS:∀z∈complexBall,S z∈complexBall):∀z∈complexBall,∀e,LF ch S 1 z e=e:=by
 intro z hz e
 simp[LF,kO (hS z hz),gk,J2,dx]
lemma iC (h0:0<t) (h1:t≤1/2) (ag:aI t) (hS:∀z∈complexBall,S z∈complexBall)
  (hSe:∀w,∀z∈complexBall,S (ai w z)=ai w (S z)):
  ∀w w',∀z∈complexBall,∀e,LV ch S (w*w') z e= LV ch S w (ai w' z) (LV ch S w' z e):=by
 intro w w' z hz e
 unfold LV
 rw[kN h0 h1 ag w w' (hS z hz),hSe w' z hz,map_mul,jD,map_smul,mul_smul]
 rfl
lemma mj (h0:0<t) (h1:t≤1/2) (ag:aI t) (hS:∀z∈complexBall,S z∈complexBall)
  (hSe:∀w,∀z∈complexBall,S (ai w z)=ai w (S z)):
  ∀w w',∀z∈complexBall,∀e,LF ch S (w*w') z e= LF ch S w (ai w' z) (LF ch S w' z e):=by
 intro w w' z hz e
 obtain⟨M,par,hM,-,he⟩:=ie h0 h1 ag w
 have hy:=ic w' _ (hS z hz)
 unfold LF
 rw[kN h0 h1 ag w w' (hS z hz),hSe w' z hz,map_mul,jD,
  qB fun v=>(by rw[kK he hy];exact gL hM par hy v),qD]
 push_cast
 ring
lemma kL (h0:0<t) (h1:t≤1/2) (ag:aI t) (hS:∀z∈complexBall,S z∈complexBall)
  (hSs:ContDiffOn ℝ ∞ S complexBall) (w:W7) {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f:E→ C₂} (hf:ContDiff ℝ ∞ f):
  ContDiffOn ℝ ∞ (fun p:C₂×E=>fderiv ℝ (ai w) (S p.1) (f p.2)) (complexBall×ˢ Set.univ):=by
 have h2:ContDiffOn ℝ ∞ (fderiv ℝ (ai w)) complexBall:=
  (fa h0 h1 ag w).fderiv_of_isOpen isOpen_ball (by simp)
 have h3:ContDiffOn ℝ ∞ (fun p:C₂×E=>S p.1) (complexBall×ˢ Set.univ):=
  hSs.comp contDiff_fst.contDiffOn fun p hp=>hp.1
 exact(h2.comp h3 fun p hp=>hS _ hp.1).clm_apply (hf.comp contDiff_snd).contDiffOn
lemma mm (h0:0<t) (h1:t≤1/2) (ag:aI t) (hS:∀z∈complexBall,S z∈complexBall)
  (hSs:ContDiffOn ℝ ∞ S complexBall) (w:W7):
  ContDiffOn ℝ ∞ (fun p:C₂×C₂=>LV ch S w p.1 p.2) (complexBall×ˢ Set.univ):=
 (kL h0 h1 ag hS hSs w contDiff_id).const_smul _
lemma qG (h0:0<t) (h1:t≤1/2) (ag:aI t) (hS:∀z∈complexBall,S z∈complexBall)
  (hSs:ContDiffOn ℝ ∞ S complexBall) (w:W7):
  ContDiffOn ℝ ∞ (fun p:C₂× ℂ=>LF ch S w p.1 p.2) (complexBall×ˢ Set.univ):=by
 have f1:ContDiff ℝ ∞ (fun e:ℂ=>(![e,0]:C₂)):=by
  refine contDiff_pi.mpr fun i=>?_
  fin_cases i
  · exact contDiff_id
  · exact wI
 have a:=kL h0 h1 ag hS hSs w f1
 have b:=kL h0 h1 ag hS hSs w (wI (c:=(![0,1]:C₂)) (E:=ℂ))
 have a':=fun i=>(xx.mp a) i
 have b':=fun i=>(xx.mp b) i
 unfold LF J2 dx
 exact vu.mul (((a' 0).mul (b' 1)).sub ((a' 1).mul (b' 0)))
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ
def ba (z:C₂):ℂ:=
 ((sqrt (1+ah z^2)*sqrt (1-(nl z).re^2):ℝ):ℂ)/aq (nx z) (ah z)
def uG (r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ) (uc uR:ℂ→ℂ)
  (l:Fin 4) (z:C₂):C₂:=
 fderiv ℝ (ar χ g1 g2 l) (c4 r p ε χ σ l z) (uh uc uR l (c4 r p ε χ σ l z))
def NG (r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ) (S:C₂→ C₂)
  (uc nu uR:ℂ→ℂ):Fin 4→ C₂→ C₂:=
 ![fun z=>![0,nu (z 0)],fun z=>![0,I*ba (S z)],fun z=>![0,I*ba (S z)],
  fun z=>-I•uG r p ε χ σ g1 g2 uc uR 3 z]
def FG (S:C₂→ C₂) (uc nu:ℂ→ℂ):Fin 4→ C₂→ℂ:=
 ![fun z=>uc (z 0)*nu (z 0),fun z=>ba (S z)^3,fun z=>ba (S z)^3,
  fun z=>((1/OMA.af.aa (OMA.af.cR z) 2^3:ℝ):ℂ)]
structure iE {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction W7 complexBall]
  (V:eJ→ Set C₂) (Λ:W7→ C₂→E→E) (g:Fin 4→ C₂→E):Prop where
 sm:∀k,ContDiffOn ℝ ∞ (g k.pc) (V k)
 eqv:∀k,∀i∈IK k,∀z∈V k,g k.pc (ai (r7 i) z)=Λ (r7 i) z (g k.pc z)
 ov:∀k l,∀z∈V k,z∈V l→ g k.pc z=g l.pc z
section
variable [MulAction W7 complexBall] {t aA:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {εc:W7 →* ℤˣ} {S:C₂→ C₂}
lemma tm {z:C₂} (hz:z∈complexBall):ba z≠0:=by
 have h1:0<sqrt (1+ah z^2):=vG.mpr (by positivity)
 have h2:0<sqrt (1-(nl z).re^2):=vG.mpr (fT hz).2
 exact div_ne_zero (vM.mpr (mul_pos h1 h2).ne') (bY _ _)
lemma qZ (T:∀l,IsOpen (V4 r p ε χ σ l)):∀k,IsOpen (VK t aA (V4 r p ε χ σ) k)
 | .n1=>T 1
 | .n2=>T 2
 | .c J=>((wb.mpr (continuous_pi fun j=>mr j)).mono
  fun z (hz:z∈V4 r p ε χ σ 0)=>hz.1).isOpen_inter_preimage (T 0) (md J)
 | .r J=>((wb.mpr (continuous_pi fun j=>pl j)).mono
  fun z (hz:z∈V4 r p ε χ σ 3)=>hz.1).isOpen_inter_preimage (T 3) (md J)
lemma sh (h0:0<t) (h1:t≤1/2) (ag:aI t) {Fd:Set C₂} {Hb:Fin 7→ Set C₂}
   {uc nu uR:ℂ→ℂ}
   (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
    (bm χ g1 g2) S)
   (Ff:bw r7 ai {z | z∈complexBall∧S z∈Fd} Hb IK (VK t aA (V4 r p ε χ σ)))
   (cs:∀l,∀z∈V4 r p ε χ σ l,S z∈Fd→∃k:eJ,k.pc=l∧z∈VK t aA (V4 r p ε χ σ) k)
   {χu χN χF:W7 →* ℤˣ} (hu:∀i,χu (r7 i)=cO i) (hN:∀i,χN (r7 i)=cV i)
   (hF:∀i,χF (r7 i)=dG i)
   (Lu:iE (VK t aA (V4 r p ε χ σ)) (LV χu S) (uG r p ε χ σ g1 g2 uc uR))
   (LN:iE (VK t aA (V4 r p ε χ σ)) (LV χN S) (NG r p ε χ σ g1 g2 S uc nu uR))
   (LF':iE (VK t aA (V4 r p ε χ σ)) (LF χF S) (FG S uc nu))
   (hv:∀l,∀z∈V4 r p ε χ σ l,S z=z→ fderiv ℝ S z (NG r p ε χ σ g1 g2 S uc nu uR l z)=0):
   ∃u N F,iw t Fd (V4 r p ε χ σ) (O4 r p ε) (ar χ g1 g2) S χu χN χF uc nu uR u N F:=by
 have Sm:∀z∈complexBall,S z∈complexBall:=fun z hz=>(T.fN hz).1
 have Vo:=qZ (t:=t) (aA:=aA) T.cw
 obtain⟨u,u1,u2,u3⟩:=Ff.kR (fa h0 h1 ag) Vo (LV χu S) (iD χu Sm)
   (iC χu h0 h1 ag Sm T.S_equiv) (mm χu h0 h1 ag Sm T.fq) (fun k=>uG r p ε χ σ g1 g2 uc uR k.pc)
   Lu.sm Lu.eqv Lu.ov
 obtain⟨N,N1,N2,N3⟩:=Ff.kR (fa h0 h1 ag) Vo (LV χN S) (iD χN Sm)
   (iC χN h0 h1 ag Sm T.S_equiv) (mm χN h0 h1 ag Sm T.fq)
   (fun k=>NG r p ε χ σ g1 g2 S uc nu uR k.pc) LN.sm LN.eqv LN.ov
 obtain⟨F,F1,F2,F3⟩:=Ff.kR (fa h0 h1 ag) Vo (LF χF S) (ml χF Sm)
   (mj χF h0 h1 ag Sm T.S_equiv) (qG χF h0 h1 ag Sm T.fq) (fun k=>FG S uc nu k.pc)
   LF'.sm LF'.eqv LF'.ov
 have nb:∀l,∀ζ∈O4 r p ε l,ar χ g1 g2 l ζ∈Fd→∀ᶠ ξ in nhds ζ,c4 r p ε χ σ l (ar χ g1 g2 l ξ)=ξ ∧
    u (ar χ g1 g2 l ξ)=uG r p ε χ σ g1 g2 uc uR l (ar χ g1 g2 l ξ) ∧
    N (ar χ g1 g2 l ξ)=NG r p ε χ σ g1 g2 S uc nu uR l (ar χ g1 g2 l ξ) ∧
    F (ar χ g1 g2 l ξ)=FG S uc nu l (ar χ g1 g2 l ξ):=by
   intro l ζ hζ hF'
   obtain⟨k,rfl,hz⟩:=cs l _ (T.be l ζ hζ) (by rwa[T.jZ hζ])
   have o:=(T.bQ k.pc).mem_nhds hζ
   filter_upwards [o,((T.cH k.pc).continuousOn.continuousAt o).preimage_mem_nhds ((Vo k).mem_nhds hz)]
    with ξ h2 hk
   exact⟨T.bH _ ξ h2,u2 k _ hk,N2 k _ hk,F2 k _ hk⟩
 refine⟨u,N,F,hu,hN,hF,u1,N1,F1,fun w z hz hs=>?_,fun w z hz hs=>?_,fun w z hz hs=>?_,?_,?_,?_,
   ?_,?_,?_,?_⟩
 · simpa only[LV,hs]using u3 w z hz
 · simpa only[LV,hs]using N3 w z hz
 · simpa only[LF,hs]using F3 w z hz
 · intro z hz hs
   obtain⟨w,k,hk⟩:=Ff.gh hz
   have hy:=ic w z hz
   have hys:S (ai w z)=ai w z:=by rw[T.S_equiv w z hz,hs]
   have a1:=hv k.pc _ (gG k hk) hys
   have a3:=N3 w z hz
   rw[LV,hs]at a3
   rw[←N2 k _ hk,a3,map_smul]at a1
   have a1:=(smul_eq_zero.mp a1).resolve_left fun h=>by simpa[h]using ur (χN w)
   have dS:∀y∈complexBall,DifferentiableAt ℝ S y:=fun y hy=>
    (T.fq.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy)
   have a4:S∘ ai w =ᶠ[nhds z] ai w∘ S:=
    vC (isOpen_ball.mem_nhds hz) fun y hy=>T.S_equiv w y hy
   have a5:=a4.fderiv_eq (𝕜:=ℝ)
   rw[wJ z (dS _ hy) (fE h0 h1 ag w hz),
    wJ z (fE h0 h1 ag w (Sm z hz)) (dS z hz),hs]at a5
   have a6:=wu a5 (N z)
   simp only[vV,a1]at a6
   have a8:=kN h0 h1 ag w⁻¹ w hz
   rw[wD,kO hz]at a8
   simpa[←a6]using wu a8 (fderiv ℝ S z (N z))
 · intro l ζ hζ hF'
   filter_upwards [nb l ζ hζ hF']with ξ h
   rw[h.2.1,uG,h.1]
 · intro ζ hζ hF'
   filter_upwards [nb 0 ζ hζ hF']with ξ h
   exact h.2.2.1.trans (vr (fun x=>![0,nu x]) h.1)
 · intro ζ hζ hF'
   filter_upwards [nb 0 ζ hζ hF']with ξ h
   exact h.2.2.2.trans (vr (fun x=>uc x*nu x) h.1)
 · intro ζ hζ hF'
   filter_upwards [nb 3 ζ hζ hF']with ξ h
   rw[h.2.2.1]
   change -I•uG r p ε χ σ g1 g2 uc uR 3 (ar χ g1 g2 3 ξ)=_
   rw[uG,h.1]
   rfl
 · intro ζ hζ hF'
   rw[(nb 3 ζ hζ hF').self_of_nhds.2.2.2]
   have:=OMA.af.bC (gU (T.be 3 ζ hζ).1)
   exact vM.mpr (by positivity)
 · intro l hl ζ hζ hF'
   obtain⟨-,-,a2,a3⟩:=(nb l ζ hζ hF').self_of_nhds
   rw[a2,a3]
   have hne:=tm (Sm _ (T.aO l (T.be l ζ hζ)))
   have hne2:(![0,I*ba (S (ar χ g1 g2 l ζ))]:C₂)≠0:=fun h=>by simpa[hne]using wd h 1
   rcases hl with rfl | rfl<;>exact⟨hne2,xf 3 hne⟩
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ Matrix
lemma kM {M:M3} (hM:Mᴴ*H*M=H) (h01:M 0 1=0) (h21:M 2 1=0) (h10:M 1 0=0)
   (h12:M 1 2=0) {z:C₂} (hz:z∈complexBall) (v:C₂):
   M 2 0*conj (z 0)+M 2 2≠0 ∧
   fderiv ℝ (aE M true) z v =
     ![(M 0 0*M 2 2-M 0 2*M 2 0)*conj (v 0)/(M 2 0*conj (z 0)+M 2 2)^2,
      M 1 1*(conj (v 1)*(M 2 0*conj (z 0)+M 2 2) -
       conj (z 1)*(M 2 0*conj (v 0)))/(M 2 0*conj (z 0)+M 2 2)^2]:=by
 have hd:M 2 0*conj (z 0)+M 2 2≠0:=by
   have h:=eY hM (e8 true hz)
   simpa[num,pre,h21]using h
 refine⟨hd,HasDerivAt.unique (xo (0:ℝ) (f:=fun s:ℝ=>z+s•v) (by
   simpa using(((mZ hM true).differentiableOn (by simp)).differentiableAt
     (isOpen_ball.mem_nhds hz)).hasFDerivAt) (by
   simpa using((vP (0:ℝ)).smul_const v).const_add z)) ?_⟩
 have a:∀i,HasDerivAt (fun s:ℝ=>conj (z i)+(s:ℂ)*conj (v i)) (conj (v i)) 0:=by
   intro i
   simpa using(((vP (0:ℝ)).ofReal_comp).mul_const (conj (v i))).const_add (conj (z i))
 have hden:=((a 0).const_mul (M 2 0)).add_const (M 2 2)
 have hd0:M 2 0*(conj (z 0)+((0:ℝ):ℂ)*conj (v 0))+M 2 2≠0:=by simpa using hd
 refine hasDerivAt_pi.mpr fun i=>?_
 fin_cases i
 · refine(((((a 0).const_mul (M 0 0)).add_const (M 0 2)).div hden hd0).congr_of_eventuallyEq
     (.of_forall fun s=>?_)).congr_deriv ?_
   · simp[aE,proj,num,pre,h01,h21]
   · simp
     ring
 · refine((((a 1).const_mul (M 1 1)).div hden hd0).congr_of_eventuallyEq (.of_forall fun s=>?_)).congr_deriv ?_
   · simp[aE,proj,num,pre,h10,h12,h21]
   · simp
     ring
def oo:Fin 5→ℂ:=![1,I,1,I,-1]
section
variable [MulAction W7 complexBall] {t aA:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {εc:W7 →* ℤˣ} {S:C₂→ C₂}
lemma tI (i:Fin 5):conj (oo i)*oo i=1:=by
 fin_cases i<;>simp[oo]
lemma ke (h0:0<t) (h1:t≤1/2) (ag:aI t) (i:Fin 5) {z:C₂} (hz:z∈complexBall):
   ai (r7 (e1 i)) z=aE (cM (nC t i) (oo i)) true z:=by
 rw[lD ag _ hz]
 fin_cases i
 · change aE (ao (nR t 0)) true z=aE (cM (nC t 0) 1) true z
   rw[la h0 h1]
 · rfl
 · rfl
 · rfl
 · change aE (ao (nR t 3)) true z=aE (cM (nC t 4) (-1)) true z
   rw[lb h0 h1,←neg_one_smul ℂ (cM (nC t 4) (-1)),kl _ (by norm_num)]
lemma nX (h0:0<t) (h1:t≤1/2) (ag:aI t) (i:Fin 5) {ζ:ℂ} (hζ:normSq ζ<1)
   (v:C₂):
   ((nC t i 2:ℂ)*conj ζ-conj (⟨nC t i 0,nC t i 1⟩:ℂ))≠0 ∧
   ai (r7 (e1 i)) ![ζ,0] 0= OMA.af.aN (cM (nC t i) (oo i)) ζ ∧
   fderiv ℝ (ai (r7 (e1 i))) ![ζ,0] v =
     ![-conj (v 0)/((nC t i 2:ℂ)*conj ζ-conj (⟨nC t i 0,nC t i 1⟩:ℂ))^2,
      oo i*conj (v 1) /
       ((nC t i 2:ℂ)*conj ζ-conj (⟨nC t i 0,nC t i 1⟩:ℂ))]:=by
 have hz:=iZ hζ
 have hn:=bk h0 h1 i
 have hM:=iL (o:=oo i) hn (tI i)
 obtain⟨hd,hf⟩:=kM hM (by simp[cM]) (by simp[cM]) (by simp[cM]) (by simp[cM]) hz v
 have e:fderiv ℝ (ai (r7 (e1 i))) ![ζ,0]=fderiv ℝ (aE (cM (nC t i) (oo i)) true) ![ζ,0]:=
   vw (vC (isOpen_ball.mem_nhds hz) fun y hy=>
     ke h0 h1 ag i hy)
 have c20:cM (nC t i) (oo i) 2 0=(nC t i 2:ℂ):=by simp[cM]
 have c22:cM (nC t i) (oo i) 2 2=-conj (⟨nC t i 0,nC t i 1⟩:ℂ):=by simp[cM]
 have c11:cM (nC t i) (oo i) 1 1= oo i:=by simp[cM]
 have c00:cM (nC t i) (oo i) 0 0=(⟨nC t i 0,nC t i 1⟩:ℂ):=by simp[cM]
 have c02:cM (nC t i) (oo i) 0 2=-(nC t i 2:ℂ):=by simp[cM]
 have z0:(![ζ,0]:C₂) 0=ζ:=rfl
 have z1:(![ζ,0]:C₂) 1=0:=rfl
 rw[c20,c22,z0,←sub_eq_add_neg]at hd
 refine⟨hd,?_,?_⟩
 · rw[ke h0 h1 ag i hz]
   exact OMA.af.iO (by simp[cM]) (by simp[cM]) _
 · rw[e,hf,c20,c22,c11,c00,c02,z0,z1,←sub_eq_add_neg]
   have hdet:(⟨nC t i 0,nC t i 1⟩:ℂ)*-conj (⟨nC t i 0,nC t i 1⟩:ℂ)- -(nC t i 2:ℂ)*(nC t i 2:ℂ)=-1:=by
     rw[mul_neg,yC,yu]
     unfold lz at hn
     have:(nC t i 0*nC t i 0+nC t i 1*nC t i 1-nC t i 2*nC t i 2:ℝ)=1:=hn
     have h':=vr (fun x:ℝ=>(x:ℂ)) this
     push_cast at h' ⊢
     linear_combination -h'
   rw[hdet,map_zero,xJ,sub_zero]
   congr 1
   · rw[neg_one_mul]
   · congr 1
     rw[vX,←v9,mul_div_mul_right _ _ hd]
lemma pZ (uc uR:ℂ→ℂ) (z:C₂):uG r p ε χ σ g1 g2 uc uR 0 z=![uc (z 0),0]:=by
 have h:HasFDerivAt (𝕜:=ℝ) (ar χ g1 g2 0)
    (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℂ,0]:ℂ →L[ℝ] C₂) (z 0):=by
  rw[show ar χ g1 g2 0=fun ζ=>![ζ,0]from funext d9,hasFDerivAt_pi']
  intro i
  fin_cases i
  · exact y6 _
  · exact hasFDerivAt_const _ _
 change fderiv ℝ (ar χ g1 g2 0) (z 0) (uc (z 0))=_
 rw[h.fderiv]
 ext i
 fin_cases i<;>simp
lemma iF (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
  (bm χ g1 g2) S) {z:C₂} (hz:z∈V4 r p ε χ σ 0):S z=![z 0,0]:=by
 rw[T.bR 0 z hz]
 exact d9 _
lemma us (i:Fin 5):((![1,-1,-1,-1,1]:Fin 5→ℂ) i=(sR (cO (e1 i)):ℂ)) ∧
  ((![-1,1,-1,-1,-1]:Fin 5→ℂ) i=(sR (cV (e1 i)):ℂ))∧dG (e1 i)=cO (e1 i)*cV (e1 i):=by
 fin_cases i<;>refine⟨?_,?_,?_⟩<;>simp[sR,cO,cV,dG,e1]
lemma rV (h0:0<t) (h1:t≤1/2) (ag:aI t) {a:ℝ} {uc nu uR:ℂ→ℂ} (hC:dr t a uc nu)
   (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
    (bm χ g1 g2) S) {χu χN χF:W7 →* ℤˣ} (hu:∀i,χu (r7 i)=cO i) (hN:∀i,χN (r7 i)=cV i)
   (hF:∀i,χF (r7 i)=dG i) (cD:aA≤1/20) {J:Finset (Fin 5)} {i:Fin 5} (hi:i∈J) {z:C₂}
   (hz:z∈VK t aA (V4 r p ε χ σ) (.c J)):
   uG r p ε χ σ g1 g2 uc uR 0 (ai (r7 (e1 i)) z)= LV χu S (r7 (e1 i)) z (uG r p ε χ σ g1 g2 uc uR 0 z) ∧
   NG r p ε χ σ g1 g2 S uc nu uR 0 (ai (r7 (e1 i)) z) =
    LV χN S (r7 (e1 i)) z (NG r p ε χ σ g1 g2 S uc nu uR 0 z) ∧
   FG S uc nu 0 (ai (r7 (e1 i)) z)= LF χF S (r7 (e1 i)) z (FG S uc nu 0 z):=by
 have hb:z∈complexBall:=hz.1.1
 have hζ:=gV hb
 have hw: |lz (nC t i) (OMA.af.aa (z 0))| ≤1/20:=(hz.2.1 i hi).le.trans cD
 have c0:ai (r7 (e1 i)) z 0= OMA.af.aN (cM (nC t i) (oo i)) (z 0):=by
   rw[ke h0 h1 ag i hb]
   exact OMA.af.iO (by simp[cM]) (by simp[cM]) _
 have a1:=hC.uO i (z 0) hζ hw
 have a2:=hC.tC i (z 0) hζ hw
 change uc (OMA.af.aN (cM (nC t i) (oo i)) (z 0))=_ at a1
 change nu (OMA.af.aN (cM (nC t i) (oo i)) (z 0))=![-1,1,-1,-1,-1] i*oo i*_/_ at a2
 rw[←c0]at a1 a2
 obtain⟨s1,s2,s3⟩:=us i
 rw[s1]at a1
 rw[s2]at a2
 have fd:=fun v=>(nX h0 h1 ag i hζ v).2.2
 have hd:=(nX h0 h1 ag i hζ 0).1
 refine⟨?_,?_,?_⟩
 · rw[pZ,pZ,a1]
   unfold LV
   rw[iF T hz.1,fd,hu]
   ext k
   fin_cases k<;>simp
 · change ![0,nu (ai (r7 (e1 i)) z 0)]= LV χN S (r7 (e1 i)) z ![0,nu (z 0)]
   rw[a2]
   unfold LV
   rw[iF T hz.1,fd,hN]
   ext k
   fin_cases k<;>simp
   ring
 · change uc (ai (r7 (e1 i)) z 0)*nu (ai (r7 (e1 i)) z 0)= LF χF S (r7 (e1 i)) z (uc (z 0)*nu (z 0))
   rw[a1,a2]
   unfold LF J2 dx
   rw[iF T hz.1,fd,fd,hF,s3,jD]
   simp only[vU,wq,map_zero,map_one,map_mul]
   push_cast
   field_simp
   ring
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ Matrix
lemma qE {M:M3} (hM:Mᴴ*H*M=H) (par:Bool) {z:C₂} (hz:z∈complexBall)
  (hr:pre par z=z) (x:ℝ):
  J2 (fderiv ℝ (aE M par) z) (x:ℂ)=M.det/num M 2 z^3*x:=by
 have h1:=rN (M:=M) (z:=z) (eY hM hz)
 have e:pre par (![(x:ℂ),0]:C₂)=(x:ℂ)•Pi.single 0 1∧pre par (![0,1]:C₂)=Pi.single 1 1:=by
  constructor<;>ext i<;>cases par<;>fin_cases i<;>simp[pre]
 rw[J2,gL hM par hz,gL hM par hz,e.1,e.2,hr,map_smul,←h1,←wA,
  w7]
 simp only[xC,←Pi.single_apply,yq,dx,Pi.smul_apply,yk]
 ring
section
variable [MulAction W7 complexBall] {t aA:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {εc:W7 →* ℤˣ} {S:C₂→ C₂}
lemma nJ (h0:0<t) (h1:t≤1/2) (ag:aI t) {uc uR:ℂ→ℂ} {ch:W7 →* ℤˣ}
  (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S) {l:Fin 4} {g:W7} {z:C₂} (hz:z∈V4 r p ε χ σ l) (hgz:ai g z∈V4 r p ε χ σ l)
  {τ:ℂ→ℂ} (hc:c4 r p ε χ σ l (ai g z)=τ (c4 r p ε χ σ l z))
  (hφ:∀ζ∈O4 r p ε l,ar χ g1 g2 l (τ ζ)=ai g (ar χ g1 g2 l ζ))
  (hτ:DifferentiableAt ℝ τ (c4 r p ε χ σ l z)) {s:ℝ} (hs:sR (ch g)=s)
  (huh:uh uc uR l (τ (c4 r p ε χ σ l z)) =
   s•fderiv ℝ τ (c4 r p ε χ σ l z) (uh uc uR l (c4 r p ε χ σ l z))):
  uG r p ε χ σ g1 g2 uc uR l (ai g z)= LV ch S g z (uG r p ε χ σ g1 g2 uc uR l z):=by
 have o1:=T.aY l z hz
 have o2:=T.aY l _ hgz
 rw[hc]at o2
 have dφ:∀ζ∈O4 r p ε l,DifferentiableAt ℝ (ar χ g1 g2 l) ζ:=fun ζ hζ=>
  ((T.cH l).differentiableOn (by simp)).differentiableAt ((T.bQ l).mem_nhds hζ)
 have h2:=(vC ((T.bQ l).mem_nhds o1) hφ:
  ar χ g1 g2 l∘τ =ᶠ[_] ai g∘ar χ g1 g2 l).fderiv_eq (𝕜:=ℝ)
 rw[wJ _ (dφ _ o2) hτ,wJ _ (fE h0 h1 ag g (T.aO l (T.be l _ o1))) (dφ _ o1)]at h2
 have h3:=wu h2 (uh uc uR l (c4 r p ε χ σ l z))
 simp only[vV]at h3
 unfold uG LV
 rw[hc,huh,map_smul,h3,hs,T.bR l z hz]
lemma ut (i:Fin 4):((![1,-1,-1,1]:Fin 4→ℝ) i=sR (cO (e2 i))) ∧
  sR (dG (e2 i))=-1∧(gp (e2 i)=true→sR (cV (e2 i))=-sR (cO (e2 i))) ∧
  (gp (e2 i)=false→sR (cV (e2 i))=sR (cO (e2 i))):=by
 fin_cases i<;>refine⟨?_,?_,?_,?_⟩<;>simp[sR,cO,cV,dG,e2,gp]
lemma jJ (w:ℂ):OMA.af.aw (w,0)=aJ (OMA.af.aa w) ![0,0,0]:=by
 simp[OMA.af.aw,OMA.af.bi]
lemma l5 (par:Bool) (w:ℂ):pre par (OMA.af.aw (w,0))= OMA.af.aw (w,0):=by
 cases par with
 | false=>simp[pre]
 | true=>
  rw[jJ]
  ext i
  have h1:∀i,conj (hom (OMA.af.aa w) ![0,0,0] i)=hom (OMA.af.aa w) ![0,0,0] i:=by
   intro i
   fin_cases i<;>apply vo<;>simp[hom]
  fin_cases i<;>simp[pre,aJ,h1]
lemma ud {n:Fin 3→ℝ} (hn:lz n n=1):(ao n).det=-1:=by
 have h:(1:ℝ)-2*(n 0*n 0+n 1*n 1-n 2*n 2)=-1:=by
  unfold lz at hn
  linarith
 have h':=vr (fun x:ℝ=>(x:ℂ)) h
 push_cast at h'
 simp[Matrix.det_fin_three,ao]
 linear_combination h'
lemma rW (h0:0<t) (h1:t≤1/2) (ag:aI t) {δ:ℝ} {uc nu uR:ℂ→ℂ} (hR:cW t δ uR)
   (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
     (bm χ g1 g2) S) {χu χN χF:W7 →* ℤˣ} (hu:∀i,χu (r7 i)=cO i) (hN:∀i,χN (r7 i)=cV i)
   (hF:∀i,χF (r7 i)=dG i) (cD:aA≤δ) {J:Finset (Fin 4)} {i:Fin 4} (hi:i∈J) {z:C₂}
   (hz:z∈VK t aA (V4 r p ε χ σ) (.r J)) (hgz:ai (r7 (e2 i)) z∈V4 r p ε χ σ 3):
   uG r p ε χ σ g1 g2 uc uR 3 (ai (r7 (e2 i)) z)= LV χu S (r7 (e2 i)) z (uG r p ε χ σ g1 g2 uc uR 3 z) ∧
   NG r p ε χ σ g1 g2 S uc nu uR 3 (ai (r7 (e2 i)) z) =
     LV χN S (r7 (e2 i)) z (NG r p ε χ σ g1 g2 S uc nu uR 3 z) ∧
   FG S uc nu 3 (ai (r7 (e2 i)) z)= LF χF S (r7 (e2 i)) z (FG S uc nu 3 z):=by
 have hb:z∈complexBall:=hz.1.1
 have hn:=bA h0 h1 i
 have leR:=js (f6 h0 h1) (gT h0 h1)
 have hw:=gU hb
 have act:∀y∈complexBall,ai (r7 (e2 i)) y=aE (ao (nR t i)) (gp (e2 i)) y:=fun y hy=>by
   rw[lD ag _ hy,(eT t i).1,(eT t i).2]
 have hc:OMA.af.cR (ai (r7 (e2 i)) z)= OMA.af.aV (nR t i) (OMA.af.cR z):=by
   rw[act z hb]
   exact OMA.af.pD hn _ hb
 obtain⟨s1,s2,s3,s4⟩:=ut i
 have hS:S z= OMA.af.aw (OMA.af.cR z,0):=T.bR 3 z hz.1
 have hSb:=(dm hw).1
 have disc:IsOpen {w:ℂ | normSq w<1}:=vL Complex.continuous_normSq vt
 have dτ:DifferentiableAt ℝ (OMA.af.aV (nR t i)) (OMA.af.cR z):=by
   have h:=((OMA.af.pE hn).differentiableAt (disc.mem_nhds hw)).restrictScalars ℝ
   have h2:=(Complex.conjCLE:ℂ →L[ℝ] ℂ).differentiableAt.comp _ h
   have e:(⇑(Complex.conjCLE:ℂ →L[ℝ] ℂ)∘fun w=>conj (OMA.af.aV (nR t i) w)) =
      OMA.af.aV (nR t i):=by
     funext w
     simp
   rwa[e]at h2
 have hq:OMA.af.aa (OMA.af.cR z)=ak z:=bg hb
 have hm:=hR.m i (OMA.af.cR z) hw (by rw[hq];exact(hz.2.1 i hi).le.trans cD) (fun j=>by
   rw[hq]
   by_cases hj:j∈J
   · exact Or.inr ((hz.2.1 j hj).le.trans cD)
   · exact Or.inl (fh leR hz.2 hj).le)
 have U:uG r p ε χ σ g1 g2 uc uR 3 (ai (r7 (e2 i)) z) =
     LV χu S (r7 (e2 i)) z (uG r p ε χ σ g1 g2 uc uR 3 z):=by
   refine nJ (l:=3) (s:=(![1,-1,-1,1]:Fin 4→ℝ) i) h0 h1 ag T hz.1 hgz hc ?_ dτ
     (by rw[hu,←s1]) hm
   intro ζ hζ
   have hζ':=(bP ζ hζ).2
   have h:=OMA.af.pF hn (gp (e2 i)) hζ'
   change OMA.af.aw (OMA.af.aV (nR t i) ζ,0)=ai (r7 (e2 i)) (OMA.af.aw (ζ,0))
   rw[h,act _ (dm hζ').1]
 have fe:fderiv ℝ (ai (r7 (e2 i))) (S z)=fderiv ℝ (aE (ao (nR t i)) (gp (e2 i))) (S z):=
   vw (vC (isOpen_ball.mem_nhds (by rw[hS];exact hSb)) act)
 refine⟨U,?_,?_⟩
 · change -I•uG r p ε χ σ g1 g2 uc uR 3 (ai (r7 (e2 i)) z) =
     LV χN S (r7 (e2 i)) z (-I•uG r p ε χ σ g1 g2 uc uR 3 z)
   rw[U]
   unfold LV
   rw[fe,hu,hN]
   rw[gL (gd hn) _ (hS▸hSb),gL (gd hn) _ (hS▸hSb)]
   generalize uG r p ε χ σ g1 g2 uc uR 3 z=v
   rcases hpar:gp (e2 i)with _ | _
   · rw[s4 hpar]
     have e:pre false (-I•v)=-I•pre false v:=by simp[pre]
     rw[e,map_smul,smul_comm]
   · rw[s3 hpar]
     have e:pre true (-I•v)=I•pre true v:=by
      ext k
      simp[pre]
     rw[e,map_smul,smul_comm (-I),neg_smul,neg_smul,smul_neg]
 · change((1/OMA.af.aa (OMA.af.cR (ai (r7 (e2 i)) z)) 2^3:ℝ):ℂ) =
     LF χF S (r7 (e2 i)) z ((1/OMA.af.aa (OMA.af.cR z) 2^3:ℝ):ℂ)
   unfold LF
   rw[fe,hS,qE (gd hn) _ hSb (l5 _ _),ud hn,hF,s2,hc]
   have q1:=OMA.af.bz hw
   have q2:=OMA.af.bC hw
   have q3:OMA.af.aa (OMA.af.aV (nR t i) (OMA.af.cR z)) =
      aD (nR t i) (OMA.af.aa (OMA.af.cR z)):=
     OMA.af.dN (by rw[cU hn,q1]) (OMA.af.ej hn q1 q2)
   have q4:0<aD (nR t i) (OMA.af.aa (OMA.af.cR z)) 2:=OMA.af.ej hn q1 q2
   have k2:hom (OMA.af.aa (OMA.af.cR z)) ![0,0,0] 2=(OMA.af.aa (OMA.af.cR z) 2:ℂ):=by
     apply vo<;>simp[hom]
   have k0:(OMA.af.aa (OMA.af.cR z) 2:ℂ)≠0:=vM.mpr q2.ne'
   have k3:=pb (nR t i) (OMA.af.aa (OMA.af.cR z)) ![0,0,0] 2
     (OMA.af.aw (OMA.af.cR z,0)) (OMA.af.aa (OMA.af.cR z) 2:ℂ)
     (by rw[jJ];simp[aJ,k2];field_simp) (by rw[jJ];simp[aJ,k2];field_simp) k2
   have k4:hom (aD (nR t i) (OMA.af.aa (OMA.af.cR z))) (aD (nR t i) ![0,0,0]) 2 =
      (aD (nR t i) (OMA.af.aa (OMA.af.cR z)) 2:ℂ):=by
     apply vo<;>simp[hom,aD,lz]
   rw[k4]at k3
   rw[q3]
   have k5:num (ao (nR t i)) 2 (OMA.af.aw (OMA.af.cR z,0)) =
      (aD (nR t i) (OMA.af.aa (OMA.af.cR z)) 2:ℂ)/(OMA.af.aa (OMA.af.cR z) 2:ℂ):=by
     rw[wU k0,wF]
     exact k3
   have k6:(aD (nR t i) (OMA.af.aa (OMA.af.cR z)) 2:ℂ)≠0:=vM.mpr q4.ne'
   rw[k5]
   push_cast
   field_simp
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ Matrix
lemma tl (xA:ℝ) {y:C₂} (hy:y∈complexBall):
   ao ![Real.cosh xA,0,Real.sinh xA] 2 0*conj (y 0)+ao ![Real.cosh xA,0,Real.sinh xA] 2 2≠0 ∧
   ba (aE (ao ![Real.cosh xA,0,Real.sinh xA]) true y)=conj (ba y) /
    (ao ![Real.cosh xA,0,Real.sinh xA] 2 0*conj (y 0)+ao ![Real.cosh xA,0,Real.sinh xA] 2 2):=by
 have hn:lz ![Real.cosh xA,0,Real.sinh xA] ![Real.cosh xA,0,Real.sinh xA]=1:=by
   simp[lz]
   nlinarith[wN xA]
 have hd:=(kM (gd hn) (by simp[ao]) (by simp[ao]) (by simp[ao]) (by simp[ao]) hy 0).1
 refine⟨hd,?_⟩
 have hb:=bI hy
 simp only[co]at hb
 have h1:=jq xA (nx y) (ah y) (nl y)
 rw[cE hy]at h1
 have hc:=fw (x:=2*xA-nx y) (α:=ah y) (l:=(nl y).re) (m:=-(nl y).im) (by rw[wC];exact hb)
 have h2:aE (ao ![Real.cosh xA,0,Real.sinh xA]) true y=aT (2*xA-nx y) (ah y) ⟨(nl y).re,-(nl y).im⟩:=h1
 have a1:ah (aT (2*xA-nx y) (ah y) ⟨(nl y).re,-(nl y).im⟩)=ah y:=vr Prod.fst hc
 have a2:(nl (aT (2*xA-nx y) (ah y) ⟨(nl y).re,-(nl y).im⟩)).re=(nl y).re:=
   vr (fun q:ℝ×ℝ×ℝ=>q.2.1) hc
 rw[h2]
 unfold ba
 rw[a1,a2,eZ,xr,Complex.conj_ofReal,div_div]
 congr 1
 have h4:=vr conj (li hy)
 rw[map_mul]at h4
 have h5:conj (aq (nx y) (ah y))*(ao ![Real.cosh xA,0,Real.sinh xA] 2 0*conj (y 0) +
    ao ![Real.cosh xA,0,Real.sinh xA] 2 2)=ao ![Real.cosh xA,0,Real.sinh xA] 2 0*conj (aS (nx y) (ah y)) +
    ao ![Real.cosh xA,0,Real.sinh xA] 2 2*conj (aq (nx y) (ah y)):=by
   rw[h4]
   ring
 rw[h5]
 have hs:=wN xA
 apply vo
 · simp[ao,aq,aS,Real.cosh_sub,yv,Real.sinh_two_mul]
   rw[xU]
   linear_combination Real.cosh (nx y)*hs
 · simp[ao,aq,aS,Real.sinh_sub,yv,Real.sinh_two_mul]
   rw[xU]
   linear_combination (-(ah y*Real.sinh (nx y)))*hs
section
variable [MulAction W7 complexBall] {t aA:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {εc:W7 →* ℤˣ} {S:C₂→ C₂}
lemma pK (i:Fin 2):sR (cO (eE i))=1∧sR (cV (eE i))=-1∧sR (dG (eE i))=-1:=by
 fin_cases i<;>refine⟨?_,?_,?_⟩<;>simp[sR,cO,cV,dG,eE]
lemma nH (h0:0<t) (h1:t≤1/2) (ag:aI t)
   (hS:∀z∈complexBall,S z∈complexBall) (hSe:∀w,∀z∈complexBall,S (ai w z)=ai w (S z))
   {χN χF:W7 →* ℤˣ} (hN:∀i,χN (r7 i)=cV i) (hF:∀i,χF (r7 i)=dG i) {i:Fin 7}
   (hi:i∈Set.range eE) {z:C₂} (hz:z∈complexBall):
   (![0,I*ba (S (ai (r7 i) z))]:C₂)= LV χN S (r7 i) z ![0,I*ba (S z)] ∧
   ba (S (ai (r7 i) z))^3= LF χF S (r7 i) z (ba (S z)^3):=by
 have hy:=hS z hz
 set M:=ao ![Real.cosh (bf t i),0,Real.sinh (bf t i)]with hMdef
 have act:∀y∈complexBall,ai (r7 i) y=aE M true y:=fun y hy=>by
   rw[b8 _ hy]
   exact gJ ag h0 (by linarith) hi ⟨y,hy⟩
 have hn:lz ![Real.cosh (bf t i),0,Real.sinh (bf t i)] ![Real.cosh (bf t i),0,Real.sinh (bf t i)]=1:=by
   simp[lz]
   nlinarith[wN (bf t i)]
 have fe:=(vC (isOpen_ball.mem_nhds hy) act).fderiv_eq (𝕜:=ℝ)
 have fd:=fun v=>(kM (gd hn) (by simp[ao]) (by simp[ao]) (by simp[ao])
   (by simp[ao]) hy v).2
 rw[←hMdef]at fd
 obtain⟨hd,hk⟩:=tl (bf t i) hy
 rw[←hMdef]at hd hk
 have m11:M 1 1=1:=by simp[hMdef,ao]
 have hdet:M 0 0*M 2 2-M 0 2*M 2 0=-1:=by
   have hs:(Real.cosh (bf t i):ℂ)^2=(Real.sinh (bf t i):ℂ)^2+1:=by exact_mod_cast wN (bf t i)
   simp only[Complex.ofReal_cosh,Complex.ofReal_sinh]at hs
   simp[hMdef,ao]
   linear_combination (-2)*hs
 rw[hSe _ z hz,act _ hy,hk]
 obtain⟨i,rfl⟩:=hi
 obtain⟨-,s2,s3⟩:=pK i
 unfold LV LF J2 dx
 rw[fe,fd,fd,fd,hN,hF,s2,s3,m11,hdet]
 generalize M 2 0*conj (S z 0)+M 2 2=D at *
 constructor
 · ext k
   fin_cases k
   · simp
   · simp
     field_simp
 · simp
   field_simp
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ
section
variable [MulAction W7 complexBall] {t aA:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {εc:W7 →* ℤˣ} {S:C₂→ C₂}
lemma lQ {uc uR:ℂ→ℂ} {k l:Fin 4} {z:C₂} {h:ℂ→ℂ} {h':ℂ}
  (e:ar χ g1 g2 l =ᶠ[nhds (c4 r p ε χ σ l z)] ar χ g1 g2 k∘h)
  (hz:h (c4 r p ε χ σ l z)=c4 r p ε χ σ k z)
  (hd:HasDerivAt h h' (c4 r p ε χ σ l z)) (hφ:DifferentiableAt ℝ (ar χ g1 g2 k) (c4 r p ε χ σ k z))
  (hu:uh uc uR k (c4 r p ε χ σ k z)=h'*uh uc uR l (c4 r p ε χ σ l z)):
  uG r p ε χ σ g1 g2 uc uR k z=uG r p ε χ σ g1 g2 uc uR l z:=by
 unfold uG
 have h1:=hd.hasFDerivAt.restrictScalars ℝ
 rw[e.fderiv_eq,wJ _ (by rw[hz];exact hφ) h1.differentiableAt,h1.fderiv,hz,hu]
 simp[wF]
lemma fI (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S) {l:Fin 4} {z:C₂} (hz:z∈V4 r p ε χ σ l):
  DifferentiableAt ℝ (ar χ g1 g2 l) (c4 r p ε χ σ l z):=
 ((T.cH l).differentiableOn (by simp)).differentiableAt ((T.bQ l).mem_nhds (T.aY l z hz))
lemma lh (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S) {k l:Fin 4} {z:C₂} (hz:z∈V4 r p ε χ σ l) (hk:z∈V4 r p ε χ σ k):
  ∀ᶠ ζ in nhds (c4 r p ε χ σ l z),ζ∈O4 r p ε l∧ar χ g1 g2 l ζ∈V4 r p ε χ σ k ∧
   ar χ g1 g2 l ζ=ar χ g1 g2 k (c4 r p ε χ σ k (ar χ g1 g2 l ζ)):=by
 have o:=T.aY l z hz
 have hS:ar χ g1 g2 l (c4 r p ε χ σ l z)∈V4 r p ε χ σ k:=by
  rw[←T.bR l z hz]
  exact T.ft hk
 have c:=(fI T hz).continuousAt
 filter_upwards [(T.bQ l).mem_nhds o,c.preimage_mem_nhds ((T.cw k).mem_nhds hS)]with ζ h1 h2
 exact⟨h1,h2,by rw[←T.bR k _ h2,T.jZ h1]⟩
lemma tR (N:au e1' r p ε χ σ g1 g2) {uc nu uR:ℂ→ℂ}
  (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S) {z:C₂} (h1:z∈V4 r p ε χ σ 1) (h2:z∈V4 r p ε χ σ 2):
  uG r p ε χ σ g1 g2 uc uR 1 z=uG r p ε χ σ g1 g2 uc uR 2 z:=by
 have hc:c4 r p ε χ σ 1 z=c4 r p ε χ σ 2 z:=(N.L1.jw N.L2 N.ov h1 h2).1
 refine lQ (h:=id) (h':=1) ?_ hc.symm (vP _) (fI T h1) (by simp[uh])
 filter_upwards [lh T h2 h1]with ζ hζ
 have a:c4 r p ε χ σ 1 (ar χ g1 g2 2 ζ)=c4 r p ε χ σ 2 (ar χ g1 g2 2 ζ):=
  (N.L1.jw N.L2 N.ov hζ.2.1 (T.be 2 ζ hζ.1)).1
 have b:=hζ.2.2
 rw[a.trans (T.bH 2 ζ hζ.1)]at b
 exact b
lemma tP (N:au e1' r p ε χ σ g1 g2) {uc nu uR:ℂ→ℂ} (hC:dr t (p+3*ε/2) uc nu)
   (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
     (bm χ g1 g2) S) {z:C₂} (h0:z∈V4 r p ε χ σ 0) (h1:z∈V4 r p ε χ σ 1)
   (hA:0≤lz (nC t 0) (OMA.af.aa (z 0))) (hB:0≤lz (nC t 4) (OMA.af.aa (z 0))):
   uG r p ε χ σ g1 g2 uc uR 0 z=uG r p ε χ σ g1 g2 uc uR 1 z ∧
   NG r p ε χ σ g1 g2 S uc nu uR 0 z=NG r p ε χ σ g1 g2 S uc nu uR 1 z∧FG S uc nu 0 z=FG S uc nu 1 z:=by
 have hb:z∈complexBall:=h0.1
 have hα:=(N.eW h1).1
 have un:=hC.uQ z hb hα.le hA hB
 have nn:=hC.tD z hb hα.le hA hB
 have hS:S z=![z 0,0]:=iF T h0
 have cn:=bY (nx z) (ah z)
 have s0:0<1+ah z^2:=by positivity
 have sq:(sqrt (1+ah z^2):ℂ)^2=((1+ah z^2:ℝ):ℂ):=by
   exact_mod_cast vI s0.le
 have k:ba (S z)=(sqrt (1+ah z^2):ℂ)/aq (nx z) (ah z):=by
   simp[hS,ba,sj,n7,kP]
 have hσ:σ (co z)≤0:=by linarith[N.eV hb (ct _ h0.2).1]
 have hc:c4 r p ε χ σ 1 z=⟨nx z,Real.arctan (ah z)⟩:=by
   change bF p r ε σ z=_
   simp only[bF,pc,(N.jh (co z) (bI hb) hσ).2,add_zero]
   rfl
 refine⟨?_,?_,?_⟩
 · have oj:Complex.cosh (c4 r p ε χ σ 1 z)=aq (nx z) (ah z)/(sqrt (1+ah z^2):ℂ):=by
     rw[hc,OMA.ap.eN,Real.cos_arctan,Real.sin_arctan]
     apply vo<;>simp only[Complex.div_ofReal_re,x7,aq]<;>ring
   have hs:(sqrt (1+ah z^2):ℂ)≠0:=vM.mpr (vG.mpr s0).ne'
   have hne:Complex.cosh (c4 r p ε χ σ 1 z)≠0:=by rw[oj];exact div_ne_zero cn hs
   have ht:HasDerivAt Complex.tanh (1/Complex.cosh (c4 r p ε χ σ 1 z)^2) (c4 r p ε χ σ 1 z):=by
     have h:=(Complex.hasDerivAt_sinh (c4 r p ε χ σ 1 z)).div (Complex.hasDerivAt_cosh _) hne
     rw[show Complex.sinh/Complex.cosh=Complex.tanh from funext fun x=>(vW x).symm]at h
     refine h.congr_deriv ?_
     congr 1
     linear_combination Complex.cosh_sq_sub_sinh_sq (c4 r p ε χ σ 1 z)
   refine lQ (h:=Complex.tanh) ?_ (N.fO hb hσ) ht (fI T h0) ?_
   · filter_upwards [lh T h1 h0]with ζ hζ
     have hz':=T.be 1 ζ hζ.1
     have a:=N.fO hζ.2.1.1 (by linarith[N.eV hζ.2.1.1 (ct _ hζ.2.1.2).1])
     have b:bF p r ε σ (ar χ g1 g2 1 ζ)=ζ:=T.bH 1 ζ hζ.1
     rw[b]at a
     rw[Function.comp,a]
     exact hζ.2.2
   · change uc (z 0)=_*-I
     rw[un,oj,wi,sq]
     have:((1+ah z^2:ℝ):ℂ)≠0:=vM.mpr s0.ne'
     field_simp
 · change ![0,nu (z 0)]=![0,I*ba (S z)]
   rw[nn,k]
   congr 2
   ring
 · change uc (z 0)*nu (z 0)=ba (S z)^3
   rw[un,nn,k,←sq]
   field_simp
   linear_combination (-(sqrt (1+ah z^2):ℂ)^3)*Complex.I_sq
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ
lemma tU (y:C₂):ak (pre true y)=ak y:=by
 have q:QQ (pre true y)=conj (QQ y):=by simp[QQ,pre]
 have h:∀i,mu (pre true y) i=mu y i:=by
  intro i
  rw[mu,q]
  fin_cases i<;>simp[mu,hx,pre]
 funext i
 simp only[ak,h]
section
variable [MulAction W7 complexBall] {t aA:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {εc:W7 →* ℤˣ} {S:C₂→ C₂}
lemma uT (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S) {l:Fin 4} {z v:C₂} (hz:z∈V4 r p ε χ σ l)
  (he:∀s:ℝ,z+s•v∈complexBall→ c4 r p ε χ σ l (z+(-s)•v)=c4 r p ε χ σ l (z+s•v)):
  fderiv ℝ S z v=0:=by
 have hV:=(T.cw l).mem_nhds hz
 have dc:DifferentiableAt ℝ (c4 r p ε χ σ l) z:=((T.de l).differentiableOn (by simp)).differentiableAt hV
 have e:S =ᶠ[nhds z] ar χ g1 g2 l∘c4 r p ε χ σ l:=vC hV fun y hy=>T.bR l y hy
 have line:HasDerivAt (fun s:ℝ=>z+s•v) v 0:=by
  simpa using((vP (0:ℝ)).smul_const v).const_add z
 have hc:=xo (0:ℝ) (by simpa using dc.hasFDerivAt) line
 have hneg:=HasDerivAt.scomp (0:ℝ) (by simpa using hc) (hasDerivAt_neg (0:ℝ))
 have ev:∀ᶠ s:ℝ in nhds 0,z+s•v∈complexBall:=
  line.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using T.aO l hz))
 have h4:=(hneg.congr_of_eventuallyEq (ev.mono fun s hs=>(he s hs).symm)).unique hc
 rw[neg_one_smul,neg_eq_self]at h4
 rw[e.fderiv_eq,wJ z (fI T hz) dc,vV,h4,map_zero]
lemma oX {z:C₂} (hz:z∈complexBall) (hm:(nl z).im=0) (s:ℝ)
  (hs:z+s•(![0,I*ba z]:C₂)∈complexBall):
  ∃k:ℝ,nx (z+s•(![0,I*ba z]:C₂))=nx z∧co (z+s•(![0,I*ba z]:C₂))=(ah z,(nl z).re,s*k) ∧
    nx (z+(-s)•(![0,I*ba z]:C₂))=nx z ∧
    co (z+(-s)•(![0,I*ba z]:C₂))=(ah z,(nl z).re,-(s*k)):=by
 have cn:=bY (nx z) (ah z)
 have key:∀s:ℝ,z+s•(![0,I*ba z]:C₂)=aT (nx z) (ah z)
    ⟨(nl z).re,s*(sqrt (1+ah z^2)*sqrt (1-(nl z).re^2))⟩:=by
  intro s
  have h:=cE hz
  have h0:=wd h 0
  have h1:=wd h 1
  simp only[aT,vU,wq]at h0 h1
  rw[show(⟨(nl z).re,s*(sqrt (1+ah z^2)*sqrt (1-(nl z).re^2))⟩:ℂ)=nl z +
    s*(sqrt (1+ah z^2)*sqrt (1-(nl z).re^2):ℝ)*I by
     apply vo<;>simp[hm]]
  ext i
  fin_cases i
  · simp[aT,h0]
  · simp only[aT,ba,Pi.add_apply,Pi.smul_apply,xa,wq,vU,
     xS,x6,h1]
    congr 1
    field_simp
 have hb:=hs
 rw[key s,jp,yu]at hb
 refine⟨_,by rw[key,eZ],by rw[key];exact fw (by nlinarith),by rw[key,eZ],?_⟩
 rw[key,neg_mul]
 exact fw (by nlinarith)
lemma qI (N:au e1' r p ε χ σ g1 g2) {uc nu uR:ℂ→ℂ}
  (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S):∀l,∀z∈V4 r p ε χ σ l,S z=z →
   fderiv ℝ S z (NG r p ε χ σ g1 g2 S uc nu uR l z)=0:=by
 intro l z hz hs
 have hD:D4 r p ε σ l z=0:=by
  have h:=T.ep l _ (T.aY l z hz) 0 (by simp)
  rw[show bm χ g1 g2 l (c4 r p ε χ σ l z,0)=ar χ g1 g2 l (c4 r p ε χ σ l z)by fin_cases l<;>rfl,
   ←T.bR l z hz,hs]at h
  exact h
 have hb:=T.aO l hz
 refine uT T hz fun s hsb=>?_
 match l,hz,hD,hsb with
 | 0,hz,hD,hsb=>
  change(z+(-s)•(![0,nu (z 0)]:C₂)) 0=(z+s•(![0,nu (z 0)]:C₂)) 0
  simp
 | 1,hz,hD,hsb=>
  have hv:NG r p ε χ σ g1 g2 S uc nu uR 1 z=![0,I*ba z]:=by
   change ![0,I*ba (S z)]=_
   rw[hs]
  rw[hv]at hsb ⊢
  have hm:(nl z).im=0:=(wR.mp (vr Complex.im hD)).resolve_right
   (jf (kA N.p0 N.r0 N.br N.bZ N.gR hz.2.2)).ne'
  obtain⟨k,a1,a2,a3,a4⟩:=oX hb hm s hsb
  have hb':=bI hsb
  rw[a2]at hb'
  change bF p r ε σ _=bF p r ε σ _
  simp only[bF,pc,a1,a2,a3,a4,(N.hz (ah z) (nl z).re (-(s*k)) (by rwa[wC]) _).mp
   ((N.hz (ah z) (nl z).re (s*k) hb' _).mpr rfl)]
 | 2,hz,hD,hsb=>
  have hv:NG r p ε χ σ g1 g2 S uc nu uR 2 z=![0,I*ba z]:=by
   change ![0,I*ba (S z)]=_
   rw[hs]
  rw[hv]at hsb ⊢
  have hK:0<OMA.ap.K2 (co z):=vG.mpr (fT hb).2
  have hm:(nl z).im=0:=(wR.mp (vr Complex.im hD)).resolve_right hK.ne'
  have ha:ah z=0:=(wR.mp (vr Complex.re hD)).resolve_right hK.ne'
  obtain⟨k,a1,a2,a3,a4⟩:=oX hb hm s hsb
  change aU χ _=aU χ _
  unfold aU pc
  rw[a1,a2,a3,a4,ha]
  simp[h2,dl,ri,y2,aZ,OMA.ap.K2,xQ,oe]
 | 3,hz,hD,hsb=>
  have hz':z= OMA.af.aw (OMA.af.cR z,0):=hs.symm.trans (T.bR 3 z hz)
  have cz:pre true z=z:=by rw[hz'];exact l5 true _
  have hv:pre true (uG r p ε χ σ g1 g2 uc uR 3 z)=uG r p ε χ σ g1 g2 uc uR 3 z:=by
   have h3:=wJ (𝕜:=ℝ) (c4 r p ε χ σ 3 z) df.differentiableAt (fI T hz)
   rw[show df∘ar χ g1 g2 3=ar χ g1 g2 3 from funext fun w=>(kq _).trans (l5 true w),
    df.fderiv]at h3
   rw[←kq]
   exact(wu h3 _).symm
  change OMA.af.cR (z+(-s)•(-I•uG r p ε χ σ g1 g2 uc uR 3 z)) =
   OMA.af.cR (z+s•(-I•uG r p ε χ σ g1 g2 uc uR 3 z))
  have e:z+(-s)•(-I•uG r p ε χ σ g1 g2 uc uR 3 z) =
    pre true (z+s•(-I•uG r p ε χ σ g1 g2 uc uR 3 z)):=by
   ext i
   have b1:=wd cz i
   have b2:=wd hv i
   simp only[pre,if_true]at b1 b2
   simp[pre,b1,b2]
  rw[e,OMA.af.cR,tU]
  rfl
lemma qr {X Y:ℝ} (hY:0<Real.cos Y):
   normSq (Complex.tanh ((⟨X,Y⟩:ℂ)/2))<1 ∧
   OMA.af.aa (Complex.tanh ((⟨X,Y⟩:ℂ)/2)) 2=Real.cosh X/Real.cos Y ∧
   OMA.af.aw (Complex.tanh ((⟨X,Y⟩:ℂ)/2),0)=aT X 0 (Real.sin Y:ℂ):=by
 have hc:0<Real.cosh X:=xy X
 have hD:0<Real.cosh X+Real.cos Y:=by linarith
 have e1:Complex.tanh ((⟨X,Y⟩:ℂ)/2)=⟨Real.sinh X/(Real.cosh X+Real.cos Y),Real.sin Y/(Real.cosh X+Real.cos Y)⟩:=by
   rw[show(⟨X,Y⟩:ℂ)/2=⟨X/2,Y/2⟩by apply vo<;>simp,
    OMA.ap.pU (by rw[vZ _ xg,vZ _ xg];exact hD.ne'),
    vZ _ xg,vZ _ xg]
 have s1:=wN X
 have s2:=Real.sin_sq_add_cos_sq Y
 have n:normSq (Complex.tanh ((⟨X,Y⟩:ℂ)/2))=(Real.cosh X-Real.cos Y)/(Real.cosh X+Real.cos Y):=by
   rw[e1,yu]
   field_simp
   nlinarith
 have n1:1-(Real.cosh X-Real.cos Y)/(Real.cosh X+Real.cos Y)=2*Real.cos Y/(Real.cosh X+Real.cos Y):=by
   field_simp
   ring
 have n2:1+(Real.cosh X-Real.cos Y)/(Real.cosh X+Real.cos Y)=2*Real.cosh X/(Real.cosh X+Real.cos Y):=by
   field_simp
   ring
 generalize Complex.tanh ((⟨X,Y⟩:ℂ)/2)=w at *
 have q0:OMA.af.aa w 0=Real.sinh X/Real.cos Y:=by
   simp only[OMA.af.aa,vU]
   rw[n,n1,e1]
   field_simp
 have q1:OMA.af.aa w 1=Real.sin Y/Real.cos Y:=by
   simp only[OMA.af.aa,wq,vU]
   rw[n,n1,e1]
   field_simp
 have q2:OMA.af.aa w 2=Real.cosh X/Real.cos Y:=by
   simp only[OMA.af.aa,Matrix.cons_val]
   rw[n,n1,n2]
   field_simp
 refine⟨?_,q2,?_⟩
 · rw[n,wT hD]
   linarith
 · rw[jJ]
   have k:∀i,hom (OMA.af.aa w) ![0,0,0] i =
     (OMA.af.aa w i:ℂ):=by
    intro i
    fin_cases i<;>apply vo<;>simp[hom]
   have cd:aq X 0=(Real.cosh X:ℂ):=by apply vo<;>simp[aq]
   have cu:aS X 0=(Real.sinh X:ℂ):=by apply vo<;>simp[aS,xU]
   have c1:(Real.cos Y:ℂ)≠0:=vM.mpr hY.ne'
   have c2:(Real.cosh X:ℂ)≠0:=vM.mpr hc.ne'
   unfold aJ aT
   rw[k,k,k,q0,q1,q2,cd,cu,ww,ww,ww,
    vJ c1,vJ c1]
lemma tS (N:au e1' r p ε χ σ g1 g2) {δ:ℝ} {uc nu uR:ℂ→ℂ} (hR:cW t δ uR)
   (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
     (bm χ g1 g2) S) {z:C₂} (h3:z∈V4 r p ε χ σ 3) (h2':z∈V4 r p ε χ σ 2):
   uG r p ε χ σ g1 g2 uc uR 3 z=uG r p ε χ σ g1 g2 uc uR 2 z ∧
   NG r p ε χ σ g1 g2 S uc nu uR 3 z=NG r p ε χ σ g1 g2 S uc nu uR 2 z∧FG S uc nu 3 z=FG S uc nu 2 z:=by
 have hb:z∈complexBall:=h3.1
 have hT:3/8<Tw (ak z):=by rw[←bg hb];exact(bP _ h3.2).1
 have hw:=gU hb
 have tr:∀y∈V4 r p ε χ σ 2,3/8<Tw (ak y)→OMA.af.cR y=Complex.tanh (aU χ y/2):=fun y hy hy' =>
   kn (T.aO 2 hy) hy.2.1.1.2 (N.gS hy (Or.inr hy')).1
 have hc:=tr z h2' hT
 obtain⟨X,Y,hXY⟩:∃X Y:ℝ,aU χ z=⟨X,Y⟩:=⟨_,_,rfl⟩
 have sE:Real.arcsin (y2 χ (co z))=Y:=vr Complex.im hXY
 have hy2:y2 χ (co z)<1/2:=h2'.2.2.2
 have hy2':r+ε*(1-1/2)<y2 χ (co z):=h2'.2.2.1
 have hY:0<Real.cos Y:=by
   rw[←sE,Real.cos_arcsin]
   refine vG.mpr ?_
   nlinarith[N.r0,N.br]
 have n:=hR.n (OMA.af.cR z) hw (by rw[bg hb];linarith) (by rw[bg hb];exact(N.ez h2').2.2.le)
 obtain⟨-,q2,q3⟩:=qr (X:=X) hY
 have hS:S z=aT X 0 (Real.sin Y:ℂ):=by
   have h:S z= OMA.af.aw (OMA.af.cR z,0):=T.bR 3 z h3
   rw[h,hc,hXY,q3]
 have cd:aq X 0=(Real.cosh X:ℂ):=by apply vo<;>simp[aq]
 have k:ba (S z)=((Real.cos Y/Real.cosh X:ℝ):ℂ):=by
   rw[hS]
   unfold ba
   rw[eZ,gX (by norm_num),o5 (by norm_num),cd,Complex.ofReal_re]
   rw[←Real.cos_sq',Real.sqrt_sq hY.le]
   push_cast
   simp
 have hne:Complex.cosh (aU χ z/2)≠0:=by
   have h:=OMA.af.kz (x:=(aU χ z/2).re) (θ:=(aU χ z/2).im)
     (xR (i9 χ z))
   rwa[yt]at h
 have ht:HasDerivAt (fun s:ℂ=>Complex.tanh (s/2)) ((1-OMA.af.cR z^2)/2) (aU χ z):=by
   have h:=(Complex.hasDerivAt_sinh (aU χ z/2)).div (Complex.hasDerivAt_cosh _) hne
   rw[show Complex.sinh/Complex.cosh=Complex.tanh from funext fun x=>(vW x).symm]at h
   refine(h.comp (aU χ z) ((vP (aU χ z)).div_const 2)).congr_deriv ?_
   rw[hc,vW]
   field_simp
 have U:uG r p ε χ σ g1 g2 uc uR 3 z=uG r p ε χ σ g1 g2 uc uR 2 z:=by
   refine lQ (h:=fun s=>Complex.tanh (s/2)) ?_ hc.symm ht (fI T h3) ?_
   · filter_upwards [lh T h2' h3]with ζ hζ
     have a:=tr _ (T.be 2 ζ hζ.1) (by rw[←bg hζ.2.1.1];exact(bP _ hζ.2.1.2).1)
     have b:aU χ (ar χ g1 g2 2 ζ)=ζ:=T.bH 2 ζ hζ.1
     rw[b]at a
     rw[Function.comp,←a]
     exact hζ.2.2
   · change uR (OMA.af.cR z)=_*-I
     rw[n]
     ring
 have V:uG r p ε χ σ g1 g2 uc uR 3 z=![0,-((Real.cos Y/Real.cosh X:ℝ):ℂ)]:=by
   have g2':HasDerivAt (fun s:ℝ=>Complex.tanh ((aU χ z+(s:ℂ)*-I)/2)) (uR (OMA.af.cR z)) 0:=by
     have h0:HasDerivAt (fun s:ℂ=>Complex.tanh (s/2)) ((1-OMA.af.cR z^2)/2)
       (aU χ z+((0:ℝ):ℂ)*-I):=by simpa using ht
     refine(h0.comp (0:ℝ) ((((vP (0:ℝ)).ofReal_comp).mul_const (-I)).const_add
      (aU χ z))).congr_deriv ?_
     rw[n]
     simp
     ring
   have g4:=xo (0:ℝ) (by
     rw[show Complex.tanh ((aU χ z+((0:ℝ):ℂ)*-I)/2)= OMA.af.cR z by rw[hc];simp]
     exact(fI T h3).hasFDerivAt) g2'
   have g5:(ar χ g1 g2 3∘fun s:ℝ=>Complex.tanh ((aU χ z+(s:ℂ)*-I)/2)) =ᶠ[nhds 0]
      fun s:ℝ=>aT X 0 (Real.sin (Y-s):ℂ):=by
     filter_upwards [(vL vt (Real.continuous_cos.comp (vt.sub
      continuous_id))).mem_nhds (by simpa using hY:(0:ℝ)∈{s:ℝ | 0<Real.cos (Y-s)})]with s hs
     change OMA.af.aw (Complex.tanh ((aU χ z+(s:ℂ)*-I)/2),0)=_
     rw[show aU χ z+(s:ℂ)*-I=⟨X,Y-s⟩by
      rw[hXY]
      apply vo<;>simp[sub_eq_add_neg]]
     exact(qr hs).2.2
   refine(g4.congr_of_eventuallyEq g5.symm).unique (hasDerivAt_pi.mpr fun i=>?_)
   fin_cases i
   · exact xY _ _
   · refine(((Real.hasDerivAt_sin (Y-0)).comp (0:ℝ) ((vP (0:ℝ)).const_sub Y)).ofReal_comp.div_const
      (aq X 0)).congr_deriv ?_
     rw[cd]
     simp
     ring
 refine⟨U,?_,?_⟩
 · change -I•uG r p ε χ σ g1 g2 uc uR 3 z=![0,I*ba (S z)]
   rw[V,k]
   ext i
   fin_cases i<;>simp
 · change((1/OMA.af.aa (OMA.af.cR z) 2^3:ℝ):ℂ)=ba (S z)^3
   rw[k,hc,hXY,q2]
   push_cast
   field_simp
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ
lemma tn:ContDiffOn ℝ ∞ ba complexBall:=by
 have a1:ContDiffOn ℝ ∞ (fun z=>sqrt (1+ah z^2)) complexBall:=
  (vu.add (gY.pow 2)).sqrt fun z _=>by positivity
 have hre:ContDiffOn ℝ ∞ (fun z=>(nl z).re) complexBall:=Complex.reCLM.contDiff.comp_contDiffOn jr
 have a2:ContDiffOn ℝ ∞ (fun z=>sqrt (1-(nl z).re^2)) complexBall:=
  (vu.sub (hre.pow 2)).sqrt fun z hz=>(fT hz).2.ne'
 have a3:ContDiffOn ℝ ∞ (fun z=>aq (nx z) (ah z)) complexBall:=
  nf.comp_contDiffOn (ll.prodMk (gY.prodMk jr))
 exact((Complex.ofRealCLM.contDiff.comp_contDiffOn (a1.mul a2)).mul (a3.inv fun z _=>bY _ _)).congr
  fun z _=>wH _ _
variable [MulAction W7 complexBall] {t aA:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {εc:W7 →* ℤˣ} {S:C₂→ C₂} {δ a:ℝ} {uc nu uR:ℂ→ℂ}
lemma p7 (hC:dr t a uc nu) (hR:cW t δ uR)
  (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S) (l:Fin 4):ContDiffOn ℝ ∞ (uG r p ε χ σ g1 g2 uc uR l) (V4 r p ε χ σ l):=by
 have h1:ContDiffOn ℝ ∞ (fderiv ℝ (ar χ g1 g2 l)) (O4 r p ε l):=
  (T.cH l).fderiv_of_isOpen (T.bQ l) (by simp)
 have h2:ContDiffOn ℝ ∞ (uh uc uR l) (O4 r p ε l):=by
  match l with
  | 0=>exact hC.lT.mono fun ζ h=>(ct ζ h).2
  | 1=>exact vu
  | 2=>exact vu
  | 3=>exact hR.s.mono fun ζ h=>(bP ζ h).2
 exact(h1.comp (T.de l) (T.aY l)).clm_apply (h2.comp (T.de l) (T.aY l))
lemma lW {f:C₂→ℂ} {V:Set C₂} (hf:ContDiffOn ℝ ∞ f V):
  ContDiffOn ℝ ∞ (fun z=>(![0,f z]:C₂)) V:=
 xx.mpr fun i=>by
  fin_cases i
  · exact vu
  · exact hf
lemma mn (hC:dr t a uc nu) (hR:cW t δ uR)
  (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
    (bm χ g1 g2) S) (l:Fin 4):ContDiffOn ℝ ∞ (NG r p ε χ σ g1 g2 S uc nu uR l) (V4 r p ε χ σ l) ∧
    ContDiffOn ℝ ∞ (FG S uc nu l) (V4 r p ε χ σ l):=by
 have k:ContDiffOn ℝ ∞ (fun z=>ba (S z)) (V4 r p ε χ σ l):=
  tn.comp (T.fq.mono (T.aO l)) fun z hz=>(T.fN (T.aO l hz)).1
 have c:=T.de l
 match l with
 | 0=>
  have a1:=hC.o9.comp c fun z hz=>(ct _ hz.2).2
  exact⟨lW a1,(hC.lT.comp c fun z hz=>(ct _ hz.2).2).mul a1⟩
 | 1=>exact⟨lW (vu.mul k),k.pow 3⟩
 | 2=>exact⟨lW (vu.mul k),k.pow 3⟩
 | 3=>
  refine⟨(p7 hC hR T 3).const_smul (-I),ContDiffOn.congr (f:=fun z=>((1/ak z 2^3:ℝ):ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (vu.div
    (((OMA.af.d7 2).mono (T.aO 3)).pow 3) fun z hz=>?_)) fun z hz=>?_⟩
  · have:=(lr ⟨z,hz.1⟩).2
    positivity
  · change((1/OMA.af.aa (OMA.af.cR z) 2^3:ℝ):ℂ)=_
    rw[bg hz.1]
lemma tT (h0:0<t) (h1:t≤1/2) {J:Finset (Fin 5)} {q:Fin 3→ℝ}
   (hq:q∈Ch (nC t) aA J):
   (0≤lz (nC t 0) q∧0≤lz (nC t 4) q)∨∃a:Fin 5,a∈J∧(a=0∨a=4) ∧
     0≤lz (nC t 0) (aD (nC t a) q)∧0≤lz (nC t 4) (aD (nC t a) q):=by
 have hn:=bk h0 h1
 have le:=js (ee h0 h1) (fC h0 h1)
 have m:∀a,lz (nC t a) q<0→a∈J∧0≤lz (nC t a) (aD (nC t a) q):=fun a h=>
   ⟨by_contra fun h'=>(fh le hq h').not_gt h,by rw[ed (hn a),hn a];linarith⟩
 have nb:(0:Fin 5)∈J→(4:Fin 5)∉J:=fun h h'=>by
   linarith[hq.2.1 0 h 4 h' (by decide),fC h0 h1 0 4 (by decide) (by decide)]
 rcases xK 0 (lz (nC t 0) q)with hA | hA
 · rcases xK 0 (lz (nC t 4) q)with hB | hB
   · exact Or.inl ⟨hA,hB⟩
   · obtain⟨m4,h⟩:=m 4 hB
     exact Or.inr ⟨4,m4,Or.inr rfl,(fh le (gw hn hq m4) fun h=>nb h m4).le,h⟩
 · obtain⟨m0,h⟩:=m 0 hA
   exact Or.inr ⟨0,m0,Or.inl rfl,h,(fh le (gw hn hq m0) (nb m0)).le⟩
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ
variable [MulAction W7 complexBall] {t aA:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {εc:W7 →* ℤˣ} {S:C₂→ C₂}
lemma Cx.ey (X:Cx t aA e1' r p ε χ σ g1 g2 εc S) {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Λ:W7→ C₂→E→E} {g:Fin 4→ C₂→E} (L1:∀z∈complexBall,∀e,Λ 1 z e=e)
  (Lm:∀w w',∀z∈complexBall,∀e,Λ (w*w') z e=Λ w (ai w' z) (Λ w' z e))
  (sm:∀l,ContDiffOn ℝ ∞ (g l) (V4 r p ε χ σ l))
  (eqv:∀k,∀i∈IK k,∀z∈VK t aA (V4 r p ε χ σ) k,g k.pc (ai (r7 i) z)=Λ (r7 i) z (g k.pc z))
  (o12:∀z∈V4 r p ε χ σ 1,z∈V4 r p ε χ σ 2→ g 1 z=g 2 z)
  (o01:∀z∈V4 r p ε χ σ 0,z∈V4 r p ε χ σ 1→0≤lz (nC t 0) (OMA.af.aa (z 0)) →
    0≤lz (nC t 4) (OMA.af.aa (z 0))→ g 0 z=g 1 z)
  (o32:∀z∈V4 r p ε χ σ 3,z∈V4 r p ε χ σ 2→ g 3 z=g 2 z):
  iE (VK t aA (V4 r p ε χ σ)) Λ g:=by
 have N:=X.N
 have oc:∀J,∀z∈VK t aA (V4 r p ε χ σ) (.c J),z∈V4 r p ε χ σ 1→ g 0 z=g 1 z:=by
  intro J z hz hz1
  rcases tT X.h0 X.h1 hz.2 with⟨hA,hB⟩ | ⟨a,ha,ha',hA,hB⟩
  · exact o01 z hz.1 hz1 hA hB
  · obtain⟨v,e⟩:=X.aC a z hz.1
    have m:e1 a∈Set.range eE:=by
     rcases ha' with rfl | rfl
     · exact⟨0,rfl⟩
     · exact⟨1,rfl⟩
    have h3:=(eqv (.c J) (e1 a) ⟨a,ha,rfl⟩ z hz).symm.trans ((o01 _ v (X.Fo.cZ 1 (e1 a) m z hz1)
     (by rw[e];exact hA) (by rw[e];exact hB)).trans (eqv .n1 (e1 a) m z hz1))
    have h4:=vr (Λ (r7 (e1 a)) (ai (r7 (e1 a)) z)) h3
    rwa[←Lm _ _ z hz.1.1,←Lm _ _ z hz.1.1,dj,L1 z hz.1.1,L1 z hz.1.1]at h4
 refine⟨fun k=>(sm k.pc).mono (gG k),eqv,fun k l z hk hl=>?_⟩
 have hk':=gG k hk
 have hl':=gG l hl
 rcases k with _ | _ | J | J<;>rcases l with _ | _ | J' | J'
 exacts[rfl,o12 z hk hl,(oc _ z hl hk).symm,absurd hl' (iW N hk'),(o12 z hl hk).symm,rfl,
  absurd hk' (iU N hl'),(o32 z hl' hk').symm,oc _ z hk hl,absurd hl' (iU N hk'),rfl,
  absurd hl' (iV N hk'),absurd hk' (iW N hl'),o32 z hk' hl',absurd hk' (iV N hl'),rfl]
lemma nI (h0:0<t) (h1:t≤1/2) (ag:aI t) (N:au e1' r p ε χ σ g1 g2) {uc uR:ℂ→ℂ}
  (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S) {χu:W7 →* ℤˣ} (hu:∀i,χu (r7 i)=cO i) {l:Fin 4} (hl:l=1∨l=2)
  {i:Fin 7} (hi:i∈Set.range eE) {z:C₂} (hz:z∈V4 r p ε χ σ l):
  uG r p ε χ σ g1 g2 uc uR l (ai (r7 i) z)= LV χu S (r7 i) z (uG r p ε χ σ g1 g2 uc uR l z):=by
 have M:=mG ag h0 (by linarith) (bA h0 h1) (i5 h0 h1) (fun w z=>b8 w z.2) N l
 have hI:i∈I4 l:=by rcases hl with rfl | rfl<;>exact hi
 have huh:∀ζ,uh uc uR l ζ=-I:=by intro ζ;rcases hl with rfl | rfl<;>rfl
 have hd:∀ζ:ℂ,HasFDerivAt (𝕜:=ℝ) (ff t l i) (-(Complex.conjCLE:ℂ →L[ℝ] ℂ)) ζ:=fun ζ=>by
  rw[show ff t l i=fun ζ=>2*(bf t i:ℂ)-conj ζ by rcases hl with rfl | rfl<;>rfl]
  simpa using(Complex.conjCLE:ℂ →L[ℝ] ℂ).hasFDerivAt.const_sub (2*(bf t i:ℂ))
 obtain⟨j,rfl⟩:=hi
 refine nJ (τ:=ff t l (eE j)) (s:=1) h0 h1 ag T hz (M.inv _ hI z hz) (M.kp _ hI z hz) (M.φ_eq _ hI)
  (hd _).differentiableAt (by rw[hu,(pK j).1]) ?_
 rw[huh,huh,(hd _).fderiv]
 simp
lemma nN (h0:0<t) (h1:t≤1/2) (ag:aI t) (N:au e1' r p ε χ σ g1 g2)
  (aW:∀z∈complexBall,-(p+3*ε/2)≤ah z→∀i:Fin 5,i≠0→i≠4 →
    0<lz (nC t i) (OMA.af.aa (z 0)))
  (aX:∀z∈complexBall,Tw (ak z)<1/2→∀i:Fin 4,i≠0→i≠3→0<lz (nR t i) (ak z))
  (Fo:bw r7 ai (eI t p ε) (jR t p ε) I4 (V4 r p ε χ σ))
  (T:al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
    (bm χ g1 g2) S)
  {δ:ℝ} {uc nu uR:ℂ→ℂ} (hC:dr t (p+3*ε/2) uc nu) (hR:cW t δ uR):
  ∃χu χN χF u N F,iw t (eI t p ε) (V4 r p ε χ σ) (O4 r p ε) (ar χ g1 g2) S χu χN χF uc nu uR u N F:=by
 obtain⟨χu,hu⟩:=gQ cO
 obtain⟨χN,hN⟩:=gQ cV
 obtain⟨χF,hF⟩:=gQ dG
 obtain⟨w1,w10,w11,sC⟩:=nS (bk h0 h1) (ee h0 h1) (fC h0 h1)
  (by norm_num:(0:ℝ)<1/20)
 obtain⟨w2,w20,w21,lE⟩:=nS (bA h0 h1) (f6 h0 h1) (gT h0 h1) hR.aA
 have d0:=y5 w10 w20
 have d1:=min_le_left w1 w2
 have d2:=min_le_right w1 w2
 have X:Cx t (min w1 w2) e1' r p ε χ σ g1 g2 εc S:=⟨h0,h1,ag,N,aW,aX,Fo,T,d0,sC _ d0 d1,lE _ d0 d2⟩
 have Sm:∀z∈complexBall,S z∈complexBall:=fun z hz=>(T.fN hz).1
 have E:∀k,∀i∈IK k,∀z∈VK t (min w1 w2) (V4 r p ε χ σ) k,
    uG r p ε χ σ g1 g2 uc uR k.pc (ai (r7 i) z)= LV χu S (r7 i) z (uG r p ε χ σ g1 g2 uc uR k.pc z) ∧
    NG r p ε χ σ g1 g2 S uc nu uR k.pc (ai (r7 i) z) =
     LV χN S (r7 i) z (NG r p ε χ σ g1 g2 S uc nu uR k.pc z) ∧
    FG S uc nu k.pc (ai (r7 i) z)= LF χF S (r7 i) z (FG S uc nu k.pc z):=by
  rintro(_ | _ | J | J) i hi z hz
  · exact⟨nI h0 h1 ag N T hu (Or.inl rfl) hi hz,nH h0 h1 ag Sm T.S_equiv hN hF hi (T.aO 1 hz)⟩
  · exact⟨nI h0 h1 ag N T hu (Or.inr rfl) hi hz,nH h0 h1 ag Sm T.S_equiv hN hF hi (T.aO 2 hz)⟩
  · obtain⟨i,hi,rfl⟩:=hi
    exact rV h0 h1 ag hC T hu hN hF (d1.trans w11) hi hz
  · obtain⟨i,hi,rfl⟩:=hi
    exact rW h0 h1 ag hR T hu hN hF (d2.trans w21) hi hz (X.aR i z hz.1).1
 have oC:=fun z a b c d=>tP (z:=z) (uR:=uR) N hC T a b c d
 have oR:=fun z a b=>tS (z:=z) (uc:=uc) (nu:=nu) N hR T a b
 exact⟨χu,χN,χF,sh h0 h1 ag T X.fold X.cover hu hN hF
  (X.ey (iD χu Sm) (iC χu h0 h1 ag Sm T.S_equiv) (p7 hC hR T) (fun k i hi z hz=>(E k i hi z hz).1)
    (fun z a b=>tR (nu:=nu) N T a b) (fun z a b c d=>(oC z a b c d).1) fun z a b=>(oR z a b).1)
  (X.ey (iD χN Sm) (iC χN h0 h1 ag Sm T.S_equiv) (fun l=>(mn hC hR T l).1)
    (fun k i hi z hz=>(E k i hi z hz).2.1) (fun z a b=>rfl) (fun z a b c d=>(oC z a b c d).2.1)
    fun z a b=>(oR z a b).2.1)
  (X.ey (ml χF Sm) (mj χF h0 h1 ag Sm T.S_equiv) (fun l=>(mn hC hR T l).2)
    (fun k i hi z hz=>(E k i hi z hz).2.2) (fun z a b=>rfl) (fun z a b c d=>(oC z a b c d).2.2)
    fun z a b=>(oR z a b).2.2) (qI N T)⟩
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.aQ
lemma vg [MulAction W7 complexBall] {t:ℝ} (h0:0<t) (h1:t≤1/2) (ag:aI t)
  {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ} {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ}
  (N:au e1' r p ε χ σ g1 g2)
  (aW:∀z∈complexBall,-(p+3*ε/2)≤ah z→∀i:Fin 5,i≠0→i≠4 →
   0<lz (nC t i) (OMA.af.aa (z 0)))
  (aX:∀z∈complexBall,Tw (ak z)<1/2→∀i:Fin 4,i≠0→i≠3→0<lz (nR t i) (ak z))
  {d:complexBall→ complexBall→ℝ} {δ1 δ2 δE δ:ℝ} (hd:∀z z',d z z'=aG z.1 z'.1)
  (hH:ap (H1 t) (K1 t) (H2 t) (K2 t) (HE t) (KE t) (bn (p+3*ε/2)) bo d δ1 δ2 δE δ)
  (εc:W7 →* ℤˣ) (hε:∀i,εc (r7 i)=-1)
  {δR:ℝ} {uc nu uR:ℂ→ℂ} (hC:dr t (p+3*ε/2) uc nu) (hR:cW t δR uR):
  OMA.aQ.bw r7 ai
   (Subtype.val '' eU (bn (p+3*ε/2)) bo (av (H1 t)) (av (H2 t)) (av (HE t)))
   (fQ (Set.range e1) (Set.range e2) (Set.range eE) (bn (p+3*ε/2)) bo (av (H1 t))
    (av (H2 t)) (av (HE t)) (b9 e1 (K1 t)) (b9 e2 (K2 t)) (b9 eE (KE t))) I4
   (V4 r p ε χ σ) ∧
  OMA.aQ.eb r7 ai I4 (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) (ff t) ∧
  ∃S,OMA.aQ.al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2)
   (bm χ g1 g2) S ∧
   ∃χu χN χF u N F,iw t
    (Subtype.val '' eU (bn (p+3*ε/2)) bo (av (H1 t)) (av (H2 t)) (av (HE t)))
    (V4 r p ε χ σ) (O4 r p ε) (ar χ g1 g2) S χu χN χF uc nu uR u N F:=by
 obtain⟨Fo,P,S,T⟩:=pW h0 h1 ag N hd hH εc hε
 exact⟨Fo,P,S,T,nN h0 h1 ag N aW aX Fo T hC hR⟩
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af OMA.aQ
section idx
variable {W:Type} [Group W] {ε:W →* ℤˣ} {ρ:W→ C₂→ C₂} {κ:Type} {V:κ→ Set C₂}
 {O:κ→ Set ℂ} {c D:κ→ C₂→ℂ} {φ:κ→ℂ→ C₂} {Ψ:κ→ℂ× ℂ→ C₂} {S:C₂→ C₂}
lemma il (h:al W ε ρ κ V O c D φ Ψ S) (x:aj S) {k:κ} (hx:x.1∈V k):
  c k x.1∈O k∧x.1=φ k (c k x.1):=
 ⟨h.aY k _ hx,by rw[←h.bR k _ hx];exact x.2.2.symm⟩
lemma nr (h:al W ε ρ κ V O c D φ Ψ S) {k:κ} {ζ:ℂ} (hζ:ζ∈O k) (v:ℂ):
  fderiv ℝ (c k) (φ k ζ) (fderiv ℝ (φ k) ζ v)=v:=by
 have hO:=(h.bQ k).mem_nhds hζ
 have h3:=(((h.de k).contDiffAt ((h.cw k).mem_nhds (h.be k ζ hζ))).differentiableAt
  (by simp)).hasFDerivAt.comp ζ (((h.cH k).contDiffAt hO).differentiableAt (by simp)).hasFDerivAt
 exact vr (fun L:ℂ →L[ℝ] ℂ=>L v) (h3.unique ((y6 ζ).congr_of_eventuallyEq
  (by filter_upwards [hO]using h.bH k)))
lemma kY (h:al W ε ρ κ V O c D φ Ψ S) (x0:aj S) (k:κ) {ζ:ℂ} (hζ:ζ∈O k)
  (x:aj S) (hx:x.1=φ k ζ) {u N:C₂→ C₂} {F:C₂→ℂ}
  (hu:ContDiffOn ℝ ∞ u complexBall) (hN:ContDiffOn ℝ ∞ N complexBall)
  (hF:ContDiffOn ℝ ∞ F complexBall) {uh:ℂ→ℂ}
  (huh:∀ᶠ ξ in nhds ζ,u (φ k ξ)=fderiv ℝ (φ k) ξ (uh ξ)):
  (h.bN x0 u x↔uh ζ=0) ∧
  (h.bN x0 u x→∃ϱ:ℝ,0<ϱ∧h.dk x0 u x=ϱ* LinearMap.det (fderiv ℝ uh ζ).toLinearMap) ∧
  (∃ϱ:ℝ,0<ϱ∧h.cF x0 N x=ϱ*(bq ![fderiv ℝ (φ k) ζ 1,fderiv ℝ (φ k) ζ I,
   fderiv ℝ (fun t=>N (φ k t)) ζ 1,fderiv ℝ (fun t=>N (φ k t)) ζ I]).det) ∧
  ∃ϱ:ℝ,0<ϱ∧h.bT x0 F x=ϱ* LinearMap.det (fderiv ℝ (fun t=>F (φ k t)) ζ).toLinearMap:=by
 have hO:=(h.bQ k).mem_nhds hζ
 have hB:=fun ξ hξ=>h.aO k (h.be k ξ hξ)
 have qe:∀ξ∈O k,ρ 1⁻¹ (φ k (Jc (ε 1) ξ))=φ k ξ:=fun ξ hξ=>by
  rw[map_one,dM,inv_one,h.ρ_one _ (hB ξ hξ)]
 have q1:(fun ξ=>ρ 1⁻¹ (φ k (Jc (ε 1) ξ))) =ᶠ[nhds ζ] φ k:=by filter_upwards [hO]using qe
 have q2 {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] (G:C₂→T):
   fderiv ℝ (fun t=>G (ρ 1⁻¹ (φ k (Jc (ε 1) t)))) ζ=fderiv ℝ (fun t=>G (φ k t)) ζ:=
  vw (q1.mono fun ξ hξ=>vr G hξ)
 obtain⟨a1,a2,a3,a4⟩:=h.oF x0 1 k (ζ:=ζ) (by rwa[map_one,dM]) x
  (q:=fun t=>ρ 1⁻¹ (φ k (Jc (ε 1) t))) (fun _=>rfl)
  (C:=fun z=>Jc (ε 1) (c k (ρ 1 z))) (fun _=>rfl) (by rw[hx];exact(qe ζ hζ).symm) hu hN hF
 have e0:(fun t=>fderiv ℝ (fun z=>Jc (ε 1) (c k (ρ 1 z))) (ρ 1⁻¹ (φ k (Jc (ε 1) t)))
   (u (ρ 1⁻¹ (φ k (Jc (ε 1) t))))) =ᶠ[nhds ζ] uh:=by
  filter_upwards [hO,huh]with ξ hξ h2
  rw[qe ξ hξ,h2,vw (f:=c k),nr h hξ]
  filter_upwards [ci.mem_nhds (hB ξ hξ)]with z hz
  rw[map_one,dM,h.ρ_one z hz]
 rw[e0.fderiv_eq]at a2
 rw[q1.fderiv_eq,q2]at a3
 rw[q2]at a4
 exact⟨a1.trans (Eq.congr_left e0.eq_of_nhds),a2,a3,a4⟩
end idx
section der
variable {t:ℝ} [MulAction W7 complexBall]
lemma lB (h0:0<t) (h1:t≤1/2) (ag:aI t) {w:W7} (hw:dB w=1) {z:C₂}
  (hz:z∈complexBall):
  fderiv ℝ (ai w) z=(fderiv ℂ (ai w) z).restrictScalars ℝ:=
 DifferentiableAt.fderiv_restrictScalars ℝ
  (((pJ h0 h1 ag hw).contDiffAt (ci.mem_nhds hz)).differentiableAt (by simp))
lemma pI (h0:0<t) (h1:t≤1/2) (ag:aI t) (w:W7) {z:C₂}
  (hz:z∈complexBall):LinearMap.det (fderiv ℝ (ai w) z).toLinearMap≠0:=by
 intro h
 have a2:(ai w⁻¹∘ ai w) =ᶠ[nhds z] id:=by
  filter_upwards [ci.mem_nhds hz]with y hy
  rw[Function.comp_apply,←ig _ _ y hy,wD,ii y hy,id]
 have h2:=((fE h0 h1 ag w⁻¹ (ic w z hz)).hasFDerivAt.comp z
  (fE h0 h1 ag w hz).hasFDerivAt).unique ((y6 z).congr_of_eventuallyEq a2)
 have h3:LinearMap.det ((fderiv ℝ (ai w⁻¹) (ai w z)).toLinearMap ∘ₗ (fderiv ℝ (ai w) z).toLinearMap) =
   LinearMap.det (LinearMap.id:C₂ →ₗ[ℝ] C₂):=
  vr (fun L:C₂ →L[ℝ] C₂=>LinearMap.det L.toLinearMap) h2
 simp[vS,h]at h3
lemma rx:LinearMap.det df.toLinearMap=1:=by
 have h:=kx df ![![1,0],![I,0],![0,1],![0,I]] ![1,-1,1,-1]
 have e':bq (![![1,0],![I,0],![0,1],![0,I]]:Fin 4→ C₂)=1:=by
  ext i j
  fin_cases i<;>fin_cases j<;>simp[bq,realCoordinates]
 have e:bq (fun j=>(![1,-1,1,-1]:Fin 4→ℝ) j •
   df ((![![1,0],![I,0],![0,1],![0,I]]:Fin 4→ C₂) j))=1:=by
  ext i j
  fin_cases i<;>fin_cases j<;>simp[bq,realCoordinates,df]
 rw[e,e',Matrix.det_one]at h
 simp[Fin.prod_univ_four]at h
 exact h.symm
lemma kB (L:C₂ →L[ℂ] C₂):
  LinearMap.det (L.restrictScalars ℝ).toLinearMap=normSq (LinearMap.det L.toLinearMap):=
 (yf (R:=ℝ) (f:=L.toLinearMap)).trans (xw _)
lemma um (h0:0<t) (h1:t≤1/2) (ag:aI t) (w:W7) {z:C₂}
   (hz:z∈complexBall):0<LinearMap.det (fderiv ℝ (ai w) z).toLinearMap:=by
 refine y7 ?_ (pI h0 h1 ag w hz).symm
 obtain⟨M,par,hM,-,hr⟩:=ie h0 h1 ag w
 have hd':=(((jA hM).contDiffAt (ci.mem_nhds (e8 par hz))).differentiableAt
   (by simp)).hasFDerivAt.restrictScalars ℝ
 have he:ai w =ᶠ[nhds z] fun y=>proj M (pre par y):=by
   filter_upwards [ci.mem_nhds hz]using hr
 rw[he.fderiv_eq]
 cases par
 · rw[show fderiv ℝ (fun y=>proj M (pre false y)) z=_ from hd'.fderiv,kB]
   exact wj _
 · rw[show fderiv ℝ (fun y=>proj M (pre true y)) z=_ from
    (hd'.comp z (show HasFDerivAt (pre true) df z from df.hasFDerivAt)).fderiv]
   change 0≤ LinearMap.det (((fderiv ℂ (proj M) (pre true z)).restrictScalars ℝ).toLinearMap ∘ₗ df.toLinearMap)
   rw[vS,rx,w6,kB]
   exact wj _
lemma iy (L:C₂ →L[ℂ] C₂) (e:ℂ):
  J2 (L.restrictScalars ℝ) e= LinearMap.det L.toLinearMap*e:=by
 have h1:(![e,0]:C₂)=e•![1,0]:=by ext i;fin_cases i<;>simp
 have k0:(Pi.single 0 1:C₂)=![1,0]:=by ext i;fin_cases i<;>simp
 have k1:(Pi.single 1 1:C₂)=![0,1]:=by ext i;fin_cases i<;>simp
 change dx (L ![e,0]) (L ![0,1])=_
 rw[h1,map_smul,←wA,w7]
 simp only[xC,k0,k1,dx,Pi.smul_apply,yk,yq]
 ring
end der
lemma ry {W:Type*} [Group W] {a b:W} (ha:a*a=1) (hb:b*b=1) (hab:a*b=b*a)
  {w:W} (hw:w∈Subgroup.closure ({a,b}:Set W)):w=1∨w=a∨w=b∨w=a*b:=by
 have e1:a*(a*b)=b:=by rw[←v9,ha,wO]
 have e2:b*(a*b)=a:=by rw[hab,←v9,hb,wO]
 have ha':a⁻¹=a:=wS ha
 have hb':b⁻¹=b:=wS hb
 have K:∀y,(y=1∨y=a∨y=b∨y=a*b)→∀x,x=a∨x=b →
   x*y=1∨x*y=a∨x*y=b∨x*y=a*b:=by
  rintro y (h | h | h | h) x (h' | h')<;>rw[h,h']<;>simp[e1,e2,ha,hb,←hab]
 induction hw using w5 with
 | one=>simp
 | mul_left x hx y _ ih=>exact K y ih x hx
 | inv_mul_cancel x hx y _ ih=>exact K y ih _ (by rcases hx with h | h<;>rw[h]<;>simp[ha',hb'])
lemma uw {X:Type} {act:W7→X→X} (a1:∀x,act 1 x=x)
  (am:∀w w' x,act (w*w') x=act w (act w' x)) {f:X} {i j:Fin 7} (hij:i≠j)
  (hc:r7 i*r7 j=r7 j*r7 i) (hi:act (r7 i) f=f) (hj:act (r7 j) f=f)
  (hst:∀w,act w f=f→w∈Subgroup.closure ({r7 i,r7 j}:Set W7)):
  Nat.card {w // act w f=f}=4:=by
 have ne1:∀i,r7 i≠1:=fun i h=>m9 i (by rw[h,map_one])
 have ne2:r7 i*r7 j≠1:=fun h=>m8 hij (by rw[h,map_one])
 have ne3:r7 i≠r7 j:=fun h=>ne2 (by rw[h,dj])
 have e:{w | act w f=f}=({1,r7 i,r7 j,r7 i*r7 j}:Set W7):=by
  ext w
  refine⟨fun h=>ry (dj i) (dj j) hc (hst w h),?_⟩
  rintro(rfl | rfl | rfl | rfl)
  exacts[a1 f,hi,hj,by rw[Set.mem_setOf_eq,am,hj,hi]]
 change Nat.card ({w | act w f=f}:Set W7)=4
 rw[e,Nat.card_coe_set_eq,xB (by simp[(ne1 _).symm,ne2.symm]),
  xB (by simp[ne1,ne3]),xB (by simp[ne1]),Set.ncard_singleton]
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af OMA.aQ
abbrev bW (t a:ℝ):Set C₂:=
 Subtype.val '' eU (bn a) bo (av (H1 t)) (av (H2 t)) (av (HE t))
abbrev qA (t a:ℝ):Fin 7→ Set C₂:=
 fQ (Set.range e1) (Set.range e2) (Set.range eE) (bn a) bo (av (H1 t)) (av (H2 t))
  (av (HE t)) (b9 e1 (K1 t)) (b9 e2 (K2 t)) (b9 eE (KE t))
def dJ (t a:ℝ):Prop:=
 ∀z∈complexBall,-a≤ah z→∀i:Fin 5,i≠0→i≠4→0<lz (nC t i) (aa (z 0))
def dK (t:ℝ):Prop:=
 ∀z∈complexBall,Tw (ak z)<1/2→∀i:Fin 4,i≠0→i≠3→0<lz (nR t i) (ak z)
lemma rt {t a:ℝ} (f1:dJ t a) {z:C₂} (hz:z∈bW t a) (h:¬1/2≤Tw (ak z)) i:
   0≤lz (nC t i) (aa (z 0)):=by
 obtain⟨z,(⟨h1,-⟩ | ⟨h1,h2⟩) | ⟨-,h2⟩,rfl⟩:=hz
 · exact vH.1 (h1 i)
 · by_cases i0:i=0
   · subst i0;exact vH.1 (h1 0)
   by_cases i4:i=4
   · subst i4;exact vH.1 (h1 1)
   exact(f1 z.1 z.2 (vY.1 (fW.1 h2).1).le i i0 i4).le
 · exact absurd h2 h
lemma uj {t:ℝ} (h0:0<t) (h1:t≤1/2) {q:Fin 3→ℝ} (hq:lz q q=-1) (hq2:0<q 2)
   {ζ:ℂ} (hζ:ζ=((q 0/q 2:ℝ):ℂ)):
   (0≤lz (nC t 0) (aa ζ)→0≤lz (nR t 0) q)∧(0≤lz (nC t 4) (aa ζ)→0≤lz (nR t 3) q):=by
 set x:=q 0/q 2 with hx
 have qx:q 0=x*q 2:=by rw[hx,vx _ hq2.ne']
 have x1:x^2<1:=by
   rw[hx,wi,wT (by positivity)]
   unfold lz at hq
   nlinarith[vn (q 1)]
 have d:0<1-t^2:=by nlinarith
 have hN:normSq ζ=x^2:=by rw[hζ,wQ];ring
 have hre:ζ.re=x:=by rw[hζ,Complex.ofReal_re]
 have key:∀y:ℝ,y^2<1→0≤(1+t^2)/(1-t^2)*(2*y/(1-y^2)) +
    2*t/(1-t^2)*((1+y^2)/(1-y^2))→0≤1/sqrt (1-t^2)*((t+y)*q 2):=by
   intro y hy h
   have dy:0<1-y^2:=by linarith
   have y2:=abs_lt.1 ((xI y).1 hy)
   have e:(1+t^2)/(1-t^2)*(2*y/(1-y^2))+2*t/(1-t^2)*((1+y^2)/(1-y^2)) =
     2*((t+y)*(1+t*y))/((1-t^2)*(1-y^2)):=by
    have:=d.ne'
    have:=dy.ne'
    field_simp
    ring
   rw[e]at h
   refine mul_nonneg (by positivity) (mul_nonneg ?_ hq2.le)
   by_contra hc
   have k:0<1+t*y:=by nlinarith
   exact absurd h (vY.2 (div_neg_of_neg_of_pos (by nlinarith[mul_pos (neg_pos.2 (vY.1 hc)) k])
    (mul_pos d dy)))
 constructor<;>intro h
 · change 0≤-((1+t^2)/(1-t^2))*(2*ζ.re/(1-normSq ζ)) +
    0*(2*ζ.im/(1-normSq ζ)) -
    -(2*t/(1-t^2))*((1+normSq ζ)/(1-normSq ζ))at h
   change 0≤-(1/sqrt (1-t^2))*q 0+0*q 1- -(t/sqrt (1-t^2))*q 2
   rw[hN,hre]at h
   refine(key (-x) (by rwa[wC]) (by rw[wC];convert h using 1;ring)).trans_eq ?_
   rw[qx];ring
 · change 0≤((1+t^2)/(1-t^2))*(2*ζ.re/(1-normSq ζ)) +
    0*(2*ζ.im/(1-normSq ζ)) -
    -(2*t/(1-t^2))*((1+normSq ζ)/(1-normSq ζ))at h
   change 0≤(1/sqrt (1-t^2))*q 0+0*q 1- -(t/sqrt (1-t^2))*q 2
   rw[hN,hre]at h
   refine(key x x1 (by convert h using 1;ring)).trans_eq ?_
   rw[qx];ring
lemma l6 (w:ℂ):aw (w,0)=fun i=>((aa w i.castSucc/aa w 2:ℝ):ℂ):=by
 have e:bi (aa w) 0=0:=by funext i;fin_cases i<;>simp[bi]
 change aJ (aa w) (bi (aa w) 0)=_
 rw[e]
 funext i
 fin_cases i
 exacts[(ww (aa w 0) (aa w 2)).symm,(ww (aa w 1) (aa w 2)).symm]
lemma ls {w:ℂ} (hw:normSq w<1):ak (aw (w,0))=aa w:=by
 rw[←bg (dm hw).1,(dm hw).2]
lemma ru {t a:ℝ} (h0:0<t) (h1:t≤1/2) (ha:0<a) (f2:dK t) {w:ℂ}
   (hw:normSq w<1) (hz:aw (w,0)∈bW t a) i:0≤lz (nR t i) (aa w):=by
 have hp:=ls hw
 have hα:=(qo (w:=w)).1
 have hz0:=wd (l6 w) 0
 obtain⟨z,hz',hzz⟩:=hz
 rw[←hzz]at hp hα hz0
 rcases hz' with(⟨-,h2⟩ | ⟨h1',h2⟩) | ⟨h1',-⟩
 · linarith[show ah z.1≤-a from h2]
 · have s:=uj h0 h1 (bz hw) (bC hw) hz0
   by_cases i0:i=0
   · subst i0;exact s.1 (vH.1 (h1' 0))
   by_cases i4:i=3
   · subst i4;exact s.2 (vH.1 (h1' 1))
   rw[←hp]
   exact(f2 z.1 z.2 (vY.1 (fW.1 h2).2) i i0 i4).le
 · rw[←hp]
   exact vH.1 (h1' i)
lemma rH {t:ℝ} (h0:0<t) (h1:t≤1/2):∃w:ℂ,normSq w<1 ∧
   (∀i,0≤lz (nR t i) (aa w))∧lz (nR t 1) (aa w)=0∧lz (nR t 2) (aa w)=0:=by
 obtain⟨u,j,e,he,u0,j0,e0,a1,a2,a3⟩:=dY h0 h1
 have q1:lz ![e*t,e*2,e*(2+t^2)] ![e*t,e*2,e*(2+t^2)]=-1:=by
   rw[td];linear_combination -a3
 have q2:0<(![e*t,e*2,e*(2+t^2)]:Fin 3→ℝ) 2:=by
   change 0<e*(2+t^2);positivity
 refine⟨bM _,jB q1 q2,?_⟩
 have b1:(-1)*(e*t)+(-j)*(e*2)-(-j)*(e*(2+t^2))=0:=by linear_combination (e*t)*a2
 have b2:(t*e)*(e*t)+(-((1+t^2)*e))*(e*2)-(-e)*(e*(2+t^2))=0:=by ring
 rw[dN q1 q2,he]
 refine⟨fun i=>?_,b1,b2⟩
 fin_cases i
 · change 0≤(-u)*(e*t)+0*(e*2)-(-(t*u))*(e*(2+t^2))
   exact(show 0≤u*e*t*(1+t^2)by positivity).trans_eq (by ring)
 · exact b1.ge
 · exact b2.ge
 · change 0≤u*(e*t)+0*(e*2)-(-(t*u))*(e*(2+t^2))
   exact(show 0≤u*e*t*(3+t^2)by positivity).trans_eq (by ring)
lemma nk {n m:Fin 3→ℝ} (hn:lz n n=1) (hm:lz m m=1) (hnm:lz n m=0) {ζ ξ:ℂ}
  (hζ:normSq ζ<1) (hξ:normSq ξ<1) (a:lz n (aa ζ)=0) (b:lz m (aa ζ)=0)
  (a':lz n (aa ξ)=0) (b':lz m (aa ξ)=0):ζ=ξ:=by
 obtain⟨d,hd⟩:∃d,d=n 0*m 1-n 1*m 0:=⟨_,rfl⟩
 obtain⟨c,hc⟩:∃c,c=n 2*m 1-n 1*m 2:=⟨_,rfl⟩
 obtain⟨e,he⟩:∃e,e=n 0*m 2-n 2*m 0:=⟨_,rfl⟩
 have K:∀q,lz q q=-1→0<q 2→lz n q=0→lz m q=0→ q=![c* |d| /d,e* |d| /d,|d|]:=by
  intro q k p a b
  unfold lz at hn hm hnm a b k
  have hD:d^2=1+c^2+e^2:=by
   rw[hd,hc,he]
   linear_combination (m 0*m 0+m 1*m 1-m 2*m 2)*hn+hm
    - (n 0*m 0+n 1*m 1-n 2*m 2)*hnm
  have u0:d*q 0=c*q 2:=by rw[hd,hc];linear_combination m 1*a-n 1*b
  have u1:d*q 1=e*q 2:=by rw[hd,he];linear_combination n 0*b-m 0*a
  have w0:q 2^2=d^2:=by
   linear_combination (-d^2)*k+(d*q 0+c*q 2)*u0+(d*q 1+e*q 2)*u1-q 2^2*hD
  have d0:d≠0:=fun h=>by nlinarith[vn c,vn e]
  have s2:q 2= |d| :=by rw[←abs_of_pos p];exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 w0
  rw[←s2]
  funext i
  fin_cases i
  exacts[(wU d0).2 (by rw[wF];exact u0),(wU d0).2 (by rw[wF];exact u1),rfl]
 rw[←fD hζ,K _ (bz hζ) (bC hζ) a b,←K _ (bz hξ) (bC hξ) a' b',fD hξ]
section act
variable {t:ℝ} [MulAction W7 complexBall]
lemma pH {n q:Fin 3→ℝ} (h:lz n q=0):aD n q=q:=by
 funext i
 change q i-2*lz n q*n i=q i
 rw[h];ring
lemma nZ (h0:0<t) (h1:t≤1/2) (ag:aI t) (i:Fin 5) {ζ:ℂ} (hζ:normSq ζ<1)
  (h:lz (nC t i) (aa ζ)=0):ai (r7 (e1 i)) ![ζ,0]=![ζ,0]:=by
 have hz:=iZ hζ
 rw[b8 _ hz]
 have e2':aa ((r7 (e1 i)•(⟨![ζ,0],hz⟩:complexBall)).1 0)=aa ζ:=
  (kd h0 h1 ag i ⟨![ζ,0],hz⟩).trans (pH h)
 have e4:=mQ ag (i:=e1 i) ⟨i,rfl⟩ (ζ:=ζ) ⟨![ζ,0],hz⟩ (d9 ζ).symm
 rw[d9]at e4
 have e6:aN (gM t (e1 i)) ζ=ζ:=(wd e4 0).trans (by
  rw[←fD (et (r7 (e1 i)•(⟨![ζ,0],hz⟩:complexBall)).2),e2',fD hζ])
 rw[e6]at e4
 exact e4.symm
lemma n6 (h0:0<t) (h1:t≤1/2) (ag:aI t) (i:Fin 4) {w:ℂ} (hw:normSq w<1)
  (h:lz (nR t i) (aa w)=0):ai (r7 (e2 i)) (aw (w,0))=aw (w,0):=by
 have hz:=(dm hw).1
 rw[b8 _ hz]
 have e2':cR (r7 (e2 i)•(⟨aw (w,0),hz⟩:complexBall)).1=w:=by
  change bM (ak _)=w
  rw[iH h0 h1 ag i ⟨aw (w,0),hz⟩]
  change bM (aD (nR t i) (ak (aw (w,0))))=w
  rw[ls hw,pH h,fD hw]
 have e3:=fu ag (bA h0 h1) (e2 i) ⟨i,rfl⟩ ⟨aw (w,0),hz⟩
 have e4:=mR ag (bA h0 h1) (i:=e2 i) ⟨i,rfl⟩ hw ⟨aw (w,0),hz⟩ rfl
 change _=aV (f5 t (e2 i)) (cR (aw (w,0)))at e3
 rw[e2',(dm hw).2]at e3
 rw[←e3]at e4
 exact e4.symm
end act
lemma kJ {n m:Fin 3→ℝ} (h:lz n m< -1) (hn:lz n n=1) (hm:lz m m=1) (n2:n 2<0) (m2:m 2<0)
  {ζ:ℂ} (hζ:normSq ζ<1) (a:lz n (aa ζ)=0) (b:lz m (aa ζ)=0):False:=by
 have h5:=pq (c:=-lz n m) (by linarith) hn hm (by linarith) n2 m2 (bz hζ) (bC hζ)
  (bz hζ) (bC hζ) a.le b.le
 rw[bz hζ]at h5
 linarith
lemma tG {t:ℝ} (h0:0<t) (h1:t≤1/2) {i j:Fin 5} (hij:i.val+1=j.val) {ζ:ℂ}
  (hζ:normSq ζ<1) (hi:lz (nC t i) (aa ζ)=0) (hj:lz (nC t j) (aa ζ)=0) (k:Fin 5)
  (hk:lz (nC t k) (aa ζ)=0):k=i∨k=j:=by
 by_contra hc
 push_neg at hc
 have bJ:=fun l h2 h3=>kJ (fC h0 h1 k l h2 h3) (bk h0 h1 k) (bk h0 h1 l) (fZ h0 h1 k)
  (fZ h0 h1 l) hζ hk
 rcases(by decide:∀i j k:Fin 5,i.val+1=j.val→k≠i→k≠j→¬bt 5 k i∨¬bt 5 k j)
  i j k hij hc.1 hc.2 with h | h
 exacts[bJ i hc.1 h hi,bJ j hc.2 h hj]
lemma tH {t:ℝ} (h0:0<t) (h1:t≤1/2) {ζ:ℂ}
  (hζ:normSq ζ<1) (hi:lz (nR t 1) (aa ζ)=0) (hj:lz (nR t 2) (aa ζ)=0) (k:Fin 4)
  (hk:lz (nR t k) (aa ζ)=0):k=1∨k=2:=by
 have bJ:=fun l h2 h3=>kJ (gT h0 h1 k l h2 h3) (bA h0 h1 k) (bA h0 h1 l) (jo h0 h1 k)
  (jo h0 h1 l) hζ hk
 fin_cases k
 exacts[(bJ 2 (by decide) (by decide) hj).elim,Or.inl rfl,Or.inr rfl,(bJ 1 (by decide) (by decide) hi).elim]
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af OMA.aQ
lemma iS (L:ℂ →L[ℝ] ℂ):LinearMap.det L.toLinearMap =
  (L 1).re*(L I).im-(L I).re*(L 1).im:=by
 rw[←LinearMap.det_toMatrix Complex.basisOneI,w7]
 simp[yD]
lemma ks (L:ℂ →L[ℝ] C₂) (v:ℂ):L v=v.re• L 1+v.im• L I:=by
 have:v=v.re•(1:ℂ)+v.im•I:=by
  apply vo<;>simp
 conv_lhs=>rw[this]
 rw[map_add,map_smul,map_smul]
lemma ts {nu:ℂ→ℂ} {ζ:ℂ} (hd:DifferentiableAt ℝ nu ζ) {φ N':ℂ→ C₂}
  (hφ:∀ξ,φ ξ=![ξ,0]) (hN:∀ᶠ ξ in nhds ζ,N' ξ=![0,nu ξ]):
  (bq ![fderiv ℝ φ ζ 1,fderiv ℝ φ ζ I,fderiv ℝ N' ζ 1,fderiv ℝ N' ζ I]).det =
   LinearMap.det (fderiv ℝ nu ζ).toLinearMap:=by
 have d:∀{a b:ℂ→ℂ},DifferentiableAt ℝ a ζ→DifferentiableAt ℝ b ζ→∀v,
   fderiv ℝ (fun ξ=>![a ξ,b ξ]:ℂ→ C₂) ζ v=![fderiv ℝ a ζ v,fderiv ℝ b ζ v]:=by
  intro a b ha hb v
  have:HasFDerivAt (fun ξ=>![a ξ,b ξ]:ℂ→ C₂) (ContinuousLinearMap.pi ![fderiv ℝ a ζ,fderiv ℝ b ζ]) ζ:=
   hasFDerivAt_pi'.2 fun i=>by fin_cases i;exacts[ha.hasFDerivAt,hb.hasFDerivAt]
  rw[this.fderiv]
  ext i;fin_cases i<;>rfl
 have e1:∀v,fderiv ℝ φ ζ v=![v,0]:=fun v=>by
  rw[show φ=fun ξ=>![ξ,0]from funext hφ,
   d (a:=fun ξ=>ξ) (b:=fun _=>0) yg (xb _)]
  simp
 have e2:∀v,fderiv ℝ N' ζ v=![0,fderiv ℝ nu ζ v]:=fun v=>by
  rw[vw hN,d (a:=fun _=>0) (xb _) hd]
  simp
 rw[e1,e1,e2,e2,iS]
 generalize fderiv ℝ nu ζ 1=a
 generalize fderiv ℝ nu ζ I=b
 simp[xG,Fin.sum_univ_succ,bq,realCoordinates,Fin.succAbove]
 try ring
lemma rC (x1 x2 y1 y2 a b:ℂ) (X Y:C₂) (hX:X=![x1,x2]) (hY:Y=![y1,y2])
  (hx1:x1.im=0) (hx2:x2.im=0) (hy1:y1.im=0) (hy2:y2.im=0):
  (bq ![X,Y,-I•(a.re•X+a.im•Y),-I•(b.re•X+b.im•Y)]).det =
   -((a.re*b.im-b.re*a.im)*(x1.re*y2.re-x2.re*y1.re)^2):=by
 subst hX hY
 simp[xG,Fin.sum_univ_succ,bq,realCoordinates,Fin.succAbove,hx1,hx2,hy1,hy2]
 ring
lemma tu {uR:ℂ→ℂ} {ζ:ℂ} (hd:DifferentiableAt ℝ uR ζ) (h0:uR ζ=0) {φ N':ℂ→ C₂}
  (hφ:ContDiffAt ℝ ∞ φ ζ) (hre:∀ᶠ ξ in nhds ζ,∀i,(φ ξ i).im=0)
  (hinj:∀v,fderiv ℝ φ ζ v=0→v=0)
  (hN:∀ᶠ ξ in nhds ζ,N' ξ=-I•fderiv ℝ φ ξ (uR ξ)):
  ∃c:ℝ,0<c ∧
   (bq ![fderiv ℝ φ ζ 1,fderiv ℝ φ ζ I,fderiv ℝ N' ζ 1,fderiv ℝ N' ζ I]).det =
   -(c* LinearMap.det (fderiv ℝ uR ζ).toLinearMap):=by
 have sV:DifferentiableAt ℝ φ ζ:=hφ.differentiableAt (by simp)
 have hφ2:DifferentiableAt ℝ (fderiv ℝ φ) ζ:=
  (hφ.fderiv_right (m:=∞) xj).differentiableAt (by simp)
 have k1:=(hφ2.hasFDerivAt.clm_apply hd.hasFDerivAt).const_smul (-I)
 have k2:∀v,fderiv ℝ N' ζ v=-I•fderiv ℝ φ ζ (fderiv ℝ uR ζ v):=fun v=>by
  rw[(k1.congr_of_eventuallyEq hN).fderiv]
  simp[h0]
 have im0:∀v i,(fderiv ℝ φ ζ v i).im=0:=fun v i=>
  vr (fun L:ℂ →L[ℝ] ℝ=>L v) ((Complex.imCLM.hasFDerivAt.comp ζ
   ((
    ContinuousLinearMap.proj i:C₂ →L[ℝ] ℂ).hasFDerivAt.comp ζ sV.hasFDerivAt)).unique
    ((hasFDerivAt_const (0:ℝ) ζ).congr_of_eventuallyEq (hre.mono fun ξ h=>h i)))
 have two:∀X:C₂,X=![X 0,X 1]:=by
  intro X;ext i;fin_cases i<;>rfl
 rw[k2,k2,ks (fderiv ℝ φ ζ) (fderiv ℝ uR ζ 1),ks (fderiv ℝ φ ζ) (fderiv ℝ uR ζ I),
  rC _ _ _ _ _ _ _ _ (two _) (two _) (im0 _ _) (im0 _ _) (im0 _ _) (im0 _ _),iS]
 refine⟨((fderiv ℝ φ ζ 1 0).re*(fderiv ℝ φ ζ I 1).re -
  (fderiv ℝ φ ζ 1 1).re*(fderiv ℝ φ ζ I 0).re)^2,?_,by ring⟩
 refine y7 (vn _) fun hc=>?_
 have hc':=(pow_eq_zero_iff xg).1 hc.symm
 have comb:∀a b:ℝ,a*(fderiv ℝ φ ζ 1 0).re+b*(fderiv ℝ φ ζ I 0).re=0 →
   a*(fderiv ℝ φ ζ 1 1).re+b*(fderiv ℝ φ ζ I 1).re=0→a=0∧b=0:=fun a b h1 h2=>by
  have h3:=hinj ⟨a,b⟩ (by
   rw[ks]
   ext i
   fin_cases i<;>apply vo
   exacts[by simpa using h1,by simp[im0],by simpa using h2,by simp[im0]])
  exact⟨vr Complex.re h3,vr Complex.im h3⟩
 obtain⟨p1,p2⟩:=comb (fderiv ℝ φ ζ I 0).re (-(fderiv ℝ φ ζ 1 0).re) (by ring) (by linarith)
 obtain⟨p3,p4⟩:=comb (fderiv ℝ φ ζ I 1).re (-(fderiv ℝ φ ζ 1 1).re) (by linarith) (by ring)
 exact absurd (comb 1 0 (by linarith) (by linarith)).1 wl
lemma nv {f g:ℂ→ℂ} {ζ:ℂ} (hf:DifferentiableAt ℝ f ζ) (hg:DifferentiableAt ℝ g ζ)
  (h0:f ζ=0) {G:ℂ→ℂ} (hG:∀ᶠ ξ in nhds ζ,G ξ=f ξ*g ξ):
  LinearMap.det (fderiv ℝ G ζ).toLinearMap =
   normSq (g ζ)* LinearMap.det (fderiv ℝ f ζ).toLinearMap:=by
 have k:∀v,fderiv ℝ G ζ v=g ζ*fderiv ℝ f ζ v:=by
  intro v
  rw[((hf.hasFDerivAt.mul hg.hasFDerivAt).congr_of_eventuallyEq hG).fderiv]
  simp[h0]
 rw[iS,iS,k,k,vT]
 simp only[Complex.mul_re,y3]
 ring
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af OMA.aQ
lemma iY:∀k:Fin 4,k=0∨k=1∨k=2∨k=3:=by decide
structure gx [MulAction W7 complexBall] {S:C₂→ C₂} (F:Set C₂) (f:aj S) (i j:Fin 7):Prop where
 mem:f.1∈F
 ne:i≠j
 comm:r7 i*r7 j=r7 j*r7 i
 fi:ai (r7 i) f.1=f.1
 fj:ai (r7 j) f.1=f.1
 st:∀w,ai w f.1∈F→w∈Subgroup.closure ({r7 i,r7 j}:Set W7)
structure CC [MulAction W7 complexBall] {S:C₂→ C₂} (t r p ε:ℝ) (f:aj S) (z:ℂ) (i j:Fin 5):Prop where
 e:f.1=![z,0]
 O:z∈O4 r p ε 0
 n:normSq z<1
 c:∀i,0≤lz (nC t i) (aa z)
 a:lz (nC t i) (aa z)=0
 b:lz (nC t j) (aa z)=0
 C:gx (bW t (p+3*ε/2)) f (e1 i) (e1 j)
section
variable [MulAction W7 complexBall] {t:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {S:C₂→ C₂} {εc:W7 →* ℤˣ}
abbrev Ts (r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ) (εc:W7 →* ℤˣ)
  (S:C₂→ C₂):Prop:=
 al W7 εc ai (Fin 4) (V4 r p ε χ σ) (O4 r p ε) (c4 r p ε χ σ) (D4 r p ε σ) (ar χ g1 g2) (bm χ g1 g2) S
abbrev fl (t r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ):Prop:=
 bw r7 ai (bW t (p+3*ε/2)) (qA t (p+3*ε/2)) I4 (V4 r p ε χ σ)
lemma jx (ND:au e1' r p ε χ σ g1 g2):7/8<p:=by
 have h1:r^2<1/256:=by nlinarith[ND.r0,ND.lu]
 by_contra h
 nlinarith[ND.p0,ND.p2]
section
variable (h0:0<t) (h1:t≤1/2) (ag:aI t) (ND:au e1' r p ε χ σ g1 g2)
 (h:Ts r p ε χ σ g1 g2 εc S) (Fl:fl t r p ε χ σ)
include h0 h1 ag ND h Fl
lemma rz (f1:dJ t (p+3*ε/2)) {i j:Fin 5}
   (hij:i.val+1=j.val) {ζ:ℂ} (hζ:normSq ζ<1) (hc:∀i,0≤lz (nC t i) (aa ζ))
   (hi:lz (nC t i) (aa ζ)=0) (hj:lz (nC t j) (aa ζ)=0):
   ∃f:aj S,CC t r p ε f ζ i j:=by
 have hz:=iZ hζ
 have hp:=jx ND
 have hε:=ND.br
 have hA:ah ![ζ,0]≤-(p+3*ε/2):=by
   by_contra hcon
   have f1:=f1 _ hz (vY.1 hcon).le
   rcases(by decide:∀i j:Fin 5,i.val+1=j.val→(i≠0∧i≠4)∨(j≠0∧j≠4)) i j hij with
     ⟨a,b⟩ | ⟨a,b⟩
   exacts[(f1 i a b).ne' hi,(f1 j a b).ne' hj]
 have hFd:(![ζ,0]:C₂)∈bW t (p+3*ε/2):=
   ⟨⟨![ζ,0],hz⟩,Or.inl (Or.inl ⟨fun k=>vH.2 (hc k),hA⟩),rfl⟩
 have hk0:(![ζ,0]:C₂)∈V4 r p ε χ σ 0:=by
   obtain⟨k,hk⟩:=wo.1 (Fl.fk hFd)
   rcases iY k with rfl | rfl | rfl | rfl
   · exact hk
   · exact absurd (ND.eW hk).1 (vH.2 hA)
   · linarith[(ND.ez hk).2.1]
   · have k1:=(bP _ (show cR ![ζ,0]∈O3 from hk.2)).1
     rw[bg hz]at k1
     linarith[mF hz (by rw[kP];exact xj)]
 refine⟨⟨![ζ,0],hz,(h.bR 0 _ hk0).trans (d9 ζ)⟩,⟨rfl,hk0.2,hζ,hc,hi,hj,hFd,
   fun he=>by have:=rU he;subst this;omega,lJ (ei bE ew).toCoxeterSystem
   (lx _ _ i7 _ _ ((nB i j).1 (Or.inl hij))),nZ h0 h1 ag i hζ hi,
   nZ h0 h1 ag j hζ hj,fun w hw=>wh ?_ (Fl.fb _ hFd w hw)⟩⟩
 rintro _ ⟨l,⟨z',hz',he⟩,rfl⟩
 obtain rfl:z'=⟨![ζ,0],hz⟩:=vA he
 rcases hz' with⟨-,-,-,m,rfl,hm⟩ | ⟨-,-,h2,-⟩ | ⟨-,-,h2,-⟩
 · rcases tG h0 h1 hij hζ hi hj m hm with rfl | rfl
   exacts[Or.inl rfl,Or.inr rfl]
 · linarith[gu hz h2]
 · exact absurd hA (fW.1 h2).1
lemma rA (f2:dK t) {w:ℂ} (hw:normSq w<1)
   (hc:∀i,0≤lz (nR t i) (aa w)) (hi:lz (nR t 1) (aa w)=0) (hj:lz (nR t 2) (aa w)=0):
   ∃f:aj S,f.1=aw (w,0)∧w∈O4 r p ε 3∧gx (bW t (p+3*ε/2)) f (e2 1) (e2 2):=by
 have hz:=(dm hw).1
 have hcR:cR (aw (w,0))=w:=(dm hw).2
 have hp:=ls hw
 have hp':=jx ND
 have hε:=ND.br
 have hA:1/2≤Tw (ak (aw (w,0))):=by
   by_contra hcon
   have:=f2 _ hz (vY.1 hcon) 1 (by decide) (by decide)
   rw[hp]at this
   exact this.ne' hi
 have hFd:aw (w,0)∈bW t (p+3*ε/2):=⟨⟨aw (w,0),hz⟩,Or.inr ⟨fun k=>vH.2 (by
   change 0≤lz (nR t k) (ak (aw (w,0)))
   rw[hp];exact hc k),hA⟩,rfl⟩
 have hα:=gu hz hA
 have hk0:aw (w,0)∈V4 r p ε χ σ 3:=by
   obtain⟨k,hk⟩:=wo.1 (Fl.fk hFd)
   rcases iY k with rfl | rfl | rfl | rfl
   · linarith[show ah (aw (w,0))< -(p+ε)from(ct _ (show aw (w,0) 0∈O0 p ε from hk.2)).1]
   · linarith[ND.jl hk]
   · linarith[(ND.ez hk).2.2]
   · exact hk
 refine⟨⟨aw (w,0),hz,(h.bR 3 _ hk0).trans (show aw (cR (aw (w,0)),0)=_ by rw[hcR])⟩,rfl,
   hcR▸hk0.2,⟨hFd,by decide,lJ (ei bE ew).toCoxeterSystem
     (lx _ _ i7 _ _ ((nD 1 2).1 (Or.inl rfl))),
   n6 h0 h1 ag 1 hw hi,n6 h0 h1 ag 2 hw hj,
   fun g hg=>wh ?_ (Fl.fb _ hFd g hg)⟩⟩
 rintro _ ⟨l,⟨z',hz',he⟩,rfl⟩
 obtain rfl:z'=⟨aw (w,0),hz⟩:=vA he
 rcases hz' with⟨-,-,h2,-⟩ | ⟨-,-,-,m,rfl,hm⟩ | ⟨-,-,h2,-⟩
 · linarith[show ah (aw (w,0))≤-(p+3*ε/2)from h2]
 · rcases tH h0 h1 hw hi hj m (hp▸hm)with rfl | rfl
   exacts[Or.inl rfl,Or.inr rfl]
 · exact absurd hA (fW.1 h2).2
end
lemma ny (ND:au e1' r p ε χ σ g1 g2) (f1:dJ t (p+3*ε/2))
  (h:Ts r p ε χ σ g1 g2 εc S) {y:aj S} (hy:y.1∈bW t (p+3*ε/2))
  (hk:y.1∈V4 r p ε χ σ 0):y.1=![y.1 0,0]∧y.1 0∈O4 r p ε 0∧normSq (y.1 0)<1 ∧
   ∀i,0≤lz (nC t i) (aa (y.1 0)):=
 ⟨(
  il h y hk).2.trans (d9 _),hk.2,et y.2.1,rt f1 hy fun hA=>by
  linarith[gu y.2.1 hA,jx ND,ND.br,show ah y.1< -(p+ε)from(ct _ (show y.1 0∈O0 p ε from hk.2)).1]⟩
lemma nz (h0:0<t) (h1:t≤1/2) (ND:au e1' r p ε χ σ g1 g2) (f2:dK t)
  (h:Ts r p ε χ σ g1 g2 εc S) {y:aj S} (hy:y.1∈bW t (p+3*ε/2))
  (hk:y.1∈V4 r p ε χ σ 3):y.1=aw (cR y.1,0)∧cR y.1∈O4 r p ε 3 ∧
   normSq (cR y.1)<1∧0≤Tw (aa (cR y.1))∧∀i,0≤lz (nR t i) (aa (cR y.1)):=by
 obtain⟨k0,k1⟩:=bP _ (show cR y.1∈O3 from hk.2)
 have e:y.1=aw (cR y.1,0):=(il h y hk).2
 exact⟨e,hk.2,k1,by linarith,ru (a:=p+3*ε/2) h0 h1 (by linarith[ND.p0,ND.br]) f2 k1 (by rwa[←e])⟩
lemma er (h:Ts r p ε χ σ g1 g2 εc S) (x:aj S):h.aF 1 x=x:=
 vA (ii _ x.2.1)
lemma da (h:Ts r p ε χ σ g1 g2 εc S) (w w':W7) (x:aj S):
 h.aF (w*w') x=h.aF w (h.aF w' x):=vA (ig w w' _ x.2.1)
lemma mO (h:Ts r p ε χ σ g1 g2 εc S) (w:W7) (x:aj S):h.aF w⁻¹ (h.aF w x)=x:=by
 rw[←da h,wD,er h]
lemma gx.card (h:Ts r p ε χ σ g1 g2 εc S) {F:Set C₂} {f:aj S} {i j:Fin 7} (c:gx F f i j):
  Nat.card {w // h.aF w f=f}=4:=
 uw (er h) (da h) c.ne c.comm (vA c.fi) (vA c.fj) fun w hw=>
  c.st w (by rw[show ai w f.1=f.1 from vr Subtype.val hw];exact c.mem)
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af OMA.aQ
abbrev FF [MulAction W7 complexBall] (t r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ) (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ) (S:C₂→ C₂)
  (χu χN χF:W7 →* ℤˣ) (uc nu uR:ℂ→ℂ) (u N:C₂→ C₂) (F:C₂→ℂ):Prop:=
 iw t (bW t (p+3*ε/2)) (V4 r p ε χ σ) (O4 r p ε) (ar χ g1 g2) S χu χN χF uc nu uR u N F
structure Cs [MulAction W7 complexBall] (t r p ε:ℝ) (S:C₂→ C₂) (fA f1 f3 fm:aj S) (za z1 z3 wm:ℂ):Prop where
 A:CC t r p ε fA za 0 1
 B:CC t r p ε f1 z1 1 2
 D:CC t r p ε f3 z3 2 3
 em:fm.1=aw (wm,0)
 Om:wm∈O4 r p ε 3
 nm:normSq wm<1
 cm:∀i,0≤lz (nR t i) (aa wm)
 m1:lz (nR t 1) (aa wm)=0
 m2:lz (nR t 2) (aa wm)=0
 Cm:gx (bW t (p+3*ε/2)) fm (OMA.aL.e2 1) (OMA.aL.e2 2)
lemma lG (s:ℤˣ):sR s≠0:=by
 rcases vN s with rfl | rfl<;>simp[sR]
section
variable [MulAction W7 complexBall] {t:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {S:C₂→ C₂} {εc:W7 →* ℤˣ} {χu χN χF:W7 →* ℤˣ} {uc nu uR:ℂ→ℂ}
 {u N:C₂→ C₂} {F:C₂→ℂ} {δ:ℝ} {fA f1 f3 fm:aj S} {za z1 z3 wm:ℂ}
 (h0:0<t) (h1:t≤1/2) (ag:aI t) (ND:au e1' r p ε χ σ g1 g2)
 (aW:dJ t (p+3*ε/2)) (aX:dK t) (h:Ts r p ε χ σ g1 g2 εc S) (Fl:fl t r p ε χ σ)
include h0 ag ND aW aX h Fl
lemma rX (h1:t≤1/10):
  ∃(fA f1 f3 fm:aj S) (za z1 z3 wm:ℂ),Cs t r p ε S fA f1 f3 fm za z1 z3 wm:=by
 have h1':t≤1/2:=by linarith
 obtain⟨⟨za,na,ca,a0,a1⟩,⟨z1,n1,c1,b1,b2⟩,z3,n3,c3,d2,d3⟩:=OMA.T7.bd.rI h0 h1
 obtain⟨wm,nm,cm,m1,m2⟩:=rH h0 h1'
 have K:=@rz _ _ _ _ _ _ _ _ _ _ _ _ h0 h1' ag ND h Fl aW
 obtain⟨fA,A⟩:=K (i:=0) (j:=1) rfl na ca a0 a1
 obtain⟨f1,B⟩:=K (i:=1) (j:=2) rfl n1 c1 b1 b2
 obtain⟨f3,D⟩:=K (i:=2) (j:=3) rfl n3 c3 d2 d3
 obtain⟨fm,em,Om,Cm⟩:=rA h0 h1' ag ND h Fl aX nm cm m1 m2
 exact⟨fA,f1,f3,fm,za,z1,z3,wm,A,B,D,em,Om,nm,cm,m1,m2,Cm⟩
variable (dC:dr t (p+3*ε/2) uc nu) (dR:cW t δ uR)
 (Fs:FF t r p ε χ σ g1 g2 S χu χN χF uc nu uR u N F) (C:Cs t r p ε S fA f1 f3 fm za z1 z3 wm) (x0:aj S)
include h1 dC dR Fs C
lemma kZ {x:aj S} (hF:x.1∈bW t (p+3*ε/2)) {ζ:ℂ} (e:x.1=![ζ,0]) (hO:ζ∈O4 r p ε 0)
   (n:normSq ζ<1) (c:∀i,0≤lz (nC t i) (aa ζ)):
   (h.bN x0 u x↔uc ζ=0)∧(h.bN x0 u x→h.dk x0 u x<0)∧(N x.1=0↔nu ζ=0) ∧
     (nu ζ=0→h.cF x0 N x<0)∧(F x.1=0↔uc ζ=0∨nu ζ=0) ∧
     (F x.1=0→h.bT x0 F x<0):=by
 replace e:x.1=ar χ g1 g2 0 ζ:=e.trans (d9 ζ).symm
 rw[e]at hF
 obtain⟨a1,a2,⟨ϱ,r0,a3⟩,ϱ',r0',a4⟩:=kY h x0 0 hO x e Fs.u_smooth Fs.gC Fs.gA
   (uh:=uh uc uR 0) (Fs.lS 0 _ hO hF)
 have lN:=Fs.qJ _ hO hF
 have lF:=Fs.qv _ hO hF
 have U:=dC.lU _ n c
 have V:=dC.jt _ n c
 have ho:=(vL Complex.continuous_normSq vt).mem_nhds n
 have dn:=(dC.o9.contDiffAt ho).differentiableAt (by simp)
 have du:=(dC.lT.contDiffAt ho).differentiableAt (by simp)
 have eF:F x.1=0↔uc ζ=0∨nu ζ=0:=by rw[e,lF.self_of_nhds,vE]
 have ex:uc ζ=0→nu ζ≠0:=fun k k'=>kJ (fC h0 h1 0 2 (by decide) (by decide)) (bk h0 h1 0)
   (bk h0 h1 2) (fZ h0 h1 0) (fZ h0 h1 2) n (V.1.1 k').1 (U.1.1 k).1
 refine⟨a1,fun hz=>?_,?_,fun hz=>?_,eF,fun hz=>?_⟩
 · obtain⟨ϱ,r0,hr⟩:=a2 hz
   rw[hr]
   exact vF r0 (U.2 (a1.1 hz))
 · rw[e,lN.self_of_nhds]
   exact⟨fun k=>wd k 1,fun k=>by rw[k];ext i;fin_cases i<;>rfl⟩
 · exact a3.trans_lt (vF r0 ((ts dn d9 lN).trans_lt (V.2 hz)))
 · rw[a4]
   refine vF r0' ?_
   rcases eF.1 hz with k | k
   · rw[nv du dn k lF]
     exact vF (wk.2 (ex k)) (U.2 k)
   · rw[nv dn du k (lF.mono fun ξ hξ=>hξ.trans (wF _ _))]
     exact vF (wk.2 fun k'=>ex k' k) (V.2 k)
lemma oJ {x:aj S} (hF:x.1∈bW t (p+3*ε/2)) {ζ:ℂ} (e:x.1=ar χ g1 g2 3 ζ)
   (hO:ζ∈O4 r p ε 3) (n:normSq ζ<1) (c:∀i,0≤lz (nR t i) (aa ζ)):
   (h.bN x0 u x↔uR ζ=0)∧(h.bN x0 u x→h.dk x0 u x<0)∧(N x.1=0↔uR ζ=0) ∧
    (uR ζ=0→0<h.cF x0 N x)∧F x.1≠0:=by
 rw[e]at hF
 obtain⟨a1,a2,⟨ϱ,r0,a3⟩,-⟩:=kY h x0 3 hO x e Fs.u_smooth Fs.gC Fs.gA
   (uh:=uh uc uR 3) (Fs.lS 3 _ hO hF)
 have lN:=Fs.qK _ hO hF
 have U:=dR.z _ n (by linarith[(bP _ (show ζ∈OMA.T7.O3 from hO)).1]) c
 have inj:∀v,fderiv ℝ (ar χ g1 g2 3) ζ v=0→v=0:=fun v hv=>by rw[←nr h hO v,hv,map_zero]
 refine⟨a1,fun hz=>?_,?_,fun hz=>?_,by rw[e];exact Fs.qw _ hO hF⟩
 · obtain⟨ϱ,r0,hr⟩:=a2 hz
   rw[hr]
   exact vF r0 (U.2 (a1.1 hz))
 · rw[e,lN.self_of_nhds]
   exact⟨fun k=>inj _ ((smul_eq_zero.1 k).resolve_left (neg_ne_zero.2 Complex.I_ne_zero)),
    fun k=>by rw[k,map_zero,smul_zero]⟩
 · obtain⟨c,c0,hc⟩:=tu ((dR.s.contDiffAt ((vL Complex.continuous_normSq
    vt).mem_nhds n)).differentiableAt (by simp)) hz ((h.cH 3).contDiffAt
    ((
     h.bQ 3).mem_nhds hO)) (.of_forall fun ξ i=>(by
     rw[l6];exact Complex.ofReal_im _:(aw (ξ,0) i).im=0)) inj lN
   rw[a3,hc]
   exact mul_pos r0 (neg_pos.2 (vF c0 (U.2 hz)))
lemma kD {x:aj S} (hF:x.1∈bW t (p+3*ε/2)):
   (h.bN x0 u x→h.dk x0 u x<0∧(x=f1∨x=f3∨x=fm)) ∧
   (N x.1=0→x=fA∧h.cF x0 N x<0∨x=fm∧0<h.cF x0 N x) ∧
   (F x.1=0→h.bT x0 F x<0∧(x=fA∨x=f1∨x=f3)):=by
 obtain⟨k,hk⟩:=wo.1 (Fl.fk hF)
 obtain⟨hO,he⟩:=il h x hk
 have hF':ar χ g1 g2 k (c4 r p ε χ σ k x.1)∈bW t (p+3*ε/2):=by rwa[←he]
 by_cases k':k=1∨k=2
 · have k0:uh uc uR k (c4 r p ε χ σ k x.1)≠0:=by
    rcases k' with rfl | rfl<;>exact neg_ne_zero.2 Complex.I_ne_zero
   have Nk:=Fs.qH k k' _ hO hF'
   rw[←he]at Nk
   exact⟨fun z=>absurd ((kY h x0 k hO x he Fs.u_smooth Fs.gC Fs.gA
    (Fs.lS k _ hO hF')).1.1 z) k0,fun z=>absurd z Nk.1,fun z=>absurd z Nk.2⟩
 rcases iY k with rfl | rfl | rfl | rfl
 · obtain⟨e,hO,n,c⟩:=ny ND aW h hF hk
   obtain⟨a1,a2,a3,a4,a5,a6⟩:=kZ h0 h1 ag ND aW aX h Fl dC dR Fs C x0 hF e hO n c
   have ce:∀{f z i j},CC t r p ε f z i j→bt 5 j i→lz (nC t i) (aa (x.1 0))=0 →
     lz (nC t j) (aa (x.1 0))=0→x=f:=fun K hij a b=>vA (e.trans (by
    rw[nk (bk h0 h1 _) (bk h0 h1 _) (ee h0 h1 _ _ hij) n K.n a b K.a K.b];exact K.e.symm))
   have uu:uc (x.1 0)=0→x=f1∨x=f3:=fun k=>by
    obtain⟨l2,l1 | l3⟩:=(dC.lU _ n c).1.1 k
    exacts[.inl (ce C.B (.inr rfl) l1 l2),.inr (ce C.D (.inr rfl) l2 l3)]
   have vv:nu (x.1 0)=0→x=fA:=fun k=>
    ce C.A (.inr rfl) ((dC.jt _ n c).1.1 k).1 ((dC.jt _ n c).1.1 k).2
   exact⟨fun z=>⟨a2 z,(uu (a1.1 z)).imp_right .inl⟩,fun z=> .inl ⟨vv (a3.1 z),a4 (a3.1 z)⟩,
    fun z=>⟨a6 z,(a5.1 z).elim (fun k=> .inr (uu k)) fun k=> .inl (vv k)⟩⟩
 · exact absurd (.inl rfl) k'
 · exact absurd (.inr rfl) k'
 · obtain⟨e,hO,n,-,c⟩:=nz h0 h1 ND aX h hF hk
   obtain⟨a1,a2,a3,a4,a5⟩:=oJ h0 h1 ag ND aW aX h Fl dC dR Fs C x0 hF e hO n c
   have uu:uR (cR x.1)=0→x=fm:=fun k=>by
    obtain⟨l1,l2⟩:=(dR.z _ n (by linarith[(bP _ (show cR x.1∈OMA.T7.O3 from hO)).1]) c).1.1 k
    exact vA (e.trans (by
     rw[nk (bA h0 h1 1) (bA h0 h1 2) (f6 h0 h1 2 1 (.inr rfl)) n C.nm l1 l2 C.m1 C.m2]
     exact C.em.symm))
   exact⟨fun z=>⟨a2 z,.inr (.inr (uu (a1.1 z)))⟩,fun z=> .inr ⟨uu (a3.1 z),a4 (a3.1 z)⟩,fun z=>absurd z a5⟩
lemma uz:(∃A:Set (aj S),A.Finite∧A.Nonempty∧(∀x∈A,h.bN x0 u x) ∧
    ∀x,h.bN x0 u x→∃γ:ck,h.aF γ.1 x∈A) ∧
    ∀x,h.bN x0 u x→h.dk x0 u x<0:=by
 have kT:=fun w x hx=>h.pS x0 w x Fs.u_smooth (lG (χu w)) (fun y=>Fs.u_eq w y.1 y.2.1 y.2.2) hx
 have dom:=fun x hx=>(show ∃w,(h.aF w x).1∈bW t (p+3*ε/2)from Fl.cN x.1 x.2.1).imp fun w hw=>
   (kD h0 h1 ag ND aW aX h Fl dC dR Fs C x0 (x:=h.aF w x) hw).1 (kT w x hx).1
 refine⟨?_,fun x hx=>?_⟩
 · obtain⟨A,hA,hA1,hA2⟩:=nY (act:=h.aF) (Γ:=ck) (P:=h.bN x0 u) (da h)
    (Set.toFinite {f1,f3,fm}) (fun w x hx=>(kT w x hx).1) fun x hx=>(dom x hx).imp fun _ k=>k.2
   obtain⟨γ,hγ⟩:=hA2 f1 ((kZ h0 h1 ag ND aW aX h Fl dC dR Fs C x0 C.B.C.mem C.B.e C.B.O C.B.n C.B.c).1.2
    ((dC.lU _ C.B.n C.B.c).1.2 ⟨C.B.b,.inl C.B.a⟩))
   exact⟨A,hA,⟨_,hγ⟩,hA1,hA2⟩
 · obtain⟨w,hw,-⟩:=dom x hx
   obtain⟨ϱ,r0,hr⟩:=(kT w x hx).2
   rw[hr]at hw
   exact(pos_iff_neg_of_mul_neg hw).1 r0
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af OMA.aQ
section
variable [MulAction W7 complexBall] {t:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {S:C₂→ C₂} {εc:W7 →* ℤˣ} {χu χN χF:W7 →* ℤˣ} {uc nu uR:ℂ→ℂ}
 {u N:C₂→ C₂} {F:C₂→ℂ} {δ:ℝ} {fA f1 f3 fm:aj S} {za z1 z3 wm:ℂ}
 (h0:0<t) (h1:t≤1/2) (ag:aI t) (ND:au e1' r p ε χ σ g1 g2)
 (aW:dJ t (p+3*ε/2)) (aX:dK t) (h:Ts r p ε χ σ g1 g2 εc S) (Fl:fl t r p ε χ σ)
 (dC:dr t (p+3*ε/2) uc nu) (dR:cW t δ uR)
 (Fs:FF t r p ε χ σ g1 g2 S χu χN χF uc nu uR u N F) (C:Cs t r p ε S fA f1 f3 fm za z1 z3 wm) (x0:aj S)
include h0 h1 ag ND aW aX h Fl dC dR Fs C
lemma tw (hfree:∀g∈ck,∀x:aj S,h.aF g x=x→ g=1):∃ZN:Finset (aj S),
    ec (fun γ:ck=>h.aF γ.1) (fun x:aj S=>N x.1=0) ZN ∧
    (∀x∈ZN,h.cF x0 N x≠0) ∧
    (∑ x∈ZN,if 0<h.cF x0 N x then(1:ℤ)else -1)=0:=by
 have A:=kZ h0 h1 ag ND aW aX h Fl dC dR Fs C x0 C.A.C.mem C.A.e C.A.O C.A.n C.A.c
 have M:=oJ h0 h1 ag ND aW aX h Fl dC dR Fs C x0 C.Cm.mem C.em C.Om C.nm C.cm
 have uA:nu za=0:=(dC.jt _ C.A.n C.A.c).1.2 ⟨C.A.a,C.A.b⟩
 have uM:uR wm=0:=(dR.z _ C.nm (by linarith[(bP _ (show wm∈OMA.T7.O3 from C.Om)).1]) C.cm).1.2 ⟨C.m1,C.m2⟩
 have hP:∀w (x:aj S),N x.1=0→N (h.aF w x).1=0:=fun w x hx=>by
   change N (ai w x.1)=0
   rw[Fs.jV w x.1 x.2.1 x.2.2,hx,map_zero,smul_zero]
 have hI:=fun w (x:aj S) hx=>h.o7 x0 w x Fs.gC (lG (χN w))
   (fun y=>Fs.jV w y.1 y.2.1 y.2.2) hx (um h0 h1 ag w x.2.1)
 have dom:=fun(x:aj S) (hx:N x.1=0)=>(Fl.cN x.1 x.2.1).imp fun w hw=>
   (kD h0 h1 ag ND aW aX h Fl dC dR Fs C x0 (x:=h.aF w x) hw).2.1 (hP w x hx)
 obtain⟨Z,hZ⟩:=nK (act:=h.aF) (Γ:=ck) (P:=fun x:aj S=>N x.1=0) (er h) (da h)
   (Set.toFinite {fA,fm}) hP fun x hx=>(dom x hx).imp fun _ k=>k.imp And.left And.left
 refine⟨Z,hZ,fun x hx h'=>?_,uy (act:=h.aF) (Γ:=ck) (P:=fun x:aj S=>N x.1=0)
   (er h) (da h) hfree (s:=fun x=>if 0<h.cF x0 N x then(1:ℤ)else -1) (f:=fA) (g:=fm)
   (fun w=>⟨hP w _ (A.2.2.1.2 uA),?_⟩) (fun w=>⟨hP w _ (M.2.2.1.2 uM),?_⟩) (fun x hx=>?_)
   (C.A.C.card h) (C.Cm.card h) hZ⟩
 · obtain⟨w,hw⟩:=dom x (hZ.1 x hx)
   obtain⟨ϱ,-,hr⟩:=hI w x (hZ.1 x hx)
   rw[hr,h',xH]at hw
   exact hw.elim (fun k=>lt_irrefl _ k.2) fun k=>lt_irrefl _ k.2
 · obtain⟨ϱ,r0,hr⟩:=hI w _ (A.2.2.1.2 uA)
   exact xT (by rw[hr];exact(vF r0 (A.2.2.2.1 uA)).not_gt)
 · obtain⟨ϱ,r0,hr⟩:=hI w _ (M.2.2.1.2 uM)
   exact yo (by rw[hr];exact mul_pos r0 (M.2.2.2.1 uM))
 · obtain⟨w,hw⟩:=dom x hx
   exact hw.imp (fun k=>⟨w⁻¹,by rw[←k.1,mO h]⟩) fun k=>⟨w⁻¹,by rw[←k.1,mO h]⟩
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af OMA.aQ
section
variable [MulAction W7 complexBall] {t:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {S:C₂→ C₂} {εc:W7 →* ℤˣ} {χu χN χF:W7 →* ℤˣ} {uc nu uR:ℂ→ℂ}
 {u N:C₂→ C₂} {F:C₂→ℂ} {δ:ℝ} {fA f1 f3 fm:aj S} {za z1 z3 wm:ℂ}
 (h0:0<t)
include h0
lemma qF (L:C₂ →L[ℝ] C₂):J2 L 0=0:=by
 have:(![0,0]:C₂)=0:=by ext i;fin_cases i<;>rfl
 simp[J2,dx,this]
lemma qC (h1:t≤1/2) (ag:aI t) {w:W7} (hw:dB w=1) {z:C₂}
   (hz:z∈complexBall) (s:ℤˣ):
   DifferentiableAt ℝ (fun y=>(sR s:ℂ)*J2 (fderiv ℝ (ai w) y) 1) z ∧
    (sR s:ℂ)*J2 (fderiv ℝ (ai w) z) 1≠0:=by
 constructor
 · have k:DifferentiableAt ℝ (fderiv ℝ (ai w)) z:=
    (((fa h0 h1 ag w).contDiffAt (ci.mem_nhds hz)).fderiv_right (m:=∞) xj).differentiableAt (by simp)
   have k2:∀(v:C₂) (i:Fin 2),DifferentiableAt ℝ (fun y=>fderiv ℝ (ai w) y v i) z:=fun v i=>
    differentiableAt_pi.1 (k.clm_apply (xb v)) i
   exact(((k2 _ 0).mul (k2 _ 1)).sub ((k2 _ 1).mul (k2 _ 0))).const_mul _
 · have hd:=pI h0 h1 ag w hz
   rw[lB h0 h1 ag hw hz]at hd ⊢
   rw[kB]at hd
   rw[iy,w6]
   exact yL (vM.2 (lG s)) fun hc=>hd (by rw[hc,map_zero])
section
variable (h1:t≤1/2) (ag:aI t) (ND:au e1' r p ε χ σ g1 g2)
 (aW:dJ t (p+3*ε/2)) (aX:dK t) (h:Ts r p ε χ σ g1 g2 εc S) (Fl:fl t r p ε χ σ)
 (dC:dr t (p+3*ε/2) uc nu) (dR:cW t δ uR)
 (Fs:FF t r p ε χ σ g1 g2 S χu χN χF uc nu uR u N F) (C:Cs t r p ε S fA f1 f3 fm za z1 z3 wm) (x0:aj S)
include h1 ag ND aW aX h Fl dC dR Fs C
lemma rO (hε:∀i,εc (r7 i)=-1):∃ZF:Finset (aj S),
     ec (fun γ:ck=>h.aF γ.1) (fun x:aj S=>F x.1=0) ZF ∧
     (∀x∈ZF,h.bT x0 F x≠0) ∧
     (∑ x∈ZF,if 0<h.bT x0 F x then(1:ℤ)else -1)=0:=by
 have hP:∀w (x:aj S),F x.1=0→F (h.aF w x).1=0:=fun w x hx=>by
   change F (ai w x.1)=0
   rw[Fs.jO w x.1 x.2.1 x.2.2,hx,qF h0,xH]
 have hI:∀w,dB w=1→∀(x:aj S),F x.1=0 →
     ∃ϱ:ℝ,0<ϱ∧h.bT x0 F (h.aF w x)=ϱ*(((εc w:ℤˣ):ℤ):ℝ)*h.bT x0 F x:=by
   intro w hw x hx
   obtain⟨m1,m2⟩:=qC h0 h1 ag hw x.2.1 (χF w)
   refine h.ns x0 w x Fs.gA m1 m2 (fun y=>?_) hx
   rw[Fs.jO w y.1 y.2.1 y.2.2,lB h0 h1 ag hw y.2.1,iy,iy]
   ring
 have hall:∀x:aj S,F x.1=0→∃w,dB w=1∧h.bT x0 F (h.aF w x)<0 ∧
     h.aF w x∈({fA,f1,f3}:Set (aj S)):=by
   intro x hx
   obtain⟨w,hw⟩:=Fl.cN x.1 x.2.1
   have nm:=(kD h0 h1 ag ND aW aX h Fl dC dR Fs C x0 (x:=h.aF w x) hw).2.2 (hP w x hx)
   rcases vN (dB w)with hp | hp
   · exact⟨w,hp,nm⟩
   · obtain⟨l,hl,hl2⟩:∃l:Fin 7,l≠1∧h.aF (r7 l) (h.aF w x)=h.aF w x:=by
      rcases nm.2 with m | m | m<;>rw[m]
      exacts[⟨OMA.aL.e1 0,by decide,vA C.A.C.fi⟩,⟨OMA.aL.e1 2,by decide,vA C.B.C.fj⟩,
       ⟨OMA.aL.e1 2,by decide,vA C.D.C.fi⟩]
     exact⟨r7 l*w,by rw[map_mul,hp,ln,xT hl];rfl,by rw[da h,hl2];exact nm⟩
 have ne:∀x:aj S,F x.1=0→h.bT x0 F x≠0:=fun x hx h'=>by
   obtain⟨w,hw,n,-⟩:=hall x hx
   obtain⟨ϱ,-,hr⟩:=hI w hw x hx
   rw[hr,h',xH]at n
   exact lt_irrefl _ n
 obtain⟨Z,hZ⟩:=nK (act:=h.aF) (Γ:=ck) (P:=fun x:aj S=>F x.1=0) (er h) (da h)
   (Set.toFinite {fA,f1,f3}) hP fun x hx=>(hall x hx).imp fun _ k=>k.2.2
 refine⟨Z,hZ,fun x hx=>ne x (hZ.1 x hx),ux (act:=h.aF) (Γ:=ck) (P:=fun x:aj S=>F x.1=0)
   (er h) (da h) (μ:=r7 1) hP (fun x=>if 0<h.bT x0 F x then(1:ℤ)else -1)
   (fun g hg x hx=>?_) (fun x hx=>?_) hZ⟩<;>beta_reduce
 · obtain⟨ϱ,r0,hr⟩:=hI g (eM dB hg) x hx
   simp only[hr,eM εc hg,Units.val_one,Int.cast_one,w6,wB r0]
 · obtain⟨ϱ,r0,hr⟩:=hI (r7 1) (by rw[ln,yo rfl]) x hx
   have k:h.bT x0 F (h.aF (r7 1) x)=ϱ*-h.bT x0 F x:=by rw[hr,hε];simp
   rw[k]
   rcases lt_or_gt_of_ne (ne x hx)with l | l
   · rw[yo (mul_pos r0 (neg_pos.2 l)),xT l.not_gt,neg_neg]
   · rw[xT (vF r0 (neg_neg_of_pos l)).not_gt,yo l]
end
lemma n9 {H1' K1':Fin 5→ Set complexBall} {H2' K2':Fin 4→ Set complexBall}
  {HE' KE':Fin 2→ Set complexBall} {A1 A2:Set complexBall} {d:complexBall→ complexBall→ℝ}
  {δ1 δ2 δE δ':ℝ} (hH:ap H1' K1' H2' K2' HE' KE' A1 A2 d δ1 δ2 δE δ') {g:W7} (hg:g∈ck) {z:C₂}
  (hz:z∈complexBall) (h:ai g z=z):g=1:=
 hH.free c7 m9 (fun i j hij=>m8 fun he=>i7 j (by rwa[he]at hij)) (nc hg)
  (z:=⟨z,hz⟩) (vA ((b8 g hz).symm.trans h))
universe u' v'
lemma rR (h1:t≤1/10) (ag:aI t)
   (ND:au e1' r p ε χ σ g1 g2) (aW:dJ t (p+3*ε/2)) (aX:dK t)
   {d:complexBall→ complexBall→ℝ} {δ1 δ2 δE δ':ℝ}
   (hH:ap (H1 t) (K1 t) (H2 t) (K2 t) (HE t) (KE t) (bn (p+3*ε/2)) bo d δ1 δ2 δE δ')
   (hε:∀i,εc (r7 i)=-1) (Fl:fl t r p ε χ σ) (h:Ts r p ε χ σ g1 g2 εc S)
   (dC:dr t (p+3*ε/2) uc nu) (dR:cW t δ uR)
   (Fs:FF t r p ε χ σ g1 g2 S χu χN χF uc nu uR u N F)
   (hK:∃K0:Set C₂,IsCompact K0∧K0⊆complexBall∧∀x:aj S,∃w,ai w x.1∈K0):
   ¬(type_of% @OMA.S_arxiv_2308_04204.main.{u',v'}):=by
 have h1':t≤1/2:=by linarith
 obtain⟨fA,f1,f3,fm,za,z1,z3,wm,C⟩:=rX h0 ag ND aW aX h Fl h1
 obtain⟨K0,k1,k2,k3⟩:=hK
 obtain⟨⟨A,hA,hAn,hA0,hA1⟩,hneg⟩:=uz h0 h1' ag ND aW aX h Fl dC dR Fs C fA
 obtain⟨ZN,n1,n2,n3⟩:=tw h0 h1' ag ND aW aX h Fl dC dR Fs C fA
   fun g hg x hx=>n9 h0 hH hg x.2.1 (vr Subtype.val hx)
 obtain⟨ZF,d1,d2,d3⟩:=rO h0 h1' ag ND aW aX h Fl dC dR Fs C fA hε
 have R:=fun(γ:ck) (x:aj S)=>lB h0 h1' ag (eM dB γ.2) x.2.1
 refine rT h fA ck (fun γ=>eM εc γ.2) (fun γ=>uo h0 h1' ag γ.2)
   (fun γ z hz he=>vA (n9 h0 hH γ.2 hz he)) (fun K hK hc=>?_)
   k1 k2 k3 Fs.u_smooth Fs.gC Fs.gA (fun γ x=>?_) (fun γ x=>?_) (fun γ x=>?_)
   (fun x=>Fs.jW x.1 x.2.1 x.2.2) hA hAn hA0 hA1 hneg n1 d1 n2 d2 n3 d3
 · have cont:∀w:W7,Continuous fun z:complexBall=>w•z:=fun w=>
    continuous_induced_rng.2 (((fa h0 h1' ag w).continuousOn.comp_continuous
     xc fun z=>z.2).congr fun z=>b8 w z.2)
   have hc':IsCompact (Subtype.val ⁻¹' K:Set complexBall):=by
    rwa[Subtype.isCompact_iff,Subtype.image_preimage_coe,Set.inter_eq_right.2 hK]
   refine((hH.proper cont _ hc').preimage (x3.injOn (s:=_))).subset ?_
   rintro γ ⟨y,⟨x,hx,rfl⟩,hy⟩
   exact⟨γ.1•⟨x,hK hx⟩,⟨⟨x,hK hx⟩,hx,rfl⟩,by
    change(γ.1•(⟨x,hK hx⟩:complexBall)).1∈K
    rwa[←b8]⟩
 · rw[Fs.u_eq γ.1 x.1 x.2.1 x.2.2,eM χu γ.2,gk,one_smul,R γ x]
   rfl
 · rw[Fs.jV γ.1 x.1 x.2.1 x.2.2,eM χN γ.2,gk,one_smul,R γ x]
   rfl
 · rw[Fs.jO γ.1 x.1 x.2.1 x.2.2,eM χF γ.2,gk,Complex.ofReal_one,wO,R γ x,iy]
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af OMA.aQ
universe u' v'
set_option maxHeartbeats 1000000 in
lemma rS
   (HF:∀ [MulAction W7 complexBall] (t e1' r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ)
    (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ) (εc:W7 →* ℤˣ) (S:C₂→ C₂) (uc nu uR:ℂ→ℂ) (δ:ℝ),
    0<t→t≤1/10→aI t→au e1' r p ε χ σ g1 g2→dJ t (p+3*ε/2)→dK t →
    fl t r p ε χ σ→Ts r p ε χ σ g1 g2 εc S→dr t (p+3*ε/2) uc nu→cW t δ uR →
    ∃(χu χN χF:W7 →* ℤˣ) (u N:C₂→ C₂) (F:C₂→ℂ),FF t r p ε χ σ g1 g2 S χu χN χF uc nu uR u N F)
   (HK:∀ [MulAction W7 complexBall] (t e1' r p ε:ℝ) (χ:ℝ→ℝ) (σ:ℝ×ℝ×ℝ→ℝ)
    (g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ) (εc:W7 →* ℤˣ) (S:C₂→ C₂),
    0<t→t≤1/10→aI t→au e1' r p ε χ σ g1 g2→dJ t (p+3*ε/2)→dK t →
    fl t r p ε χ σ→Ts r p ε χ σ g1 g2 εc S→p+3*ε/2<1 →
    ∀k:Fin 4,∃c:ℝ,c<1∧∀y∈complexBall,S y=y→y∈bW t (p+3*ε/2) →
     y∈V4 r p ε χ σ k→ normSq (y 0)+normSq (y 1)≤c):
   ¬(type_of% @OMA.S_arxiv_2308_04204.main.{u',v'}):=by
 obtain⟨e1',r,p,ε,χ,a1,a2,a3,a4,a5,b1,b2,b3,b4,b5⟩:=oY
 obtain⟨c1,c2,c3,c4,c5,c6,c7,c8,c9⟩:=oV a1 a2 a3 a4 a5
 obtain⟨σ,g1,g2,hz,L1,L2,d1,d2,d3,d4,d5,d6⟩:=oZ (lo:=-1) (hi:=2) (s0:=1)
   b1 b4 b5 b2 c1 c2 c3 c4 c5 c6 c7 c8 c9 xj (by norm_num) (by norm_num)
 have r0:0<r:=by linarith
 have r1:r<1/16:=by linarith
 have hp:p^2=1-r^2/2:=by
   rw[a4]
   exact vI (by nlinarith)
 have hr2:r^2<1/256:=by nlinarith
 have hr0:0<r^2:=by positivity
 have p0:0≤p:=by rw[a4];exact xv _
 have ND:au e1' r p ε χ σ g1 g2:=⟨a1,a2,c3,c2,c4,hp,r1,c7,c6,c8,c9,b1,b2,b3,b4,hz,L1,
   L2,d1,d2,d3,d4,d5,d6⟩
 have ha:9/10<p+3*ε/2:=by
   have:9/10<p:=by
    by_contra hc
    nlinarith
   linarith
 have ha1:p+3*ε/2<1:=by
   rw[a5]
   by_contra hc
   have h2:(1-3*r^2/16)^2≤p^2:=vD (by linarith) (by linarith) 2
   nlinarith
 obtain⟨t0,a0,a1,H0⟩:=nQ (a1:=p+3*ε/2) (by linarith) ha1
 obtain⟨t1,b0,H1'⟩:=OMA.T7.bd.rZ (p+3*ε/2) (by linarith) ha1
 obtain⟨t2,c0,H2'⟩:=OMA.T7.bd.r5
 obtain⟨εc,hε⟩:∃εc:W7 →* ℤˣ,∀i,εc (r7 i)=-1:=
   ⟨(
    ∏ j:Fin 7,Pi.evalMonoidHom (fun _:Fin 7=>ℤˣ) j).comp OMA.aL.c7,fun i=>by
    rw[MonoidHom.comp_apply,MonoidHom.finset_prod_apply,gO]
    simp⟩
 obtain⟨t,h0,l⟩:∃t,0<t∧t≤min (min t0 t1) (min t2 (1/10)):=
   ⟨_,y5 (y5 a0 b0) (y5 c0 (by norm_num)),xj⟩
 simp only[le_min_iff]at l
 obtain⟨⟨l0,l1⟩,l2,l3⟩:=l
 have h1':t≤1/2:=l0.trans a1
 obtain⟨A,ag⟩:=r6 h0 h1'
 letI:=A
 have hT:=(H0 t h0 l0).1
 have aW:dJ t (p+3*ε/2):=fun z hz hα=>kH h0 h1' (by linarith) ha1 hT hz hα
 have aX:dK t:=fun z hz h=>kI h0 h1' hz h
 obtain⟨δ1,δ2,δE,δ',-,-,-,-,hH⟩:=ok h0 h1' ha ha1 hT ag
 obtain⟨Fl,-,S,h⟩:=pW h0 h1' ag ND (fun _ _=>rfl) hH εc hε
 obtain⟨uc,nu,dC⟩:=H1' t h0 l1
 obtain⟨δ,uR,dR⟩:=H2' t h0 l2
 obtain⟨χu,χN,χF,u,N,F,Fs⟩:=HF t e1' r p ε χ σ g1 g2 εc S uc nu uR δ h0 l3 ag ND aW aX Fl h dC dR
 refine rR h0 l3 ag ND aW aX hH hε Fl h dC dR Fs ?_
 choose c hc hcy using HK t e1' r p ε χ σ g1 g2 εc S h0 l3 ag ND aW aX Fl h ha1
 refine⟨⋃ k,{z:C₂ | normSq (z 0)+normSq (z 1)≤c k},isCompact_iUnion fun k=>
   (isCompact_closedBall (0:C₂) 1).of_isClosed_subset (isClosed_le ((Complex.continuous_normSq.comp
    (xt 0)).add (Complex.continuous_normSq.comp (xt 1))) vt)
    fun z hz=>?_,fun z hz=>?_,fun x=>?_⟩
 · have:=hc k
   simp only[Set.mem_setOf_eq,wV]at hz
   rw[mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg zero_le_one,yp]
   constructor<;>refine(sq_le_one_iff₀ (norm_nonneg _)).1 ?_<;>linarith[vn ‖z 0‖,vn ‖z 1‖]
 · obtain⟨k,hk⟩:=wo.1 hz
   have:=lt_of_le_of_lt hk (hc k)
   simpa[complexBall,wV,Fin.sum_univ_two]using this
 · obtain⟨w,hw⟩:=Fl.cN x.1 x.2.1
   obtain⟨k,hk⟩:=wo.1 (Fl.fk hw)
   exact⟨w,wo.2 ⟨k,hcy k _ (ic w x.1 x.2.1) (h.aF w x).2.2 hw hk⟩⟩
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af OMA.aQ
def Wl (n:Fin 3→ℝ) (ζ:ℂ):ℝ:=n 0*(2*ζ.re)+n 1*(2*ζ.im)-n 2*(1+normSq ζ)
lemma kc {n:Fin 3→ℝ} {ζ:ℂ} (h:normSq ζ<1) (hn:0≤lz n (aa ζ)):0≤Wl n ζ:=by
 have d:0<1-normSq ζ:=by linarith
 have e:lz n (aa ζ)*(1-normSq ζ)=Wl n ζ:=by
  change(n 0*(2*ζ.re/(1-normSq ζ))+n 1*(2*ζ.im/(1-normSq ζ)) -
   n 2*((1+normSq ζ)/(1-normSq ζ)))*_=_
  unfold Wl
  have:=d.ne'
  field_simp
 exact e▸mul_nonneg hn d.le
lemma nw {m:ℕ} (n:Fin m→Fin 3→ℝ) (s:ℝ) (hne:∀x y:ℝ,x*x+y*y=1→0≤s*y →
   (∀i,0≤n i 0*x+n i 1*y-n i 2)→False):∃c:ℝ,0≤c∧c<1∧∀ζ:ℂ,
   normSq ζ<1→0≤s*ζ.im→(∀i,0≤lz (n i) (aa ζ))→ normSq ζ≤c:=by
 have hK:IsCompact (Metric.closedBall (0:ℂ) 1∩({ζ | 0≤s*ζ.im}∩⋂ i,{ζ | 0≤Wl (n i) ζ})):=
   (isCompact_closedBall _ _).inter_right ((isClosed_le vt (vt.mul
     Complex.continuous_im)).inter (isClosed_iInter fun i=>isClosed_le vt
     (((vt.mul (vt.mul Complex.continuous_re)).add
     (vt.mul (vt.mul Complex.continuous_im))).sub
     (vt.mul (vt.add Complex.continuous_normSq)))))
 obtain⟨m,hm,hmax⟩:=(hK.insert 0).exists_isMaxOn (Set.insert_nonempty _ _) Complex.continuous_normSq.continuousOn
 refine⟨normSq m,wj m,?_,fun ζ h1 h2 h3=>hmax (Or.inr ⟨?_,h2,
   Set.mem_iInter.2 fun i=>kc h1 (h3 i)⟩)⟩
 · rcases hm with rfl | ⟨hb,hs,hw⟩
   · simp
   · have hb:=mem_closedBall_zero_iff.1 hb
     refine y7 (by rw[wV];nlinarith[norm_nonneg m]) fun e=>
      hne m.re m.im (by rw[←vT,e]) hs fun i=>?_
     have:=Set.mem_iInter.1 hw i
     change 0≤n i 0*(2*m.re)+n i 1*(2*m.im)-n i 2*(1+normSq m)at this
     rw[e]at this
     linarith
 · rw[mem_closedBall_zero_iff]
   rw[wV]at h1
   nlinarith[norm_nonneg ζ]
lemma sJ {t:ℝ} (h0:0<t) (h1:t≤1/2):∃c:ℝ,0≤c∧c<1∧∀ζ:ℂ,
   normSq ζ<1→0≤-1*ζ.im→(∀i,0≤lz (nC t i) (aa ζ))→ normSq ζ≤c:=by
 refine nw _ _ fun x y hN hy hw=>?_
 obtain⟨c,s,r,p,k,e,c0,s0,r0,p0,k0,q1,q2,q3,q4⟩:=fY h0 h1
 rw[e]at hw
 have w0:0≤-c*x+0*y- -s:=hw 0
 have w1:0≤-r*x+p*y- -k:=hw 1
 have w2:0≤0*x+k*y- -p:=hw 2
 have w3:0≤r*x+p*y- -k:=hw 3
 have w4:0≤c*x+0*y- -s:=hw 4
 obtain⟨X,X0,hX,b1,b2⟩:∃X,0≤X∧X^2=x*x∧c*X≤s∧r*X-p*y≤k:=by
   rcases zf 0 x with h | h
   exacts[⟨x,h,by ring,by linarith,by linarith⟩,⟨-x,by linarith,by ring,by linarith,by linarith⟩]
 obtain⟨Y,rfl⟩:∃Y,y=-Y:=⟨-y,by ring⟩
 have Y0:0≤Y:=by linarith
 have hXY:X^2+Y^2=1:=by linarith
 have b2':s*k*X+c*p*Y≤c*k:=by
   rw[q4]
   linarith[vq b2 c0.le]
 have z1:0≤k*X*(s-c*X):=mul_nonneg (mul_nonneg k0.le X0) (by linarith)
 have z2:0≤c*Y*(p-k*Y):=mul_nonneg (mul_nonneg c0.le Y0) (by linarith)
 have z3:k*X*(s-c*X)+c*Y*(p-k*Y)=s*k*X+c*p*Y-c*k:=by
   linear_combination (-(c*k))*hXY
 have a1:X=0∨c*X=s:=by
   rcases vE.1 (by linarith:k*X*(s-c*X)=0)with h | h
   exacts[Or.inl ((vE.1 h).resolve_left k0.ne'),Or.inr (by linarith)]
 have a2:Y=0∨k*Y=p:=by
   rcases vE.1 (by linarith:c*Y*(p-k*Y)=0)with h | h
   exacts[Or.inl ((vE.1 h).resolve_left c0.ne'),Or.inr (by linarith)]
 rcases a1 with rfl | rfl<;>rcases a2 with rfl | rfl
 · norm_num at hXY
 · have:k^2*Y^2=k^2:=by rw[show Y^2=1 by linarith,w6]
   linarith[vQ k Y 2]
 · have:c^2*X^2=c^2:=by rw[show X^2=1 by linarith,w6]
   linarith[vQ c X 2]
 · have h3:(c*X)^2*k^2=c^2*r^2:=by rw[←vQ,q4,vQ]
   exact xf 2 c0.ne' (by
    linear_combination (c^2*k^2)*hXY-h3-c^2*q2+c^2*q3:c^2=0)
lemma lq {t:ℝ} (h0:0<t) (h1:t≤1/2):∃c:ℝ,0≤c∧c<1∧∀ζ:ℂ,
   normSq ζ<1→0≤1*ζ.im→(∀i,0≤lz (nR t i) (aa ζ))→ normSq ζ≤c:=by
 refine nw _ _ fun x y hN hy hw=>?_
 obtain⟨u,j,e,he,u0,j0,e0,-,q2,-⟩:=dY h0 h1
 rw[he]at hw
 have w0:0≤-u*x+0*y- -(t*u):=hw 0
 have w1:0≤-1*x+-j*y- -j:=hw 1
 have w2:0≤t*e*x+-((1+t^2)*e)*y- -e:=hw 2
 have w3:0≤u*x+0*y- -(t*u):=hw 3
 have b0:x≤t:=xk (by linarith) u0
 have b3:-t≤x:=xk (by linarith) u0
 have b1:t*x+y≤1:=by
   have:=mul_nonneg h0.le w1
   rw[show t*(-1*x+-j*y- -j)=1-t*x-y by linear_combination (1-y)*q2]at this
   linarith
 have b2:(1+t^2)*y≤1+t*x:=xk (by linarith) e0
 have t2:t^2≤1/4:=by nlinarith
 have t0:0<t^2:=by positivity
 rcases xK x 0 with hx | hx
 · have a2:((1+t^2)*y)^2≤1:=
    pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith[mul_nonneg h0.le (neg_nonneg.2 hx)])
   have a3:x^2≤t^2:=sq_le_sq' b3 b0
   rw[vQ,show y^2=1-x^2 by linarith]at a2
   have:=vq (by linarith:1-t^2≤1-x^2) (vn (1+t^2))
   have a6:0<t^2*(1-t^2-t^2*t^2):=mul_pos t0 (by nlinarith)
   nlinarith
 · have a1:y^2≤(1-t*x)^2:=vD (by linarith) (by linarith) 2
   have a3:0≤x*(1+t^2)-2*t:=by
    by_contra h
    linarith[vF hx (vY.1 h)]
   linarith[vy b0 (by positivity:0≤1+t^2),
    vq (by linarith:1+t^2≤1+1/4) h0.le]
lemma oU {t:ℝ} (h0:0<t) (h1:t≤1/2):∃C:ℝ,0<C∧∀z∈complexBall,
  0≤lz (nC t 0) (aa (z 0))→0≤lz (nC t 4) (aa (z 0))→∀b:ℝ,b≤1 →
   ah z^2+normSq (nl z)≤b →
   normSq (z 0)+normSq (z 1)≤1-(1-b)/C:=by
 obtain⟨c,s,r,p,k,e,c0,s0,r0,p0,k0,q1,q2,q3,q4⟩:=fY h0 h1
 refine⟨c,c0,fun z hz hA hB b hb1 hb=>?_⟩
 have w0:=kc (et hz) hA
 have w4:=kc (et hz) hB
 rw[e]at w0 w4
 change 0≤-c*(2*(z 0).re)+0*(2*(z 0).im)- -s*(1+normSq (z 0))at w0
 change 0≤c*(2*(z 0).re)+0*(2*(z 0).im)- -s*(1+normSq (z 0))at w4
 have hc:=cE hz
 generalize nx z=x at *
 generalize ah z=α at *
 generalize nl z=l at *
 have hC:0<normSq (aq x α):=wk.2 (bY x α)
 have m0:=lX (-c) 0 (-s) x α l
 have m4:=lX c 0 (-s) x α l
 rw[hc]at m0 m4
 have ha:0<1+α^2:=by positivity
 have n0:0≤-c*Real.sinh (2*x)- -s*Real.cosh (2*x):=by
  refine vz ?_ ha
  linarith[mul_nonneg w0 hC.le]
 have n4:0≤c*Real.sinh (2*x)- -s*Real.cosh (2*x):=by
  refine vz ?_ ha
  linarith[mul_nonneg w4 hC.le]
 have n5:(c*Real.sinh (2*x))^2≤(s*Real.cosh (2*x))^2:=sq_le_sq' (by linarith) (by linarith)
 have n8:Real.cosh (2*x)≤c:=by
  refine wX ?_ c0.le
  have k:Real.cosh (2*x)^2=c^2+((c*Real.sinh (2*x))^2-(s*Real.cosh (2*x))^2):=by
   linear_combination (-(Real.cosh (2*x)^2))*q1+c^2*wN (2*x)
  linarith
 have a1:α^2≤1:=by linarith[wj l]
 have hCc:normSq (aq x α)≤c:=by
  have k:normSq (aq x α)=Real.cosh x^2+α^2*Real.sinh x^2:=by
   rw[vT]
   change Real.cosh x*Real.cosh x+α*Real.sinh x*(α*Real.sinh x)=_
   ring
  linarith[yv x,vy a1 (vn (Real.sinh x))]
 have val:normSq (z 0)+normSq (z 1) =
   1-(1-α^2-normSq l)/normSq (aq x α):=by
  rw[show z 0=aS x α/aq x α by rw[←hc];rfl,show z 1=l/aq x α by rw[←hc];rfl,
   wL,wL]
  have hC':=hC.ne'
  have hs:=iN x α
  field_simp
  linarith
 rw[val]
 linarith[div_le_div_of_nonneg_left (by linarith:0≤1-b) hC hCc,
  div_le_div_of_nonneg_right (by linarith:1-b≤1-α^2-normSq l) hC.le]
lemma ni {U:Set (ℝ×ℝ×ℝ)} {J:Set ℝ} {y h h':ℝ×ℝ×ℝ→ℝ} {D:ℝ×ℝ×ℝ→ℂ}
  {G:ℝ× ℂ→ℝ×ℝ×ℝ} (L:bc U J y h D G) {ζ:ℂ} (hζ:ζ.im∈J) {z:C₂}
  (hz:z=aP h' G (ζ,0)):co z∈U∧D (co z)=0:=by
 have hb:(0:ℂ)∈Metric.ball (0:ℂ) 1:=Metric.mem_ball_self one_pos
 have hq:=L.cX _ hζ 0 hb
 have hc:co z=G (ζ.im,0):=by rw[hz];exact fw (L.gF _ hq)
 rw[hc]
 exact⟨hq,L.ir _ hζ 0 hb⟩
lemma uW {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ} {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ}
  (ND:au e1' r p ε χ σ g1 g2) {α l m:ℝ} (hq:(α,l,m)∈N1 σ (-1) 2)
  (hD:D1 p r ε σ (α,l,m)=0):α^2+(l*l+m*m)≤(p+3*ε/2)^2:=by
 obtain⟨hb,hs⟩:=hq
 have k1:=iu.1 ((ND.hz α l m hb (σ (α,l,m))).2 rfl)
 obtain⟨s,hs'⟩:∃s,s=σ (α,l,m):=⟨_,rfl⟩
 have hD1:(-Real.sin (ax (σ (α,l,m)))*α+Real.cos (ax (σ (α,l,m)))*l)/kk p r ε (σ (α,l,m))=0:=
  vr Complex.re hD
 have hD2:m/kk p r ε (σ (α,l,m))=0:=vr Complex.im hD
 rw[←hs']at k1 hD1 hD2 hs
 have hk:kk p r ε s≠0:=by
  have:=kA ND.p0 ND.r0 ND.br ND.bZ ND.gR hs
  exact(vG.2 (by linarith)).ne'
 have j1:=(wR.1 hD1).resolve_right hk
 have j2:=(wR.1 hD2).resolve_right hk
 have hsc:=Real.sin_sq_add_cos_sq (ax s)
 have hv:α^2+(l*l+m*m)=dd p r ε s^2:=by
  rw[←k1,j2]
  linear_combination (-(α^2+l^2))*hsc +
   (-Real.sin (ax s)*α+Real.cos (ax s)*l)*j1
 have c0:0≤Real.cos (ax s):=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith[gr s,ym],gq s⟩
 have s0:0≤Real.sin (ax s):=
  Real.sin_nonneg_of_nonneg_of_le_pi (gr s) (by linarith[gq s,ym])
 have b1:=vy (Real.cos_le_one (ax s)) ND.p0.le
 have b2:=mul_nonneg c0 ND.p0.le
 have b3:=vy (Real.sin_le_one (ax s)) ND.r0.le
 have b4:=mul_nonneg s0 ND.r0.le
 have b5:=vq hs.1.le ND.br.le
 have b6:=vq hs.2.le ND.br.le
 have hp:7/8<p:=by
  have h1:r^2<1/256:=by nlinarith[ND.r0,ND.lu]
  by_contra h
  nlinarith[ND.p0,ND.p2]
 have h9:=ND.bj
 have h10:=ND.e4
 have h11:=ND.br
 rw[hv]
 refine sq_le_sq' ?_ ?_<;>unfold dd<;>linarith
lemma uX {χ:ℝ→ℝ} {lo α l m:ℝ} (hq:(α,l,m)∈N2 χ lo) (hD:D2 (α,l,m)=0):
  α^2+(l*l+m*m)≤1/4:=by
 obtain⟨⟨⟨hb,hl⟩,-⟩,hy⟩:=hq
 have hb':α^2+l^2+m^2<1:=hb
 have hl':0<l:=hl
 have hK:OMA.ap.K2 (α,l,m)≠0:=
  (vG.2 (show 0<1-l^2 by linarith[vn α,vn m])).ne'
 have h1:α/OMA.ap.K2 (α,l,m)=0:=vr Complex.re hD
 have h2:m/OMA.ap.K2 (α,l,m)=0:=vr Complex.im hD
 have j1:=(wR.1 h1).resolve_right hK
 have j2:=(wR.1 h2).resolve_right hK
 have hy2:aZ χ (α/OMA.ap.K2 (α,l,m)) (m/OMA.ap.K2 (α,l,m)) l<1/2:=hy.2
 rw[h1,h2,aZ,show gg 0 0 l=1 by norm_num[gg,uu],w6,sub_self,xH,add_zero]at hy2
 rw[j1,j2]
 nlinarith
section
variable [MulAction W7 complexBall] {t:ℝ} {e1' r p ε:ℝ} {χ:ℝ→ℝ} {σ:ℝ×ℝ×ℝ→ℝ}
 {g1 g2:ℝ× ℂ→ℝ×ℝ×ℝ} {S:C₂→ C₂} {εc:W7 →* ℤˣ}
lemma nh {a:ℝ} {y:C₂} (hy:y∈bW t a) (h1:¬ah y≤-a) (h2:¬1/2≤Tw (ak y)):
  0≤lz (nC t 0) (aa (y 0))∧0≤lz (nC t 4) (aa (y 0)):=by
 obtain⟨z,(⟨-,h⟩ | ⟨h,-⟩) | ⟨-,h⟩,rfl⟩:=hy
 exacts[absurd h h1,⟨vH.1 (h 0),vH.1 (h 1)⟩,absurd h h2]
lemma tX (h0:0<t) (h1:t≤1/2) (ND:au e1' r p ε χ σ g1 g2)
   (aW:dJ t (p+3*ε/2)) (aX:dK t) (h:Ts r p ε χ σ g1 g2 εc S)
   (ha:p+3*ε/2<1) (k:Fin 4):
   ∃c:ℝ,c<1∧∀y∈complexBall,S y=y→y∈bW t (p+3*ε/2) →
    y∈V4 r p ε χ σ k→ normSq (y 0)+normSq (y 1)≤c:=by
 have hp:=jx ND
 have hε:=ND.br
 rcases iY k with rfl | rfl | rfl | rfl
 · obtain⟨c,-,c1,hc⟩:=sJ h0 h1
   refine⟨c,c1,fun y hy he hF hk=>?_⟩
   obtain⟨e,-,n,w⟩:=ny ND aW h (y:=⟨y,hy,he⟩) hF hk
   replace n:normSq (y 0)<1:=n
   have k1:ah y< -(p+ε):=(ct _ (show y 0∈O0 p ε from hk.2)).1
   rw[show y 1=0 from wd e 1,map_zero,add_zero]
   refine hc _ n ?_ w
   by_contra hcon
   have:0≤2*(y 0).im/(‖1-y 0^2‖+(1-normSq (y 0))):=
    ze (by linarith) (by linarith[norm_nonneg (1-y 0^2)])
   linarith[show ah y=2*(y 0).im/(‖1-y 0^2‖+(1-normSq (y 0)))from rfl]
 · obtain⟨C,C0,hC⟩:=oU h0 h1
   have a0:0<p+3*ε/2:=by linarith
   have hb:(p+3*ε/2)^2<1:=by nlinarith
   refine⟨1-(1-(p+3*ε/2)^2)/C,by linarith[yj (sub_pos.2 hb) C0],fun y hy he hF hk=>?_⟩
   have wn:=nh hF (vY.2 (ND.eW hk).1) (vY.2 (by linarith[ND.jl hk]))
   obtain⟨hO,hs⟩:=il h ⟨y,hy,he⟩ hk
   obtain⟨q1,q2⟩:=ni (ζ:=c4 r p ε χ σ 1 y) (h':=fun _=>0) (z:=y) ND.L1 hO hs
   refine hC y hy wn.1 wn.2 _ hb.le ?_
   rw[vT]
   exact uW ND q1 q2
 · obtain⟨C,C0,hC⟩:=oU h0 h1
   refine⟨1-(1-1/4)/C,by linarith[yj (by norm_num:(0:ℝ)<1-1/4) C0],fun y hy he hF hk=>?_⟩
   obtain⟨m1,m2,m3⟩:=ND.ez hk
   have wn:=nh hF (vY.2 (by linarith)) (vY.2 (by linarith))
   obtain⟨hO,hs⟩:=il h ⟨y,hy,he⟩ hk
   obtain⟨q1,q2⟩:=ni (ζ:=c4 r p ε χ σ 2 y) (h':=OMA.ap.h2 χ) (z:=y) ND.L2 hO hs
   refine hC y hy wn.1 wn.2 _ (by norm_num) ?_
   rw[vT]
   exact uX q1 q2
 · obtain⟨c,c0,c1,hc⟩:=lq h0 h1
   refine⟨1-((1-c)/2)^2,by
    have:=xZ (by linarith:0<(1-c)/2) 2
    linarith,fun y hy he hF hk=>?_⟩
   obtain⟨e,-,n,-,w⟩:=nz h0 h1 ND aX h (y:=⟨y,hy,he⟩) hF hk
   have k1:3/8<Tw (aa (cR y)):=(bP _ (show cR y∈OMA.T7.O3 from hk.2)).1
   have e':y=aw (cR y,0):=e
   replace n:normSq (cR y)<1:=n
   replace w:∀i,0≤lz (nR t i) (aa (cR y)):=w
   generalize cR y=v at *
   have d0:0<1-normSq v:=by linarith
   have hv:=hc v n (by
    by_contra hcon
    have:Tw (aa v)≤0:=ye
     (ye (by linarith:2*v.im≤0) d0.le) (xv _)
    linarith) w
   rw[l6]at e'
   have y0:y 0=((aa v 0/aa v 2:ℝ):ℂ):=wd e' 0
   have y1:y 1=((aa v 1/aa v 2:ℝ):ℂ):=wd e' 1
   have q0:aa v 0=2*v.re/(1-normSq v):=rfl
   have q1:aa v 1=2*v.im/(1-normSq v):=rfl
   have q2:aa v 2=(1+normSq v)/(1-normSq v):=rfl
   have N0:=wj v
   have hN:=vT v
   rw[y0,y1,wQ,wQ,q0,q1,q2]
   generalize normSq v=M at *
   have M0:0<1+M:=by linarith
   have val:2*v.re/(1-M)/((1+M)/(1-M))*(2*v.re/(1-M)/((1+M)/(1-M))) +
     2*v.im/(1-M)/((1+M)/(1-M))*(2*v.im/(1-M)/((1+M)/(1-M))) =
     1-((1-M)/(1+M))^2:=by
    rw[vJ d0.ne',vJ d0.ne']
    have M1:=M0.ne'
    field_simp
    linear_combination (-4:ℝ)*hN
   rw[val]
   have f1:(1-c)/2≤(1-M)/(1+M):=by
    rw[yb two_pos M0]
    nlinarith[mul_nonneg (sub_nonneg.2 c1.le) d0.le]
   have f2:=vD (by linarith:0≤(1-c)/2) f1 2
   linarith
end
end OMA.T7
namespace OMA.T7
open OMA.ap OMA.aL OMA.af OMA.aQ
universe u' v'
lemma si:¬(type_of% @OMA.S_arxiv_2308_04204.main.{u',v'}):=by
 refine rS ?_ ?_
 · intro _ t e1' r p ε χ σ g1 g2 εc S uc nu uR δ h0 h1 ag ND aW aX Fl h dC dR
   exact nN h0 (by linarith) ag ND aW aX Fl h dC dR
 · intro _ t e1' r p ε χ σ g1 g2 εc S h0 h1 ag ND aW aX Fl h ha k
   exact tX h0 (by linarith) ND aW aX h ha k
end OMA.T7
end
open OMA.S_arxiv_2308_04204 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_04204.main) := OMA.T7.si
