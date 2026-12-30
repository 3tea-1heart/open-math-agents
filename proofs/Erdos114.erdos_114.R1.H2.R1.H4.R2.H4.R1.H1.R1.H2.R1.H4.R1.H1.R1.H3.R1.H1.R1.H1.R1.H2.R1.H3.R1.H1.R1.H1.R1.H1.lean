import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

namespace GolfCroftWrap
open Real renaming pi→za,sin→zb,cos→zh,dist_eq→zl,sin_eq_zero_iff→zv,pi_pos→zK,sin_add_pi→zL,coe_toNNReal→zN,volume_Ioc→zR,volume_Icc→zS,norm_eq_abs→zX
open ENNReal renaming ofReal→zc,ofReal_mul→zf,ofReal_add→zn,tsum_le_tsum→zo,ofReal_le_ofReal→zq,tsum_mul_left→zA,ofReal_ofNat→zG,ofReal_toReal→zH,rpow_one→zJ,ofReal_add_le→zO,ofReal_natCast→zZ,ofReal_le_ofReal_iff→z1,sum_le_tsum→z4,eq_top_of_forall_nnreal_le→z5,coe_le_coe→z6,ofReal_of_nonpos→yc,ofReal_one→yd,continuous_ofReal→yf,coe_one→yo,natCast_ne_top→yA,add_le_add_iff_right→yB,add_le_add_iff_left→yC,add_ne_top→yE,ofReal_div_of_pos→yG,div_eq_inv_mul→yH
open Complex renaming exp→zd,norm_exp_ofReal_mul_I→zk,exp_add→zm,sub_im→zp,exp_ofReal_mul_I_im→zu,ofReal_pow→zB,im_ofReal_mul→zD,ofReal_add→zF,abs_re_le_norm→zM,abs_im_le_norm→zP,norm_of_nonneg→zU,norm_real→zW,ext→z2,norm_mul_cos_arg→z7,norm_mul_sin_arg→z8,exp_re→z9,exp_im→ya,norm_le_abs_re_add_abs_im→yb,continuous_im→yg,div_ofReal_im→yh,im→yi,im_sum→yj,im_mul_ofReal→yk,exp_ne_zero→yl,re_add_im→ym,one_cpow→yp,isOpen_slitPlane→yq,differentiableOn_dslope→yr,cpow_nat_inv_pow→ys,ofReal_neg→yt,exp_nat_mul→yu,exp_eq_exp_iff_exists_int→yv,ofReal_inj→yw,norm_mul_exp_arg_mul_I→yx,ofReal_ne_zero→yy,ofReal_sub→yz,norm_eq_one_iff→yD,ofReal→yF
open Finset renaming range→ze,sum_congr→zi,sum_le_sum→zy,sum_add_distrib→zE,card_range→zY
open Metric renaming ball→zg,closedBall→zj,mem_closedBall→zC,mem_ball→zI,isClosed_closedBall→zQ
open ENat renaming toENNReal_le→zs,toENNReal_add→zT
open Function renaming comp→zt,invFunOn→yn
open TopologicalSpace renaming denseSeq→zx,denseRange_denseSeq→z3,countable_cover_nhdsWithin→ye
open MeasureTheory Set Filter
namespace A
noncomputable section
section
variable {X Y:Type*} [MetricSpace X] [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {A C:Set X} {f:X→Y}
def N (A:Set X) (f:X→Y) (h:Y):ENNReal:=({z|z∈A∧f z=h}.encard:ENat)
lemma s1 (h:IsSigmaCompact A) (c:IsClosed C):IsSigmaCompact (A∩C):=by
  obtain ⟨K,k,rfl⟩:=h
  exact ⟨fun n=>K n∩C,fun n=>(k n).inter_right c,(iUnion_inter _ _).symm⟩
lemma s2 (h:IsSigmaCompact A) (c:IsOpen C):IsSigmaCompact (A∩C):=by
  obtain ⟨F,f,-,e,-⟩:=c.exists_iUnion_isClosed
  rw [←e,inter_iUnion]
  exact isSigmaCompact_iUnion _ fun n=>s1 h (f n)
lemma s3 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (i):IsSigmaCompact (A∩disjointed V i):=by
  rw [disjointed_eq_inter_compl,←inter_assoc]
  exact s1 (s2 h (v i)) (isClosed_biInter fun j _=>(v j).isClosed_compl)
def D (X) [MetricSpace X] [SecondCountableTopology X] [Nonempty X] (m:ℕ):ℕ→Set X:=disjointed fun i=>zg (zx X i) (1/(m+1))
lemma sm (h:IsSigmaCompact A):MeasurableSet A:=by
  obtain ⟨K,k,rfl⟩:=h
  exact .iUnion fun n=>(k n).measurableSet
lemma N1 (h:IsSigmaCompact A) (c:Continuous f) (x):N A f x=Measure.count (A∩f⁻¹'{x}):=(Measure.count_apply ((sm h).inter ((isClosed_singleton.preimage c).measurableSet))).symm
lemma N2 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (w:A⊆⋃i,V i) (c:Continuous f) (x):N A f x=∑' i,N (A∩disjointed V i) f x:=by
  simp only [N1 h c,N1 (s3 h v _) c]
  rw [←measure_iUnion]
  · congr 1
    rw [←iUnion_inter,←inter_iUnion,iUnion_disjointed,inter_eq_self_of_subset_left w]
  · exact fun i j e=>(disjoint_disjointed V e).mono (fun _ h=>h.1.2) fun _ h=>h.1.2
  · exact fun i=>(sm (s3 h v i)).inter ((isClosed_singleton.preimage c).measurableSet)
lemma Db (m i):IsOpen (zg (zx X i) (1/((m:ℝ)+1))):=Metric.isOpen_ball
lemma Dc (m:ℕ):⋃i,zg (zx X i) (1/((m:ℝ)+1))=univ:=by
  refine eq_univ_of_forall fun z=>mem_iUnion.2 ?_
  obtain ⟨i,h⟩:=(z3 X).exists_dist_lt z (Nat.one_div_pos_of_nat (n:=m))
  exact ⟨i,h⟩
lemma s5 (h:IsSigmaCompact A) (m i):IsSigmaCompact (A∩D X m i):=s3 h (Db m) i
lemma H2 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (w:A⊆⋃i,V i):μH[1] A=∑' i,μH[1] (A∩disjointed V i):=by
  rw [←measure_iUnion (fun i j e=>(disjoint_disjointed V e).mono (fun _ h=>h.2) fun _ h=>h.2) fun i=>sm (s3 h v i),←inter_iUnion,iUnion_disjointed,inter_eq_self_of_subset_left w]
def c (A:Set X) (f:X→Y) (m:ℕ) (h:Y):ENNReal:=∑' i,(f '' (A∩D X m i)).indicator 1 h
lemma o1 {z} (b:z∈A):1≤N A f (f z):=by
  have:=one_le_encard_iff_nonempty.2 (⟨z,b,rfl⟩:{x|x∈A∧f x=f z}.Nonempty)
  rw [N]
  exact_mod_cast this
lemma cN (a:IsSigmaCompact A) (k:Continuous f) (m h):c A f m h≤N A f h:=by
  rw [c,N2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm) k]
  refine zo fun i=>indicator_apply_le ?_
  rintro ⟨z,b,rfl⟩
  exact o1 b
lemma Nc (A:Set X) (f:X→Y) (h):N A f h≤liminf (fun m=>c A f m h) atTop:=by
  have k (n:ℕ) (e:(n:ENat)≤{z|z∈A∧f z=h}.encard):(n:ENNReal)≤liminf (fun m=>c A f m h) atTop:=by
    obtain ⟨t,s,q⟩:=exists_subset_encard_eq e
    lift t to Finset X using finite_of_encard_eq_coe q
    rw [encard_coe_eq_coe_finsetCard,Nat.cast_inj] at q
    subst q
    have:∀ᶠm:ℕ in atTop,∀x∈t,∀y∈t,x≠y→2/((m:ℝ)+1)<dist x y:=by
      simp only [Finset.eventually_all]
      intro x _ y _
      by_cases o:x=y
      · simp [o]
      · have:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
        rw [mul_zero] at this
        filter_upwards [this.eventually_lt_const (dist_pos.2 o)] with n p _
        rwa [mul_one_div] at p
    refine le_liminf_of_le (by isBoundedDefault) (this.mono fun m g=>?_)
    have j (x:X):∃i,x∈D X m i:=mem_iUnion.1 (by rw [D,iUnion_disjointed,Dc];trivial)
    choose j J using j
    have I:InjOn j t:=fun x a y b e=>by
      by_contra o
      have u:=disjointed_subset _ _ (J x)
      have v:=disjointed_subset _ _ (J y)
      rw [←e] at v
      have:=(g x a y b o).trans_le ((dist_triangle_right _ _ _).trans (add_le_add (zI.1 u).le (zI.1 v).le))
      ring_nf at this
      exact this.false
    rw [←Finset.card_image_of_injOn I,Finset.card_eq_sum_ones,Nat.cast_sum]
    refine (zy fun i a=>?_).trans (z4 _)
    obtain ⟨x,b,rfl⟩:=Finset.mem_image.1 a
    rw [indicator_of_mem (show h∈f '' (A∩D X m (j x)) from ⟨x,⟨(s b).1,J x⟩,(s b).2⟩)]
    simp
  rw [N]
  generalize {z|z∈A∧f z=h}.encard=e at *
  induction e with
  | top=>
    refine (z5 fun r=>?_).ge
    exact (z6.2 (Nat.le_ceil r)).trans (by simpa using k ⌈r⌉₊ le_top)
  | coe n=>exact k n le_rfl
lemma cm (a:IsSigmaCompact A) (k:Continuous f) (m):Measurable (c A f m):=.tsum fun i=>measurable_one.indicator (sm ((s5 a m i).image k))
lemma Ml (a:IsSigmaCompact A) (k:Continuous f):Measurable (N A f):=by
  convert Measurable.liminf (cm a k) using 2 with x
  refine (Nc A f _).antisymm ?_
  exact (liminf_le_liminf (.of_forall fun m=>cN a k m _)).trans_eq (liminf_const _)
lemma ei {f:X→ℝ} (a:IsSigmaCompact A) (k:Continuous f) {K:NNReal} (l:LipschitzOnWith K f A):∫⁻x,N A f x≤K*μH[1] A:=by
  refine (lintegral_mono (Nc A f)).trans ((lintegral_liminf_le (cm a k)).trans ?_)
  refine (liminf_le_liminf (.of_forall fun m=>?_)).trans_eq (liminf_const _)
  simp only [c]
  have s i:=sm ((s5 a m i).image k)
  rw [lintegral_tsum fun i=>(measurable_one.indicator (s i)).aemeasurable,H2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm),←zA]
  refine zo fun i=>?_
  refine (lintegral_indicator_one (s i)).trans_le ?_
  rw [←hausdorffMeasure_real]
  have:=(l.mono (inter_subset_left:A∩D X m i⊆A)).hausdorffMeasure_image_le (d:=1) zero_le_one
  rwa [zJ] at this
lemma ln {f:X→ℝ} (a:IsSigmaCompact A) (k:Continuous f):volume (f '' A)≤∫⁻x,N A f x:=by
  rw [←lintegral_indicator_one (sm (a.image k))]
  refine lintegral_mono fun x=>indicator_apply_le ?_
  rintro ⟨z,b,rfl⟩
  exact o1 b
end
def p (θ:ℝ) (z:ℂ):ℝ:=(zd (-(θ:ℂ)*Complex.I)*z).im
lemma pc:Continuous fun x:ℝ× ℂ=>p x.1 x.2:=by unfold p;fun_prop
lemma pd (θ):Continuous (p θ):=pc.comp (by fun_prop:Continuous fun z:ℂ=>(θ,z))
lemma Mm {A:Set ℂ} (a:IsSigmaCompact A):Measurable fun x:ℝ×ℝ=>N A (p x.1) x.2:=by
  have:IsSigmaCompact ((univ:Set ℝ)×ˢA):=by
    obtain ⟨K,k,rfl⟩:=a
    rw [prod_iUnion]
    exact isSigmaCompact_iUnion _ fun n=>isSigmaCompact_univ.of_isClosed_subset (isClosed_univ.prod (k n).isClosed) (subset_univ _)
  convert Ml this (continuous_fst.prodMk pc) using 2 with x
  rw [N,N,←(Prod.mk_right_injective x.1).encard_image]
  congr 2
  ext ⟨y,z⟩
  constructor
  · rintro ⟨z,h,e⟩
    cases e
    exact ⟨⟨trivial,h.1⟩,Prod.ext rfl h.2⟩
  · rintro ⟨h,rfl⟩
    exact ⟨z,⟨h.2,rfl⟩,rfl⟩
lemma sn (a:ℝ):∫⁻θ in Icc 0 za,zc |zb (θ+a)|=2:=by
  rw [←ofReal_integral_eq_lintegral_ofReal ((by fun_prop:Continuous fun θ=>|zb (θ+a)|).integrableOn_Icc) (.of_forall fun _=>abs_nonneg _),integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zK.le,intervalIntegral.integral_comp_add_right fun x=>|zb x|,zero_add,add_comm,(show Function.Periodic (fun x=>|zb x|) za from fun x=>by simp [zL]).intervalIntegral_add_eq a 0,zero_add,intervalIntegral.integral_congr (g:=zb) fun x h=>by
    rw [uIcc_of_le zK.le] at h
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc h),integral_sin]
  norm_num
lemma lp {A:Set ℂ} {c:ℂ} {ε:ℝ} (hc:‖c‖=1) (h:∀x∈A,∀y∈A,|(c*(x-y)).im|≤ε*‖x-y‖) (θ:ℝ) {x y} (hx:x∈A) (hy:y∈A):|p θ x-p θ y|≤(|zb (θ+c.arg)|+ε)*‖x-y‖∧(|zb (θ+c.arg)|-2*ε)*‖x-y‖≤|p θ x-p θ y|:=by
  have b:=h x hx y hy
  have f:p θ x-p θ y=zh (θ+c.arg)*(c*(x-y)).im-zb (θ+c.arg)*(c*(x-y)).re:=by
    have u:=z7 c
    have v:=z8 c
    rw [hc,one_mul] at u v
    rw [p,p,←zp,←mul_sub]
    generalize x-y=z
    simp [z9,ya,Real.sin_add,Real.cos_add,←u,←v]
    linear_combination -(zh θ*z.im-zb θ*z.re)*Real.sin_sq_add_cos_sq c.arg
  have n:‖c*(x-y)‖=‖x-y‖:=by rw [norm_mul,hc,one_mul]
  have u:=zM (c*(x-y))
  have v:=yb (c*(x-y))
  rw [n] at u v
  have s0:=abs_nonneg (zb (θ+c.arg))
  have s1:=Real.abs_sin_le_one (θ+c.arg)
  have c0:=abs_nonneg (zh (θ+c.arg))
  have c1:=Real.abs_cos_le_one (θ+c.arg)
  have g:=abs_add_le (zh (θ+c.arg)*(c*(x-y)).im) (-(zb (θ+c.arg)*(c*(x-y)).re))
  have g':=abs_sub_abs_le_abs_sub (zb (θ+c.arg)*(c*(x-y)).re) (zh (θ+c.arg)*(c*(x-y)).im)
  rw [abs_neg,←sub_eq_add_neg] at g
  rw [abs_sub_comm] at g'
  rw [f]
  simp only [abs_mul] at g g'
  generalize |(c*(x-y)).im|=I at *
  generalize |(c*(x-y)).re|=R at *
  generalize |zb (θ+c.arg)|=S at *
  generalize |zh (θ+c.arg)|=C at *
  have d:=norm_nonneg (x-y)
  constructor<;>nlinarith [d]
lemma lb {A:Set ℂ} (a:IsSigmaCompact A) (θ) {t:ℝ} (h:∀x∈A,∀y∈A,t*‖x-y‖≤|p θ x-p θ y|):zc t*μH[1] A≤∫⁻x,N A (p θ) x:=by
  rcases le_or_gt t 0 with t0|t0
  · simp [yc t0]
  refine le_trans ?_ (ln a (pd θ))
  have:AntilipschitzWith (t⁻¹).toNNReal fun x:A=>p θ x:=.of_le_mul_dist fun x y=>by
    rw [zN _ (by positivity),inv_mul_eq_div,le_div_iff₀' t0,zl,Subtype.dist_eq,dist_eq_norm]
    exact h x x.2 y y.2
  have:=this.le_hausdorffMeasure_image (d:=1) zero_le_one univ
  rw [zJ,hausdorffMeasure_real,←isometry_subtype_coe.hausdorffMeasure_image (.inl zero_le_one),image_univ,image_univ,Subtype.range_coe] at this
  refine (mul_le_mul_right this _).trans_eq ?_
  rw [←mul_assoc,←zc,←zf t0.le,mul_inv_cancel₀ t0.ne',yd,one_mul]
  congr 1
  ext;simp
lemma lc {A:Set ℂ} (a:IsSigmaCompact A) {c:ℂ} {ε:ℝ} (e:0≤ε) (hc:‖c‖=1) (h:∀x∈A,∀y∈A,|(c*(x-y)).im|≤ε*‖x-y‖):(2-zc (2*ε*za))*μH[1] A≤∫⁻θ in Icc 0 za,∫⁻x,N A (p θ) x∧∫⁻θ in Icc 0 za,∫⁻x,N A (p θ) x≤(2+zc (2*ε*za))*μH[1] A:=by
  have q (t:ℝ):∫⁻_ in Icc 0 za,zc t=zc t*zc za:=by simp
  have m (t:ℝ):Measurable fun θ:ℝ=>zc (|zb (θ+c.arg)|+t):=by fun_prop
  constructor
  · refine le_trans ?_ (lintegral_mono fun θ=>lb a θ fun x hx y hy=>(lp hc h θ hx hy).2)
    simp_rw [sub_eq_add_neg]
    rw [lintegral_mul_const _ (m _)]
    refine mul_le_mul_left (tsub_le_iff_right.2 ?_) _
    rw [←sn c.arg,zf (by positivity),←q,←lintegral_add_left (m _)]
    exact lintegral_mono fun θ=>(zq (by linarith)).trans zO
  · refine (lintegral_mono fun θ=>ei a (pd θ) (K:=(|zb (θ+c.arg)|+ε).toNNReal) (.of_dist_le_mul fun x hx y hy=>?_)).trans ?_
    · rw [zN _ (by positivity),zl,dist_eq_norm]
      exact (lp hc h θ hx hy).1
    · refine (lintegral_mul_const _ (m _)).trans_le (mul_le_mul_left ?_ _)
      rw [←sn c.arg,zf (by positivity),←q,←lintegral_add_right _ measurable_const]
      exact lintegral_mono fun θ=>zO.trans (add_le_add_right (zq (by linarith)) _)
theorem cr {A:Set ℂ} (a:IsSigmaCompact A) (h:∀z∈A,∀ε>0,∃c:ℂ,‖c‖=1∧∃V,IsOpen V∧z∈V∧∀x∈A∩V,∀y∈A∩V,|(c*(x-y)).im|≤ε*‖x-y‖):∫⁻θ in Icc 0 za,∫⁻x,N A (p θ) x=2*μH[1] A:=by
  have k (e:ℝ) (e0:0 < e):(2-zc e)*μH[1] A≤∫⁻θ in Icc 0 za,∫⁻x,N A (p θ) x∧∫⁻θ in Icc 0 za,∫⁻x,N A (p θ) x≤(2+zc e)*μH[1] A:=by
    rcases A.eq_empty_or_nonempty with rfl|⟨z0,hz0⟩
    · simp [N]
    choose! c hc V hV zV g using fun z hz=>h z hz (e/(2*za)) (by positivity)
    obtain ⟨t,tA,t1,t2⟩:=ye (s:=A) (f:=V) fun z hz=>mem_nhdsWithin_of_mem_nhds ((hV z hz).mem_nhds (zV z hz))
    obtain ⟨f,rfl⟩:=t1.exists_eq_range (by
      obtain ⟨i,j,_⟩:=mem_iUnion₂.1 (t2 hz0)
      exact ⟨i,j⟩)
    rw [biUnion_range] at t2
    have v i:=hV _ (tA ⟨i,rfl⟩)
    have l i:=lc (s3 a v i) (ε:=e/(2*za)) (by positivity) (hc _ (tA ⟨i,rfl⟩)) fun x hx y hy=>g _ (tA ⟨i,rfl⟩) x ⟨hx.1,disjointed_subset (fun i=>V (f i)) i hx.2⟩ y ⟨hy.1,disjointed_subset (fun i=>V (f i)) i hy.2⟩
    rw [show 2*(e/(2*za))*za=e by field_simp] at l
    simp_rw [N2 a v t2 (pd _)]
    simp_rw [lintegral_tsum fun i=>(Ml (s3 a v i) (pd _)).aemeasurable]
    rw [lintegral_tsum fun i=>(Mm (s3 a v i)).lintegral_prod_right'.aemeasurable,H2 a v t2,←zA,←zA]
    exact ⟨zo fun i=>(l i).1,zo fun i=>(l i).2⟩
  have o:Tendsto (fun e:ℝ=>zc e) (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
    simpa using (yf.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_antisymm
  · have:=ENNReal.Tendsto.mul_const (b:=μH[1] A) (o.const_add 2) (.inl (by simp))
    rw [add_zero] at this
    exact ge_of_tendsto this (eventually_mem_nhdsWithin.mono fun e h=>(k e h).2)
  · have:=ENNReal.Tendsto.mul_const (b:=μH[1] A) (ENNReal.Tendsto.sub (tendsto_const_nhds (x:=2)) o (.inl (by simp))) (.inl (by simp))
    rw [tsub_zero] at this
    exact le_of_tendsto this (eventually_mem_nhdsWithin.mono fun e h=>(k e h).1)
open Polynomial
def S (G:ℂ[X]) (r:ℝ):Set ℂ:={z|(G.eval z).im=0∧‖G.eval z‖≤r}
abbrev W (G:ℂ[X]):Set ℂ:={z|(G.eval z).im=0}
lemma Sc (G r):IsClosed (S G r):=(isClosed_eq (yg.comp G.continuous) continuous_const).inter (isClosed_le G.continuous.norm continuous_const)
lemma cv {A:Set ℂ} (a:IsClosed A):IsSigmaCompact A:=isSigmaCompact_univ.of_isClosed_subset a (subset_univ _)
lemma Nm {A B:Set ℂ} (h:A⊆B) (f:ℂ→ℝ) (x):N A f x≤N B f x:=zs.2 (encard_le_encard fun _ a=>⟨h a.1,a.2⟩)
lemma cS {G:ℂ[X]} (g:G.derivative≠0) (r):∫⁻θ in Icc 0 za,∫⁻x,N (S G r) (p θ) x=2*μH[1] (S G r):=by
  have f:=G.derivative.rootSet_finite ℂ
  have e:S G r∩{z|G.derivative.eval z≠0}=S G r\G.derivative.rootSet ℂ:=by
    ext z
    simp [mem_rootSet,g]
  have a:=cr (s2 (cv (Sc G r)) (isOpen_ne_fun G.derivative.continuous continuous_const:IsOpen {z|G.derivative.eval z≠0})) fun z hz ε e=>by
    have d:=norm_pos_iff.2 hz.2
    refine ⟨G.derivative.eval z/‖G.derivative.eval z‖,by simp [d.ne'],?_⟩
    have:=(G.hasStrictDerivAt z).hasStrictFDerivAt.isLittleO.def (mul_pos e d)
    rw [nhds_prod_eq] at this
    obtain ⟨V,v,h⟩:=eventually_prod_self_iff'.1 this
    obtain ⟨W,w,o,zw⟩:=mem_nhds_iff.1 v
    refine ⟨W,o,zw,fun x hx y hy=>?_⟩
    have:=(zP _).trans (h x (w hx.2) y (w hy.2))
    rw [zp,zp,hx.1.1.1,hy.1.1.1,sub_zero,zero_sub,abs_neg,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm (x-y)] at this
    rw [div_mul_eq_mul_div,yh,abs_div,abs_norm,div_le_iff₀ d]
    linarith
  have:=Measure.nullSingletonClass_hausdorff ℂ one_pos
  rw [e,measure_sdiff_null (f.countable.measure_zero _)] at a
  rw [←a]
  refine lintegral_congr fun θ=>lintegral_congr_ae ?_
  filter_upwards [(f.image (p θ)).countable.ae_notMem volume] with x hx
  rw [N,N]
  congr 2
  ext z
  simp only [mem_ofPred_eq,Set.mem_sdiff]
  exact ⟨fun h=>⟨⟨h.1,fun k=>hx ⟨z,k,h.2⟩⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
def J (P:ℂ[X]):ℝ[X]:=.ofFinsupp ⟨P.toFinsupp.coeff.mapRange yi (by simp)⟩
lemma jc (P n):(J P).coeff n=(P.coeff n).im:=rfl
lemma jd (P):(J P).natDegree≤P.natDegree:=natDegree_le_iff_coeff_eq_zero.2 fun n h=>by simp [jc,coeff_eq_zero_of_natDegree_lt h]
lemma je (P) (x:ℝ):(J P).eval x=(P.eval (x:ℂ)).im:=by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (jd P)),eval_eq_sum_range,yj]
  refine zi rfl fun i _=>?_
  rw [jc,←zB,yk]
lemma nb {G:ℂ[X]} {θ:ℝ} (H:(G.leadingCoeff*zd (θ*Complex.I)^G.natDegree).im≠0) (h:ℝ):N (W G) (p θ) h≤G.natDegree:=by
  set F:=G.comp (C (zd (θ*Complex.I))*X)
  set T:=J (taylor (h*Complex.I) F)
  have q:(C (zd (θ*Complex.I))*X).natDegree=1:=natDegree_C_mul_X _ (yl _)
  have d:F.natDegree=G.natDegree:=by rw [natDegree_comp,q,mul_one]
  have T0:T≠0:=fun o=>H (by
    have:=congrArg (coeff · G.natDegree) o
    simp only [T,jc,coeff_zero] at this
    rwa [←d,←natDegree_taylor F (h*Complex.I),coeff_natDegree,leadingCoeff_taylor,leadingCoeff_comp (by simp [q]),leadingCoeff_C_mul_X] at this)
  have k:{z:ℂ|z∈(W G)∧p θ z=h}⊆(fun x:ℝ=>zd (θ*Complex.I)*(x+h*Complex.I)) '' T.roots.toFinset:=by
    rintro z ⟨a,b⟩
    have E:zd (θ*Complex.I)*((zd (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,p,ym,←mul_assoc,←zm]
      simp
    refine ⟨_,?_,E⟩
    simp only [Finset.mem_coe,Multiset.mem_toFinset,mem_roots T0,IsRoot,T,je,taylor_eval,F,eval_comp,eval_mul,eval_C,eval_X]
    rw [E,a]
  have:=(encard_le_encard k).trans (encard_image_le _ _)
  rw [encard_coe_eq_coe_finsetCard] at this
  have:=this.trans (Nat.cast_le.2 (T.roots.toFinset_card_le.trans (T.card_roots'.trans ((jd _).trans_eq ((natDegree_taylor _ _).trans d)))))
  rw [N]
  exact_mod_cast zs.2 this
def Q (σ R:ℝ):Set ℝ:={h|σ*(σ*R)<σ*h}
lemma r0 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:0 < σ) (d1:∀s>R,|d s|≤c/s) (d2:∀s>R,∀t>R,|d s-d t|≤c*|1/s-1/t|):∃E:ℝ→ENNReal,Measurable E∧∫⁻h,E h≤zc (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
  obtain ⟨M,M1,M2,M3⟩:∃M,R≤M∧σ*(M-R)≤c/M∧c≤σ*M^2:=by
    rcases le_total c (σ*R^2) with h|h
    · exact ⟨R,le_rfl,by simp;positivity,h⟩
    · have q:=Real.sq_sqrt (div_pos c0 s0).le
      have l:R≤√(c/σ):=Real.le_sqrt_of_sq_le ((le_div_iff₀' s0).2 h)
      have e:c=σ*√(c/σ)^2:=by rw [q];field_simp
      refine ⟨_,l,?_,e.le⟩
      rw [le_div_iff₀ (R0.trans_le l)]
      nlinarith [mul_pos s0 R0,R0.trans_le l,mul_pos (mul_pos s0 R0) (R0.trans_le l)]
  have M0:=R0.trans_le M1
  set τ:ℝ→ℝ:=fun s=>σ*s-c/s
  set g:ℝ→ℝ:=fun s=>σ*s+d s
  have dv {s t:ℝ} (a:0 < s) (h:s≤t):|1/s-1/t|=1/s-1/t:=abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le a h))
  have w {s t:ℝ} (a:R<s) (h:s≤t):|g s-g t|≤|τ s-τ t|:=by
    have:=abs_le.1 (d2 s a t (a.trans_le h))
    rw [dv (R0.trans a) h] at this
    have i:=mul_le_mul_of_nonneg_left h s0.le
    have j:τ s-τ t=σ*s-σ*t-c*(1/s-1/t):=by simp only [τ];ring
    have k:0≤c*(1/s-1/t):=mul_nonneg c0.le (sub_nonneg.2 (one_div_le_one_div_of_le (R0.trans a) h))
    rw [j,abs_of_nonpos (a:=_-c*_) (by linarith),abs_le]
    constructor<;>simp only [g]<;>linarith [this.1,this.2]
  have τm:StrictMonoOn τ (Ioi R):=fun s a t b h=>by
    have:=one_div_lt_one_div_of_lt (R0.trans a) h
    have:=mul_lt_mul_of_pos_left this c0
    simp only [mul_one_div] at this
    simp only [τ]
    linarith [mul_lt_mul_of_pos_left h s0]
  have gm:StrictMonoOn g (Ioi M):=fun s a t b h=>by
    have s1:=M0.trans a
    have t1:=M0.trans b
    have:=(abs_le.1 (d2 s (M1.trans_lt a) t (M1.trans_lt b))).2
    rw [dv s1 h.le,show c*(1/s-1/t)=c/(s*t)*(t-s) by field_simp] at this
    have k:c/(s*t)<σ:=by
      rw [div_lt_iff₀ (by positivity)]
      refine M3.trans_lt (mul_lt_mul_of_pos_left ?_ s0)
      rw [sq]
      exact mul_lt_mul'' a b M0.le M0.le
    have:=mul_lt_mul_of_pos_right k (sub_pos.2 h)
    simp only [g]
    linarith
  obtain ⟨L,l,le⟩:=LipschitzOnWith.extend_real (f:=g∘yn τ (Ioi R)) (s:=τ '' Ioi R) (K:=1) (by
    refine .of_dist_le_mul ?_
    rintro _ ⟨s,a,rfl⟩ _ ⟨t,b,rfl⟩
    simp only [zt,τm.injOn.leftInvOn_invFunOn a,τm.injOn.leftInvOn_invFunOn b,zl,NNReal.coe_one,one_mul]
    rcases le_total s t with h|h
    · exact w a h
    · rw [abs_sub_comm,abs_sub_comm (τ s)]
      exact w b h)
  have I:IsSigmaCompact (Icc (τ R) (τ M)):=isCompact_Icc.isSigmaCompact
  have m1:Measurable ((zj (σ*M) (c/M)).indicator (1:ℝ→ENNReal)):=measurable_one.indicator zQ.measurableSet
  have m2:Measurable ((Ioc (σ*R) (σ*M)).indicator (1:ℝ→ENNReal)):=measurable_one.indicator measurableSet_Ioc
  have m3:=Ml I l.continuous
  refine ⟨fun h=>(zj (σ*M) (c/M)).indicator 1 h+(Ioc (σ*R) (σ*M)).indicator 1 h+N (Icc (τ R) (τ M)) L h,(m1.add m2).add m3,?_,fun h=>?_⟩
  · rw [lintegral_add_right _ m3,lintegral_add_right _ m2,lintegral_indicator_one zQ.measurableSet,lintegral_indicator_one measurableSet_Ioc,Real.volume_closedBall,zR]
    have:=ei I l.continuous l.lipschitzOnWith
    rw [hausdorffMeasure_real,zS,yo,one_mul] at this
    refine (add_le_add_right this _).trans ?_
    have r:c/M≤c/R:=div_le_div_of_nonneg_left c0.le R0 M1
    have:=div_pos c0 M0
    have k:=mul_le_mul_of_nonneg_left M1 s0.le
    rw [←zn (by positivity) (by linarith),←zn (by linarith) (sub_nonneg.2 (by simp only [τ];linarith))]
    refine zq ?_
    simp only [τ]
    rw [mul_div_assoc]
    linarith
  have qi:h∈Q σ R↔σ*R<h:=mul_lt_mul_iff_right₀ s0
  have b {s} (a:M<s):|d s|≤c/M:=(d1 s (M1.trans_lt a)).trans (div_le_div_of_nonneg_left c0.le M0 a.le)
  constructor
  · have:N (Ioi R) g h≤N (Ioi M) g h+N (Icc (τ R) (τ M)) L h:=by
      have u:{s|s∈Ioi R∧g s=h}⊆{s|s∈Ioi M∧g s=h}∪{s|s∈Ioc R M∧g s=h}:=fun s a=>(lt_or_ge M s).imp (⟨·,a.2⟩) (⟨⟨a.1,·⟩,a.2⟩)
      have v:{s|s∈Ioc R M∧g s=h}.encard≤{s|s∈Icc (τ R) (τ M)∧L s=h}.encard:=by
        refine encard_le_encard_of_injOn (f:=τ) (fun s a=>⟨⟨?_,?_⟩,?_⟩) (τm.injOn.mono fun s a=>a.1.1)
        · have:=div_le_div_of_nonneg_left c0.le R0 a.1.1.le
          have:=mul_le_mul_of_nonneg_left a.1.1.le s0.le
          simp only [τ]
          linarith
        · have:=div_le_div_of_nonneg_left c0.le (R0.trans a.1.1) a.1.2
          have:=mul_le_mul_of_nonneg_left a.1.2 s0.le
          simp only [τ]
          linarith
        · rw [←le ⟨s,a.1.1,rfl⟩,zt,τm.injOn.leftInvOn_invFunOn a.1.1,a.2]
      have:=zs.2 ((encard_le_encard u).trans ((encard_union_le _ _).trans (add_le_add_right v _)))
      rwa [zT] at this
    refine this.trans ?_
    rw [←add_assoc,←add_assoc]
    refine add_le_add_left ?_ _
    rcases {s|s∈Ioi M∧g s=h}.eq_empty_or_nonempty with e|⟨s,a,k⟩
    · rw [N,e]
      simp
    have o:N (Ioi M) g h≤1:=by
      have:{s|s∈Ioi M∧g s=h}.encard≤1:=encard_le_one_iff.2 fun s t a b=>gm.injOn a.1 b.1 (a.2.trans b.2.symm)
      rw [N]
      exact_mod_cast zs.2 this
    refine o.trans ?_
    by_cases q:σ*R<h
    · rw [indicator_of_mem (qi.2 q),Pi.one_apply,add_assoc]
      exact le_self_add
    · have:=mul_le_mul_of_nonneg_left M1 s0.le
      have:=mul_lt_mul_of_pos_left (show M<s from a) s0
      have:=abs_le.1 (b a)
      simp only [g] at k
      rw [indicator_of_mem (s:=zj (σ*M) (c/M)) (by
        rw [zC,zl,abs_le]
        constructor<;>linarith),Pi.one_apply,add_right_comm]
      exact le_add_self
  · by_cases q:h∈Q σ R
    swap
    · simp [q]
    rw [indicator_of_mem q,Pi.one_apply]
    replace q:=qi.1 q
    beta_reduce
    rcases le_or_gt h (σ*M) with a|a
    · rw [indicator_of_mem (s:=Ioc (σ*R) (σ*M)) ⟨q,a⟩,Pi.one_apply]
      exact (le_add_self.trans le_self_add).trans le_add_self
    rcases le_or_gt h (σ*M+c/M) with a'|a'
    · rw [indicator_of_mem (s:=zj (σ*M) (c/M)) (by
        rw [zC,zl,abs_le]
        constructor<;>linarith [div_pos c0 M0]),Pi.one_apply]
      exact ((le_self_add).trans le_self_add).trans le_add_self
    have x1:M<(h-c/M)/σ:=by rw [lt_div_iff₀' s0];linarith
    have x2:(h-c/M)/σ≤(h+c/M)/σ:=by gcongr;linarith [div_pos c0 M0]
    have co:ContinuousOn g (Icc ((h-c/M)/σ) ((h+c/M)/σ)):=by
      have:ContinuousOn (L∘τ) (Icc ((h-c/M)/σ) ((h+c/M)/σ)):=l.continuous.comp_continuousOn (by
        refine .sub (by fun_prop) (.div continuousOn_const continuousOn_id fun x a=>?_)
        exact ((M0.trans x1).trans_le a.1).ne')
      refine this.congr fun s a=>?_
      have:=(M1.trans_lt x1).trans_le a.1
      rw [zt,←le ⟨s,this,rfl⟩,zt,τm.injOn.leftInvOn_invFunOn this]
    have b1:=abs_le.1 (b x1)
    have b2:=abs_le.1 (b (x1.trans_le x2))
    obtain ⟨s,a,rfl⟩:=intermediate_value_Icc x2 co (show h∈_ from by
      simp only [g,mul_div_cancel₀ _ s0.ne']
      constructor<;>linarith)
    exact (o1 (f:=g) ((M1.trans_lt x1).trans_le a.1:s∈Ioi R)).trans le_self_add
lemma r1 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:σ≠0) (d1:∀s>R,|d s|≤c/s) (d2:∀s>R,∀t>R,|d s-d t|≤c*|1/s-1/t|):∃E:ℝ→ENNReal,Measurable E∧∫⁻h,E h≤zc (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
  rcases s0.lt_or_gt with s0|s0
  · obtain ⟨E,m,i,k⟩:=r0 (d:=fun s=>-d s) c0 R0 (neg_pos.2 s0) (by simpa using d1) fun s a t b=>by
      rw [neg_sub_neg,abs_sub_comm]
      exact d2 s a t b
    refine ⟨fun h=>E (-h),m.comp measurable_neg,(lintegral_neg_eq_self E).trans_le i,fun h=>?_⟩
    have:=k (-h)
    rwa [show N (Ioi R) (fun s=>-σ*s+-d s) (-h)=N (Ioi R) (fun s=>σ*s+d s) h by
      simp only [N,neg_mul,←neg_add,neg_inj],show (Q (-σ) R).indicator (1:ℝ→ENNReal) (-h)=(Q σ R).indicator 1 h by
      simp [Q,indicator]
      congr] at this
  · exact r0 c0 R0 s0 d1 d2
lemma wx {G:ℂ[X]} (n0:G.natDegree≠0) (c1:G.coeff (G.natDegree-1)=0):∃e:ℂ→ℂ,∃K:NNReal,∃ρ>0,e 0=0∧LipschitzOnWith K e (zg 0 ρ)∧∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree:=by
  have b0:G.leadingCoeff≠0:=leadingCoeff_ne_zero.2 fun h=>n0 (by simp [h])
  set u:ℂ→ℂ:=fun z=>(G.reverse.eval z/G.leadingCoeff)^((G.natDegree:ℂ)⁻¹)
  have q0:G.reverse.eval 0/G.leadingCoeff=1:=by rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse,div_self b0]
  have u0:u 0=1:=by simp only [u];rw [q0,yp]
  have ud:∀ᶠz in nhds 0,DifferentiableAt ℂ u z:=by
    have:ContinuousAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0:=by fun_prop
    filter_upwards [this.eventually_mem (yq.mem_nhds (by rw [q0];simp))] with z h
    exact .cpow_const (by fun_prop) h
  have e0:dslope u 0 0=0:=by
    have:HasDerivAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0 0:=by
      have:=(G.reverse.hasDerivAt 0).div_const G.leadingCoeff
      rwa [←coeff_zero_eq_eval_zero,coeff_derivative,zero_add,coeff_one_reverse,nextCoeff_of_natDegree_pos (by omega),c1,zero_mul,zero_div] at this
    have:=this.cpow_const (c:=(G.natDegree:ℂ)⁻¹) (.inl (by rw [q0];simp))
    rw [dslope_same,this.deriv,mul_zero]
  have:AnalyticAt ℂ (dslope u 0) 0:=((yr ud).2 fun z h=>DifferentiableAt.differentiableWithinAt h).analyticAt ud
  obtain ⟨K,t,h,l⟩:=(this.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨ρ,r,i⟩:=Metric.mem_nhds_iff.1 h
  refine ⟨_,K,ρ,r,e0,l.mono i,fun z hz=>?_⟩
  have:z+dslope u 0 z⁻¹=z*u z⁻¹:=by
    rw [dslope_of_ne _ (inv_ne_zero hz),slope_def_field,u0]
    field_simp
    ring
  rw [this,mul_pow,ys _ n0]
  have:=invertibleOfNonzero hz
  have:=eval₂_reverse_mul_pow (RingHom.id ℂ) z G
  rw [invOf_eq_inv] at this
  rw [eval,←this,eval]
  field_simp
lemma wy {e:ℂ→ℂ} {K:NNReal} {ρ:ℝ} (r:0<ρ) (e0:e 0=0) (l:LipschitzOnWith K e (zg 0 ρ)):∃r>0,(∀z:ℂ,r≤‖z‖→‖e z⁻¹‖≤K/‖z‖∧‖z‖≤2*‖z+e z⁻¹‖∧‖z+e z⁻¹‖≤2*‖z‖)∧(∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖e z⁻¹-e w⁻¹‖≤K/(‖z‖*‖w‖)*‖z-w‖∧‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖)∧∀w:ℂ,2*r≤‖w‖→∃z,r≤‖z‖∧z+e z⁻¹=w:=by
  obtain ⟨r,r1,r2,r3⟩:∃r:ℝ,1≤r∧1/ρ<r∧2*K≤r:=⟨max 1 (max (1/ρ+1) (2*K)),by simp,by simp,by simp⟩
  have r0:=one_pos.trans_le r1
  have m {z:ℂ} (h:r≤‖z‖):z⁻¹∈zg 0 ρ:=by
    rw [mem_ball_zero_iff,norm_inv]
    exact inv_lt_of_inv_lt₀ ‹_› (by rw [←one_div];linarith)
  have a {z:ℂ} (h:r≤‖z‖):‖e z⁻¹‖≤K/‖z‖∧K/‖z‖≤1/2:=by
    have:=l.dist_le_mul _ (m h) 0 (by simpa)
    rw [e0,dist_zero_right,dist_zero_right,norm_inv] at this
    refine ⟨this,(div_le_iff₀ (r0.trans_le h)).2 (by linarith)⟩
  have b {z w:ℂ} (h:r≤‖z‖) (i:r≤‖w‖):‖e z⁻¹-e w⁻¹‖≤K/(‖z‖*‖w‖)*‖z-w‖∧K/(‖z‖*‖w‖)≤1/2:=by
    have h0:=r0.trans_le h
    have i0:=r0.trans_le i
    have:=l.dist_le_mul _ (m h) _ (m i)
    rw [dist_eq_norm,dist_eq_norm,inv_sub_inv (norm_pos_iff.1 h0) (norm_pos_iff.1 i0),norm_div,norm_mul,norm_sub_rev w] at this
    refine ⟨this.trans_eq (by ring),(div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith
  refine ⟨r,r0,fun z h=>?_,fun z w h i=>?_,fun w h=>?_⟩
  · have:=a h
    have:=norm_add_le z (e z⁻¹)
    have:=norm_sub_le (z+e z⁻¹) (e z⁻¹)
    rw [add_sub_cancel_right] at this
    refine ⟨(a h).1,?_,?_⟩<;>linarith
  · have q:=b h i
    refine ⟨q.1,?_⟩
    have:=norm_sub_le (z+e z⁻¹-(w+e w⁻¹)) (e z⁻¹-e w⁻¹)
    rw [show z+e z⁻¹-(w+e w⁻¹)-(e z⁻¹-e w⁻¹)=z-w by ring] at this
    nlinarith [norm_nonneg (z-w)]
  · have o {z} (h:z∈zj w 1):r≤‖z‖:=by
      have:=norm_sub_norm_le w z
      rw [←dist_eq_norm,dist_comm] at this
      linarith [zC.1 h]
    have:ApproximatesLinearOn (fun z=>z+e z⁻¹) (ContinuousLinearMap.id ℂ ℂ) (zj w 1) (1/2):=fun z a y c=>by
      have q:=b (o a) (o c)
      simp only [ContinuousLinearMap.id_apply]
      rw [show z+e z⁻¹-(y+e y⁻¹)-(z-y)=e z⁻¹-e y⁻¹ by ring]
      refine q.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simpa using q.2
    have:=this.surjOn_closedBall_of_nonlinearRightInverse (ContinuousLinearEquiv.refl ℂ ℂ).toNonlinearRightInverse zero_le_one le_rfl
    obtain ⟨z,c,k⟩:=this (show w∈_ by
      have:=a (o (Metric.mem_closedBall_self zero_le_one))
      simp [ContinuousLinearEquiv.toNonlinearRightInverse]
      norm_num
      linarith)
    exact ⟨z,o c,k⟩
def ph (β:ℝ) (n k:ℕ):ℝ:=(za*k-β)/n
lemma pe (θ s a:ℝ):p θ (s*zd (a*Complex.I))=s*zb (a-θ):=by
  rw [p,mul_left_comm,←zm,show -(θ:ℂ)*Complex.I+a*Complex.I=(a-θ:ℝ)*Complex.I by push_cast;ring,zD,zu]
lemma pn (θ) (z):|p θ z|≤‖z‖:=(zP _).trans_eq (by rw [norm_mul,←yt,zk,one_mul])
lemma ps (θ z w):p θ (z-w)=p θ z-p θ w:=by simp only [p,mul_sub,zp]
lemma ex (a:ℝ) (n:ℕ):zd (a*Complex.I)^n=zd ((n*a:ℝ)*Complex.I):=by
  rw [←yu]
  push_cast
  ring_nf
def P (σ R:ℝ):Set ℝ:={h|0<σ*h∧σ*h≤σ*(σ*R)}
lemma vP {σ:ℝ} (s:σ≠0) (R:ℝ):MeasurableSet (P σ R)∧volume (P σ R)=zc (|σ| *R):=by
  rcases s.lt_or_gt with s|s
  · rw [show P σ R=Ico (σ*R) 0 by
      ext h
      rw [P,mem_ofPred_eq,mul_le_mul_left_of_neg s]
      exact ⟨fun a=>⟨a.2,(neg_iff_neg_of_mul_pos a.1).1 s⟩,fun a=>⟨mul_pos_of_neg_of_neg s a.2,a.1⟩⟩,Real.volume_Ico,abs_of_neg s,zero_sub,neg_mul]
    exact ⟨measurableSet_Ico,rfl⟩
  · rw [show P σ R=Ioc 0 (σ*R) by
      ext h
      rw [P,mem_ofPred_eq,mul_le_mul_iff_right₀ s,mul_pos_iff_of_pos_left s,mem_Ioc],zR,abs_of_pos s,sub_zero]
    exact ⟨measurableSet_Ioc,rfl⟩
lemma nQ {σ:ℕ→ℝ} {h R:ℝ} {n:ℕ} (h0:h≠0) (s:∀k,σ k≠0) (t:∀k,σ (n+k)=-σ k) (R0:0 < R):∑k∈ze (n+n),(Q (σ k) R).indicator (1:ℝ→ENNReal) h+∑k∈ze (n+n),(P (σ k) R).indicator (1:ℝ→ENNReal) h=n:=by
  have e k:(Q (σ k) R).indicator (1:ℝ→ENNReal) h+(P (σ k) R).indicator (1:ℝ→ENNReal) h={h|0<σ k*h}.indicator 1 h:=by
    have:0<σ k*(σ k*R):=by
      rw [←mul_assoc]
      exact mul_pos (mul_self_pos.2 (s k)) R0
    refine (congrFun (indicator_union_of_disjoint (disjoint_left.2 fun x a b=>b.2.not_gt a) _) h).symm.trans ?_
    congr 1
    ext x
    exact ⟨fun a=>a.elim this.trans And.left,fun a=>(lt_or_ge (σ k*(σ k*R)) (σ k*x)).imp_right (⟨a,·⟩)⟩
  rw [←zE,zi rfl fun k _=>e k,Finset.sum_range_add,←zE,zi rfl (g:=fun _=>1) fun k _=>?_]
  · simp
  simp only [indicator,mem_ofPred_eq,t,neg_mul,Left.neg_pos_iff,Pi.one_apply]
  rcases (mul_ne_zero (s k) h0).lt_or_gt with o|o<;>simp [o,o.le]
lemma ei' (a b:ℝ):zd (a*Complex.I)=zd (b*Complex.I)↔∃m:ℤ,a=b+m*(2*za):=by
  rw [yv]
  refine exists_congr fun m=>?_
  rw [show (b:ℂ)*Complex.I+m*(2*za*Complex.I)=((b+m*(2*za):ℝ):ℂ)*Complex.I by push_cast;ring,mul_left_inj' Complex.I_ne_zero,yw]
lemma nT {G:ℂ[X]} {β:ℝ} (n0:G.natDegree≠0) (b:G.leadingCoeff=zd (β*Complex.I)) {e:ℂ→ℂ} {r:ℝ} (r0:0 < r) (g:∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree) (i:∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖) {R:ℝ} (R0:0 < R) (l:∀z,‖z‖<r→‖G.eval z‖≤R^G.natDegree) {Z:ℂ→ℂ} (zr:∀w:ℂ,R<‖w‖→ r≤‖Z w‖∧Z w+e (Z w)⁻¹=w) (θ h:ℝ):N (W G) (p θ) h=N (S G (R^G.natDegree)) (p θ) h+∑k∈ze (G.natDegree+G.natDegree),N (Ioi R) (fun s=>p θ (Z (s*zd (ph β G.natDegree k*Complex.I)))) h:=by
  set n:=G.natDegree
  have nr:(n:ℝ)≠0:=Nat.cast_ne_zero.2 n0
  have en (k:ℕ):n*ph β n k=za*k-β:=by rw [ph];field_simp
  have nn {s:ℝ} (a:R<s) (k:ℕ):‖(s:ℂ)*zd (ph β n k*Complex.I)‖=s:=by rw [norm_mul,zk,mul_one,zU (R0.trans a).le]
  have gw {z} (h:r≤‖z‖):=g z (norm_pos_iff.1 (r0.trans_le h))
  have u:{z|z∈(W G)∧p θ z=h}={z|z∈S G (R^n)∧p θ z=h}∪⋃k:Fin (n+n),(fun s:ℝ=>Z (s*zd (ph β n k*Complex.I))) '' {s|s∈Ioi R∧p θ (Z (s*zd (ph β n k*Complex.I)))=h}:=by
    ext z
    simp only [mem_union,mem_iUnion,mem_image,mem_ofPred_eq,S]
    constructor
    · rintro ⟨a,q⟩
      refine (le_or_gt ‖G.eval z‖ (R^n)).imp (fun c=>⟨⟨a,c⟩,q⟩) fun c=>?_
      have zz:r≤‖z‖:=not_lt.1 fun d=>c.not_ge (l z d)
      rw [gw zz] at a c
      set w:=z+e z⁻¹
      rw [b,norm_mul,zk,one_mul,norm_pow] at c
      have c:=lt_of_pow_lt_pow_left₀ n (norm_nonneg w) c
      have w0:=R0.trans c
      have o:=yx w
      rw [b,←o,mul_pow,ex,mul_left_comm,←zm,←add_mul,←zF,←zB,zD,zu,mul_eq_zero,or_iff_right (pow_pos w0 n).ne',zv] at a
      obtain ⟨m,hm⟩:=a
      have M0:(0:ℤ)<(n+n:ℕ):=by omega
      have m1:=Int.emod_nonneg m M0.ne'
      have m2:=Int.emod_lt_of_pos m M0
      have m3:=Int.emod_add_mul_ediv m (n+n:ℕ)
      lift m%(n+n:ℕ) to ℕ using m1 with k
      have:zd (ph β n k*Complex.I)=zd (w.arg*Complex.I):=(ei' _ _).2 ⟨-(m/(n+n:ℕ)),by
        rw [ph]
        generalize m/(n+n:ℕ)=j at *
        rw [←m3] at hm
        push_cast at hm ⊢
        field_simp
        linarith⟩
      have t:=zr w c
      have:Z (‖w‖*zd (ph β n k*Complex.I))=z:=by
        rw [this,o]
        have:=i _ _ t.1 zz
        rw [t.2,sub_self,norm_zero,mul_zero] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      exact ⟨⟨k,by omega⟩,_,⟨c,by rwa [this]⟩,this⟩
    · rintro (a|⟨k,s,⟨a,q⟩,rfl⟩)
      · exact ⟨a.1.1,a.2⟩
      · refine ⟨?_,q⟩
        have t:=zr _ (a.trans_eq (nn a k).symm)
        rw [gw t.1,t.2,mul_pow,ex,en,b,mul_left_comm,←zm,←add_mul,←zF,add_sub_cancel,←zB,zD,zu,mul_comm za,Real.sin_nat_mul_pi,mul_zero]
  have J {s t:ℝ} (a:R<s) (c:R<t) (j k:Fin (n+n)) (o:Z (s*zd (ph β n j*Complex.I))=Z (t*zd (ph β n k*Complex.I))):s=t∧j=k:=by
    have o:=congrArg (fun z=>z+e z⁻¹) o
    simp only [(zr _ (a.trans_eq (nn a j).symm)).2,(zr _ (c.trans_eq (nn c k).symm)).2] at o
    have q:=congrArg norm o
    rw [nn a,nn c] at q
    subst q
    obtain ⟨m,v⟩:=(ei' _ _).1 (mul_left_cancel₀ (yy.2 (R0.trans a).ne') o)
    have:(j:ℝ)=k+m*(n+n):=mul_left_cancel₀ Real.pi_ne_zero (by
      rw [ph,ph] at v
      field_simp at v
      linarith)
    norm_cast at this
    refine ⟨rfl,Fin.ext ?_⟩
    have:=congrArg (·%((n+n:ℕ):ℤ)) this
    simp only [Int.add_mul_emod_self_right] at this
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  rw [N,u,encard_union_eq,encard_iUnion_of_finite,finsum_eq_sum_of_fintype,zT,N,Finset.sum_range]
  · congr 1
    refine (map_sum ENat.toENNRealRingHom _ _).trans (zi rfl fun k _=>congrArg _ (InjOn.encard_image fun s a t c o=>(J a.1 c.1 k k o).1))
  · intro j k o
    refine disjoint_left.2 ?_
    rintro _ ⟨s,a,rfl⟩ ⟨t,c,q⟩
    exact o (J c.1 a.1 _ _ q).2.symm
  · refine disjoint_left.2 fun z a o=>?_
    obtain ⟨k,s,⟨c,-⟩,rfl⟩:=mem_iUnion.1 o
    have t:=zr _ (c.trans_eq (nn c k).symm)
    have:=a.1.2
    rw [gw t.1,t.2,norm_mul,b,zk,one_mul,norm_pow,nn c] at this
    exact this.not_gt (pow_lt_pow_left₀ c R0.le n0)
lemma im {G:ℂ[X]} {β:ℝ} (b:G.leadingCoeff=zd (β*Complex.I)) (θ:ℝ):(G.leadingCoeff*zd (θ*Complex.I)^G.natDegree).im=zb (β+G.natDegree*θ):=by
  rw [b,ex,←zm,←add_mul,←zF,zu]
lemma se {β θ:ℝ} {n:ℕ} (n0:n≠0) (H:zb (β+n*θ)≠0) (k):zb (ph β n k-θ)≠0:=fun h=>H (by
  obtain ⟨m,h⟩:=zv.1 h
  refine zv.2 ⟨k-n*m,?_⟩
  rw [ph] at h
  field_simp at h
  push_cast
  linarith)
lemma th {G:ℂ[X]} {β:ℝ} (n0:G.natDegree≠0) (b:G.leadingCoeff=zd (β*Complex.I)) (c1:G.coeff (G.natDegree-1)=0):∃R0>0,∃c>0,∀R≥R0,∀θ,zb (β+G.natDegree*θ)≠0→
  (∫⁻h,(G.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^G.natDegree)) (p θ) h)≤∑k∈ze (G.natDegree+G.natDegree),zc (|zb (ph β G.natDegree k-θ)| *R)+zc (c/R)∧∑k∈ze (G.natDegree+G.natDegree),zc (|zb (ph β G.natDegree k-θ)| *R)≤(∫⁻h,(G.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^G.natDegree)) (p θ) h)+zc (c/R):=by
  obtain ⟨e,K,ρ,ρ0,e0,l,g⟩:=wx n0 c1
  obtain ⟨r,r0,w1,w2,w3⟩:=wy ρ0 e0 l
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn G.continuous.continuousOn
  refine ⟨max 1 (max (2*r) B),by simp,(G.natDegree+G.natDegree)*(5*(8*K+1)),by positivity,fun R hR θ H=>?_⟩
  obtain ⟨R1,R2,R3⟩:1≤R∧2*r≤R∧B≤R:=by simpa using hR
  have R0:=one_pos.trans_le R1
  have:∀w:ℂ,∃z,R<‖w‖→ r≤‖z‖∧z+e z⁻¹=w:=fun w=>by
    by_cases o:R<‖w‖
    · obtain ⟨z,h⟩:=w3 w (R2.trans o.le)
      exact ⟨z,fun _=>h⟩
    · exact ⟨0,fun h=>(o h).elim⟩
  choose Z zr using this
  have T:=nT n0 b r0 g (fun z w a c=>(w2 z w a c).2) R0 (fun z h=>(hB z (by simpa using h.le)).trans (R3.trans (le_self_pow₀ R1 n0))) zr θ
  set n:=G.natDegree
  set Y:ℕ→ℝ→ℂ:=fun k s=>s*zd (ph β n k*Complex.I)
  have nn {s:ℝ} (a:s>R) (k:ℕ):R<‖Y k s‖∧‖Y k s‖=s:=by
    have:‖Y k s‖=s:=by rw [norm_mul,zk,mul_one,zU (R0.trans a).le]
    exact ⟨by rwa [this],this⟩
  have σ0:=se n0 H
  have dd {k s} (a:s>R):p θ (Z (Y k s))-zb (ph β n k-θ)*s=-p θ (e (Z (Y k s))⁻¹)∧r≤‖Z (Y k s)‖∧s≤2*‖Z (Y k s)‖:=by
    obtain ⟨o,q⟩:=zr _ (nn a k).1
    have:=(w1 _ o).2.2
    rw [q,(nn a k).2] at this
    refine ⟨?_,o,this⟩
    rw [mul_comm,←pe,←neg_sub,←ps,neg_inj]
    congr 1
    linear_combination -q
  have r k:=r1 (c:=8*K+1) (d:=fun s=>p θ (Z (Y k s))-zb (ph β n k-θ)*s) (by positivity) R0 (σ0 k) (fun s a=>by
    obtain ⟨u,v,w⟩:=dd (k:=k) a
    have s0:=R0.trans a
    rw [u,abs_neg]
    refine (pn _ _).trans ((w1 _ v).1.trans ?_)
    rw [div_le_div_iff₀ (r0.trans_le v) s0]
    nlinarith [K.2,r0.trans_le v]) fun s a t a'=>by
      obtain ⟨u,v,w⟩:=dd (k:=k) a
      obtain ⟨u',v',w'⟩:=dd (k:=k) a'
      have s0:=R0.trans a
      have t0:=R0.trans a'
      rw [u,u',neg_sub_neg,abs_sub_comm,←ps]
      have o:=w2 _ _ v v'
      have q:=o.2
      rw [(zr _ (nn a k).1).2,(zr _ (nn a' k).1).2,←sub_mul,norm_mul,zk,mul_one,←yz,zW,zX] at q
      refine (pn _ _).trans (o.1.trans ?_)
      rw [show 1/s-1/t=(t-s)/(s*t) by field_simp,abs_div,abs_of_pos (mul_pos s0 t0),abs_sub_comm t]
      have i:s*t≤4*(‖Z (Y k s)‖*‖Z (Y k t)‖):=(mul_le_mul w w' t0.le (by positivity)).trans_eq (by ring)
      have:K/(‖Z (Y k s)‖*‖Z (Y k t)‖)≤4*K/(s*t):=by
        rw [div_le_div_iff₀ (mul_pos (r0.trans_le v) (r0.trans_le v')) (mul_pos s0 t0)]
        nlinarith [K.2]
      refine (mul_le_mul this q (norm_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div,mul_div_assoc',div_le_div_iff_of_pos_right (mul_pos s0 t0)]
      nlinarith [K.2,abs_nonneg (s-t)]
  simp only [add_sub_cancel] at r
  choose E Em Ei Eh using r
  have σm k:Measurable ((P (zb (ph β n k-θ)) R).indicator (1:ℝ→ENNReal)):=measurable_one.indicator (vP (σ0 k) R).1
  have ie:∫⁻h,∑k∈ze (n+n),E k h≤zc ((n+n)*(5*(8*K+1))/R):=by
    rw [lintegral_finsetSum _ fun k _=>Em k]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _=>Ei k).trans_eq ?_
    rw [zY,nsmul_eq_mul,←zZ,←zf (by positivity)]
    push_cast
    ring_nf
  have ip:∫⁻h,∑k∈ze (n+n),(P (zb (ph β n k-θ)) R).indicator 1 h=∑k∈ze (n+n),zc (|zb (ph β n k-θ)| *R):=by
    rw [lintegral_finsetSum _ fun k _=>σm k]
    exact zi rfl fun k _=>(lintegral_indicator_one (vP (σ0 k) R).1).trans (vP (σ0 k) R).2
  have Mν:=Ml (cv (Sc G (R^n))) (pd θ)
  have Me:Measurable fun h=>∑k∈ze (n+n),E k h:=Finset.measurable_fun_sum _ fun k _=>Em k
  have M h (h0:h≠0):(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h≤∑k∈ze (n+n),(P (zb (ph β n k-θ)) R).indicator 1 h+∑k∈ze (n+n),E k h∧∑k∈ze (n+n),(P (zb (ph β n k-θ)) R).indicator 1 h≤(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h+∑k∈ze (n+n),E k h:=by
    have q:=nQ h0 σ0 (fun k=>by
      rw [←zL,ph,ph]
      push_cast
      congr 1
      field_simp
      ring) R0
    have x:=tsub_add_cancel_of_le (nb (by rwa [im b]) h:N (W G) (p θ) h≤n)
    have t1:=zy fun k (_:k∈ze (n+n))=>(Eh k h).1
    have t2:=zy fun k (_:k∈ze (n+n))=>(Eh k h).2
    rw [zE] at t1 t2
    have fn:=yA n
    nth_rw 2 [T h] at x
    generalize (n:ENNReal)-_=X at *
    constructor
    · refine (yB (ne_top_of_le_ne_top fn (x.symm ▸ (le_add_self.trans le_add_self)))).1 ((add_assoc _ _ _).trans_le (x.trans_le (q.symm.trans_le ?_)))
      refine (add_le_add_left t2 _).trans_eq (by ring)
    · refine (yC (ne_top_of_le_ne_top fn (q.symm ▸ le_self_add))).1 (q.trans_le (x.symm.trans_le ?_))
      refine (add_le_add_right (add_le_add_right t1 _) _).trans_eq (by ring)
  have ae:∀ᵐh:ℝ,h≠0:=by simp [ae_iff]
  rw [←ip,←lintegral_add_right _ Mν]
  constructor
  · refine le_trans ?_ (add_le_add_right ie _)
    rw [←lintegral_add_right _ Me]
    exact lintegral_mono_ae (ae.mono fun h a=>(M h a).1)
  · refine le_trans ?_ (add_le_add_right ie _)
    rw [←lintegral_add_right _ Me]
    exact lintegral_mono_ae (ae.mono fun h a=>(M h a).2)
def B (G:ℂ[X]):ENNReal:=∫⁻θ in Icc 0 za,∫⁻h,(G.natDegree-N (W G) (p θ) h)
theorem T {G:ℂ[X]} (n0:G.natDegree≠0) (b:‖G.leadingCoeff‖=1) (c1:G.coeff (G.natDegree-1)=0):B G≠⊤∧Tendsto (fun R:ℝ=>2*G.natDegree*R-(μH[1] (S G (R^G.natDegree))).toReal) atTop (nhds ((B G).toReal/2)):=by
  obtain ⟨β,b⟩:=(yD _).1 b
  obtain ⟨R0,r0,c,c0,h⟩:=th n0 b.symm c1
  rw [B]
  set n:=G.natDegree
  set a:ℝ→ENNReal:=fun θ=>∫⁻h,(n-N (W G) (p θ) h)
  set A:=∫⁻θ in Icc 0 za,a θ
  have ae:∀ᵐθ∂volume.restrict (Icc 0 za),zb (β+n*θ)≠0:=by
    refine ae_restrict_of_ae ((countable_range fun m:ℤ=>(m*za-β)/n).ae_notMem volume |>.mono fun θ h o=>h ?_)
    obtain ⟨m,h⟩:=zv.1 o
    exact ⟨m,by simp only [h];field_simp;ring⟩
  have q {R:ℝ} (hR:R≥R0):A+2*μH[1] (S G (R^n))≤zc (4*n*R)+zc (c*za/R)∧zc (4*n*R)≤A+2*μH[1] (S G (R^n))+zc (c*za/R):=by
    have p0:=r0.trans_le hR
    have s:=cS (G:=G) (fun h=>n0 (derivative_eq_zero.1 h)) (R^n)
    have m:Measurable fun θ=>∫⁻h,N (S G (R^n)) (p θ) h:=(Mm (cv (Sc G _))).lintegral_prod_right'
    have k:∫⁻_ in Icc 0 za,zc (c/R)=zc (c*za/R):=by
      rw [setLIntegral_const,zS,sub_zero,←zf (by positivity)]
      ring_nf
    have j:∫⁻θ in Icc 0 za,∑k∈ze (n+n),zc (|zb (ph β n k-θ)| *R)=zc (4*n*R):=by
      rw [lintegral_finsetSum _ fun k _=>by fun_prop,zi rfl (g:=fun _=>2*zc R) fun k _=>?_]
      · rw [Finset.sum_const,zY,nsmul_eq_mul,←zZ,←zG,←zf (by simp),←zf (by positivity)]
        push_cast
        ring_nf
      · rw [←sn (-ph β n k),←lintegral_mul_const _ (by fun_prop)]
        refine lintegral_congr fun θ=>?_
        rw [←zf (abs_nonneg _),←abs_neg,←Real.sin_neg]
        ring_nf
    rw [←s,←j,←k,←lintegral_add_right _ m,←lintegral_add_right _ measurable_const,←lintegral_add_right _ measurable_const]
    exact ⟨lintegral_mono_ae (ae.mono fun θ o=>(h R hR θ o).1),lintegral_mono_ae (ae.mono fun θ o=>(h R hR θ o).2)⟩
  have f {R:ℝ} (hR:R≥R0):A≠⊤∧μH[1] (S G (R^n))≠⊤:=by
    have:=ne_top_of_le_ne_top (by finiteness) (q hR).1
    rw [yE] at this
    exact ⟨this.1,fun h=>this.2 (by simp [h])⟩
  refine ⟨(f le_rfl).1,?_⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' (a:=fun R=>c*za/R) ?_ (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop R0] with R hR
  obtain ⟨u,v⟩:=f hR
  have p0:=r0.trans_le hR
  have k:=q hR
  rw [←zH u,←zH v,←zG,←zf (by simp),←zn (by positivity) (by positivity),←zn (by positivity) (by positivity),←zn (by positivity) (by positivity),z1 (by positivity),z1 (by positivity)] at k
  have:0≤c*za/R:=by positivity
  rw [norm_norm,zX,abs_le]
  constructor<;>linarith
lemma Se (G:ℂ[X]) (r:ℝ) (z:ℂ):z∈S G r↔∃t∈Icc (-r) r,G.eval z=(t:ℝ):=by
  constructor
  · intro a
    exact ⟨(G.eval z).re,abs_le.1 ((zM _).trans a.2),z2 rfl a.1⟩
  · rintro ⟨t,a,e⟩
    rw [S,mem_ofPred_eq,e,zW]
    exact ⟨rfl,abs_le.2 a⟩
lemma tl {F:ℂ[X]} {n:ℕ} (m:F.Monic) (d:F.natDegree=n) (n0:n≠0) (c:F.coeff (n-1)=0):Tendsto (fun R:ℝ=>2*(n:ℝ)*R-(μH[1] (F.eval⁻¹'(yF '' Icc (-(R^n)) (R^n)))).toReal) atTop (nhds ((B F).toReal/2))∧B F≠⊤:=by
  subst d
  have:=T n0 (by simp [m.leadingCoeff]) c
  refine ⟨this.2.congr fun R=>?_,this.1⟩
  congr 4
  ext z
  simp only [Se,mem_preimage,mem_image,eq_comm]
end
end A
open A Polynomial
theorem croft_bound :
    ∀ F : ℂ[X], F.Monic → F.natDegree = 13 → F.coeff (13-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    Filter.limUnder Filter.atTop (fun R : ℝ => 2*(13:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^13)) (R^13)))).toReal) ≤ 827/1000 →
    (2:ENNReal)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (13:ENNReal) -
        (({z : ℂ | F.eval z ∈ Set.range (fun t : ℝ => w+u*(t:ℂ)) ∧
          (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ENNReal))) ≤ ENNReal.ofReal (827/1000:ℝ) :=
  fun F m d c w u k h=>by
  have u0:u≠0:=norm_pos_iff.1 (k ▸ one_pos)
  set G:=C u⁻¹*(F-C w)
  have e:G.natDegree=13:=by rw [natDegree_C_mul (inv_ne_zero u0),natDegree_sub_C,d]
  have q (z) (t:ℝ):w+u*t=F.eval z↔G.eval z=t:=by
    simp only [G,eval_mul,eval_C,eval_sub]
    rw [inv_mul_eq_iff_eq_mul₀ u0,sub_eq_iff_eq_add',eq_comm]
  obtain ⟨a,b⟩:=T (G:=G) (by simp [e]) (by rw [leadingCoeff,e,coeff_C_mul,coeff_sub,coeff_C,←d,m.coeff_natDegree];simp [d,k]) (by simp [e,G] at c⊢;simp [c])
  rw [(b.congr fun R=>?_).limUnder_eq] at h
  · have:=zq h
    rw [yG two_pos,zH a,yH,zG,B,e] at this
    have s z:F.eval z∈Set.range (fun t:ℝ=>w+u*(t:ℂ))↔(G.eval z).im=0:=⟨fun ⟨t,h⟩=>by simp [(q z t).1 h],fun h=>⟨_,(q z _).2 (z2 rfl h)⟩⟩
    simp only [s]
    exact this
  · rw [e]
    congr 4
    ext z
    simp only [Se,Set.mem_preimage,Set.mem_image,q]
end GolfCroftWrap

namespace GolfSampWrap
open Complex renaming exp→za,exp_add→zb,ofReal_pow→zc,imCLM→zd,conj_mul'→zf,norm_mul_exp_arg_mul_I→zg,ofReal_one→zh,exp_conj→zi,re_add_im→zj,exp_nat_mul→zk,im_ofReal_mul→zl
open Function renaming iterate_succ_apply→ze
open ENNReal renaming add_le_add_iff_right→zm,natCast_ne_top→zn
open MeasureTheory Set Polynomial
open scoped ENNReal
lemma ro (P:ℂ[X]):{x:ℝ|(P.eval ↑x).im=0}.encard≤{x:ℝ|(P.derivative.eval ↑x).im=0}.encard+1:=by
  let S:ℝ[X]:=∑i∈Finset.range (P.natDegree+1),C (P.coeff i).im*X^i
  have e (x:ℝ):S.eval x=(P.eval ↑x).im:=by simp [S,eval_finsetSum,eval_eq_sum_range (p:=P),←zc]
  have d (x:ℝ):S.derivative.eval x=(P.derivative.eval ↑x).im:=(S.hasDerivAt x).unique (by
    simp only [e]
    exact zd.hasFDerivAt.comp_hasDerivAt x (P.hasDerivAt _).comp_ofReal)
  simp only [←e,←d]
  by_cases h:S.derivative=0
  · simp [h]
  have t {T:ℝ[X]} (h:T≠0):{x|T.eval x=0}=T.roots.toFinset:=by ext;simp [h]
  rw [t h,t fun a=>h (by simp [a]),encard_coe_eq_coe_finsetCard,encard_coe_eq_coe_finsetCard]
  exact_mod_cast S.card_roots_toFinset_le_derivative
lemma it (a b:ℂ) (k:ℕ) (c:ℂ) (Q:ℂ[X]):{x:ℝ|(c*Q.eval (a*x+b)).im=0}.encard≤{x:ℝ|(c*a^k*(derivative^[k] Q).eval (a*x+b)).im=0}.encard+k:=by
  induction k generalizing c Q with
  | zero=>simp
  | succ k i=>
    have:=ro ((C c*Q).comp (C a*X+C b))
    simp only [derivative_comp,derivative_C_mul,derivative_add,derivative_X,derivative_C,eval_comp,eval_mul,eval_C,eval_add,eval_X,mul_one,add_zero,←mul_assoc,mul_comm a c] at this
    refine this.trans ((add_le_add_left (i (c*a) (derivative Q)) 1).trans_eq ?_)
    rw [pow_succ',←mul_assoc,←ze]
    push_cast
    ring
theorem samp_bound :
    ∀ F : ℂ[X], F.Monic → F.natDegree = 13 → F.coeff (13-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 8 →
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      ((13-k:ℕ):ℝ≥0∞) -
        (({x : ℝ | (za (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (za ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) ≤
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (13:ℝ≥0∞) -
        (({z : ℂ | F.eval z ∈ Set.range (fun t : ℝ => w+u*(t:ℂ)) ∧
          (za (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞))) := by
  intro F _ d _ w u n k _ l
  dsimp only
  gcongr (2:ℝ≥0∞)⁻¹*(∫⁻θ in _,∫⁻h:ℝ,?_) with θ h
  set a:=za (θ*Complex.I)
  have a1:za (-θ*Complex.I)*a=1:=by rw [←zb];simp
  have U:star u*u=1:=by simp [zf,n]
  have A:star u=za (-(u.arg*Complex.I)):=by
    have:=zg u
    rw [n,zh,one_mul] at this
    nth_rw 1 [←this]
    simp [←zi]
  have i:=it a (a*(h*Complex.I)) k (star u) (F-C w)
  have j:{z:ℂ|F.eval z∈Set.range (fun t:ℝ=>w+u*(t:ℂ))∧(za (-(θ:ℂ)*Complex.I)*z).im=h}.encard≤{x:ℝ|(star u*(F-C w).eval (a*x+a*(h*Complex.I))).im=0}.encard:=by
    have q {z:ℂ} (e:(za (-(θ:ℂ)*Complex.I)*z).im=h):a*((za (-(θ:ℂ)*Complex.I)*z).re:ℂ)+a*(h*Complex.I)=z:=by
      rw [←e,←mul_add,zj,←mul_assoc,mul_comm a,a1,one_mul]
    refine encard_le_encard_of_injOn (f:=fun z=>(za (-(θ:ℂ)*Complex.I)*z).re) ?_ fun y y1 z z1 e=>?_
    · rintro z ⟨⟨t,e⟩,z1⟩
      dsimp only at e
      simp only [mem_ofPred_eq]
      rw [q z1,eval_sub,eval_C,←e,add_sub_cancel_left,←mul_assoc,U]
      simp
    · dsimp only at e
      rw [←q y1.2,←q z1.2,e]
  have g:{x:ℝ|(star u*a^k*(derivative^[k] (F-C w)).eval (a*x+a*(h*Complex.I))).im=0}={x:ℝ|(za (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I))*(C (F.natDegree.descFactorial k:ℂ)⁻¹*derivative^[k] F).eval (a*((x:ℂ)+(h:ℂ)*Complex.I))).im=0}:=by
    have D:(F.natDegree.descFactorial k:ℝ)≠0:=by exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
    ext x
    rw [mem_ofPred_eq,mem_ofPred_eq,show ∀z:ℂ,za (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I))*(C (F.natDegree.descFactorial k:ℂ)⁻¹*derivative^[k] F).eval z=((F.natDegree.descFactorial k:ℝ)⁻¹:ℝ)*(star u*a^k*(derivative^[k] (F-C w)).eval z) by
      intro z
      rw [A,←zk,←zb,iterate_derivative_sub,iterate_derivative_C (by omega),sub_zero,eval_mul,eval_C]
      push_cast
      ring_nf,zl,mul_eq_zero,or_iff_right (inv_ne_zero D),mul_add]
  rw [←g]
  have:=ENat.toENNReal_le.2 (j.trans i)
  push_cast at this
  rw [tsub_le_iff_right,←zm (zn k),add_assoc]
  refine le_trans (le_of_eq ?_) (le_tsub_add.trans (add_le_add_right this _))
  exact_mod_cast (by omega:13-k+k=13)
end GolfSampWrap

namespace Child0
open ENNReal renaming ofReal→za,ofReal_mul→zb,ofReal_ne_top→zc,ofReal_one→zh
open Complex renaming exp→zd,norm_real→ze,ofReal_mul→zg,real_smul→zi,finrank_real_complex→zj,ofReal_inv→zk,ofReal_pow→zl,im_ofReal_mul→zm
open Real renaming norm_of_nonneg→zf
open MeasureTheory Set Polynomial
open scoped ENNReal
lemma sl {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V] [(volume:Measure V).IsAddHaarMeasure] (f:V→ℝ≥0∞) {r:ℝ} (r0:0< r):∫⁻z,f z=za (r^Module.finrank ℝ V)*∫⁻z,f (r•z):=by
  have H:=(Homeomorph.smulOfNeZero r r0.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map (μ:=(volume:Measure V)) f
  change ∫⁻z,f z∂Measure.map (r•·) volume=∫⁻z,f (r•z) at H
  rw [←H,Measure.map_addHaar_smul volume r0.ne',lintegral_smul_measure,smul_eq_mul,←mul_assoc,←zb (by positivity),abs_of_pos (by positivity),mul_inv_cancel₀ (by positivity),zh,one_mul]
theorem result :
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  ∀ (m k : ℕ) (a b : ℝ), 0 < a → 0 ≤ b →
    (∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
      ∀ η : Fin m → ℂ, (List.ofFn η : Multiset ℂ)=q.roots → (∀ i, ‖η i‖ ≤ 1) →
      ∀ ψ : ℝ, ENNReal.ofReal a * E m η ≤ D m q k ψ + ENNReal.ofReal b) →
    ∀ G : ℂ[X], G.Monic → G.natDegree=m → G.coeff (m-1)=0 →
    ∀ ξ : Fin G.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ)=G.roots →
    ∀ R : ℝ, 0 ≤ R → (∀ i, ‖ξ i‖ ≤ R) → ∀ ψ : ℝ,
      ENNReal.ofReal a * E G.natDegree ξ ≤ D m G k ψ + ENNReal.ofReal (R*b) := by
  dsimp only
  intro m k a b _ _ H G M d c ξ e R R0 h ψ
  subst d
  rcases R0.eq_or_lt with t|R1
  · subst t
    simp [show ξ=0 from funext fun i=>norm_le_zero_iff.1 (h i)]
  have R2:(R:ℂ)≠0:=by exact_mod_cast R1.ne'
  have:=mul_le_mul_right (H (G.scaleRoots (R:ℂ)⁻¹) ((monic_scaleRoots_iff _).2 M) (natDegree_scaleRoots _ _) (by rw [coeff_scaleRoots,c,zero_mul]) (fun i=>(R:ℂ)⁻¹*ξ i) (by rw [roots_scaleRoots _ (by simpa using R2),←e];simp [List.map_ofFn];rfl) (fun i=>by
    rw [norm_mul,norm_inv,ze,zf R0]
    exact inv_mul_le_one_of_le₀ (h i) R0) ψ) (za R)
  try dsimp only at *
  convert this using 1
  · rw [mul_left_comm (za R),mul_left_comm (za R)]
    congr 2
    have k (z:ℂ) (j):1/(R•z-ξ j)=(R:ℂ)⁻¹*(1/(z-(R:ℂ)⁻¹*ξ j)):=by
      rw [zi,one_div,one_div,←mul_inv,mul_sub,mul_inv_cancel_left₀ R2]
    rw [sl _ R1,zj,←lintegral_const_mul' _ _ zc,←lintegral_const_mul' _ _ zc]
    congr with z
    simp only [k,←Finset.mul_sum,norm_mul,←mul_sub]
    rw [←zb (by positivity),←zb R0,norm_inv,ze,zf R0]
    congr 1
    field_simp
  · rw [mul_add,zb R0,mul_left_comm _ 2⁻¹,←lintegral_const_mul' _ _ zc]
    congr! 5 with θ
    rw [sl _ R1,Module.finrank_self,pow_one]
    congr! 4 with x
    refine congrArg _ ((encard_preimage_of_bijective (mulLeft_bijective₀ R R1.ne') _).symm.trans (congrArg _ (ext fun y=>?_)))
    have t:=scaleRoots_eval₂_mul (p:=G) (.id ℂ) (zd (θ*Complex.I)*((R*y:ℝ)+(R*x:ℝ)*Complex.I)) (R:ℂ)⁻¹
    simp only [eval₂_id,RingHom.id_apply,zg] at t
    rw [show (R:ℂ)⁻¹*(zd (θ*Complex.I)*(R*y+R*x*Complex.I))=zd (θ*Complex.I)*(y+x*Complex.I) by field_simp] at t
    simp only [mem_preimage,mem_ofPred_eq,smul_eq_mul,zg]
    rw [t,mul_left_comm,←zk,←zl,zm,mul_eq_zero,or_iff_right (by positivity)]
end Child0

namespace GolfBP1Wrap
open Real renaming pi→za,sin→zd,sin_eq_zero_iff→zl,pi_pos→zw,sin_add_pi→zD,dist_eq→zH,volume_Ioc→zI,volume_Icc→zY,norm_eq_abs→z2
open ENNReal renaming ofReal→zb,ofReal_add→zg,ofReal_mul→zo,ofReal_le_ofReal→zq,ofReal_toReal→zA,ofReal_sum_of_nonneg→zC,ofReal_le_ofReal_iff→zL,tsum_le_tsum→zM,tsum_eq_zero→zW,ofReal_natCast→z4,add_ne_top→z5,sum_le_tsum→z7,eq_top_of_forall_nnreal_le→z8,coe_le_coe→z9,tsum_mul_left→ya,rpow_one→yb,ofReal_eq_zero→yj,coe_one→yx,natCast_ne_top→yK,add_le_add_iff_right→yL,add_le_add_iff_left→yM,toReal_mul→yN,toReal_inv→yO,toReal_ofNat→yP,toReal_nonneg→yU,inv_mul_le_iff→yV,continuous_ofReal→yW
open Complex renaming exp→zc,exp_add→zi,norm_exp_ofReal_mul_I→zj,slitPlane→zk,exp_ofReal_mul_I_im→zn,isOpen_slitPlane→zt,ofReal_add→zu,im_ofReal_mul→zv,measurableEquivRealProd→zx,ofReal_pow→zE,exp_ne_zero→zG,imCLM→zO,ofRealCLM→zP,log_im→zQ,volume_preserving_equiv_real_prod→zR,norm_mul_exp_arg_mul_I→zU,re_add_im→zX,norm_of_nonneg→z1,basisOneI→ye,coe_basisOneI→yf,coe_basisOneI_repr→yg,log→yh,exp_ofReal_mul_I_re→yi,sq_norm→yk,normSq_apply→yl,measurable_arg→ym,re→yn,ext_iff→yo,measurableEquivRealProd_symm_apply→yp,mem_slitPlane_iff_arg→yq,continuous_im→yr,im→ys,im_sum→yt,im_mul_ofReal→yv,one_cpow→yy,differentiableOn_dslope→yz,cpow_nat_inv_pow→yA,abs_im_le_norm→yB,ofReal_neg→yC,sub_im→yD,exp_nat_mul→yE,exp_eq_exp_iff_exists_int→yF,ofReal_inj→yG,ofReal_ne_zero→yH,ofReal_sub→yI,norm_real→yJ,lintegral_comp_polarCoord_symm→yQ,polarCoord→yR,norm_polarCoord_symm→yS
open Metric renaming closedBall→ze,ball→zm,isClosed_closedBall→zp,mem_closedBall→zJ,mem_ball→zN
open Finset renaming range→zf,sum_congr→zh,sum_le_sum→zs,sum_add_distrib→zK,sum_range_succ→zS,sum_range_succ'→zT,mul_sum→zV,sum_le_card_nsmul→z3
open Function renaming comp→zy,onFun→yc,invFunOn→yw,comp_apply→yT
open TopologicalSpace renaming denseSeq→zB,denseRange_denseSeq→z6
open ENat renaming toENNReal_le→zF,toENNReal_add→zZ
open MeasureTheory Set Filter
namespace A
open Polynomial
noncomputable section
section
variable {X Y:Type*} [MetricSpace X] [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {A C:Set X} {f:X→Y}
def N (A:Set X) (f:X→Y) (h:Y):ENNReal:=({z|z∈A∧f z=h}.encard:ENat)
lemma s1 (h:IsSigmaCompact A) (c:IsClosed C):IsSigmaCompact (A∩C):=by
  obtain ⟨K,k,rfl⟩:=h
  exact ⟨fun n=>K n∩C,fun n=>(k n).inter_right c,(iUnion_inter _ _).symm⟩
lemma s2 (h:IsSigmaCompact A) (c:IsOpen C):IsSigmaCompact (A∩C):=by
  obtain ⟨F,f,-,e,-⟩:=c.exists_iUnion_isClosed
  rw [←e,inter_iUnion]
  exact isSigmaCompact_iUnion _ fun n=>s1 h (f n)
lemma s3 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (i):IsSigmaCompact (A∩disjointed V i):=by
  rw [disjointed_eq_inter_compl,←inter_assoc]
  exact s1 (s2 h (v i)) (isClosed_biInter fun j _=>(v j).isClosed_compl)
def D (X) [MetricSpace X] [SecondCountableTopology X] [Nonempty X] (m:ℕ):ℕ→Set X:=disjointed fun i=>zm (zB X i) (1/(m+1))
lemma sm (h:IsSigmaCompact A):MeasurableSet A:=by
  obtain ⟨K,k,rfl⟩:=h
  exact .iUnion fun n=>(k n).measurableSet
lemma N1 (h:IsSigmaCompact A) (c:Continuous f) (x):N A f x=Measure.count (A∩f⁻¹'{x}):=(Measure.count_apply ((sm h).inter ((isClosed_singleton.preimage c).measurableSet))).symm
lemma N2 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (w:A⊆⋃i,V i) (c:Continuous f) (x):N A f x=∑' i,N (A∩disjointed V i) f x:=by
  simp only [N1 h c,N1 (s3 h v _) c]
  rw [←measure_iUnion]
  · congr 1
    rw [←iUnion_inter,←inter_iUnion,iUnion_disjointed,inter_eq_self_of_subset_left w]
  · exact fun i j e=>(disjoint_disjointed V e).mono (fun _ h=>h.1.2) fun _ h=>h.1.2
  · exact fun i=>(sm (s3 h v i)).inter ((isClosed_singleton.preimage c).measurableSet)
lemma Db (m i):IsOpen (zm (zB X i) (1/((m:ℝ)+1))):=Metric.isOpen_ball
lemma Dc (m:ℕ):⋃i,zm (zB X i) (1/((m:ℝ)+1))=univ:=by
  refine eq_univ_of_forall fun z=>mem_iUnion.2 ?_
  obtain ⟨i,h⟩:=(z6 X).exists_dist_lt z (Nat.one_div_pos_of_nat (n:=m))
  exact ⟨i,h⟩
lemma s5 (h:IsSigmaCompact A) (m i):IsSigmaCompact (A∩D X m i):=s3 h (Db m) i
lemma H2 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (w:A⊆⋃i,V i):μH[1] A=∑' i,μH[1] (A∩disjointed V i):=by
  rw [←measure_iUnion (fun i j e=>(disjoint_disjointed V e).mono (fun _ h=>h.2) fun _ h=>h.2) fun i=>sm (s3 h v i),←inter_iUnion,iUnion_disjointed,inter_eq_self_of_subset_left w]
def c (A:Set X) (f:X→Y) (m:ℕ) (h:Y):ENNReal:=∑' i,(f '' (A∩D X m i)).indicator 1 h
lemma o1 {z} (b:z∈A):1≤N A f (f z):=by
  have:=one_le_encard_iff_nonempty.2 (⟨z,b,rfl⟩:{x|x∈A∧f x=f z}.Nonempty)
  rw [N]
  exact_mod_cast this
lemma cN (a:IsSigmaCompact A) (k:Continuous f) (m h):c A f m h≤N A f h:=by
  rw [c,N2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm) k]
  refine zM fun i=>indicator_apply_le ?_
  rintro ⟨z,b,rfl⟩
  exact o1 b
lemma Nc (A:Set X) (f:X→Y) (h):N A f h≤liminf (fun m=>c A f m h) atTop:=by
  have k (n:ℕ) (e:(n:ENat)≤{z|z∈A∧f z=h}.encard):(n:ENNReal)≤liminf (fun m=>c A f m h) atTop:=by
    obtain ⟨t,s,q⟩:=exists_subset_encard_eq e
    lift t to Finset X using finite_of_encard_eq_coe q
    rw [encard_coe_eq_coe_finsetCard,Nat.cast_inj] at q
    subst q
    have:∀ᶠm:ℕ in atTop,∀x∈t,∀y∈t,x≠y→2/((m:ℝ)+1)<dist x y:=by
      simp only [Finset.eventually_all]
      intro x _ y _
      by_cases o:x=y
      · simp [o]
      · have:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
        rw [mul_zero] at this
        filter_upwards [this.eventually_lt_const (dist_pos.2 o)] with n p _
        rwa [mul_one_div] at p
    refine le_liminf_of_le (by isBoundedDefault) (this.mono fun m g=>?_)
    have j (x:X):∃i,x∈D X m i:=mem_iUnion.1 (by rw [D,iUnion_disjointed,Dc];trivial)
    choose j J using j
    have I:InjOn j t:=fun x a y b e=>by
      by_contra o
      have u:=disjointed_subset _ _ (J x)
      have v:=disjointed_subset _ _ (J y)
      rw [←e] at v
      have:=(g x a y b o).trans_le ((dist_triangle_right _ _ _).trans (add_le_add (zN.1 u).le (zN.1 v).le))
      ring_nf at this
      exact this.false
    rw [←Finset.card_image_of_injOn I,Finset.card_eq_sum_ones,Nat.cast_sum]
    refine (zs fun i a=>?_).trans (z7 _)
    obtain ⟨x,b,rfl⟩:=Finset.mem_image.1 a
    rw [indicator_of_mem (show h∈f '' (A∩D X m (j x)) from ⟨x,⟨(s b).1,J x⟩,(s b).2⟩)]
    simp
  rw [N]
  generalize {z|z∈A∧f z=h}.encard=e at *
  induction e with
  | top=>
    refine (z8 fun r=>?_).ge
    exact (z9.2 (Nat.le_ceil r)).trans (by simpa using k ⌈r⌉₊ le_top)
  | coe n=>exact k n le_rfl
lemma cm (a:IsSigmaCompact A) (k:Continuous f) (m):Measurable (c A f m):=.tsum fun i=>measurable_one.indicator (sm ((s5 a m i).image k))
lemma Ml (a:IsSigmaCompact A) (k:Continuous f):Measurable (N A f):=by
  convert Measurable.liminf (cm a k) using 2 with x
  refine (Nc A f _).antisymm ?_
  exact (liminf_le_liminf (.of_forall fun m=>cN a k m _)).trans_eq (liminf_const _)
lemma ei {f:X→ℝ} (a:IsSigmaCompact A) (k:Continuous f) {K:NNReal} (l:LipschitzOnWith K f A):∫⁻x,N A f x≤K*μH[1] A:=by
  refine (lintegral_mono (Nc A f)).trans ((lintegral_liminf_le (cm a k)).trans ?_)
  refine (liminf_le_liminf (.of_forall fun m=>?_)).trans_eq (liminf_const _)
  simp only [c]
  have s i:=sm ((s5 a m i).image k)
  rw [lintegral_tsum fun i=>(measurable_one.indicator (s i)).aemeasurable,H2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm),←ya]
  refine zM fun i=>?_
  refine (lintegral_indicator_one (s i)).trans_le ?_
  rw [←hausdorffMeasure_real]
  have:=(l.mono (inter_subset_left:A∩D X m i⊆A)).hausdorffMeasure_image_le (d:=1) zero_le_one
  rwa [yb] at this
end
def p (θ:ℝ) (z:ℂ):ℝ:=(zc (-(θ:ℂ)*Complex.I)*z).im
lemma pc:Continuous fun x:ℝ× ℂ=>p x.1 x.2:=by unfold p;fun_prop
lemma pd (θ):Continuous (p θ):=pc.comp (by fun_prop:Continuous fun z:ℂ=>(θ,z))
lemma eu {X ι:Type*} [Countable ι] {A:ι→Set X} (h:Pairwise (yc Disjoint A)):((⋃i,A i).encard:ENNReal)=∑' i,((A i).encard:ENNReal):=by
  let:MeasurableSpace X:=⊤
  have k:∀B:Set X,(B.encard:ENNReal)=Measure.count B:=fun B=>(Measure.count_apply MeasurableSpace.measurableSet_top).symm
  simp only [k]
  exact measure_iUnion h fun _=>MeasurableSpace.measurableSet_top
lemma am {s:Set ℂ} (hs:MeasurableSet s) {f:ℂ→ℂ} {D:ℂ→ℝ} (m:Measurable D) (h:∀z∈s,∃A:ℂ→L[ℝ] ℂ,A.det=D z∧HasFDerivAt f A z):AEMeasurable (N s f)∧∫⁻y,N s f y=∫⁻z in s,zb |D z|:=by
  classical
  choose! f' o h using h
  let u:=s∩{z|D z≠0}
  have us:u⊆s:=inter_subset_left
  have hu:MeasurableSet u:=hs.inter (m (measurableSet_singleton 0).compl)
  have h1:∀z∈u,HasFDerivWithinAt f (f' z) u z:=fun z k=>(h z k.1).hasFDerivWithinAt
  let r:(ℂ→L[ℝ] ℂ)→NNReal:=fun A=>if h:A.det≠0 then ‖((A.toContinuousLinearEquivOfDetNeZero h).symm:ℂ→L[ℝ] ℂ)‖₊⁻¹/2 else 1
  have r0:∀A,r A≠0:=fun A=>by
    by_cases h:A.det≠0
    · have:=(A.toContinuousLinearEquivOfDetNeZero h).nnnorm_symm_pos
      simp only [r,dif_pos h];exact (half_pos (inv_pos.2 this)).ne'
    · simp only [r,dif_neg h];exact one_ne_zero
  obtain ⟨t,A,td,tm,tu,ta,tb⟩:=exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f u f' h1 r r0
  have i:∀n,InjOn f (u∩t n):=fun n=>by
    rcases u.eq_empty_or_nonempty with e|e
    · simp [e]
    obtain ⟨y,yu,e⟩:=tb e n
    have d:(A n).det≠0:=by rw [e,o _ yu.1];exact yu.2
    have a:=ta n
    simp only [r,dif_pos d] at a
    exact ApproximatesLinearOn.injOn (f':=(A n).toContinuousLinearEquivOfDetNeZero d) a (.inr (half_lt_self (inv_pos.2 (ContinuousLinearEquiv.nnnorm_symm_pos _))))
  have im:∀n,MeasurableSet (f '' (u∩t n)):=fun n=>measurable_image_of_fderivWithin (hu.inter (tm n)) (fun z k=>(h1 z k.1).mono inter_subset_left) (i n)
  have e:∀y,N u f y=∑' n,(f '' (u∩t n)).indicator 1 y:=fun y=>by
    have k:∀n,(u∩t n∩f⁻¹'{y}).Subsingleton:=fun n a a' b b'=>i n a'.1 b'.1 (a'.2.trans b'.2.symm)
    have U:{z|z∈u∧f z=y}=⋃n,u∩t n∩f⁻¹'{y}:=by
      rw [←iUnion_inter,←inter_iUnion,inter_eq_self_of_subset_left tu];rfl
    rw [N,U,eu fun a b c=>(td c).mono (fun _ x=>x.1.2) fun _ x=>x.1.2]
    refine tsum_congr fun n=>?_
    rcases (k n).eq_empty_or_singleton with e|⟨x,e⟩
    · rw [e,indicator_of_notMem,encard_empty];simp
      rintro ⟨z,a,b⟩
      exact e.le ⟨a,b⟩
    · have:x∈u∩t n∩f⁻¹'{y}:=e.ge rfl
      rw [e,encard_singleton,indicator_of_mem (show y∈f '' (u∩t n) from ⟨x,this.1,this.2⟩)];simp
  have z:volume (f '' (s∩{z|D z=0}))=0:=addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (fun z k=>(h z k.1).hasFDerivWithinAt) fun z k=>(o z k.1).trans k.2
  have E:N s f=ᵐ[volume] N u f:=(measure_eq_zero_iff_ae_notMem.1 z).mono fun y k=>by
        rw [N,N]
        congr 3 with x
        exact ⟨fun a=>⟨⟨a.1,fun e=>k ⟨x,⟨a.1,e⟩,a.2⟩⟩,a.2⟩,fun a=>⟨a.1.1,a.2⟩⟩
  refine ⟨(by rw [funext e];exact .tsum fun n=>measurable_one.indicator (im n):Measurable (N u f)).aemeasurable.congr E.symm,?_⟩
  rw [lintegral_congr_ae E]
  calc _=∑' n,∫⁻z in u∩t n,zb |(f' z).det|:=by
        simp only [e]
        rw [lintegral_tsum fun n=>(measurable_one.indicator (im n)).aemeasurable]
        refine tsum_congr fun n=>?_
        rw [lintegral_indicator_one (im n),lintegral_abs_det_fderiv_eq_addHaar_image _ (hu.inter (tm n)) (fun z k=>(h1 z k.1).mono inter_subset_left) (i n)]
    _=∫⁻z in u,zb |D z|:=by
      rw [←lintegral_iUnion (fun n=>hu.inter (tm n)) fun a b c=>(td c).mono inter_subset_right inter_subset_right,←inter_iUnion,inter_eq_self_of_subset_left tu]
      exact setLIntegral_congr_fun hu fun z k=>by rw [o z k.1]
    _=_:=by
      rw [←lintegral_indicator hu,←lintegral_indicator hs]
      congr 1 with z
      by_cases a:z∈s <;> by_cases b:D z=0 <;> simp [u,indicator,a,b]
lemma dt (A:ℂ→L[ℝ] ℂ):A.det=(A 1).re*(A Complex.I).im-(A Complex.I).re*(A 1).im:=by
  rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix ye,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,yf,yg]
lemma fj {q:ℂ[X]} {z:ℂ} (h:q.eval z∈zk) (k c:ℝ):∃A:ℂ→L[ℝ] ℂ,A.det=-((q.derivative.eval z/q.eval z)*zc (((c-(q.eval z).arg)/k:ℝ)*Complex.I)).im/k∧HasFDerivAt (fun z:ℂ=>(((c-(q.eval z).arg)/k:ℝ):ℂ)+(p ((c-(q.eval z).arg)/k) z:ℝ)*Complex.I) A z:=by
  have a:=((q.hasDerivAt z).clog h).hasFDerivAt.restrictScalars ℝ
  have b:=((zO.hasFDerivAt.comp z a).const_sub c).mul_const k⁻¹
  have e:=(zP.hasFDerivAt.comp z b)
  have g:=(((e.neg.mul_const Complex.I).cexp).mul (hasFDerivAt_id z))
  have g:=(zP.hasFDerivAt.comp z (zO.hasFDerivAt.comp z g)).mul_const Complex.I
  refine ⟨_,?_,(e.add g).congr_of_eventuallyEq (.of_forall fun w=>?_)⟩
  · rw [dt]
    simp
    obtain ⟨x,Y⟩:∃x,x=(c-(q.eval z).arg)/k:=⟨_,rfl⟩
    have h1:zc (-((c-(yh (q.eval z)).im)*(k:ℂ)⁻¹*Complex.I))=zc ((-x:ℝ)*Complex.I):=by rw [Y,zQ];push_cast;ring_nf
    have h2:zc ((c-(q.eval z).arg)/k*Complex.I)=zc (x*Complex.I):=by rw [Y];push_cast;rfl
    rw [h1,h2]
    simp only [yi,zn,Real.cos_neg,Real.sin_neg]
    ring
  · simp [p,zQ,div_eq_mul_inv]
lemma cn {q:ℂ[X]} (n0:q.natDegree≠0):∀ᵐz:ℂ,q.eval z∈zk:=by
  have m:MeasurableSet {z|q.eval z∉zk}:=(zt.preimage q.continuous).measurableSet.compl
  have Z:volume (zk)ᶜ=0:=by
    have:=(zR.symm).measure_preimage (zt.measurableSet.compl.nullMeasurableSet)
    rw [←this]
    exact measure_mono_null (t:=polarCoord.sourceᶜ) (fun x h k=>h (by simpa [polarCoord,zk] using k)) (ae_eq_univ.1 polarCoord_source_ae_eq_univ)
  have:=(am m (f:=fun z=>q.eval z) (D:=fun z=>‖q.derivative.eval z‖^2) (q.derivative.continuous.norm.pow 2).measurable fun z _=>⟨_,?_,(q.hasDerivAt z).hasFDerivAt.restrictScalars ℝ⟩).2
  · rw [lintegral_congr_ae (g:=0) ((measure_eq_zero_iff_ae_notMem.1 Z).mono fun y k=>?_),lintegral_zero_fun,eq_comm,setLIntegral_eq_zero_iff m (by fun_prop)] at this
    · have f:=(measure_eq_zero_iff_ae_notMem.1 ((q.derivative.rootSet_finite ℂ).measure_zero volume))
      filter_upwards [this,f] with z a b
      by_contra h
      have:=a h
      simp only [yj,abs_nonpos_iff,sq_eq_zero_iff,norm_eq_zero] at this
      exact b ((mem_rootSet.2 ⟨fun e=>n0 (derivative_eq_zero.1 e),by simpa using this⟩))
    · rw [N,show {z|z∈{z|q.eval z∉zk}∧q.eval z=y}=∅ from eq_empty_of_forall_notMem fun x h=>k (h.2▸h.1)]
      simp
  · rw [dt,yk,yl];simp
lemma wi {f:ℤ→ENNReal} {k:ℕ} (h:∀j,f (j+k)=f j) (J:ℤ):∑j∈Finset.Ico J (J+k),f j=∑i∈zf k,f i:=by
  have a:∀J:ℤ,∑j∈Finset.Ico J (J+k),f j=∑i∈zf k,f (J+i):=fun J=>by
    rw [Int.Ico_eq_finset_map,Finset.sum_map]
    simp
  have b:∀J:ℤ,∑i∈zf k,f (J+1+i)=∑i∈zf k,f (J+i):=fun J=>by
    cases k with
    | zero=>rfl
    | succ k=>
      rw [zS,zT,Nat.cast_zero,add_zero,←h J]
      push_cast
      simp only [add_assoc,add_comm (1:ℤ)]
  rw [a]
  induction J using Int.induction_on with
  | zero=>simp
  | succ i h=>rw [b,h]
  | pred i h=>rw [←h,←b (-i-1),sub_add_cancel]
lemma hi (x:ℝ) (w:ℂ):(zc (x*Complex.I)*w).im=‖w‖*zd (x+w.arg):=by
  nth_rw 1 [←zU w]
  rw [mul_left_comm,←zi,←add_mul,←zu,zv,zn]
def F (q:ℂ[X]) (k:ℕ) (ψ:ℝ) (z:ℂ):ℝ:=‖q.derivative.eval z/q.eval z‖*((∑j∈zf k,|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+j*za)/k)|)/k)
lemma af {q:ℂ[X]} (n0:q.natDegree≠0) {A:Set ℂ} (a:MeasurableSet A) {k:ℕ} (k0:0<k) (ψ:ℝ):AEMeasurable (fun θ=>∫⁻h,N (A∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}) (p θ) h) (volume.restrict (Icc 0 za))∧∫⁻θ in Icc 0 za,∫⁻h,N (A∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}) (p θ) h=∫⁻z in A,zb (F q k ψ z):=by
  have fs z:zb (F q k ψ z)=∑i∈zf k,zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k):=by
    rw [←zC fun i _=>by positivity,F,←Finset.sum_div,←zV,mul_div_assoc]
  simp only [fs,←restrict_Ico_eq_restrict_Icc]
  have p0:=zw
  have K:(0:ℝ)<k:=by exact_mod_cast k0
  let t:ℤ→ℂ→ℝ:=fun j z=>(ψ+j*za-(q.eval z).arg)/k
  let Φ:ℤ→ℂ→ℂ:=fun j z=>(t j z:ℂ)+(p (t j z) z:ℝ)*Complex.I
  let V:=A∩{z|q.eval z∈zk}
  have mV:MeasurableSet V:=a.inter (zt.preimage q.continuous).measurableSet
  have mt:∀j,Measurable (t j):=fun j=>((measurable_const.sub (ym.comp q.continuous.measurable)).div_const _)
  let B:ℤ→Set ℂ:=fun j=>V∩{z|t j z∈Ico 0 za}
  have mB:∀j,MeasurableSet (B j):=fun j=>mV.inter (mt j measurableSet_Ico)
  let D:ℤ→ℂ→ℝ:=fun j z=>-((q.derivative.eval z/q.eval z)*zc (t j z*Complex.I)).im/k
  have M:∀j,_:=fun j=>am (mB j) (f:=Φ j) (D:=D j) (by
    have:=mt j
    have:=q.continuous.measurable
    have:=q.derivative.continuous.measurable
    fun_prop) fun z h=>fj h.1.2 k _
  have MF:AEMeasurable fun w=>∑' j,N (B j) (Φ j) w:=.tsum fun j=>(M j).1
  have e1:∫⁻w,∑' j,N (B j) (Φ j) w=∫⁻z in A,∑i∈zf k,zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k):=by
    rw [lintegral_tsum fun j=>(M j).1]
    simp only [(M _).2,←lintegral_indicator (mB _)]
    rw [←lintegral_tsum fun j=>(Measurable.indicator (by
      have:=mt j
      have:=q.continuous.measurable
      have:=q.derivative.continuous.measurable
      fun_prop) (mB j)).aemeasurable,←lintegral_indicator a]
    refine lintegral_congr_ae ((cn n0).mono fun z o=>?_)
    dsimp only
    by_cases h:z∈A
    swap
    · rw [indicator_of_notMem h]
      exact zW.2 fun j=>indicator_of_notMem (fun x=>h x.1.1) _
    rw [indicator_of_mem h]
    set J:=⌈((q.eval z).arg-ψ)/za⌉
    have b:∀j,z∈B j↔j∈Finset.Ico J (J+k):=fun j=>by
      rw [Finset.mem_Ico,Int.ceil_le,←sub_lt_iff_lt_add,Int.lt_ceil,div_le_iff₀ p0,lt_div_iff₀ p0]
      push_cast
      constructor
      · rintro ⟨-,x,y⟩
        rw [le_div_iff₀ K] at x
        rw [div_lt_iff₀ K] at y
        constructor <;> linarith
      · rintro ⟨x,y⟩
        refine ⟨⟨h,o⟩,?_,?_⟩
        · rw [le_div_iff₀ K];linarith
        · rw [div_lt_iff₀ K];linarith
    have w:=wi (k:=k) (f:=fun i=>zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k)) (J:=J) fun j=>by
      push_cast
      rw [show ∀x:ℝ,(x+(j+k)*za)/k=(x+j*za)/k+za from fun x=>by field_simp;ring,zD,abs_neg]
    simp only [Int.cast_natCast] at w
    rw [tsum_eq_sum (s:=Finset.Ico J (J+k)) fun j x=>indicator_of_notMem (fun y=>x ((b j).1 y)) _,←w]
    refine zh rfl fun j x=>?_
    rw [indicator_of_mem ((b j).2 x)]
    simp only [D]
    rw [mul_comm (_/_),hi,neg_div,abs_neg,abs_div,abs_mul,abs_norm,abs_of_pos K]
    congr 5
    simp only [t]
    field_simp;ring
  rw [←e1]
  have vp:=zR.symm
  have mf:AEMeasurable (fun x:ℝ×ℝ=>∑' j,N (B j) (Φ j) (zx.symm x)) (volume.prod volume):=MF.comp_quasiMeasurePreserving vp.quasiMeasurePreserving
  rw [←vp.lintegral_comp_emb zx.symm.measurableEmbedding,Measure.volume_eq_prod,lintegral_prod _ mf,←lintegral_indicator measurableSet_Ico,←aemeasurable_indicator_iff measurableSet_Ico]
  have ae:∀ᵐθ:ℝ,zd (k*θ-ψ)≠0:=((countable_range fun m:ℤ=>(m*za+ψ)/k).ae_notMem volume).mono fun θ h o=>h (by
    obtain ⟨m,h⟩:=zl.1 o
    exact ⟨m,by simp only [h];field_simp;ring⟩)
  suffices E:_=ᵐ[volume] _ from ⟨mf.lintegral_prod_right'.congr E.symm,lintegral_congr_ae E⟩
  refine ae.mono fun θ o=>?_
  by_cases h:θ∈Ico 0 za
  swap
  · rw [indicator_of_notMem h,eq_comm]
    refine (lintegral_congr fun x=>zW.2 fun j=>?_).trans lintegral_zero
    rw [N,show {z|z∈B j∧Φ j z=zx.symm (θ,x)}=∅ from eq_empty_of_forall_notMem fun z o=>h (by
      have:=congrArg yn o.2
      simp [Φ] at this
      exact this▸o.1.2)]
    simp
  rw [indicator_of_mem h]
  refine lintegral_congr_ae ((((q.rootSet_finite ℂ).image (p θ)).countable.ae_notMem volume).mono fun h l=>?_)
  dsimp only
  have T:∀j z,Φ j z=zx.symm (θ,h)↔t j z=θ∧p θ z=h:=fun j z=>by
    rw [yo]
    simp only [Φ,yp]
    simp
    exact fun x=>by rw [x]
  have S:∀j z,t j z=θ↔k*θ-ψ+(q.eval z).arg=j*za:=fun j z=>by
    rw [div_eq_iff K.ne']
    constructor <;> intro <;> linarith
  simp only [N,T]
  rw [←eu fun i j ij=>disjoint_left.2 fun z x y=>ij (by
    have:=((S _ _).1 x.2.1).symm.trans ((S _ _).1 y.2.1)
    exact_mod_cast mul_right_cancel₀ p0.ne' this)]
  congr 2
  ext z
  simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,hi,mul_eq_zero,norm_eq_zero,zl]
  constructor
  · rintro ⟨⟨x,y⟩,e⟩
    have z0:q.eval z≠0:=fun o=>l ⟨z,(mem_rootSet.2 ⟨fun e=>n0 (by simp [e]),by simpa using o⟩),e⟩
    obtain ⟨m,y⟩:=y.resolve_left z0
    have y':=(S m z).2 y.symm
    refine ⟨m,⟨⟨x,yq.2 ⟨fun l=>o ?_,z0⟩⟩,by change t m z∈Ico 0 za;rwa [y']⟩,y',e⟩
    refine zl.2 ⟨m-1,?_⟩
    push_cast
    rw [l] at y
    linarith
  · rintro ⟨m,⟨x,-⟩,y,e⟩
    exact ⟨⟨x.1,.inr ⟨m,((S _ _).1 y).symm⟩⟩,e⟩
def S (G:ℂ[X]) (r:ℝ):Set ℂ:={z|(G.eval z).im=0∧‖G.eval z‖≤r}
abbrev W (G:ℂ[X]):Set ℂ:={z|(G.eval z).im=0}
lemma Sc (G r):IsClosed (S G r):=(isClosed_eq (yr.comp G.continuous) continuous_const).inter (isClosed_le G.continuous.norm continuous_const)
lemma cv {A:Set ℂ} (a:IsClosed A):IsSigmaCompact A:=isSigmaCompact_univ.of_isClosed_subset a (subset_univ _)
def J (P:ℂ[X]):ℝ[X]:=.ofFinsupp ⟨P.toFinsupp.coeff.mapRange ys (by simp)⟩
lemma jc (P n):(J P).coeff n=(P.coeff n).im:=rfl
lemma jd (P):(J P).natDegree≤P.natDegree:=natDegree_le_iff_coeff_eq_zero.2 fun n h=>by simp [jc,coeff_eq_zero_of_natDegree_lt h]
lemma je (P) (x:ℝ):(J P).eval x=(P.eval (x:ℂ)).im:=by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (jd P)),eval_eq_sum_range,yt]
  refine zh rfl fun i _=>?_
  rw [jc,←zE,yv]
lemma nk {G:ℂ[X]} {θ h:ℝ} {T:ℝ[X]} (e:T=J (taylor (h*Complex.I) (G.comp (C (zc (θ*Complex.I))*X)))) (T0:T≠0):N (W G) (p θ) h≤T.roots.card:=by
  have k:{z:ℂ|z∈(W G)∧p θ z=h}⊆(fun x:ℝ=>zc (θ*Complex.I)*(x+h*Complex.I)) '' T.roots.toFinset:=by
    rintro z ⟨a,b⟩
    have E:zc (θ*Complex.I)*((zc (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,p,zX,←mul_assoc,←zi]
      simp
    refine ⟨_,?_,E⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots T0,IsRoot,e,je,taylor_eval,eval_comp,eval_mul,eval_C,eval_X,E,a]
  have:=((encard_le_encard k).trans (encard_image_le _ _)).trans_eq (encard_coe_eq_coe_finsetCard _)
  rw [N]
  exact_mod_cast zF.2 (this.trans (Nat.cast_le.2 T.roots.toFinset_card_le))
lemma nb {G:ℂ[X]} {θ:ℝ} (H:(G.leadingCoeff*zc (θ*Complex.I)^G.natDegree).im≠0) (h:ℝ):N (W G) (p θ) h≤G.natDegree:=by
  set F:=G.comp (C (zc (θ*Complex.I))*X)
  set T:=J (taylor (h*Complex.I) F)
  have q:(C (zc (θ*Complex.I))*X).natDegree=1:=natDegree_C_mul_X _ (zG _)
  have d:F.natDegree=G.natDegree:=by rw [natDegree_comp,q,mul_one]
  have T0:T≠0:=fun o=>H (by
    have:=congrArg (coeff · G.natDegree) o
    simp only [T,jc,coeff_zero] at this
    rwa [←d,←natDegree_taylor F (h*Complex.I),coeff_natDegree,leadingCoeff_taylor,leadingCoeff_comp (by simp [q]),leadingCoeff_C_mul_X] at this)
  exact (nk rfl T0).trans (Nat.cast_le.2 (T.card_roots'.trans ((jd _).trans_eq ((natDegree_taylor _ _).trans d))))
def Q (σ R:ℝ):Set ℝ:={h|σ*(σ*R)<σ*h}
lemma r0 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:0 < σ) (d1:∀s>R,|d s|≤c/s) (d2:∀s>R,∀t>R,|d s-d t|≤c*|1/s-1/t|):∃E:ℝ→ENNReal,Measurable E∧∫⁻h,E h≤zb (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
  obtain ⟨M,M1,M2,M3⟩:∃M,R≤M∧σ*(M-R)≤c/M∧c≤σ*M^2:=by
    rcases le_total c (σ*R^2) with h|h
    · exact ⟨R,le_rfl,by simp;positivity,h⟩
    · have q:=Real.sq_sqrt (div_pos c0 s0).le
      have l:R≤√(c/σ):=Real.le_sqrt_of_sq_le ((le_div_iff₀' s0).2 h)
      have e:c=σ*√(c/σ)^2:=by rw [q];field_simp
      refine ⟨_,l,?_,e.le⟩
      rw [le_div_iff₀ (R0.trans_le l)]
      nlinarith [mul_pos s0 R0,R0.trans_le l,mul_pos (mul_pos s0 R0) (R0.trans_le l)]
  have M0:=R0.trans_le M1
  set τ:ℝ→ℝ:=fun s=>σ*s-c/s
  set g:ℝ→ℝ:=fun s=>σ*s+d s
  have dv {s t:ℝ} (a:0 < s) (h:s≤t):|1/s-1/t|=1/s-1/t:=abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le a h))
  have w {s t:ℝ} (a:R<s) (h:s≤t):|g s-g t|≤|τ s-τ t|:=by
    have:=abs_le.1 (d2 s a t (a.trans_le h))
    rw [dv (R0.trans a) h] at this
    have i:=mul_le_mul_of_nonneg_left h s0.le
    have j:τ s-τ t=σ*s-σ*t-c*(1/s-1/t):=by simp only [τ];ring
    have k:0≤c*(1/s-1/t):=mul_nonneg c0.le (sub_nonneg.2 (one_div_le_one_div_of_le (R0.trans a) h))
    rw [j,abs_of_nonpos (a:=_-c*_) (by linarith),abs_le]
    constructor<;>simp only [g]<;>linarith [this.1,this.2]
  have τm:StrictMonoOn τ (Ioi R):=fun s a t b h=>by
    have:=one_div_lt_one_div_of_lt (R0.trans a) h
    have:=mul_lt_mul_of_pos_left this c0
    simp only [mul_one_div] at this
    simp only [τ]
    linarith [mul_lt_mul_of_pos_left h s0]
  have gm:StrictMonoOn g (Ioi M):=fun s a t b h=>by
    have s1:=M0.trans a
    have t1:=M0.trans b
    have:=(abs_le.1 (d2 s (M1.trans_lt a) t (M1.trans_lt b))).2
    rw [dv s1 h.le,show c*(1/s-1/t)=c/(s*t)*(t-s) by field_simp] at this
    have k:c/(s*t)<σ:=by
      rw [div_lt_iff₀ (by positivity)]
      refine M3.trans_lt (mul_lt_mul_of_pos_left ?_ s0)
      rw [sq]
      exact mul_lt_mul'' a b M0.le M0.le
    have:=mul_lt_mul_of_pos_right k (sub_pos.2 h)
    simp only [g]
    linarith
  obtain ⟨L,l,le⟩:=LipschitzOnWith.extend_real (f:=g∘yw τ (Ioi R)) (s:=τ '' Ioi R) (K:=1) (by
    refine .of_dist_le_mul ?_
    rintro _ ⟨s,a,rfl⟩ _ ⟨t,b,rfl⟩
    simp only [zy,τm.injOn.leftInvOn_invFunOn a,τm.injOn.leftInvOn_invFunOn b,zH,NNReal.coe_one,one_mul]
    rcases le_total s t with h|h
    · exact w a h
    · rw [abs_sub_comm,abs_sub_comm (τ s)]
      exact w b h)
  have I:IsSigmaCompact (Icc (τ R) (τ M)):=isCompact_Icc.isSigmaCompact
  have m1:Measurable ((ze (σ*M) (c/M)).indicator (1:ℝ→ENNReal)):=measurable_one.indicator zp.measurableSet
  have m2:Measurable ((Ioc (σ*R) (σ*M)).indicator (1:ℝ→ENNReal)):=measurable_one.indicator measurableSet_Ioc
  have m3:=Ml I l.continuous
  refine ⟨fun h=>(ze (σ*M) (c/M)).indicator 1 h+(Ioc (σ*R) (σ*M)).indicator 1 h+N (Icc (τ R) (τ M)) L h,(m1.add m2).add m3,?_,fun h=>?_⟩
  · rw [lintegral_add_right _ m3,lintegral_add_right _ m2,lintegral_indicator_one zp.measurableSet,lintegral_indicator_one measurableSet_Ioc,Real.volume_closedBall,zI]
    have:=ei I l.continuous l.lipschitzOnWith
    rw [hausdorffMeasure_real,zY,yx,one_mul] at this
    refine (add_le_add_right this _).trans ?_
    have r:c/M≤c/R:=div_le_div_of_nonneg_left c0.le R0 M1
    have:=div_pos c0 M0
    have k:=mul_le_mul_of_nonneg_left M1 s0.le
    rw [←zg (by positivity) (by linarith),←zg (by linarith) (sub_nonneg.2 (by simp only [τ];linarith))]
    refine zq ?_
    simp only [τ]
    rw [mul_div_assoc]
    linarith
  have qi:h∈Q σ R↔σ*R<h:=mul_lt_mul_iff_right₀ s0
  have b {s} (a:M<s):|d s|≤c/M:=(d1 s (M1.trans_lt a)).trans (div_le_div_of_nonneg_left c0.le M0 a.le)
  constructor
  · have:N (Ioi R) g h≤N (Ioi M) g h+N (Icc (τ R) (τ M)) L h:=by
      have u:{s|s∈Ioi R∧g s=h}⊆{s|s∈Ioi M∧g s=h}∪{s|s∈Ioc R M∧g s=h}:=fun s a=>(lt_or_ge M s).imp (⟨·,a.2⟩) (⟨⟨a.1,·⟩,a.2⟩)
      have v:{s|s∈Ioc R M∧g s=h}.encard≤{s|s∈Icc (τ R) (τ M)∧L s=h}.encard:=by
        refine encard_le_encard_of_injOn (f:=τ) (fun s a=>⟨⟨?_,?_⟩,?_⟩) (τm.injOn.mono fun s a=>a.1.1)
        · have:=div_le_div_of_nonneg_left c0.le R0 a.1.1.le
          have:=mul_le_mul_of_nonneg_left a.1.1.le s0.le
          simp only [τ]
          linarith
        · have:=div_le_div_of_nonneg_left c0.le (R0.trans a.1.1) a.1.2
          have:=mul_le_mul_of_nonneg_left a.1.2 s0.le
          simp only [τ]
          linarith
        · rw [←le ⟨s,a.1.1,rfl⟩,zy,τm.injOn.leftInvOn_invFunOn a.1.1,a.2]
      have:=zF.2 ((encard_le_encard u).trans ((encard_union_le _ _).trans (add_le_add_right v _)))
      rwa [zZ] at this
    refine this.trans ?_
    rw [←add_assoc,←add_assoc]
    refine add_le_add_left ?_ _
    rcases {s|s∈Ioi M∧g s=h}.eq_empty_or_nonempty with e|⟨s,a,k⟩
    · rw [N,e]
      simp
    have o:N (Ioi M) g h≤1:=by
      have:{s|s∈Ioi M∧g s=h}.encard≤1:=encard_le_one_iff.2 fun s t a b=>gm.injOn a.1 b.1 (a.2.trans b.2.symm)
      rw [N]
      exact_mod_cast zF.2 this
    refine o.trans ?_
    by_cases q:σ*R<h
    · rw [indicator_of_mem (qi.2 q),Pi.one_apply,add_assoc]
      exact le_self_add
    · have:=mul_le_mul_of_nonneg_left M1 s0.le
      have:=mul_lt_mul_of_pos_left (show M<s from a) s0
      have:=abs_le.1 (b a)
      simp only [g] at k
      rw [indicator_of_mem (s:=ze (σ*M) (c/M)) (by
        rw [zJ,zH,abs_le]
        constructor<;>linarith),Pi.one_apply,add_right_comm]
      exact le_add_self
  · by_cases q:h∈Q σ R
    swap
    · simp [q]
    rw [indicator_of_mem q,Pi.one_apply]
    replace q:=qi.1 q
    beta_reduce
    rcases le_or_gt h (σ*M) with a|a
    · rw [indicator_of_mem (s:=Ioc (σ*R) (σ*M)) ⟨q,a⟩,Pi.one_apply]
      exact (le_add_self.trans le_self_add).trans le_add_self
    rcases le_or_gt h (σ*M+c/M) with a'|a'
    · rw [indicator_of_mem (s:=ze (σ*M) (c/M)) (by
        rw [zJ,zH,abs_le]
        constructor<;>linarith [div_pos c0 M0]),Pi.one_apply]
      exact ((le_self_add).trans le_self_add).trans le_add_self
    have x1:M<(h-c/M)/σ:=by rw [lt_div_iff₀' s0];linarith
    have x2:(h-c/M)/σ≤(h+c/M)/σ:=by gcongr;linarith [div_pos c0 M0]
    have co:ContinuousOn g (Icc ((h-c/M)/σ) ((h+c/M)/σ)):=by
      have:ContinuousOn (L∘τ) (Icc ((h-c/M)/σ) ((h+c/M)/σ)):=l.continuous.comp_continuousOn (by
        refine .sub (by fun_prop) (.div continuousOn_const continuousOn_id fun x a=>?_)
        exact ((M0.trans x1).trans_le a.1).ne')
      refine this.congr fun s a=>?_
      have:=(M1.trans_lt x1).trans_le a.1
      rw [zy,←le ⟨s,this,rfl⟩,zy,τm.injOn.leftInvOn_invFunOn this]
    have b1:=abs_le.1 (b x1)
    have b2:=abs_le.1 (b (x1.trans_le x2))
    obtain ⟨s,a,rfl⟩:=intermediate_value_Icc x2 co (show h∈_ from by
      simp only [g,mul_div_cancel₀ _ s0.ne']
      constructor<;>linarith)
    exact (o1 (f:=g) ((M1.trans_lt x1).trans_le a.1:s∈Ioi R)).trans le_self_add
lemma r1 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:σ≠0) (d1:∀s>R,|d s|≤c/s) (d2:∀s>R,∀t>R,|d s-d t|≤c*|1/s-1/t|):∃E:ℝ→ENNReal,Measurable E∧∫⁻h,E h≤zb (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
  rcases s0.lt_or_gt with s0|s0
  · obtain ⟨E,m,i,k⟩:=r0 (d:=fun s=>-d s) c0 R0 (neg_pos.2 s0) (by simpa using d1) fun s a t b=>by
      rw [neg_sub_neg,abs_sub_comm]
      exact d2 s a t b
    refine ⟨fun h=>E (-h),m.comp measurable_neg,(lintegral_neg_eq_self E).trans_le i,fun h=>?_⟩
    have:=k (-h)
    rwa [show N (Ioi R) (fun s=>-σ*s+-d s) (-h)=N (Ioi R) (fun s=>σ*s+d s) h by
      simp only [N,neg_mul,←neg_add,neg_inj],show (Q (-σ) R).indicator (1:ℝ→ENNReal) (-h)=(Q σ R).indicator 1 h by
      simp [Q,indicator]
      congr] at this
  · exact r0 c0 R0 s0 d1 d2
lemma wx {G:ℂ[X]} (n0:G.natDegree≠0) (c1:G.coeff (G.natDegree-1)=0):∃e:ℂ→ℂ,∃K:NNReal,∃ρ>0,e 0=0∧LipschitzOnWith K e (zm 0 ρ)∧∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree:=by
  have b0:G.leadingCoeff≠0:=leadingCoeff_ne_zero.2 fun h=>n0 (by simp [h])
  set u:ℂ→ℂ:=fun z=>(G.reverse.eval z/G.leadingCoeff)^((G.natDegree:ℂ)⁻¹)
  have q0:G.reverse.eval 0/G.leadingCoeff=1:=by rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse,div_self b0]
  have u0:u 0=1:=by simp only [u];rw [q0,yy]
  have ud:∀ᶠz in nhds 0,DifferentiableAt ℂ u z:=by
    have:ContinuousAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0:=by fun_prop
    filter_upwards [this.eventually_mem (zt.mem_nhds (by rw [q0];simp))] with z h
    exact .cpow_const (by fun_prop) h
  have e0:dslope u 0 0=0:=by
    have:HasDerivAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0 0:=by
      have:=(G.reverse.hasDerivAt 0).div_const G.leadingCoeff
      rwa [←coeff_zero_eq_eval_zero,coeff_derivative,zero_add,coeff_one_reverse,nextCoeff_of_natDegree_pos (by omega),c1,zero_mul,zero_div] at this
    have:=this.cpow_const (c:=(G.natDegree:ℂ)⁻¹) (.inl (by rw [q0];simp))
    rw [dslope_same,this.deriv,mul_zero]
  have:AnalyticAt ℂ (dslope u 0) 0:=((yz ud).2 fun z h=>DifferentiableAt.differentiableWithinAt h).analyticAt ud
  obtain ⟨K,t,h,l⟩:=(this.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨ρ,r,i⟩:=Metric.mem_nhds_iff.1 h
  refine ⟨_,K,ρ,r,e0,l.mono i,fun z hz=>?_⟩
  have:z+dslope u 0 z⁻¹=z*u z⁻¹:=by
    rw [dslope_of_ne _ (inv_ne_zero hz),slope_def_field,u0]
    field_simp
    ring
  rw [this,mul_pow,yA _ n0]
  have:=invertibleOfNonzero hz
  have:=eval₂_reverse_mul_pow (RingHom.id ℂ) z G
  rw [invOf_eq_inv] at this
  rw [eval,←this,eval]
  field_simp
lemma wy {e:ℂ→ℂ} {K:NNReal} {ρ:ℝ} (r:0<ρ) (e0:e 0=0) (l:LipschitzOnWith K e (zm 0 ρ)):∃r>0,(∀z:ℂ,r≤‖z‖→‖e z⁻¹‖≤K/‖z‖∧‖z‖≤2*‖z+e z⁻¹‖∧‖z+e z⁻¹‖≤2*‖z‖)∧(∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖e z⁻¹-e w⁻¹‖≤K/(‖z‖*‖w‖)*‖z-w‖∧‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖)∧∀w:ℂ,2*r≤‖w‖→∃z,r≤‖z‖∧z+e z⁻¹=w:=by
  obtain ⟨r,r1,r2,r3⟩:∃r:ℝ,1≤r∧1/ρ<r∧2*K≤r:=⟨max 1 (max (1/ρ+1) (2*K)),by simp,by simp,by simp⟩
  have r0:=one_pos.trans_le r1
  have m {z:ℂ} (h:r≤‖z‖):z⁻¹∈zm 0 ρ:=by
    rw [mem_ball_zero_iff,norm_inv]
    exact inv_lt_of_inv_lt₀ ‹_› (by rw [←one_div];linarith)
  have a {z:ℂ} (h:r≤‖z‖):‖e z⁻¹‖≤K/‖z‖∧K/‖z‖≤1/2:=by
    have:=l.dist_le_mul _ (m h) 0 (by simpa)
    rw [e0,dist_zero_right,dist_zero_right,norm_inv] at this
    refine ⟨this,(div_le_iff₀ (r0.trans_le h)).2 (by linarith)⟩
  have b {z w:ℂ} (h:r≤‖z‖) (i:r≤‖w‖):‖e z⁻¹-e w⁻¹‖≤K/(‖z‖*‖w‖)*‖z-w‖∧K/(‖z‖*‖w‖)≤1/2:=by
    have h0:=r0.trans_le h
    have i0:=r0.trans_le i
    have:=l.dist_le_mul _ (m h) _ (m i)
    rw [dist_eq_norm,dist_eq_norm,inv_sub_inv (norm_pos_iff.1 h0) (norm_pos_iff.1 i0),norm_div,norm_mul,norm_sub_rev w] at this
    refine ⟨this.trans_eq (by ring),(div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith
  refine ⟨r,r0,fun z h=>?_,fun z w h i=>?_,fun w h=>?_⟩
  · have:=a h
    have:=norm_add_le z (e z⁻¹)
    have:=norm_sub_le (z+e z⁻¹) (e z⁻¹)
    rw [add_sub_cancel_right] at this
    refine ⟨(a h).1,?_,?_⟩<;>linarith
  · have q:=b h i
    refine ⟨q.1,?_⟩
    have:=norm_sub_le (z+e z⁻¹-(w+e w⁻¹)) (e z⁻¹-e w⁻¹)
    rw [show z+e z⁻¹-(w+e w⁻¹)-(e z⁻¹-e w⁻¹)=z-w by ring] at this
    nlinarith [norm_nonneg (z-w)]
  · have o {z} (h:z∈ze w 1):r≤‖z‖:=by
      have:=norm_sub_norm_le w z
      rw [←dist_eq_norm,dist_comm] at this
      linarith [zJ.1 h]
    have:ApproximatesLinearOn (fun z=>z+e z⁻¹) (ContinuousLinearMap.id ℂ ℂ) (ze w 1) (1/2):=fun z a y c=>by
      have q:=b (o a) (o c)
      simp only [ContinuousLinearMap.id_apply]
      rw [show z+e z⁻¹-(y+e y⁻¹)-(z-y)=e z⁻¹-e y⁻¹ by ring]
      refine q.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simpa using q.2
    have:=this.surjOn_closedBall_of_nonlinearRightInverse (ContinuousLinearEquiv.refl ℂ ℂ).toNonlinearRightInverse zero_le_one le_rfl
    obtain ⟨z,c,k⟩:=this (show w∈_ by
      have:=a (o (Metric.mem_closedBall_self zero_le_one))
      simp [ContinuousLinearEquiv.toNonlinearRightInverse]
      norm_num
      linarith)
    exact ⟨z,o c,k⟩
def ph (β:ℝ) (n k:ℕ):ℝ:=(za*k-β)/n
lemma pe (θ s a:ℝ):p θ (s*zc (a*Complex.I))=s*zd (a-θ):=by
  rw [p,mul_left_comm,←zi,show -(θ:ℂ)*Complex.I+a*Complex.I=(a-θ:ℝ)*Complex.I by push_cast;ring,zv,zn]
lemma pn (θ) (z):|p θ z|≤‖z‖:=(yB _).trans_eq (by rw [norm_mul,←yC,zj,one_mul])
lemma ps (θ z w):p θ (z-w)=p θ z-p θ w:=by simp only [p,mul_sub,yD]
lemma ex (a:ℝ) (n:ℕ):zc (a*Complex.I)^n=zc ((n*a:ℝ)*Complex.I):=by
  rw [←yE]
  push_cast
  ring_nf
def P (σ R:ℝ):Set ℝ:={h|0<σ*h∧σ*h≤σ*(σ*R)}
lemma vP {σ:ℝ} (s:σ≠0) (R:ℝ):MeasurableSet (P σ R)∧volume (P σ R)=zb (|σ| *R):=by
  rcases s.lt_or_gt with s|s
  · rw [show P σ R=Ico (σ*R) 0 by
      ext h
      rw [P,mem_ofPred_eq,mul_le_mul_left_of_neg s]
      exact ⟨fun a=>⟨a.2,(neg_iff_neg_of_mul_pos a.1).1 s⟩,fun a=>⟨mul_pos_of_neg_of_neg s a.2,a.1⟩⟩,Real.volume_Ico,abs_of_neg s,zero_sub,neg_mul]
    exact ⟨measurableSet_Ico,rfl⟩
  · rw [show P σ R=Ioc 0 (σ*R) by
      ext h
      rw [P,mem_ofPred_eq,mul_le_mul_iff_right₀ s,mul_pos_iff_of_pos_left s,mem_Ioc],zI,abs_of_pos s,sub_zero]
    exact ⟨measurableSet_Ioc,rfl⟩
lemma nQ {σ:ℕ→ℝ} {h R:ℝ} {n:ℕ} (h0:h≠0) (s:∀k,σ k≠0) (t:∀k,σ (n+k)=-σ k) (R0:0 < R):∑k∈zf (n+n),(Q (σ k) R).indicator (1:ℝ→ENNReal) h+∑k∈zf (n+n),(P (σ k) R).indicator (1:ℝ→ENNReal) h=n:=by
  have e k:(Q (σ k) R).indicator (1:ℝ→ENNReal) h+(P (σ k) R).indicator (1:ℝ→ENNReal) h={h|0<σ k*h}.indicator 1 h:=by
    have:0<σ k*(σ k*R):=by
      rw [←mul_assoc]
      exact mul_pos (mul_self_pos.2 (s k)) R0
    refine (congrFun (indicator_union_of_disjoint (disjoint_left.2 fun x a b=>b.2.not_gt a) _) h).symm.trans ?_
    congr 1
    ext x
    exact ⟨fun a=>a.elim this.trans And.left,fun a=>(lt_or_ge (σ k*(σ k*R)) (σ k*x)).imp_right (⟨a,·⟩)⟩
  rw [←zK,zh rfl fun k _=>e k,Finset.sum_range_add,←zK,zh rfl (g:=fun _=>1) fun k _=>?_]
  · simp
  simp only [indicator,mem_ofPred_eq,t,neg_mul,Left.neg_pos_iff,Pi.one_apply]
  rcases (mul_ne_zero (s k) h0).lt_or_gt with o|o<;>simp [o,o.le]
lemma ei' (a b:ℝ):zc (a*Complex.I)=zc (b*Complex.I)↔∃m:ℤ,a=b+m*(2*za):=by
  rw [yF]
  refine exists_congr fun m=>?_
  rw [show (b:ℂ)*Complex.I+m*(2*za*Complex.I)=((b+m*(2*za):ℝ):ℂ)*Complex.I by push_cast;ring,mul_left_inj' Complex.I_ne_zero,yG]
lemma nT {G:ℂ[X]} {β:ℝ} (n0:G.natDegree≠0) (b:G.leadingCoeff=zc (β*Complex.I)) {e:ℂ→ℂ} {r:ℝ} (r0:0 < r) (g:∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree) (i:∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖) {R:ℝ} (R0:0 < R) (l:∀z,‖z‖<r→‖G.eval z‖≤R^G.natDegree) {Z:ℂ→ℂ} (zr:∀w:ℂ,R<‖w‖→ r≤‖Z w‖∧Z w+e (Z w)⁻¹=w) (θ h:ℝ):N (W G) (p θ) h=N (S G (R^G.natDegree)) (p θ) h+∑k∈zf (G.natDegree+G.natDegree),N (Ioi R) (fun s=>p θ (Z (s*zc (ph β G.natDegree k*Complex.I)))) h:=by
  set n:=G.natDegree
  have nr:(n:ℝ)≠0:=Nat.cast_ne_zero.2 n0
  have en (k:ℕ):n*ph β n k=za*k-β:=by rw [ph];field_simp
  have nn {s:ℝ} (a:R<s) (k:ℕ):‖(s:ℂ)*zc (ph β n k*Complex.I)‖=s:=by rw [norm_mul,zj,mul_one,z1 (R0.trans a).le]
  have gw {z} (h:r≤‖z‖):=g z (norm_pos_iff.1 (r0.trans_le h))
  have u:{z|z∈(W G)∧p θ z=h}={z|z∈S G (R^n)∧p θ z=h}∪⋃k:Fin (n+n),(fun s:ℝ=>Z (s*zc (ph β n k*Complex.I))) '' {s|s∈Ioi R∧p θ (Z (s*zc (ph β n k*Complex.I)))=h}:=by
    ext z
    simp only [mem_union,mem_iUnion,mem_image,mem_ofPred_eq,S]
    constructor
    · rintro ⟨a,q⟩
      refine (le_or_gt ‖G.eval z‖ (R^n)).imp (fun c=>⟨⟨a,c⟩,q⟩) fun c=>?_
      have zz:r≤‖z‖:=not_lt.1 fun d=>c.not_ge (l z d)
      rw [gw zz] at a c
      set w:=z+e z⁻¹
      rw [b,norm_mul,zj,one_mul,norm_pow] at c
      have c:=lt_of_pow_lt_pow_left₀ n (norm_nonneg w) c
      have w0:=R0.trans c
      have o:=zU w
      rw [b,←o,mul_pow,ex,mul_left_comm,←zi,←add_mul,←zu,←zE,zv,zn,mul_eq_zero,or_iff_right (pow_pos w0 n).ne',zl] at a
      obtain ⟨m,hm⟩:=a
      have M0:(0:ℤ)<(n+n:ℕ):=by omega
      have m1:=Int.emod_nonneg m M0.ne'
      have m2:=Int.emod_lt_of_pos m M0
      have m3:=Int.emod_add_mul_ediv m (n+n:ℕ)
      lift m%(n+n:ℕ) to ℕ using m1 with k
      have:zc (ph β n k*Complex.I)=zc (w.arg*Complex.I):=(ei' _ _).2 ⟨-(m/(n+n:ℕ)),by
        rw [ph]
        generalize m/(n+n:ℕ)=j at *
        rw [←m3] at hm
        push_cast at hm ⊢
        field_simp
        linarith⟩
      have t:=zr w c
      have:Z (‖w‖*zc (ph β n k*Complex.I))=z:=by
        rw [this,o]
        have:=i _ _ t.1 zz
        rw [t.2,sub_self,norm_zero,mul_zero] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      exact ⟨⟨k,by omega⟩,_,⟨c,by rwa [this]⟩,this⟩
    · rintro (a|⟨k,s,⟨a,q⟩,rfl⟩)
      · exact ⟨a.1.1,a.2⟩
      · refine ⟨?_,q⟩
        have t:=zr _ (a.trans_eq (nn a k).symm)
        rw [gw t.1,t.2,mul_pow,ex,en,b,mul_left_comm,←zi,←add_mul,←zu,add_sub_cancel,←zE,zv,zn,mul_comm za,Real.sin_nat_mul_pi,mul_zero]
  have J {s t:ℝ} (a:R<s) (c:R<t) (j k:Fin (n+n)) (o:Z (s*zc (ph β n j*Complex.I))=Z (t*zc (ph β n k*Complex.I))):s=t∧j=k:=by
    have o:=congrArg (fun z=>z+e z⁻¹) o
    simp only [(zr _ (a.trans_eq (nn a j).symm)).2,(zr _ (c.trans_eq (nn c k).symm)).2] at o
    have q:=congrArg norm o
    rw [nn a,nn c] at q
    subst q
    obtain ⟨m,v⟩:=(ei' _ _).1 (mul_left_cancel₀ (yH.2 (R0.trans a).ne') o)
    have:(j:ℝ)=k+m*(n+n):=mul_left_cancel₀ Real.pi_ne_zero (by
      rw [ph,ph] at v
      field_simp at v
      linarith)
    norm_cast at this
    refine ⟨rfl,Fin.ext ?_⟩
    have:=congrArg (·%((n+n:ℕ):ℤ)) this
    simp only [Int.add_mul_emod_self_right] at this
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  rw [N,u,encard_union_eq,encard_iUnion_of_finite,finsum_eq_sum_of_fintype,zZ,N,Finset.sum_range]
  · congr 1
    refine (map_sum ENat.toENNRealRingHom _ _).trans (zh rfl fun k _=>congrArg _ (InjOn.encard_image fun s a t c o=>(J a.1 c.1 k k o).1))
  · intro j k o
    refine disjoint_left.2 ?_
    rintro _ ⟨s,a,rfl⟩ ⟨t,c,q⟩
    exact o (J c.1 a.1 _ _ q).2.symm
  · refine disjoint_left.2 fun z a o=>?_
    obtain ⟨k,s,⟨c,-⟩,rfl⟩:=mem_iUnion.1 o
    have t:=zr _ (c.trans_eq (nn c k).symm)
    have:=a.1.2
    rw [gw t.1,t.2,norm_mul,b,zj,one_mul,norm_pow,nn c] at this
    exact this.not_gt (pow_lt_pow_left₀ c R0.le n0)
lemma im {G:ℂ[X]} {β:ℝ} (b:G.leadingCoeff=zc (β*Complex.I)) (θ:ℝ):(G.leadingCoeff*zc (θ*Complex.I)^G.natDegree).im=zd (β+G.natDegree*θ):=by
  rw [b,ex,←zi,←add_mul,←zu,zn]
lemma se {β θ:ℝ} {n:ℕ} (n0:n≠0) (H:zd (β+n*θ)≠0) (k):zd (ph β n k-θ)≠0:=fun h=>H (by
  obtain ⟨m,h⟩:=zl.1 h
  refine zl.2 ⟨k-n*m,?_⟩
  rw [ph] at h
  field_simp at h
  push_cast
  linarith)
lemma th {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0):∃R0>0,∃c>0,∀R≥R0,∀β θ:ℝ,∀G:ℂ[X],G=C (zc (β*Complex.I))*q→zd (β+q.natDegree*θ)≠0→
  (∫⁻h,(q.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^q.natDegree)) (p θ) h)≤∑k∈zf (q.natDegree+q.natDegree),zb (|zd (ph β q.natDegree k-θ)| *R)+zb (c/R)∧∑k∈zf (q.natDegree+q.natDegree),zb (|zd (ph β q.natDegree k-θ)| *R)≤(∫⁻h,(q.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^q.natDegree)) (p θ) h)+zb (c/R):=by
  obtain ⟨e,K,ρ,ρ0,e0,l,g⟩:=wx n0 c1
  obtain ⟨r,r0,w1,w2,w3⟩:=wy ρ0 e0 l
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn q.continuous.continuousOn
  refine ⟨max 1 (max (2*r) B),by simp,(q.natDegree+q.natDegree)*(5*(8*K+1)),by positivity,fun R hR β θ G hG H=>?_⟩
  obtain ⟨R1,R2,R3⟩:1≤R∧2*r≤R∧B≤R:=by simpa using hR
  have R0:=one_pos.trans_le R1
  have E:zc (β*Complex.I)≠0:=zG _
  have d:G.natDegree=q.natDegree:=by rw [hG,natDegree_C_mul E]
  have b:G.leadingCoeff=zc (β*Complex.I):=by rw [hG,leadingCoeff_mul,leadingCoeff_C,b,mul_one]
  have g:∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree:=fun z h=>by rw [b,d,hG,eval_mul,eval_C,g z h,Monic.leadingCoeff ‹_›,one_mul]
  have hB:∀z∈ze 0 r,‖G.eval z‖≤B:=fun z h=>by
    rw [hG,eval_mul,eval_C,norm_mul,zj,one_mul]
    exact hB z h
  rw [←d] at n0 H ⊢
  have:∀w:ℂ,∃z,R<‖w‖→ r≤‖z‖∧z+e z⁻¹=w:=fun w=>by
    by_cases o:R<‖w‖
    · obtain ⟨z,h⟩:=w3 w (R2.trans o.le)
      exact ⟨z,fun _=>h⟩
    · exact ⟨0,fun h=>(o h).elim⟩
  choose Z zr using this
  have T:=nT n0 b r0 g (fun z w a c=>(w2 z w a c).2) R0 (fun z h=>(hB z (by simpa using h.le)).trans (R3.trans (le_self_pow₀ R1 n0))) zr θ
  set n:=G.natDegree
  set Y:ℕ→ℝ→ℂ:=fun k s=>s*zc (ph β n k*Complex.I)
  have nn {s:ℝ} (a:s>R) (k:ℕ):R<‖Y k s‖∧‖Y k s‖=s:=by
    have:‖Y k s‖=s:=by rw [norm_mul,zj,mul_one,z1 (R0.trans a).le]
    exact ⟨by rwa [this],this⟩
  have σ0:=se n0 H
  have dd {k s} (a:s>R):p θ (Z (Y k s))-zd (ph β n k-θ)*s=-p θ (e (Z (Y k s))⁻¹)∧r≤‖Z (Y k s)‖∧s≤2*‖Z (Y k s)‖:=by
    obtain ⟨o,q⟩:=zr _ (nn a k).1
    have:=(w1 _ o).2.2
    rw [q,(nn a k).2] at this
    refine ⟨?_,o,this⟩
    rw [mul_comm,←pe,←neg_sub,←ps,neg_inj]
    congr 1
    linear_combination -q
  have r k:=r1 (c:=8*K+1) (d:=fun s=>p θ (Z (Y k s))-zd (ph β n k-θ)*s) (by positivity) R0 (σ0 k) (fun s a=>by
    obtain ⟨u,v,w⟩:=dd (k:=k) a
    have s0:=R0.trans a
    rw [u,abs_neg]
    refine (pn _ _).trans ((w1 _ v).1.trans ?_)
    rw [div_le_div_iff₀ (r0.trans_le v) s0]
    nlinarith [K.2,r0.trans_le v]) fun s a t a'=>by
      obtain ⟨u,v,w⟩:=dd (k:=k) a
      obtain ⟨u',v',w'⟩:=dd (k:=k) a'
      have s0:=R0.trans a
      have t0:=R0.trans a'
      rw [u,u',neg_sub_neg,abs_sub_comm,←ps]
      have o:=w2 _ _ v v'
      have q:=o.2
      rw [(zr _ (nn a k).1).2,(zr _ (nn a' k).1).2,←sub_mul,norm_mul,zj,mul_one,←yI,yJ,z2] at q
      refine (pn _ _).trans (o.1.trans ?_)
      rw [show 1/s-1/t=(t-s)/(s*t) by field_simp,abs_div,abs_of_pos (mul_pos s0 t0),abs_sub_comm t]
      have i:s*t≤4*(‖Z (Y k s)‖*‖Z (Y k t)‖):=(mul_le_mul w w' t0.le (by positivity)).trans_eq (by ring)
      have:K/(‖Z (Y k s)‖*‖Z (Y k t)‖)≤4*K/(s*t):=by
        rw [div_le_div_iff₀ (mul_pos (r0.trans_le v) (r0.trans_le v')) (mul_pos s0 t0)]
        nlinarith [K.2]
      refine (mul_le_mul this q (norm_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div,mul_div_assoc',div_le_div_iff_of_pos_right (mul_pos s0 t0)]
      nlinarith [K.2,abs_nonneg (s-t)]
  simp only [add_sub_cancel] at r
  choose E Em Ei Eh using r
  have σm k:Measurable ((P (zd (ph β n k-θ)) R).indicator (1:ℝ→ENNReal)):=measurable_one.indicator (vP (σ0 k) R).1
  have ie:∫⁻h,∑k∈zf (n+n),E k h≤zb ((n+n)*(5*(8*K+1))/R):=by
    rw [lintegral_finsetSum _ fun k _=>Em k]
    refine (z3 _ _ _ fun k _=>Ei k).trans_eq ?_
    rw [Finset.card_range,nsmul_eq_mul,←z4,←zo (by positivity)]
    push_cast
    ring_nf
  have ip:∫⁻h,∑k∈zf (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h=∑k∈zf (n+n),zb (|zd (ph β n k-θ)| *R):=by
    rw [lintegral_finsetSum _ fun k _=>σm k]
    exact zh rfl fun k _=>(lintegral_indicator_one (vP (σ0 k) R).1).trans (vP (σ0 k) R).2
  have Mν:=Ml (cv (Sc G (R^n))) (pd θ)
  have Me:Measurable fun h=>∑k∈zf (n+n),E k h:=Finset.measurable_fun_sum _ fun k _=>Em k
  have M h (h0:h≠0):(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h≤∑k∈zf (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h+∑k∈zf (n+n),E k h∧∑k∈zf (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h≤(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h+∑k∈zf (n+n),E k h:=by
    have q:=nQ h0 σ0 (fun k=>by
      rw [←zD,ph,ph]
      push_cast
      congr 1
      field_simp
      ring) R0
    have x:=tsub_add_cancel_of_le (nb (by rwa [im b]) h:N (W G) (p θ) h≤n)
    have t1:=zs fun k (_:k∈zf (n+n))=>(Eh k h).1
    have t2:=zs fun k (_:k∈zf (n+n))=>(Eh k h).2
    rw [zK] at t1 t2
    have fn:=yK n
    nth_rw 2 [T h] at x
    generalize (n:ENNReal)-_=X at *
    constructor
    · refine (yL (ne_top_of_le_ne_top fn (x.symm ▸ (le_add_self.trans le_add_self)))).1 ((add_assoc _ _ _).trans_le (x.trans_le (q.symm.trans_le ?_)))
      refine (add_le_add_left t2 _).trans_eq (by ring)
    · refine (yM (ne_top_of_le_ne_top fn (q.symm ▸ le_self_add))).1 (q.trans_le (x.symm.trans_le ?_))
      refine (add_le_add_right (add_le_add_right t1 _) _).trans_eq (by ring)
  have ae:∀ᵐh:ℝ,h≠0:=by simp [ae_iff]
  rw [←ip,←lintegral_add_right _ Mν]
  constructor
  · refine le_trans ?_ (add_le_add_right ie _)
    rw [←lintegral_add_right _ Me]
    exact lintegral_mono_ae (ae.mono fun h a=>(M h a).1)
  · refine le_trans ?_ (add_le_add_right ie _)
    rw [←lintegral_add_right _ Me]
    exact lintegral_mono_ae (ae.mono fun h a=>(M h a).2)
lemma nx (G:ℂ[X]) (θ h:ℝ):N (W G) (p θ) h=({x:ℝ|(G.eval (zc (θ*Complex.I)*(x+h*Complex.I))).im=0}.encard:ENat):=by
  have i:Function.Injective fun x:ℝ=>zc (θ*Complex.I)*(x+h*Complex.I):=fun x y e=>by
    simpa using mul_left_cancel₀ (zG _) e
  rw [N,←i.encard_image]
  congr 2
  ext z
  constructor
  · rintro ⟨a,b⟩
    have E:zc (θ*Complex.I)*((zc (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,p,zX,←mul_assoc,←zi]
      simp
    exact ⟨_,by rwa [mem_ofPred_eq,E],E⟩
  · rintro ⟨x,a,rfl⟩
    refine ⟨a,?_⟩
    rw [p,←mul_assoc,←zi]
    simp
lemma sa {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0):∃R0>0,∃c>0,∀T≥R0,ze 0 T⊆{z|‖q.eval z‖≤(T+c/T)^q.natDegree}∧{z|‖q.eval z‖≤(T-c/T)^q.natDegree}⊆ze 0 T∧T/2≤T-c/T:=by
  obtain ⟨e,K,ρ,ρ0,e0,l,g⟩:=wx n0 c1
  obtain ⟨r,r0,w1,-,-⟩:=wy ρ0 e0 l
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn q.continuous.continuousOn
  have K0:=K.2
  refine ⟨max (2*(2*K+1)) (max 1 (max r B)),by simp,2*K+1,by positivity,fun T hT=>?_⟩
  obtain ⟨T1,T2,T3,T4⟩:2*(2*K+1)≤T∧1≤T∧r≤T∧B≤T:=by simpa using hT
  have T0:=one_pos.trans_le T2
  have c0:0<(2*K+1)/T:=by positivity
  have k {z:ℂ} (h:r≤‖z‖):‖q.eval z‖=‖z+e z⁻¹‖^q.natDegree∧‖z+e z⁻¹‖≤‖z‖+K/‖z‖∧‖z‖≤‖z+e z⁻¹‖+K/‖z‖:=by
    have:=(w1 z h).1
    have:=norm_add_le z (e z⁻¹)
    have:=norm_sub_le (z+e z⁻¹) (e z⁻¹)
    rw [add_sub_cancel_right] at this
    refine ⟨?_,by linarith,by linarith⟩
    rw [g z (norm_pos_iff.1 (r0.trans_le h)),b.leadingCoeff,one_mul,norm_pow]
  have h2:T/2≤T-(2*K+1)/T:=by
    have:(2*K+1)/T≤T/2:=by
      rw [div_le_div_iff₀ T0 two_pos]
      nlinarith
    linarith
  refine ⟨fun z h=>?_,fun z h=>?_,h2⟩
  · rw [mem_closedBall_zero_iff] at h
    rcases le_or_gt r ‖z‖ with a|a
    · obtain ⟨u,v,-⟩:=k a
      rw [mem_ofPred_eq,u]
      refine pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 fun o=>?_) _
      have z0:=r0.trans_le a
      have:=(w1 z a).2.2
      have:K/‖z‖≤(2*K+1)/T:=by
        rw [div_le_div_iff₀ z0 T0]
        nlinarith
      linarith
    · have:=hB z (by simpa using a.le)
      exact this.trans (T4.trans ((le_self_pow₀ T2 n0).trans (pow_le_pow_left₀ T0.le (by linarith) _)))
  · rw [mem_closedBall_zero_iff]
    refine not_lt.1 fun a=>?_
    obtain ⟨u,-,v⟩:=k (T3.trans a.le)
    rw [mem_ofPred_eq,u] at h
    have h:=le_of_pow_le_pow_left₀ n0 (by linarith) h
    have:K/‖z‖≤(2*K+1)/T:=by gcongr;linarith
    linarith
def Y (q:ℂ[X]) (k:ℕ) (ψ:ℝ):ENNReal:=∫⁻θ in Icc 0 za,∫⁻h,(q.natDegree-N {z|((C (zc ((k*θ-ψ:ℝ)*Complex.I))*q).eval z).im=0} (p θ) h)
lemma hs {n:ℕ} (n0:n≠0) (k:ℕ) (ψ:ℝ) {R:ℝ} (R0:0≤R):∫⁻θ in Icc 0 za,∑i∈zf (n+n),zb (|zd (ph (k*θ-ψ) n i-θ)| *R)=zb (4*n*R):=by
  have p0:=zw
  have N0:(n:ℝ)≠0:=by exact_mod_cast n0
  let H:ℝ→ℝ:=fun x=>∑i∈zf (n+n),|zd (x/n+i*(za/n))|
  have hc:Continuous H:=by fun_prop
  have hp:Function.Periodic H za:=fun x=>by
    have:=(zS (fun i:ℕ=>|zd (x/n+i*(za/n))|) (n+n)).symm.trans (zT _ _)
    rw [show x/n+(n+n:ℕ)*(za/n)=x/n+2*za by push_cast;field_simp;ring,Real.sin_add_two_pi,Nat.cast_zero,zero_mul,add_zero] at this
    refine Eq.trans (zh rfl fun i _=>?_) (add_right_cancel this).symm
    push_cast
    congr 2
    ring
  have h1:∫x in 0..Real.pi,H x=4*n:=by
    have a (i:ℕ):∫x in 0..Real.pi,|zd (x/n+i*(za/n))|=n*∫x in i*(za/n)..(i+1:ℕ)*(za/n),|zd x|:=by
      rw [intervalIntegral.integral_comp_div_add (fun x=>|zd x|) N0,smul_eq_mul]
      push_cast
      congr 2<;>ring
    have b:∫x in 0..Real.pi,|zd x|=2:=by
      rw [intervalIntegral.integral_congr (g:=zd) fun x h=>abs_of_nonneg (Real.sin_nonneg_of_mem_Icc (by rwa [uIcc_of_le p0.le] at h)),integral_sin]
      norm_num
    have c:Function.Periodic (fun x=>|zd x|) za:=fun x=>by simp [zD]
    have i (a b:ℝ):IntervalIntegrable (fun x=>|zd x|) volume a b:=(by fun_prop:Continuous fun x=>|zd x|).intervalIntegrable _ _
    simp only [H]
    rw [intervalIntegral.integral_finsetSum fun i _=>(by fun_prop:Continuous _).intervalIntegrable _ _,zh rfl fun i _=>a i,←zV,intervalIntegral.sum_integral_adjacent_intervals (a:=fun i:ℕ=>i*(za/n)) fun _ _=>i _ _]
    have:=c.intervalIntegral_add_zsmul_eq 2 0 i
    rw [zero_add (za),b] at this
    rw [Nat.cast_zero,zero_mul,show (n+n:ℕ)*(za/n)=0+(2:ℤ)•za by push_cast;field_simp;simp;ring,this]
    simp
    ring
  have K0:(k+n:ℝ)≠0:=by positivity
  have h2:∫θ in 0..Real.pi,H (ψ-(k+n)*θ)=4*n:=by
    rw [intervalIntegral.integral_comp_sub_mul H K0,mul_zero,sub_zero]
    have:=hp.intervalIntegral_add_zsmul_eq (k+n:ℕ) (ψ-(k+n)*za) fun a b=>hc.intervalIntegrable a b
    rw [hp.intervalIntegral_add_eq _ 0,zero_add,h1,show ψ-(k+n)*za+((k+n:ℕ):ℤ)•za=ψ by simp] at this
    rw [this]
    simp
    field_simp
  rw [←h2,intervalIntegral.integral_of_le p0.le,←integral_Icc_eq_integral_Ioc,←integral_mul_const,ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun θ=>?_
    rw [Finset.sum_mul,zC fun i _=>by positivity]
    refine zh rfl fun i _=>?_
    congr 4
    rw [ph]
    field_simp
    ring
  · exact (by fun_prop:Continuous _).integrableOn_Icc
  · exact .of_forall fun θ=>mul_nonneg (Finset.sum_nonneg fun i _=>abs_nonneg _) R0
lemma ke {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0) {k:ℕ} (k0:0<k) (ψ:ℝ):∃R0>0,∃c>0,∀T≥R0,Y q k ψ+∫⁻z in ze 0 T,zb (F q k ψ z)≤zb (4*q.natDegree*T)+zb (c/T)∧zb (4*q.natDegree*T)≤Y q k ψ+(∫⁻z in ze 0 T,zb (F q k ψ z))+zb (c/T):=by
  obtain ⟨R0,r0,c,c0,h⟩:=th n0 b c1
  obtain ⟨R1,r1,d,d0,g⟩:=sa n0 b c1
  set n:=q.natDegree
  have ae:∀ᵐθ∂volume.restrict (Icc 0 za),zd (k*θ-ψ+n*θ)≠0:=by
    have:(k+n:ℝ)≠0:=by positivity
    refine ae_restrict_of_ae ((countable_range fun m:ℤ=>(m*za+ψ)/(k+n)).ae_notMem volume |>.mono fun θ h o=>h ?_)
    obtain ⟨m,h⟩:=zl.1 o
    exact ⟨m,by simp only [h];field_simp;ring⟩
  have Q {R:ℝ} (hR:R≥R0):Y q k ψ+∫⁻z in {z|‖q.eval z‖≤R^n},zb (F q k ψ z)≤zb (4*n*R)+zb (c*za/R)∧zb (4*n*R)≤Y q k ψ+(∫⁻z in {z|‖q.eval z‖≤R^n},zb (F q k ψ z))+zb (c*za/R):=by
    have p0:=r0.trans_le hR
    obtain ⟨m,s⟩:=af n0 (isClosed_le q.continuous.norm continuous_const:IsClosed {z|‖q.eval z‖≤R^n}).measurableSet k0 ψ
    have e θ:{z|‖q.eval z‖≤R^n}∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}=S (C (zc ((k*θ-ψ:ℝ)*Complex.I))*q) (R^n):=by
      ext z
      simp only [S,mem_inter_iff,mem_ofPred_eq,eval_mul,eval_C,norm_mul,zj,one_mul,and_comm]
    simp only [e] at m s
    have K:∫⁻_ in Icc 0 za,zb (c/R)=zb (c*za/R):=by
      rw [setLIntegral_const,zY,sub_zero,←zo (by positivity)]
      ring_nf
    have j:∫⁻θ in Icc 0 za,∑i∈zf (n+n),zb (|zd (ph (k*θ-ψ) n i-θ)| *R)=zb (4*n*R):=hs n0 k ψ p0.le
    rw [Y,←s,←j,←K,←lintegral_add_right' _ m,←lintegral_add_right _ measurable_const,←lintegral_add_right _ measurable_const]
    exact ⟨lintegral_mono_ae (ae.mono fun θ o=>(h R hR _ θ _ rfl o).1),lintegral_mono_ae (ae.mono fun θ o=>(h R hR _ θ _ rfl o).2)⟩
  refine ⟨max R1 (2*R0),by simp [r1],4*n*d+2*(c*za),by positivity,fun T hT=>?_⟩
  obtain ⟨T1,T2⟩:R1≤T∧2*R0≤T:=by simpa using hT
  have T0:=r1.trans_le T1
  obtain ⟨g1,g2,g3⟩:=g T T1
  have d1:=div_pos d0 T0
  have p0:=zw
  have w {R:ℝ} (h:T/2≤R):c*za/R≤2*(c*za)/T:=by
    rw [div_le_div_iff₀ (by linarith) T0]
    nlinarith [mul_pos c0 p0]
  constructor
  · refine (add_le_add_right (lintegral_mono_set g1) _).trans ((Q (R:=T+d/T) (by linarith)).1.trans ?_)
    rw [←zg (by positivity) (by positivity),←zg (by positivity) (by positivity)]
    refine zq ?_
    have:=w (R:=T+d/T) (by linarith)
    rw [add_div,mul_div_assoc _ d]
    linarith
  · have:=(Q (R:=T-d/T) (by linarith)).2
    calc _≤zb (4*n*(T-d/T))+zb (4*n*(d/T)):=by
          rw [←zg (mul_nonneg (by positivity) (by linarith)) (by positivity)]
          exact zq (by linarith)
      _≤_:=add_le_add_left this _
      _≤Y q k ψ+(∫⁻z in ze 0 T,zb (F q k ψ z))+zb (2*(c*za)/T)+zb (4*n*(d/T)):=add_le_add_left (add_le_add (add_le_add_right (lintegral_mono_set g2) _) (zq (w g3))) _
      _=_:=by
          rw [add_assoc,←zg (by positivity) (by positivity)]
          ring_nf
theorem kt {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0) {k:ℕ} (k0:0<k) (ψ:ℝ):Tendsto (fun T:ℝ=>2*(q.natDegree:ℝ)*T-1/2*∫z in ze 0 T,F q k ψ z) atTop (nhds (2⁻¹*Y q k ψ).toReal):=by
  obtain ⟨R0,r0,c,c0,h⟩:=ke n0 b c1 k0 ψ
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' (a:=fun R=>c/R) ?_ (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop R0] with T hT
  have T0:=r0.trans_le hT
  have k:=h T hT
  obtain ⟨u,v⟩:=z5.1 (ne_top_of_le_ne_top (by finiteness) k.1)
  have F0 z:0≤F q ‹_› ψ z:=by rw [F];positivity
  have M:Measurable (F q ‹_› ψ):=by
    have:=q.continuous.measurable
    have:=q.derivative.continuous.measurable
    unfold F
    fun_prop
  rw [yN,integral_eq_lintegral_of_nonneg_ae (.of_forall F0) M.aestronglyMeasurable]
  rw [←zA u,←zA v,←zg (by positivity) (by positivity),←zg (by positivity) (by positivity),←zg (by positivity) (by positivity),zL (by positivity),zL (by positivity)] at k
  have:=div_pos c0 T0
  rw [norm_norm,z2,abs_le]
  simp only [yO,yP]
  constructor<;>linarith
lemma yd (q:ℂ[X]) (k:ℕ) (ψ:ℝ):Y q k ψ=∫⁻θ in Icc 0 za,∫⁻h:ℝ,(q.natDegree-({x:ℝ|(zc (-(((ψ-k*θ:ℝ):ℂ)*Complex.I))*q.eval (zc ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im=0}.encard:ENNReal)):=by
  have e θ:((k*θ-ψ:ℝ):ℂ)*Complex.I=-(((ψ-k*θ:ℝ):ℂ)*Complex.I):=by push_cast;ring
  simp only [Y,nx]
  simp only [eval_mul,eval_C,e]
lemma i0 {T:ℝ} (T0:0<T):∫⁻z in ze (0:ℂ) T,zb ‖z‖⁻¹=zb (2*za*T):=by
  rw [←lintegral_indicator zp.measurableSet,←yQ]
  have e:∀p∈polarCoord.target,zb p.1•(ze (0:ℂ) T).indicator (fun z=>zb ‖z‖⁻¹) (yR.symm p)=(Iic T ×ˢ univ).indicator 1 p:=fun p h=>by
    have p1:0<p.1:=h.1
    by_cases a:p.1≤T
    · rw [indicator_of_mem (by simpa [abs_of_pos p1] using a),indicator_of_mem (show p∈Iic T ×ˢ univ from ⟨a,trivial⟩),yS,abs_of_pos p1,smul_eq_mul,←zo p1.le,mul_inv_cancel₀ p1.ne']
      simp
    · rw [indicator_of_notMem (by simpa [abs_of_pos p1] using a),indicator_of_notMem fun k=>a k.1,smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e,lintegral_indicator_one (measurableSet_Iic.prod .univ),Measure.restrict_apply (measurableSet_Iic.prod .univ),polarCoord_target,prod_inter_prod,univ_inter,Iic_inter_Ioi,Measure.volume_eq_prod,Measure.prod_prod,zI,Real.volume_Ioo,←zo (by linarith)]
  ring_nf
lemma iv (ξ:ℂ) {T:ℝ} (T0:0<T):∫⁻z in ze 0 T,zb ‖z-ξ‖⁻¹≤zb (2*za*T):=by
  set A:=ze (0:ℂ) T
  set B:=ze ξ T
  have a:MeasurableSet A:=zp.measurableSet
  have b:MeasurableSet B:=zp.measurableSet
  have v:volume (A\B)=volume (B\A):=measure_sdiff_symm a.nullMeasurableSet b.nullMeasurableSet (by simp [A,B]) (measure_inter_lt_top_of_left_ne_top (isCompact_closedBall _ _).measure_lt_top.ne).ne
  calc _=(∫⁻z in A∩B,zb ‖z-ξ‖⁻¹)+∫⁻z in A\B,zb ‖z-ξ‖⁻¹:=(lintegral_inter_add_sdiff _ A b).symm
    _≤(∫⁻z in B∩A,zb ‖z-ξ‖⁻¹)+∫⁻z in B\A,zb ‖z-ξ‖⁻¹:=by
      rw [inter_comm]
      gcongr 1
      refine (setLIntegral_mono' (g:=fun _=>zb T⁻¹) (a.diff b) fun z h=>?_).trans ?_
      · have:T<‖z-ξ‖:=by simpa [B,dist_eq_norm] using h.2
        gcongr
      · rw [setLIntegral_const,v,←setLIntegral_const]
        refine lintegral_mono_ae ((ae_restrict_iff' (b.diff a)).2 (((countable_singleton ξ).ae_notMem _).mono fun z k h=>?_))
        have:‖z-ξ‖≤T:=by simpa [B,dist_eq_norm] using h.1
        have:=norm_pos_iff.2 (sub_ne_zero.2 k)
        gcongr
    _=∫⁻z in B,zb ‖z-ξ‖⁻¹:=lintegral_inter_add_sdiff _ B a
    _=_:=by
      rw [←i0 T0,←lintegral_indicator b,←lintegral_indicator a,←lintegral_add_right_eq_self _ ξ]
      congr 1 with z
      simp [indicator,A,B]
lemma ld {q:ℂ[X]} {m:ℕ} {ξ:Fin m→ℂ} (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {z:ℂ} (hz:q.eval z≠0):q.derivative.eval z/q.eval z=∑j,1/(z-ξ j):=by
  rw [(IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hz,←h]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,yT]
theorem im' {q:ℂ[X]} (n0:q.natDegree≠0) {m:ℕ} (d:q.natDegree=m) {ξ:Fin m→ℂ} (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {k:ℕ} {ψ D K:ℝ} (t:Tendsto (fun T:ℝ=>2*(q.natDegree:ℝ)*T-1/2*∫z in ze 0 T,F q k ψ z) atTop (nhds D)) (H:∀T:ℝ,2≤T→1/2*∫z in ze 0 T,(F q k ψ z-‖q.derivative.eval z/q.eval z‖*(2/za))≤K):(zb za)⁻¹*∫⁻z:ℂ,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)≤zb (D+K)∧0≤D+K:=by
  have p0:=zw
  have A {T:ℝ} (hT:2≤T):∫⁻z in ze 0 T,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)≤zb (za*(2*(q.natDegree:ℝ)*T-1/2*(∫z in ze 0 T,F q k ψ z)+K))∧0≤2*(q.natDegree:ℝ)*T-1/2*(∫z in ze 0 T,F q k ψ z)+K:=by
    have T0:0<T:=by linarith
    have e:(∫⁻z in ze 0 T,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖))+(∫⁻z in ze 0 T,zb ‖q.derivative.eval z/q.eval z‖)≤zb (2*za*m*T):=by
      rw [←lintegral_add_left (by fun_prop)]
      calc _=∫⁻z in ze 0 T,∑j,zb ‖z-ξ j‖⁻¹:=by
            refine lintegral_congr_ae (ae_restrict_of_ae ((q.rootSet_finite ℂ).countable.ae_notMem _ |>.mono fun z k=>?_))
            have:q.eval z≠0:=fun o=>k (mem_rootSet.2 ⟨fun e=>n0 (by simp [e]),by simpa using o⟩)
            dsimp only
            rw [ld h this,←zg (sub_nonneg.2 (norm_sum_le _ _)) (norm_nonneg _),sub_add_cancel,zC fun _ _=>norm_nonneg _]
            simp
        _≤∑j:Fin m,zb (2*za*T):=by
            rw [lintegral_finsetSum _ fun j _=>by fun_prop]
            exact zs fun j _=>iv _ T0
        _=_:=by
            rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←z4,←zo (by simp)]
            ring_nf
    obtain ⟨u,v⟩:=z5.1 (ne_top_of_le_ne_top (by finiteness) e)
    have M:=q.continuous.measurable
    have M':=q.derivative.continuous.measurable
    have I:IntegrableOn (fun z=>‖q.derivative.eval z/q.eval z‖) (ze 0 T):=(lintegral_ofReal_ne_top_iff_integrable (M'.div M).norm.aestronglyMeasurable (.of_forall fun _=>norm_nonneg _)).1 v
    have J:IntegrableOn (F q k ψ) (ze 0 T):=I.mono' (by unfold F;fun_prop:Measurable (F q k ψ)).aestronglyMeasurable (.of_forall fun z=>by
      rw [F,Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ ?_ (by simp))
      exact (z3 _ _ 1 fun _ _=>Real.abs_sin_le_one _).trans (by simp))
    have b:=H T hT
    rw [integral_sub J (I.mul_const _),integral_mul_const] at b
    rw [←ofReal_integral_eq_lintegral_ofReal I (.of_forall fun _=>norm_nonneg _),←zA u,←zg (by positivity) (integral_nonneg fun _=>norm_nonneg _),zL (by positivity)] at e
    rw [←zA u]
    set X:=∫z in ze 0 T,F q k ψ z
    set W:=∫z in ze 0 T,‖q.derivative.eval z/q.eval z‖
    have k:(∫⁻z in ze 0 T,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)).toReal≤za*(2*(q.natDegree:ℝ)*T-1/2*X+K):=by
      have:za*(1/2*(X-W*(2/za)))=za*X/2-W:=by field_simp
      have:=mul_le_mul_of_nonneg_left b p0.le
      rw [d]
      linarith
    exact ⟨zq k,nonneg_of_mul_nonneg_right (yU.trans k) p0⟩
  have t:=t.add_const K
  refine ⟨?_,ge_of_tendsto t ((eventually_ge_atTop 2).mono fun T h=>(A h).2)⟩
  rw [yV (by simpa) (by simp),←zo p0.le]
  exact le_of_tendsto_of_tendsto ((aecover_closedBall (x:=0) tendsto_id).lintegral_tendsto_of_countably_generated (by fun_prop)) ((yW.tendsto _).comp (t.const_mul za)) ((eventually_ge_atTop 2).mono fun T h=>(A h).1)
end
end A
open A Polynomial
open scoped ENNReal
theorem h1_proof :
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  let S := fun (k : ℕ) (v : ℝ) => (∑ j ∈ Finset.range k, |Real.sin ((v+(j:ℝ)*Real.pi)/(k:ℝ))|)/(k:ℝ)
  let B := fun (q : ℂ[X]) (k : ℕ) (ψ T : ℝ) => (1/2:ℝ) * (∫ z in Metric.closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖ * (S k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg)-2/Real.pi))
  ∀ (m k : ℕ), 2 ≤ m → 0 < k → ∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
      ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots → (∀ i, ‖ξ i‖ ≤ 1) → ∀ ψ : ℝ,
        ∀ K : ℝ, (∀ T : ℝ, 2 ≤ T → B q k ψ T ≤ K) →
        E m ξ ≤ ENNReal.ofReal ((D m q k ψ).toReal + K) ∧ 0 ≤ (D m q k ψ).toReal + K :=
  fun m k hm hk q hq d hc ξ h _ ψ K H=>by
  subst d
  have t:=kt (by omega) hq hc hk ψ
  rw [yd] at t
  exact im' (by omega) rfl h t fun T hT=>by simpa only [F,mul_sub] using H T hT
end GolfBP1Wrap

namespace BundlePart2
noncomputable section
section
open Finset
namespace EHP.Certificates
def samplingPiLower : ℚ := 31415926/10000000
def samplingPiUpper : ℚ := 31415927/10000000
def samplingAngleUpper (k : ℕ) : ℚ := samplingPiUpper/(2*(k:ℚ))
def samplingSinLower (k : ℕ) : ℚ :=
  samplingPiLower/(2*(k:ℚ))-(samplingAngleUpper k)^3/6
def samplingCosLower (k : ℕ) : ℚ := 1-(samplingAngleUpper k)^2/2
namespace DerivativeDescentStep
end DerivativeDescentStep
end EHP.Certificates
end
section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem inverse_norm_integrable_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar volume]
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul]
  apply IntegrableOn.congr_fun (f := fun _ : ℝ => (1 : ℝ))
    (integrable_const 1) _ measurableSet_Ioo
  intro r hr
  exact (mul_inv_cancel₀ hr.1.ne').symm
theorem integral_inverse_norm_ball (R : ℝ) (hR : 0 ≤ R) :
    (∫ z in ball (0 : ℂ) R, ‖z‖⁻¹) = 2*Real.pi*R := by
  let f : ℝ → ℝ := (Iio R).indicator (fun r => r⁻¹)
  have he : (fun z : ℂ => f ‖z‖) = (ball (0 : ℂ) R).indicator (fun z => ‖z‖⁻¹) := by
    funext z
    simp [f,Set.indicator,mem_ball_zero_iff]
  have hi := integral_fun_norm_addHaar (E := ℂ) volume f
  rw [he,integral_indicator measurableSet_ball] at hi
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul] at hi
  have hf : (∫ r in Ioi (0 : ℝ), r*f r) = R := by
    have heq : (fun r : ℝ => r*f r) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (Iio R).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      by_cases hrr : r   <   R
      · simp only [f,Set.indicator_of_mem (show r ∈ Iio R from hrr),mul_inv_cancel₀ (Set.mem_Ioi.mp hr).ne']
      · simp only [f,Set.indicator_of_notMem (show r ∉ Iio R from hrr),mul_zero]
    rw [integral_congr_ae heq,integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    rw [show Iio R ∩ Ioi (0 : ℝ)=Ioo 0 R by ext r; simp; tauto]
    simp [hR]
  rw [hf] at hi
  simpa [Measure.real,Complex.volume_ball,NNReal.coe_real_pi,ENNReal.toReal_ofReal Real.pi_pos.le,
    nsmul_eq_mul,mul_assoc] using hi
theorem lintegral_inverse_norm_ball (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal ‖z‖⁻¹) = ENNReal.ofReal (2*Real.pi*R) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (inverse_norm_integrable_ball R)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg z))),
    integral_inverse_norm_ball R hR]
theorem inverse_distance_superlevel (a : ℂ) (t : ℝ) (ht : 0   <   t) :
    {z : ℂ | t   <   ‖z-a‖⁻¹} = ball a t⁻¹ \ {a} := by
  ext z
  by_cases hz : z=a
  · simp [hz,ht.le]
  have hn : 0   <   ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  simp only [Set.mem_setOf_eq,Set.mem_sdiff,Set.mem_singleton_iff,mem_ball,dist_eq_norm,
    hz,not_false_eq_true,and_true]
  rw [inv_eq_one_div,lt_div_iff₀ hn,inv_eq_one_div,lt_div_iff₀ ht]
  constructor <;> intro h <;> nlinarith
theorem inverse_distance_superlevel_measure (a : ℂ) (t : ℝ) (ht : 0   <   t)
    (S : Set ℂ) :
    (volume.restrict S) {z : ℂ | t   <   ‖z-a‖⁻¹} = volume (ball a t⁻¹ ∩ S) := by
  rw [inverse_distance_superlevel a t ht,
    Measure.restrict_apply (measurableSet_ball.diff (measurableSet_singleton a))]
  rw [show (ball a t⁻¹ \ {a}) ∩ S=(ball a t⁻¹ ∩ S) \ {a} by ext z; simp; tauto]
  exact measure_sdiff_null' (measure_mono_null Set.inter_subset_right (measure_singleton a))
theorem inverse_distance_rearrangement (a : ℂ) (R : ℝ) (hR : 0   <   R)
    (S : Set ℂ) (hS : MeasurableSet S) (hvol : volume S ≤ volume (ball (0 : ℂ) R)) :
    (∫⁻ z in S, ENNReal.ofReal ‖z-a‖⁻¹) ≤ ENNReal.ofReal (2*Real.pi*R) := by
  rw [← lintegral_inverse_norm_ball R hR.le]
  have hm (a : ℂ) : Measurable (fun z : ℂ => ‖z-a‖⁻¹) := by fun_prop
  rw [lintegral_eq_lintegral_meas_lt (volume.restrict S)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a)))) (hm a).aemeasurable,
    lintegral_eq_lintegral_meas_lt (volume.restrict (ball (0 : ℂ) R))
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg z)))
    (show Measurable (fun z : ℂ => ‖z‖⁻¹) by fun_prop).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [inverse_distance_superlevel_measure a t ht]
  have he := inverse_distance_superlevel_measure 0 t ht (ball (0 : ℂ) R)
  simp only [sub_zero] at he
  rw [he]
  by_cases htr : t⁻¹ ≤ R
  · rw [Set.inter_eq_left.mpr (ball_subset_ball htr)]
    calc
      _ ≤ volume (ball a t⁻¹) := measure_mono Set.inter_subset_left
      _ = volume (ball (0 : ℂ) t⁻¹) := by simp
  · have hrt : R ≤ t⁻¹ := (lt_of_not_ge htr).le
    rw [Set.inter_eq_right.mpr (ball_subset_ball hrt)]
    exact (measure_mono Set.inter_subset_right).trans hvol
end EHP
end
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem exists_root_enumeration (P : ℂ[X]) :
    ∃ ξ : Fin P.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hl : L.length = P.natDegree := by
    simp only [L, Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let ξ : Fin P.natDegree → ℂ := fun i => L.get (Fin.cast hl.symm i)
  refine ⟨ξ, ?_⟩
  have he : List.ofFn ξ = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [ξ, List.get_eq_getElem]
  rw [he]
  exact Multiset.coe_toList _
theorem root_enumeration_logarithmic_derivative (P : ℂ[X]) {m : ℕ}
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots)
    (z : ℂ) (hz : P.eval z ≠ 0) :
    P.derivative.eval z / P.eval z = ∑ j, 1 / (z - ξ j) := by
  rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz, ← hξ]
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn,
    Function.comp_apply]
theorem root_enumeration_directional_logarithmic_derivative (P : ℂ[X]) {m : ℕ}
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots)
    (u z : ℂ) (hz : P.eval z ≠ 0) :
    u * P.derivative.eval z / P.eval z = ∑ j, u / (z - ξ j) := by
  rw [mul_div_assoc, root_enumeration_logarithmic_derivative P ξ hξ z hz,
    Finset.mul_sum]
  simp only [mul_one_div]
end EHP
end
section
open Polynomial MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem lintegral_logDerivative_disk_le (p : ℂ[X]) (hp : p≠0)
    (b : ℂ) (R : ℝ) (hR : 0   <   R) :
    (∫⁻ z in closedBall b R, ENNReal.ofReal ‖p.derivative.eval z/p.eval z‖) ≤ 
      ENNReal.ofReal (2*Real.pi*(p.natDegree : ℝ)*R) := by
  classical
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration p
  have hz : ∀ᵐ z : ℂ, p.eval z≠0 :=
    compl_mem_ae_iff.mpr ((Polynomial.finite_setOfPred_isRoot hp).measure_zero volume)
  calc
    _ ≤ ∫⁻ z in closedBall b R, ∑ j : Fin p.natDegree, ENNReal.ofReal ‖z-ξ j‖⁻¹ := by
      apply lintegral_mono_ae
      filter_upwards [hz.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
      rw [root_enumeration_logarithmic_derivative p ξ hξ z hz,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => inv_nonneg.mpr (norm_nonneg (z-ξ j)))]
      apply ENNReal.ofReal_le_ofReal
      simpa only [norm_div,norm_one,one_div,norm_inv] using norm_sum_le (Finset.univ : Finset (Fin p.natDegree))
        (fun j => 1/(z-ξ j))
    _ = ∑ j : Fin p.natDegree, ∫⁻ z in closedBall b R, ENNReal.ofReal ‖z-ξ j‖⁻¹ := by
      rw [lintegral_finsetSum _ (fun j _ => by fun_prop)]
    _ ≤ ∑ _j : Fin p.natDegree, ENNReal.ofReal (2*Real.pi*R) := by
      apply Finset.sum_le_sum
      intro j hj
      apply inverse_distance_rearrangement (ξ j) R hR _ measurableSet_closedBall
      simp
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ p.natDegree)]
      congr 1
      ring
theorem integrable_logDerivative_norm_disk (p : ℂ[X]) (hp : p≠0)
    (b : ℂ) (R : ℝ) (hR : 0   <   R) :
    IntegrableOn (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖) (closedBall b R) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖)
      (volume.restrict (closedBall b R)) from (by fun_prop : Measurable
        (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖)).aestronglyMeasurable)
    (Eventually.of_forall (fun z => norm_nonneg _))).mp
  exact ne_of_lt ((lintegral_logDerivative_disk_le p hp b R hR).trans_lt ENNReal.ofReal_lt_top)
end EHP
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
def rootTriangleDefect {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℝ :=
  (∑ j, ‖1 / (z - ξ j)‖) - ‖∑ j, 1 / (z - ξ j)‖
theorem rootTriangleDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) :
    0 ≤ rootTriangleDefect ξ z := by
  exact sub_nonneg.mpr (norm_sum_le _ _)
theorem measurable_rootTriangleDefect {m : ℕ} (ξ : Fin m → ℂ) :
    Measurable (rootTriangleDefect ξ) := by
  unfold rootTriangleDefect
  fun_prop
end EHP
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ j, w j * ‖1 / (z - ξ j)‖) -
    ‖∑ j, w j • (1 / (z - ξ j))‖
theorem weightedRootDefect_one {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) :
    weightedRootDefect ξ (fun _ => 1) z = rootTriangleDefect ξ z := by
  simp [weightedRootDefect, rootTriangleDefect]
def weightedRootEnergy {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ *
    ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z)
end EHP
end
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal
namespace EHP
theorem integrable_inverse_distance_closedBall (a b : ℂ) (R : ℝ) (hR : 0  <  R) :
    IntegrableOn (fun z : ℂ => ‖z-a‖⁻¹) (closedBall b R) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable (fun z : ℂ => ‖z-a‖⁻¹)
      (volume.restrict (closedBall b R)) from (by fun_prop :
        Measurable (fun z : ℂ => ‖z-a‖⁻¹)).aestronglyMeasurable)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a))))).mp
  exact ne_of_lt ((inverse_distance_rearrangement a R hR _ measurableSet_closedBall
    (by simp)).trans_lt ENNReal.ofReal_lt_top)
theorem integral_inverse_distance_closedBall_le (a b : ℂ) (R : ℝ) (hR : 0  <  R) :
    (∫ z in closedBall b R, ‖z-a‖⁻¹) ≤ 2*Real.pi*R := by
  have h := inverse_distance_rearrangement a R hR (closedBall b R)
    measurableSet_closedBall (by simp)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_inverse_distance_closedBall a b R hR)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a))))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
theorem rootTriangleDefect_integrable_disk {m : ℕ} (ξ : Fin m → ℂ)
    (b : ℂ) (R : ℝ) (hR : 0  <  R) :
    IntegrableOn (rootTriangleDefect ξ) (closedBall b R) := by
  have hsum : IntegrableOn (fun z : ℂ => ∑ j, ‖z-ξ j‖⁻¹) (closedBall b R) :=
    integrable_finset_sum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) b R hR)
  apply hsum.mono' (measurable_rootTriangleDefect ξ).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (rootTriangleDefect_nonneg ξ z)]
  dsimp only [rootTriangleDefect]
  simp only [norm_div,norm_one,one_div,norm_inv]
  simpa only [one_div] using sub_le_self (∑ j, ‖z-ξ j‖⁻¹)
    (norm_nonneg (∑ j, (1:ℂ)/(z-ξ j)))
theorem root_energy_disk_bound (p : ℂ[X]) (hp : p≠0)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (T : ℝ) (hT : 0  <  T) :
    (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤ 
      2*(p.natDegree:ℝ)*T-
        (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖)/Real.pi := by
  classical
  have hsum : IntegrableOn (fun z : ℂ => ∑ j, ‖z-ξ j‖⁻¹) (closedBall 0 T) :=
    integrable_finset_sum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) 0 T hT)
  have hV := integrable_logDerivative_norm_disk p hp 0 T hT
  have hae : ∀ᵐ z : ℂ, p.eval z≠0 :=
    compl_mem_ae_iff.mpr ((Polynomial.finite_setOfPred_isRoot hp).measure_zero volume)
  have he : (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)=
      (∫ z in closedBall (0:ℂ) T, ∑ j, ‖z-ξ j‖⁻¹)-
        (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖) := by
    rw [← integral_sub hsum hV]
    apply integral_congr_ae
    filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    rw [root_enumeration_logarithmic_derivative p ξ hξ z hz]
    simp only [rootTriangleDefect,norm_div,norm_one,one_div,norm_inv]
  have hs : (∫ z in closedBall (0:ℂ) T, ∑ j, ‖z-ξ j‖⁻¹) ≤ 
      2*Real.pi*(p.natDegree:ℝ)*T := by
    rw [integral_finset_sum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) 0 T hT)]
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => integral_inverse_distance_closedBall_le (ξ j) 0 T hT)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_comm,mul_left_comm,mul_assoc] using hh
  rw [he,sub_div]
  have hh := (div_le_div_of_nonneg_right hs Real.pi_pos.le)
  have heq : (2*Real.pi*(p.natDegree:ℝ)*T)/Real.pi=2*(p.natDegree:ℝ)*T := by
    field_simp
  rw [heq] at hh
  exact sub_le_sub_right hh _
end EHP
end
section
open Real Finset Set
namespace EHP
def sampledSine (k : ℕ) (v : ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))|)/(k : ℝ)
theorem continuous_sampledSine (k : ℕ) : Continuous (sampledSine k) := by
  unfold sampledSine
  fun_prop
theorem sampledSine_nonneg (k : ℕ) (v : ℝ) : 0 ≤ sampledSine k v := by
  unfold sampledSine
  positivity
theorem sampledSine_periodic (k : ℕ) (hk : 0   <   k) :
    Function.Periodic (sampledSine k) Real.pi := by
  intro v
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  let f (j : ℕ) : ℝ := |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))|
  have hshift (j : ℕ) :
      |Real.sin ((v+Real.pi+(j : ℝ)*Real.pi)/(k : ℝ))| = f (j+1) := by
    dsimp [f]
    push_cast
    congr 2
    ring
  have hf : f k = f 0 := by
    dsimp [f]
    rw [show (v+(k : ℝ)*Real.pi)/(k : ℝ) = v/(k : ℝ)+Real.pi by field_simp,
      Real.sin_add_pi, abs_neg]
    simp
  have hs₁ := Finset.sum_range_succ f k
  have hs₂ := Finset.sum_range_succ' f k
  rw [hf] at hs₁
  unfold sampledSine
  simp_rw [hshift]
  change (∑ j ∈ Finset.range k, f (j+1))/(k : ℝ) =
    (∑ j ∈ Finset.range k, f j)/(k : ℝ)
  congr 1
  linarith
theorem sampledSine_formula (k : ℕ) (hk : 0   <   k) (v : ℝ)
    (hv : v ∈ Icc (0 : ℝ) Real.pi) :
    sampledSine k v = Real.cos ((v-Real.pi/2)/(k : ℝ)) /
      ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsin : 0   <   Real.sin (Real.pi/(2*(k : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · apply (div_lt_iff₀ (by positivity : 0   <   2*(k : ℝ))).mpr
      nlinarith [Real.pi_pos]
  have habs (j : ℕ) (hj : j ∈ Finset.range k) :
      |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))| =
        Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ)) := by
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · apply div_nonneg _ hkR.le
      have hv0 := hv.1
      positivity
    · apply (div_le_iff₀ hkR).mpr
      have hjR : (j : ℝ)+1 ≤ k := by exact_mod_cast (Finset.mem_range.mp hj)
      nlinarith [hv.2, Real.pi_pos]
  have hs := Real.sin_mul_sum_sin k (Real.pi/(k : ℝ)) (v/(k : ℝ))
  have harg (j : ℕ) : Real.pi/(k : ℝ)*(j : ℝ)+v/(k : ℝ) =
      (v+(j : ℝ)*Real.pi)/(k : ℝ) := by ring
  have harg₁ : (k : ℝ)*(Real.pi/(k : ℝ))/2 = Real.pi/2 := by field_simp
  have harg₂ : ((k : ℝ)-1)*(Real.pi/(k : ℝ))/2+v/(k : ℝ) =
      Real.pi/2+(v-Real.pi/2)/(k : ℝ) := by field_simp; ring
  simp_rw [harg] at hs
  rw [harg₁, harg₂, Real.sin_pi_div_two, one_mul] at hs
  simp only [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
    one_mul, zero_mul, add_zero] at hs
  rw [show (Real.pi/(k : ℝ))/2 = Real.pi/(2*(k : ℝ)) by ring] at hs
  unfold sampledSine
  rw [Finset.sum_congr rfl habs]
  apply (eq_div_iff (mul_ne_zero hkR.ne' hsin.ne')).mpr
  rw [← mul_assoc, div_mul_cancel₀ _ hkR.ne']
  simpa only [mul_comm] using hs
theorem sampledSine_denominator_pos (k : ℕ) (hk : 0   <   k) :
    0   <   (k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))) := by
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply mul_pos hkR
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0   <   2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
theorem sampledSine_bounds (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    Real.cos (Real.pi/(2*(k : ℝ)))/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) ≤ 
      sampledSine k v ∧
    sampledSine k v ≤ 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  obtain ⟨u,hu,he⟩ := (sampledSine_periodic k hk).exists_mem_Ico₀ Real.pi_pos v
  rw [he, sampledSine_formula k hk u ⟨hu.1,hu.2.le⟩]
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : |(u-Real.pi/2)/(k : ℝ)| ≤ Real.pi/(2*(k : ℝ)) := by
    rw [abs_div, abs_of_pos hkR, show Real.pi/(2*(k : ℝ)) = (Real.pi/2)/(k : ℝ) by ring]
    apply (div_le_div_iff_of_pos_right hkR).mpr
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2]
  have hδ : Real.pi/(2*(k : ℝ)) ≤ Real.pi := by
    apply (div_le_iff₀ (by positivity : 0   <   2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ((u-Real.pi/2)/(k : ℝ))) hδ ha
  rw [Real.cos_abs] at hc
  exact ⟨div_le_div_of_nonneg_right hc (sampledSine_denominator_pos k hk).le,
    div_le_div_of_nonneg_right (Real.cos_le_one _) (sampledSine_denominator_pos k hk).le⟩
end EHP
end
section
open Real Set MeasureTheory
open scoped Real BigOperators
namespace EHP
theorem sampled_fourier_denominator_ne (k : ℕ) (hk : 0   <   k) (q : ℤ) :
    (1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2 ≠ 0 := by
  by_cases hq : q = 0
  · simp [hq]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ (q : ℝ)^2 := by
    have hq' : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq' with hq' | hq'
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast hq'
      nlinarith
    · have : (1 : ℝ) ≤ q := by exact_mod_cast hq'
      nlinarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  have hprod : (1 : ℝ) ≤ (k : ℝ)^2*(q : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (q : ℝ))]
  nlinarith
def sampledSineCircle (k : ℕ) (hk : 0   <   k) : C(AddCircle Real.pi, ℂ) where
  toFun := ((sampledSine_periodic k hk).comp Complex.ofReal).lift
  continuous_toFun := continuous_coinduced_dom.mpr
    (Complex.continuous_ofReal.comp (continuous_sampledSine k))
@[simp] theorem sampledSineCircle_coe (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    sampledSineCircle k hk (v : AddCircle Real.pi) = (sampledSine k v : ℂ) := by
  rfl
theorem sampled_fourier_integral (k : ℕ) (hk : 0   <   k) (q : ℤ) :
    (∫ v in (0 : ℝ)..Real.pi,
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*(sampledSine k v : ℂ)) =
      2/(1-4*(k : ℂ)^2*(q : ℂ)^2) := by
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdenC : (1 : ℂ)-4*(k : ℂ)^2*(q : ℂ)^2 ≠ 0 := by
    exact_mod_cast sampled_fourier_denominator_ne k hk q
  have hsR : Real.sin (Real.pi/(2*(k : ℝ))) ≠ 0 := by
    intro hz
    have hpos := sampledSine_denominator_pos k hk
    rw [hz,mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hsC : Complex.sin ((Real.pi : ℂ)/(2*(k : ℂ))) ≠ 0 := by
    have hcast : (Real.sin (Real.pi/(2*(k : ℝ))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsR
    simpa only [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using hcast
  let D : ℂ := (k : ℂ)*Complex.sin ((Real.pi : ℂ)/(2*(k : ℂ)))
  have hD : D ≠ 0 := mul_ne_zero hkC hsC
  let A (z : ℂ) := (z-(Real.pi : ℂ)/2)/(k : ℂ)
  let H (z : ℂ) := ((k : ℂ)*Complex.sin (A z)-
      2*Complex.I*(k : ℂ)^2*(q : ℂ)*Complex.cos (A z))*
    Complex.exp (-2*Complex.I*(q : ℂ)*z)/(D*(1-4*(k : ℂ)^2*(q : ℂ)^2))
  let g (v : ℝ) := Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*Complex.cos (A v)/D
  have hd (z : ℂ) : HasDerivAt H
      (Complex.exp (-2*Complex.I*(q : ℂ)*z)*Complex.cos (A z)/D) z := by
    have hA : HasDerivAt A (1/(k : ℂ)) z :=
      ((hasDerivAt_id z).sub_const ((Real.pi : ℂ)/2)).div_const (k : ℂ)
    have hs := (Complex.hasDerivAt_sin (A z)).comp z hA
    have hc := (Complex.hasDerivAt_cos (A z)).comp z hA
    have he := (Complex.hasDerivAt_exp (-2*Complex.I*(q : ℂ)*z)).comp z
      ((hasDerivAt_id z).const_mul (-2*Complex.I*(q : ℂ)))
    have h := (((hs.const_mul (k : ℂ)).sub
      (hc.const_mul (2*Complex.I*(k : ℂ)^2*(q : ℂ)))).mul he).div_const
      (D*(1-4*(k : ℂ)^2*(q : ℂ)^2))
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    all_goals try rfl
    dsimp only [Function.comp_apply, Pi.sub_apply]
    apply (div_eq_div_iff hD (mul_ne_zero hD hdenC)).mpr
    field_simp [hkC]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hi : IntervalIntegrable g volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    dsimp [g,A]
    fun_prop
  have hreplace : (∫ v in (0 : ℝ)..Real.pi,
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*(sampledSine k v : ℂ)) =
      ∫ v in (0 : ℝ)..Real.pi, g v := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [sampledSine_formula k hk v (by simpa only [uIcc_of_le Real.pi_pos.le] using hv)]
    dsimp [g,A,D]
    push_cast
    ring
  rw [hreplace, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => (hd (v : ℂ)).comp_ofReal) hi]
  have he : Complex.exp (-2*Complex.I*(q : ℂ)*(Real.pi : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (-q) using 1
    push_cast
    congr 1
    ring
  dsimp [H,A]
  rw [he]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [show ((Real.pi : ℂ)-(Real.pi : ℂ)/2)/(k : ℂ) =
      (Real.pi : ℂ)/(2*(k : ℂ)) by ring,
    show ((0 : ℂ)-(Real.pi : ℂ)/2)/(k : ℂ) =
      -((Real.pi : ℂ)/(2*(k : ℂ))) by ring,
    Complex.sin_neg, Complex.cos_neg]
  dsimp [D]
  rw [← sub_div]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hkC hsC) hdenC) hdenC).mpr
  ring
end EHP
end
section
open scoped BigOperators
namespace EHP
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)
theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩
def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y| ≤ 1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)| ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ) ≠ x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)
theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))
end EHP
end
section
open Real Set MeasureTheory Filter
open scoped Real BigOperators
namespace EHP
local instance : Fact (0  <  Real.pi) := ⟨Real.pi_pos⟩
theorem sampledSineCircle_fourierCoeff (k : ℕ) (hk : 0   <   k) (q : ℤ) :
    fourierCoeff (sampledSineCircle k hk) q =
      ((2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  have hfourier (v : ℝ) : @fourier Real.pi (-q) (v : AddCircle Real.pi) =
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  simp_rw [hfourier, sampledSineCircle_coe, smul_eq_mul]
  rw [sampled_fourier_integral k hk q]
  push_cast
  rw [Complex.real_smul]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
theorem sampled_fourier_coefficient_norm_bound (k : ℕ) (hk : 0   <   k)
    (q : ℤ) (hq : q ≠ 0) :
    ‖fourierCoeff (sampledSineCircle k hk) q‖ ≤ 
      (2/Real.pi)*(1/(q : ℝ)^2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ (q : ℝ)^2 := by
    have hq' : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq' with hq' | hq'
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast hq'
      nlinarith
    · have : (1 : ℝ) ≤ q := by exact_mod_cast hq'
      nlinarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  have hprod : (q : ℝ)^2 ≤ (k : ℝ)^2*(q : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (q : ℝ))]
  have hneg : (1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2   <   0 := by nlinarith
  rw [sampledSineCircle_fourierCoeff, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_neg hneg]
  rw [abs_of_pos (by norm_num : (0 : ℝ)   <   2)]
  rw [show -((1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2)=4*(k : ℝ)^2*(q : ℝ)^2-1 by ring]
  calc
    _ = (2/Real.pi)*(1/(4*(k : ℝ)^2*(q : ℝ)^2-1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
theorem summable_sampled_fourier_coefficients (k : ℕ) (hk : 0   <   k) :
    Summable (fourierCoeff (sampledSineCircle k hk)) := by
  have hs := (Real.summable_one_div_int_pow.mpr (by norm_num : 1   <   (2 : ℕ))).mul_left
    (2/Real.pi)
  apply hs.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with q hq
  exact sampled_fourier_coefficient_norm_bound k hk q hq
theorem sampledSine_complex_fourier_series (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    HasSum (fun q : ℤ =>
      (((2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)) : ℝ) : ℂ)*
        Complex.exp (2*Complex.I*(q : ℂ)*(v : ℂ))))
      (sampledSine k v : ℂ) := by
  have h := has_pointwise_sum_fourier_series_of_summable
    (summable_sampled_fourier_coefficients k hk) (v : AddCircle Real.pi)
  rw [sampledSineCircle_coe] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  funext q
  rw [sampledSineCircle_fourierCoeff, smul_eq_mul, fourier_coe_apply]
  congr 2
  field_simp
theorem sampledSine_real_fourier_series (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    HasSum (fun q : ℤ =>
      (2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)))*Real.cos (2*(q : ℝ)*v))
      (sampledSine k v) := by
  have h := Complex.hasSum_re (sampledSine_complex_fourier_series k hk v)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  funext q
  rw [Complex.re_ofReal_mul, Complex.exp_re]
  norm_num [Complex.mul_re, Complex.mul_im]
theorem sampledSine_cosine_series (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    HasSum (fun q : ℕ =>
      (4/(Real.pi*(4*(k : ℝ)^2*((q : ℝ)+1)^2-1)))*
        Real.cos (2*((q : ℝ)+1)*v))
      (2/Real.pi-sampledSine k v) := by
  have h := (sampledSine_real_fourier_series k hk v).nat_add_neg
  have hs := (hasSum_nat_add_iff' 1).mpr h
  have hn := hs.neg
  convert hn using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  · funext q
    push_cast
    rw [show 2*(-((q : ℝ)+1))*v = -(2*((q : ℝ)+1)*v) by ring, Real.cos_neg]
    simp only [neg_sq]
    rw [show (1 : ℝ)-4*(k : ℝ)^2*((q : ℝ)+1)^2 =
      -(4*(k : ℝ)^2*((q : ℝ)+1)^2-1) by ring, mul_neg, div_neg]
    ring
  · norm_num
theorem sampledSine_cosine_coefficient_sum (k : ℕ) (hk : 0   <   k) :
    HasSum (fun q : ℕ => 4/(Real.pi*(4*(k : ℝ)^2*((q : ℝ)+1)^2-1)))
      (2/Real.pi-Real.cos (Real.pi/(2*(k : ℝ)))/
        ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))) := by
  have h := sampledSine_cosine_series k hk 0
  rw [sampledSine_formula k hk 0 ⟨le_rfl,Real.pi_pos.le⟩] at h
  rw [show ((0 : ℝ)-Real.pi/2)/(k : ℝ)=-(Real.pi/(2*(k : ℝ))) by ring,
    Real.cos_neg] at h
  simpa only [mul_zero,Real.cos_zero,mul_one] using h
end EHP
end
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem sampledSine_upper_error_nonneg (k : ℕ) (hk : 0   <   k) :
    0 ≤ 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))-2/Real.pi := by
  have hd := sampledSine_denominator_pos k hk
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hsin := Real.sin_le (by positivity : 0 ≤ Real.pi/(2*(k : ℝ)))
  have he : (k : ℝ)*(Real.pi/(2*(k : ℝ)))=Real.pi/2 := by field_simp
  have hD : (k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))) ≤ Real.pi/2 := by
    calc
      _ ≤ (k : ℝ)*(Real.pi/(2*(k : ℝ))) := mul_le_mul_of_nonneg_left hsin hkR.le
      _ = _ := he
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ Real.pi_pos hd).mpr
  linarith
theorem sampled_interior_integrable (p : ℂ[X]) (hp : p≠0) (k : ℕ) (hk : 0   <   k)
    (ψ R : ℝ) (hR : 0   <   R) :
    IntegrableOn (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
      (sampledSine k (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)-
        2/Real.pi)) (closedBall 0 R) := by
  have hm : Measurable (fun z : ℂ => sampledSine k
      (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)) :=
    (continuous_sampledSine k).measurable.comp (by fun_prop)
  let C := 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))+2/Real.pi
  apply ((integrable_logDerivative_norm_disk p hp 0 R hR).mul_const C).mono'
    ((show Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖) by fun_prop).mul
      (hm.sub measurable_const)).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ |sampledSine k (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)|+
        |2/Real.pi| := abs_sub _ _
    _ ≤ C := by
      rw [abs_of_nonneg (sampledSine_nonneg _ _),abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2/Real.pi)]
      dsimp only [C]
      linarith [(sampledSine_bounds k hk (ψ-(p.eval z).arg+
        (k : ℝ)*(p.derivative.eval z/p.eval z).arg)).2]
end EHP
end
section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
def rootProduct {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  ∏ j, (1-ξ j*t)
def rootResolvent {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  (∑ j, (1-ξ j*t)⁻¹)/(m : ℂ)
theorem inverse_disk_nonzero (v : ℂ) (r : ℝ) (hr1 : r   <   1) (hv : ‖v‖ ≤ r) :
    1-v≠0 := by
  intro h
  have he : v=1 := (sub_eq_zero.mp h).symm
  rw [he,norm_one] at hv
  linarith
theorem inverse_disk_realpart_bound (v : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r   <   1) (hv : ‖v‖ ≤ r) :
    1/(1+r) ≤ ((1-v)⁻¹).re := by
  have hne := inverse_disk_nonzero v r hr1 hv
  have hd : 0   <   Complex.normSq (1-v) := Complex.normSq_pos.mpr hne
  have hs : Complex.normSq v ≤ r^2 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg v]
  have hre : -r ≤ v.re := by
    have hh := (abs_le.mp ((Complex.abs_re_le_norm v).trans hv)).1
    exact hh
  have hprod : 0 ≤ (1-r)*(v.re+r) := mul_nonneg (by linarith) (by linarith)
  have he : Complex.normSq (1-v)=1-2*v.re+Complex.normSq v := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  rw [Complex.inv_re]
  change 1/(1+r) ≤ (1-v).re/Complex.normSq (1-v)
  apply (div_le_div_iff₀ (by positivity : 0   <   1+r) hd).mpr
  rw [he,Complex.sub_re,Complex.one_re]
  nlinarith
theorem inverse_disk_norm_bound (v : ℂ) (r : ℝ)
    (hr1 : r   <   1) (hv : ‖v‖ ≤ r) :
    ‖(1-v)⁻¹‖ ≤ 1/(1-r) := by
  have hnorm : 1-r ≤ ‖1-v‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) v
    rw [norm_one] at hh
    linarith
  rw [norm_inv,one_div]
  exact inv_anti₀ (by linarith : 0   <   1-r) hnorm
theorem rootProduct_bounds {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r   <   1) (ht : ‖t‖ ≤ r) :
    (1-r)^m ≤ ‖rootProduct ξ t‖ ∧ ‖rootProduct ξ t‖ ≤ (1+r)^m := by
  have hv (j : Fin m) : ‖ξ j*t‖ ≤ r := by
    rw [norm_mul]
    nlinarith [hξ j,norm_nonneg (ξ j),norm_nonneg t]
  have hlow (j : Fin m) : 1-r ≤ ‖1-ξ j*t‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) (ξ j*t)
    rw [norm_one] at hh
    linarith [hv j]
  have hupp (j : Fin m) : ‖1-ξ j*t‖ ≤ 1+r := by
    have hh := norm_sub_le (1 : ℂ) (ξ j*t)
    rw [norm_one] at hh
    linarith [hv j]
  unfold rootProduct
  rw [norm_prod]
  constructor
  · have he := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => 1-r)
      (g := fun j => ‖1-ξ j*t‖) (fun _ _ => by linarith : ∀ j ∈ Finset.univ, 0 ≤ (fun _ : Fin m => 1-r) j)
      (fun j _ => hlow j)
    simpa using he
  · have he := Finset.prod_le_prod (s := Finset.univ) (f := fun j : Fin m => ‖1-ξ j*t‖)
      (g := fun _ => 1+r) (fun j _ => norm_nonneg _) (fun j _ => hupp j)
    simpa using he
theorem rootResolvent_realpart_bound {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r   <   1) (ht : ‖t‖ ≤ r) :
    1/(1+r) ≤ (rootResolvent ξ t).re := by
  have hmR : (0 : ℝ)   <   m := by exact_mod_cast hm
  have hv (j : Fin m) : ‖ξ j*t‖ ≤ r := by
    rw [norm_mul]
    nlinarith [hξ j,norm_nonneg (ξ j),norm_nonneg t]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => inverse_disk_realpart_bound (ξ j*t) r hr hr1 (hv j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : (rootResolvent ξ t).re = (∑ j, ((1-ξ j*t)⁻¹).re)/(m : ℝ) := by
    simp only [rootResolvent,Complex.div_natCast_re,Complex.re_sum]
  rw [he]
  apply (le_div_iff₀ hmR).mpr
  nlinarith
theorem rootResolvent_norm_bounds {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r   <   1) (ht : ‖t‖ ≤ r) :
    1/(1+r) ≤ ‖rootResolvent ξ t‖ ∧ ‖rootResolvent ξ t‖ ≤ 1/(1-r) := by
  constructor
  · exact (rootResolvent_realpart_bound hm ξ hξ t r hr hr1 ht).trans (Complex.re_le_norm _)
  · have hmR : (0 : ℝ)   <   m := by exact_mod_cast hm
    have hv (j : Fin m) : ‖ξ j*t‖ ≤ r := by
      rw [norm_mul]
      nlinarith [hξ j,norm_nonneg (ξ j),norm_nonneg t]
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => inverse_disk_norm_bound (ξ j*t) r hr1 (hv j))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    rw [rootResolvent,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ hmR).mpr
    exact (norm_sum_le _ _).trans (by nlinarith [hs])
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0   <   R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]
end EHP
end
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem rootProduct_analytic {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) :
    AnalyticAt ℂ (rootProduct ξ) t := by
  exact Finset.analyticAt_fun_prod _ (fun j _ => analyticAt_const.sub
    (analyticAt_const.mul analyticAt_id))
theorem rootProduct_ne_zero {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (ht : ‖t‖   <   1) : rootProduct ξ t≠0 := by
  have h := (rootProduct_bounds ξ hξ t ‖t‖ (norm_nonneg t) ht le_rfl).1
  exact norm_ne_zero_iff.mp (ne_of_gt ((pow_pos (by linarith : 0   <   1-‖t‖) m).trans_le h))
theorem rootResolvent_analytic {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) :
    AnalyticOnNhd ℂ (rootResolvent ξ) (ball (0 : ℂ) 1) := by
  intro t ht
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro j hj
  apply (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv
  apply inverse_disk_nonzero (ξ j*t) ‖t‖ (mem_ball_zero_iff.mp ht)
  rw [norm_mul]
  nlinarith [hξ j,norm_nonneg t,norm_nonneg (ξ j)]
theorem rootResolvent_ne_zero {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (t : ℂ) (ht : ‖t‖   <   1) :
    rootResolvent ξ t≠0 := by
  have h := rootResolvent_realpart_bound hm ξ hξ t ‖t‖ (norm_nonneg t) ht le_rfl
  have hp : 0   <   (rootResolvent ξ t).re := (by positivity : 0   <   1/(1+‖t‖)).trans_le h
  intro he
  rw [he,Complex.zero_re] at hp
  exact lt_irrefl _ hp
theorem rootResolvent_zero {m : ℕ} (hm : 0   <   m) (ξ : Fin m → ℂ) :
    rootResolvent ξ 0=1 := by
  have hmC : (m : ℂ)≠0 := by exact_mod_cast hm.ne'
  simp [rootResolvent,hmC]
theorem rootResolvent_square_root {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) :
    ∃ H : ℂ → ℂ, H 0=1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H t^2=rootResolvent ξ t ∧ H t≠0 ∧
        ‖H t‖^2=‖rootResolvent ξ t‖ := by
  exact exists_normalized_analytic_square_root (rootResolvent ξ) 1 zero_lt_one
    (rootResolvent_analytic ξ hξ)
    (fun t ht => rootResolvent_ne_zero hm ξ hξ t (mem_ball_zero_iff.mp ht))
    (rootResolvent_zero hm ξ)
theorem rootProduct_polynomial_identity (p : ℂ[X]) (hp : p.Monic)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (z : ℂ) (hz : z≠0) : p.eval z=z^p.natDegree*rootProduct ξ z⁻¹ := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp,← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
  have he (j : Fin p.natDegree) : z-ξ j=z*(1-ξ j*z⁻¹) := by field_simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp [rootProduct]
theorem rootResolvent_logDerivative (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (z : ℂ) (hz : 1   <   ‖z‖) :
    p.derivative.eval z/p.eval z = (p.natDegree : ℂ)*rootResolvent ξ z⁻¹/z := by
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by linarith : ‖z‖≠0)
  have ht : ‖z⁻¹‖   <   1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hpz : p.eval z≠0 := by
    rw [rootProduct_polynomial_identity p hp ξ hξ z hz0]
    exact mul_ne_zero (pow_ne_zero _ hz0) (rootProduct_ne_zero ξ hunit _ ht)
  have hm : (p.natDegree : ℂ)≠0 := by exact_mod_cast hn.ne'
  rw [root_enumeration_logarithmic_derivative p ξ hξ z hpz,rootResolvent,
    mul_div_cancel₀ _ hm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : z-ξ j≠0 := by
    intro he
    have heq := sub_eq_zero.mp he
    rw [heq] at hz
    linarith [hunit j]
  have hden : 1-ξ j*z⁻¹≠0 := inverse_disk_nonzero _ ‖z⁻¹‖ ht (by
    rw [norm_mul]; nlinarith [hunit j,norm_nonneg (ξ j),norm_nonneg z⁻¹])
  field_simp
end EHP
end
section
open Complex MeasureTheory Filter Set Metric Real
open scoped Topology ComplexConjugate
namespace EHP
theorem circleAverage_eq_on_annulus (f : ℂ → ℂ) (r R : ℝ)
    (hr : 0   <   r) (hrR : r ≤ R)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, AnalyticAt ℂ f z) :
    circleAverage f 0 R = circleAverage f 0 r := by
  rw [circleAverage_eq_circleIntegral (hr.trans_le hrR).ne',
    circleAverage_eq_circleIntegral hr.ne']
  congr 1
  apply Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hrR (s := ∅) Set.countable_empty
  · exact fun z hz => (hf z hz).continuousAt.continuousWithinAt
  · intro z hz
    exact (hf z ⟨ball_subset_closedBall hz.1.1,
      fun h => hz.1.2 (ball_subset_closedBall h)⟩).differentiableAt
theorem norm_circleAverage_le_on_sphere (f : ℂ → ℂ) (R B : ℝ) (hR : 0   <   R)
    (hf : ContinuousOn f (sphere 0 R)) (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖circleAverage f 0 R‖ ≤ B := by
  have hh : ‖circleAverage f 0 R‖ ≤ circleAverage (fun z => ‖f z‖) 0 R := by
    rw [circleAverage_def, circleAverage_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) (inv_nonneg.mpr Real.two_pi_pos.le)
  apply hh.trans
  apply circleAverage_mono_on_of_le_circle
  · exact ContinuousOn.circleIntegrable hR.le hf.norm
  · simpa only [abs_of_pos hR] using hB
theorem circleAverage_annulus_bound (f : ℂ → ℂ) (R B : ℝ) (hR : 1 ≤ R)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 1, AnalyticAt ℂ f z)
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖circleAverage f 0 1‖ ≤ B := by
  rw [← circleAverage_eq_on_annulus f 1 R zero_lt_one hR hf]
  apply norm_circleAverage_le_on_sphere f R B (lt_of_lt_of_le zero_lt_one hR) _ hB
  intro z hz
  have hn : ‖z‖=R := mem_sphere_zero_iff_norm.mp hz
  apply (hf z ?_).continuousAt.continuousWithinAt
  constructor
  · exact mem_closedBall_zero_iff.mpr hn.le
  · simpa only [mem_ball_zero_iff,hn,not_lt] using hR
theorem analytic_conjugate_reflection (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (fun z => conj (f (conj z))) (ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  have hc : conj z ∈ ball (0 : ℂ) 1 := by simpa only [mem_ball_zero_iff,norm_conj] using hz
  have hd := (hf (conj z) hc).differentiableAt.conj_conj
  simpa only [conj_conj,Function.comp_apply] using! hd.differentiableWithinAt
end EHP
end
section
open Complex Real MeasureTheory Filter Set Metric Finset
open scoped Topology ComplexConjugate
namespace EHP
def exteriorModePlus {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ) (k q : ℕ) (t : ℂ) : ℂ :=
  H t * (rootResolvent ξ t ^ k / rootProduct ξ t)^q
def exteriorModeMinus {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ) (k q : ℕ) (t : ℂ) : ℂ :=
  H t * (rootProduct ξ t / rootResolvent ξ t ^ k)^q
theorem exterior_modes_analytic {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ) :
    AnalyticOnNhd ℂ (exteriorModePlus ξ H k q) (ball (0 : ℂ) 1) ∧
    AnalyticOnNhd ℂ (exteriorModeMinus ξ H k q) (ball (0 : ℂ) 1) := by
  constructor <;> intro t ht
  · exact (hH t ht).mul (((rootResolvent_analytic ξ hξ t ht).pow k).div
      (rootProduct_analytic ξ t) (rootProduct_ne_zero ξ hξ t (mem_ball_zero_iff.mp ht)) |>.pow q)
  · exact (hH t ht).mul (((rootProduct_analytic ξ t).div
      ((rootResolvent_analytic ξ hξ t ht).pow k)
      (pow_ne_zero k (rootResolvent_ne_zero hm ξ hξ t (mem_ball_zero_iff.mp ht)))).pow q)
end EHP
end
section
open Complex Real
open scoped ComplexConjugate
namespace EHP
theorem exp_twice_arg (z : ℂ) (hz : z≠0) :
    Complex.exp (2*(z.arg : ℂ)*Complex.I)=z/conj z := by
  have hn : (‖z‖ : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have he : Complex.exp ((z.arg : ℂ)*Complex.I)=z/(‖z‖ : ℂ) := by
    apply (eq_div_iff hn).mpr
    simpa only [mul_comm] using Complex.norm_mul_exp_arg_mul_I z
  have hc : Complex.exp (-((z.arg : ℂ)*Complex.I))=conj z/(‖z‖ : ℂ) := by
    have hh := congrArg (conj : ℂ → ℂ) he
    simpa only [map_div₀,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_I,
      mul_neg,neg_mul] using hh
  rw [show 2*(z.arg : ℂ)*Complex.I=(z.arg : ℂ)*Complex.I-
    (-((z.arg : ℂ)*Complex.I)) by ring,Complex.exp_sub,he,hc]
  field_simp
theorem exp_phase_difference (V G : ℂ) (hV : V≠0) (hG : G≠0) (k q : ℕ) :
    Complex.exp (2*(q : ℂ)*(((k : ℝ)*V.arg-G.arg : ℝ) : ℂ)*Complex.I)=
      ((V/conj V)^k/(G/conj G))^q := by
  rw [show 2*(q : ℂ)*(((k : ℝ)*V.arg-G.arg : ℝ) : ℂ)*Complex.I=
    (q : ℂ)*((k : ℂ)*(2*(V.arg : ℂ)*Complex.I)-2*(G.arg : ℂ)*Complex.I) by
      push_cast; ring]
  rw [Complex.exp_nat_mul,Complex.exp_sub,Complex.exp_nat_mul,
    exp_twice_arg V hV,exp_twice_arg G hG]
theorem sqrt_mode_product (A B H : ℂ) (hH : ‖H‖^2=‖A‖) (k q : ℕ) :
    (H*(A^k/B)^q)*conj (H*(B/A^k)^q)=
      (‖A‖ : ℂ)*((A/conj A)^k/(B/conj B))^q := by
  simp only [map_mul,map_pow,map_div₀]
  have hn : H*conj H=(‖A‖ : ℂ) := by
    rw [Complex.mul_conj',← Complex.ofReal_pow,hH]
  calc
    _ = (H*conj H)*((A^k/B)*(conj B/conj A^k))^q := by
      rw [mul_pow]; ring
    _ = _ := by
      rw [hn]
      congr 2
      rw [div_pow,div_div]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
end EHP
end
section
open Complex Polynomial Finset
namespace EHP
theorem centered_sum_squared_distances {m : ℕ} (ξ : Fin m → ℂ) (hc : ∑ i, ξ i=0) (z : ℂ) :
    (∑ i, ‖z-ξ i‖^2)=(m:ℝ)*‖z‖^2+∑ i, ‖ξ i‖^2 := by
  simp only [norm_sub_sq_real,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,
    ←inner_sum,hc,inner_zero_right,mul_zero,sub_zero]
end EHP
end
section
open Finset Complex Real MeasureTheory Set Metric
namespace EHP
theorem rootProduct_le_mean_square {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (t : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hs : (∑ i, ‖ξ i*t‖^2) ≤ (m:ℝ)*(B^2-1)) :
    ‖rootProduct ξ t‖ ≤ B^m := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hcent : (∑ i, ξ i*t)=0 := by rw [←sum_mul,hc,zero_mul]
  have hsum := centered_sum_squared_distances (fun i => ξ i*t) hcent 1
  simp only [norm_one,one_pow,mul_one] at hsum
  have hmean : (∑ i, ‖1-ξ i*t‖^2)/(m:ℝ) ≤ B^2 := by
    apply (div_le_iff₀ hmR).mpr
    linarith only [hsum,hs]
  let a := fun i => ‖1-ξ i*t‖^2
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin m => (1:ℝ)) a
    (fun _ _ => zero_le_one) (by simpa using hmR) (fun i _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hprod := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) _)
    (h.trans hmean) m
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) hm.ne'] at hprod
  apply (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hB m)).mp
  simpa only [rootProduct,norm_prod,Finset.prod_pow,a,←pow_mul,mul_comm m 2] using hprod
theorem centered_rootProduct_unit {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖ ≤ 1) (hc : ∑ i, ξ i=0) (t : ℂ) (ht : ‖t‖ ≤ 1) :
    ‖rootProduct ξ t‖ ≤ (17/12:ℝ)^m := by
  apply rootProduct_le_mean_square hm ξ hc t _ (by norm_num)
  have hh : (∑ i, ‖ξ i*t‖^2) ≤ ∑ _ : Fin m, (1:ℝ) := by
    apply sum_le_sum
    intro i _
    have h := mul_le_mul (hξ i) ht (norm_nonneg _) zero_le_one
    simpa only [norm_mul,one_mul,one_pow] using
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) m]
private theorem sqrt_resolvent_power (A X Y : ℝ) (hA : 1/2 ≤ A)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : X^2 ≤ 2) (hy : Y^2=A) (N : ℕ) (hN : 0  <  N) :
    X*Y*(A⁻¹)^N ≤ 2^N := by
  have hpos : 0  <  A := by linarith
  have hpair : X*Y ≤ 2*A := by
    apply (sq_le_sq₀ (mul_nonneg hX hY) (by positivity)).mp
    rw [mul_pow,hy]
    nlinarith only [mul_le_mul_of_nonneg_right hx hpos.le,
      mul_le_mul_of_nonneg_right hA hpos.le]
  have hi : A⁻¹ ≤ 2 := by rw [inv_eq_one_div]; apply (div_le_iff₀ hpos).mpr; linarith
  have hxy : X*Y*A⁻¹ ≤ 2 := by
    have hh : X*Y*A⁻¹ ≤ 2*A*A⁻¹ := mul_le_mul_of_nonneg_right hpair (inv_nonneg.mpr hpos.le)
    rwa [mul_assoc 2 A A⁻¹, mul_inv_cancel₀ hpos.ne', mul_one] at hh
  cases N with
  | zero => omega
  | succ j =>
    rw [pow_succ',pow_succ',←mul_assoc]
    exact mul_le_mul hxy (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hi j) (by positivity) (by norm_num)
theorem outer_mode_bound_of_resolvent {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0  <  k) (hq : 0  <  q) (t u : ℂ)
    (h₁ : ‖H t‖^2 ≤ 2) (hu : ‖u‖  <  1) (B : ℝ) (hB : ‖rootProduct ξ u‖ ≤ B) :
    ‖H t‖*‖exteriorModeMinus ξ H k q u‖ ≤ ((2:ℝ)^k*B)^q := by
  have h₂ := (rootResolvent_norm_bounds hm ξ hξ u ‖u‖ (norm_nonneg _) hu le_rfl).1
  have ha : 1/2 ≤ ‖rootResolvent ξ u‖ := le_trans
    (one_div_le_one_div_of_le (by positivity) (by linarith : 1+‖u‖ ≤ 2)) h₂
  have hh := sqrt_resolvent_power _ _ _ ha (norm_nonneg _) (norm_nonneg _) h₁
    (hH u (mem_ball_zero_iff.mpr hu)) (k*q) (Nat.mul_pos hk hq)
  calc
    _ = (‖H t‖*‖H u‖*(‖rootResolvent ξ u‖⁻¹)^(k*q))*‖rootProduct ξ u‖^q := by
      simp only [exteriorModeMinus,norm_mul,norm_pow,norm_div,norm_inv,div_eq_mul_inv,mul_pow,inv_pow,pow_mul]
      ring
    _ ≤ 2^(k*q)*B^q := mul_le_mul hh (pow_le_pow_left₀ (norm_nonneg _) hB _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,pow_mul]
end EHP
end
section
open Finset Complex Real Set
namespace EHP
private theorem shifted_disk_ratio (z : ℂ) (a : ℝ) (ha : 0 ≤ a) (ha' : a  <  1) (hz : ‖z‖ ≤ a) :
    ‖z-(a^2:ℝ)‖ ≤ a*‖1-z‖ := by
  have hzsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have h := mul_nonneg (show 0 ≤ 1-a^2 by nlinarith [mul_nonneg (sub_nonneg.mpr ha'.le) (by linarith : 0 ≤ 1+a)])
    (sub_nonneg.mpr hzsq)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im] at h ⊢
  linarith only [h]
private theorem corrected_inverse_bound (z : ℂ) (a : ℝ) (ha : 0 ≤ a) (ha' : a  <  1)
    (hz : ‖z‖ ≤ a) : ‖(1-z)⁻¹-z/((1-a^2:ℝ):ℂ)‖ ≤ 1/(1-a^2) := by
  have hD : 0  <  1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha') (by linarith : 0  <  1+a)]
  have hDc : ((1-a^2:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have h₁ := inverse_disk_nonzero z a ha' hz
  have hnorm := norm_pos_iff.mpr h₁
  have hid : (1-z)⁻¹-z/((1-a^2:ℝ):ℂ)=1+z*(z-(a^2:ℝ))/((1-z)*((1-a^2:ℝ):ℂ)) := by
    field_simp [h₁,hDc]
    push_cast
    ring
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hD.le]
  have hb := mul_le_mul hz (shifted_disk_ratio z a ha ha' hz) (norm_nonneg _) ha
  have hrem : ‖z‖*‖z-(a^2:ℝ)‖/(‖1-z‖*(1-a^2)) ≤ a^2/(1-a^2) := by
    rw [← div_div]
    gcongr
    apply (div_le_iff₀ hnorm).mpr
    linarith only [hb]
  calc
    _ ≤ 1+a^2/(1-a^2) := by linarith only [hrem]
    _ = _ := by field_simp; ring
theorem centered_disk_resolvent {m : ℕ} (hm : 0  <  m) (ξ : Fin m → ℂ)
    (hc : ∑ i,ξ i=0) (t : ℂ) (a : ℝ) (ha : 0 ≤ a) (ha' : a  <  1)
    (hξ : ∀ i, ‖ξ i*t‖ ≤ a) : ‖rootResolvent ξ t‖ ≤ 1/(1-a^2) := by
  have hsum : (∑ i, ξ i*t/((1-a^2:ℝ):ℂ))=0 := by rw [←Finset.sum_div,←sum_mul,hc,zero_mul,zero_div]
  have hle := norm_sum_le (Finset.univ : Finset (Fin m))
    (fun i => (1-ξ i*t)⁻¹-ξ i*t/((1-a^2:ℝ):ℂ))
  rw [sum_sub_distrib,hsum,sub_zero] at hle
  have hb := hle.trans (sum_le_sum (fun i _ => corrected_inverse_bound (ξ i*t) a ha ha' (hξ i)))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  rw [rootResolvent,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)  <  m)).mpr
  linarith only [hb]
private theorem log_chord_lower (a x : ℝ) (ha : 0 < a) (ha' : a < 1) (hx : |x| ≤ a) :
    (a+x)*Real.log (1-a)+(a-x)*Real.log (1+a) ≤ 2*a*Real.log (1-x) := by
  let l := (a+x)/(2*a)
  let r := (a-x)/(2*a)
  have h₁ : 0 ≤ l := div_nonneg (by linarith only [(abs_le.mp hx).1]) (by positivity)
  have h₂ : 0 ≤ r := div_nonneg (by linarith only [(abs_le.mp hx).2]) (by positivity)
  have hsum : l+r=1 := by dsimp [l,r]; field_simp; ring
  have harg : l*(1-a)+r*(1+a)=1-x := by dsimp [l,r]; field_simp; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show 1-a∈Ioi (0:ℝ) by exact sub_pos.mpr ha')
    (show (0:ℝ) < 1+a by positivity) h₁ h₂ hsum
  simp only [smul_eq_mul,harg] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*a by positivity)
  dsimp only [l,r] at hh
  field_simp [ha.ne'] at hh
  linarith only [hh]
theorem centered_disk_product {m : ℕ} (ξ : Fin m → ℂ) (hc : ∑ i,ξ i=0) (t : ℂ)
    (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hs : b^2 ≤ 1-a^2)
    (hξ : ∀ i, ‖ξ i*t‖ ≤ a) : b^m ≤ ‖rootProduct ξ t‖ := by
  let x := fun i => (ξ i*t).re
  have hx (i : Fin m) : |x i| ≤ a := (Complex.abs_re_le_norm _).trans (hξ i)
  have hx₁ (i : Fin m) : 0 < 1-x i := by linarith only [(abs_le.mp (hx i)).2,ha']
  have hsum : ∑ i, x i=0 := by
    dsimp only [x]
    rw [←Complex.re_sum,←sum_mul,hc,zero_mul,Complex.zero_re]
  have hs₁ := Finset.sum_le_sum (s:=univ) (fun i _ => log_chord_lower a (x i) ha ha' (hx i))
  simp only [sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,hsum,
    add_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs₁
  have hl : 2*Real.log b ≤ Real.log (1-a)+Real.log (1+a) := by
    rw [←Real.log_mul (by linarith : 1-a≠0) (by positivity : 1+a≠0)]
    have hh := Real.log_le_log (sq_pos_of_pos hb) (show b^2 ≤ (1-a)*(1+a) by linarith only [hs])
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have hlogs : (m:ℝ)*Real.log b ≤ ∑ i,Real.log (1-x i) := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2*a by positivity)).mp
    linarith only [hs₁,mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ha.le)]
  have hp := Real.exp_le_exp.mpr hlogs
  rw [←Real.log_pow,Real.exp_log (pow_pos hb _),←Real.log_prod (fun i _ => (hx₁ i).ne'),
    Real.exp_log (prod_pos (fun i _ => hx₁ i))] at hp
  rw [rootProduct,norm_prod]
  exact hp.trans (prod_le_prod (fun i _ => (hx₁ i).le) (fun i _ =>
    by simpa only [x,Complex.sub_re,Complex.one_re] using Complex.re_le_norm (1-ξ i*t)))
end EHP
end
section
open Complex Real MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate
namespace EHP
def exteriorModeKernel {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ)
    (k q : ℕ) (r : ℝ) (w : ℂ) : ℂ :=
  (w^(2*(m+k)*q))⁻¹ * exteriorModePlus ξ H k q ((r*w)⁻¹) *
    conj (exteriorModeMinus ξ H k q (conj (w/r)))
theorem exteriorModeKernel_analytic {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ)
    (r : ℝ) (hr : 0   <   r) (w : ℂ) (hw : 1/r   <   ‖w‖ ∧ ‖w‖   <   r) :
    AnalyticAt ℂ (exteriorModeKernel ξ H k q r) w := by
  have hw0 : w≠0 := norm_ne_zero_iff.mp (ne_of_gt ((by positivity : 0   <   1/r).trans hw.1))
  have hrC : (r : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have ht₁ : (↑r*w)⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    apply inv_lt_one_of_one_lt₀
    have := (div_lt_iff₀ hr).mp hw.1
    nlinarith
  have ht₂ : w/↑r ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).mpr hw.2
  obtain ⟨hplus,hminus⟩ := exterior_modes_analytic hm ξ hξ H hH k q
  have hreflection := analytic_conjugate_reflection (exteriorModeMinus ξ H k q) hminus
  have ha : AnalyticAt ℂ (fun z : ℂ => (↑r*z)⁻¹) w :=
    (analyticAt_const.mul analyticAt_id).inv (mul_ne_zero hrC hw0)
  have hb : AnalyticAt ℂ (fun z : ℂ => z/↑r) w := analyticAt_id.div_const
  have hpcomp := (hplus _ ht₁).comp (f := fun z : ℂ => (↑r*z)⁻¹) ha
  have hmcomp := (hreflection _ ht₂).comp (f := fun z : ℂ => z/↑r) hb
  exact (((analyticAt_id.pow (2*(m+k)*q)).inv (pow_ne_zero _ hw0)).mul
    hpcomp).mul hmcomp
end EHP
end
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
theorem unit_circle_inverse_argument (r : ℝ) (w : ℂ) (hw : ‖w‖=1) :
    conj (w/(r:ℂ))=((r:ℂ)*w)⁻¹ := by
  rw [map_div₀,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
  simp only [div_eq_mul_inv,mul_inv_rev]
theorem root_phase_algebra (m k q : ℕ) (hm : 0   <   m) (r : ℝ) (hr : 0   <   r)
    (w A B : ℂ) (hw : ‖w‖=1) (hA : A≠0) (hB : B≠0) :
    ((((m:ℂ)*A/((r:ℂ)*w))/conj ((m:ℂ)*A/((r:ℂ)*w)))^k /
      ((((r:ℂ)*w)^m*B)/conj (((r:ℂ)*w)^m*B)))^q =
      (w^(2*(m+k)*q))⁻¹*((A/conj A)^k/(B/conj B))^q := by
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hw0 : w≠0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hAc : conj A≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hA
  have hBc : conj B≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hB
  have hv : ((m:ℂ)*A/((r:ℂ)*w))/conj ((m:ℂ)*A/((r:ℂ)*w)) =
      (A/conj A)/w^2 := by
    simp only [map_div₀,map_mul,Complex.conj_natCast,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
    field_simp
  have hg : (((r:ℂ)*w)^m*B)/conj (((r:ℂ)*w)^m*B)=w^(2*m)*(B/conj B) := by
    simp only [map_mul,map_pow,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
    simp only [mul_pow,inv_pow,pow_mul]
    field_simp
    ring
  rw [hv,hg]
  have hwq : (w^(2*(m+k)*q))⁻¹=((w^(2*(m+k)))⁻¹)^q := by
    rw [pow_mul,inv_pow]
  rw [hwq,← mul_pow]
  congr 1
  simp only [div_pow,pow_mul,pow_add]
  field_simp
def polynomialExteriorMode (p : ℂ[X]) (k q : ℕ) (z : ℂ) : ℂ :=
  (‖p.derivative.eval z/p.eval z‖ : ℂ)*
    Complex.exp (2*(q : ℂ)*(((k : ℝ)*(p.derivative.eval z/p.eval z).arg-
      (p.eval z).arg : ℝ) : ℂ)*Complex.I)
theorem polynomialExteriorMode_kernel (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 1   <   r) (w : ℂ) (hw : ‖w‖=1) :
    polynomialExteriorMode p k q ((r:ℂ)*w)=
      ((p.natDegree:ℂ)/(r:ℂ))*exteriorModeKernel ξ H k q r w := by
  have hr0 : 0   <   r := by linarith
  have hw0 : w≠0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hz0 : (r:ℂ)*w≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hw0
  have hzn : ‖(r:ℂ)*w‖=r := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw,mul_one]
  have hzn1 : 1   <   ‖(r:ℂ)*w‖ := by rwa [hzn]
  have ht : ((r:ℂ)*w)⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_inv,hzn]
    exact inv_lt_one_of_one_lt₀ hr
  have hA := rootResolvent_ne_zero hn ξ hunit _ (mem_ball_zero_iff.mp ht)
  have hB := rootProduct_ne_zero ξ hunit _ (mem_ball_zero_iff.mp ht)
  have hP := rootProduct_polynomial_identity p hp ξ hξ ((r:ℂ)*w) hz0
  have hV := rootResolvent_logDerivative p hp hn ξ hξ hunit ((r:ℂ)*w) hzn1
  have hmC : (p.natDegree:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hPn : p.eval ((r:ℂ)*w)≠0 := by rw [hP]; exact mul_ne_zero (pow_ne_zero _ hz0) hB
  have hVn : p.derivative.eval ((r:ℂ)*w)/p.eval ((r:ℂ)*w)≠0 := by
    rw [hV]; exact div_ne_zero (mul_ne_zero hmC hA) hz0
  have hnorm : ‖p.derivative.eval ((r:ℂ)*w)/p.eval ((r:ℂ)*w)‖=
      (p.natDegree:ℝ)/r*‖rootResolvent ξ ((r:ℂ)*w)⁻¹‖ := by
    rw [hV,norm_div,norm_mul,Complex.norm_natCast,hzn]
    ring
  unfold polynomialExteriorMode
  rw [exp_phase_difference _ _ hVn hPn k q,hnorm,hV,hP,
    root_phase_algebra p.natDegree k q hn r hr0 w _ _ hw hA hB]
  unfold exteriorModeKernel exteriorModePlus exteriorModeMinus
  rw [unit_circle_inverse_argument r w hw]
  have hs := sqrt_mode_product (rootResolvent ξ ((r:ℂ)*w)⁻¹)
    (rootProduct ξ ((r:ℂ)*w)⁻¹) (H ((r:ℂ)*w)⁻¹) (hH _ ht) k q
  push_cast
  calc
    _ = ((p.natDegree:ℂ)/(r:ℂ))*(w^(2*(p.natDegree+k)*q))⁻¹*
        ((‖rootResolvent ξ ((r:ℂ)*w)⁻¹‖ : ℂ)*
        ((rootResolvent ξ ((r:ℂ)*w)⁻¹/conj (rootResolvent ξ ((r:ℂ)*w)⁻¹))^k /
          (rootProduct ξ ((r:ℂ)*w)⁻¹/conj (rootProduct ξ ((r:ℂ)*w)⁻¹)))^q) := by ring
    _ = _ := by rw [← hs]; ring
end EHP
end
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
theorem polynomialExteriorMode_average_kernel (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 1   <   r) :
    circleAverage (polynomialExteriorMode p k q) 0 r=
      ((p.natDegree:ℂ)/(r:ℂ))*circleAverage (exteriorModeKernel ξ H k q r) 0 1 := by
  calc
    _ = circleAverage (fun w : ℂ => ((p.natDegree:ℂ)/(r:ℂ))*
        exteriorModeKernel ξ H k q r w) 0 1 := by
      rw [circleAverage_eq_circleAverage_zero_one]
      apply circleAverage_congr_sphere
      intro w hw
      have hwn : ‖w‖=1 := by simpa only [abs_one,mem_sphere_zero_iff_norm] using hw
      simpa only [add_zero] using polynomialExteriorMode_kernel p hp hn ξ hξ hunit H hH k q r hr w hwn
    _ = _ := by simpa only [smul_eq_mul] using
        (circleAverage_fun_smul (a := (p.natDegree:ℂ)/(r:ℂ))
          (f := exteriorModeKernel ξ H k q r) (c := 0) (R := 1))
end EHP
end
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
def diskContourRate (m k : ℕ) (c T A b : ℝ) : ℝ :=
  (2*A)^k*(17/12:ℝ)^m/((c*T)^(2*(m+k))*b^m)
theorem diskContourRate_nonneg (m k : ℕ) (c T A b : ℝ) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hb : 0 ≤ b) : 0 ≤ diskContourRate m k c T A b := by
  unfold diskContourRate
  positivity
private theorem disk_kernel_bound {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖ ≤ 1) (hcent : ∑ j,ξ j=0) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (c T r a A b : ℝ)
    (hc : 0 < c) (hc₁ : c < 1) (hT : 0 < T) (hr : T ≤ r)
    (ha : 0 < a) (ha₁ : a < 1) (hcut : 1/(c*T^2) ≤ a)
    (hA : 1/(1-a^2) ≤ A) (hA₂ : A ≤ 2) (hb : 0 < b) (hb₂ : b^2 ≤ 1-a^2)
    (w : ℂ) (hw : ‖w‖=c*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤ 
      (diskContourRate m k c T A b*(T/r)^(2*(m+k)))^q := by
  have hr₀ := hT.trans_le hr
  have hD : 0 < 1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0 < 1+a)]
  have hA₀ : 0 < A := (one_div_pos.mpr hD).trans_le hA
  let t : ℂ := ((r:ℂ)*w)⁻¹
  let u : ℂ := conj (w/(r:ℂ))
  have ht : ‖t‖ ≤ a := by
    calc
      _ = 1/(c*r^2) := by
        simp only [t,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
        ring
      _ ≤ 1/(c*T^2) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hr _) hc.le)
      _ ≤ a := hcut
  have hu : ‖u‖=c := by
    simp only [u,norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
    field_simp
  have hξt (j : Fin m) : ‖ξ j*t‖ ≤ a := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hξ j) ht (norm_nonneg _) zero_le_one
  have hres := (centered_disk_resolvent hm ξ hcent t a ha.le ha₁ hξt).trans hA
  have hprod := centered_disk_product ξ hcent t a b ha ha₁ hb hb₂ hξt
  have hratio : ‖rootResolvent ξ t^k/rootProduct ξ t‖ ≤ A^k/b^m := by
    rw [norm_div,norm_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hres _) (pow_pos hb _) hprod
  have hminus := outer_mode_bound_of_resolvent hm ξ hξ H hH k q hk hq t u
    (by rw [hH t (mem_ball_zero_iff.mpr (ht.trans_lt ha₁))]; exact hres.trans hA₂)
    (hu.trans_lt hc₁) _ (centered_rootProduct_unit hm ξ hξ hcent u (hu.le.trans hc₁.le))
  let v := (A^k/b^m)^q
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hboth : ‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖ ≤ 
      v*((2:ℝ)^k*(17/12:ℝ)^m)^q := by
    calc
      _ = ‖rootResolvent ξ t^k/rootProduct ξ t‖^q*(‖H t‖*‖exteriorModeMinus ξ H k q u‖) := by
        simp only [exteriorModePlus,norm_mul,norm_pow]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hratio _) hminus
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hv
  calc
    _ = ((c*r)^(2*(m+k)*q))⁻¹*(‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖) := by
      simp only [exteriorModeKernel,norm_mul,norm_inv,norm_pow,norm_conj,hw,t,u,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hboth (by positivity)
    _ = _ := by
      dsimp only [v,diskContourRate]
      have hscale : ((c*r)^(2*(m+k)))⁻¹ = ((c*T)^(2*(m+k)))⁻¹*(T/r)^(2*(m+k)) := by
        simp only [←inv_pow, ←mul_pow]
        congr 1
        field_simp
        <;> ring
      rw [pow_mul,←inv_pow,hscale]
      simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow]
      ring
theorem disk_polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (hcent : ∑ i,ξ i=0) (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (c T r a A b : ℝ) (hc : 0 < c) (hc₁ : c < 1) (hT : 1 < T) (hcr : 1 ≤ c*T) (hr : T ≤ r)
    (ha : 0 < a) (ha₁ : a < 1) (hcut : 1/(c*T^2) ≤ a)
    (hA : 1/(1-a^2) ≤ A) (hA₂ : A ≤ 2) (hb : 0 < b) (hb₂ : b^2 ≤ 1-a^2)
    (hrate : diskContourRate p.natDegree k c T A b ≤ 1) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤ 
      (p.natDegree:ℝ)/r*(diskContourRate p.natDegree k c T A b*(T/r)^(2*(p.natDegree+k))) := by
  have hT₀ : 0 < T := by linarith
  have hr₀ := hT₀.trans_le hr
  have hr₁ := hT.trans_le hr
  have hcr' := hcr.trans (mul_le_mul_of_nonneg_left hr hc.le)
  obtain ⟨H,_,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hs := fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hs k q r hr₁,
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hr₀.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let ρ := diskContourRate p.natDegree k c T A b*(T/r)^(2*(p.natDegree+k))
  apply le_trans (b:=ρ^q)
  · apply circleAverage_annulus_bound _ (c*r) _ hcr'
    · intro w hw
      have hlo : 1 ≤ ‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
      exact exteriorModeKernel_analytic hn ξ hunit H hHa k q r hr₀ w
        ⟨((div_lt_one hr₀).mpr hr₁).trans_le hlo,
          (mem_closedBall_zero_iff.mp hw.1).trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hc₁) hr₀])⟩
    · exact fun w hw => disk_kernel_bound hn ξ hunit hcent H hs k q hk hq c T r a A b hc hc₁
        hT₀ hr ha ha₁ hcut hA hA₂ hb hb₂ w (mem_sphere_zero_iff_norm.mp hw)
  · have haD : 0 < 1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0 < 1+a)]
    have hρ := diskContourRate_nonneg p.natDegree k c T A b hc.le hT₀.le
      ((one_div_pos.mpr haD).le.trans hA) hb.le
    exact pow_le_of_le_one (mul_nonneg hρ (by positivity))
      (mul_le_one₀ hrate (by positivity) (pow_le_one₀ (div_nonneg hT₀.le hr₀.le) ((div_le_one hr₀).mpr hr))) hq.ne'
end EHP
end
section
open Complex Filter Set
open scoped Topology BigOperators
namespace EHP
def linearTailWeight (q x : ℝ) (k : ℕ) : ℝ := q ^ (k+1) / (2 * (k+1 : ℕ) - x)
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialLinearKernel (c x : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  r^(x-1) * (c/r)^(2*(k+1))
theorem radialLinearKernel_eq (c x : ℝ) (k : ℕ) (r : ℝ) (hr : 0   <   r) :
    radialLinearKernel c x k r = c^(2*(k+1)) * r^(x-1-(2*(k+1) : ℕ)) := by
  unfold radialLinearKernel
  rw [div_pow, ← Real.rpow_natCast r, div_eq_mul_inv, ← Real.rpow_neg hr.le]
  calc
    _ = c^(2*(k+1)) * (r^(x-1) * r^(-((2*(k+1) : ℕ) : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hr]; congr 2
theorem radialLinearKernel_integral (c x R : ℝ) (k : ℕ) (hR : 0   <   R) (hx : x   <   2) :
    IntegrableOn (radialLinearKernel c x k) (Ioi R) ∧
      (∫ r in Ioi R, radialLinearKernel c x k r) =
        R^x * linearTailWeight ((c/R)^2) x k := by
  have hk : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hp : x-1-((2*(k+1) : ℕ) : ℝ)   <   -1 := by push_cast; linarith
  have he : radialLinearKernel c x k =ᵐ[volume.restrict (Ioi R)]
      (fun r => c^(2*(k+1)) * r^(x-1-((2*(k+1) : ℕ) : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialLinearKernel_eq c x k r (hR.trans hr)
  have hi := (integrableOn_Ioi_rpow_of_lt hp hR).const_mul (c^(2*(k+1)))
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, integral_Ioi_rpow_of_lt hp hR]
  rw [show x-1-((2*(k+1) : ℕ) : ℝ)+1 = x-((2*(k+1) : ℕ) : ℝ) by ring]
  rw [Real.rpow_sub hR, Real.rpow_natCast]
  unfold linearTailWeight
  rw [← pow_mul, div_pow]
  have hd : (x - ((2*(k+1) : ℕ) : ℝ)) = -(2*(k+1 : ℕ)-x) := by push_cast; ring
  rw [hd, div_neg, neg_div, neg_neg]
  ring
end EHP
end
section
open Real MeasureTheory Set Filter
namespace EHP
theorem sampled_cosine_coefficient_nonneg (k q : ℕ) (hk : 0   <   k) :
    0 ≤ 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)) := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hq0 : 0 ≤ (q:ℝ) := by positivity
  have hk2 : 1 ≤ (k:ℝ)^2 := by nlinarith
  have hq2 : 1 ≤ ((q:ℝ)+1)^2 := by nlinarith
  have hd : 0   <   4*(k:ℝ)^2*((q:ℝ)+1)^2-1 := by nlinarith
  positivity
end EHP
end
section
open Real MeasureTheory Set Filter
namespace EHP
theorem weighted_sampled_fourier_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : ℕ) (hk : 0   <   k) (w θ : α → ℝ)
    (hw : Integrable w μ) (hθ : Measurable θ) :
    HasSum (fun q : ℕ => ∫ z, w z*(4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      Real.cos (2*((q:ℝ)+1)*θ z) ∂μ)
      (∫ z, w z*(2/Real.pi-sampledSine k (θ z)) ∂μ) := by
  let a := fun q : ℕ => 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1))
  have ha : ∀ q, 0 ≤ a q := fun q => sampled_cosine_coefficient_nonneg k q hk
  have has := sampledSine_cosine_coefficient_sum k hk
  apply hasSum_integral_of_dominated_convergence (fun q z => |w z| * a q)
  · intro q
    exact (hw.aestronglyMeasurable.mul_const (a q)).mul
      ((Real.continuous_cos.measurable.comp (hθ.const_mul (2*((q:ℝ)+1)))).aestronglyMeasurable)
  · intro q
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (ha q)]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (ha q)) (Real.abs_cos_le_one _))
  · exact Eventually.of_forall (fun z => has.summable.mul_left |w z|)
  · simpa only [tsum_mul_left,a,has.tsum_eq] using hw.abs.mul_const
      (2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))
  · exact Eventually.of_forall (fun z => by
      simpa only [mul_assoc] using (sampledSine_cosine_series k hk (θ z)).mul_left (w z))
theorem weighted_sampled_fourier_circle (k : ℕ) (hk : 0   <   k) (w θ : ℂ → ℝ)
    (c : ℂ) (r : ℝ) (hw : CircleIntegrable w c r) (hθ : Measurable θ) :
    HasSum (fun q : ℕ => circleAverage (fun z =>
      w z*(4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
        Real.cos (2*((q:ℝ)+1)*θ z)) c r)
      (circleAverage (fun z => w z*(2/Real.pi-sampledSine k (θ z))) c r) := by
  have hi : Integrable (fun t : ℝ => w (circleMap c r t))
      (volume.restrict (Ioc 0 (2*Real.pi))) := hw.1
  have ht : Measurable (fun t : ℝ => θ (circleMap c r t)) :=
    hθ.comp (continuous_circleMap c r).measurable
  have h := (weighted_sampled_fourier_integral (volume.restrict (Ioc 0 (2*Real.pi)))
    k hk (fun t => w (circleMap c r t)) (fun t => θ (circleMap c r t)) hi ht).mul_left
      ((2*Real.pi)⁻¹)
  simpa only [circleAverage,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le] using h
end EHP
end
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped Topology ComplexConjugate
namespace EHP
theorem polynomialExteriorMode_continuous (p : ℂ[X]) (k q : ℕ) :
    ContinuousOn (polynomialExteriorMode p k q)
      {z : ℂ | p.eval z≠0 ∧ p.derivative.eval z≠0} := by
  let S := {z : ℂ | p.eval z≠0 ∧ p.derivative.eval z≠0}
  let V := fun z : ℂ => p.derivative.eval z/p.eval z
  let f := fun z : ℂ => (‖V z‖ : ℂ)*((V z/conj (V z))^k/(p.eval z/conj (p.eval z)))^q
  have hf : ContinuousOn f S := by
    intro z hz
    have hv0 : V z≠0 := div_ne_zero hz.2 hz.1
    have hvc0 : conj (V z)≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hv0
    have hpc0 : conj (p.eval z)≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hz.1
    have hv : ContinuousAt V z := p.derivative.continuous.continuousAt.div p.continuous.continuousAt hz.1
    have hvc : ContinuousAt (fun z => conj (V z)) z := Complex.continuous_conj.continuousAt.comp hv
    have hpc : ContinuousAt (fun z => conj (p.eval z)) z := Complex.continuous_conj.continuousAt.comp p.continuous.continuousAt
    exact ((Complex.continuous_ofReal.continuousAt.comp hv.norm).mul (((hv.div hvc hvc0).pow k).div
      (p.continuous.continuousAt.div hpc hpc0) (div_ne_zero hz.1 hpc0) |>.pow q)).continuousWithinAt
  apply hf.congr
  intro z hz
  unfold polynomialExteriorMode
  rw [exp_phase_difference _ _ (div_ne_zero hz.2 hz.1) hz.1 k q]
theorem polynomial_exterior_nonzero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (z : ℂ) (hz : 1   <   ‖z‖) : p.eval z≠0 ∧ p.derivative.eval z≠0 := by
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by linarith : ‖z‖≠0)
  have ht : ‖z⁻¹‖   <   1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hB := rootProduct_ne_zero ξ hunit z⁻¹ ht
  have hA := rootResolvent_ne_zero hn ξ hunit z⁻¹ ht
  have hm : (p.natDegree:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hP : p.eval z≠0 := by
    rw [rootProduct_polynomial_identity p hp ξ hξ z hz0]
    exact mul_ne_zero (pow_ne_zero _ hz0) hB
  refine ⟨hP,?_⟩
  have hV : p.derivative.eval z/p.eval z≠0 := by
    rw [rootResolvent_logDerivative p hp hn ξ hξ hunit z hz]
    exact div_ne_zero (mul_ne_zero hm hA) hz0
  intro he
  exact hV (by rw [he,zero_div])
end EHP
end
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate
namespace EHP
theorem shifted_exponential_real (a ψ t : ℝ) (q : ℕ) :
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      ((a:ℂ)*Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I))).re =
        a*Real.cos (2*(q:ℝ)*(ψ+t)) := by
  rw [show Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
    ((a:ℂ)*Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I))=
    (a:ℂ)*(Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I)) by ring,
    ← Complex.exp_add,Complex.re_ofReal_mul,Complex.exp_re]
  norm_num [Complex.mul_re,Complex.mul_im]
  congr 2
  ring
  all_goals simp
theorem polynomialExteriorMode_shifted_real (p : ℂ[X]) (k q : ℕ) (ψ : ℝ) (z : ℂ) :
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*polynomialExteriorMode p k q z).re =
      ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q:ℝ)*
        (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [polynomialExteriorMode,shifted_exponential_real]
  congr 2
  ring
theorem polynomialExteriorMode_cosine_average (p : ℂ[X]) (k q : ℕ) (ψ r : ℝ)
    (hi : CircleIntegrable (polynomialExteriorMode p k q) 0 r) :
    circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q:ℝ)*
      (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r =
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      circleAverage (polynomialExteriorMode p k q) 0 r).re := by
  simp_rw [← polynomialExteriorMode_shifted_real p k q ψ]
  have hc : CircleIntegrable (fun z => Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      polynomialExteriorMode p k q z) 0 r := by
    simpa only [Pi.smul_apply,smul_eq_mul] using!
      (hi.const_smul (a := Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)))
  have he := Complex.reCLM.circleAverage_comp_comm hc
  have hs := circleAverage_fun_smul (a := Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I))
    (f := polynomialExteriorMode p k q) (c := 0) (R := r)
  simp only [Function.comp_def,Complex.reCLM_apply] at he
  rw [he]
  simpa only [smul_eq_mul] using congrArg Complex.re hs
theorem polynomial_sampled_circle_fourier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0   <   k) (ψ r : ℝ) (hr : 1   <   r) :
    HasSum (fun q : ℕ => (4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      (Complex.exp (2*(q+1:ℕ)*(ψ:ℂ)*Complex.I)*
        circleAverage (polynomialExteriorMode p k (q+1)) 0 r).re)
      (circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ *
        (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
          (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r) := by
  have hnone (z : ℂ) (hz : z ∈ sphere 0 r) : p.eval z≠0 ∧ p.derivative.eval z≠0 :=
    polynomial_exterior_nonzero p hp hn ξ hξ hunit z
      (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr)
  have hv : ContinuousOn (fun z => ‖p.derivative.eval z/p.eval z‖) (sphere 0 r) := by
    intro z hz
    exact ((p.derivative.continuous.continuousAt.div p.continuous.continuousAt
      (hnone z hz).1).norm).continuousWithinAt
  have hw : CircleIntegrable (fun z => ‖p.derivative.eval z/p.eval z‖) 0 r :=
    ContinuousOn.circleIntegrable (by linarith) hv
  have hθ : Measurable (fun z : ℂ => ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by fun_prop
  have h := weighted_sampled_fourier_circle k hk _ _ 0 r hw hθ
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  funext q
  have hi : CircleIntegrable (polynomialExteriorMode p k (q+1)) 0 r :=
    ContinuousOn.circleIntegrable (by linarith) ((polynomialExteriorMode_continuous p k (q+1)).mono hnone)
  rw [← polynomialExteriorMode_cosine_average p k (q+1) ψ r hi]
  have hs := circleAverage_fun_smul
    (a := 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))
    (f := fun z => ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q+1:ℕ)*
      (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))) (c := 0) (R := r)
  simp only [smul_eq_mul] at hs
  rw [← hs]
  congr 1
  funext z
  push_cast
  ring
end EHP
end
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem abs_re_phase_mul_le (q : ℕ) (ψ : ℝ) (z : ℂ) :
    |(Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*z).re| ≤ ‖z‖ := by
  have he : ‖Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  simpa only [norm_mul,he,one_mul] using
    Complex.abs_re_le_norm (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*z)
theorem measurable_sampled_circle_average (p : ℂ[X]) (k : ℕ) (ψ : ℝ) :
    Measurable (fun r : ℝ => circleAverage (fun z =>
      ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r) := by
  have hsample : Measurable (sampledSine k) := (continuous_sampledSine k).measurable
  have hθ : Measurable (fun z : ℂ => ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by fun_prop
  have hf : Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) := by
    exact (p.derivative.continuous.measurable.div p.continuous.measurable).norm.mul
      (measurable_const.sub (hsample.comp hθ))
  simp only [circleAverage,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hmap : Measurable (fun x : ℝ × ℝ => circleMap (0:ℂ) x.1 x.2) := by
    unfold circleMap
    fun_prop
  have hunc : StronglyMeasurable (Function.uncurry (fun r θ : ℝ =>
      ‖p.derivative.eval (circleMap 0 r θ)/p.eval (circleMap 0 r θ)‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval (circleMap 0 r θ)).arg+
        (k:ℝ)*(p.derivative.eval (circleMap 0 r θ)/p.eval (circleMap 0 r θ)).arg)))) :=
    (hf.comp hmap).stronglyMeasurable
  exact (hunc.integral_prod_right (ν := volume.restrict (Ioc 0 (2*Real.pi)))).measurable.const_smul
    ((2*Real.pi)⁻¹ : ℝ)
end EHP
end
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem sampledSine_lower_error_nonneg (k : ℕ) (hk : 0   <   k) :
    0 ≤ 2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
      ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))) := by
  rw [← (sampledSine_cosine_coefficient_sum k hk).tsum_eq]
  exact tsum_nonneg (fun q => sampled_cosine_coefficient_nonneg k q hk)
end EHP
end
section
open Complex Real MeasureTheory Set Filter
namespace EHP
theorem polar_symm_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r,θ)=circleMap 0 r θ := by
  apply Complex.ext <;> simp [Complex.polarCoord_symm_apply,circleMap_zero_re,circleMap_zero_im,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
theorem integrable_polar_transform (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hpolar : Measurable (fun x : ℝ × ℝ => Complex.polarCoord.symm x) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  refine ⟨(measurable_fst.mul (hm.comp hpolar)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he := Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal ‖f z‖)
  have hnorm :
      (∫⁻ x : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ‖x.1*f (Complex.polarCoord.symm x)‖)=
      ∫⁻ z : ℂ, ENNReal.ofReal ‖f z‖ := by
    rw [← he,polarCoord_target]
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro x hx
    change ENNReal.ofReal |x.1*f (Complex.polarCoord.symm x)| =
      ENNReal.ofReal x.1 * ENNReal.ofReal |f (Complex.polarCoord.symm x)|
    rw [abs_mul,abs_of_pos hx.1,ENNReal.ofReal_mul hx.1.le]
  rw [hnorm]
  exact (hasFiniteIntegral_iff_norm f).mp hi.hasFiniteIntegral
theorem integral_polar_angle_eq_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (Complex.polarCoord.symm (r,θ))) =
      2*Real.pi*circleAverage f 0 r := by
  simp_rw [polar_symm_circleMap]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he := ((periodic_circleMap 0 r).comp f).intervalIntegral_add_eq (-Real.pi) 0
  have hπ : -Real.pi+2*Real.pi=Real.pi := by ring
  simp only [hπ,zero_add,Function.comp_def] at he
  rw [he,circleAverage,smul_eq_mul]
  field_simp
theorem integral_complex_circleAverage (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    (∫ z : ℂ, f z) = ∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage f 0 r := by
  have ht := integrable_polar_transform f hm hi
  rw [← Complex.integral_comp_polarCoord_symm f,polarCoord_target]
  simp only [smul_eq_mul]
  have ht' : IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using ht
  have hprod := setIntegral_prod _ ht'
  simp only [← Measure.volume_eq_prod] at hprod
  rw [hprod]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (∫ θ in Ioo (-Real.pi) Real.pi, r*f (Complex.polarCoord.symm (r,θ))) = _
  rw [integral_const_mul,integral_polar_angle_eq_circleAverage]
  ring
end EHP
end
section
open Complex Real MeasureTheory Set Filter Metric
namespace EHP
theorem circleAverage_norm_indicator (f : ℂ → ℝ) (S : Set ℝ) (r : ℝ) (hr : 0 ≤ r) :
    circleAverage ((fun z : ℂ => ‖z‖) ⁻¹' S |>.indicator f) 0 r =
      S.indicator (fun t => circleAverage f 0 t) r := by
  classical
  by_cases hrs : r ∈ S
  · rw [Set.indicator_of_mem hrs]
    apply circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
    exact Set.indicator_of_mem (show z ∈ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
  · rw [Set.indicator_of_notMem hrs]
    calc
      _ = circleAverage (fun _ : ℂ => (0:ℝ)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
        exact Set.indicator_of_notMem (show z ∉ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
      _ = 0 := circleAverage_const 0 0 r
theorem integral_annulus_circleAverage (f : ℂ → ℝ) (hm : Measurable f)
    (a b : ℝ) (ha : 0 ≤ a)
    (hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo a b)) :
    (∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b, f z)=
      ∫ r in Ioo a b, 2*Real.pi*r*circleAverage f 0 r := by
  classical
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hind := integral_complex_circleAverage (S.indicator f)
    (hm.indicator hS) (hi.integrable_indicator hS)
  rw [integral_indicator hS] at hind
  rw [hind]
  have he : (∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage (S.indicator f) 0 r)=
      ∫ r in Ioi (0:ℝ), (Ioo a b).indicator
        (fun r => 2*Real.pi*r*circleAverage f 0 r) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [show circleAverage (S.indicator f) 0 r=
      (Ioo a b).indicator (fun t => circleAverage f 0 t) r from
        circleAverage_norm_indicator f (Ioo a b) r hr.le]
    by_cases hab : r ∈ Ioo a b <;> simp [Set.indicator,hab]
  rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
  have hsub : Ioo a b ⊆ Ioi (0:ℝ) := by intro r hr; exact ha.trans_lt hr.1
  rw [Set.inter_eq_left.mpr hsub]
end EHP
end
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem integral_closedBall_split_radius (f : ℂ → ℝ) (a T : ℝ) (haT : a ≤ T)
    (hi : IntegrableOn f (closedBall 0 T)) :
    (∫ z in closedBall (0:ℂ) T, f z) = (∫ z in closedBall (0:ℂ) a, f z)+
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T, f z := by
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hsub : S ⊆ closedBall 0 T := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr hz.2.le
  have hdis : Disjoint (closedBall (0:ℂ) a) S := by
    apply Set.disjoint_left.mpr
    intro z hz hzs
    exact (not_lt_of_ge (mem_closedBall_zero_iff.mp hz)) hzs.1
  have he : (fun z : ℂ => z ∈ closedBall (0:ℂ) T) =ᵐ[volume] (fun z : ℂ => z ∈ closedBall (0:ℂ) a ∪ S) := by
    filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0:ℂ) T)] with z hz
    have hn : ‖z‖≠T := by
      intro h
      exact hz (mem_sphere_zero_iff_norm.mpr h)
    apply propext
    change z ∈ closedBall (0:ℂ) T ↔ z ∈ (closedBall (0:ℂ) a : Set ℂ) ∪ S
    simp only [mem_closedBall_zero_iff,mem_union,S,mem_preimage,mem_Ioo]
    constructor
    · intro h
      by_cases hza : ‖z‖ ≤ a
      · exact Or.inl hza
      · exact Or.inr ⟨lt_of_not_ge hza,lt_of_le_of_ne h hn⟩
    · rintro (h | h)
      · exact h.trans haT
      · exact h.2.le
  calc
    _ = ∫ z in (closedBall (0:ℂ) a ∪ S : Set ℂ), f z := setIntegral_congr_set he
    _ = _ := setIntegral_union hdis hS
      (hi.mono_set (closedBall_subset_closedBall haT)) (hi.mono_set hsub)
end EHP
end
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace EHP
private theorem circleAverage_single_pole (a : ℂ) (r : ℝ) (ha : ‖a‖  <  r) :
    circleAverage (fun z : ℂ => z/(z-a)) 0 r=1 := by
  have hr := (norm_nonneg a).trans_lt ha
  rw [circleAverage_eq_circleIntegral hr.ne']
  have hk : (∮ z in C(0,r), (z-0)⁻¹ • (z/(z-a))) =
      ∮ z in C(0,r), (z-a)⁻¹ := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hzn := mem_sphere_zero_iff_norm.mp hz
    have hz₀ : z≠0 := norm_ne_zero_iff.mp (hzn.trans_ne hr.ne')
    simp [sub_zero,smul_eq_mul,div_eq_mul_inv,hz₀]
  rw [hk,circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr ha)]
  rw [smul_eq_mul]
  exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
theorem root_radial_projection_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (r : ℝ) (hr : 1  <  r) :
    circleAverage (fun z : ℂ => (z*(p.derivative.eval z/p.eval z)).re/‖z‖) 0 r =
      (p.natDegree:ℝ)/r := by
  have hr₀ : 0  <  r := by linarith
  let f (z : ℂ) := z*(p.derivative.eval z/p.eval z)
  have hnz (z : ℂ) (hz : z∈sphere 0 r) : p.eval z≠0 :=
    (polynomial_exterior_nonzero p hp hn ξ hξ hunit z
      (by rwa [mem_sphere_zero_iff_norm.mp hz])).1
  have hcont : ContinuousOn f (sphere 0 r) :=
    continuousOn_id.mul (p.derivative.continuous.continuousOn.div p.continuous.continuousOn hnz)
  have hmean : circleAverage f 0 r=(p.natDegree:ℂ) := by
    calc
      _ = circleAverage (fun z : ℂ => ∑ j, z/(z-ξ j)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        rw [abs_of_pos hr₀] at hz
        simpa only [f,mul_div_assoc] using root_enumeration_directional_logarithmic_derivative
          p ξ hξ z z (hnz z hz)
      _ = ∑ j, circleAverage (fun z : ℂ => z/(z-ξ j)) 0 r := by
        apply circleAverage_fun_sum
        intro j _
        apply ContinuousOn.circleIntegrable hr₀.le
        apply continuousOn_id.div (continuousOn_id.sub continuousOn_const)
        intro z hz
        change z - ξ j ≠ 0
        apply sub_ne_zero.mpr
        intro he
        have hnorm := mem_sphere_zero_iff_norm.mp hz
        rw [he] at hnorm
        exact ((hunit j).trans_lt hr).ne hnorm
      _ = _ := by simp only [circleAverage_single_pole _ r ((hunit _).trans_lt hr),
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hreal := Complex.reCLM.circleAverage_comp_comm (hcont.circleIntegrable hr₀.le)
  simp only [Function.comp_def,Complex.reCLM_apply,hmean,Complex.natCast_re] at hreal
  calc
    _ = circleAverage (fun z : ℂ => r⁻¹ • (f z).re) 0 r := by
      apply circleAverage_congr_sphere
      intro z hz
      rw [abs_of_pos hr₀] at hz
      change (f z).re / ‖z‖ = r⁻¹ • (f z).re
      rw [mem_sphere_zero_iff_norm.mp hz,div_eq_inv_mul,smul_eq_mul]
    _ = _ := by rw [circleAverage_fun_smul,hreal,smul_eq_mul,div_eq_inv_mul]
private theorem radial_projection_norm_bound (z v : ℂ) : |(z*v).re/‖z‖| ≤ ‖v‖ := by
  by_cases hz : z=0
  · simp [hz]
  · rw [abs_div,abs_of_nonneg (norm_nonneg z)]
    apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
    simpa only [norm_mul,mul_comm] using Complex.abs_re_le_norm (z*v)
theorem logDerivative_annulus_lower (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    2*Real.pi*(p.natDegree:ℝ)*(b-a) ≤ 
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b, ‖p.derivative.eval z/p.eval z‖ := by
  let V (z : ℂ) := p.derivative.eval z/p.eval z
  let f (z : ℂ) := (z*V z).re/‖z‖
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have him : Measurable f := by dsimp [f,V]; fun_prop
  have hi : IntegrableOn (fun z => ‖V z‖) S :=
    (integrable_logDerivative_norm_disk p hp.ne_zero 0 b (by linarith)).mono_set
      (fun _ hz => mem_closedBall_zero_iff.mpr hz.2.le)
  have hfi : IntegrableOn f S := hi.mono' him.aestronglyMeasurable
    (Eventually.of_forall (fun z => radial_projection_norm_bound z (V z)))
  have hproj := integral_annulus_circleAverage f him a b (by linarith) hfi
  have he : (∫ r in Ioo a b, 2*Real.pi*r*circleAverage f 0 r) =
      ∫ _r in Ioo a b, 2*Real.pi*(p.natDegree:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only [f,V]
    rw [root_radial_projection_mean p hp hn ξ hξ hunit r (ha.trans_lt hr.1)]
    field_simp [(by linarith [hr.1] : r≠0)]
  rw [he,setIntegral_const,Real.volume_real_Ioo_of_le hab,smul_eq_mul,mul_comm (b-a)] at hproj
  exact hproj.ge.trans (integral_mono_ae hfi hi
    (Eventually.of_forall (fun z => (le_abs_self _).trans (radial_projection_norm_bound z (V z)))))
end EHP
end
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace EHP
theorem weightedRootEnergy_le_of_disk_bounds {m : ℕ} (ξ : Fin m → ℂ) (B : ℝ)
    (hR : ∀ R : ℝ, 0  <  R →
      (∫ z in closedBall (0:ℂ) R, rootTriangleDefect ξ z)/Real.pi ≤ B) :
    weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal B := by
  have hglobal : (∫⁻ z : ℂ, ENNReal.ofReal (rootTriangleDefect ξ z)) ≤ 
      ENNReal.ofReal (Real.pi*B) := by
    let S : ℕ → Set ℂ := fun j => closedBall 0 ((j:ℝ)+1)
    have hcover : (⋃ j, S j)=univ := by
      apply eq_univ_of_forall
      intro z
      obtain ⟨j,hj⟩ := exists_nat_gt ‖z‖
      exact mem_iUnion.mpr ⟨j,mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hmono : Monotone S := by
      intro i j hij
      apply closedBall_subset_closedBall
      exact_mod_cast (Nat.add_le_add_right hij 1)
    rw [← setLIntegral_univ,← hcover,setLIntegral_iUnion_of_directed _ hmono.directed_le]
    apply iSup_le
    intro j
    have hj : 0  <  (j:ℝ)+1 := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (rootTriangleDefect_integrable_disk ξ 0 _ hj)
      (Eventually.of_forall (fun z => rootTriangleDefect_nonneg ξ z))]
    apply ENNReal.ofReal_le_ofReal
    have hh := (div_le_iff₀ Real.pi_pos).mp (hR _ hj)
    simpa only [mul_comm] using hh
  calc
    weightedRootEnergy ξ (fun _ => 1) =
        (ENNReal.ofReal Real.pi)⁻¹*(∫⁻ z : ℂ, ENNReal.ofReal (rootTriangleDefect ξ z)) := by
      simp only [weightedRootEnergy,weightedRootDefect_one]
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹*ENNReal.ofReal (Real.pi*B) := by gcongr
    _ = ENNReal.ofReal B := by
      rw [ENNReal.ofReal_mul Real.pi_pos.le,← mul_assoc,
        ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top,one_mul]
theorem integral_logDerivative_norm_disk_with_root_energy (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (a : ℝ) (ha : 1 ≤ a) :
    (∫ z in closedBall (0:ℂ) a, ‖p.derivative.eval z/p.eval z‖) +
      Real.pi*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤ 2*Real.pi*(p.natDegree:ℝ)*a := by
  let V (z : ℂ) := ‖p.derivative.eval z/p.eval z‖
  let J := 2*(p.natDegree:ℝ)*a-(∫ z in closedBall (0:ℂ) a, V z)/Real.pi
  have hpi := Real.pi_pos
  have hR (R : ℝ) (hR : 0  <  R) :
      (∫ z in closedBall (0:ℂ) R, rootTriangleDefect ξ z)/Real.pi ≤ J := by
    let T := max a R
    have haT : a ≤ T := le_max_left _ _
    have hRT : R ≤ T := le_max_right _ _
    have hT := hR.trans_le hRT
    have hmono := setIntegral_mono_set (rootTriangleDefect_integrable_disk ξ 0 T hT)
      (Eventually.of_forall (fun z => rootTriangleDefect_nonneg ξ z))
      (Eventually.of_forall (closedBall_subset_closedBall hRT))
    apply (div_le_div_of_nonneg_right hmono hpi.le).trans
    have hdisk := root_energy_disk_bound p hp.ne_zero ξ hξ T hT
    apply hdisk.trans
    change 2*(p.natDegree:ℝ)*T-(∫ z in closedBall (0:ℂ) T, V z)/Real.pi ≤ 
      2*(p.natDegree:ℝ)*a-(∫ z in closedBall (0:ℂ) a, V z)/Real.pi
    have hsplit := integral_closedBall_split_radius V a T haT
      (integrable_logDerivative_norm_disk p hp.ne_zero 0 T hT)
    have hann := logDerivative_annulus_lower p hp hn ξ hξ hunit a T ha haT
    change 2*Real.pi*(p.natDegree:ℝ)*(T-a) ≤ 
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T, V z at hann
    apply (mul_le_mul_iff_of_pos_right hpi).mp
    simp only [sub_mul,div_mul_cancel₀ _ hpi.ne']
    linarith only [hsplit,hann]
  have hnon : 0 ≤ ∫ z in closedBall (0:ℂ) 1, rootTriangleDefect ξ z :=
    integral_nonneg (fun z => rootTriangleDefect_nonneg ξ z)
  have hJ : 0 ≤ J := (div_nonneg hnon hpi.le).trans (hR 1 zero_lt_one)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (weightedRootEnergy_le_of_disk_bounds ξ J hR)
  rw [ENNReal.toReal_ofReal hJ] at he
  dsimp only [J] at he
  have hh := mul_le_mul_of_nonneg_right he hpi.le
  rw [sub_mul,div_mul_cancel₀ _ hpi.ne'] at hh
  change (∫ z in closedBall (0:ℂ) a, V z) + _ ≤ _
  linarith only [hh]
end EHP
end
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
def sampledBias (p : ℂ[X]) (k : ℕ) (ψ : ℝ) (z : ℂ) : ℝ :=
  ‖p.derivative.eval z/p.eval z‖*(2/Real.pi-sampledSine k
    (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))
def sampledLowerError (k : ℕ) : ℝ :=
  2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))
theorem sampledBias_average_of_modes (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ) (hk : 0  <  k) (ψ r C : ℝ) (hr : 1  <  r)
    (hmodes : ∀ q : ℕ, ‖circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤ C) :
    |circleAverage (sampledBias p k ψ) 0 r| ≤ sampledLowerError k*C := by
  have hs := polynomial_sampled_circle_fourier p hp hn ξ hξ hunit k hk ψ r hr
  have hc := (sampledSine_cosine_coefficient_sum k hk).mul_right C
  have hb := hs.norm_le_of_bounded hc (fun q => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sampled_cosine_coefficient_nonneg k q hk)]
    exact mul_le_mul_of_nonneg_left ((abs_re_phase_mul_le (q+1) ψ _).trans (hmodes q))
      (sampled_cosine_coefficient_nonneg k q hk))
  unfold sampledBias sampledLowerError
  simpa only [Real.norm_eq_abs] using hb
theorem exterior_power_integral_at (T : ℝ) (hT : 0  <  T) (n : ℕ) (hn : 0  <  n) :
    IntegrableOn (fun r : ℝ => (T/r)^(2*n)) (Ioi T) ∧
      (∫ r : ℝ in Ioi T, (T/r)^(2*n))=T/(2*(n:ℝ)-1) := by
  have he : radialLinearKernel T 1 (n-1)=(fun r : ℝ => (T/r)^(2*n)) := by
    ext r
    simp only [radialLinearKernel,sub_self,Real.rpow_zero,one_mul,show n-1+1=n by omega]
  have h := radialLinearKernel_integral T 1 T (n-1) hT (by norm_num)
  rw [he] at h
  refine ⟨h.1,?_⟩
  rw [h.2]
  simp [linearTailWeight,show n-1+1=n by omega,div_self hT.ne',div_eq_mul_inv]
theorem sampledBias_annulus_of_modes (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ) (hk : 0  <  k) (ψ T C S : ℝ)
    (hT : 1  <  T) (hC : 0 ≤ C) (hS : T ≤ S)
    (hmodes : ∀ r : ℝ, T ≤ r → ∀ q : ℕ,
      ‖circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤ 
      (p.natDegree:ℝ)/r*(C*(T/r)^(2*(p.natDegree+k)))) :
    |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, sampledBias p k ψ z)| ≤ 
      Real.pi*(p.natDegree:ℝ)*sampledLowerError k*C*T/(2*((p.natDegree+k:ℕ):ℝ)-1) := by
  let f := sampledBias p k ψ
  let E := fun r : ℝ => circleAverage f 0 r
  let D := Real.pi*(p.natDegree:ℝ)*sampledLowerError k*C
  let N := p.natDegree+k
  have hβ : 0 ≤ sampledLowerError k := sampledSine_lower_error_nonneg k hk
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hT₀ : 0  <  T := by linarith
  have hS₀ := hT₀.trans_le hS
  have hpow := exterior_power_integral_at T hT₀ N (by dsimp [N]; omega)
  have hiM : IntegrableOn (fun r : ℝ => D*(T/r)^(2*N)) (Ioi T) := hpow.1.const_mul D
  have hnM : 0 ≤ᵐ[volume.restrict (Ioi T)] (fun r : ℝ => D*(T/r)^(2*N)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₀ := hT₀.trans (show T  <  r from hr)
    positivity
  have hm : Measurable f := by
    dsimp only [f,sampledBias]
    apply Measurable.mul (by fun_prop)
    exact measurable_const.sub ((continuous_sampledSine k).measurable.comp (by fun_prop))
  have hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo T S) := by
    have h := ((sampled_interior_integrable p hp.ne_zero k hk ψ S hS₀).neg).mono_set
      (show (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S ⊆ closedBall 0 S from
        fun z hz => mem_closedBall_zero_iff.mpr hz.2.le)
    convert h using 1
    funext z
    simp only [f,sampledBias,Pi.neg_apply]; ring
  have hpolar : (1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, f z)=
      ∫ r in Ioo T S, Real.pi*r*E r := by
    rw [integral_annulus_circleAverage f hm T S hT₀.le hi,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by dsimp [E]; ring)
  have hsub : Ioo T S ⊆ Ioi T := fun _ h => h.1
  have hmeas : AEStronglyMeasurable (fun r : ℝ => Real.pi*r*E r) (volume.restrict (Ioo T S)) := by
    exact ((measurable_const.mul measurable_id).mul (measurable_sampled_circle_average p k ψ)).aestronglyMeasurable
  have hbound : ∀ᵐ r : ℝ ∂volume.restrict (Ioo T S), ‖Real.pi*r*E r‖ ≤ D*(T/r)^(2*N) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hTr : T  <  r := hr.1
    have hr₀ := hT₀.trans hTr
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos Real.pi_pos hr₀)]
    have hh := sampledBias_average_of_modes p hp hn ξ hξ hunit k hk ψ r _
      (hT.trans hTr) (hmodes r hTr.le)
    apply (mul_le_mul_of_nonneg_left hh (mul_pos Real.pi_pos hr₀).le).trans_eq
    dsimp only [D,N]
    field_simp
  have hmaj := hiM.mono_set hsub
  have hlocal := hmaj.mono' hmeas hbound
  rw [show sampledBias p k ψ=f by rfl,hpolar]
  calc
    _ ≤ ∫ r in Ioo T S, ‖Real.pi*r*E r‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun r : ℝ => Real.pi*r*E r) (μ:=volume.restrict (Ioo T S))
    _ ≤ ∫ r in Ioo T S, D*(T/r)^(2*N) := integral_mono_ae hlocal.norm hmaj hbound
    _ ≤ ∫ r in Ioi T, D*(T/r)^(2*N) :=
      setIntegral_mono_set hiM hnM (Eventually.of_forall (fun _ h => hsub h))
    _ = _ := by rw [integral_const_mul,hpow.2]; dsimp only [D,N]; ring
end EHP
end
section
open Finset
namespace EHP.Certificates
def samplingFactorLower (k : ℕ) : ℚ :=
  1/(1-(samplingPiLower/(2*(k:ℚ)))^2/6+(samplingAngleUpper k)^4/120)
def rationalContourSamplingUpper (n k : ℕ) (T ρ : ℚ) : ℚ :=
  samplingPiUpper*((n-k:ℕ):ℚ)*T*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
      (2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))*
        ρ/(2*(n:ℚ)-1))
def descentDiskRate (n k : ℕ) : ℚ :=
  (2*(5/4:ℚ))^k*(17/12:ℚ)^(n-k)/
    (((999/1000:ℚ)*(3/2))^(2*n)*(179/200:ℚ)^(n-k))
def diskSamplingUpper (n k : ℕ) : ℚ :=
  rationalContourSamplingUpper n k (3/2) (descentDiskRate n k)
namespace DescentRadiusBand
end DescentRadiusBand
end EHP.Certificates
end
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace EHP
def sampledEnergyFactor (k : ℕ) : ℝ :=
  Real.pi / (2*((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))
theorem sampledEnergyFactor_eq (k : ℕ) :
    sampledEnergyFactor k =
      1+Real.pi/2*(1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi) := by
  let s := (k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))
  change Real.pi/(2*s) = 1 + Real.pi/2*(1/s-2/Real.pi)
  rw [mul_sub,show Real.pi/2*(2/Real.pi)=1 by field_simp]
  ring
def sampledUpperError (k : ℕ) : ℝ :=
  1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi
theorem sampled_inner_disk_energy (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ) (hk : 0  <  k) (ψ a₀ : ℝ) (ha₀ : 1 ≤ a₀) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) a₀, ‖p.derivative.eval z/p.eval z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ 
      Real.pi*(p.natDegree:ℝ)*a₀*sampledUpperError k -
        Real.pi/2*sampledUpperError k*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  let U := (weightedRootEnergy ξ (fun _ => 1)).toReal
  let α := sampledUpperError k
  let V (z : ℂ) := p.derivative.eval z/p.eval z
  have hα : 0 ≤ α := sampledSine_upper_error_nonneg k hk
  have hi := sampled_interior_integrable p hp.ne_zero k hk ψ a₀ (by linarith)
  have hV := integrable_logDerivative_norm_disk p hp.ne_zero 0 a₀ (by linarith)
  have hm : (∫ z in closedBall (0:ℂ) a₀, ‖V z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(V z).arg)-2/Real.pi)) ≤ 
      ∫ z in closedBall (0:ℂ) a₀, ‖V z‖*α := by
    apply integral_mono_ae hi (hV.mul_const α)
    exact Eventually.of_forall (fun z => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (sampledSine_bounds k hk _).2 _) (norm_nonneg _))
  rw [integral_mul_const] at hm
  have hcorr := integral_logDerivative_norm_disk_with_root_energy p hp hn ξ hξ hunit a₀ ha₀
  change (∫ z in closedBall (0:ℂ) a₀, ‖V z‖) + Real.pi*U ≤ _ at hcorr
  change (1/2:ℝ)*_ ≤ Real.pi*(p.natDegree:ℝ)*a₀*α-Real.pi/2*α*U
  linarith only [hm,mul_le_mul_of_nonneg_right hcorr hα]
end EHP
end
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped ENNReal
namespace EHP
def sampledContourError (m k : ℕ) (T ρ : ℝ) : ℝ :=
  Real.pi*(m:ℝ)*T*(sampledUpperError k+sampledLowerError k*ρ/(2*((m+k:ℕ):ℝ)-1))
end EHP
end
section
namespace EHP
open Certificates
theorem sampled_trig_error_enclosures (k : ℕ) (hk : 2 ≤ k)
    (hsin : 0 < samplingSinLower k) (hcos : 0 ≤ samplingCosLower k) :
    let K := (k:ℝ)
    let x := Real.pi/(2*K)
    (1/(K*Real.sin x)-2/Real.pi ≤ 1/(K*(samplingSinLower k:ℝ))-2/(samplingPiUpper:ℝ)) ∧
    (2/Real.pi-Real.cos x/(K*Real.sin x) ≤ 
      2/(samplingPiLower:ℝ)-(samplingCosLower k:ℝ)/(K*(samplingAngleUpper k:ℝ))) := by
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  let y := (samplingAngleUpper k:ℝ)
  let lo := (samplingPiLower:ℝ)
  let hi := (samplingPiUpper:ℝ)
  have hpiL : lo ≤ Real.pi := by norm_num [lo,samplingPiLower]; linarith only [Real.pi_gt_d20]
  have hpiU : Real.pi ≤ hi := by norm_num [hi,samplingPiUpper]; linarith only [Real.pi_lt_d20]
  have hhi : 0 < hi := Real.pi_pos.trans_le hpiU
  have hlo : 0 < lo := by norm_num [lo,samplingPiLower]
  have hK : 0 < K := by dsimp [K]; exact_mod_cast (by omega : 0 < k)
  have hden : 0 < 2*K := by positivity
  have hy : y=hi/(2*K) := by simp [y,hi,K,samplingAngleUpper]
  have hx : 0 < x := by dsimp [x]; positivity
  have hxy : x ≤ y := by rw [hy]; exact div_le_div_of_nonneg_right hpiU hden.le
  have hlx : lo/(2*K) ≤ x := div_le_div_of_nonneg_right hpiL hden.le
  have hbot : (samplingSinLower k:ℝ) ≤ Real.sin x := by
    have h := Real.sin_ge_sub_cube hx.le
    have hrepr : (samplingSinLower k:ℝ)=lo/(2*K)-y^3/6 := by simp [lo,K,y,samplingSinLower]
    rw [hrepr]
    linarith only [h,hlx,pow_le_pow_left₀ hx.le hxy 3]
  have htop : Real.sin x ≤ y := (Real.sin_le hx.le).trans hxy
  have hc : (samplingCosLower k:ℝ) ≤ Real.cos x := by
    have hrepr : (samplingCosLower k:ℝ)=1-y^2/2 := by simp [y,samplingCosLower]
    rw [hrepr]
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=x),pow_le_pow_left₀ hx.le hxy 2]
  have hA := mul_pos hK ((Rat.cast_pos (K:=ℝ)).mpr hsin)
  have hlow := mul_le_mul_of_nonneg_left hbot hK.le
  have hhigh := mul_le_mul_of_nonneg_left htop hK.le
  have hAs := hA.trans_le hlow
  have hα : 1/(K*Real.sin x)-2/Real.pi ≤ 1/(K*(samplingSinLower k:ℝ))-2/hi :=
    sub_le_sub (one_div_le_one_div_of_le hA hlow)
      (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpiU)
  have hβ : 2/Real.pi-Real.cos x/(K*Real.sin x) ≤ 2/lo-(samplingCosLower k:ℝ)/(K*y) := by
    apply sub_le_sub (div_le_div_of_nonneg_left (by norm_num) hlo hpiL)
    exact (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hcos) hAs hhigh).trans
      (div_le_div_of_nonneg_right hc hAs.le)
  exact ⟨hα,hβ⟩
end EHP
end
section
namespace EHP
open Certificates
theorem samplingFactorLower_le (k : ℕ) (hk : 2 ≤ k) :
    (samplingFactorLower k:ℝ) ≤ sampledEnergyFactor k := by
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  let lo := (samplingPiLower:ℝ)/(2*K)
  let hi := (samplingAngleUpper k:ℝ)
  let A := 1-lo^2/6+hi^4/120
  have hK : (2:ℝ) ≤ K := by dsimp [K]; exact_mod_cast hk
  have hden : 0  <  2*K := by linarith
  have hx : 0  <  x := div_pos Real.pi_pos hden
  have hsin : 0  <  Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx
    (div_lt_self Real.pi_pos (by linarith : 1  <  2*K))
  have hlx : lo ≤ x := div_le_div_of_nonneg_right
    (by norm_num [samplingPiLower]; linarith only [Real.pi_gt_d20]) hden.le
  have hlo : 0 ≤ lo := div_nonneg (by norm_num [samplingPiLower]) hden.le
  have hhi : hi=(samplingPiUpper:ℝ)/(2*K) := by simp [hi,K,samplingAngleUpper]
  have hxh : x ≤ hi := by
    rw [hhi]
    exact div_le_div_of_nonneg_right (by norm_num [samplingPiUpper]; linarith only [Real.pi_lt_d20]) hden.le
  have ht := (abs_le.mp (sinTaylor_error 4 x)).2
  have htay : sinTaylor 4 x=x-x^3/6 := by
    norm_num [sinTaylor,Finset.sum_range_succ,trigZeroCoeff,Nat.factorial]
    <;> ring
  rw [htay,abs_of_pos hx] at ht
  norm_num [Nat.factorial] at ht
  have hv : Real.sin x ≤ x*(1-x^2/6+x^4/120) := by linarith only [ht]
  have hquad : 1-x^2/6+x^4/120 ≤ A := by
    dsimp only [A]
    linarith only [pow_le_pow_left₀ hlo hlx 2,pow_le_pow_left₀ hx.le hxh 4]
  have hupper := hv.trans (mul_le_mul_of_nonneg_left hquad hx.le)
  have hA : 0  <  A := pos_of_mul_pos_right (hsin.trans_le hupper) hx.le
  have hrepr : sampledEnergyFactor k=x/Real.sin x := by
    unfold sampledEnergyFactor
    change Real.pi/(2*(K*Real.sin x))=(Real.pi/(2*K))/Real.sin x
    ring
  rw [hrepr]
  have hr : (samplingFactorLower k:ℝ)=1/A := by
    simp [samplingFactorLower,A,hi,lo,K]
  rw [hr]
  exact (div_le_div_iff₀ hA hsin).mpr (by simpa only [one_mul] using hupper)
end EHP
end
section
open Polynomial
namespace EHP
open Certificates
theorem rational_contour_sampling_bound (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n)
    (hsin : 0 < samplingSinLower k) (hcos : 0 ≤ samplingCosLower k) (T ρ : ℚ)
    (hT : 0 ≤ T) (hρ : 0 ≤ ρ) :
    sampledContourError (n-k) k T ρ ≤ (rationalContourSamplingUpper n k T ρ:ℝ) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hden : 0 ≤ 2*(n:ℝ)-1 := by linarith
  have hrate : 0 ≤ (ρ:ℝ) := by exact_mod_cast hρ
  have hTr : 0 ≤ (T:ℝ) := by exact_mod_cast hT
  obtain ⟨ha,hb⟩ := sampled_trig_error_enclosures k hk hsin hcos
  have hsum := add_le_add ha (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hrate) hden)
  have hsum₀ := add_nonneg (sampledSine_upper_error_nonneg k (by omega)) (div_nonneg
    (mul_nonneg (sampledSine_lower_error_nonneg k (by omega)) hrate) hden)
  have hpi : Real.pi ≤ (samplingPiUpper:ℝ) := by norm_num [samplingPiUpper]; linarith only [Real.pi_lt_d20]
  unfold sampledContourError rationalContourSamplingUpper
  rw [Nat.sub_add_cancel hkn.le]
  push_cast
  have hpU : 0 ≤ (samplingPiUpper:ℝ) := Real.pi_pos.le.trans hpi
  apply mul_le_mul _ hsum hsum₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg _)) hTr
end EHP
end
namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
open Certificates
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1) = 0
theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]
theorem sampled_bias_exterior_modes {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ m) (hd : p.natDegree = m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0  <  k) (ψ T ρ : ℝ) (hT : 1  <  T) (hT₂ : T ≤ 2) (hρ : 0 ≤ ρ)
    (hmodes : (∑ j, ξ j)=0 → ∀ r, T ≤ r → ∀ q : ℕ,
      ‖Real.circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤ 
      (m:ℝ)/r*(ρ*(T/r)^(2*(m+k)))) (S : ℝ) (hS : 2 ≤ S) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, ‖p.derivative.eval z/p.eval z‖*
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ 
      sampledContourError m k T ρ -
      (Real.pi/2*sampledUpperError k)*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  subst m
  let U := (weightedRootEnergy ξ (fun _ => 1)).toReal
  let Z := Real.pi/2*sampledUpperError k*U
  let K := sampledContourError p.natDegree k T ρ
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*(sampledSine k
    (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)
  have hcent : ∑ j, ξ j=0 := by
    have h := (isCentered_iff_sum_roots p hp (by omega)).mp hc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hneg : sampledBias p k ψ = -f := by
    funext z
    simp only [sampledBias,f,Pi.neg_apply]
    ring
  have hinner := sampled_inner_disk_energy p hp (by omega) ξ hξ hunit k hk ψ T hT.le
  change (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, f z) ≤ 
    Real.pi*(p.natDegree:ℝ)*T*sampledUpperError k-Z at hinner
  have hTS := hT₂.trans hS
  have hext := sampledBias_annulus_of_modes p hp (by omega) ξ hξ hunit k hk ψ T
    ρ S hT hρ hTS (hmodes hcent)
  rw [hneg] at hext
  change |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, -f z)| ≤ _ at hext
  rw [integral_neg,mul_neg,abs_neg] at hext
  change (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, f z) ≤ K-Z
  rw [integral_closedBall_split_radius f T S hTS
    (sampled_interior_integrable p hp.ne_zero k hk ψ S (by linarith)),mul_add]
  apply (add_le_add hinner ((le_abs_self _).trans hext)).trans_eq
  dsimp only [K,sampledContourError]
  ring
end
end EHP
namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
open Certificates
theorem sampled_bias_disk {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 2 ≤ k) (ψ : ℝ) (sample gain : ℚ)
    (hsin : 0 < samplingSinLower k) (hcos : 0 ≤ samplingCosLower k)
    (hrate : descentDiskRate (m+k) k ≤ 1) (hsample : diskSamplingUpper (m+k) k ≤ sample)
    (hgain : gain ≤ samplingFactorLower k) (S : ℝ) (hS : 2 ≤ S) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, ‖p.derivative.eval z/p.eval z‖*
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤
      (sample:ℝ)-((gain:ℝ)-1)*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  subst m
  let ρ := descentDiskRate (p.natDegree+k) k
  have hrepr : (ρ:ℝ)=diskContourRate p.natDegree k (999/1000) (3/2) (5/4) (179/200) := by
    unfold ρ descentDiskRate diskContourRate
    push_cast
    rw [Nat.add_sub_cancel]
  have hρr : 0≤(ρ:ℝ) := by
    rw [hrepr]
    apply diskContourRate_nonneg <;> norm_num
  have he := sampled_bias_exterior_modes p hp hn rfl hc ξ hξ hunit k (by omega) ψ
    (3/2) (ρ:ℝ) (by norm_num) (by norm_num) hρr (fun hcent x hx q => by
      rw [hrepr]
      exact disk_polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit hcent k (q+1)
        (by omega) (by omega) (999/1000) (3/2) x (89/200) (5/4) (179/200)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [←hrepr]; exact_mod_cast hrate)) S hS
  have herr := rational_contour_sampling_bound (p.natDegree+k) k hk (by omega) hsin hcos (3/2) ρ
      (by norm_num) (by exact_mod_cast hρr)
  rw [Nat.add_sub_cancel] at herr
  have hupp : sampledContourError p.natDegree k (3/2) (ρ:ℝ) ≤ (sample:ℝ) := by
    exact (by simpa only [diskSamplingUpper, ρ, Rat.cast_div, Rat.cast_ofNat] using herr :
      sampledContourError p.natDegree k (3/2) (ρ:ℝ) ≤ (diskSamplingUpper (p.natDegree+k) k:ℝ)).trans
        ((Rat.cast_le (K:=ℝ)).mpr hsample)
  have hg := ((Rat.cast_le (K:=ℝ)).mpr hgain).trans (samplingFactorLower_le k hk)
  rw [sampledEnergyFactor_eq] at hg
  have hgg : (gain:ℝ)-1 ≤ Real.pi/2*sampledUpperError k := by
    change (gain:ℝ) ≤ 1+Real.pi/2*sampledUpperError k at hg
    linarith only [hg]
  exact he.trans (sub_le_sub hupp (mul_le_mul_of_nonneg_right hgg ENNReal.toReal_nonneg))
end
end EHP
namespace EHP
noncomputable section
open Polynomial Complex Real MeasureTheory Filter Set Metric Finset
open scoped Topology ComplexConjugate
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
theorem rootResolvent_ratio_bounds {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r  <  1) (ht : ‖t‖ ≤ r) :
    ‖rootResolvent ξ t ^ k / rootProduct ξ t‖ ≤ (1-r)⁻¹ ^ (m+k) ∧
    ‖rootProduct ξ t / rootResolvent ξ t ^ k‖ ≤ (1+r) ^ (m+k) := by
  have hA := rootResolvent_norm_bounds hm ξ hξ t r hr hr1 ht
  have hB := rootProduct_bounds ξ hξ t r hr hr1 ht
  have hminus : 0  <  1-r := by linarith
  have hplus : 0  <  1+r := by positivity
  have hAp : 0  <  ‖rootResolvent ξ t‖ := (by positivity : 0  <  1/(1+r)).trans_le hA.1
  have hBp : 0  <  ‖rootProduct ξ t‖ := (pow_pos hminus m).trans_le hB.1
  simp only [norm_div,norm_pow]
  constructor
  · calc
      ‖rootResolvent ξ t‖^k / ‖rootProduct ξ t‖
 ≤ (1/(1-r))^k / (1-r)^m := by
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hA.2 k)
          (pow_pos hminus m) hB.1
      _ = (1-r)⁻¹^(m+k) := by rw [one_div,pow_add,div_eq_mul_inv,inv_pow]; ring
  · calc
      ‖rootProduct ξ t‖ / ‖rootResolvent ξ t‖^k
 ≤ (1+r)^m / (1/(1+r))^k := by
        exact div_le_div₀ (by positivity) hB.2 (pow_pos (by positivity) k)
          (pow_le_pow_left₀ (by positivity) hA.1 k)
      _ = (1+r)^(m+k) := by rw [one_div,inv_pow,div_inv_eq_mul,pow_add]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
theorem exterior_modes_norm_bounds {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ) (k q : ℕ)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r  <  1) (ht : ‖t‖ ≤ r) :
    ‖exteriorModePlus ξ H k q t‖ ≤ ‖H t‖ * ((1-r)⁻¹ ^ (m+k))^q ∧
    ‖exteriorModeMinus ξ H k q t‖ ≤ ‖H t‖ * ((1+r) ^ (m+k))^q := by
  have hb := rootResolvent_ratio_bounds hm ξ hξ k t r hr hr1 ht
  simp only [exteriorModePlus,exteriorModeMinus,norm_mul,norm_pow]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.1 q) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.2 q) (norm_nonneg _)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_annulus {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ)
    (r : ℝ) (hr : 2 ≤ r) :
    ∀ w ∈ closedBall (0 : ℂ) ((9/10:ℝ)*r) \ ball 0 1,
      AnalyticAt ℂ (exteriorModeKernel ξ H k q r) w := by
  intro w hw
  have hlo : 1 ≤ ‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
  have hup : ‖w‖ ≤ (9/10:ℝ)*r := mem_closedBall_zero_iff.mp hw.1
  apply exteriorModeKernel_analytic hm ξ hξ H hH k q r (by linarith) w
  constructor
  · have : 1/r  <  1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  · linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
theorem rootResolvent_sqrt_pair_bound {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (t u : ℂ) (ht : ‖t‖ ≤ 5/18) (hu : ‖u‖ ≤ 9/10) :
    ‖H t‖*‖H u‖ ≤ 4 := by
  have ht1 : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hu1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have h₁ := (rootResolvent_norm_bounds hm ξ hξ t (5/18) (by norm_num) (by norm_num) ht).2
  have h₂ := (rootResolvent_norm_bounds hm ξ hξ u (9/10) (by norm_num) (by norm_num) hu).2
  rw [← hH t ht1] at h₁
  rw [← hH u hu1] at h₂
  norm_num at h₁ h₂
  have hs : (‖H t‖*‖H u‖)^2 ≤ (18/13:ℝ)*10 := by
    rw [mul_pow]
    exact mul_le_mul h₁ h₂ (sq_nonneg _) (by norm_num)
  nlinarith [mul_nonneg (norm_nonneg (H t)) (norm_nonneg (H u))]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_sphere_bound {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) (w : ℂ)
    (hw : ‖w‖=(9/10:ℝ)*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤ 
      4*((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
  have hr0 : 0  <  r := by linarith
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hden : 0  <  (9/10:ℝ)*r^2 := by positivity
  let a : ℝ := 1/((9/10:ℝ)*r^2)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha5 : a ≤ 5/18 := by
    dsimp [a]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have ha1 : a  <  1 := by linarith
  have ht : ‖((r:ℂ)*w)⁻¹‖=a := by
    simp only [norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw,a]
    ring
  have hu : ‖conj (w/(r:ℂ))‖=(9/10:ℝ) := by
    rw [norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw]
    field_simp
  have hplus := (exterior_modes_norm_bounds hm ξ hξ H k q ((r*w)⁻¹) a
    ha0 ha1 ht.le).1
  have hminus := (exterior_modes_norm_bounds hm ξ hξ H k q (conj (w/r)) (9/10)
    (by norm_num) (by norm_num) hu.le).2
  have hpair := rootResolvent_sqrt_pair_bound hm ξ hξ H hH ((r*w)⁻¹) (conj (w/r))
    (ht.le.trans ha5) hu.le
  have hfactors :
      ‖exteriorModePlus ξ H k q ((r*w)⁻¹)‖ *
        ‖exteriorModeMinus ξ H k q (conj (w/r))‖ ≤ 
      4 * (((1-a)⁻¹)^((m+k)*q) * (1+(9/10:ℝ))^((m+k)*q)) := by
    calc
      _ ≤ (‖H ((r*w)⁻¹)‖*((1-a)⁻¹^(m+k))^q) *
          (‖H (conj (w/r))‖*((1+(9/10:ℝ))^(m+k))^q) :=
        mul_le_mul hplus hminus (norm_nonneg _) (by positivity)
      _ = (‖H ((r*w)⁻¹)‖*‖H (conj (w/r))‖) *
          (((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q)) := by
        simp only [pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpair (by positivity)
  have halgebra :
      (((9/10:ℝ)*r)^(2*(m+k)*q))⁻¹ *
        (((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q)) =
      ((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
    rw [Nat.mul_assoc 2 (m+k) q,pow_mul,← inv_pow,← mul_pow,← mul_pow]
    congr 1
    dsimp [a]
    field_simp
  unfold exteriorModeKernel
  rw [norm_mul,norm_mul,norm_inv,norm_pow,norm_conj,hw,mul_assoc]
  calc
    _ ≤ (((9/10:ℝ)*r)^(2*(m+k)*q))⁻¹ *
        (4*(((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q))) :=
      mul_le_mul_of_nonneg_left hfactors (by positivity)
    _ = _ := by rw [← mul_assoc,mul_comm _ 4,mul_assoc,halgebra]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_average_bound {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (exteriorModeKernel ξ H k q r) 0 1‖ ≤ 
      4*((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
  apply circleAverage_annulus_bound _ ((9/10:ℝ)*r) _ (by linarith)
    (exteriorModeKernel_annulus hm ξ hξ H hHa k q r hr)
  intro w hw
  exact exteriorModeKernel_sphere_bound hm ξ hξ H hH k q r hr w
    (mem_sphere_zero_iff_norm.mp hw)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
theorem exterior_mode_scalar_decay (r : ℝ) (hr : 2 ≤ r) :
    (1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)) ≤ (95/117:ℝ)*(2/r)^2 := by
  have hr0 : 0  <  r := by linarith
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hd : 0  <  (9/10:ℝ)^2*r^2-(9/10:ℝ) := by nlinarith
  apply (div_le_iff₀ hd).mpr
  rw [div_pow]
  field_simp
  nlinarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_average_decay {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (exteriorModeKernel ξ H k q r) 0 1‖ ≤ 
      4*((95/117:ℝ)*(2/r)^2)^((m+k)*q) := by
  apply (exteriorModeKernel_average_bound hm ξ hξ H hHa hH k q r hr).trans
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hd : 0  <  (9/10:ℝ)^2*r^2-(9/10:ℝ) := by nlinarith
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by positivity)
    (exterior_mode_scalar_decay r hr) _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
theorem polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤ 
      4*(p.natDegree:ℝ)/r*((95/117:ℝ)*(2/r)^2)^((p.natDegree+k)*q) := by
  obtain ⟨H,hH0,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hHnorm : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖ :=
    fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hHnorm k q r (by linarith),
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ r)]
  calc
    _ ≤ ((p.natDegree:ℝ)/r)*(4*((95/117:ℝ)*(2/r)^2)^((p.natDegree+k)*q)) :=
      mul_le_mul_of_nonneg_left (exteriorModeKernel_average_decay hn ξ hunit H hHa hHnorm k q r hr)
        (by positivity)
    _ = _ := by ring
end
end EHP
namespace EHP.Certificates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
def samplingUpper (n k : ℕ) : ℚ :=
  2*samplingPiUpper*((n-k:ℕ):ℚ)*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
    4*(2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))/
      (2*(n:ℚ)-1)*(95/117:ℚ)^n)
end EHP.Certificates
namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
open Certificates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
theorem sampled_bias_default {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) (ψ : ℝ) (sample gain : ℚ)
    (hsin : 0  <  samplingSinLower k) (hcos : 0 ≤ samplingCosLower k)
    (hsample : samplingUpper (m+k) k ≤ sample)
    (hgain : gain ≤ samplingFactorLower k) (S : ℝ) (hS : 2 ≤ S) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, ‖p.derivative.eval z/p.eval z‖*
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ 
      (sample:ℝ)-((gain:ℝ)-1)*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  subst m
  let ρ : ℚ := 4*(95/117)^(p.natDegree+k)
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρr : 0 ≤ (ρ:ℝ) := by exact_mod_cast hρ
  have he := sampled_bias_exterior_modes p hp hn rfl hc ξ hξ hunit k (by omega) ψ
    2 (ρ:ℝ) (by norm_num) (by norm_num) hρr (fun _ r hr q => by
      have h := polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit k (q+1) r hr
      let x : ℝ := (95/117)*(2/r)^2
      have hx : 0 ≤ x := by dsimp only [x]; positivity
      have hx1 : x ≤ 1 := by
        dsimp only [x]
        exact mul_le_one₀ (by norm_num) (by positivity)
          (pow_le_one₀ (by positivity) ((div_le_one (by linarith : 0 < r)).mpr hr))
      have hpw : x^((p.natDegree+k)*(q+1)) ≤ x^(p.natDegree+k) := by
        rw [pow_mul]
        exact pow_le_of_le_one (pow_nonneg hx _) (pow_le_one₀ hx hx1) (by omega)
      calc
        _ ≤ 4*(p.natDegree:ℝ)/r*x^(p.natDegree+k) :=
          h.trans (mul_le_mul_of_nonneg_left hpw (by positivity))
        _ = _ := by
          dsimp only [x,ρ]
          push_cast
          rw [mul_pow,←pow_mul]
          ring) S hS
  have herr := rational_contour_sampling_bound (p.natDegree+k) k hk (by omega) hsin hcos 2 ρ
      (by norm_num) hρ
  rw [Nat.add_sub_cancel] at herr
  have hupp : sampledContourError p.natDegree k 2 (ρ:ℝ) ≤ (sample:ℝ) := by
    have hrepr : rationalContourSamplingUpper (p.natDegree+k) k 2 ρ = samplingUpper (p.natDegree+k) k := by
      unfold rationalContourSamplingUpper samplingUpper ρ
      ring
    rw [hrepr, Rat.cast_ofNat] at herr
    exact herr.trans ((Rat.cast_le (K:=ℝ)).mpr hsample)
  have hg := ((Rat.cast_le (K:=ℝ)).mpr hgain).trans (samplingFactorLower_le k hk)
  rw [sampledEnergyFactor_eq] at hg
  have hgg : (gain:ℝ)-1 ≤ Real.pi/2*sampledUpperError k := by
    change (gain:ℝ) ≤ 1+Real.pi/2*sampledUpperError k at hg
    linarith only [hg]
  exact he.trans (sub_le_sub hupp (mul_le_mul_of_nonneg_right hgg ENNReal.toReal_nonneg))
end
end EHP
open EHP EHP.Certificates Polynomial MeasureTheory Filter Set Metric Finset
open scoped ENNReal Topology
open Polynomial MeasureTheory Filter Set Finset Metric
open scoped ENNReal NNReal Topology BigOperators

def H2_prop : Prop :=
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let S := fun (k : ℕ) (v : ℝ) => (∑ j ∈ Finset.range k, |Real.sin ((v+(j:ℝ)*Real.pi)/(k:ℝ))|)/(k:ℝ)
  let B := fun (q : ℂ[X]) (k : ℕ) (ψ T : ℝ) => (1/2:ℝ) * (∫ z in Metric.closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖ * (S k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg)-2/Real.pi))
  ∀ k : ℕ, 2 ≤ k → k ≤ 8 →
      let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
      ∀ q : ℂ[X], q.Monic → q.natDegree=13-k → q.coeff (13-k-1)=0 →
      ∀ ξ : Fin (13-k) → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots →
        (∀ i, ‖ξ i‖ ≤ 1) → ∀ ψ : ℝ, ∀ T : ℝ, 2 ≤ T →
        B q k ψ T ≤ ((sample[k]?.getD 0:ℚ):ℝ) - (((gain[k]?.getD 0:ℚ):ℝ)-1)*(E (13-k) ξ).toReal
set_option maxHeartbeats 4000000 in
theorem h2_proof : H2_prop := by
  dsimp only [H2_prop]
  intro k hk hkn q hq hd hc ξ hξ hunit ψ T hT
  let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000]
  let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
  have hsin : 0 < samplingSinLower k := by interval_cases k <;> decide +kernel
  have hcos : 0 ≤ samplingCosLower k := by interval_cases k <;> decide +kernel
  have hsample : samplingUpper (13-k+k) k ≤ sample[k]?.getD 0 := by interval_cases k <;> decide +kernel
  have hg : gain[k]?.getD 0 ≤ samplingFactorLower k := by interval_cases k <;> decide +kernel
  have h := sampled_bias_default q hq (by omega : 2≤13-k) hd
    (by simpa only [IsCentered, hd] using hc) ξ hξ hunit k hk ψ
    (sample[k]?.getD 0) (gain[k]?.getD 0) hsin hcos hsample hg T hT
  simpa only [sampledSine, weightedRootEnergy, weightedRootDefect_one, rootTriangleDefect, sample, gain] using h
end
end BundlePart2

section
open Polynomial MeasureTheory Filter Set Finset Metric
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  have hb := GolfBP1Wrap.h1_proof
  have he := BundlePart2.h2_proof
  dsimp only [OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1]
  intro F hF hd hc w u hu hl k hk hkn
  let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000]
  let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  have hU : ∀ q : ℂ[X], q.Monic → q.natDegree=13-k → q.coeff (13-k-1)=0 →
      ∀ η : Fin (13-k) → ℂ, (List.ofFn η : Multiset ℂ)=q.roots → (∀ i, ‖η i‖ ≤ 1) → ∀ ψ : ℝ,
      ENNReal.ofReal ((gain[k]?.getD 0:ℚ):ℝ) * E (13-k) η ≤
        D (13-k) q k ψ + ENNReal.ofReal ((sample[k]?.getD 0:ℚ):ℝ) := by
    intro q hq hqd hqc η hη hηu ψ
    let A := ((gain[k]?.getD 0 : ℚ):ℝ)
    let B := ((sample[k]?.getD 0 : ℚ):ℝ)
    have hA : 0 ≤ A := by dsimp only [A, gain]; interval_cases k <;> norm_num
    have hB : 0 ≤ B := by dsimp only [B, sample]; interval_cases k <;> norm_num
    let U := E (13-k) η
    let V := D (13-k) q k ψ
    let K := B - (A-1)*U.toReal
    obtain ⟨hU0,hnon⟩ := hb (13-k) k (by omega) (by omega) q hq hqd hqc η hη hηu ψ K
      (he k hk hkn q hq hqd hqc η hη hηu ψ)
    change U ≤ ENNReal.ofReal (V.toReal+K) at hU0
    change 0 ≤ V.toReal+K at hnon
    have hfin : U ≠ ⊤ := ne_of_lt (hU0.trans_lt ENNReal.ofReal_lt_top)
    have hu0 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU0
    rw [ENNReal.toReal_ofReal hnon] at hu0
    have hr : A * U.toReal ≤ V.toReal+B := by dsimp only [K] at hu0; linarith
    change ENNReal.ofReal A * U ≤ V + ENNReal.ofReal B
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hA]
    calc _ ≤ ENNReal.ofReal (V.toReal+B) := ENNReal.ofReal_le_ofReal hr
         _ = ENNReal.ofReal V.toReal + ENNReal.ofReal B := ENNReal.ofReal_add ENNReal.toReal_nonneg hB
         _ ≤ _ := add_le_add_left ENNReal.ofReal_toReal_le _
  let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
  have hD : D (13-k) G k u.arg ≤ ENNReal.ofReal (827/1000:ℝ) :=
    (GolfSampWrap.samp_bound F hF hd hc w u hu k hk hkn).trans
      (GolfCroftWrap.croft_bound F hF hd hc w u hu hl)
  have hk' : k < F.natDegree := by omega
  have hdf : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk'.le).ne'
  have htop : (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk'.le, hF.coeff_natDegree, nsmul_eq_mul, mul_one]
  have hd' : G.natDegree = 13-k := by
    dsimp only [G]
    rw [natDegree_C_mul (inv_ne_zero hdf), ← hd]
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
    rwa [htop]
  have hG : G.Monic := by
    change G.leadingCoeff = 1
    rw [←coeff_natDegree, hd', ←hd]
    simp only [G, coeff_C_mul, htop, inv_mul_cancel₀ hdf]
  have hcen : G.coeff (13-k-1) = 0 := by
    simp only [G, coeff_C_mul, coeff_iterate_derivative]
    rw [show 13-k-1+k = 13-1 by omega, hc, smul_zero, mul_zero]
  have hsam : 0 ≤ ((sample[k]?.getD 0:ℚ):ℝ) := by interval_cases k <;> norm_num [sample]
  have hgain : 0 < ((gain[k]?.getD 0:ℚ):ℝ) := by interval_cases k <;> norm_num [gain]
  have H := Child0.result (13-k) k ((gain[k]?.getD 0:ℚ):ℝ) ((sample[k]?.getD 0:ℚ):ℝ)
    hgain hsam hU G hG hd' hcen
  intro ξ hξ R hR hM
  have he1 := H ξ hξ R hR hM u.arg
  have hcomb := he1.trans (add_le_add hD le_rfl)
  rw [← ENNReal.ofReal_add (by norm_num : 0 ≤ (827/1000:ℝ)) (mul_nonneg hR hsam)] at hcomb
  have hz : ENNReal.ofReal ((gain[k]?.getD 0:ℚ):ℝ) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hgain)
  apply (ENNReal.mul_le_mul_iff_right hz ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hgain.le]
  have hr : ((gain[k]?.getD 0:ℚ):ℝ) * (((827/1000:ℝ)+((sample[k]?.getD 0:ℚ):ℝ)*R)/((gain[k]?.getD 0:ℚ):ℝ))
      = (827/1000:ℝ)+R*((sample[k]?.getD 0:ℚ):ℝ) := by field_simp
  rw [hr]
  exact hcomb
end
end
