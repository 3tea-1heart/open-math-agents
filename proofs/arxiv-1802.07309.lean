import OMAStatements.S_arxiv_1802_07309
-- Earlier partial proof by: gpt-6.3-astra
noncomputable section
open OMA.S_arxiv_1802_07309
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open MeasureTheory renaming IsProbabilityMeasure→dP
open MeasureTheory renaming Integrable→qu
open MeasureTheory renaming MeasurePreserving→qv
open MeasureTheory renaming Measure→El
open ProbabilityTheory renaming gaussianReal→Gq
open ProbabilityTheory renaming gaussianPDFReal→Gr
open Real renaming exp→Gs
open Real renaming sqrt→Gt
open Real renaming log→Gu
open Function renaming update→Gv
open Function renaming Injective→Gw
open Set renaming Icc→Gx
open Finset renaming univ→Gy
open Filter renaming Tendsto→Gz
open ENNReal renaming ofReal→GA
open OMA.S_arxiv_1802_07309 renaming IsAdmissiblePrior→GB
open OMA.S_arxiv_1802_07309 renaming likelihoodRatio→GC
open OMA.S_arxiv_1802_07309 renaming nullLaw→GD
open OMA.S_arxiv_1802_07309 renaming spikedLaw→GF
open MeasureTheory.Measure renaming pi→GG
open Sigma renaming fst→GH
open Fintype renaming card→GI
alias GJ:=Finset.sum_congr
alias GK:=ae_of_all
alias GN:=integrable_const
alias GO:=Finset.mem_erase
alias GQ:=integral_congr_ae
alias GR:=measurable_fst
alias GS:=measurable_pi_apply
alias GU:=measurable_const
alias GV:=div_le_div_of_nonneg_right
alias GW:=integral_add
alias GX:=Finset.prod_congr
alias GY:=integrable_of_integral_eq_one
alias GZ:=measurable_snd
alias G0:=Finset.sum_le_sum
alias G1:=Real.exp_le_exp
alias G3:=continuousOn_id
alias G4:=measurePreserving_prodAssoc
alias G5:=measurePreserving_fst
alias G6:=measurePreserving_snd
alias G7:=integral_sub
alias G8:=Measure.isProbabilityMeasure_map
alias G9:=integral_prod
alias Ha:=Finset.univ_nonempty
alias Hb:=integral_mono
alias Hc:=gaussianReal_of_var_ne_zero
alias Hd:=le_rfl
alias He:=measurePreserving_eval
alias Hf:=measurable_pi_lambda
alias Hg:=measurableSet_Ioc
alias Hh:=integrable_finsetSum
alias Hi:=Finset.sum_nonneg
alias Hj:=integrable_map_measure
alias Hk:=le_max_left
alias Hl:=Finset.erase_subset
alias Hm:=Set.indicator_of_notMem
alias Hn:=tendsto_integral_of_dominated_convergence
alias Ho:=le_max_right
alias Hp:=integral_fintype_prod_eq_prod
alias Hq:=integral_nonneg
alias Hr:=pow_le_pow_left₀
alias Hs:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
alias Ht:=Metric.tendsto_nhds
alias Hu:=Finset.prod_filter_mul_prod_filter_not
alias Hv:=integrable_pow_of_mem_interior_integrableExpSet
alias Hw:=isCompact_Icc
alias Hx:=hasDerivAt_id
alias Hy:=tendsto_const_nhds
alias Hz:=Measure.measurePreserving_swap
alias HA:=continuous_const
alias HB:=integral_mono_ae
alias HC:=ofReal_integral_eq_lintegral_ofReal
alias HG:=Finset.mul_prod_erase
alias HI:=Finset.prod_eq_single_of_mem
alias HJ:=measurePreserving_arrowProdEquivProdArrow
alias HK:=tendsto_natCast_atTop_atTop
alias HL:=Finset.prod_eq_one
alias HM:=HasDerivAt.fun_sum
alias HN:=integral_mono_of_nonneg
alias HO:=Metric.ball_mem_nhds
alias HP:=add_le_add
alias HQ:=Eventually.of_forall
alias HR:=Set.uIoc_subset_uIcc
alias HS:=exists_hasDerivAt_eq_slope
alias HT:=zero_le_one
alias HU:=le_of_eq
alias HV:=Finset.card_le_card
alias HW:=integral_gaussianReal_eq_integral_smul
alias HX:=Integrable.of_integral_ne_zero
alias HY:=sub_nonneg
alias HZ:=MeasurableSet.univ_pi
alias H3:=intervalIntegrable_const
alias H4:=Set.indicator_of_mem
alias H5:=Finset.single_le_sum
alias H6:=Finset.sum_pos
alias H7:=withDensity_apply
alias H8:=Measure.map_apply
alias H9:=integral_prod_mul
alias Ia:=eventually_ge_atTop
alias Ib:=Finset.prod_eq_zero
alias Ic:=one_ne_zero
alias Ie:=measurable_gaussianPDF
alias Ig:=gaussianReal_map_const_mul
alias Ih:=measurable_id
alias Ii:=nonempty_of_isProbabilityMeasure
alias Ij:=integral_prod_symm
alias Ik:=le_max_of_le_right
alias Il:=lintegral_congr
alias Im:=StronglyMeasurable.integral_prod_right
alias Io:=Set.uIcc_subset_Icc
alias Ip:=ContinuousOn.intervalIntegrable_of_Icc
alias Iq:=lt_of_lt_of_le
alias Ir:=half_pos
alias Iu:=mul_lt_mul_of_pos_left
alias Iv:=max_le
alias Iw:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto
alias Ix:=le_trans
alias Iy:=Set.prod_mono
alias Iz:=Real.sqrt_pos
alias IA:=Real.sqrt_le_sqrt
alias IB:=Finset.abs_sum_le_sum_abs
alias IE:=div_le_iff₀
alias IF:=le_div_iff₀
alias IG:=Finset.eq_empty_of_forall_notMem
alias IH:=Filter.eventually_of_mem
alias IJ:=interior_Icc
alias IL:=tendsto_integral_filter_of_dominated_convergence
alias IP:=eventually_gt_atTop
alias IQ:=ProbabilityMeasure.tendsto_iff_tendsto_charFun
alias IS:=integral_indicator
alias IT:=Finset.sum_comm
alias IU:=Real.log_le_log
alias IV:=integral_withDensity_eq_integral_toReal_smul
alias IW:=integrable_withDensity_iff_integrable_smul₀'
alias IX:=integral_eq_zero_of_hasDerivAt_of_integrable
alias IY:=one_div_pos
alias IZ:=lt_of_le_of_lt
alias I0:=Measure.prod_restrict
alias I1:=Set.uIcc_of_le
alias I2:=Nat.cast_pos
alias I3:=Real.abs_exp
alias I4:=tendsto_of_tendsto_of_tendsto_of_le_of_le
alias I5:=gaussianReal_add_gaussianReal_of_indepFun
alias I6:=integral_exp_pos
alias I7:=Finset.prod_comm
alias I8:=Finset.filter_subset
alias I9:=Metric.mem_ball_self
alias Ja:=hasDerivAt_const
alias Jb:=Measure.pi_eq
alias Jc:=Real.continuous_exp
alias Jd:=mem_interior_iff_mem_nhds
alias Je:=ae_restrict_mem
alias Jf:=measurable_swap
alias Jg:=continuousAt_const
alias Jh:=max_eq_right
alias Ji:=nhdsWithin_le_nhds
alias Jj:=Real.tendsto_sqrt_atTop
alias Jk:=measurable_prodMk_right
alias Jl:=Measure.pi_map_pi
alias Jm:=continuous_id
alias Jn:=abs_of_nonpos
alias Jo:=continuousOn_snd
alias Jp:=Real.one_le_sqrt
alias Jq:=withDensity_mul
alias Jr:=Measure.map_map
alias Js:=add_left_cancel
alias Jt:=Finset.prod_bij
alias Ju:=Real.log_mul
namespace OMA.Rectangular
abbrev dY (n m:ℕ) :=Fin n→Fin m→ℝ
abbrev ku:=BoundedContinuousFunction ℝ ℝ
lemma bz {X:Type} [MeasurableSpace X]
 {P Q:El X} {f:X→ℝ} (hf:Measurable f) (hp:∀x,0≤f x)
 (h:Q=P.withDensity (λ x=>GA (f x))) (g:X→ℝ) :
 ∫x,g x∂Q=∫x,f x*g x∂P:=by
 rw[h,IV hf.ennreal_ofReal
  (GK _ λ _=>ENNReal.ofReal_lt_top)]
 simp only[ENNReal.toReal_ofReal (hp _),smul_eq_mul]
lemma dL {X:Type} [MeasurableSpace X]
 {P Q:El X} [dP Q] {f:X→ℝ} (hf:Measurable f)
 (hp:∀x,0≤f x) (h:Q=P.withDensity (λ x=>GA (f x))) :
 ∫x,f x∂P=1:=by
 simpa using(bz hf hp h (λ _=>1)).symm
lemma tP {X:Type} [MeasurableSpace X] {n:ℕ}
 (P Q:Fin n→El X) [∀i,dP (P i)]
 [∀i,dP (Q i)] (f:Fin n→X→ℝ)
 (hf:∀i,Measurable (f i)) (hp:∀i x,0≤f i x)
 (h:∀i,Q i=(P i).withDensity (λ x=>GA (f i x))) :
 GG Q=(GG P).withDensity
  (λ x=>GA (∏i,f i (x i))) :=by
 have hi (i:Fin n) :qu (f i) (P i) :=
  HX (by rw[dL (hf i) (hp i) (h i)];exact Ic)
 apply Jb
 intro s hs
 rw[H7 _ (HZ hs),Measure.restrict_pi_pi,
  ←HC (Integrable.fintype_prod (λ i=>(hi i).restrict))
   (GK _ λ x=>Finset.prod_nonneg λ i _=>hp i (x i)),
  Hp f,
  ENNReal.ofReal_prod_of_nonneg (λ i _=>Hq (hp i))]
 refine GX rfl λ i _=> ?_
 rw[h i,H7 _ (hs i),
  HC (hi i).restrict (GK _ (hp i))]
lemma gH (a:ℝ) :
 (Gq 0 1).map (λ x=>a+x)=
  (Gq 0 1).withDensity (λ x=>GA (Gs (x*a-a^2/2))) :=by
 rw[gaussianReal_map_const_add,zero_add,Hc _ Ic,
  Hc _ Ic,
  ←Jq _ (Ie _ _) (by fun_prop)]
 congr 1
 funext x
 simp only[Pi.mul_apply,gaussianPDF,
  ←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
 simp only[Gr,NNReal.coe_one,sub_zero,mul_assoc,←Real.exp_add]
 congr 3
 ring
lemma kL {X:Type} [MeasurableSpace X] {n:ℕ} (P:El X)
 [dP P] (T:Fin n→X→X) (f:Fin n→X→ℝ)
 (hT:∀i,Measurable (T i)) (hf:∀i,Measurable (f i)) (hp:∀i x,0≤f i x)
 (h:∀i,P.map (T i)=P.withDensity (λ x=>GA (f i x))) :
 (GG λ _:Fin n=>P).map (λ x i=>T i (x i))=
  (GG λ _:Fin n=>P).withDensity
   (λ x=>GA (∏i,f i (x i))) :=by
 have:∀i,dP (P.map (T i)) :=
  λ i=>G8 (hT i).aemeasurable
 rw[Jl (f:=T) (λ i=>(hT i).aemeasurable)]
 exact tP (λ _=>P) (λ i=>P.map (T i)) f hf hp h
lemma rr {n:ℕ} (a:Fin n→ℝ) :
 (GG λ _:Fin n=>Gq 0 1).map (λ x i=>a i+x i)=
  (GG λ _:Fin n=>Gq 0 1).withDensity
   (λ x=>GA (Gs (∑i,(x i*a i-a i^2/2)))) :=by
 simp_rw [Real.exp_sum]
 exact kL _ (λ i x=>a i+x) (λ i x=>Gs (x*a i-a i^2/2))
  (by intros;fun_prop) (by intros;fun_prop) (λ _ _=>(Real.exp_pos _).le)
  (λ i=>gH (a i))
def aV {n m:ℕ} (a y:dY n m) :ℝ:=
 Gs (∑i,∑j,(y i j*a i j-a i j^2/2))
lemma mM {n m:ℕ} (a:dY n m) :
 (GD n m).map (λ x i j=>a i j+x i j)=
  (GD n m).withDensity (λ x=>GA (aV a x)) :=by
 unfold GD aV
 simp only[Real.exp_sum]
 refine kL _ (λ i x j=>a i j+x j)
  (λ i x=>∏j,Gs (x j*a i j-a i j^2/2))
  (by intros;fun_prop) (by intros;fun_prop)
  (λ _ _=>Finset.prod_nonneg λ _ _=>(Real.exp_pos _).le) ?_
 intro i
 simpa only[Real.exp_sum] using rr (a i)
lemma rF {n m:ℕ} (a y:dY n m) :
 aV a y≤Gs (∑i,∑j,y i j^2/2) :=by
 apply G1.mpr
 refine G0 λ i _=>G0 λ j _=> ?_
 nlinarith[sq_nonneg (y i j-a i j)]
lemma de {n m:ℕ} {X:Type} [MeasurableSpace X] (P:El X)
 [IsFiniteMeasure P] {a:X→dY n m} (ha:Measurable a) (y:dY n m) :
 qu (λ x=>aV (a x) y) P:=by
 refine(GN (Gs (∑i,∑j,y i j^2/2))).mono' ?_ ?_
 ·unfold aV
  fun_prop
 ·refine GK _ λ x=> ?_
  rw[Real.norm_of_nonneg (show 0≤aV (a x) y from(Real.exp_pos _).le)]
  exact rF _ _
lemma bw (n m:ℕ) :dP (GD n m) :=by
 unfold GD
 infer_instance
lemma jZ {n m:ℕ} {X:Type} [MeasurableSpace X] (P:El X)
 [IsFiniteMeasure P] {a:X→dY n m} (ha:Measurable a) :
 (P.prod (GD n m)).map (λ p i j=>a p.1 i j+p.2 i j)=
  (GD n m).withDensity (λ y=>GA (∫x,aV (a x) y∂P)) :=by
 have:=bw n m
 have ht:Measurable (λ p:X×dY n m=>λ i j=>a p.1 i j+p.2 i j) :=by
  fun_prop
 ext s hs
 rw[H8 ht hs,Measure.prod_apply (ht hs),H7 _ hs]
 calc
  _=∫⁻ x,∫⁻ y in s,GA (aV (a x) y)∂GD n m∂P:=by
   refine Il λ x=> ?_
   rw[←H7 _ hs,←mM,H8 (by fun_prop) hs]
   rfl
  _= _:=by
   rw[lintegral_lintegral_swap]
   ·refine Il λ y=> ?_
    exact(HC (de P ha y)
     (GK _ λ _=>(Real.exp_pos _).le)).symm
   ·unfold Function.uncurry aV
    fun_prop
abbrev k8 (n m:ℕ) :=(Fin n→ℝ)×(Fin m→ℝ)
abbrev ch (Pu Pv:El ℝ) (n m:ℕ) :=
 (GG λ _:Fin n=>Pu).prod (GG λ _:Fin m=>Pv)
def a8 (β:ℝ) (n m:ℕ) (p:k8 n m) :dY n m:=
 λ i j=>Gt (β/n)*p.1 i*p.2 j
lemma dy (β:ℝ) (n m:ℕ) :Measurable (a8 β n m) :=by
 unfold a8
 fun_prop
variable {Pu Pv:El ℝ} [dP Pu] [dP Pv]
 {α β:ℝ} {n m:ℕ}
lemma dQ (hb:0≤β) (y:dY n m) :
 GC Pu Pv β n m y=
  ∫p,aV (a8 β n m p) y∂ch Pu Pv n m:=by
 rw[G9 _ (de _ (dy β n m) y)]
 unfold GC
 refine GQ (GK _ λ u=> ?_)
 refine GQ (GK _ λ v=> ?_)
 unfold aV a8
 apply congrArg Gs
 apply GJ rfl
 intro i _
 apply GJ rfl
 intro j _
 simp only[mul_pow,Real.sq_sqrt (div_nonneg hb (Nat.cast_nonneg n))]
 ring
lemma a9 (hb:0≤β) (y:dY n m) :0 < GC Pu Pv β n m y:=by
 rw[dQ hb]
 exact I6 (de _ (dy β n m) y)
lemma bf (hb:0≤β) :Measurable (GC Pu Pv β n m) :=by
 simp_rw [show GC Pu Pv β n m=λ y=>
  ∫p,aV (a8 β n m p) y∂ch Pu Pv n m from funext (dQ hb)]
 apply StronglyMeasurable.measurable
 apply Im
 unfold Function.uncurry aV a8
 fun_prop
lemma iD (Pu Pv:El ℝ) [dP Pu] [dP Pv]
 (β:ℝ) (n m:ℕ) :dP (GF Pu Pv β n m) :=by
 have:=bw n m
 unfold GF
 exact G8 (by fun_prop)
lemma fe (hb:0≤β) :GF Pu Pv β n m=
 (GD n m).withDensity (λ y=>GA (GC Pu Pv β n m y)) :=by
 simp_rw [dQ hb]
 exact jZ (ch Pu Pv n m) (dy β n m)
lemma eK (hb:0≤β) :
 ∫y,GC Pu Pv β n m y∂GD n m=1:=by
 have:=iD Pu Pv β n m
 exact dL (bf hb) (λ x=>(a9 hb x).le)
  (fe hb)
lemma kF (v:ℝ) (hv:0≤v) :
 Gq (v/2) v.toNNReal=(Gq (-v/2) v.toNNReal).withDensity
  (λ x=>GA (Gs x)) :=by
 rcases hv.eq_or_lt with he | he
 ·subst v
  simp[dirac_withDensity]
 have Ba:v.toNNReal≠0:=(Real.toNNReal_pos.mpr he).ne'
 rw[Hc _ Ba,Hc _ Ba,
  ←Jq _ (Ie _ _) (by fun_prop)]
 congr 1
 funext x
 simp only[Pi.mul_apply,gaussianPDF,
  ←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
 simp only[Gr,Real.coe_toNNReal _ he.le,mul_assoc,←Real.exp_add]
 congr 3
 field_simp
 ring
def i6 (G:ℝ→ℝ) (k:ℕ) (x:ℝ) :ℝ:=
 max 0 (min (k*x) (min (k:ℝ) (G x)))
lemma nW {G:ℝ→ℝ} (h:∀x≠0,ContinuousAt G x) (k:ℕ) :
 Continuous (i6 G k) :=by
 refine continuous_iff_continuousAt.mpr λ x=> ?_
 by_cases hx:x=0
 ·subst x
  change Gz (i6 G k) (𝓝 0) (𝓝 (i6 G k 0))
  have h0:i6 G k 0=0:=by
   unfold i6
   rw[mul_zero,max_eq_left (min_le_left _ _)]
  rw[h0]
  have ht:Gz (λ y:ℝ=>max 0 (k*y)) (𝓝 0) (𝓝 0) :=by
   simpa using(show Continuous (λ y:ℝ=>max 0 (k*y)) by fun_prop).continuousAt
    (x:=0) |>.tendsto
  exact I4 Hy ht
   (λ _=>Hk _ _) (λ _=>max_le_max Hd (min_le_left _ _))
 ·unfold i6
  exact Jg.max ((Jg.mul continuousAt_id).min
   (Jg.min (h x hx)))
lemma sR {G:ℝ→ℝ} {x:ℝ} (h:0≤G x) (k:ℕ) :i6 G k x≤G x:=
 Iv h ((min_le_right _ _).trans (min_le_right _ _))
lemma sQ {G:ℝ→ℝ} {x:ℝ} (hx:0 < x) (h:0≤G x) :
 Gz (λ k=>i6 G k x) atTop (𝓝 (G x)) :=by
 have ht:Gz (λ k:ℕ=>(k:ℝ)) atTop atTop:=HK
 apply Hy.congr'
 filter_upwards [ht.eventually (Ia (G x)),
  ht.eventually (Ia (G x/x))] with k h1 h2
 unfold i6
 rw[min_eq_right h1,min_eq_right ((IE hx).mp h2),Jh h]
lemma tS (G:ℝ→ℝ) (k:ℕ) (x:ℝ) : ‖i6 G k x‖ ≤(k:ℝ) :=by
 rw[Real.norm_of_nonneg (show 0≤ i6 G k x from Hk _ _)]
 exact Iv (Nat.cast_nonneg _) ((min_le_right _ _).trans (min_le_left _ _))
section Passage
variable {Ω:ℕ→Type} [∀n,MeasurableSpace (Ω n)]
 (P:(n:ℕ)→El (Ω n)) (L:(n:ℕ)→Ω n→ℝ)
 (R:El ℝ)
def gN:Prop:=
 ∀g:ku,Gz (λ n=>∫y,g (L n y)∂P n) atTop
  (𝓝 (∫z,g (Gs z)∂ R))
lemma sx (hp:∀n y,0 < L n y) (hl:gN P L R)
 (G:ℝ→ℝ) (hc:∀x≠0,ContinuousAt G x) (hg:∀x > 0,0≤G x)
 (hi:∀n,qu (λ y=>G (L n y)) (P n))
 (EW:qu (λ z=>G (Gs z)) R)
 (a:ℝ) (ha:a < ∫z,G (Gs z)∂ R) :
 ∀ᶠ n in atTop,a < ∫y,G (L n y)∂P n:=by
 let f (k:ℕ) :=BoundedContinuousFunction.ofNormedAddCommGroup (i6 G k)
  (nW hc k) k (tS G k)
 have ht:Gz (λ k=>∫z,f k (Gs z)∂ R) atTop
  (𝓝 (∫z,G (Gs z)∂ R)) :=by
  refine Hn _ (λ k=> ?_) EW
   (λ k=>GK _ λ z=> ?_) (GK _ λ z=> ?_)
  ·exact((f k).continuous.comp Jc).aestronglyMeasurable
  ·change ‖i6 G k (Gs z)‖ ≤_
   rw[Real.norm_of_nonneg (show 0≤ i6 G k (Gs z) from Hk _ _)]
   exact sR (hg _ (Real.exp_pos _)) k
  ·exact sQ (Real.exp_pos _) (hg _ (Real.exp_pos _))
 obtain⟨k,hk⟩:=(ht.eventually (lt_mem_nhds ha)).exists
 filter_upwards [(hl (f k)).eventually (lt_mem_nhds hk)] with n hn
 exact Iq hn (HN
  (GK _ λ _=>Hk _ _) (hi n)
  (GK _ λ y=>sR (hg _ (hp n y)) k))
lemma iB {X:Type} [MeasurableSpace X] {μ:El X}
 {u:X→ℝ} (hu:Measurable u) {w:ℝ→ℝ}
 (hm:∫x,w (u x)∂μ=1) (f:ku) :
 qu (λ x=>w (u x)*f (Gu (u x))) μ:=by
 have hf:Measurable (λ x=>f (Gu (u x))) :=by fun_prop
 exact(GY hm).smul_bdd ‖f‖ hf.aestronglyMeasurable
  (GK _ λ x=>f.norm_coe_le_norm _)
lemma jm {X:Type} [MeasurableSpace X] {μ:El X}
 {u:X→ℝ} (hu:Measurable u) {w:ℝ→ℝ}
 (hm:∫x,w (u x)∂μ=1) (f:ku) :
 (∫x,w (u x)*(f (Gu (u x))+ ‖f‖)∂μ)=
  (∫x,w (u x)*f (Gu (u x))∂μ)+ ‖f‖ :=by
 simp_rw [mul_add]
 rw[GW (iB hu hm f)
  ((GY hm).mul_const _),integral_mul_const,hm,one_mul]
lemma ri (hp:∀n y,0 < L n y) (xI:∀n,Measurable (L n))
 (hl:gN P L R) (w:ℝ→ℝ) (hw:Continuous w)
 (x2:∀x > 0,0≤w x) (hm:∀n,∫y,w (L n y)∂P n=1)
 (hr:∫z,w (Gs z)∂ R=1) (f:ku) (a:ℝ)
 (ha:a < ∫z,w (Gs z)*f z∂ R) :
 ∀ᶠ n in atTop,a < ∫y,w (L n y)*f (Gu (L n y))∂P n:=by
 let G:=λ x=>w x*(f (Gu x)+ ‖f‖)
 have hc:∀x≠0,ContinuousAt G x:=by
  intro x hx
  unfold G
  fun_prop
 have hg:∀x > 0,0≤G x:=by
  intro x hx
  apply mul_nonneg (x2 x hx)
  have h:=f.norm_coe_le_norm (Gu x)
  rw[Real.norm_eq_abs] at h
  linarith[(abs_le.mp h).1]
 have hi {X:Type} [MeasurableSpace X] {μ:El X} {u:X→ℝ}
  (hu:Measurable u) (h:∫x,w (u x)∂μ=1) :qu (λ x=>G (u x)) μ:=by
  unfold G
  simp_rw [mul_add]
  exact(iB hu h f).add ((GY h).mul_const _)
 have zl:a+ ‖f‖ < ∫z,G (Gs z)∂ R:=by
  unfold G
  rw[jm Real.measurable_exp hr f]
  simpa only[Real.log_exp] using add_lt_add_left ha ‖f‖
 have ht:=sx P L R hp hl G hc hg (λ n=>hi (xI n) (hm n))
  (hi Real.measurable_exp hr) _ zl
 filter_upwards [ht] with n hn
 unfold G at hn
 rw[jm (xI n) (hm n) f] at hn
 exact lt_of_add_lt_add_right hn
lemma rj (hp:∀n y,0 < L n y) (xI:∀n,Measurable (L n))
 (hl:gN P L R) (w:ℝ→ℝ) (hw:Continuous w)
 (x2:∀x > 0,0≤w x) (hm:∀n,∫y,w (L n y)∂P n=1)
 (hr:∫z,w (Gs z)∂ R=1) (f:ku) :
 Gz (λ n=>∫y,w (L n y)*f (Gu (L n y))∂P n) atTop
  (𝓝 (∫z,w (Gs z)*f z∂ R)) :=by
 have h:=ri P L R hp xI hl w hw x2 hm hr
 refine tendsto_order.mpr ⟨h f,?_⟩
 intro a ha
 have neg: -a < ∫z,w (Gs z)*(-f) z∂ R:=by
  simpa only[BoundedContinuousFunction.neg_apply,mul_neg,integral_neg,neg_lt_neg_iff]
 simpa only[BoundedContinuousFunction.neg_apply,mul_neg,integral_neg,neg_lt_neg_iff]
  using h (-f) _ neg
end Passage
def ly (α β:ℝ) := -(1/2)*Gu (1-α*β^2)
lemma r7 (ha:0≤α) (nM:α*β^2 < 1) :0≤ly α β:=by
 unfold ly
 have h:0≤α*β^2:=mul_nonneg ha (sq_nonneg _)
 exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
  (Real.log_nonpos (HY.mpr nM.le) (sub_le_self _ h))
lemma vi (hb:0≤β) (M:ℕ→ℕ) (v:ℝ) (hv:0≤v)
 (hl:gN (λ n=>GD n (M n))
  (λ n=>GC Pu Pv β n (M n)) (Gq (-v/2) v.toNNReal))
 (f:ku) :
 Gz (λ n=>∫y,f (Gu (GC Pu Pv β n (M n) y))
  ∂GD n (M n)) atTop (𝓝 (∫z,f z∂Gq (-v/2) v.toNNReal))∧
 Gz (λ n=>∫y,f (Gu (GC Pu Pv β n (M n) y))
  ∂GF Pu Pv β n (M n)) atTop (𝓝 (∫z,f z∂Gq (v/2) v.toNNReal)) :=by
 have h:=rj _ _ _ (λ n y=>a9 hb y)
  (λ _=>bf hb) hl
 constructor
 ·have z5 (n:ℕ) :(∫_:dY n (M n),(1:ℝ)∂GD n (M n))=1:=by
   have:=bw n (M n)
   simp
  simpa only[one_mul] using h (λ _=>1) HA (λ _ _=>HT)
   z5 (by simp) f
 ·have hr:=dL Real.measurable_exp (λ x=>(Real.exp_pos x).le) (kF v hv)
  have hk:=h id Jm (λ _ hx=>hx.le) (λ n=>eK hb) hr f
  have hh (n:ℕ) :
   (∫y,f (Gu (GC Pu Pv β n (M n) y))∂GF Pu Pv β n (M n))=
   ∫y,GC Pu Pv β n (M n) y*
    f (Gu (GC Pu Pv β n (M n) y))∂GD n (M n) :=
   bz (bf hb) (λ y=>(a9 hb y).le)
    (fe hb) _
  simp_rw [hh,bz Real.measurable_exp (λ x=>(Real.exp_pos x).le)
   (kF v hv) f]
  exact hk
lemma jf {U V:El ℝ} (h:(α,β)∈interior (Gamma U V)) :
 0 < α∧0 < β∧∃b > β,phiRS U V α b=0:=by
 obtain⟨ε,rI,hs⟩:=Metric.mem_nhds_iff.mp (Jd.mp h)
 have h1:(α-ε/2,β)∈Gamma U V:=by
  apply hs
  simp only[Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,max_lt_iff]
  rw[sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]
  constructor <;> linarith
 have h2:(α,β-ε/2)∈Gamma U V:=by
  apply hs
  simp only[Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,max_lt_iff]
  rw[sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]
  constructor <;> linarith
 have h3:(α,β+ε/2)∈Gamma U V:=by
  apply hs
  simp only[Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,max_lt_iff]
  rw[add_sub_cancel_left,abs_of_pos (by positivity)]
  constructor <;> linarith
 have:0≤α-ε/2:=h1.1
 have:0≤β-ε/2:=h2.2.1
 exact⟨by linarith,by linarith,_,by show β < β+ε/2;linarith,h3.2.2⟩
section Scalar
abbrev bY:=Gq 0 1
def fw (P:El ℝ) (r:ℝ) :El ℝ:=
 (bY.prod P).map (λ p=>Gt r*p.2+p.1)
def fN (P:El ℝ) (r y:ℝ) :ℝ:=
 ∫x,Gs (y*(Gt r*x)-(Gt r*x)^2/2)∂P
variable {P:El ℝ} [dP P] {r:ℝ}
lemma r2 (P:El ℝ) [dP P] (r:ℝ) :
 dP (fw P r) :=by
 unfold fw
 exact G8 (by fun_prop)
lemma iF (P:El ℝ) [dP P] (r:ℝ) :
 Measurable (fN P r) :=by
 unfold fN
 apply StronglyMeasurable.measurable
 apply Im
 unfold Function.uncurry
 fun_prop
lemma mN (r x y:ℝ) :
 Gs (y*(Gt r*x)-(Gt r*x)^2/2)≤Gs (y^2/2) :=by
 apply G1.mpr
 nlinarith[sq_nonneg (y-Gt r*x)]
lemma fj (r y:ℝ) :
 qu (λ x=>Gs (y*(Gt r*x)-(Gt r*x)^2/2)) P:=by
 refine(GN (Gs (y^2/2))).mono' (by fun_prop) (GK _ λ x=> ?_)
 rw[Real.norm_of_nonneg (Real.exp_pos _).le]
 exact mN _ _ _
lemma pn (r y:ℝ) :0 < fN P r y:=
 I6 (fj _ _)
lemma rt (r y:ℝ) :Gu (fN P r y)≤y^2/2:=by
 apply (Real.log_le_iff_le_exp (pn _ _)).mpr
 have h:=Hb (fj (P:=P) r y)
  (GN (Gs (y^2/2))) (λ x=>mN r x y)
 simpa only[fN,integral_const,probReal_univ,one_smul] using h
lemma oT (r:ℝ) :fw P r=
 bY.withDensity (λ y=>GA (fN P r y)) :=by
 have ht:Measurable (λ p:ℝ×ℝ=>Gt r*p.2+p.1) :=by fun_prop
 ext s hs
 rw[fw,H8 ht hs,Measure.prod_apply_symm (ht hs),H7 _ hs]
 calc
  _=∫⁻ x,∫⁻ y in s,GA
   (Gs (y*(Gt r*x)-(Gt r*x)^2/2))∂bY∂P:=by
   refine Il λ x=> ?_
   rw[←H7 _ hs,←gH,H8 (by fun_prop) hs]
   rfl
  _= _:=by
   rw[lintegral_lintegral_swap]
   ·refine Il λ y=> ?_
    exact(HC (fj r y)
     (GK _ λ _=>(Real.exp_pos _).le)).symm
   ·unfold Function.uncurry
    fun_prop
lemma jK:∫z,z^2∂bY=(1:ℝ) :=by
 have h:=variance_fun_id_gaussianReal (μ:=0) (v:=1)
 rw[variance_eq_integral measurable_id'.aemeasurable] at h
 simpa using h
lemma qg (hP:GB P) (hr:0≤ r) :
 ∫y,y^2∂fw P r=1+r:=by
 have hz:qu (λ z:ℝ=>z) bY:=IsGaussian.integrable_fun_id
 have Du:=GY jK
 have s4:=GY hP.2.2.1
 have hx:qu (λ x=>x) P:=by
  obtain⟨K,hK⟩:=hP.2.2.2
  exact(GN K).mono' (by fun_prop) (by simpa[Real.norm_eq_abs] using hK)
 have he (p:ℝ×ℝ) :(Gt r*p.2+p.1)^2=
  p.1^2+r*p.2^2+(2*Gt r)*(p.1*p.2) :=by
  rw[add_sq,mul_pow,Real.sq_sqrt hr]
  ring
 rw[fw,integral_map (by fun_prop) (by fun_prop)]
 simp_rw [he]
 have hs:qu (λ p:ℝ×ℝ=>p.1^2+r*p.2^2) (bY.prod P) :=
  (Du.comp_fst P).add ((s4.comp_snd bY).const_mul r)
 rw[GW hs ((hz.mul_prod hx).const_mul (2*Gt r)),
  GW (Du.comp_fst P) ((s4.comp_snd bY).const_mul r),
  integral_const_mul,integral_const_mul,
  integral_fun_fst (λ z:ℝ=>z^2),integral_fun_snd (λ x:ℝ=>x^2),
  H9 (λ z:ℝ=>z) (λ x:ℝ=>x),jK,hP.2.2.1,hP.2.1]
 simp
def dR (r y:ℝ) :=r/(2*(1+r))*y^2-Gu (1+r)/2
lemma i0 (hr:0≤ r) :Gq 0 (1+r).toNNReal=
 bY.withDensity (λ y=>GA (Gs (dR r y))) :=by
 have h:0 < 1+r:=by linarith
 have h' :=(Real.toNNReal_pos.mpr h).ne'
 unfold bY dR
 rw[Hc _ h',Hc _ Ic,
  ←Jq _ (Ie _ _) (by fun_prop)]
 congr 1
 funext y
 simp only[Pi.mul_apply,gaussianPDF,
  ←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
 apply congrArg GA
 simp only[Gr,Real.coe_toNNReal _ h.le,NNReal.coe_one,mul_one,sub_zero]
 rw[Real.exp_sub,Real.exp_half (Gu (1+r)),Real.exp_log h,
  Real.sqrt_mul (show 0≤2*Real.pi by positivity),
  show -(y^2)/(2*(1+r))= -(y^2)/2+r/(2*(1+r))*y^2 by
   field_simp;ring,Real.exp_add,mul_inv_rev]
 ring
lemma oS {X:Type} [MeasurableSpace X] {A B:El X}
 [dP B] {D g u:X→ℝ}
 (hm:Measurable D) (hp:∀x,0 < D x)
 (hd:B=A.withDensity (λ x=>GA (D x)))
 (hg:qu g B) (hn:∫x,Gs (g x)∂A=1)
 (hu:qu u B) (hb:∀x,Gu (D x)≤u x) :
 qu (λ x=>Gu (D x)) B∧
  (∫x,g x∂B)≤∫x,Gu (D x)∂B:=by
 let t:=λ x=>Gs (g x)/D x
 have ht:∫x,t x∂B=1:=by
  rw[bz hm (λ x=>(hp x).le) hd t]
  simpa only[t,mul_div_cancel₀ _ (hp _).ne'] using hn
 have hi:=GY ht
 have uP:∀x,g x+1-t x≤Gu (D x) :=by
  intro x
  have h:=Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (g x)) (hp x))
  rw[Real.log_div (Real.exp_pos _).ne' (hp _).ne',Real.log_exp] at h
  unfold t
  linarith
 have hj:qu (λ x=>g x+1-t x) B:=(hg.add (GN 1)).sub hi
 have hk:qu (λ x=>Gu (D x)) B:=
  integrable_of_le_of_le hm.log.aestronglyMeasurable (GK _ uP) (GK _ hb) hj hu
 refine⟨hk,?_⟩
 have h:=Hb hj hk uP
 have Cq:qu (λ x=>g x+1) B:=hg.add (GN 1)
 rw[G7 Cq hi,GW hg (GN _),ht] at h
 simpa using h
lemma s8 (hP:GB P) (hr:0≤ r) :
 qu (λ y=>Gu (fN P r y)) (fw P r)∧
 (r-Gu (1+r))/2≤∫y,Gu (fN P r y)∂fw P r:=by
 have:=r2 P r
 have hs:=qg hP hr
 have hi:qu (λ y=>y^2) (fw P r) :=
  HX (by rw[hs];positivity)
 have Fy:Measurable (λ y=>Gs (dR r y)) :=by
  unfold dR
  fun_prop
 have hg:qu (dR r) (fw P r) :=
  (hi.const_mul _).sub (GN _)
 have q2:=dL Fy (λ _=>(Real.exp_pos _).le) (i0 hr)
 have h:=oS (iF P r) (pn r) (oT r) hg q2
  (hi.div_const 2) (rt r)
 refine⟨h.1,Ix (HU ?_) h.2⟩
 unfold dR
 rw[G7 (hi.const_mul _) (GN _),integral_const_mul,hs,
  integral_const,probReal_univ,one_smul]
 have:0 < 1+r:=by linarith
 field_simp
lemma rz (hP:GB P) (hr:0≤ r) :
 (r-Gu (1+r))/2≤psi P r:=by
 obtain⟨hi,eP⟩:=s8 hP hr
 have ht:Measurable (λ p:ℝ×ℝ=>Gt r*p.2+p.1) :=by fun_prop
 have hm:=iF P r
 refine eP.trans (HU ?_)
 unfold fw at hi ⊢
 rw[integral_map ht.aemeasurable hi.aestronglyMeasurable,
  G9 (λ z:ℝ×ℝ=>Gu (fN P r (Gt r*z.2+z.1))) (hi.comp_measurable ht)]
 unfold psi
 refine GQ (GK _ λ z=> ?_)
 refine GQ (GK _ λ xs=> ?_)
 apply congrArg Gu
 unfold fN
 refine GQ (GK _ λ x=> ?_)
 apply congrArg Gs
 rw[mul_pow,Real.sq_sqrt hr]
 linear_combination x*xs*Real.sq_sqrt hr
lemma lH (hP:GB P) (hr:0≤ r) :
 r^2/(4*(1+r))≤psi P r:=by
 refine Ix ?_ (rz hP hr)
 have hx:0 < 1+r:=by linarith
 have h:=Real.self_le_sinh_iff.mpr (Real.log_nonneg (show 1≤1+r by linarith))
 rw[Real.sinh_eq,Real.exp_neg,Real.exp_log hx] at h
 have h' :r^2/(4*(1+r))=(r-((1+r)-(1+r)⁻¹)/2)/2:=by field_simp;ring
 rw[h']
 linarith
end Scalar
lemma tb {P:El ℝ} (hP:GB P) {r:ℝ} (hr:0≤ r)
 (t:ℝ) :((2*t-t^2)*r-t^2)/4≤psi P r:=by
 have:=hP.1
 refine Ix ?_ (lH hP hr)
 have:0 < 1+r:=by linarith
 field_simp
 nlinarith only[sq_nonneg (r-t*(1+r))]
lemma oH {U V:El ℝ} (h:phiRS U V α β=0)
 {q c:ℝ} (hq:0≤q) (hc:∀u≥0,c≤ rsPotential U V α β u q) :
 c≤0:=by
 have hh:(c:EReal)≤phiRS U V α β:=by
  unfold phiRS
  refine le_iSup_of_le q (le_iSup_of_le hq ?_)
  exact le_iInf λ u=>le_iInf λ hu=>EReal.coe_le_coe_iff.mpr (hc u hu)
 rw[h] at hh
 exact EReal.coe_le_coe_iff.mp hh
lemma uA {U V:El ℝ} (hu:GB U) (hv:GB V)
 (ha:0 < α) (hb:0 < β) (h:phiRS U V α β=0) :
 α*β^2≤1:=by
 by_contra! hx
 let D:=λ t:ℝ=>α*β^2*(1-t/2)^2-(1+β*α*t*(1-t/2))
 have hd:Continuous D:=by unfold D;fun_prop
 have Fp:0 < D 0:=by simpa[D] using sub_pos.mpr hx
 have hf:∀ᶠ t in 𝓝[>] (0:ℝ),0 < D t:=
  (hd.continuousAt.tendsto.mono_left Ji).eventually (lt_mem_nhds Fp)
 obtain⟨t,ht,h1,h2⟩:=(hf.and ((eventually_mem_nhdsWithin).and
  (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show(0:ℝ) < 1 by norm_num))))).exists
 change 0 < t at h1
 change t < 1 at h2
 let q:=α*t*(1-t/2)
 have hq:0 < q:=mul_pos (mul_pos ha h1) (by linarith)
 have hU:=hu.1
 have hl:(β*q)^2/(4*(1+β*q))-α*t^2/4≤0:=by
  apply oH h hq.le
  intro u Et
  unfold rsPotential
  have Ex:=lH hu (mul_nonneg hb.le hq.le)
  have Ba:=mul_le_mul_of_nonneg_left (tb hv (mul_nonneg hb.le Et) t) ha.le
  unfold q at*
  linarith only[Ex,Ba]
 have CF:0 < 4*(1+β*q) :=by positivity
 have eP:=(IE CF).mp (sub_nonpos.mp hl)
 have cI:=mul_pos (mul_pos ha (sq_pos_of_pos h1)) ht
 unfold q at eP
 unfold D at cI
 linarith only[eP,cI]
lemma s7 {U V:El ℝ} (hu:GB U) (hv:GB V)
 (h:(α,β)∈interior (Gamma U V)) :α*β^2 < 1:=by
 obtain⟨ha,hb,b,mE,hz⟩:=jf h
 exact Iq (Iu (pow_lt_pow_left₀ mE hb.le (by decide:2≠0)) ha)
  (uA hu hv ha (hb.trans mE) hz)
section Projection
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab653a570650d86b98c9e33ef34a890e47324bc2/proofs/arxiv-1802.07309.R2.H1.lean (via LTS Wiki)
private lemma pointwise (l t b f a K:ℝ) (ha:0 < a) (hl:0≤l)
 (ht:0≤t) (hb:(l*max 0 (1-t))^2≤b) (hf:0≤f) (hk:f≤K) :
 a* |l-f| ≤a^2+(a+2*K)*(l*t)+b+(f^2-2*l*f) :=by
 let d:=l*max 0 (1-t)
 have h:0≤l-d:=by
  exact HY.mpr (mul_le_of_le_one_right hl (Iv HT (by linarith)))
 have he:l-d≤l*t:=by
  have:=mul_le_mul_of_nonneg_left (Ho (0:ℝ) (1-t)) hl
  unfold d
  linarith
 have hp:(l-d)*f≤(l*t)*K:=mul_le_mul he hk hf (mul_nonneg hl ht)
 change d^2≤b at hb
 rcases le_total f l with zj|zj
 ·rw[abs_of_nonneg (HY.mpr zj)]
  linarith only[sq_nonneg (d-f-a/2),sq_nonneg a,hb,hp,mul_le_mul_of_nonneg_left he ha.le]
 ·rw[Jn (sub_nonpos.mpr zj)]
  linarith only[sq_nonneg (d-f+a/2),sq_nonneg a,hb,hp,mul_nonneg ha.le h,
   mul_nonneg ha.le (mul_nonneg hl ht)]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab653a570650d86b98c9e33ef34a890e47324bc2/proofs/arxiv-1802.07309.R2.H1.lean (via LTS Wiki)
lemma td:
 ∀(Ω:Type) [MeasurableSpace Ω] (P:El Ω) [dP P]
  (L t B F:Ω→ℝ) (g:ku) (a K:ℝ),
  0 < a→(∀x y, |g x-g y| ≤ |x-y|)→
  qu (λ y=>g (L y)) P→ qu (λ y=>g (F y)) P→
  qu (λ y=>L y*t y) P→ qu B P→
  qu (λ y=>F y^2-2*L y*F y) P→
  (∀ᵐ y∂P,0≤L y∧0≤t y∧
   (L y*max 0 (1-t y))^2≤B y)→
  (∀ᵐ y∂P,0≤F y∧F y≤K)→
  a* |(∫y,g (L y)∂P)-∫y,g (F y)∂P| ≤
   a^2+(a+2*K)*(∫y,L y*t y∂P)+(∫y,B y∂P)+
   ∫y,F y^2-2*L y*F y∂P:=by
 intro Ω m P hp L t B F g a K ha hg il ig it ib iq zR hf
 let R:=λ y=>a^2+(a+2*K)*(L y*t y)+B y+(F y^2-2*L y*F y)
 have ic:qu (λ _:Ω=>a^2) P:=GN _
 have im:=it.const_mul (a+2*K)
 have ir:qu R P:=((ic.add im).add ib).add iq
 rw[←G7 il ig]
 calc
  _≤a*(∫y, |g (L y)-g (F y)| ∂P) :=
   mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) ha.le
  _≤∫y,R y∂P:=by
   rw[←integral_const_mul]
   apply HB ((il.sub ig).abs.const_mul _) ir
   filter_upwards [zR,hf] with y post hF
   exact(mul_le_mul_of_nonneg_left (hg _ _) ha.le).trans
    (pointwise _ _ _ _ _ _ ha post.1 post.2.1 post.2.2 hF.1 hF.2)
  _= _:=by
   unfold R
   have i1:qu (λ y=>a^2+(a+2*K)*(L y*t y)) P:=ic.add im
   have i2:qu (λ y=>a^2+(a+2*K)*(L y*t y)+B y) P:=i1.add ib
   rw[GW i2 iq,GW i1 ib,
    GW ic im,integral_const_mul,integral_const]
   simp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab653a570650d86b98c9e33ef34a890e47324bc2/proofs/arxiv-1802.07309.R2.H2.lean (via LTS Wiki)
lemma sn:
 ∀(X D B:ℕ→ℝ) (x C:ℝ),
  Gz D atTop (𝓝 0)→
  (∀b > (0:ℝ),∀ᶠ n in atTop,B n≤C+b)→
  (∀a > (0:ℝ),∀b > (0:ℝ),∃K:ℝ,∀ᶠ n in atTop,
   ∃z:ℝ, |z-x| ≤b∧
    a* |X n-z| ≤a^2+(a+2*K)*D n+B n+(b-C))→
  Gz X atTop (𝓝 x) :=by
 intro X D B x C hd hb approx
 apply Ht.mpr
 intro ε he
 let a:=ε/4
 let b:=min a (a^2/4)
 have ha:0 < a:=by unfold a;positivity
 have hp:0 < b:=by unfold b;positivity
 obtain⟨K,h⟩:=approx a ha b hp
 have hD:Gz (λ n=>(a+2*K)*D n) atTop (𝓝 0) :=by
  simpa using hd.const_mul (a+2*K)
 filter_upwards [h,hb b hp,hD.eventually (gt_mem_nhds hp)] with n hn hB jQ
 obtain⟨z,hz,hX⟩:=hn
 change (a+2*K)*D n < b at jQ
 have hx: |X n-z| ≤2*a:=by
  apply le_of_mul_le_mul_left _ ha
  linarith only[hX,hB,jQ,show b≤a^2/4 from min_le_right _ _,hp]
 rw[Real.dist_eq]
 have oQ:=abs_sub_le (X n) z x
 linarith only[hx,hz,oQ,show b≤a from min_le_left _ _,show a=ε/4 from rfl,he]
lemma d9 {X:Type} [MeasurableSpace X] {μ:El X} [IsFiniteMeasure μ]
 {T:X→ℝ} (hT:Measurable T) (f:ku) :qu (λ x=>f (T x)) μ:=
 (GN ‖f‖).mono' (f.continuous.measurable.comp hT).aestronglyMeasurable
  (GK _ λ _=>f.norm_coe_le_norm _)
variable {Ω:ℕ→Type} [∀n,MeasurableSpace (Ω n)]
 (P:(n:ℕ)→El (Ω n)) [∀n,dP (P n)]
 (L:(n:ℕ)→Ω n→ℝ) (R:El ℝ) [dP R]
lemma mQ (hm:∀n,Measurable (L n))
 (h:∀g:ku,(∀x y, |g x-g y| ≤ |x-y|)→
  Gz (λ n=>∫y,g (L n y)∂P n) atTop (𝓝 (∫z,g (Gs z)∂ R))) :
 gN P L R:=by
 let ps (n:ℕ) :ProbabilityMeasure ℝ:=
  ⟨(P n).map (L n),G8 (hm n).aemeasurable⟩
 let pr:ProbabilityMeasure ℝ:=
  ⟨R.map Gs,G8 Real.measurable_exp.aemeasurable⟩
 have ht:Gz ps atTop (𝓝 pr) :=by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,hC⟩ ⟨K,hK⟩
  let g:ku:=BoundedContinuousFunction.mkOfBound ⟨f,hK.continuous⟩ C hC
  let c:=(K:ℝ)+1
  have hc:0 < c:=by unfold c;positivity
  have hg:∀x y, |(c⁻¹•g) x-(c⁻¹•g) y| ≤ |x-y| :=by
   intro x y
   change |c⁻¹*f x-c⁻¹*f y| ≤_
   rw[←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
   have hk:=hK.dist_le_mul x y
   rw[Real.dist_eq,Real.dist_eq] at hk
   exact hk.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right HT) (abs_nonneg _))
  have ht:=(h _ hg).const_mul c
  change Gz (λ n=>∫y,f y∂(P n).map (L n)) atTop (𝓝 (∫z,f z∂ R.map Gs))
  simp_rw [integral_map (hm _).aemeasurable hK.continuous.aestronglyMeasurable,
   integral_map Real.measurable_exp.aemeasurable hK.continuous.aestronglyMeasurable]
  simpa only[BoundedContinuousFunction.smul_apply,smul_eq_mul,integral_const_mul,
   mul_inv_cancel_left₀ hc.ne'] using! ht
 intro f
 have hh:=Iw.mp ht f
 change Gz (λ n=>∫y,f y∂(P n).map (L n)) atTop
  (𝓝 (∫z,f z∂ R.map Gs)) at hh
 simp_rw [integral_map (hm _).aemeasurable f.continuous.aestronglyMeasurable,
  integral_map Real.measurable_exp.aemeasurable f.continuous.aestronglyMeasurable] at hh
 exact hh
def gw (k:ℕ) :ku:=
 BoundedContinuousFunction.ofNormedAddCommGroup (λ z=>min (k:ℝ) (Gs z))
  (by fun_prop) k λ z=>by
   rw[Real.norm_of_nonneg (by positivity)]
   exact min_le_left _ _
lemma lw (k:ℕ) (z:ℝ) :0≤gw k z∧gw k z≤k∧gw k z≤Gs z:=
 ⟨le_min (Nat.cast_nonneg _) (Real.exp_pos _).le,min_le_left _ _,min_le_right _ _⟩
lemma qe (z:ℝ) :Gz (λ k=>gw k z) atTop (𝓝 (Gs z)) :=by
 apply Hy.congr'
 filter_upwards [HK.eventually (Ia (Gs z))]
  with k hk
 exact(min_eq_right hk).symm
lemma pX (a:ℝ) (v:ℝ≥0) (t:ℝ) :
 ∫x,Gs (t*x)∂Gq a v=Gs (a*t+(v:ℝ)*t^2/2) :=
 congrFun (mgf_fun_id_gaussianReal (μ:=a) (v:=v)) t
lemma nG {v:ℝ} (hv:0≤v) :
 ∫x,Gs x^2∂Gq (-v/2) v.toNNReal=Gs v:=by
 simp_rw [sq,←Real.exp_add,←two_mul]
 rw[pX,Real.coe_toNNReal _ hv]
 congr 1
 ring
lemma u0 (g:ku) :
 Gz (λ k=>∫x,g (gw k x)∂ R) atTop (𝓝 (∫x,g (Gs x)∂ R)) :=by
 apply Hn (λ _=> ‖g‖)
 ·exact λ k=>(g.continuous.comp (gw k).continuous).aestronglyMeasurable
 ·exact GN _
 ·exact λ _=>GK _ λ _=>g.norm_coe_le_norm _
 ·exact GK _ λ x=>g.continuous.continuousAt.tendsto.comp (qe x)
lemma tR {v:ℝ} (hv:0≤v) :
 Gz (λ k=>(∫x,(gw k x)^2∂Gq (-v/2) v.toNNReal) -
  2*(∫x,gw k x∂Gq (v/2) v.toNNReal)) atTop (𝓝 (-Gs v)) :=by
 let y7:=Gq (-v/2) v.toNNReal
 let tT:=Gq (v/2) v.toNNReal
 have he:∫x,Gs x^2∂ y7=Gs v:=nG hv
 have hi:qu (λ x=>Gs x^2) y7:=
  HX (he.trans_ne (Real.exp_pos _).ne')
 have hj:∫x,Gs x∂ tT=Gs v:=by
  rw[bz Real.measurable_exp (λ x=>(Real.exp_pos x).le)
   (kF v hv)]
  simpa only[sq] using he
 have hk:qu Gs tT:=
  HX (hj.trans_ne (Real.exp_pos _).ne')
 have h1:Gz (λ k=>∫x,gw k x^2∂ y7) atTop (𝓝 (Gs v)) :=by
  rw[←he]
  refine Hn _ (λ k=> ?_) hi
   (λ k=>GK _ λ x=> ?_) (GK _ λ x=>(qe x).pow _)
  ·exact((gw k).continuous.pow 2).aestronglyMeasurable
  ·rw[Real.norm_of_nonneg (sq_nonneg _)]
   exact Hr (lw k x).1 (lw k x).2.2 _
 have h2:Gz (λ k=>∫x,gw k x∂ tT) atTop (𝓝 (Gs v)) :=by
  rw[←hj]
  refine Hn _
   (λ k=>(gw k).continuous.aestronglyMeasurable) hk
   (λ k=>GK _ λ x=> ?_) (GK _ qe)
  rw[Real.norm_of_nonneg (lw k x).1]
  exact(lw k x).2.2
 convert h1.sub (h2.const_mul 2) using 2
 ring
def jz (Q:(n:ℕ)→El (Ω n)) (v:ℝ) :Prop:=
 ∃T:(n:ℕ)→Ω n→ℝ,(∀n,Measurable (T n))∧
  ∀g:ku,
   Gz (λ n=>∫y,g (T n y)∂P n) atTop
    (𝓝 (∫x,g x∂Gq (-v/2) v.toNNReal))∧
   Gz (λ n=>∫y,g (T n y)∂Q n) atTop
    (𝓝 (∫x,g x∂Gq (v/2) v.toNNReal))
def A8 (C:ℝ) :Prop:=
 ∀b > (0:ℝ),∃t B:(n:ℕ)→Ω n→ℝ,
  Gz (λ n=>∫y,L n y*t n y∂P n) atTop (𝓝 0)∧
  ∀ᶠ n in atTop,qu (λ y=>L n y*t n y) (P n)∧qu (B n) (P n)∧
   (∫y,B n y∂P n)≤C+b∧
   ∀ᵐ y∂P n,0≤L n y∧0≤t n y∧(L n y*max 0 (1-t n y))^2≤B n y
set_option maxHeartbeats 900000 in
lemma sU {Q:(n:ℕ)→El (Ω n)} [∀n,dP (Q n)]
 (hm:∀n,Measurable (L n)) (hp:∀n y,0≤L n y)
 (hd:∀n,Q n=(P n).withDensity (λ y=>GA (L n y)))
 {v:ℝ} (hv:0≤v) (hs:jz P Q v) (g:ku) (b:ℝ) (hb:0 < b) :
 ∃K:ℝ,∀ᶠ n in atTop,∃F:Ω n→ℝ,
  qu (λ y=>g (F y)) (P n)∧
  qu (λ y=>F y^2-2*L n y*F y) (P n)∧
  (∀ᵐ y∂P n,0≤F y∧F y≤K)∧
  |(∫y,g (F y)∂P n)-∫x,g (Gs x)∂Gq (-v/2) v.toNNReal| ≤b∧
  (∫y,F y^2-2*L n y*F y∂P n)≤b-Gs v:=by
 obtain⟨T,hT,ht⟩:=hs
 let G:=Gq (-v/2) v.toNNReal
 let H:=Gq (v/2) v.toNNReal
 have h0:=(u0 G g).eventually (HO _ (Ir hb))
 have h1:=(tR hv).eventually (gt_mem_nhds (show -Gs v < b-Gs v by linarith))
 obtain⟨k,hk,EU⟩:=(h0.and h1).exists
 let F:=λ n y=>gw k (T n y)
 let gk:ku:=BoundedContinuousFunction.ofNormedAddCommGroup (λ x=>g (gw k x))
  (g.continuous.comp (gw k).continuous) ‖g‖ (λ _=>g.norm_coe_le_norm _)
 have h2:Gz (λ n=>∫y,g (F n y)∂P n) atTop (𝓝 (∫x,g (gw k x)∂G)) :=
  (ht gk).1
 have h3:Gz (λ n=>(∫y,F n y^2∂P n)-2*(∫y,F n y∂Q n)) atTop
  (𝓝 ((∫x,gw k x^2∂G)-2*(∫x,gw k x∂H))) :=
  ((ht (gw k^2)).1).sub (((ht (gw k)).2).const_mul 2)
 refine⟨k,?_⟩
 filter_upwards [h2.eventually (HO _ (Ir hb)),
  h3.eventually (gt_mem_nhds EU)] with n hn B4
 have hf:Measurable (F n) :=(gw k).continuous.measurable.comp (hT n)
 have fT:qu (λ y=>F n y^2) (P n) :=
  d9 (hT n) (gw k^2)
 have hi:=GY (dL (hm n) (hp n) (hd n))
 have ER:qu (λ y=>L n y*F n y) (P n) :=
  hi.smul_bdd ‖gw k‖ hf.aestronglyMeasurable
   (GK _ λ _=>(gw k).norm_coe_le_norm _)
 have z7:qu (λ y=>2*L n y*F n y) (P n) :=by
  simp_rw [mul_assoc]
  exact ER.const_mul _
 refine⟨F n,d9 hf g,fT.sub z7,
  GK _ (λ y=>⟨(lw k _).1,(lw k _).2.1⟩),?_,?_⟩
 ·rw[←Real.dist_eq]
  exact(dist_triangle _ (∫x,g (gw k x)∂G) _).trans
   ((HP (Metric.mem_ball.mp hn).le (Metric.mem_ball.mp hk).le).trans
    (HU (add_halves _)))
 ·rw[G7 fT z7]
  simp_rw [mul_assoc,integral_const_mul,←bz (hm n) (hp n) (hd n) (F n)]
  exact B4.le
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/arxiv-1802.07309.R2.lean (via LTS Wiki)
lemma kY {Q:(n:ℕ)→El (Ω n)} [∀n,dP (Q n)]
 (hm:∀n,Measurable (L n)) (hp:∀n y,0≤L n y)
 (hd:∀n,Q n=(P n).withDensity (λ y=>GA (L n y)))
 {v:ℝ} (hv:0≤v) (hs:jz P Q v) (vA:A8 P L (Gs v)) :
 gN P L (Gq (-v/2) v.toNNReal) :=by
 apply mQ _ _ _ hm
 intro g hg
 apply sn _ (λ _=>0) (λ _=>0) _ 0 Hy
  (λ b hb=>HQ λ _=>by simpa using hb.le)
 intro a ha b hb
 have hc:0 < b/3:=by linarith
 obtain⟨K,hK⟩:=sU P L hm hp hd hv hs g _ hc
 obtain⟨t,B,ht,hB⟩:=vA _ hc
 have oP:Gz (λ n=>(a+2*K)*(∫y,L n y*t n y∂P n)) atTop (𝓝 0) :=by
  simpa using ht.const_mul (a+2*K)
 refine⟨K,?_⟩
 filter_upwards [hK,hB,oP.eventually (gt_mem_nhds hc)] with n hn Dc jQ
 obtain⟨F,ig,iq,hf,hz,score⟩:=hn
 obtain⟨it,ib,Eg,post⟩:=Dc
 refine⟨_,hz.trans (by linarith:b/3≤b),?_⟩
 have h:=td _ (P n) (L n) (t n) (B n) F g a K ha hg
  (d9 (hm n) g) ig it ib iq post hf
 change (a+2*K)*(∫y,L n y*t n y∂P n) < b/3 at jQ
 linarith only[h,score,Eg,jQ]
end Projection
section Laplace
lemma qN {c x:ℝ} (hx: |x| ≤1) (hc: |x| ≤(c-1)/2) :
 Gs x≤1+x+(c/2)*x^2:=by
 have h:=(abs_le.mp (Real.exp_bound hx (by decide:0 < 3))).2
 norm_num [Finset.sum_range_succ,Nat.factorial] at h
 have he: |x|^3= |x| *x^2:=by rw[pow_succ',sq_abs]
 rw[he] at h
 linarith only[h,mul_le_mul_of_nonneg_right hc (sq_nonneg x),
  mul_nonneg (abs_nonneg x) (sq_nonneg x)]
lemma uz {X:Type} [MeasurableSpace X] {μ:El X} [dP μ]
 (F:X→ℝ) (hm:Measurable F) (h0:∫x,F x∂μ=0)
 (h1:∫x,F x^2∂μ=1) {K:ℝ} (hK:0 < K) (hb:∀ᵐ x∂μ, |F x| ≤K)
 {c:ℝ} (hc:1 < c) :
 ∃d > (0:ℝ),∀t:ℝ, |t| ≤d→
  (∫x,Gs (t*F x)∂μ)≤Gs (c*t^2/2) :=by
 have hi:qu F μ:=Integrable.of_bound hm.aestronglyMeasurable K
  (by simpa only[Real.norm_eq_abs] using hb)
 have hs:=GY h1
 refine⟨min 1 ((c-1)/2)/K,by have:=sub_pos.mpr hc;positivity,?_⟩
 intro t ht
 have ha:qu (λ x=>1+t*F x) μ:=
  (GN 1).add (hi.const_mul t)
 have hj:=hs.const_mul (c/2*t^2)
 have eP:(∫x,Gs (t*F x)∂μ)≤
  ∫x,(1+t*F x)+(c/2*t^2)*F x^2∂μ:=by
  apply HN (GK _ λ _=>(Real.exp_pos _).le) (ha.add hj)
  filter_upwards [hb] with x hx
  have Bc: |t*F x| ≤ min 1 ((c-1)/2) :=by
   rw[abs_mul]
   exact(mul_le_mul_of_nonneg_left hx (abs_nonneg t)).trans ((IF hK).mp ht)
  have h:=qN (Bc.trans (min_le_left _ _)) (Bc.trans (min_le_right _ _))
  simp only[Pi.add_apply]
  simpa only[mul_pow,mul_assoc] using h
 rw[GW ha hj,GW (GN _) (hi.const_mul _),
  integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
  h0,h1] at eP
 linarith only[eP,Real.add_one_le_exp (c*t^2/2)]
abbrev wy (k:ℕ) :=(Fin k→ℝ)×(Fin k→ℝ)
abbrev iL (P:El ℝ) (k:ℕ) :=
 (GG λ _:Fin k=>P).prod (GG λ _:Fin k=>P)
def ov {k:ℕ} (x:wy k) :=∑i,x.1 i*x.2 i
lemma eG {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
 {μ:El X} {ν:El Y} [SFinite ν]
 {p:X→Prop} {q:Y→Prop} (hp:∀ᵐ x∂μ,p x) (hq:∀ᵐ y∂ν,q y) :
 ∀ᵐ z∂μ.prod ν,p z.1∧q z.2:=
 (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hp).and
  (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hq)
lemma oe {P:El ℝ} (hP:GB P) {c:ℝ} (hc:1 < c) :
 ∃d > (0:ℝ),∀k:ℕ,∀t:ℝ, |t| ≤d→
  (∫x,Gs (t*ov x)∂iL P k)≤Gs (k*c*t^2/2) :=by
 have:=hP.1
 obtain⟨K,hK⟩:=hP.2.2.2
 have h0:∫x,x.1*x.2∂P.prod P=0:=by
  rw[H9 (λ z:ℝ=>z) (λ z:ℝ=>z),hP.2.1,mul_zero]
 have h1:∫x,(x.1*x.2)^2∂P.prod P=1:=by
  simp_rw [mul_pow]
  rw[H9 (λ z:ℝ=>z^2) (λ z:ℝ=>z^2),hP.2.2.1,mul_one]
 have hB:∀ᵐ x∂P.prod P, |x.1*x.2| ≤K^2+1:=by
  filter_upwards [eG hK hK] with x hx
  rw[abs_mul]
  exact(mul_le_mul hx.1 hx.2 (abs_nonneg _) ((abs_nonneg _).trans hx.1)).trans
   (by nlinarith)
 obtain⟨d,hd,hm⟩:=uz (λ x:ℝ×ℝ=>x.1*x.2) (by fun_prop)
  h0 h1 (by positivity:0 < K^2+1) hB hc
 refine⟨d,hd,?_⟩
 intro k t ht
 have he:=HJ ℝ ℝ (Fin k)
  (λ _=>P) (λ _=>P)
 unfold iL
 rw[←he.integral_comp']
 change (∫x:Fin k→ℝ×ℝ,Gs (t*∑i,(x i).1*(x i).2)
  ∂(GG λ _:Fin k=>P.prod P))≤_
 simp_rw [Finset.mul_sum,Real.exp_sum]
 rw[integral_fintype_prod_eq_pow (λ x:ℝ×ℝ=>Gs (t*(x.1*x.2))),
  Fintype.card_fin,show(k:ℝ)*c*t^2/2=k*(c*t^2/2) by ring,Real.exp_nat_mul]
 exact Hr (Hq λ _=>(Real.exp_pos _).le) (hm t ht) _
lemma qI {q:ℝ} (hq:0≤q) (fB:q < 1) :
 ∫z,Gs (q*z^2/2)∂bY=Gs (-(1/2)*Gu (1-q)) :=by
 let r:=q/(1-q)
 have hr:0≤ r:=div_nonneg hq (by linarith)
 have h:Measurable (λ y=>Gs (dR r y)) :=by unfold dR;fun_prop
 have hm:=dL h (λ _=>(Real.exp_pos _).le) (i0 hr)
 have he:1+r=(1-q)⁻¹:=by
  unfold r
  have:0 < 1-q:=by linarith
  field_simp
  ring
 have Aj (z:ℝ) :Gs (q*z^2/2)=
  Gs (-(1/2)*Gu (1-q))*Gs (dR r z) :=by
  rw[←Real.exp_add,dR,he,Real.log_inv]
  apply congrArg Gs
  unfold r
  have:0 < 1-q:=by linarith
  field_simp
  ring
 simp_rw [Aj]
 rw[integral_const_mul,hm,mul_one]
lemma lI {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
 {μ:El X} {ν:El Y} [SFinite ν] {F:X×Y→ℝ}
 (hm:Measurable F) (hp:∀x,0≤F x)
 (hi:∀x,qu (λ y=>F (x,y)) ν)
 (hj:qu (λ x=>∫y,F (x,y)∂ν) μ) :
 qu F (μ.prod ν) :=by
 apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
 refine⟨GK _ hi,?_⟩
 simpa only[Real.norm_of_nonneg (hp _)] using hj
lemma nr {X:Type} [MeasurableSpace X] {μ:El X} [IsFiniteMeasure μ]
 (T:X→ℝ) (hm:Measurable T)
 (hi:∀t:ℝ,qu (λ x=>Gs (t*T x)) μ)
 (s q:ℝ) (hq:0≤q) (fB:q < 1)
 (hb:∀z:ℝ,(∫x,Gs ((s*z)*T x)∂μ)≤Gs (q*z^2/2)) :
 qu (λ x=>Gs ((s*T x)^2/2)) μ∧
 (∫x,Gs ((s*T x)^2/2)∂μ)≤Gs (-(1/2)*Gu (1-q)) :=by
 let F:=λ p:ℝ×X=>Gs ((s*p.1)*T p.2)
 have hf:Measurable F:=by unfold F;fun_prop
 have q2:=qI hq fB
 have hz:qu (λ z=>Gs (q*z^2/2)) bY:=
  HX (q2.trans_ne (Real.exp_pos _).ne')
 have zi:qu (λ z=>∫x,F (z,x)∂μ) bY:=by
  refine hz.mono' hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  refine GK _ λ z=> ?_
  rw[Real.norm_of_nonneg (Hq λ _=>(Real.exp_pos _).le)]
  exact hb z
 have Aa:=lI hf (λ _=>(Real.exp_pos _).le) (λ z=>hi (s*z)) zi
 have he (x:X) :(∫z,F (z,x)∂bY)=Gs ((s*T x)^2/2) :=by
  unfold F bY
  simp_rw [mul_right_comm s _ (T x)]
  rw[pX]
  simp
 constructor
 ·simp_rw [←he]
  exact Aa.integral_prod_right
 ·simp_rw [←he]
  rw[←Ij F Aa,G9 F Aa,←q2]
  exact Hb zi hz hb
lemma ru {X:Type} [MeasurableSpace X] {μ:El X} [dP μ]
 (T:X→ℝ) (hm:Measurable T)
 (hi:∀t:ℝ,qu (λ x=>Gs (t*T x)) μ)
 {a d:ℝ} (ha:0≤a)
 (hb:∀t:ℝ, |t| ≤d→(∫x,Gs (t*T x)∂μ)≤Gs (a*t^2/2))
 {r:ℝ} (hr:r≤a*d/2) (t:ℝ) :
 (∫x in {x | |T x| ≤ r},Gs (t*T x)∂μ)≤Gs (a*t^2/2) :=by
 by_cases ht: |t| ≤d
 ·exact(setIntegral_le_integral (hi t)
   (GK _ λ _=>(Real.exp_pos _).le)).trans (hb t ht)
 have he:MeasurableSet {x | |T x| ≤ r} :=measurableSet_le hm.abs GU
 have eP:(∫x in {x | |T x| ≤ r},Gs (t*T x)∂μ)≤
  ∫_ in {x | |T x| ≤ r},Gs (a*t^2/2)∂μ:=by
  apply HB (hi t).restrict (GN _)
  filter_upwards [Je he] with x hx
  apply G1.mpr
  have Bc:=(show |T x| ≤ r from hx).trans hr
  calc
   _≤ |t| * |T x| :=by rw[←abs_mul];exact le_abs_self _
   _≤ |t| *(a* |t| /2) :=mul_le_mul_of_nonneg_left
    (Bc.trans (by gcongr;exact(not_le.mp ht).le)) (abs_nonneg _)
   _= _:=by rw[show |t| *(a* |t| /2)=a*|t|^2/2 by ring,sq_abs]
 refine eP.trans ?_
 have h:=setIntegral_le_integral (μ:=μ) (s:= {x | |T x| ≤ r})
  (GN (Gs (a*t^2/2))) (GK _ λ _=>(Real.exp_pos _).le)
 simpa using h
def wL (b x:ℝ) :=Gs x*max 0 (1-x/b)
lemma mC (b x:ℝ) :0≤wL b x:=
 mul_nonneg (Real.exp_pos _).le (Hk _ _)
lemma qi (b x:ℝ) :wL b x≤Gs ((1-1/b)*x) :=by
 rw[show(1-1/b)*x=x+ -(x/b) by ring,Real.exp_add]
 apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
 exact Iv (Real.exp_pos _).le (by linarith[Real.add_one_le_exp (-(x/b))])
lemma wu {b:ℝ} (hb:1≤b) (x:ℝ) :wL b x≤Gs b:=by
 have mE:0 < b:=by linarith
 by_cases hx:x≤b
 ·apply (qi _ _).trans
  apply G1.mpr
  have h:0≤1-1/b:=HY.mpr (by rw[IE mE,one_mul];exact hb)
  have h' :=mul_le_mul_of_nonneg_left hx h
  exact h'.trans (mul_le_of_le_one_left mE.le (sub_le_self _ (by positivity)))
 ·have h:1-x/b≤0:=sub_nonpos.mpr (by rw[IF mE,one_mul];exact(not_le.mp hx).le)
  rw[wL,max_eq_left h,mul_zero]
  exact(Real.exp_pos _).le
lemma xr {X:Type} [MeasurableSpace X] {μ:El X} [dP μ]
 (S:X→ℝ) {n c d:ℝ} (hn:0 < n) (hc:0≤ c)
 (Bj:∀t:ℝ, |t| ≤d→(∫x,Gs (t*S x)∂μ)≤Gs (n*c*t^2/2))
 (hi:∀t:ℝ,qu (λ x=>Gs (t*S x)) μ)
 {β b ε:ℝ} (hb:1≤b) (tg:0 < β) (he:β*ε≤d)
 {y:ℝ} (hy: |y| ≤ε*n) :
 (∫x,wL b (β/n*S x*y)∂μ)≤Gs ((Gt (c*β^2/n)*y)^2/2) :=by
 let a:=1-1/b
 have hp:0 < b:=by linarith
 have ha:0≤a:=HY.mpr (by rw[IE hp,one_mul];exact hb)
 have zl:a≤1:=sub_le_self _ (by positivity)
 have ht: |a*(β/n)*y| ≤β/n* |y| :=by
  rw[abs_mul,abs_mul,abs_of_nonneg ha,abs_of_pos (div_pos tg hn)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) zl) (abs_nonneg _)
 have oP: |a*(β/n)*y| ≤d:=by
  refine ht.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_)
  rw[show β/n*(ε*n)=β*ε by field_simp]
  exact he
 have eP:(∫x,wL b (β/n*S x*y)∂μ)≤
  ∫x,Gs (a*(β/n)*y*S x)∂μ:=by
  apply HN (GK _ λ _=>mC _ _) (hi _)
  refine GK _ λ x=> ?_
  refine(qi _ _).trans (HU ?_)
  unfold a
  congr 1
  ring
 refine eP.trans ((Bj _ oP).trans (G1.mpr ?_))
 rw[mul_pow (Gt _),Real.sq_sqrt (by positivity)]
 have za:=Hr (abs_nonneg _) ht 2
 rw[sq_abs,mul_pow (β/n) |y|,sq_abs] at za
 calc
  _≤n*c*((β/n)^2*y^2)/2:=by gcongr
  _= _:=by field_simp
lemma uG {Y:Type} [MeasurableSpace Y] {ν:El Y} [dP ν]
 (T:Y→ℝ) (hi:∀t:ℝ,qu (λ y=>Gs (t*T y)) ν)
 {n a d:ℝ} (hn:0 < n)
 (Bj:∀t:ℝ, |t| ≤d→(∫y,Gs (t*T y)∂ν)≤Gs (a*n*t^2/2))
 {ε t δ:ℝ} (ht:0 < t) (hd:t≤d) (he:a*t≤ε) (jr:δ=ε*t/4) :
 ∃g:Y→ℝ,qu g ν∧(∀y,0≤g y)∧
  (∀y,ε*n < |T y| →Gs (δ*n)≤g y)∧
  (∫y,g y∂ν)≤2*Gs (-δ*n) :=by
 let g:=λ y=>Gs ((δ-ε*t)*n)*(Gs (t*T y)+Gs (-t*T y))
 refine⟨g,((hi t).add (hi (-t))).const_mul _,λ _=>by unfold g;positivity,?_,?_⟩
 ·intro y hy
  calc
   _≤Gs ((δ-ε*t)*n)*Gs (t*|T y|) :=by
    rw[←Real.exp_add,G1]
    linarith[Iu hy ht]
   _≤_:=by
    unfold g
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases le_total 0 (T y) with h|h
    ·rw[abs_of_nonneg h]
     exact le_add_of_nonneg_right (Real.exp_pos _).le
    ·rw[Jn h,mul_neg,←neg_mul]
     exact le_add_of_nonneg_left (Real.exp_pos _).le
 ·unfold g
  rw[integral_const_mul,GW (hi _) (hi _)]
  have h1:=Bj t (by rwa [abs_of_pos ht])
  have h2:=Bj (-t) (by rwa [abs_neg,abs_of_pos ht])
  rw[neg_sq] at h2
  refine(mul_le_mul_of_nonneg_left (HP h1 h2) (Real.exp_pos _).le).trans ?_
  rw[←two_mul,mul_left_comm,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply G1.mpr
  rw[jr]
  linarith only[mul_le_mul_of_nonneg_right he (mul_pos hn ht).le]
lemma sy {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
 {μ:El X} {ν:El Y} [dP μ] [dP ν]
 (S:X→ℝ) (T:Y→ℝ) (hS:Measurable S) (hT:Measurable T)
 (hi:∀t:ℝ,qu (λ x=>Gs (t*S x)) μ)
 (hj:∀t:ℝ,qu (λ y=>Gs (t*T y)) ν)
 {n a c β d ε t δ:ℝ} (hn:0 < n) (ha:0 < a) (hc:0 < c) (tg:0 < β)
 (h1:∀u:ℝ, |u| ≤d→(∫x,Gs (u*S x)∂μ)≤Gs (n*c*u^2/2))
 (h2:∀u:ℝ, |u| ≤d→(∫y,Gs (u*T y)∂ν)≤Gs (a*n*u^2/2))
 (rI:β*ε≤d) (hr:ε≤a*d/2) (ht:0 < t) (hd:t≤d)
 (he:a*t≤ε) (jr:δ=ε*t/4) (hb:1≤δ*n) (nM:a*(c*β^2) < 1) :
 (∫p,wL (δ*n) (β/n*S p.1*T p.2)∂μ.prod ν)≤
  Gs (-(1/2)*Gu (1-a*(c*β^2)))+2*Gs (-δ*n) :=by
 let E:= {y | |T y| ≤ε*n}
 have hE:MeasurableSet E:=measurableSet_le hT.abs GU
 let s:=Gt (c*β^2/n)
 have jQ (z:ℝ) :(∫y in E,Gs (s*z*T y)∂ν)≤
  Gs (a*(c*β^2)*z^2/2) :=by
  have Ca:ε*n≤a*n*d/2:=by linarith only[mul_le_mul_of_nonneg_right hr hn.le]
  apply (ru T hT hj (mul_pos ha hn).le h2 Ca (s*z)).trans
  apply HU
  congr 1
  unfold s
  rw[mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
 obtain⟨Aa,hF⟩:=nr (μ:=ν.restrict E) T hT (λ t=>(hj t).restrict)
  s _ (by positivity:0≤a*(c*β^2)) nM jQ
 let F:=λ y=>Gs ((s*T y)^2/2)
 have DU:qu (E.indicator F) ν:=(integrable_indicator_iff hE).mpr Aa
 obtain⟨g,hg,E3,vf,qx⟩:=uG T hj hn h2 ht hd he jr
 let H:=λ p:X×Y=>wL (δ*n) (β/n*S p.1*T p.2)
 have DT:qu H (μ.prod ν) :=by
  refine Integrable.of_bound ?_ (Gs (δ*n)) ?_
  ·unfold H wL
   fun_prop
  ·refine GK _ λ p=> ?_
   rw[Real.norm_of_nonneg (show 0≤H p from mC _ _)]
   exact wu hb _
 rw[Ij H DT]
 have eP:(∫y,∫x,H (x,y)∂μ∂ν)≤∫y,E.indicator F y+g y∂ν:=by
  apply Hb DT.integral_prod_right (DU.add hg)
  intro y
  change (∫x,H (x,y)∂μ)≤E.indicator F y+g y
  by_cases hy:y∈E
  ·rw[H4 hy]
   exact le_add_of_le_of_nonneg (xr S hn hc.le h1 hi hb tg rI hy) (E3 y)
  ·rw[Hm hy,zero_add]
   apply Ix _ (vf y (not_le.mp hy))
   have hu:=HN (μ:=μ) (f:=λ x=>H (x,y))
    (GK _ λ _=>mC _ _) (GN (Gs (δ*n)))
    (GK _ λ _=>wu hb _)
   simpa only[integral_const,probReal_univ,one_smul] using hu
 rw[GW DU hg,IS hE] at eP
 exact eP.trans (HP hF qx)
lemma aO {X:Type} [TopologicalSpace X] [MeasurableSpace X]
 [OpensMeasurableSpace X] {μ:El X} [IsFiniteMeasure μ]
 {s:Set X} (hs:IsCompact s) (hp:∀ᵐ x∂μ,x∈s)
 {f:X→ℝ} (hf:Continuous f) :qu f μ:=by
 obtain⟨C,hC⟩:=hs.exists_bound_of_continuousOn hf.continuousOn
 exact Integrable.of_bound hf.aestronglyMeasurable C (hp.mono λ _ hx=>hC _ hx)
lemma nY {P:El ℝ} (hP:GB P) (k:ℕ) :
 ∃s:Set (Fin k→ℝ),IsCompact s∧∀ᵐ x∂(GG λ _:Fin k=>P),x∈s:=by
 have:=hP.1
 obtain⟨K,hK⟩:=hP.2.2.2
 refine⟨Set.univ.pi (λ _=>Gx (-K) K),isCompact_univ_pi (λ _=>Hw),?_⟩
 simp only[Set.mem_univ_pi]
 exact eventually_all.mpr λ i=>Measure.tendsto_eval_ae_ae.eventually
  (hK.mono λ _ hx=>abs_le.mp hx)
lemma iM {P:El ℝ} (hP:GB P) (k:ℕ) (t:ℝ) :
 qu (λ x=>Gs (t*ov x)) (iL P k) :=by
 have:=hP.1
 obtain⟨s,hs,hx⟩:=nY hP k
 apply aO (hs.prod hs) (eG hx hx)
 unfold ov
 fun_prop
lemma pb {α β b:ℝ} (nM:α*β^2 < 1) (hb:0 < b) :
 ∃c > (1:ℝ),α*c^2*(c*β^2) < 1∧
  Gs (-(1/2)*Gu (1-α*c^2*(c*β^2))) < Gs (ly α β)+b:=by
 let q:=λ c:ℝ=>α*c^2*(c*β^2)
 have h1:q 1 < 1:=by simpa[q] using nM
 have hq:ContinuousAt q 1:=by unfold q;fun_prop
 have hf:ContinuousAt (λ c=>Gs (-(1/2)*Gu (1-q c))) 1:=
  by have lN:=(sub_pos.mpr h1).ne';fun_prop
 have h:=(hq.eventually (gt_mem_nhds h1)).and (hf.eventually
  (gt_mem_nhds (show Gs (-(1/2)*Gu (1-q 1)) < Gs (ly α β)+b by
   simpa[q,ly] using lt_add_of_pos_right (Gs (ly α β)) hb)))
 obtain⟨c,hc,hh⟩:=((show ∀ᶠ c:ℝ in 𝓝[>] 1,1 < c from eventually_mem_nhdsWithin).and
  (h.filter_mono Ji)).exists
 exact⟨c,hc,hh⟩
set_option maxHeartbeats 600000 in
lemma oL {U V:El ℝ} (hu:GB U) (hv:GB V)
 {α β:ℝ} (ha:0 < α) (tg:0 < β) (nM:α*β^2 < 1)
 (M:ℕ→ℕ) (hM:Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 α))
 (b:ℝ) (hb:0 < b) :
 ∃δ > (0:ℝ),∀ᶠ n:ℕ in atTop,
  (∫p,wL (δ*n) (β/n*ov p.1*ov p.2)
   ∂(iL U n).prod (iL V (M n)))≤Gs (ly α β)+b:=by
 have:=hu.1
 have:=hv.1
 obtain⟨c,hc,hq,zz⟩:=pb nM (Ir hb)
 have xN:0 < c:=by linarith
 let a:=α*c^2
 have zl:0 < a:=by unfold a;positivity
 obtain⟨du,Fe,hS⟩:=oe hu hc
 obtain⟨dv,Fd,hT⟩:=oe hv hc
 let d:=min du dv
 let ε:=min (d/β) (a*d/2)
 let t:=min d (ε/a)
 let δ:=ε*t/4
 have hd:0 < d:=lt_min Fe Fd
 have he:0 < ε:=lt_min (by positivity) (by positivity)
 have ht:0 < t:=lt_min hd (by positivity)
 have jr:0 < δ:=by unfold δ;positivity
 have zU:Gz (λ n:ℕ=>δ*n) atTop atTop:=
  HK.const_mul_atTop jr
 have zE:Gz (λ n:ℕ=>2*Gs (-δ*n)) atTop (𝓝 0) :=by
  simpa only[Function.comp_def,neg_mul,mul_zero] using
   (Real.tendsto_exp_neg_atTop_nhds_zero.comp zU).const_mul 2
 have hr:α*c < a:=by
  unfold a
  exact Iu (by nlinarith) ha
 refine⟨δ,jr,?_⟩
 filter_upwards [(hM.mul_const c).eventually (gt_mem_nhds hr),
  zU.eventually (Ia 1),
  zE.eventually (gt_mem_nhds (Ir hb)),IP 0] with n hn yu oP EL
 have DP:0 < (n:ℝ) :=by exact_mod_cast EL
 have Ga:(M n:ℝ)*c≤a*n:=by
  change (M n:ℝ)/n*c < a at hn
  rw[div_mul_eq_mul_div] at hn
  exact((div_lt_iff₀ DP).mp hn).le
 have eP:∀u:ℝ, |u| ≤d→
  (∫y,Gs (u*ov y)∂iL V (M n))≤Gs (a*n*u^2/2) :=by
  intro u h
  refine(hT (M n) _ (h.trans (min_le_right _ _))).trans (G1.mpr ?_)
  gcongr
 have Aj:β*ε≤d:=by
  rw[mul_comm]
  exact(IF tg).mp (min_le_left _ _)
 have vd:a*t≤ε:=by
  rw[mul_comm]
  exact(IF zl).mp (min_le_right _ _)
 have h:=sy ov ov (by unfold ov;fun_prop) (by unfold ov;fun_prop)
  (iM hu n) (iM hv (M n)) DP zl xN tg
  (λ u h=>hS n u (h.trans (min_le_left _ _))) eP Aj (min_le_right _ _) ht
  (min_le_left _ _) vd rfl yu hq
 refine h.trans ?_
 change 2*Gs (-δ*n) < b/2 at oP
 unfold a
 linarith only[zz,oP]
end Laplace
section Posterior
lemma wP {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
 (μ:El X) (ν:El Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
 qv (λ p:(X×X)×Y×Y=>((p.1.1,p.2.1),(p.1.2,p.2.2)))
  ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) :=by
 have a:=G4 μ μ (ν.prod ν)
 have b:=(G4 μ ν ν).symm
 have c:=Hz (μ:=μ) (ν:=ν)
 have e:=(G4 ν μ ν).comp ((c.prod (MeasurePreserving.id ν)).comp b)
 exact(G4 μ ν (μ.prod ν)).symm.comp
  (((MeasurePreserving.id μ).prod e).comp a)
end Posterior
section MatrixPairs
def a7 {n m:ℕ} (a b:dY n m) :=∑i,∑j,a i j*b i j
lemma oi (a b y:dY n m) :
 aV a y*aV b y=Gs (a7 a b)*aV (a+b) y:=by
 unfold aV a7
 rw[←Real.exp_add,←Real.exp_add]
 apply congrArg Gs
 simp only[←Finset.sum_add_distrib,Pi.add_apply]
 apply GJ rfl
 intro i _
 apply GJ rfl
 intro j _
 ring
lemma fZ (a:dY n m) :∫y,aV a y∂GD n m=1:=by
 have:=bw n m
 have:dP ((GD n m).map (λ x i j=>a i j+x i j)) :=
  G8 (Measurable.aemeasurable (by fun_prop))
 exact dL (by unfold aV;fun_prop) (λ _=>(Real.exp_pos _).le) (mM a)
lemma sb (hb:0≤β) (u:wy n) (v:wy m) :
 a7 (a8 β n m (u.1,v.1)) (a8 β n m (u.2,v.2))=β/n*ov u*ov v:=by
 unfold a7 ov a8
 rw[show β/n*(∑i,u.1 i*u.2 i)=∑i,β/n*(u.1 i*u.2 i) by rw[Finset.mul_sum],Finset.sum_mul]
 refine GJ rfl λ i _=> ?_
 rw[Finset.mul_sum]
 refine GJ rfl λ j _=> ?_
 linear_combination u.1 i*u.2 i*v.1 j*v.2 j*
  Real.sq_sqrt (div_nonneg hb (Nat.cast_nonneg n))
lemma e4 {U V:El ℝ} (hu:GB U) (hv:GB V)
 (n m:ℕ) :∃s:Set (k8 n m),IsCompact s∧∀ᵐ p∂ch U V n m,p∈s:=by
 have:=hv.1
 obtain⟨s,hs,hx⟩:=nY hu n
 obtain⟨t,ht,hy⟩:=nY hv m
 exact⟨s×ˢ t,hs.prod ht,eG hx hy⟩
def bj (μ:El (k8 n m)) (β:ℝ) (f:ℝ→ℝ) (y:dY n m) :=
 ∫p,aV (a8 β n m p.1) y*aV (a8 β n m p.2) y*
  f (a7 (a8 β n m p.1) (a8 β n m p.2))∂μ.prod μ
lemma ko {μ:El (k8 n m)} [dP μ]
 {f:ℝ→ℝ} (hf:Continuous f) (β:ℝ) :Measurable (bj μ β f) :=by
 unfold bj
 apply StronglyMeasurable.measurable
 apply Im
 unfold Function.uncurry aV a7 a8
 fun_prop
lemma gW (hb:0≤β) (y:dY n m) :
 bj (ch Pu Pv n m) β (λ _=>1) y=GC Pu Pv β n m y^2:=by
 simp only[bj,mul_one,dQ hb,sq]
 exact H9 (λ p=>aV (a8 β n m p) y) (λ p=>aV (a8 β n m p) y)
set_option maxHeartbeats 600000 in
lemma jY {U V:El ℝ} (hu:GB U) (hv:GB V)
 (hb:0≤β) (n m:ℕ) {f:ℝ→ℝ} (hf:Continuous f) (hp:∀x,0≤f x) :
 qu (bj (ch U V n m) β f) (GD n m)∧
 (∫y,bj (ch U V n m) β f y∂GD n m)=
  ∫p,Gs (β/n*ov p.1*ov p.2)*f (β/n*ov p.1*ov p.2)
   ∂(iL U n).prod (iL V m) :=by
 have:=hu.1
 have:=hv.1
 have:=bw n m
 let μ:=ch U V n m
 let A:=a8 β n m
 let W:=λ p:k8 n m×k8 n m=>a7 (A p.1) (A p.2)
 let F:=λ p:(k8 n m×k8 n m)×dY n m=>
  aV (A p.1.1) p.2*aV (A p.1.2) p.2*f (W p.1)
 have hw:Continuous W:=by unfold W A a7 a8;fun_prop
 have hm:Measurable F:=by
  unfold F A aV a8
  fun_prop
 have z6:Continuous (λ p=>Gs (W p)*f (W p)) :=by fun_prop
 have h0 (p:k8 n m×k8 n m) :
  (∫y,F (p,y)∂GD n m)=Gs (W p)*f (W p) :=by
  unfold F W
  simp_rw [oi]
  rw[integral_mul_const,integral_const_mul,fZ,mul_one]
 have hi:qu F ((μ.prod μ).prod (GD n m)) :=by
  apply lI hm
  ·exact λ p=>mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (hp _)
  ·intro p
   unfold F
   simp_rw [oi]
   exact((GY (fZ _)).const_mul _).mul_const _
  ·simp_rw [h0]
   obtain⟨s,hs,hx⟩:=e4 hu hv n m
   exact aO (hs.prod hs) (eG hx hx) z6
 refine⟨hi.integral_prod_right,?_⟩
 change (∫y,∫p,F (p,y)∂μ.prod μ∂GD n m)= _
 rw[←Ij F hi,G9 F hi]
 simp_rw [h0]
 have DA:=wP (GG λ _:Fin n=>U) (GG λ _:Fin m=>V)
 unfold μ ch
 rw[←DA.map_eq,integral_map DA.measurable.aemeasurable z6.aestronglyMeasurable]
 refine GQ (GK _ λ p=> ?_)
 unfold W A
 dsimp only
 rw[sb hb p.1 p.2]
lemma iP {U V:El ℝ} (hu:GB U) (hv:GB V)
 (β:ℝ) (y:dY n m) :
 bj (ch U V n m) β id y=
  ∑i,∑j,(∫p,aV (a8 β n m p) y*a8 β n m p i j∂ch U V n m)^2:=by
 have:=hu.1
 have:=hv.1
 obtain⟨s,hs,hx⟩:=e4 hu hv n m
 have B0:=hs.prod hs
 have Dv:=eG hx hx
 unfold bj a7
 simp only[id_eq,Finset.mul_sum]
 rw[integral_finsetSum]
 ·refine GJ rfl λ i _=> ?_
  rw[integral_finsetSum]
  ·refine GJ rfl λ j _=> ?_
   let g:=λ p=>aV (a8 β n m p) y*a8 β n m p i j
   rw[sq,←H9 g g]
   refine GQ (GK _ λ p=> ?_)
   unfold g
   ring
  ·intro j _
   apply aO B0 Dv
   unfold aV a8
   fun_prop
 ·intro i _
  apply aO B0 Dv
  unfold aV a8
  fun_prop
lemma fs {U V:El ℝ} (hu:GB U) (hv:GB V)
 (β:ℝ) (y:dY n m) :0≤bj (ch U V n m) β id y:=by
 rw[iP hu hv]
 exact Hi λ _ _=>Hi λ _ _=>sq_nonneg _
lemma qJ {U V:El ℝ} (hu:GB U) (hv:GB V)
 (hb:0≤β) (n m:ℕ) :∃C:ℝ,∀y:dY n m,
  bj (ch U V n m) β id y≤C*GC U V β n m y^2:=by
 have:=hu.1
 have:=hv.1
 obtain⟨s,hs,hx⟩:=e4 hu hv n m
 let W:=λ p:k8 n m×k8 n m=>a7 (a8 β n m p.1) (a8 β n m p.2)
 have hw:Continuous W:=by unfold W a7 a8;fun_prop
 obtain⟨C,hC⟩:=(hs.prod hs).exists_bound_of_continuousOn hw.continuousOn
 refine⟨C,λ y=> ?_⟩
 rw[←gW hb]
 unfold bj
 rw[←integral_const_mul]
 apply HB
 ·apply aO (hs.prod hs) (eG hx hx)
  unfold aV a7 a8
  fun_prop
 ·apply aO (hs.prod hs) (eG hx hx)
  unfold aV a8
  fun_prop
 filter_upwards [eG hx hx] with p hp
 have h:=(le_abs_self (W p)).trans (by simpa only[Real.norm_eq_abs] using hC p hp)
 rw[mul_one,mul_comm C]
 exact mul_le_mul_of_nonneg_left h (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
def kX (U V:El ℝ) (β:ℝ) (n m:ℕ) (y:dY n m) :=
 bj (ch U V n m) β id y/GC U V β n m y
lemma iU {U V:El ℝ} (hu:GB U) (hv:GB V)
 (hb:0≤β) (n m:ℕ) :qu (kX U V β n m) (GD n m) :=by
 have:=hu.1
 have:=hv.1
 obtain⟨C,hC⟩:=qJ hu hv hb n m
 have hm:=ko (μ:=ch U V n m) Jm β
 have hl:=bf (Pu:=U) (Pv:=V) (n:=n) (m:=m) hb
 refine((GY (eK (Pu:=U) (Pv:=V) (n:=n) (m:=m) hb)).const_mul C).mono'
  (hm.div hl).aestronglyMeasurable ?_
 refine GK _ λ y=> ?_
 have hp:=a9 (Pu:=U) (Pv:=V) hb y
 unfold kX
 rw[Real.norm_of_nonneg (div_nonneg (fs hu hv β y) hp.le),
  IE hp,mul_assoc,←sq]
 exact hC y
def nU (b x:ℝ) :=max 0 (1-x/b)
lemma qQ {U V:El ℝ} (hu:GB U) (hv:GB V)
 (hb:0≤β) (y:dY n m) (b:ℝ) :
 GC U V β n m y^2-bj (ch U V n m) β id y/b≤
  bj (ch U V n m) β (nU b) y:=by
 have:=hu.1
 have:=hv.1
 obtain⟨s,hs,hx⟩:=e4 hu hv n m
 rw[←gW hb]
 unfold bj
 rw[←integral_div,←G7]
 ·apply Hb
  ·apply aO (hs.prod hs) (eG hx hx)
   unfold aV a8 a7
   fun_prop
  ·apply aO (hs.prod hs) (eG hx hx)
   unfold aV a8 a7 nU
   fun_prop
  intro p
  simp only[id_eq,mul_one,mul_div_assoc]
  rw[←mul_one_sub]
  exact mul_le_mul_of_nonneg_left (Ho _ _)
   (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
 ·apply aO (hs.prod hs) (eG hx hx)
  unfold aV a8
  fun_prop
 ·apply aO (hs.prod hs) (eG hx hx)
  unfold aV a8 a7
  fun_prop
lemma qE {L D B b:ℝ} (hL:0 < L) (hD:0≤D) (hB:0≤B) (hb:0≤b)
 (h:L^2-D/b≤B) :
 (L*max 0 (1-D/b/L^2))^2≤B:=by
 have ht:0≤D/b/L^2:=by positivity
 rw[mul_pow,sq (max _ _)]
 apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Hk (0:ℝ) (1-D/b/L^2))
  (Iv HT (sub_le_self _ ht))) (sq_nonneg L)).trans
 rw[mul_max_of_nonneg _ _ (sq_nonneg L),mul_zero,mul_sub,mul_one,
  mul_div_cancel₀ _ (pow_ne_zero _ hL.ne')]
 exact Iv hB h
def k9 (U V:El ℝ) (β:ℝ) (M:ℕ→ℕ) :Prop:=
 Gz (λ n:ℕ=>(∫y,kX U V β n (M n) y∂GD n (M n))/n) atTop (𝓝 0)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/arxiv-1802.07309.R2.H3.R1.lean (via LTS Wiki)
set_option maxHeartbeats 500000 in
lemma lA {U V:El ℝ} (hu:GB U) (hv:GB V)
 (ha:0 < α) (tg:0 < β) (nM:α*β^2 < 1)
 (M:ℕ→ℕ) (hM:Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 α))
 (hr:k9 U V β M) :
 A8 (λ n=>GD n (M n)) (λ n=>GC U V β n (M n))
  (Gs (ly α β)) :=by
 have:=hu.1
 have:=hv.1
 intro b hb
 obtain⟨δ,jr,hd⟩:=oL hu hv ha tg nM M hM b hb
 let L:=λ n=>GC U V β n (M n)
 let D:=λ n=>bj (ch U V n (M n)) β id
 let B:=λ n=>bj (ch U V n (M n)) β (nU (δ*n))
 let t:=λ n y=>D n y/(δ*n)/(L n y)^2
 have hL (n:ℕ) (y:dY n (M n)) :0 < L n y:=a9 tg.le _
 have he (n:ℕ) :(λ y=>L n y*t n y)=λ y=>kX U V β n (M n) y/(δ*n) :=by
  funext y
  change L n y*(D n y/(δ*n)/(L n y)^2)=D n y/L n y/(δ*n)
  rw[sq,←div_div,mul_div_assoc',mul_div_cancel₀ _ (hL n y).ne',div_right_comm]
 refine⟨t,B,?_,?_⟩
 ·have h' :Gz (λ n:ℕ=>
   (∫y,kX U V β n (M n) y∂GD n (M n))/n/δ) atTop (𝓝 0) :=by
   simpa only[zero_div] using Filter.Tendsto.div_const hr δ
  change Gz (λ n=>∫y,L n y*t n y∂GD n (M n)) atTop (𝓝 0)
  refine h'.congr (λ n=> ?_)
  rw[he,integral_div,div_div,mul_comm (n:ℝ)]
 filter_upwards [hd] with n hn
 have hC:Continuous (nU (δ*n)) :=by unfold nU;fun_prop
 have hp:∀x,0≤nU (δ*n) x:=λ _=>Hk _ _
 have hB:=jY hu hv tg.le n (M n) hC hp
 refine⟨?_,hB.1,hB.2.trans_le hn,?_⟩
 ·change qu (λ y=>L n y*t n y) _
  rw[he]
  exact(iU hu hv tg.le n (M n)).div_const _
 refine GK _ λ y=> ?_
 have hD:0≤D n y:=fs hu hv β _
 have Dc:0≤B n y:=Hq λ _=>
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (hp _)
 have hl:=hL n y
 refine⟨hl.le,show 0≤D n y/(δ*n)/(L n y)^2 by positivity,?_⟩
 exact qE hl hD Dc (by positivity:0≤δ*n) (qQ hu hv tg.le _ _)
end MatrixPairs
def nk (U V:El ℝ) (α β:ℝ) (M:ℕ→ℕ) :=
 jz (λ n=>GD n (M n)) (λ n=>GF U V β n (M n)) (ly α β)
lemma uY
 (r5:∀(U V:El ℝ),GB U→ GB V→
  ∀a b:ℝ,(a,b)∈interior (Gamma U V)→∀M:ℕ→ℕ,
  Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a)→k9 U V b M)
 (zH:∀(U V:El ℝ),GB U→ GB V→
  ∀a b:ℝ,0 < a→0 < b→a*b^2 < 1→∀M:ℕ→ℕ,
  Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a)→nk U V a b M) :
 type_of% @OMA.S_arxiv_1802_07309.main:=by
 intro U V hu hv a b hi M hm f
 have:=hu.1
 have:=hv.1
 have hp:∀n,dP (GD n (M n)) :=λ n=>bw n _
 have hq:∀n,dP (GF U V b n (M n)) :=
  λ n=>iD U V b n _
 obtain⟨ha,hb,_⟩:=jf hi
 have nM:=s7 hu hv hi
 have Dy:=r7 ha.le nM
 have vA:=lA hu hv ha hb nM M hm (r5 U V hu hv a b hi M hm)
 have hs:=zH U V hu hv a b ha hb nM M hm
 have hl:=kY (λ n=>GD n (M n))
  (λ n=>GC U V b n (M n)) (λ n=>bf hb.le)
  (λ n y=>(a9 hb.le y).le)
  (Q:=λ n=>GF U V b n (M n)) (λ n=>fe hb.le)
  Dy hs vA
 have h:=vi hb.le M (ly a b) Dy hl f
 rw[show -ly a b/2=1/4*Gu (1-a*b^2) by unfold ly;ring,
  show ly a b/2= -(1/4)*Gu (1-a*b^2) by unfold ly;ring] at h
 exact h
section Slope
lemma jG (c d:ℝ) (h:c^2+d^2=1) :
 qv (λ p:ℝ×ℝ=>c*p.1+d*p.2) (bY.prod bY) bY:=by
 have hi:=indepFun_prod (μ:=bY) (ν:=bY)
  (X:=λ x=>c*x) (Y:=λ y=>d*y) (by fun_prop) (by fun_prop)
 have hc:(bY.prod bY).map (λ p=>c*p.1)=
  Gq (c*0) (⟨c^2,sq_nonneg c⟩*1) :=by
  rw[←Function.comp_def,←Jr (by fun_prop) GR,
   Measure.map_fst_prod,measure_univ,one_smul]
  exact Ig c
 have hd:(bY.prod bY).map (λ p=>d*p.2)=
  Gq (d*0) (⟨d^2,sq_nonneg d⟩*1) :=by
  rw[←Function.comp_def,←Jr (by fun_prop) GZ,
   Measure.map_snd_prod,measure_univ,one_smul]
  exact Ig d
 refine⟨by fun_prop,?_⟩
 have oQ:=I5 hi hc hd
 rw[mul_zero,mul_zero,zero_add] at oQ
 refine oQ.trans ?_
 apply congrArg (Gq 0)
 ext
 change c^2*(1:ℝ)+d^2*(1:ℝ)=1
 simpa using h
lemma qb {X:Type} [MeasurableSpace X] {P:El X} [dP P]
 {g:X×X→X} (h:qv g (P.prod P) P) (k:ℕ) :
 qv (λ p:(Fin k→X)×(Fin k→X)=>λ i=>g (p.1 i,p.2 i))
  ((GG λ _=>P).prod (GG λ _=>P)) (GG λ _=>P) :=by
 have he:=(HJ X X (Fin k)
  (λ _=>P) (λ _=>P)).symm
 have hi:dP ((P.prod P).map g) :=by rw[h.map_eq];infer_instance
 have hh:qv (λ x:Fin k→X×X=>λ i=>g (x i))
  (GG λ _=>P.prod P) (GG λ _=>P) :=by
  refine⟨Hf _ (λ i=>h.measurable.comp (GS i)),?_⟩
  rw[Jl (f:=λ _=>g) (λ _=>h.measurable.aemeasurable)]
  simp only[h.map_eq]
 exact hh.comp he
def gP (c d:ℝ) (p:dY n m×dY n m) :dY n m:=
 λ i j=>c*p.1 i j+d*p.2 i j
lemma s9 (c d:ℝ) (h:c^2+d^2=1) (n m:ℕ) :
 qv (gP c d) ((GD n m).prod (GD n m)) (GD n m) :=
 qb (qb (jG c d h) m) n
lemma kI (i:Fin n) (j:Fin m) :
 qu (λ y=>y i j) (GD n m)∧(∫y,y i j∂GD n m)=0:=by
 unfold GD
 let P:=GG λ _:Fin m=>bY
 have h:qu (λ y=>y j) P:=integrable_eval (i:=j)
  (μ:=λ _=>bY) IsGaussian.integrable_id
 constructor
 ·exact integrable_comp_eval (μ:=λ _=>P) (i:=i) h
 ·rw[integral_comp_eval (μ:=λ _=>P) (i:=i) h.aestronglyMeasurable,integral_eval]
  exact integral_id_gaussianReal
lemma jL (a:dY n m) :
 qu (a7 a) (GD n m)∧(∫y,a7 a y∂GD n m)=0:=by
 have hi (i:Fin n) (j:Fin m) :=(kI i j).1.const_mul (a i j)
 have hj (i:Fin n) :qu (λ y=>∑j,a i j*y i j) (GD n m) :=
  Hh _ (λ j _=>hi i j)
 unfold a7
 refine⟨Hh _ (λ i _=>hj i),?_⟩
 rw[integral_finsetSum _ (λ i _=>hj i)]
 apply Finset.sum_eq_zero
 intro i _
 rw[integral_finsetSum _ (λ j _=>hi i j)]
 refine Finset.sum_eq_zero λ j _=> ?_
 rw[integral_const_mul,(kI i j).2,mul_zero]
lemma lK (a y:dY n m) :
 aV a y=Gs (a7 a y-a7 a a/2) :=by
 unfold aV a7
 congr 1
 simp only[Finset.sum_div,←Finset.sum_sub_distrib,sq,mul_comm]
lemma uX (a y z:dY n m) :a7 a (y+z)=a7 a y+a7 a z:=by
 simp[a7,mul_add,Finset.sum_add_distrib]
lemma nw {b:ℝ} (hb:0 < β) (h:β < b) :
 ∃c d t:ℝ,c^2+d^2=1∧0 < t∧
  c*Gt b=Gt β∧d*Gt b=t*Gt β:=by
 have mE:=hb.trans h
 have hh:=sub_pos.mpr h
 refine⟨Gt β/Gt b,Gt (b-β)/Gt b,
  Gt (b-β)/Gt β,?_,by positivity,?_,?_⟩
 ·rw[div_pow,div_pow,Real.sq_sqrt hb.le,Real.sq_sqrt mE.le,Real.sq_sqrt hh.le]
  field_simp
  ring
 ·field_simp
 ·field_simp
lemma rE {b c d t:ℝ} (hb:0 < β) (mE:0 < b)
 (hr:c^2+d^2=1) (hc:c*Gt b=Gt β)
 (hd:d*Gt b=t*Gt β)
 (p:k8 n m) (y z:dY n m) :
 aV (a8 b n m p) (gP c d (y,z))=
  aV (a8 β n m p) y*aV (t•a8 β n m p) z:=by
 have he (i:Fin n) (j:Fin m) :
  c*a8 b n m p i j=a8 β n m p i j∧
  d*a8 b n m p i j=t*a8 β n m p i j:=by
  unfold a8
  rw[Real.sqrt_div mE.le,Real.sqrt_div hb.le]
  constructor
  ·linear_combination (p.1 i*p.2 j/Gt n)*hc
  ·linear_combination (p.1 i*p.2 j/Gt n)*hd
 unfold aV
 rw[←Real.exp_add]
 apply congrArg Gs
 simp only[←Finset.sum_add_distrib,Pi.smul_apply,smul_eq_mul,gP]
 apply GJ rfl
 intro i _
 apply GJ rfl
 intro j _
 rw[←(he i j).2,←(he i j).1]
 linear_combination (a8 b n m p i j^2/2)*hr
lemma mo {X:Type} [MeasurableSpace X]
 {P Q:El X} {f:X→ℝ} (hf:Measurable f) (hp:∀x,0≤f x)
 (h:Q=P.withDensity (λ x=>GA (f x)))
 {g:X→ℝ} (hi:qu g Q) :
 qu (λ x=>f x*g x) P:=by
 rw[h,integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
  (GK _ λ _=>ENNReal.ofReal_lt_top)] at hi
 simpa only[ENNReal.toReal_ofReal (hp _),smul_eq_mul] using hi
lemma rS {X:Type} [MeasurableSpace X] (μ:El X) [IsFiniteMeasure μ]
 {a:X→dY n m} (ha:Measurable a) {D:dY n m→ℝ}
 (hm:Measurable D) (hp:∀z,0 < D z) (h:∀z,D z=∫p,aV (a p) z∂μ)
 (A:dY n m) (b:ℝ) (hi:qu (λ p=>b+a7 A (a p)) μ) :
 qu (λ z=>D z*(b+a7 A z)) (GD n m)∧
 (∫z,D z*(b+a7 A z)∂GD n m)=∫p,b+a7 A (a p)∂μ:=by
 have:=bw n m
 let T:=λ p:X×dY n m=>a p.1+p.2
 have hT:Measurable T:=by unfold T;fun_prop
 have hd:(μ.prod (GD n m)).map T=
  (GD n m).withDensity (λ z=>GA (D z)) :=by
  simp_rw [h]
  exact jZ μ ha
 let g:=λ z=>b+a7 A z
 have hg:Measurable g:=by unfold g a7;fun_prop
 have he (x:X×dY n m) :g (T x)=(b+a7 A (a x.1))+a7 A x.2:=by
  unfold g T
  rw[uX,add_assoc]
 have zi:qu g ((μ.prod (GD n m)).map T) :=by
  rw[Hj hg.aestronglyMeasurable hT.aemeasurable]
  simp_rw [Function.comp_def,he]
  exact(hi.comp_fst _).add ((jL A).1.comp_snd _)
 refine⟨mo hm (λ z=>(hp z).le) hd zi,?_⟩
 rw[←bz hm (λ z=>(hp z).le) hd g,
  integral_map hT.aemeasurable hg.aestronglyMeasurable]
 simp_rw [he]
 rw[GW (hi.comp_fst _) ((jL A).1.comp_snd _),
  integral_fun_fst (λ p=>b+a7 A (a p)),integral_fun_snd (a7 A),
  (jL A).2,smul_zero,probReal_univ,one_smul,add_zero]
lemma np {D:dY n m→ℝ} (hp:∀z,0 < D z)
 (hi:qu (λ z=>D z*Gu (D z)) (GD n m))
 (A:dY n m)
 (hg:qu (λ z=>D z*((1-a7 A A/2)+a7 A z)) (GD n m)) :
 (∫z,D z*((1-a7 A A/2)+a7 A z)∂GD n m)-1≤
 ∫z,D z*Gu (D z)∂GD n m:=by
 conv_lhs=>rhs;rw[←fZ A]
 rw[←G7 hg (GY (fZ A))]
 apply Hb (hg.sub (GY (fZ A))) hi
 intro z
 have h:=Real.log_le_sub_one_of_pos (div_pos
  (show 0 < aV A z from Real.exp_pos _) (hp z))
 rw[lK,Real.log_div (Real.exp_pos _).ne' (hp z).ne',Real.log_exp] at h
 have h' :=mul_le_mul_of_nonneg_left h (hp z).le
 rw[mul_sub (D z) (_/_),mul_div_cancel₀ _ (hp z).ne'] at h'
 simp only[Pi.sub_apply,lK]
 linarith only[h']
def fG (μ:El (k8 n m)) (β:ℝ) (y:dY n m) :dY n m:=
 λ i j=>∫p,aV (a8 β n m p) y*a8 β n m p i j∂μ
lemma oM {U V:El ℝ} (hu:GB U) (hv:GB V)
 (β:ℝ) (y:dY n m) :
 a7 (fG (ch U V n m) β y) (fG (ch U V n m) β y)=
  bj (ch U V n m) β id y:=by
 simp only[iP hu hv,a7,fG,sq]
lemma mr (c:ℝ) (x y:dY n m) :a7 (c•x) y=c*a7 x y:=by
 simp only[a7,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
lemma p9 (x y:dY n m) :a7 x y=a7 y x:=by
 simp only[a7,mul_comm]
lemma nC {U V:El ℝ} (hu:GB U) (hv:GB V)
 (β t b:ℝ) (y A:dY n m) :
 (∫p,aV (a8 β n m p) y*(b+a7 A (t•a8 β n m p))∂ch U V n m)=
 (∫p,aV (a8 β n m p) y∂ch U V n m)*b+
  t*a7 A (fG (ch U V n m) β y) :=by
 have:=hu.1
 have:=hv.1
 obtain⟨s,hs,hx⟩:=e4 hu hv n m
 simp_rw [p9 A,mr,mul_add,mul_left_comm (aV _ _) t]
 rw[GW,integral_mul_const,integral_const_mul]
 ·congr 2
  unfold a7 fG
  simp_rw [Finset.mul_sum]
  rw[integral_finsetSum]
  ·refine GJ rfl λ i _=> ?_
   rw[integral_finsetSum]
   ·refine GJ rfl λ j _=> ?_
    simp_rw [←mul_assoc,integral_mul_const]
   ·intro j _
    apply aO hs hx
    unfold aV a8
    fun_prop
  ·intro i _
   apply aO hs hx
   unfold aV a8
   fun_prop
 ·exact(de _ (dy _ _ _) _).mul_const _
 ·apply aO hs hx
  unfold aV a7 a8
  fun_prop
lemma r9 {U V:El ℝ} (hu:GB U) (hv:GB V)
 {b c d t:ℝ} (hb:0 < β) (mE:0 < b) (hr:c^2+d^2=1)
 (hc:c*Gt b=Gt β) (hd:d*Gt b=t*Gt β)
 (y A:dY n m) (r:ℝ) :
 let D:=λ z=>GC U V b n m (gP c d (y,z))
 qu (λ z=>D z*(r+a7 A z)) (GD n m)∧
 (∫z,D z*(r+a7 A z)∂GD n m)=
  GC U V β n m y*r+t*a7 A (fG (ch U V n m) β y) :=by
 have:=hu.1
 have:=hv.1
 let D:=λ z=>GC U V b n m (gP c d (y,z))
 let w:=λ p=>aV (a8 β n m p) y
 let μ:=(ch U V n m).withDensity (λ x=>GA (w x))
 have hw:Measurable w:=by unfold w aV a8;fun_prop
 have x2:∀p,0≤w p:=λ _=>(Real.exp_pos _).le
 have hi:qu w (ch U V n m) :=de _ (dy _ _ _) y
 have:IsFiniteMeasure μ:=by
  apply isFiniteMeasure_withDensity
  rw[←HC hi (GK _ x2)]
  exact ENNReal.ofReal_ne_top
 have xI:Measurable D:=
  (bf mE.le).comp (by unfold gP;fun_prop)
 have cI:∀z,0 < D z:=λ _=>a9 mE.le _
 let a:=λ p=>t•a8 β n m p
 have he (z:dY n m) :D z=∫p,aV (a p) z∂μ:=by
  rw[bz hw x2 (Eq.refl μ)]
  unfold D
  rw[dQ mE.le]
  exact GQ (GK _ λ p=>rE hb mE hr hc hd p y z)
 obtain⟨s,hs,hx⟩:=e4 hu hv n m
 have pH:∀ᵐ p∂μ,p∈s:=
  hx.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
 have zi:qu (λ p=>r+a7 A (a p)) μ:=by
  apply aO hs pH
  unfold a a7 a8
  fun_prop
 have ha:Measurable a:=by unfold a a8;fun_prop
 obtain⟨hh,h⟩:=rS μ ha xI cI he A r zi
 refine⟨hh,h.trans ?_⟩
 rw[bz hw x2 (Eq.refl μ),dQ hb.le]
 exact nC hu hv β t r y A
def fL (U V:El ℝ) (b:ℝ) (n m:ℕ) (y:dY n m) :=
 GC U V b n m y*Gu (GC U V b n m y)
lemma mn {U V:El ℝ} (hu:GB U) (hv:GB V)
 (hb:0≤β) (n m:ℕ) :qu (fL U V β n m) (GD n m) :=by
 have:=hu.1
 have:=hv.1
 have:=bw n m
 have hi:=(jY hu hv hb n m (f:=λ _=>1)
  HA (λ _=>HT)).1
 have he:bj (ch U V n m) β (λ _=>1)=
  λ y=>GC U V β n m y^2:=funext (gW hb)
 rw[he] at hi
 have hl:=bf (Pu:=U) (Pv:=V) (n:=n) (m:=m) hb
 refine integrable_of_le_of_le (hl.mul hl.log).aestronglyMeasurable ?_ ?_
  (GN (-1)) hi
 ·refine GK _ λ y=> ?_
  have hp:=a9 (Pu:=U) (Pv:=V) hb y
  have h:=mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hp.le
  rw[mul_sub,mul_one,mul_inv_cancel₀ hp.ne'] at h
  unfold fL
  linarith
 ·refine GK _ λ y=> ?_
  have hp:=a9 (Pu:=U) (Pv:=V) hb y
  dsimp only
  rw[sq]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self hp.le) hp.le
lemma qO {U V:El ℝ} (hu:GB U) (hv:GB V)
 {b c d t:ℝ} (hb:0 < β) (mE:0 < b) (hr:c^2+d^2=1)
 (hc:c*Gt b=Gt β) (hd:d*Gt b=t*Gt β)
 (y:dY n m)
 (hi:qu (λ z=>fL U V b n m (gP c d (y,z))) (GD n m)) :
 GC U V β n m y-1+t^2/2*kX U V β n m y≤
  ∫z,fL U V b n m (gP c d (y,z))∂GD n m:=by
 have:=hu.1
 have:=hv.1
 let L:=GC U V β n m y
 let A:=fG (ch U V n m) β y
 let D:=λ z=>GC U V b n m (gP c d (y,z))
 let J:=(t/L)•A
 have hp:∀z,0 < D z:=λ _=>a9 mE.le _
 obtain⟨h1,h2⟩:=r9 hu hv hb mE hr hc hd y J (1-a7 J J/2)
 have h:=np hp hi J h1
 rw[h2] at h
 refine Ix (HU ?_) h
 have hl:L≠0:=(a9 hb.le y).ne'
 change L-1+t^2/2*(bj (ch U V n m) β id y/L)=
  L*(1-a7 J J/2)+t*a7 J A-1
 rw[←oM hu hv]
 change L-1+t^2/2*(a7 A A/L)= _
 unfold J
 rw[mr,p9 A ((t/L)•A),mr]
 field_simp
 ring
def ef (U V:El ℝ) (b:ℝ) (n m:ℕ) :=
 ∫y,Gu (GC U V b n m y)∂GF U V b n m
lemma n7 {U V:El ℝ} (hu:GB U) (hv:GB V)
 {b:ℝ} (hb:0 < β) (h:β < b) :
 ∃k > (0:ℝ),∀n m:ℕ,
  k*(∫y,kX U V β n m y∂GD n m)≤ef U V b n m:=by
 have:=hu.1
 have:=hv.1
 have mE:=hb.trans h
 obtain⟨c,d,t,hr,ht,hc,hd⟩:=nw hb h
 refine⟨t^2/2,by positivity,?_⟩
 intro n m
 have:=bw n m
 have hp:=s9 c d hr n m
 have he:=mn hu hv mE.le n m
 have hi:qu (λ p=>fL U V b n m (gP c d p))
  ((GD n m).prod (GD n m)) :=hp.integrable_comp_of_integrable he
 have j9:ef U V b n m=
  ∫y,∫z,fL U V b n m (gP c d (y,z))∂GD n m∂GD n m:=by
  unfold ef
  rw[bz (bf mE.le) (λ y=>(a9 mE.le y).le)
   (fe mE.le)]
  change (∫y,fL U V b n m y∂GD n m)= _
  refine Eq.trans ?_ (G9 _ hi)
  conv_lhs=>rw[←hp.map_eq]
  exact integral_map hp.measurable.aemeasurable (by rw[hp.map_eq];exact he.aestronglyMeasurable)
 have hl:qu (GC U V β n m) (GD n m) :=
  GY (eK hb.le)
 have hs:qu (λ y=>GC U V β n m y-1) (GD n m) :=
  hl.sub (GN 1)
 have oP:=(iU hu hv hb.le n m).const_mul (t^2/2)
 have hn:(∫y,GC U V β n m y-1+t^2/2*kX U V β n m y
  ∂GD n m)≤ef U V b n m:=by
  rw[j9]
  apply HB (hs.add oP) hi.integral_prod_left
  filter_upwards [hi.prod_right_ae] with y hy
  exact qO hu hv hb mE hr hc hd y hy
 rw[GW hs oP,G7 hl (GN _),integral_const,
  probReal_univ,one_smul,eK hb.le,sub_self,zero_add,integral_const_mul] at hn
 exact hn
lemma jH {U V:El ℝ} (hu:GB U) (hv:GB V)
 {b:ℝ} (hb:0 < β) (h:β < b) (M:ℕ→ℕ)
 (hz:Gz (λ n:ℕ=>ef U V b n (M n)/n) atTop (𝓝 0)) :
 k9 U V β M:=by
 have:=hu.1
 have:=hv.1
 obtain⟨k,hk,mE⟩:=n7 hu hv hb h
 have Bn:Gz (λ n:ℕ=>ef U V b n (M n)/n/k) atTop (𝓝 0) :=by
  simpa only[zero_div] using hz.div_const k
 apply I4 Hy Bn
 ·intro n
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Hq λ y=>
   div_nonneg (fs hu hv β y) (a9 hb.le y).le
 ·intro n
  apply (IF hk).mpr
  rw[mul_comm,←mul_div_assoc]
  exact GV (mE _ _) (Nat.cast_nonneg _)
end Slope
section Approximation
lemma p4 {X:Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
 {A:ℕ→ℕ→X} {B:ℕ→X} {C:X}
 (h:∀k,Gz (A k) atTop (𝓝 (B k))) (hl:Gz B atTop (𝓝 C)) :
 ∃K:ℕ→ℕ,Gz (λ n=>A (K n) n) atTop (𝓝 C) :=by
 let:MetricSpace X:=TopologicalSpace.metrizableSpaceMetric X
 have hx (k:ℕ) :=eventually_atTop.1 (Ht.1 (h k) (1/(k+1)) (by positivity))
 choose N hN using hx
 let S:=λ n=>(Finset.range (n+1)).filter (λ k=>N k≤n)
 let K:=λ n=>(S n).sup id
 have ht:Gz K atTop atTop:=by
  refine tendsto_atTop.2 λ k=> ?_
  filter_upwards [Ia k,Ia (N k)] with n hn hk
  exact Finset.le_sup (f:=id) (s:=S n) (b:=k)
   (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hk⟩)
 refine⟨K,(hl.comp ht).congr_dist ?_⟩
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Hy
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht) (HQ λ _=>dist_nonneg)
 filter_upwards [Ia (N 0)] with n hn
 have hs:(S n).Nonempty:=
  ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩⟩
 have sG:K n∈S n:=by
  simpa only[Set.image_id] using! Finset.sup_mem_of_nonempty (f:=id) hs
 rw[dist_comm]
 exact(hN (K n) n (Finset.mem_filter.mp sG).2).le
def qX {X:Type} [MeasurableSpace X] (μ:El X)
 [dP μ] (g:X→ℝ) (h:Measurable g) :ProbabilityMeasure ℝ:=
 ⟨μ.map g,G8 h.aemeasurable⟩
def kG (a v:ℝ) :ProbabilityMeasure ℝ:=
 ⟨Gq a v.toNNReal,inferInstance⟩
lemma mR {a v:ℝ} {u w:ℕ→ℝ}
 (ha:Gz u atTop (𝓝 a)) (hv:Gz w atTop (𝓝 v)) :
 Gz (λ k=>kG (u k) (w k)) atTop (𝓝 (kG a v)) :=by
 apply IQ.mpr
 intro t
 change Gz (λ k=>charFun (Gq (u k) (w k).toNNReal) t) _
  (𝓝 (charFun (Gq a v.toNNReal) t))
 simp only[charFun_gaussianReal]
 have hr:Gz (λ k=>((w k).toNNReal:ℝ)) atTop (𝓝 (v.toNNReal:ℝ)) :=
  by simpa only[Real.coe_toNNReal'] using hv.max (Hy (x:=(0:ℝ)))
 exact(((Hy.mul ha.ofReal).mul_const _).sub
  ((hr.ofReal.mul_const _).div_const _)).cexp
variable {Ω:ℕ→Type} [∀n,MeasurableSpace (Ω n)]
lemma jq (P:(n:ℕ)→El (Ω n)) [∀n,dP (P n)]
 {T:(n:ℕ)→Ω n→ℝ} (hm:∀n,Measurable (T n)) {a v:ℝ} :
 Gz (λ n=>qX (P n) (T n) (hm n)) atTop (𝓝 (kG a v))↔
 ∀g:ku,Gz (λ n=>∫y,g (T n y)∂P n) atTop
  (𝓝 (∫x,g x∂Gq a v.toNNReal)) :=by
 rw[Iw]
 apply forall_congr'
 intro g
 simp only[qX,kG,ProbabilityMeasure.coe_mk,
  integral_map (hm _).aemeasurable g.continuous.aestronglyMeasurable]
lemma oF (P Q:(n:ℕ)→El (Ω n))
 [∀n,dP (P n)] [∀n,dP (Q n)] {v:ℝ} {w:ℕ→ℝ}
 (hv:Gz w atTop (𝓝 v)) (h:∀k,jz P Q (w k)) :jz P Q v:=by
 choose T hm ht using h
 let A (k n:ℕ) :=(qX (P n) (T k n) (hm k n),qX (Q n) (T k n) (hm k n))
 let B (k:ℕ) :=(kG (-(w k)/2) (w k),kG (w k/2) (w k))
 have hk (k:ℕ) :Gz (A k) atTop (𝓝 (B k)) :=by
  refine Tendsto.prodMk_nhds ((jq P (hm k)).mpr λ g=>(ht k g).1)
   ((jq Q (hm k)).mpr λ g=>(ht k g).2)
 have hb:Gz B atTop (𝓝 (kG (-v/2) v,kG (v/2) v)) :=
  (mR (hv.neg.div_const 2) hv).prodMk_nhds (mR (hv.div_const 2) hv)
 obtain⟨K,hK⟩:=p4 hk hb
 have Cj:=λ n=>hm (K n) n
 exact⟨λ n=>T (K n) n,Cj,λ g=>⟨(jq P Cj).mp hK.fst_nhds g,
  (jq Q Cj).mp hK.snd_nhds g⟩⟩
end Approximation
section Cycles
def aE (a b:ℝ) (k:ℕ) :ℝ:=
 (1/2)*∑i∈Finset.range k,(a*b^2)^(i+1)/(i+1)
lemma p7 {a b:ℝ} (ha:0≤a) (hg:a*b^2 < 1) :
 Gz (aE a b) atTop (𝓝 (ly a b)) :=by
 have hh:=Real.hasSum_pow_div_log_of_abs_lt_one
  (by rwa [abs_of_nonneg (show 0≤a*b^2 by positivity)] : |a*b^2| < 1)
 unfold ly
 rw[neg_mul,←mul_neg]
 exact hh.tendsto_sum_nat.const_mul (1/2)
def p8 {n m:ℕ} (i:ℕ) (y:dY n m) :ℝ:=
 (∑r:Fin (i+1) ↪ Fin n,∑c:Fin (i+1) ↪ Fin m,
  ∏j:Fin (i+1),y (r j) (c j)*y (r (j+1)) (c j))/(n:ℝ)^(i+1) -
   if i=0 then (m:ℝ) else 0
def b0 {n m:ℕ} (a b:ℝ) (k:ℕ) (y:dY n m) :=
 (∑i∈Finset.range k,(b^(i+1)/(2*(i+1)))*p8 i y)-aE a b k/2
lemma dB {n m:ℕ} (a b:ℝ) (k:ℕ) :
 Measurable (b0 (n:=n) (m:=m) a b k) :=by
 unfold b0 p8
 fun_prop
def nn (U V:El ℝ) (a b:ℝ) (M:ℕ→ℕ) :=
 ∀(k:ℕ) (g:ku),
  Gz (λ n=>∫y,g (b0 a b k y)∂GD n (M n)) atTop
   (𝓝 (∫x,g x∂Gq (-aE a b k/2) (aE a b k).toNNReal))∧
  Gz (λ n=>∫y,g (b0 a b k y)∂GF U V b n (M n)) atTop
   (𝓝 (∫x,g x∂Gq (aE a b k/2) (aE a b k).toNNReal))
end Cycles
theorem gJ
 (vR:∀(U V:El ℝ),GB U→ GB V→
  ∀a b:ℝ,0 < a→0 < b→phiRS U V a b=0→∀M:ℕ→ℕ,
   Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a)→
   Gz (λ n:ℕ=>ef U V b n (M n)/n) atTop (𝓝 0))
 (CH:∀(U V:El ℝ),GB U→ GB V→
  ∀a b:ℝ,0 < a→0 < b→a*b^2 < 1→∀M:ℕ→ℕ,
   Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a)→nn U V a b M) :
 type_of% @OMA.S_arxiv_1802_07309.main:=by
 apply uY
 ·intro U V hu hv a b hi M hm
  obtain⟨ha,hb,c,hc,hz⟩:=jf hi
  exact jH hu hv hb hc M (vR U V hu hv a c ha (hb.trans hc) hz M hm)
 ·intro U V hu hv a b ha hb hg M hm
  have:=hu.1
  have:=hv.1
  have hp:∀n,dP (GD n (M n)) :=λ n=>bw n _
  have hq:∀n,dP (GF U V b n (M n)) :=
   λ n=>iD U V b n _
  exact oF _ _ (p7 ha.le hg) λ k=>
   ⟨λ n=>b0 a b k,λ n=>dB a b k,CH U V hu hv a b ha hb hg M hm k⟩
section Moments
open scoped Nat
open Complex
def eZ (μ:El ℝ) (t:ℝ) (k:ℕ) :ℝ:=
 (∫x,x^(k+1)∂μ)*t^(k+1)/k !
lemma qf {μ:El ℝ} [dP μ]
 (h:∀j:ℕ,MemLp id j μ) {t:ℝ} (ht:0 < t) {k:ℕ} (hk:Even (k+1)) :
 ‖charFun μ t-taylorWithinEval (charFun μ) k Set.univ 0 t‖ ≤eZ μ t k:=by
 have hd (n:ℕ) :ContDiff ℝ n (charFun μ) :=contDiff_charFun (h n)
 have he:taylorWithinEval (charFun μ) k Set.univ 0 t=
  taylorWithinEval (charFun μ) k (Gx 0 t) 0 t:=by
  simp only[taylor_within_apply,iteratedDerivWithin_univ]
  apply GJ rfl
  intro i hi
  rw[iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
   (hd i).contDiffAt (Set.left_mem_Icc.mpr ht.le)]
 have hc:ContDiffOn ℝ ((k:WithTop ℕ∞)+1) (charFun μ) (Gx 0 t) :=by
  simpa only[Nat.cast_add,Nat.cast_one] using
   (hd (k+1)).contDiffOn (s:=Gx 0 t)
 rw[he]
 unfold eZ
 conv_rhs=>arg 1;arg 2;arg 1;rw[←sub_zero t]
 apply taylor_mean_remainder_bound ht.le hc (Set.right_mem_Icc.mpr ht.le)
 intro y hy
 rw[iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) (hd (k+1)).contDiffAt hy,
  iteratedDeriv_charFun (h (k+1)),norm_mul,norm_pow,norm_I,one_pow,one_mul]
 refine(norm_integral_le_integral_norm _).trans_eq ?_
 apply GQ
 refine GK _ λ x=> ?_
 simp only[norm_mul,norm_pow,norm_real,Real.norm_eq_abs,←Complex.ofReal_mul,
  norm_exp_ofReal_mul_I,mul_one,hk.pow_abs]
lemma nD (a:ℝ) (v:ℝ≥0) {t:ℝ} (ht:0 < t) :
 Gz (eZ (Gq a v) t) atTop (𝓝 0) :=by
 let F:=λ(k:ℕ) (x:ℝ)=>(t*x)^k/k !*(t*x)
 have he (k:ℕ) :eZ (Gq a v) t k=∫x,F k x∂Gq a v:=by
  unfold eZ
  rw[←integral_mul_const,←integral_div]
  apply GQ
  refine GK _ λ x=> ?_
  unfold F
  simp only[mul_pow,pow_succ]
  ring
 simp_rw [funext he]
 have hi:qu (λ x:ℝ=>Gs ((2*t)*|x|)) (Gq a v) :=
  integrable_exp_mul_abs (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal _)
 rw[←show(∫_:ℝ,(0:ℝ)∂Gq a v)=0 by simp]
 refine Hn _ (λ k=> ?_) hi
  (λ k=>GK _ λ x=> ?_) (GK _ λ x=> ?_)
 ·unfold F
  fun_prop
 ·unfold F
  simp only[Real.norm_eq_abs,abs_mul,abs_div,abs_pow,Nat.abs_cast,abs_of_pos ht]
  rw[mul_assoc 2 t,two_mul,Real.exp_add]
  exact mul_le_mul (Real.pow_div_factorial_le_exp _ (by positivity) k)
   (show t*|x| ≤Gs (t*|x|) by linarith[Real.add_one_le_exp (t*|x|)]) (by positivity) (Real.exp_pos _).le
 ·simpa only[zero_mul] using
   ((Real.summable_pow_div_factorial (t*x)).tendsto_atTop_zero.mul_const (t*x))
lemma lC {A:ℕ→ProbabilityMeasure ℝ} {B:ProbabilityMeasure ℝ}
 (ha:∀n j:ℕ,MemLp id j (A n:El ℝ))
 (hb:∀j:ℕ,MemLp id j (B:El ℝ))
 (hm:∀j:ℕ,Gz (λ n=>∫x,x^j∂(A n:El ℝ)) atTop
  (𝓝 (∫x,x^j∂(B:El ℝ)))) (t:ℝ) (k:ℕ) :
 Gz (λ n=>taylorWithinEval (charFun (A n:El ℝ)) k Set.univ 0 t)
  atTop (𝓝 (taylorWithinEval (charFun (B:El ℝ)) k Set.univ 0 t)) :=by
 simp_rw [taylorWithinEval_charFun_zero (ha _ k),taylorWithinEval_charFun_zero (hb k)]
 exact tendsto_finsetSum _ λ j _=>(hm j).ofReal.const_mul _
lemma fC {A:ℕ→ProbabilityMeasure ℝ} {a:ℝ} {v:ℝ≥0}
 (ha:∀n j:ℕ,MemLp id j (A n:El ℝ))
 (hm:∀j:ℕ,Gz (λ n=>∫x,x^j∂(A n:El ℝ)) atTop
  (𝓝 (∫x,x^j∂Gq a v))) {t:ℝ} (ht:0 < t) :
 Gz (λ n=>charFun (A n:El ℝ) t) atTop (𝓝 (charFun (Gq a v) t)) :=by
 let B:ProbabilityMeasure ℝ:=⟨Gq a v,inferInstance⟩
 have hb (j:ℕ) :MemLp id j (B:El ℝ) :=
  memLp_id_gaussianReal' _ (by simp)
 apply Ht.mpr
 intro ε rI
 obtain⟨r,hr⟩:=eventually_atTop.1
  ((nD a v ht).eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
 let k:=r+r+1
 have hk:Even (k+1) :=⟨r+1,by unfold k;omega⟩
 have jQ:eZ B t k < ε/4:=hr _ (by unfold k;omega)
 have hR:Gz (λ n=>eZ (A n) t k) atTop (𝓝 (eZ B t k)) :=
  ((hm (k+1)).mul_const _).div_const _
 have hT:=lC ha hb hm t k
 filter_upwards [hR.eventually (gt_mem_nhds jQ),
  Ht.mp hT (ε/2) (by positivity)] with n hn F8
 change dist _ (charFun B t) < _
 have af:=qf (ha n) ht hk
 have ag:=qf hb ht hk
 rw[←dist_eq_norm] at af ag
 have hh:=dist_triangle4 (charFun (A n) t) (taylorWithinEval (charFun (A n)) k Set.univ 0 t)
  (taylorWithinEval (charFun B) k Set.univ 0 t) (charFun B t)
 rw[dist_comm (charFun B t) _] at ag
 linarith
lemma rC {A:ℕ→ProbabilityMeasure ℝ} {a:ℝ} {v:ℝ≥0}
 (ha:∀n j:ℕ,MemLp id j (A n:El ℝ))
 (hm:∀j:ℕ,Gz (λ n=>∫x,x^j∂(A n:El ℝ)) atTop
  (𝓝 (∫x,x^j∂Gq a v))) :
 Gz A atTop (𝓝 (⟨Gq a v,inferInstance⟩:ProbabilityMeasure ℝ)) :=by
 refine IQ.mpr λ t=> ?_
 change Gz _ _ (𝓝 (charFun (Gq a v) t))
 rcases lt_trichotomy t 0 with ht | rfl | ht
 ·have hu:=fC ha hm (neg_pos.mpr ht)
  simp only[charFun_neg] at hu
  simpa[Function.comp_def] using(continuous_star.tendsto _).comp hu
 ·simp
 ·exact fC ha hm ht
end Moments
section jT
def dW {X:Type} [MeasurableSpace X] (μ:El X) (f:X→ℝ) :=
 ∀k:ℕ,MemLp f k μ
lemma dW.mul {X:Type} [MeasurableSpace X] {μ:El X} {f g:X→ℝ}
 (hf:dW μ f) (hg:dW μ g) :dW μ λ x=>f x*g x:=by
 intro k
 have h:ENNReal.HolderTriple ((↑(2*k:ℕ)):ℝ≥0∞) (↑(2*k:ℕ)) (↑k) :=by
  constructor
  rw[Nat.cast_mul,Nat.cast_ofNat,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
   ←add_mul,ENNReal.inv_two_add_inv_two,one_mul]
 exact(hg (2*k)).mul' (hf (2*k))
lemma dW.prod {X ι:Type} [MeasurableSpace X] {μ:El X} [dP μ]
 (s:Finset ι) {f:ι→X→ℝ} (h:∀i,dW μ (f i)) :
 dW μ (λ x=>∏i∈s,f i x) :=by
 classical
 induction s using Finset.induction_on with
 | empty=>
  simp only[Finset.prod_empty]
  exact λ _=>memLp_const _
 | @insert i s hi ih=>
  simp only[Finset.prod_insert hi]
  exact(h i).mul ih
lemma dW.sum {X ι:Type} [MeasurableSpace X] {μ:El X}
 (s:Finset ι) {f:ι→X→ℝ} (h:∀i,dW μ (f i)) :
 dW μ (λ x=>∑i∈s,f i x) :=
 λ k=>memLp_finsetSum _ λ i _=>h i k
def fA {n m:ℕ} (μ:El (dY n m)) :=
 ∀(i:Fin n) (j:Fin m),dW μ (λ y=>y i j)
lemma rA (n m:ℕ) :fA (GD n m) :=by
 intro i j k
 exact((memLp_id_gaussianReal' (μ:=0) (v:=1) (↑k) (by simp)).comp_measurePreserving
  (He (λ _:Fin m=>Gq 0 1) j)).comp_measurePreserving
   (He (λ _:Fin n=>GG λ _:Fin m=>Gq 0 1) i)
lemma uy {U V:El ℝ} (hu:GB U) (hv:GB V)
 (b:ℝ) (n m:ℕ) :fA (GF U V b n m) :=by
 have:=hu.1
 have:=hv.1
 have:=bw n m
 intro i j k
 obtain⟨s,hs,hp⟩:=e4 hu hv n m
 have hc:Continuous (λ p=>a8 b n m p i j) :=by unfold a8;fun_prop
 obtain⟨C,hC⟩:=hs.exists_bound_of_continuousOn hc.continuousOn
 have hl:MemLp (λ p=>a8 b n m p i j) k (ch U V n m) :=
  MemLp.of_bound hc.aestronglyMeasurable C (hp.mono λ p hx=>hC _ hx)
 unfold GF
 have xI:Measurable (λ y:dY n m=>y i j) :=(GS j).comp (GS i)
 rw[memLp_map_measure_iff xI.aestronglyMeasurable (by fun_prop)]
 exact(hl.comp_measurePreserving G5).add
  ((rA n m i j k).comp_measurePreserving G6)
lemma wk {n m:ℕ} {μ:El (dY n m)} [dP μ]
 (A9:fA μ) (k:ℕ) :dW μ (p8 k) :=by
 have he (r:Fin (k+1) ↪ Fin n) (c:Fin (k+1) ↪ Fin m) :
  dW μ (λ y=>∏j:Fin (k+1),y (r j) (c j)*y (r (j+1)) (c j)) :=
  dW.prod _ λ j=>(A9 _ _).mul (A9 _ _)
 have hi:=dW.sum Gy λ r=>dW.sum Gy (he r)
 intro t
 unfold p8
 simp only[div_eq_mul_inv]
 exact((hi t).mul_const _).sub (memLp_const _)
lemma wO {n m:ℕ} {μ:El (dY n m)} [dP μ]
 (A9:fA μ) (a b:ℝ) (k:ℕ) :dW μ (b0 a b k) :=by
 intro t
 unfold b0
 refine MemLp.sub ?_ (memLp_const _)
 exact memLp_finsetSum _ λ i _=>(wk A9 i t).const_mul _
def jT (U V:El ℝ) (a b:ℝ) (M:ℕ→ℕ) :=
 ∀(k j:ℕ),
  Gz (λ n=>∫y,(b0 a b k y)^j∂GD n (M n)) atTop
   (𝓝 (∫x,x^j∂Gq (-aE a b k/2) (aE a b k).toNNReal))∧
  Gz (λ n=>∫y,(b0 a b k y)^j∂GF U V b n (M n)) atTop
   (𝓝 (∫x,x^j∂Gq (aE a b k/2) (aE a b k).toNNReal))
lemma p6 {M:ℕ→ℕ} (P:(n:ℕ)→El (dY n (M n))) [∀n,dP (P n)]
 (hP:∀n,fA (P n)) (a b:ℝ) (k:ℕ) (d:ℝ)
 (hm:∀j:ℕ,Gz (λ n=>∫y,(b0 a b k y)^j∂P n) atTop
  (𝓝 (∫x,x^j∂Gq d (aE a b k).toNNReal))) (g:ku) :
 Gz (λ n=>∫y,g (b0 a b k y)∂P n) atTop
  (𝓝 (∫x,g x∂Gq d (aE a b k).toNNReal)) :=by
 refine(jq P (λ n=>dB a b k)).mp ?_ g
 apply rC
 ·intro n j
  simp only[qX,ProbabilityMeasure.coe_mk]
  rw[memLp_map_measure_iff (by fun_prop) (dB _ _ _).aemeasurable]
  exact wO (hP n) a b k j
 ·intro j
  simp only[qX,ProbabilityMeasure.coe_mk]
  apply (hm j).congr'
  refine HQ λ n=> ?_
  exact(integral_map (dB a b k).aemeasurable
   (show AEStronglyMeasurable (λ x:ℝ=>x^j) _ from(Ih.pow_const j).aestronglyMeasurable)).symm
lemma nc {U V:El ℝ} (hu:GB U) (hv:GB V)
 {a b:ℝ} {M:ℕ→ℕ} (hm:jT U V a b M) :nn U V a b M:=by
 have:=hu.1
 have:=hv.1
 have hp:∀n,dP (GD n (M n)) :=λ n=>bw n _
 have hq:∀n,dP (GF U V b n (M n)) :=
  λ n=>iD U V b n _
 intro k g
 exact⟨p6 _ (λ n=>rA n (M n)) a b k _ (λ j=>(hm k j).1) g,
  p6 _ (λ n=>uy hu hv b n (M n)) a b k _ (λ j=>(hm k j).2) g⟩
end jT
section DiagramCounting
open scoped Classical
local instance vg (D:Type) [Fintype D] :Fintype (Setoid D) :=
 Fintype.ofInjective (λ(r:Setoid D) x y=>decide (r.r x y)) (by
  intro r s h
  ext x y
  have he:=congrFun (congrFun h x) y
  simpa using he)
section Patterns
variable {D:Type} [Fintype D]
def aA (r:Setoid D) :=GI (Quotient r)
def dC (r:Setoid D) :D→Fin (aA r) :=
 λ x=>Fintype.equivFin (Quotient r) (Quotient.mk r x)
lemma dz (r:Setoid D) :Function.Surjective (dC r) :=by
 intro y
 obtain⟨z,rfl⟩:=(Fintype.equivFin (Quotient r)).surjective y
 obtain⟨x,rfl⟩:= Quotient.exists_rep z
 exact⟨x,rfl⟩
lemma o3 (r:Setoid D) {I:Type} (e:Fin (aA r) ↪ I) :
 Setoid.ker (e∘dC r)=r:=by
 ext x y
 change e (dC r x)=e (dC r y)↔r x y
 exact e.injective.eq_iff.trans ((Fintype.equivFin (Quotient r)).injective.eq_iff.trans Quotient.eq)
def uH (D I:Type) [Fintype D] :
 (Σ r:Setoid D,Fin (aA r) ↪ I) ≃ (D→ I) :=
 Equiv.ofBijective (λ p=>p.2∘dC p.1) (by
  constructor
  ·rintro ⟨r,e⟩ ⟨s,f⟩ he
   change e∘dC r=f∘dC s at he
   have hr:r=s:=(o3 r e).symm.trans ((congrArg Setoid.ker he).trans (o3 s f))
   subst s
   have Aj:e=f:=by
    ext z
    obtain⟨x,rfl⟩:=dz r z
    exact congrFun he x
   rw[Aj]
  ·intro f
   let e:Fin (aA (Setoid.ker f)) ↪ I:=
    (Fintype.equivFin (Quotient (Setoid.ker f))).symm.toEmbedding.trans
     ⟨Setoid.kerLift f,Setoid.kerLift_injective f⟩
   refine⟨⟨Setoid.ker f,e⟩,?_⟩
   funext x
   change Setoid.kerLift f ((Fintype.equivFin _).symm
    (Fintype.equivFin (Quotient (Setoid.ker f)) (Quotient.mk _ x)))=f x
   rw[Equiv.symm_apply_apply,Setoid.kerLift_mk])
lemma ky [DecidableEq D] {n:ℕ} (H:(D→Fin n)→ℝ) :
 ∑f,H f=∑r:Setoid D,∑e:Fin (aA r) ↪ Fin n,H (e∘dC r) :=by
 rw[←(uH D (Fin n)).sum_comp H,Fintype.sum_sigma]
 rfl
lemma mv [DecidableEq D] {n m:ℕ} (H:(D→Fin n)→(D→Fin m)→ℝ)
 (W:Setoid D→Setoid D→ℝ)
 (h:∀r s (e:Fin (aA r) ↪ Fin n) (f:Fin (aA s) ↪ Fin m),
  H (e∘dC r) (f∘dC s)=W r s) :
 (∑x,∑y,H x y)=∑r:Setoid D,∑s:Setoid D,
  (n.descFactorial (aA r):ℝ)*(m.descFactorial (aA s):ℝ)*W r s:=by
 rw[ky]
 apply GJ rfl
 intro r _
 simp_rw [ky (n:=m) (H:=H _)]
 rw[IT]
 apply GJ rfl
 intro s _
 simp only[h,Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,
  Fintype.card_fin,nsmul_eq_mul,mul_assoc]
abbrev bU (n m:ℕ) :=k8 n m×dY n m
def bQ (U V:El ℝ) (n m:ℕ) :El (bU n m) :=
 (ch U V n m).prod (GD n m)
lemma iG (U V:El ℝ) [dP U] [dP V]
 (n m:ℕ) :dP (bQ U V n m) :=by
 have:=bw n m
 unfold bQ ch
 infer_instance
lemma iH {X:Type} [MeasurableSpace X] (P:El X) [dP P]
 {l n:ℕ} (f:Fin l ↪ Fin n) :
 qv (λ x:Fin n→X=>x∘f)
  (GG λ _=>P) (GG λ _=>P) :=by
 let F:=λ(i:Fin n) (x:Fin n→X)=>x i
 have hi:iIndepFun F (GG λ _:Fin n=>P) :=
  iIndepFun_pi (μ:=λ _:Fin n=>P) (X:=λ _=>id) (λ i=>aemeasurable_id)
 have hm:=iIndepFun.map_fun_eq_pi_map
  (λ i=>(GS (f i)).aemeasurable) (hi.precomp f.injective)
 refine⟨Hf _ (λ i=>GS (f i)),hm.trans ?_⟩
 exact congrArg GG (funext λ i=>(He (λ _:Fin n=>P) (f i)).map_eq)
def nt {p q n m:ℕ} (e:Fin p ↪ Fin n) (f:Fin q ↪ Fin m) (x:bU n m) :
 bU p q:=((x.1.1∘e,x.1.2∘f),λ i j=>x.2 (e i) (f j))
lemma kz {U V:El ℝ} [dP U] [dP V]
 {p q n m:ℕ} (e:Fin p ↪ Fin n) (f:Fin q ↪ Fin m) :
 qv (nt e f) (bQ U V n m) (bQ U V p q) :=by
 have:=bw n m
 have:=bw p q
 have hs:qv (λ x:dY n m=>λ i j=>x (e i) (f j))
  (GD n m) (GD p q) :=
  (measurePreserving_pi (λ _:Fin p=>GG λ _:Fin m=>Gq 0 1)
   (λ _:Fin p=>GG λ _:Fin q=>Gq 0 1)
   (f:=λ _=>λ x=>x∘f) (λ _=>iH _ f)).comp
   (iH (GG λ _:Fin m=>Gq 0 1) e)
 exact((iH U e).prod (iH V f)).prod hs
lemma kc {a:ℝ} (ha:0 < a) (M:ℕ→ℕ)
 (hm:Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a)) (k:ℕ) :
 Gz (λ n:ℕ=>((M n).descFactorial k:ℝ)/(n:ℝ)^k) atTop (𝓝 (a^k)) :=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have hn:Gz (λ n:ℕ=>(n:ℝ)) atTop atTop:=HK
  have hs:Gz (λ n:ℕ=>(k:ℝ)/n) atTop (𝓝 0) :=Hy.div_atTop hn
  have hd:Gz (λ n:ℕ=>(M n:ℝ)/n-(k:ℝ)/n) atTop (𝓝 a) :=by
   simpa only[sub_zero] using hm.sub hs
  rw[pow_succ']
  apply (hd.mul ih).congr'
  filter_upwards [hd.eventually (lt_mem_nhds ha),IP 0] with n cI lN
  simp only[←sub_div] at cI
  have hk:k < M n:=by
   have hh:=(div_pos_iff_of_pos_right (show(0:ℝ) < n by positivity)).mp cI
   exact_mod_cast (sub_pos.mp hh:(k:ℝ) < (M n:ℝ))
  simp only[Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hk.le,pow_succ',←sub_div,
   div_mul_div_comm]
def cK (n:ℕ) :ℝ:=(Gt n)⁻¹
lemma pl (n:ℕ) :cK n^2=(n:ℝ)⁻¹:=by
 rw[cK,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
lemma qF:Gz cK atTop (𝓝 0) :=
 (Jj.comp HK).inv_tendsto_atTop
lemma qG {a:ℝ} (ha:0 < a) (M:ℕ→ℕ)
 (hm:Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a))
 (p q d:ℕ) (w:ℝ) (hz:d < 2*(p+q)→w=0) :
 Gz (λ n:ℕ=>(n.descFactorial p:ℝ)*((M n).descFactorial q:ℝ)*
  (cK n^d*w)) atTop (𝓝 (if d=2*(p+q) then a^q*w else 0)) :=by
 by_cases h:d < 2*(p+q)
 ·simp[hz h]
 have hi:Gz (λ n:ℕ=>(n:ℝ)/n) atTop (𝓝 1) :=
  Hy.congr' (by
   filter_upwards [IP 0] with n hn
   exact(div_self (by positivity:(n:ℝ)≠0)).symm)
 have hf:=kc zero_lt_one id hi p
 have hg:=kc ha M hm q
 have he:=((hf.mul hg).mul (qF.pow (d-2*(p+q)))).mul_const w
 have hl:1^p*a^q*(0:ℝ)^(d-2*(p+q))*w=if d=2*(p+q) then a^q*w else 0:=by
  split
  ·next hd=>simp[hd]
  ·next hd=>simp[zero_pow (show d-2*(p+q)≠0 by omega)]
 rw[←hl]
 apply he.congr'
 refine HQ λ n=> ?_
 have hd:cK n^d=cK n^(2*(p+q))*cK n^(d-2*(p+q)) :=by
  rw[←pow_add,Nat.add_sub_of_le (by omega)]
 simp only[id_eq,hd,pow_mul,pl,pow_add,inv_pow,div_eq_mul_inv]
 ring
end Patterns
section Words
open scoped Classical
abbrev c6 (i:ℕ) :=Fin (i+1)×Bool
abbrev aI (k:ℕ) :=Option (Σ i:Fin k,Finset (c6 i.val))
def aj {k:ℕ} :aI k→ℕ
 | none=>0
 | some ⟨i,_⟩=>i.val+1
def bg {k:ℕ} :aI k→ℕ
 | none=>0
 | some ⟨i,S⟩=>2*(i.val+1)+S.card
def e9 {i:ℕ} (h:c6 i) :Fin (i+1) :=if h.2 then h.1 else h.1+1
def lj {i n m:ℕ} (z:ℝ) (r:Fin (i+1)→Fin n)
 (c:Fin (i+1)→Fin m) (x:bU n m) (h:c6 i) :ℝ:=
 z*x.1.1 (r (e9 h))*x.1.2 (c h.1)
def fH {i n m:ℕ} (r:Fin (i+1)→Fin n)
 (c:Fin (i+1)→Fin m) (x:bU n m) (h:c6 i) :ℝ:=
 x.2 (r (e9 h)) (c h.1)
def jI {i n m:ℕ} (z:ℝ) (S:Finset (c6 i)) (r:Fin (i+1)→Fin n)
 (c:Fin (i+1)→Fin m) (x:bU n m) :ℝ:=
 (∏h∈S,lj z r c x h)*(∏h∈Sᶜ,fH r c x h)
  - if S= ∅ then (if i=0 then 1 else 0) else 0
def cY {k n m:ℕ} (a b z:ℝ) :
 (w:aI k)→(Fin (aj w)→Fin n)→(Fin (aj w)→Fin m)→bU n m→ℝ
 | none,_,_,_=> -(aE a b k/2)
 | some ⟨i,S⟩,r,c,x=>
  if Gw r then if Gw c then
   b^(i.val+1)/(2*((i.val:ℝ)+1))*jI z S r c x else 0 else 0
lemma cT {k n m:ℕ} (a b z:ℝ) (i:Fin k) (S:Finset (c6 i.val))
 (r:Fin (i.val+1)→Fin n) (c:Fin (i.val+1)→Fin m) (x:bU n m) :
 cY a b z (some ⟨i,S⟩) r c x=
 if Gw r then if Gw c then
  b^(i.val+1)/(2*((i.val:ℝ)+1))*jI z S r c x else 0 else 0:=rfl
def iV {n m:ℕ} (z:ℝ) (x:bU n m) :dY n m:=
 λ i j=>cK n*(z*x.1.1 i*x.1.2 j)+x.2 i j
lemma rU {i n m:ℕ} (z:ℝ) (r:Fin (i+1)→Fin n)
 (c:Fin (i+1)→Fin m) (x:bU n m) :
 (∑S:Finset (c6 i),cK n^S.card*jI z S r c x)=
  (∏j,iV z x (r j) (c j)*iV z x (r (j+1)) (c j)) -
   (if i=0 then 1 else 0) :=by
 have he:=Fintype.prod_add (λ h:c6 i=>cK n*lj z r c x h) (fH r c x)
 rw[Fintype.prod_prod_type] at he
 simp only[Fintype.prod_bool,Finset.prod_mul_distrib,Finset.prod_const] at he
 unfold jI
 simp only[mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
  Finset.mem_univ, ↓reduceIte,Finset.card_empty,pow_zero,one_mul,←mul_assoc]
 congr 1
 rw[←he,←Finset.prod_mul_distrib]
 rfl
lemma kx {p n:ℕ} (H:(Fin p→Fin n)→ℝ) :
 (∑r:Fin p→Fin n,if Gw r then H r else 0)=
  ∑r:Fin p ↪ Fin n,H r:=by
 rw[←Finset.sum_filter]
 rw[Finset.sum_subtype _ (p:=Gw) (by simp) H]
 exact(Equiv.subtypeInjectiveEquivEmbedding (Fin p) (Fin n)).sum_comp (λ r=>H r)
lemma rZ {n m:ℕ} (hn:0 < n) (i:ℕ) (y:dY n m) :
 (∑r:Fin (i+1) ↪ Fin n,∑c:Fin (i+1) ↪ Fin m,
  ((∏j,y (r j) (c j)*y (r (j+1)) (c j))-(if i=0 then 1 else 0)))/(n:ℝ)^(i+1)
   =p8 i y:=by
 unfold p8
 simp only[Finset.sum_sub_distrib,sub_div]
 congr 1
 by_cases h:i=0
 ·subst i
  simp only[↓reduceIte,Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,
   Fintype.card_fin,zero_add,Nat.descFactorial_one,nsmul_eq_mul,mul_one,pow_one]
  field_simp
 ·simp[h]
def rb {k n m:ℕ} (a b z:ℝ) (x:bU n m) (w:aI k) :=
 ∑r:Fin (aj w)→Fin n,∑c:Fin (aj w)→Fin m,
  cK n^bg w*cY a b z w r c x
lemma tO {k n m:ℕ} (a b z:ℝ) (x:bU n m) (i:Fin k) (S:Finset (c6 i.val)) :
 rb a b z x (some ⟨i,S⟩:aI k)=
  ∑r:Fin (i.val+1) ↪ Fin n,∑c:Fin (i.val+1) ↪ Fin m,
   cK n^(2*(i.val+1)+S.card)*
    (b^(i.val+1)/(2*((i.val:ℝ)+1))*jI z S r c x) :=by
 unfold rb
 simp only[aj,bg,cT]
 rw[←kx (H:=λ r=>∑c:Fin (i.val+1) ↪ Fin m,
  cK n^(2*(i.val+1)+S.card)*(b^(i.val+1)/(2*((i.val:ℝ)+1))*jI z S r c x))]
 apply GJ rfl
 intro r _
 change Fin (i.val+1)→Fin n at r
 by_cases h:Gw r
 ·simp only[h, ↓reduceIte,mul_ite,mul_zero]
  exact kx (λ c=>cK n^(2*(i.val+1)+S.card)*(b^(i.val+1)/(2*((i.val:ℝ)+1))*jI z S r c x))
 ·simp[h]
lemma sM {k n m:ℕ} (hn:0 < n) (a b z:ℝ) (x:bU n m) (i:Fin k) :
 (∑S:Finset (c6 i.val),rb a b z x (some ⟨i,S⟩:aI k))=
  b^(i.val+1)/(2*((i.val:ℝ)+1))*p8 i.val (iV z x) :=by
 simp_rw [tO]
 rw[←rZ hn,IT,Finset.sum_div,Finset.mul_sum]
 apply GJ rfl
 intro r _
 rw[IT,Finset.sum_div,Finset.mul_sum]
 apply GJ rfl
 intro c _
 rw[←rU]
 simp only[Finset.sum_div,Finset.mul_sum]
 apply GJ rfl
 intro S _
 rw[pow_add,pow_mul,pl,inv_pow]
 ring
lemma sN {n m:ℕ} (hn:0 < n) (a b z:ℝ) (k:ℕ) (x:bU n m) :
 b0 a b k (iV z x)=∑w:aI k,rb a b z x w:=by
 rw[Fintype.sum_option,Fintype.sum_sigma]
 have zV:rb a b z x (none:aI k)= -(aE a b k/2) :=by
  change (∑_:Fin 0→Fin n,∑_:Fin 0→Fin m,(cK n)^0* -(aE a b k/2))= _
  simp
 rw[zV,add_comm,←sub_eq_add_neg]
 unfold b0
 rw[←Fin.sum_univ_eq_sum_range]
 exact congrArg (λ q=>q-aE a b k/2)
  (GJ rfl λ i _=>(sM hn a b z x i).symm)
end Words
section WordProducts
open scoped Classical
lemma oG {J:Type} [Fintype J] [DecidableEq J] {d:J→ℕ} {n m:ℕ}
 (f:(j:J)→(Fin (d j)→Fin n)→(Fin (d j)→Fin m)→ℝ) :
 (∏j,∑r,∑c,f j r c)=
 ∑r:(Σ j:J,Fin (d j))→Fin n,∑c:(Σ j:J,Fin (d j))→Fin m,
  ∏j,f j (λ i=>r ⟨j,i⟩) (λ i=>c ⟨j,i⟩) :=by
 simp_rw [Fintype.prod_sum]
 let er:=Equiv.piCurry (β:=λ j=>Fin (d j)) (λ _ _=>Fin n)
 let ec:=Equiv.piCurry (β:=λ j=>Fin (d j)) (λ _ _=>Fin m)
 symm
 apply Fintype.sum_equiv er
 intro r
 exact ec.sum_comp (λ c=>∏j,f j (er r j) (c j))
abbrev ax {j k:ℕ} (w:Fin j→aI k) :=Σ h:Fin j,Fin (aj (w h))
def aS {j k:ℕ} (w:Fin j→aI k) :=∑h,bg (w h)
def cn {j k n m:ℕ} (a b z:ℝ) (w:Fin j→aI k)
 (r:ax w→Fin n) (c:ax w→Fin m) (x:bU n m) :=
 ∏h,cY a b z (w h) (λ i=>r ⟨h,i⟩) (λ i=>c ⟨h,i⟩) x
set_option maxHeartbeats 900000 in
lemma rT {n m:ℕ} (hn:0 < n) (a b z:ℝ) (k j:ℕ) (x:bU n m) :
 (b0 a b k (iV z x))^j=
  ∑w:Fin j→aI k,∑r:ax w→Fin n,∑c:ax w→Fin m,
   cK n^aS w*cn a b z w r c x:=by
 rw[sN hn,Fintype.sum_pow]
 refine GJ rfl λ w _=> ?_
 unfold rb
 rw[oG (d:=λ h=>aj (w h)) (n:=n) (m:=m)
  (λ h r c=>cK n^bg (w h)*cY a b z (w h) r c x)]
 simp only[Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,aS,cn]
lemma s5 {k p q n m:ℕ} (a b z:ℝ) (w:aI k)
 (r:Fin (aj w)→Fin p) (c:Fin (aj w)→Fin q)
 (e:Fin p ↪ Fin n) (f:Fin q ↪ Fin m) (x:bU n m) :
 cY a b z w (e∘ r) (f∘c) x=cY a b z w r c (nt e f x) :=by
 cases w with
 | none=>rfl
 | some t=>
  obtain⟨i,S⟩:=t
  have af:Gw (e∘ r)↔Gw r:=
   ⟨λ h=>h.of_comp,λ h=>e.injective.comp h⟩
  have ag:Gw (f∘c)↔Gw c:=
   ⟨λ h=>h.of_comp,λ h=>f.injective.comp h⟩
  simp only[cY,af,ag]
  rfl
lemma qz {j k p q n m:ℕ} (a b z:ℝ) (w:Fin j→aI k)
 (r:ax w→Fin p) (c:ax w→Fin q)
 (e:Fin p ↪ Fin n) (f:Fin q ↪ Fin m) :
 cn a b z w (e∘ r) (f∘c)=cn a b z w r c∘nt e f:=by
 funext x
 apply GX rfl
 intro h _
 exact s5 a b z (w h) (λ i=>r ⟨h,i⟩) (λ i=>c ⟨h,i⟩) e f x
end WordProducts
section WeightMoments
open scoped Classical
variable {U V:El ℝ}
lemma xW (hu:GB U) (hv:GB V) {i n m:ℕ}
 (z:ℝ) (S:Finset (c6 i)) (r:Fin (i+1)→Fin n) (c:Fin (i+1)→Fin m) :
 dW (bQ U V n m) (jI z S r c) :=by
 have:=hu.1
 have:=hv.1
 have:=bw n m
 have:=iG U V n m
 obtain⟨s,hs,hp⟩:=e4 hu hv n m
 have af (h:c6 i) :dW (bQ U V n m) (λ x=>lj z r c x h) :=by
  let F:=λ p:k8 n m=>z*p.1 (r (e9 h))*p.2 (c h.1)
  have hc:Continuous F:=by unfold F;fun_prop
  obtain⟨C,hC⟩:=hs.exists_bound_of_continuousOn hc.continuousOn
  intro k
  have hl:MemLp F k (ch U V n m) :=
   MemLp.of_bound hc.aestronglyMeasurable C (hp.mono λ p hx=>hC _ hx)
  exact hl.comp_measurePreserving G5
 have ag (h:c6 i) :dW (bQ U V n m) (λ x=>fH r c x h) :=
  λ k=>(rA n m (r (e9 h)) (c h.1) k).comp_measurePreserving G6
 intro k
 exact(((dW.prod S af).mul (dW.prod Sᶜ ag)) k).sub (memLp_const _)
lemma uv (hu:GB U) (hv:GB V) {k n m:ℕ}
 (a b z:ℝ) (w:aI k) (r:Fin (aj w)→Fin n) (c:Fin (aj w)→Fin m) :
 dW (bQ U V n m) (cY a b z w r c) :=by
 have:=hu.1
 have:=hv.1
 have:=iG U V n m
 intro j
 cases w with
 | none=>exact memLp_const _
 | some p=>
  obtain⟨i,S⟩:=p
  change Fin (i.val+1)→Fin n at r
  change Fin (i.val+1)→Fin m at c
  change MemLp (λ x=>cY a b z (some ⟨i,S⟩) r c x) _ _
  by_cases hr:Gw r
  ·by_cases hc:Gw c
   ·simp only[cT,hr,hc,↓reduceIte]
    exact(xW hu hv z S r c j).const_mul _
   ·simp[cT,hr,hc]
  ·simp[cT,hr]
lemma jb (hu:GB U) (hv:GB V) {k j n m:ℕ}
 (a b z:ℝ) (w:Fin j→aI k) (r:ax w→Fin n) (c:ax w→Fin m) :
 qu (cn a b z w r c) (bQ U V n m) :=by
 have:=hu.1
 have:=hv.1
 have:=iG U V n m
 apply memLp_one_iff_integrable.mp
 have h:=dW.prod Gy λ t=>uv hu hv a b z (w t)
  (λ i=>r ⟨t,i⟩) (λ i=>c ⟨t,i⟩)
 simpa only[Nat.cast_one] using! h 1
def g9 (U V:El ℝ) {k j:ℕ}
 (a b z:ℝ) (w:Fin j→aI k) (r s:Setoid (ax w)) :=
 ∫x,cn a b z w (dC r) (dC s) x∂bQ U V (aA r) (aA s)
lemma oC (hu:GB U) (hv:GB V)
 {j k n m:ℕ} (a b z:ℝ) (w:Fin j→aI k)
 (r s:Setoid (ax w)) (e:Fin (aA r) ↪ Fin n) (f:Fin (aA s) ↪ Fin m) :
 (∫x,cn a b z w (e∘dC r) (f∘dC s) x∂bQ U V n m)=
  g9 U V a b z w r s:=by
 have:=hu.1
 have:=hv.1
 have h:=kz (U:=U) (V:=V) e f
 rw[qz]
 unfold g9
 conv_rhs=>rw[←h.map_eq]
 exact(integral_map h.measurable.aemeasurable
  (by rw[h.map_eq];exact(jb hu hv a b z w (dC r) (dC s)).aestronglyMeasurable)).symm
set_option maxHeartbeats 2400000 in
lemma mc (hu:GB U) (hv:GB V)
 {n m:ℕ} (hn:0 < n) (a b z:ℝ) (k j:ℕ) :
 (∫x,b0 a b k (iV z x)^j∂bQ U V n m)=
  ∑w:Fin j→aI k,∑r:Setoid (ax w),∑s:Setoid (ax w),
   (n.descFactorial (aA r):ℝ)*(m.descFactorial (aA s):ℝ)*
    (cK n^aS w*g9 U V a b z w r s) :=by
 let F:=λ(w:Fin j→aI k) (r:ax w→Fin n) (c:ax w→Fin m) (x:bU n m)=>
  cK n^aS w*cn a b z w r c x
 have hi (w:Fin j→aI k) (r:ax w→Fin n) (c:ax w→Fin m) :
  qu (F w r c) (bQ U V n m) :=
  (jb hu hv a b z w r c).const_mul _
 have hr (w:Fin j→aI k) (r:ax w→Fin n) :
  qu (λ x=>∑c,F w r c x) (bQ U V n m) :=
  Hh _ λ c _=>hi w r c
 have hw (w:Fin j→aI k) :
  qu (λ x=>∑r,∑c,F w r c x) (bQ U V n m) :=
  Hh _ λ r _=>hr w r
 simp_rw [rT hn]
 rw[integral_finsetSum _ (λ w _=>hw w)]
 apply GJ rfl
 intro w _
 rw[integral_finsetSum _ (λ r _=>hr w r)]
 simp_rw [integral_finsetSum _ (λ c _=>hi w _ c)]
 apply mv
 intro r s e f
 unfold F
 rw[integral_const_mul,oC hu hv]
def la (U V:El ℝ) (a b z:ℝ) (k j:ℕ) :=
 ∀(w:Fin j→aI k) (r s:Setoid (ax w)),
  aS w < 2*(aA r+aA s)→ g9 U V a b z w r s=0
def eO (U V:El ℝ) (a b z:ℝ) (k j:ℕ) :=
 ∑w:Fin j→aI k,∑r:Setoid (ax w),∑s:Setoid (ax w),
  if aS w=2*(aA r+aA s) then a^aA s*g9 U V a b z w r s else 0
lemma qP (hu:GB U) (hv:GB V)
 {a:ℝ} (ha:0 < a) (M:ℕ→ℕ)
 (hm:Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a))
 {b z:ℝ} {k j:ℕ} (h:la U V a b z k j) :
 Gz (λ n=>∫x,b0 a b k (iV z x)^j∂bQ U V n (M n))
  atTop (𝓝 (eO U V a b z k j)) :=by
 unfold eO
 have he:=tendsto_finsetSum (Gy:Finset (Fin j→aI k)) λ w _=>
  tendsto_finsetSum (Gy:Finset (Setoid (ax w))) λ r _=>
   tendsto_finsetSum (Gy:Finset (Setoid (ax w))) λ s _=>
    qG ha M hm _ _ _ _ (h w r s)
 apply he.congr'
 filter_upwards [IP 0] with n hn
 exact(mc hu hv hn a b z k j).symm
end WeightMoments
section DiagramBridge
open scoped Classical
variable {U V:El ℝ}
lemma wj {c:ℝ} (hc:0≤ c) (U V:El ℝ)
 [dP U] [dP V] (n m:ℕ) :
 qv (iV (Gt c)) (bQ U V n m) (GF U V c n m) :=by
 refine⟨by unfold iV;fun_prop,?_⟩
 unfold bQ GF ch
 congr 1
 funext x i j
 unfold iV cK
 rw[Real.sqrt_div hc]
 ring
lemma uU (U V:El ℝ) [dP U] [dP V] (n m:ℕ) :
 qv (iV 0) (bQ U V n m) (GD n m) :=by
 have:=bw n m
 have he:iV (n:=n) (m:=m) 0=Prod.snd:=by
  funext x i j
  simp[iV]
 rw[he]
 exact G6
def fz (U V:El ℝ) (a b z d:ℝ) (k j:ℕ) :Prop:=
 la U V a b z k j∧
 eO U V a b z k j=∫x,x^j∂Gq d (aE a b k).toNNReal
lemma gV (hu:GB U) (hv:GB V)
 {a:ℝ} (ha:0 < a) (M:ℕ→ℕ)
 (hm:Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a))
 {b z d:ℝ} {k j:ℕ} (h:fz U V a b z d k j)
 (P:(n:ℕ)→El (dY n (M n)))
 (hp:∀n,qv (iV z) (bQ U V n (M n)) (P n)) :
 Gz (λ n=>∫y,b0 a b k y^j∂P n) atTop
  (𝓝 (∫x,x^j∂Gq d (aE a b k).toNNReal)) :=by
 rw[←h.2]
 apply (qP hu hv ha M hm h.1).congr'
 refine HQ λ n=> ?_
 dsimp only
 rw[←(hp n).map_eq,integral_map (hp n).measurable.aemeasurable
  ((dB _ _ _).pow_const j).aestronglyMeasurable]
lemma mq (hu:GB U) (hv:GB V)
 {a b:ℝ} (ha:0 < a) (hb:0 < b) (M:ℕ→ℕ)
 (hm:Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a))
 (xZ:∀k j,fz U V a b 0 (-aE a b k/2) k j)
 (af:∀k j,fz U V a b (Gt b) (aE a b k/2) k j) :
 nn U V a b M:=by
 have:=hu.1
 have:=hv.1
 apply nc hu hv
 intro k j
 exact⟨gV hu hv ha M hm (xZ k j) (λ n=>GD n (M n))
  (λ n=>uU U V n (M n)),
  gV hu hv ha M hm (af k j) (λ n=>GF U V b n (M n))
   (λ n=>wj hb.le U V n (M n))⟩
end DiagramBridge
section Support
open scoped Classical
def aK {D:Type} [Fintype D] (r:Setoid D) (x:D) :Prop:=
 ∀y,dC r y=dC r x→y=x
def bT (p:Prop) :ℕ:=if p then 1 else 0
lemma e7 {D:Type} [Fintype D] (r:Setoid D) :
 2*aA r≤∑x:D,(1+bT (aK r x)) :=by
 rw[←Finset.sum_fiberwise _ (dC r)]
 have he:2*aA r=∑_:Fin (aA r),2:=by simp[mul_comm]
 rw[he]
 apply G0
 intro i _
 let s:=Gy.filter λ x=>dC r x=i
 change 2≤∑x∈s,(1+bT (aK r x))
 by_cases hs:s.card≤1
 ·obtain⟨x,hx⟩:=dz r i
  have hm:x∈s:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  have ha:aK r x:=λ y hy=>Finset.card_le_one.mp hs y
   (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.trans hx⟩) x hm
  exact Ix (by simp[bT,ha] :2≤1+bT (aK r x))
   (H5 (f:=λ y=>1+bT (aK r y)) (λ _ _=>Nat.zero_le _) hm)
 ·rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one]
  omega
def i8 {k:ℕ} :(w:aI k)→(Fin (aj w)→Prop)→(Fin (aj w)→Prop)→Prop
 | none,_,_=>True
 | some ⟨_,S⟩,R,C=>∀h,h ∉ S→¬R (e9 h)∧¬C h.1
lemma ju {A B:Type} [Fintype A] [Fintype B] (f:A→B) (P:B→Prop)
 (S:Finset A) (h:∀i,i ∉ S→¬P (f i)) :
 (∑i,bT (P (f i)))≤S.card:=by
 calc
  _≤∑i:A,(if i∈S then 1 else 0) :=by
   apply G0
   intro i _
   by_cases hi:i∈S
   ·simp[hi,bT];split <;> simp
   ·simp[hi,bT,h i hi]
  _=S.card:=by simp
lemma fc {k:ℕ} (w:aI k)
 (R C:Fin (aj w)→Prop) (h:i8 w R C) :
 ∑i,(1+bT (R i)+(1+bT (C i)))≤bg w:=by
 cases w with
 | none=>simp[aj,bg]
 | some t=>
  obtain⟨i,S⟩:=t
  change Fin (i.val+1)→Prop at R C
  have hr:=ju e9 R S (λ x hx=>(h x hx).1)
  have hc:=ju Prod.fst C S (λ x hx=>(h x hx).2)
  rw[Fintype.sum_prod_type] at hr hc
  simp only[Fintype.sum_bool,e9, ↓reduceIte,Bool.false_eq_true,Finset.sum_add_distrib] at hr hc
  have he:(∑i,bT (R (i+1)))=∑i,bT (R i) :=
   Equiv.sum_comp (Equiv.addRight (1:Fin (i.val+1))) (λ i=>bT (R i))
  rw[he] at hr
  change (∑i:Fin (i.val+1),(1+bT (R i)+(1+bT (C i))))≤2*(i.val+1)+S.card
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
   smul_eq_mul,mul_one]
  omega
lemma rX {k j:ℕ} {w:Fin j→aI k} (r s:Setoid (ax w))
 (h:∀t,i8 (w t) (λ i=>aK r ⟨t,i⟩) (λ i=>aK s ⟨t,i⟩)) :
 2*(aA r+aA s)≤aS w:=by
 rw[mul_add]
 refine(Nat.add_le_add (e7 r) (e7 s)).trans ?_
 rw[←Finset.sum_add_distrib,Fintype.sum_sigma]
 exact G0 λ t _=>fc _ _ _ (h t)
end Support
section Refresh
open scoped Classical
lemma rf {X:Type} [MeasurableSpace X] (P:El X) [dP P] {n:ℕ}
 (f:Fin n→X×X→X) (h:∀i,qv (f i) (P.prod P) P) :
 qv (λ p:(Fin n→X)×(Fin n→X)=>λ i=>f i (p.1 i,p.2 i))
  ((GG λ _=>P).prod (GG λ _=>P)) (GG λ _=>P) :=by
 exact(measurePreserving_pi (λ _=>P.prod P) (λ _=>P) h).comp
  (HJ X X (Fin n) (λ _=>P) (λ _=>P)).symm
def bW {n m:ℕ} (i:Fin n) (j:Fin m) (x:bU n m) (y:dY n m) :
 bU n m:=(x.1,λ u v=>if u=i∧v=j then y u v else x.2 u v)
lemma sg {U V:El ℝ} [dP U] [dP V]
 {n m:ℕ} (i:Fin n) (j:Fin m) :
 qv (λ p:bU n m×dY n m=>bW i j p.1 p.2)
  ((bQ U V n m).prod (GD n m)) (bQ U V n m) :=by
 have:=bw n m
 let f (u:Fin n) (v:Fin m) (p:ℝ×ℝ) :=if u=i∧v=j then p.2 else p.1
 have hp (u:Fin n) (v:Fin m) :qv (f u v) (bY.prod bY) bY:=by
  unfold f
  by_cases h:u=i∧v=j
  ·simp only[if_pos h]
   exact G6
  ·simp only[if_neg h]
   exact G5
 have hr (u:Fin n) :=rf bY (f u) (hp u)
 have ht:=rf (GG λ _:Fin m=>bY) _ hr
 exact((MeasurePreserving.id (ch U V n m)).prod ht).comp
  (G4 (ch U V n m) (GD n m) (GD n m))
lemma rx {U V:El ℝ} [dP U] [dP V]
 {n m:ℕ} (i:Fin n) (j:Fin m) {F:bU n m→ℝ}
 (hi:qu F (bQ U V n m))
 (hz:∀x,∫y,F (bW i j x y)∂GD n m=0) :
 ∫x,F x∂bQ U V n m=0:=by
 have:=bw n m
 have:=iG U V n m
 have h:=sg (U:=U) (V:=V) i j
 have h' :qu (λ p:bU n m×dY n m=>F (bW i j p.1 p.2))
  ((bQ U V n m).prod (GD n m)) :=h.integrable_comp_of_integrable hi
 have he:=integral_map h.measurable.aemeasurable
  (show AEStronglyMeasurable F _ by rw[h.map_eq];exact hi.aestronglyMeasurable)
 rw[h.map_eq] at he
 rw[he,G9 _ h']
 simp only[hz,integral_zero]
lemma rm (i:Fin n) (j:Fin m) :
 ∫y,(y i j)^2-1∂GD n m=(0:ℝ) :=by
 have:=bw n m
 have he:(∫y,(y i j)^2∂GD n m)=(1:ℝ) :=by
  let f:ℝ→ℝ:=λ x=>x^2
  have hf:AEStronglyMeasurable f bY:=by unfold f;fun_prop
  have hu:AEStronglyMeasurable (λ x:Fin m→ℝ=>f (x j)) (GG λ _=>bY) :=
   (show Measurable f by unfold f;fun_prop).aestronglyMeasurable.comp_measurePreserving
    (He (λ _:Fin m=>bY) j)
  exact(integral_comp_eval (μ:=λ _:Fin n=>GG λ _:Fin m=>bY) (i:=i) hu).trans
   ((integral_comp_eval (μ:=λ _:Fin m=>bY) (i:=j) hf).trans jK)
 rw[G7 (GY he) (GN _),he]
 simp
end Refresh
section Isolated
open scoped Classical
lemma os {i:ℕ} {S:Finset (c6 i)} {h l:c6 i}
 (hh:h ∉ S) (hl:l ∉ S) (he:e9 l=e9 h) (hc:l.1=h.1)
 (hn:¬(i=0∧S=∅)) :l=h:=by
 by_cases hi:i=0
 ·subst i
  by_contra e
  have hu:({l,h} :Finset (c6 0))=Gy:=
   Finset.eq_univ_of_card _ (by simp[e,c6])
  apply hn
  refine⟨rfl,IG λ x hx=> ?_⟩
  have hm:x∈({l,h} :Finset (c6 0)) :=hu.symm ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp hm with rfl | hm
  ·exact hl hx
  ·rw[Finset.mem_singleton.mp hm] at hx
   exact hh hx
 have:NeZero i:=⟨hi⟩
 have hs:h.1≠h.1+1:=by
  intro he
  exact(Fin.zero_ne_one' (n:=i)) (Js (show h.1+0=h.1+1 by simp at he))
 exact Prod.ext hc (by
  unfold e9 at he
  rw[hc] at he
  cases el:l.2 <;> cases eh:h.2 <;> simp_all)
lemma po {n m:ℕ} (z:ℝ) (r:Fin (0+1)→Fin n)
 (c:Fin (0+1)→Fin m) (x:bU n m) :
 jI (i:=0) z ∅ r c x=(x.2 (r 0) (c 0))^2-1:=by
 have he:fH (i:=0) r c x=λ _=>x.2 (r 0) (c 0) :=by
  funext h
  have af:e9 h=0:=Fin.ext (by omega)
  have ag:h.1=0:=Fin.ext (by omega)
  rw[fH,af,ag]
 simp[jI,he,c6]
lemma vl {i n m:ℕ} (z:ℝ) {S:Finset (c6 i)} (r:Fin (i+1)→Fin n)
 (c:Fin (i+1)→Fin m) (hr:Gw r) (hc:Gw c)
 (h:c6 i) (hh:h ∉ S) (x:bU n m) :
 (∫y,jI z S r c (bW (r (e9 h)) (c h.1) x y)∂GD n m)=0:=by
 by_cases hn:i=0∧S=∅
 ·obtain⟨rfl,rfl⟩:=hn
  have he:e9 h=0:=Fin.ext (by omega)
  have hf:h.1=0:=Fin.ext (by omega)
  simp_rw [po,he,hf]
  simpa[bW] using rm (r 0) (c 0)
 let u:=r (e9 h)
 let v:=c h.1
 have he (y:dY n m) :
  (∏l∈Sᶜ,fH r c (bW u v x y) l)=
  y u v* ∏l∈(Sᶜ:Finset (c6 i)).erase h,fH r c x l:=by
  rw[←HG _ _ (Finset.mem_compl.mpr hh)]
  have h0:fH r c (bW u v x y) h=y u v:=by simp[fH,bW,u,v]
  rw[h0]
  congr 1
  apply GX rfl
  intro l hl
  obtain⟨lN,hl⟩:=GO.mp hl
  have hp:¬(r (e9 l)=u∧c l.1=v) :=
   λ p=>lN (os hh (Finset.mem_compl.mp hl) (hr p.1) (hc p.2) hn)
  exact if_neg hp
 have hz:(if S= ∅ then (if i=0 then (1:ℝ) else 0) else 0)=0:=by
  by_cases hs:S=∅
  ·simp[hs,show i≠0 from λ hi=>hn ⟨hi,hs⟩]
  ·simp[hs]
 have hs (y:dY n m) (l:c6 i) :lj z r c (bW u v x y) l=lj z r c x l:=
  rfl
 change (∫y,jI z S r c (bW u v x y)∂GD n m)=0
 simp only[jI,hz,sub_zero,hs,he,integral_const_mul,integral_mul_const,
  (kI u v).2,zero_mul,mul_zero]
lemma nq {k n m:ℕ} (a b z:ℝ) (w:aI k)
 (r:Fin (aj w)→Fin n) (c:Fin (aj w)→Fin m)
 {u:Fin n} {v:Fin m} (h:(∀i,r i≠u)∨(∀i,c i≠v))
 (x:bU n m) (y:dY n m) :
 cY a b z w r c (bW u v x y)=cY a b z w r c x:=by
 cases w with
 | none=>rfl
 | some p=>
  obtain⟨i,S⟩:=p
  have he (l:c6 i.val) :fH r c (bW u v x y) l=fH r c x l:=by
   have ht:¬(r (e9 l)=u∧c l.1=v) :=λ p=>h.elim (λ g=>g _ p.1) (λ g=>g _ p.2)
   exact if_neg ht
  simp only[cY,jI,he]
  rfl
end Isolated
section Absence
open scoped Classical
lemma oN {k n m:ℕ} (a b z:ℝ) (w:aI k)
 (r:Fin (aj w)→Fin n) (c:Fin (aj w)→Fin m)
 (R C:Fin (aj w)→Prop) (hn:¬i8 w R C) :
 ∃u v,((∃i,R i∧r i=u)∨(∃i,C i∧c i=v))∧
  ∀x,(∫y,cY a b z w r c (bW u v x y)∂GD n m)=0:=by
 cases w with
 | none=>exact(hn trivial).elim
 | some p=>
  obtain⟨i,S⟩:=p
  change Fin (i.val+1)→Fin n at r
  change Fin (i.val+1)→Fin m at c
  change Fin (i.val+1)→Prop at R C
  change ¬(∀h,h ∉ S→¬R (e9 h)∧¬C h.1) at hn
  obtain⟨h,hm⟩:=not_forall.mp hn
  have hh:h ∉ S:=by
   by_contra hx
   exact hm λ he=>(he hx).elim
  have hd:R (e9 h)∨C h.1:=by tauto
  refine⟨r (e9 h),c h.1,hd.imp (λ hx=>⟨_,hx,rfl⟩) (λ hx=>⟨_,hx,rfl⟩),?_⟩
  intro x
  by_cases hr:Gw r
  ·by_cases hc:Gw c
   ·simp only[cT,hr,hc, ↓reduceIte,integral_const_mul,
     vl z r c hr hc h hh x,mul_zero]
   ·simp[cT,hr,hc]
  ·simp[cT,hr]
lemma kM {U V:El ℝ} (hu:GB U) (hv:GB V)
 {j k:ℕ} (a b z:ℝ) (w:Fin j→aI k) (r s:Setoid (ax w))
 (t:Fin j) (hn:¬i8 (w t) (λ i=>aK r ⟨t,i⟩) (λ i=>aK s ⟨t,i⟩)) :
 g9 U V a b z w r s=0:=by
 have:=hu.1
 have:=hv.1
 let R:=λ(h:Fin j) (i:Fin (aj (w h)))=>dC r ⟨h,i⟩
 let C:=λ(h:Fin j) (i:Fin (aj (w h)))=>dC s ⟨h,i⟩
 let F:=λ h=>cY a b z (w h) (R h) (C h)
 obtain⟨u,v,hl,kQ⟩:=oN a b z (w t) (R t) (C t) _ _ hn
 apply rx u v (jb hu hv a b z w (dC r) (dC s))
 intro x
 have vI (h:Fin j) (lN:h≠t) :(∀i,R h i≠u)∨(∀i,C h i≠v) :=by
  rcases hl with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  ·left
   intro l he
   exact lN (congrArg GH (hi ⟨h,l⟩ he))
  ·right
   intro l he
   exact lN (congrArg GH (hi ⟨h,l⟩ he))
 have he (y:dY (aA r) (aA s)) :
  cn a b z w (dC r) (dC s) (bW u v x y)=
   F t (bW u v x y)* ∏h∈Gy.erase t,F h x:=by
  unfold cn
  rw[←HG _ _ (Finset.mem_univ t)]
  apply congrArg (λ p=>F t (bW u v x y)*p)
  apply GX rfl
  intro h hh
  exact nq a b z (w h) (R h) (C h) (vI h (GO.mp hh).1) x y
 simp_rw [he]
 rw[integral_mul_const,show(∫y,F t (bW u v x y)∂GD _ _)=0 from kQ x,zero_mul]
lemma mT {U V:El ℝ} (hu:GB U) (hv:GB V)
 (a b z:ℝ) (k j:ℕ) :la U V a b z k j:=by
 intro w r s h
 by_contra hh
 apply h.not_ge
 apply rX
 intro t
 exact of_not_not λ hn=>hh (kM hu hv a b z w r s t hn)
end Absence
section Leading
open scoped Classical
lemma pZ {A B:Type} [Fintype A] [Fintype B] (f:A→B) (P:B→Prop)
 (S:Finset A) (h:∀i,i ∉ S→¬P (f i))
 (he:(∑i,bT (P (f i)))=S.card) (i:A) :i∈S↔P (f i) :=by
 refine⟨λ hi=> ?_,λ hp=>of_not_not λ hn=>h i hn hp⟩
 by_contra hh
 have ht (j:A) (hj:j ∉ S.erase i) :¬P (f j) :=by
  by_cases DS:j=i
  ·rwa [DS]
  ·exact h j λ Cq=>hj (GO.mpr ⟨DS,Cq⟩)
 exact(Finset.card_erase_lt_of_mem hi).not_ge (he.symm.trans_le (ju f P _ ht))
def iA {k:ℕ} :(w:aI k)→(Fin (aj w)→Prop)→(Fin (aj w)→Prop)→Prop
 | none,_,_=>True
 | some ⟨_,S⟩,R,C=>
  (S= ∅ ∧∀i,¬R i∧¬C i)∨(S=Gy∧∀i,R i∧C i)
lemma fF {i:ℕ} (R:Fin (i+1)→Prop)
 (h:∀x,R x↔R (x+1)) (x:Fin (i+1)) :R x↔R 0:=by
 induction x using Fin.induction with
 | zero=>rfl
 | succ x ih=>
  have hs:x.castSucc+1=x.succ:=by
   apply Fin.ext
   rw[Fin.val_add_one_of_lt x.castSucc_lt_last]
   rfl
  exact((h x.castSucc).trans (by rw[hs])).symm.trans ih
lemma nA {k:ℕ} (w:aI k)
 (R C:Fin (aj w)→Prop) (h:i8 w R C)
 (j9:(∑i,(1+bT (R i)+(1+bT (C i))))=bg w) :
 iA w R C:=by
 cases w with
 | none=>trivial
 | some t=>
  obtain⟨i,S⟩:=t
  change Fin (i.val+1)→Prop at R C
  change (∑j:Fin (i.val+1),(1+bT (R j)+(1+bT (C j))))=
   2*(i.val+1)+S.card at j9
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
   smul_eq_mul,mul_one] at j9
  have hr:=ju e9 R S (λ x hx=>(h x hx).1)
  have hc:=ju Prod.fst C S (λ x hx=>(h x hx).2)
  have he:(∑j,bT (R (j+1)))=∑j,bT (R j) :=
   Equiv.sum_comp (Equiv.addRight (1:Fin (i.val+1))) (λ j=>bT (R j))
  have Az:(∑x:c6 i.val,bT (R (e9 x)))+
   (∑x:c6 i.val,bT (C x.1))=S.card+S.card:=by
   rw[Fintype.sum_prod_type,Fintype.sum_prod_type]
   simp only[Fintype.sum_bool,e9, ↓reduceIte,Bool.false_eq_true,Finset.sum_add_distrib,he]
   omega
  have zn:∀l r s:ℕ,l≤ s→ r≤ s→l+r=s+s→l=s∧r=s:=by intros;omega
  obtain⟨af,ag⟩:=zn _ _ _ hr hc Az
  have hR:=pZ e9 R S (λ x hx=>(h x hx).1) af
  have hC:=pZ Prod.fst C S (λ x hx=>(h x hx).2) ag
  have hs (j) :R j↔C j:=(hR (j,true)).symm.trans (hC (j,true))
  have Ca (j) :R j↔R (j+1) :=
   (hs j).trans ((hC (j,false)).symm.trans (hR (j,false)))
  have ht:=fF R Ca
  have hu (j) :C j↔R 0:=(hs j).symm.trans (ht j)
  by_cases h0:R 0
  ·right
   exact⟨Finset.eq_univ_iff_forall.mpr λ x=>(hC x).mpr ((hu _).mpr h0),
    λ j=>⟨(ht _).mpr h0,(hu _).mpr h0⟩⟩
  ·left
   exact⟨IG λ x hx=>h0 ((hu _).mp ((hC x).mp hx)),
    λ j=>⟨λ hj=>h0 ((ht j).mp hj),λ hj=>h0 ((hu j).mp hj)⟩⟩
def eW {D:Type} [Fintype D] (r:Setoid D) :=
 ∀y:Fin (aA r),(Gy.filter (λ x=>dC r x=y)).card≤2
lemma gR {D:Type} [Fintype D] (r:Setoid D)
 (j9:(∑x:D,(1+bT (aK r x)))=2*aA r) :eW r:=by
 rw[←Finset.sum_fiberwise _ (dC r)] at j9
 have he:2*aA r=∑_:Fin (aA r),2:=by simp[mul_comm]
 rw[he] at j9
 intro y
 by_contra! hy
 apply j9.le.not_gt
 apply Finset.sum_lt_sum
 ·intro i _
  let s:=Gy.filter λ x=>dC r x=i
  change 2≤∑x∈s,(1+bT (aK r x))
  by_cases hs:s.card≤1
  ·obtain⟨x,hx⟩:=dz r i
   have hm:x∈s:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
   have ha:aK r x:=λ y hy=>Finset.card_le_one.mp hs y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.trans hx⟩) x hm
   exact Ix (by simp[bT,ha] :2≤1+bT (aK r x))
    (H5 (f:=λ y=>1+bT (aK r y)) (λ _ _=>Nat.zero_le _) hm)
  ·rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one]
   omega
 ·refine⟨y,Finset.mem_univ _,?_⟩
  rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one]
  omega
def cb {k j:ℕ} (w:Fin j→aI k) (r s:Setoid (ax w)) :Prop:=
 eW r∧eW s∧∀t,iA (w t) (λ i=>aK r ⟨t,i⟩) (λ i=>aK s ⟨t,i⟩)
lemma l6 {U V:El ℝ} (hu:GB U) (hv:GB V)
 {k j:ℕ} {a b z:ℝ} {w:Fin j→aI k} {r s:Setoid (ax w)}
 (Fi:aS w=2*(aA r+aA s)) (lN:g9 U V a b z w r s≠0) :
 cb w r s:=by
 let R:=λ(t:Fin j) (i:Fin (aj (w t)))=>aK r ⟨t,i⟩
 let C:=λ(t:Fin j) (i:Fin (aj (w t)))=>aK s ⟨t,i⟩
 let F:=λ t=>∑i,(1+bT (R t i)+(1+bT (C t i)))
 have hn (t) :i8 (w t) (R t) (C t) :=
  of_not_not λ ht=>lN (kM hu hv a b z w r s t ht)
 have eP (t) :F t≤bg (w t) :=fc _ _ _ (hn t)
 have hh:(∑x,(1+bT (aK r x)))+(∑x,(1+bT (aK s x)))=∑t,F t:=by
  rw[←Finset.sum_add_distrib,Fintype.sum_sigma]
 have he:(∑t,F t)≤aS w:=G0 λ t _=>eP t
 have af:=e7 r
 have ag:=e7 s
 refine⟨gR r (by omega),gR s (by omega),?_⟩
 intro t
 refine nA _ (R t) (C t) (hn t) (le_antisymm (eP t) ?_)
 by_contra! h
 have:(∑i,F i) < aS w:=
  Finset.sum_lt_sum (λ i _=>eP i) ⟨t,Finset.mem_univ _,h⟩
 omega
end Leading
def lb (U V:El ℝ) (a b:ℝ) :=
 ∀k j:ℕ,
  eO U V a b 0 k j=
   (∫x,x^j∂Gq (-aE a b k/2) (aE a b k).toNNReal)∧
  eO U V a b (Gt b) k j=
   (∫x,x^j∂Gq (aE a b k/2) (aE a b k).toNNReal)
lemma ng {U V:El ℝ} (hu:GB U) (hv:GB V)
 {a b:ℝ} (ha:0 < a) (hb:0 < b) (M:ℕ→ℕ)
 (hm:Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a))
 (hc:lb U V a b) :nn U V a b M:=
 mq hu hv ha hb M hm
  (λ k j=>⟨mT hu hv _ _ _ _ _,(hc k j).1⟩)
  (λ k j=>⟨mT hu hv _ _ _ _ _,(hc k j).2⟩)
section ScalarMoments
def aN (a v:ℝ) :ℕ→ℝ
 | 0=>1
 | 1=>a
 | k+2=>a*aN a v (k+1)+(k+1)*v*aN a v k
def cD (a:ℝ) (v:ℝ≥0) (n:ℕ) (t:ℝ) :=
 ∫x,x^n*Gs (t*x)∂Gq a v
lemma eg (a:ℝ) (v:ℝ≥0) (n:ℕ) (t:ℝ) :
 HasDerivAt (cD a v n) (cD a v (n+1) t) t:=
 hasDerivAt_integral_pow_mul_exp_real (X:=id) (μ:=Gq a v) (by simp) n
lemma rk (a:ℝ) (v:ℝ≥0) (t:ℝ) :
 cD a v 1 t=(a+v*t)*cD a v 0 t:=by
 have h:cD a v 0=λ x=>Gs (a*x+v*x^2/2) :=by
  rw[←mgf_id_gaussianReal]
  funext u
  simp[cD,mgf]
 have hd:HasDerivAt (λ x=>a*x+v*x^2/2) (a+v*t) t:=by
  convert! ((hasDerivAt_id' t).const_mul a).add
   ((((hasDerivAt_id' t).pow 2).const_mul (v:ℝ)).div_const 2) using 1
  first | rfl | ring
 have hh:=eg a v 0 t
 rw[h] at hh ⊢
 rw[hh.unique hd.exp,mul_comm]
lemma r8 (a:ℝ) (v:ℝ≥0) (n:ℕ) (t:ℝ) :
 cD a v (n+2) t=(a+v*t)*cD a v (n+1) t+
  (n+1)*v*cD a v n t:=by
 have hd:HasDerivAt (λ x:ℝ=>a+v*x) (v:ℝ) t:=by
  simpa using(((hasDerivAt_id' t).const_mul (v:ℝ)).const_add a)
 induction n generalizing t with
 | zero=>
  have he:=eg a v 1 t
  rw[funext (rk a v)] at he
  rw[he.unique (hd.mul (eg a v 0 t))]
  push_cast
  first | rfl | ring
 | succ n ih=>
  have he:=eg a v (n+2) t
  rw[funext (λ u=>ih u (by simpa using(((hasDerivAt_id' u).const_mul (v:ℝ)).const_add a)))] at he
  rw[he.unique ((hd.mul (eg a v (n+1) t)).add
   ((eg a v n t).const_mul (((n:ℝ)+1)*v)))]
  push_cast
  first | rfl | ring
lemma dA (a:ℝ) (v:ℝ≥0) (n:ℕ) :
 (∫x,x^n∂Gq a v)=aN a v n:=by
 induction n using Nat.twoStepInduction with
 | zero=>simp[aN]
 | one=>simp[aN,integral_id_gaussianReal]
 | more n ih ih'=>
  have h:=r8 a v n 0
  simp only[cD,zero_mul,Real.exp_zero,mul_one,mul_zero,add_zero] at h
  rw[h,ih,ih',aN]
def aB:ℕ→ℕ→ℝ
 | p,0=>aN 0 1 p
 | p,q+1=>aB (p+2) q-aB p q
lemma fq (p q:ℕ) :
 qu (λ x=>x^p*(x^2-1)^q) bY:=by
 induction q generalizing p with
 | zero=>
  simp only[pow_zero,mul_one]
  exact Hv (X:=id) (μ:=bY) (by simp[bY]) p
 | succ q ih=>
  convert (ih (p+2)).sub (ih p) using 1
  funext x
  simp only[Pi.sub_apply,pow_succ]
  first | rfl | ring
lemma nX (p q:ℕ) :
 (∫x,x^p*(x^2-1)^q∂bY)=aB p q:=by
 induction q generalizing p with
 | zero=>simp[aB,bY,dA]
 | succ q ih=>
  have he (x:ℝ) :x^p*(x^2-1)^(q+1)=x^(p+2)*(x^2-1)^q-x^p*(x^2-1)^q:=by ring
  simp_rw [he]
  rw[G7 (fq _ _) (fq _ _),ih,ih,aB]
end ScalarMoments
section Universality
open scoped Classical
def cV {n m:ℕ} (y:dY n m) :bU n m:=
 ((λ _=>1,λ _=>1),y)
def bb {D:Type} [Fintype D] (R:D→Prop) (u:D→ℝ) :=
 ∏i,if R i then u i^2 else 1
lemma ow {i n m:ℕ} (z:ℝ) (r:Fin (i+1)→Fin n)
 (c:Fin (i+1)→Fin m) (x:bU n m) :
 jI z Gy r c x=(z^2)^(i+1)*
  (∏j,(x.1.1 (r j))^2)*(∏j,(x.1.2 (c j))^2) :=by
 have he:(∏j,x.1.1 (r (j+1)))= ∏j,x.1.1 (r j) :=
  Equiv.prod_comp (Equiv.addRight (1:Fin (i+1))) (λ j=>x.1.1 (r j))
 have hn:(Gy:Finset (c6 i))≠ ∅ :=Ha.ne_empty
 simp only[jI,hn, ↓reduceIte,Finset.compl_univ,Finset.prod_empty,mul_one,
  sub_zero,Fintype.prod_prod_type,Fintype.prod_bool,lj,e9,
  Bool.false_eq_true,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
  he,Finset.prod_pow,←pow_mul,c6,Fintype.card_bool,Fintype.card_prod]
 ring
lemma n9 {D:Type} [Fintype D] {R:D→Prop} (h:∀i,R i) (u:D→ℝ) :
 bb R u= ∏i,u i^2:=by simp[bb,h]
lemma jF {D:Type} [Fintype D] {R:D→Prop} (h:∀i,¬R i) (u:D→ℝ) :
 bb R u=1:=by simp[bb,h]
lemma sj {k n m:ℕ} (a b z:ℝ) (w:aI k)
 (r:Fin (aj w)→Fin n) (c:Fin (aj w)→Fin m)
 (R C:Fin (aj w)→Prop) (h:iA w R C) (x:bU n m) :
 cY a b z w r c x=cY a b z w r c (cV x.2)*
  bb R (x.1.1∘ r)*bb C (x.1.2∘c) :=by
 cases w with
 | none=>
  have he (P:Fin (aj (none:aI k))→Prop)
   (u:Fin (aj (none:aI k))→ℝ) :bb P u=1:=by
   change Fin 0→Prop at P
   change Fin 0→ℝ at u
   exact jF (λ i=>Fin.elim0 i) u
  rw[he,he,mul_one,mul_one]
  rfl
 | some p=>
  obtain⟨i,S⟩:=p
  change Fin (i.val+1)→Fin n at r
  change Fin (i.val+1)→Fin m at c
  change Fin (i.val+1)→Prop at R C
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  ·have hR:∀j,¬R j:=λ j=>(h j).1
   have hC:∀j,¬C j:=λ j=>(h j).2
   erw [jF hR,jF hC,mul_one,mul_one]
   simp[cT,jI,fH,cV]
  ·have hR:∀j,R j:=λ j=>(h j).1
   have hC:∀j,C j:=λ j=>(h j).2
   erw [n9 hR,n9 hC]
   simp only[cT,ow,
    cV,one_pow,Finset.prod_const_one,mul_one]
   split_ifs <;> simp only[mul_assoc,zero_mul]
   rfl
lemma vm {k j:ℕ} (a b z:ℝ) {w:Fin j→aI k} {r s:Setoid (ax w)}
 (h:cb w r s) (x:bU (aA r) (aA s)) :
 cn a b z w (dC r) (dC s) x=cn a b z w (dC r) (dC s) (cV x.2)*
  bb (aK r) (x.1.1∘dC r)*bb (aK s) (x.1.2∘dC s) :=by
 unfold cn
 have he (t:Fin j) :=sj a b z (w t)
  (λ i=>dC r ⟨t,i⟩) (λ i=>dC s ⟨t,i⟩) _ _ (h.2.2 t) x
 simp_rw [he,Finset.prod_mul_distrib]
 simp only[bb,Fintype.prod_sigma,Function.comp_apply]
lemma oa {D:Type} [Fintype D] (r:Setoid D)
 {P:El ℝ} (hP:GB P) :
 (∫u,bb (aK r) (u∘dC r)∂GG (λ _=>P))=1:=by
 have:=hP.1
 let F:=λ(i:Fin (aA r)) (a:ℝ)=>
  ∏x:D with dC r x=i,if aK r x then a^2 else 1
 have he (u:Fin (aA r)→ℝ) :
  bb (aK r) (u∘dC r)= ∏i,F i (u i) :=by
  unfold bb
  rw[←Finset.prod_fiberwise _ (dC r)]
  apply GX rfl
  intro i _
  apply GX rfl
  intro x hx
  rw[Function.comp_apply,(Finset.mem_filter.mp hx).2]
 simp_rw [he]
 rw[Hp F]
 apply HL
 intro i _
 by_cases ha:∃x,dC r x=i∧aK r x
 ·obtain⟨x,hx,h⟩:=ha
  have hf:F i=λ z=>z^2:=by
   funext z
   unfold F
   rw[HI x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)]
   ·exact if_pos h
   ·intro y hy lN
    exact(lN (h y ((Finset.mem_filter.mp hy).2.trans hx.symm))).elim
  rw[hf]
  exact hP.2.2.1
 ·have hf:F i=λ _=>1:=by
   funext z
   apply HL
   intro x hx
   exact if_neg λ h=>ha ⟨x,(Finset.mem_filter.mp hx).2,h⟩
  simp[hf]
lemma oD {U V:El ℝ} (hu:GB U) (hv:GB V)
 {k j:ℕ} (a b z:ℝ) {w:Fin j→aI k} {r s:Setoid (ax w)}
 (h:cb w r s) :
 g9 U V a b z w r s=
  ∫y,cn a b z w (dC r) (dC s) (cV y)∂GD (aA r) (aA s) :=by
 have:=hu.1
 have:=hv.1
 have:=bw (aA r) (aA s)
 let F:=λ u=>bb (aK r) (u∘dC r)
 let G:=λ v=>bb (aK s) (v∘dC s)
 let H:=λ y=>cn a b z w (dC r) (dC s) (cV y)
 unfold g9 bQ ch
 have he (x:bU (aA r) (aA s)) :cn a b z w (dC r) (dC s) x=
  (F x.1.1*G x.1.2)*H x.2:=by
  rw[vm a b z h]
  unfold F G H
  ring
 conv_lhs=>simp only[he]
 rw[H9 (λ p:k8 (aA r) (aA s)=>F p.1*G p.2) H,H9 F G,
  oa r hu,oa s hv,one_mul,one_mul]
end Universality
section Arithmetic
open scoped Classical
def ia {I:Type} [Fintype I] {n m:ℕ} (r:I→Fin n) (c:I→Fin m)
 (u:Fin n) (v:Fin m) :ℕ:=∑i,bT (r i=u∧c i=v)
lemma ot {n m:ℕ} (i:Fin n) (j:Fin m) (y:dY n m) :
 (∏u,∏v,y u v^bT (i=u∧j=v))=y i j:=by
 rw[HI i (Finset.mem_univ _)]
 ·rw[HI j (Finset.mem_univ _)]
  ·simp[bT]
  ·intro v _ hv
   simp[bT,Ne.symm hv]
 ·intro u _ hu
  simp[bT,Ne.symm hu]
lemma u9 {I:Type} [Fintype I] {n m:ℕ} (r:I→Fin n) (c:I→Fin m)
 (y:dY n m) :
 (∏u,∏v,y u v^ia r c u v)= ∏i,y (r i) (c i) :=by
 simp only[ia,←Finset.prod_pow_eq_pow_sum]
 have he (u:Fin n) :
  (∏v,∏i,y u v^bT (r i=u∧c i=v))= ∏i,∏v,y u v^bT (r i=u∧c i=v) :=
  I7
 simp_rw [he]
 rw[I7]
 exact GX rfl λ i _=>ot (r i) (c i) y
def dM {i n m:ℕ} (S:Finset (c6 i)) (r:Fin (i+1)→Fin n)
 (c:Fin (i+1)→Fin m) (u:Fin n) (v:Fin m) :ℕ:=
 if S= ∅ ∧i≠0 then ia (r∘e9) (λ h:c6 i=>c h.1) u v else 0
def aW {i n m:ℕ} (S:Finset (c6 i)) (r:Fin (i+1)→Fin n)
 (c:Fin (i+1)→Fin m) (u:Fin n) (v:Fin m) :ℕ:=
 if S= ∅ ∧i=0 then bT (r 0=u∧c 0=v) else 0
def c9 {i:ℕ} (z:ℝ) (S:Finset (c6 i)) :=
 if S= ∅ then 1 else (z^2)^(i+1)
lemma uE {i n m:ℕ} (z:ℝ) (S:Finset (c6 i)) (r:Fin (i+1)→Fin n)
 (c:Fin (i+1)→Fin m) (y:dY n m) (h:S= ∅ ∨S=Gy) :
 jI z S r c (cV y)=
  c9 z S* ∏u,∏v,y u v^dM S r c u v*
   (y u v^2-1)^aW S r c u v:=by
 rcases h with rfl | rfl
 ·by_cases hi:i=0
  ·subst i
   rw[po]
   simp only[cV,dM,aW,c9,ne_eq,not_true_eq_false,
    and_false,and_self,↓reduceIte,pow_zero,one_mul]
   exact(ot (r 0) (c 0) (λ u v=>y u v^2-1)).symm
  ·simp only[dM,aW,c9,hi,and_false,ne_eq,not_false_eq_true,
    and_self,↓reduceIte,pow_zero,mul_one,one_mul]
   rw[u9]
   simp[jI,hi,fH,cV]
 ·have hn:(Gy:Finset (c6 i))≠ ∅ :=Ha.ne_empty
  simp[dM,aW,c9,hn,ow,cV]
def eU {k n m:ℕ} (a b z:ℝ) :
 (w:aI k)→(Fin (aj w)→Fin n)→(Fin (aj w)→Fin m)→ℝ
 | none,_,_=> -(aE a b k/2)
 | some ⟨i,S⟩,r,c=>
  if Gw r then if Gw c then
   b^(i.val+1)/(2*((i.val:ℝ)+1))*c9 z S else 0 else 0
def aU {k n m:ℕ} :
 (w:aI k)→(Fin (aj w)→Fin n)→(Fin (aj w)→Fin m)→Fin n→Fin m→ℕ
 | none,_,_,_,_=>0
 | some ⟨_,S⟩,r,c,u,v=>dM S r c u v
def aH {k n m:ℕ} :
 (w:aI k)→(Fin (aj w)→Fin n)→(Fin (aj w)→Fin m)→Fin n→Fin m→ℕ
 | none,_,_,_,_=>0
 | some ⟨_,S⟩,r,c,u,v=>aW S r c u v
lemma ro {k n m:ℕ} (a b z:ℝ) (w:aI k)
 (r:Fin (aj w)→Fin n) (c:Fin (aj w)→Fin m)
 {R C:Fin (aj w)→Prop} (h:iA w R C) (y:dY n m) :
 cY a b z w r c (cV y)=
  eU a b z w r c* ∏u,∏v,y u v^aU w r c u v*
   (y u v^2-1)^aH w r c u v:=by
 cases w with
 | none=>simp[cY,eU,aU,aH]
 | some p=>
  obtain⟨i,S⟩:=p
  change Fin (i.val+1)→Fin n at r
  change Fin (i.val+1)→Fin m at c
  have hs:S=∅ ∨S=Gy:=h.imp And.left And.left
  simp only[cT,eU,aU,aH,uE z S r c y hs]
  split_ifs <;> first | contradiction | simp[mul_assoc]
lemma qC {J:Type} [Fintype J] {n m:ℕ}
 (G:J→ℝ) (p q:J→Fin n→Fin m→ℕ) (y:dY n m) :
 (∏t:J,G t* ∏u,∏v,y u v^p t u v*(y u v^2-1)^q t u v)=
  (∏t:J,G t)* ∏u,∏v,y u v^(∑t,p t u v)*(y u v^2-1)^(∑t,q t u v) :=by
 rw[Finset.prod_mul_distrib]
 apply congrArg (λ x=>(∏t:J,G t)*x)
 rw[I7]
 refine GX rfl λ u _=> ?_
 rw[I7]
 refine GX rfl λ v _=> ?_
 rw[Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]
lemma sv (n m:ℕ) (G:ℝ) (p q:Fin n→Fin m→ℕ) :
 (∫y,G* ∏u,∏v,y u v^p u v*(y u v^2-1)^q u v∂GD n m)=
  G* ∏u,∏v,aB (p u v) (q u v) :=by
 let f:=λ(u:Fin n) (r:Fin m→ℝ)=>∏v,r v^p u v*(r v^2-1)^q u v
 rw[integral_const_mul]
 unfold GD
 rw[Hp f]
 apply congrArg (λ x=>G*x)
 refine GX rfl λ u _=> ?_
 unfold f
 rw[Hp (λ v (x:ℝ)=>x^p u v*(x^2-1)^q u v)]
 exact GX rfl λ v _=>nX (p u v) (q u v)
def jR {k j:ℕ} (a b z:ℝ) (w:Fin j→aI k)
 (r s:Setoid (ax w)) :ℝ:=
 let R:=λ(t:Fin j) (i:Fin (aj (w t)))=>dC r ⟨t,i⟩
 let C:=λ(t:Fin j) (i:Fin (aj (w t)))=>dC s ⟨t,i⟩
 (∏t,eU a b z (w t) (R t) (C t))*
  ∏u,∏v,aB (∑t,aU (w t) (R t) (C t) u v)
   (∑t,aH (w t) (R t) (C t) u v)
lemma qa {U V:El ℝ} (hu:GB U) (hv:GB V)
 {k j:ℕ} (a b z:ℝ) {w:Fin j→aI k} {r s:Setoid (ax w)}
 (h:cb w r s) :
 g9 U V a b z w r s=jR a b z w r s:=by
 rw[oD hu hv a b z h]
 let R:=λ(t:Fin j) (i:Fin (aj (w t)))=>dC r ⟨t,i⟩
 let C:=λ(t:Fin j) (i:Fin (aj (w t)))=>dC s ⟨t,i⟩
 let G:=λ t=>eU a b z (w t) (R t) (C t)
 let p:=λ t=>aU (w t) (R t) (C t)
 let q:=λ t=>aH (w t) (R t) (C t)
 refine Eq.trans ?_ (sv (aA r) (aA s) (∏t,G t)
  (λ u v=>∑t,p t u v) (λ u v=>∑t,q t u v))
 refine GQ (GK _ λ y=> ?_)
 refine Eq.trans ?_ (qC G p q y)
 exact GX rfl λ t _=>ro a b z (w t) (R t) (C t) (h.2.2 t) y
end Arithmetic
section CountReduction
open scoped Classical
def dE (a b z:ℝ) (k j:ℕ) :ℝ:=
 ∑w:Fin j→aI k,∑r:Setoid (ax w),∑s:Setoid (ax w),
  if aS w=2*(aA r+aA s)∧cb w r s
  then a^aA s*jR a b z w r s else 0
lemma k5 {U V:El ℝ} (hu:GB U) (hv:GB V)
 (a b z:ℝ) (k j:ℕ) :
 eO U V a b z k j=dE a b z k j:=by
 unfold eO dE
 refine GJ rfl λ w _=>GJ rfl λ r _=>GJ rfl λ s _=> ?_
 by_cases hd:aS w=2*(aA r+aA s)
 ·by_cases hr:cb w r s
  ·simp[hd,hr,qa hu hv a b z hr]
  ·have he:g9 U V a b z w r s=0:=
    of_not_not λ h=>hr (l6 hu hv hd h)
   simp[he,hr]
 ·simp[hd]
def lX (a b:ℝ) :Prop:=
 ∀k j:ℕ,
  dE a b 0 k j=aN (-aE a b k/2) (aE a b k) j∧
  dE a b (Gt b) k j=aN (aE a b k/2) (aE a b k) j
lemma nH {U V:El ℝ} (hu:GB U) (hv:GB V)
 {a b:ℝ} (ha:0 < a) (h:lX a b) :lb U V a b:=by
 intro k j
 have Es:0≤aE a b k:=by
  unfold aE
  positivity
 rw[k5 hu hv,k5 hu hv,dA,dA,
  Real.coe_toNNReal _ Es]
 exact h k j
end CountReduction
section Blocks
open scoped Classical
def di {k:ℕ} :aI k→Prop
 | none=>True
 | some ⟨_,S⟩=>S=∅ ∨S=Gy
def bZ {k n m:ℕ} (w:aI k) (r:Fin (aj w)→Fin n)
 (c:Fin (aj w)→Fin m) :Prop:=
 Gw r∧Gw c
def fI {k:ℕ} (a b z:ℝ) :aI k→ℝ
 | none=> -(aE a b k/2)
 | some ⟨i,S⟩=>b^(i.val+1)/(2*((i.val:ℝ)+1))*c9 z S
def oV {k:ℕ} (a b z:ℝ) (w:aI k) :=
 if di w then Gt a^(bg w/2)*fI a b z w else 0
def b5 {k j:ℕ} (w:Fin j→aI k) (r s:Setoid (ax w)) :ℝ:=
 let R:=λ(t:Fin j) (i:Fin (aj (w t)))=>dC r ⟨t,i⟩
 let C:=λ(t:Fin j) (i:Fin (aj (w t)))=>dC s ⟨t,i⟩
 if ∀t,bZ (w t) (R t) (C t) then
  ∏u,∏v,aB (∑t,aU (w t) (R t) (C t) u v)
   (∑t,aH (w t) (R t) (C t) u v)
 else 0
def mD {k j:ℕ} (w:Fin j→aI k) :ℝ:=
 ∑r:Setoid (ax w),∑s:Setoid (ax w),
  if aS w=2*(aA r+aA s)∧cb w r s then b5 w r s else 0
lemma iI {k:ℕ} {w:aI k} {R C:Fin (aj w)→Prop} (h:iA w R C) :
 di w∧(∀i,R i↔C i)∧
 2*(bg w/2)=bg w:=by
 cases w with
 | none=>exact⟨trivial,λ i=>Fin.elim0 i,by simp[bg]⟩
 | some z=>
  obtain⟨i,S⟩:=z
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  ·refine⟨Or.inl rfl,λ j=>iff_of_false (h j).1 (h j).2,?_⟩
   simp[bg]
  ·refine⟨Or.inr rfl,λ j=>iff_of_true (h j).1 (h j).2,?_⟩
   simp only[bg,Finset.card_univ,c6,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
   omega
lemma sO {k j:ℕ} {w:Fin j→aI k} {r s:Setoid (ax w)}
 (hr:cb w r s) (hd:aS w=2*(aA r+aA s)) :
 (∑t,bg (w t)/2)=2*aA s:=by
 let R:=λ t=>λ i:Fin (aj (w t))=>aK r ⟨t,i⟩
 let C:=λ t=>λ i:Fin (aj (w t))=>aK s ⟨t,i⟩
 have hn (t) :i8 (w t) (R t) (C t) :=by
  have hp:iA (w t) (R t) (C t) :=hr.2.2 t
  suffices ∀(u:aI k) (P Q:Fin (aj u)→Prop),iA u P Q→i8 u P Q from
   this _ _ _ hp
  rintro (_|⟨i,S⟩) P Q h
  ·trivial
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  ·exact λ e _=>⟨(h _).1,(h _).2⟩
  ·exact λ e he=>(he (Finset.mem_univ e)).elim
 have he:(∑x:ax w,(1+bT (aK r x)))+(∑x:ax w,(1+bT (aK s x)))≤
  aS w:=by
  rw[←Finset.sum_add_distrib,Fintype.sum_sigma]
  exact G0 λ t _=>fc _ _ _ (hn t)
 have zK:aK r=aK s:=by
  funext x
  obtain⟨t,i⟩:=x
  exact propext ((iI (hr.2.2 t)).2.1 i)
 have af:=e7 r
 have ag:=e7 s
 rw[zK] at af he
 have hh:2*(∑t,bg (w t)/2)=aS w:=by
  rw[Finset.mul_sum]
  exact GJ rfl λ t _=>(iI (hr.2.2 t)).2.2
 omega
lemma qd {k n m:ℕ} (a b z:ℝ) (w:aI k)
 (r:Fin (aj w)→Fin n) (c:Fin (aj w)→Fin m) :
 eU a b z w r c=if bZ w r c then fI a b z w else 0:=by
 cases w with
 | none=>
  have h:bZ (none:aI k) r c:=by
   constructor <;> intro i <;> exact Fin.elim0 i
  rw[if_pos h]
  rfl
 | some p=>
  obtain⟨i,S⟩:=p
  rw[eU,fI,bZ]
  split_ifs <;> first | rfl | tauto
lemma sS {k j:ℕ} (a b z:ℝ) (ha:0 < a) {w:Fin j→aI k}
 {r s:Setoid (ax w)} (hr:cb w r s) (hd:aS w=2*(aA r+aA s)) :
 a^aA s*jR a b z w r s=(∏t,oV a b z (w t))*b5 w r s:=by
 have hm:(∏t,oV a b z (w t))=a^aA s* ∏t,fI a b z (w t) :=by
  have hs (t) :di (w t) :=(iI (hr.2.2 t)).1
  simp only[oV,hs, ↓reduceIte,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
   sO hr hd,pow_mul,Real.sq_sqrt ha.le]
 rw[hm]
 unfold jR b5
 simp only[qd]
 split
 ·next h=>
  rw[mul_assoc]
  apply congrArg (λ p=>a^aA s*p)
  congr 1
  exact GX rfl λ i _=>if_pos (h i)
 ·next h=>
  obtain⟨i,hi⟩:=not_forall.mp h
  rw[Ib (Finset.mem_univ i) (if_neg hi),zero_mul,mul_zero,mul_zero]
lemma wv (a b z:ℝ) (ha:0 < a) (k j:ℕ) :
 dE a b z k j=∑w:Fin j→aI k,(∏t,oV a b z (w t))*mD w:=by
 unfold dE mD
 refine GJ rfl λ w _=> ?_
 rw[Finset.mul_sum]
 refine GJ rfl λ r _=> ?_
 rw[Finset.mul_sum]
 refine GJ rfl λ s _=> ?_
 by_cases h:aS w=2*(aA r+aA s)∧cb w r s
 ·rw[if_pos h,if_pos h,sS a b z ha h.2 h.1]
 ·rw[if_neg h,if_neg h,mul_zero]
end Blocks
section Multiplicity
open scoped Classical
def bO {k:ℕ} (i:Fin k) :ℝ≥0:=2*(i.val+1)
def jN {k:ℕ} (i:Fin k) :aI k→ℕ
 | none=>0
 | some ⟨j,S⟩=>bT (i=j∧S=∅)
def fx:Prop:=
 ∀(k j:ℕ) (w:Fin j→aI k),(∀t,di (w t))→
  mD w= ∏i:Fin k,aN 0 (bO i) (∑t,jN i (w t))
def ea (k:ℕ) :El (Fin k→ℝ) :=
 GG (λ i:Fin k=>Gq 0 (bO i))
def eB {k:ℕ} (a b z:ℝ) (w:aI k) (x:Fin k→ℝ) :=
 oV a b z w* ∏i,x i^jN i w
lemma mO (a b z:ℝ) {k j:ℕ} (w:Fin j→aI k) (x:Fin k→ℝ) :
 (∏t,eB a b z (w t) x)=(∏t,oV a b z (w t))* ∏i,x i^(∑t,jN i (w t)) :=by
 unfold eB
 rw[Finset.prod_mul_distrib,I7 (f:=λ t i=>x i^jN i (w t))]
 simp only[Finset.prod_pow_eq_pow_sum]
lemma qk {n:ℕ} (p:Fin n→ℕ) :
 qu (λ x=>∏i,x i^p i) (ea n) :=
 Integrable.fintype_prod (λ i=>
  Hv (X:=id) (μ:=Gq 0 (bO i))
   (by simp) (p i))
lemma kZ (h:fx) (a b z:ℝ) (ha:0 < a) (k j:ℕ) :
 dE a b z k j=∫x,(∑w:aI k,eB a b z w x)^j∂ea k:=by
 rw[wv _ _ _ ha]
 simp_rw [Fintype.sum_pow,mO]
 rw[integral_finsetSum _ (λ w _=>(qk (λ i=>∑t,jN i (w t))).const_mul _)]
 refine GJ rfl λ w _=> ?_
 rw[integral_const_mul]
 by_cases hs:∀t,di (w t)
 ·rw[h k j w hs]
  unfold ea
  rw[Hp (λ i (x:ℝ)=>x^(∑t,jN i (w t)))]
  simp only[dA]
 ·obtain⟨t,ht⟩:=not_forall.mp hs
  have he:(∏i,oV a b z (w i))=0:=
   Ib (Finset.mem_univ t) (by simp[oV,ht])
  rw[he,zero_mul,zero_mul]
def y5 (a b:ℝ) (i:ℕ) :=
 Gt a^(i+1)*(b^(i+1)/(2*((i:ℝ)+1)))
def qR (a b z:ℝ) (i:ℕ) :=
 a^(i+1)*(b^(i+1)/(2*((i:ℝ)+1))*(z^2)^(i+1))
lemma mH (a b z:ℝ) (ha:0 < a) {k:ℕ} (i:Fin k) (x:Fin k→ℝ) :
 (∑S:Finset (c6 i.val),eB a b z (some ⟨i,S⟩) x)=
  y5 a b i.val*x i+qR a b z i.val:=by
 have hn:(Gy:Finset (c6 i.val))≠ ∅ :=Ha.ne_empty
 rw[Finset.sum_eq_add_of_mem ∅ Gy (Finset.mem_univ _) (Finset.mem_univ _) hn.symm]
 ·have he:(∏j,x j^jN j (some ⟨i,∅⟩))=x i:=by
   rw[HI i (Finset.mem_univ _)]
   ·simp[jN,bT]
   ·intro j _ hj
    simp[jN,bT,hj]
  have h1:(∏j,x j^jN j (some ⟨i,Gy⟩))=1:=by simp[jN,bT,hn]
  unfold eB
  rw[he,h1,mul_one]
  apply congrArg₂ (· + ·)
  ·simp[oV,di,fI,c9,bg,y5]
  ·have hd:bg (some ⟨i,Gy⟩:aI k)/2=2*(i.val+1) :=by
    simp only[bg,Finset.card_univ,c6,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
   simp only[oV,hd,pow_mul,Real.sq_sqrt ha.le,di,or_true,↓reduceIte,
    fI,c9,hn,qR]
 ·intro S _ hs
  have he:¬di (some ⟨i,S⟩:aI k) :=not_or.mpr hs
  simp[eB,oV,he]
lemma qD (a b z:ℝ) (ha:0 < a) {k:ℕ} (x:Fin k→ℝ) :
 (∑w:aI k,eB a b z w x)=(∑i:Fin k,y5 a b i.val*x i)+
  ((∑i:Fin k,qR a b z i.val)-aE a b k/2) :=by
 have h0:eB a b z (none:aI k) x= -(aE a b k/2) :=by
  simp[eB,oV,di,bg,fI,jN]
 rw[Fintype.sum_option,h0,Fintype.sum_sigma]
 simp_rw [mH a b z ha,Finset.sum_add_distrib]
 ring
end Multiplicity
section IndependentOrders
lemma oO (k:ℕ) (v:Fin k→ℝ≥0) :
 qv (λ x:Fin k→ℝ=>∑i,x i)
  (GG λ i=>Gq 0 (v i)) (Gq 0 (∑i,v i)) :=by
 have hm:Measurable (λ x:Fin k→ℝ=>∑i,x i) :=by fun_prop
 have hp:=G8 (μ:=GG λ i=>Gq 0 (v i))
  hm.aemeasurable
 refine⟨hm,Measure.ext_of_charFun ?_⟩
 rw[charFun_map_sum_pi_eq_prod]
 funext t
 simp only[Finset.prod_apply,charFun_gaussianReal,Complex.ofReal_zero,mul_zero,zero_mul,
  zero_sub,←Complex.exp_sum,Finset.sum_neg_distrib,←Finset.sum_div,←Finset.sum_mul,
  NNReal.coe_sum,Complex.ofReal_sum]
lemma rl (a b:ℝ) (ha:0 < a) (k:ℕ) :
 (∑i:Fin k,(y5 a b i.val^2).toNNReal*bO i)=
  (aE a b k).toNNReal:=by
 have h0:0≤aE a b k:=by unfold aE;positivity
 apply NNReal.eq
 rw[Real.coe_toNNReal _ h0,NNReal.coe_sum]
 unfold aE
 rw[←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
 refine GJ rfl λ i _=> ?_
 rw[NNReal.coe_mul,Real.coe_toNNReal _ (sq_nonneg _)]
 simp only[bO,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_add,
  NNReal.coe_natCast,NNReal.coe_one,y5,mul_pow,div_pow]
 rw[←pow_mul,mul_comm (i.val+1) 2,pow_mul,Real.sq_sqrt ha.le,
  ←pow_mul,mul_comm (i.val+1) 2,pow_mul]
 field_simp
lemma vo (a b z:ℝ) (ha:0 < a) (k:ℕ) :
 qv (λ x=>∑w:aI k,eB a b z w x)
  (ea k) (Gq ((∑i:Fin k,qR a b z i.val)-aE a b k/2)
   (aE a b k).toNNReal) :=by
 let d (i:Fin k) :=(y5 a b i.val^2).toNNReal*bO i
 have h (i:Fin k) :qv (λ x:ℝ=>y5 a b i.val*x)
  (Gq 0 (bO i)) (Gq 0 (d i)) :=by
  refine⟨by fun_prop,?_⟩
  rw[Ig,mul_zero]
  congr 2
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
 have p:=(oO k d).comp (measurePreserving_pi _ _ h)
 have hd:(∑i,d i)=(aE a b k).toNNReal:=rl a b ha k
 rw[hd] at p
 let t:=(∑i:Fin k,qR a b z i.val)-aE a b k/2
 have hp:qv (λ x:ℝ=>x+t)
  (Gq 0 (aE a b k).toNNReal) (Gq t (aE a b k).toNNReal) :=
  ⟨by fun_prop,by rw[gaussianReal_map_add_const,zero_add]⟩
 simp_rw [qD a b z ha]
 exact hp.comp p
lemma lR (h:fx) (a b z:ℝ) (ha:0 < a) (k j:ℕ) :
 dE a b z k j=
  aN ((∑i:Fin k,qR a b z i.val)-aE a b k/2) (aE a b k) j:=by
 have hp:=vo a b z ha k
 have h0:0≤aE a b k:=by unfold aE;positivity
 have he:=integral_map (μ:=ea k) hp.measurable.aemeasurable
  (f:=λ x:ℝ=>x^j) (by fun_prop)
 rw[hp.map_eq,dA,Real.coe_toNNReal _ h0] at he
 rw[kZ h a b z ha k j]
 exact he.symm
lemma nV (h:fx) (a b:ℝ) (ha:0 < a) (hb:0 < b) :
 lX a b:=by
 intro k j
 rw[lR h _ _ _ ha,lR h _ _ _ ha]
 have xZ:(∑i:Fin k,qR a b 0 i.val)=0:=by simp[qR]
 have af:(∑i:Fin k,qR a b (Gt b) i.val)=aE a b k:=by
  unfold aE
  rw[←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  refine GJ rfl λ i _=> ?_
  unfold qR
  rw[Real.sq_sqrt hb.le,mul_pow,←pow_mul,mul_comm 2 (i.val+1),pow_mul]
  field_simp
 rw[xZ,af,zero_sub,neg_div,show aE a b k-aE a b k/2=aE a b k/2 by ring]
 exact⟨rfl,rfl⟩
end IndependentOrders
section Inactive
open scoped Classical
lemma db (D:Type) [Fintype D] :
 Gw (dC (⊥ :Setoid D)) :=by
 have h:=o3 (⊥ :Setoid D) (Function.Embedding.refl _)
 exact Setoid.ker_eq_bot_iff.mp h
lemma rn (D:Type) [Fintype D] :
 aA (⊥ :Setoid D)=GI D:=by
 have h:=Fintype.card_congr (Equiv.ofBijective _ ⟨db D,dz _⟩)
 rw[Fintype.card_fin] at h
 exact h.symm
lemma lJ (D:Type) [Fintype D] :eW (⊥ :Setoid D) :=by
 intro y
 apply Ix _ (by decide:1≤2)
 apply Finset.card_le_one.mpr
 intro x hx z hz
 exact db D ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm)
lemma nj {D:Type} [Fintype D] (x:D) :aK (⊥ :Setoid D) x:=
 λ _ h=>db D h
lemma ke {D:Type} [Fintype D] (r:Setoid D) (h:∀x,aK r x) :r= ⊥ :=by
 have he:Gw (dC r) :=λ x y hh=>h y x hh
 exact(o3 r (Function.Embedding.refl _)).symm.trans (Setoid.ker_eq_bot_iff.mpr he)
def eo {k:ℕ} :aI k→Prop
 | none=>True
 | some ⟨_,S⟩=>S=Gy
lemma l8 {k:ℕ} {w:aI k} (hs:di w)
 (hm:∀i,jN i w=0) :eo w:=by
 cases w with
 | none=>trivial
 | some x=>
  obtain⟨i,S⟩:=x
  rcases hs with h | h
  ·have hh:=hm i
   simp[jN,bT,h] at hh
  ·exact h
lemma fm {k:ℕ} {w:aI k} (h:eo w) (R C:Fin (aj w)→Prop) :
 iA w R C↔∀i,R i∧C i:=by
 cases w with
 | none=>exact⟨λ _ i=>Fin.elim0 i,λ _=>trivial⟩
 | some p=>
  obtain⟨i,S⟩:=p
  change S=Gy at h
  subst S
  have hn:(Gy:Finset (c6 i.val))≠ ∅ :=Ha.ne_empty
  exact⟨λ he=>he.elim (λ h=>(hn h.1).elim) And.right,λ hc=>Or.inr ⟨rfl,hc⟩⟩
lemma py {k:ℕ} {w:aI k} (h:eo w) :
 bg w=4*aj w:=by
 cases w with
 | none=>simp[aj,bg]
 | some p=>
  obtain⟨i,S⟩:=p
  change S=Gy at h
  subst S
  simp only[bg,aj,Finset.card_univ,c6,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
lemma fp {k n m:ℕ} {w:aI k} (h:eo w) (r:Fin (aj w)→Fin n)
 (c:Fin (aj w)→Fin m) (u:Fin n) (v:Fin m) :
 aU w r c u v=0∧aH w r c u v=0:=by
 cases w with
 | none=>exact⟨rfl,rfl⟩
 | some p=>
  obtain⟨i,S⟩:=p
  change S=Gy at h
  subst S
  have hn:(Gy:Finset (c6 i.val))≠ ∅ :=Ha.ne_empty
  simp[aU,aH,dM,aW,hn]
lemma oI {k j:ℕ} {w:Fin j→aI k} (h:∀t,eo (w t))
 (r s:Setoid (ax w)) :
 cb w r s↔r=⊥ ∧s=⊥ :=by
 constructor
 ·intro hr
  have he (t i) :aK r ⟨t,i⟩∧aK s ⟨t,i⟩:=
   (fm (h t) _ _).mp (hr.2.2 t) i
  exact⟨ke _ (λ x=>(he x.1 x.2).1),
   ke _ (λ x=>(he x.1 x.2).2)⟩
 ·rintro ⟨rfl,rfl⟩
  exact⟨lJ _,lJ _,λ t=>(fm (h t) _ _).mpr λ i=>
   ⟨nj _,nj _⟩⟩
lemma qH {k j:ℕ} {w:Fin j→aI k} (h:∀t,eo (w t)) :
 mD w=1:=by
 have hd:aS w=2*(aA (⊥ :Setoid (ax w))+aA (⊥ :Setoid (ax w))) :=by
  rw[rn]
  unfold ax aS
  simp only[Fintype.card_sigma,Fintype.card_fin,py (h _),←Finset.mul_sum]
  omega
 have ht:b5 w ⊥ ⊥ =1:=by
  let R:=λ t=>λ i:Fin (aj (w t))=>dC (⊥ :Setoid (ax w)) ⟨t,i⟩
  have hr (t) :Gw (R t) :=by
   intro i i' h'
   have e:(Sigma.mk t i:ax w)=Sigma.mk t i' :=db _ h'
   simpa using e
  have hf (t u v) :=(fp (h t) (R t) (R t) u v).1
  have hg (t u v) :=(fp (h t) (R t) (R t) u v).2
  dsimp only[R] at hf hg
  unfold b5
  rw[if_pos (show ∀t,bZ (w t) (R t) (R t) from λ t=>⟨hr t,hr t⟩)]
  simp[hf,hg,aB,aN]
 unfold mD
 simp_rw [oI h]
 rw[Finset.sum_eq_single_of_mem ⊥ (Finset.mem_univ _)]
 ·rw[Finset.sum_eq_single_of_mem ⊥ (Finset.mem_univ _)]
  ·simp[hd,ht]
  ·intro s _ hs
   simp[hs]
 ·intro r _ hr
  simp[hr]
end Inactive
section PairRecurrence
open scoped Classical
def fh {k:ℕ} :aI k→aI k
 | none=>none
 | some ⟨i,_⟩=>some ⟨i,Gy⟩
def aM {k j:ℕ} (w:Fin j→aI k) (t s:Fin j) (u:Fin j) :aI k:=
 if u=t∨u=s then fh (w u) else w u
def aF {k j:ℕ} (i:Fin k) (w:Fin j→aI k) :Finset (Fin j) :=
 Gy.filter (λ t=>w t=some ⟨i,∅⟩)
def cF {k j:ℕ} (w:Fin j→aI k) :ℝ:=
 ∏i:Fin k,aN 0 (bO i) (aF i w).card
lemma bI {k j:ℕ} {i:Fin k} {w:Fin j→aI k} {t:Fin j} :
 t∈aF i w↔w t=some ⟨i,∅⟩:=by simp[aF]
lemma ou {k j:ℕ} (i:Fin k) (w:Fin j→aI k) :
 (∑t,jN i (w t))=(aF i w).card:=by
 have yE (s:Finset (Fin j)) :s.card=∑_t∈s,(1:ℕ) :=by simp
 rw[yE,aF,Finset.sum_filter]
 refine GJ rfl λ t _=> ?_
 cases w t with
 | none=>simp[jN]
 | some p=>
  obtain⟨l,S⟩:=p
  by_cases h:i=l
  ·subst l
   simp[jN,bT]
  ·simp[jN,bT,h,Ne.symm h]
lemma iE {k:ℕ} (w:aI k) (i:Fin k) :
 di (fh w)∧fh w≠some ⟨i,∅⟩:=by
 cases w with
 | none=>exact⟨trivial,by simp[fh]⟩
 | some p=>
  obtain⟨l,S⟩:=p
  refine⟨Or.inr rfl,?_⟩
  by_cases h:i=l
  ·subst l
   simp[fh,Ha.ne_empty]
  ·simp[fh,Ne.symm h]
lemma pk {k j:ℕ} {w:Fin j→aI k} (h:∀t,di (w t))
 (i:Fin k) (t s u:Fin j) :di (aM w t s u) :=by
 unfold aM
 split
 ·exact(iE (w u) i).1
 ·exact h u
lemma ie {k j:ℕ} (w:Fin j→aI k) (t s:Fin j) (i:Fin k) :
 aF i (aM w t s)=((aF i w).erase t).erase s:=by
 ext u
 by_cases h:u=t∨u=s
 ·rw[bI,aM,if_pos h]
  have hx:=(iE (w u) i).2
  rw[iff_false_left hx]
  rcases h with h|h <;> simp[h]
 ·rw[bI,aM,if_neg h]
  simp[bI,(not_or.mp h).1,(not_or.mp h).2]
lemma lS {k j:ℕ} {w:Fin j→aI k} {t:Fin j} {i l:Fin k}
 (ht:t∈aF i w) (hl:t∈aF l w) :i=l:=by
 have hh:=(bI.mp ht).symm.trans (bI.mp hl)
 exact congrArg GH (Option.some.inj hh)
lemma ux {k j:ℕ} {w:Fin j→aI k} {t s:Fin j} {i l:Fin k}
 (ht:t∈aF i w) (hs:s∈aF i w) (hl:l≠i) :
 aF l (aM w t s)=aF l w:=by
 have oP:t ∉ aF l w:=λ he=>hl (lS he ht)
 have B4:s ∉ aF l w:=λ he=>hl (lS he hs)
 rw[ie,Finset.erase_eq_of_notMem oP,Finset.erase_eq_of_notMem B4]
def ll {k j:ℕ} (w:Fin j→aI k) :=
 ∑i:Fin k,(aF i w).card
lemma A3 {k j:ℕ} {w:Fin j→aI k} {t:Fin j} {i:Fin k}
 (ht:t∈aF i w) (s:Fin j) :
 ll (aM w t s) < ll w:=by
 unfold ll
 simp_rw [ie]
 apply Finset.sum_lt_sum
 ·exact λ _ _=>HV
   ((Hl _ _).trans (Hl _ _))
 ·exact⟨i,Finset.mem_univ _,IZ (HV
   (Hl _ _)) (Finset.card_erase_lt_of_mem ht)⟩
lemma uu (v:ℝ) (c:ℕ) :
 aN 0 v (c+1)=(c:ℝ)*v*aN 0 v (c-1) :=by
 cases c <;> simp[aN]
lemma su {k j:ℕ} (w:Fin j→aI k) (i:Fin k) (t:Fin j)
 (ht:t∈aF i w) :
 cF w=∑s∈(aF i w).erase t,
  (bO i:ℝ)*cF (aM w t s) :=by
 let d:=(aF i w).erase t
 let f (l:Fin k) :=aN 0 (bO l) (aF l w).card
 let R:= ∏l∈Gy.erase i,f l
 let C:=aN 0 (bO i) (d.card-1)*R
 have eq (s:Fin j) (hs:s∈d) :cF (aM w t s)=C:=by
  unfold cF
  rw[←HG _ _ (Finset.mem_univ i),ie w t s i,
   Finset.card_erase_of_mem hs]
  apply congrArg (λ x=>aN 0 (bO i) (d.card-1)*x)
  refine GX rfl λ l hl=> ?_
  rw[ux ht (GO.mp hs).2 (GO.mp hl).1]
 have hh:(aF i w).card=d.card+1:=(Finset.card_erase_add_one ht).symm
 have he:cF w=aN 0 (bO i) (aF i w).card*R:=
  (HG Gy f (Finset.mem_univ i)).symm
 calc
  _=d.card*((bO i:ℝ)*C) :=by
   rw[he,hh,uu]
   unfold C
   ring
  _=∑_s∈d,(bO i:ℝ)*C:=by rw[Finset.sum_const,nsmul_eq_mul]
  _= _:=GJ rfl λ s hs=>congrArg ((bO i:ℝ)* ·) (eq s hs).symm
def wz:Prop:=
 ∀(k j:ℕ) (w:Fin j→aI k),(∀t,di (w t))→
  ∀(i:Fin k) (t:Fin j),t∈aF i w→
   mD w=∑s∈(aF i w).erase t,(bO i:ℝ)*mD (aM w t s)
lemma pz {k j:ℕ} (w:Fin j→aI k) (hw:∀t,di (w t))
 (h:∀i,∀t,t ∉ aF i w) :mD w=cF w:=by
 have he (i) :aF i w= ∅ :=IG (h i)
 have hp (t) :eo (w t) :=by
  apply l8 (hw t)
  intro i
  have ht:(∑t,jN i (w t))=0:=by rw[ou,he,Finset.card_empty]
  exact(Finset.sum_eq_zero_iff_of_nonneg (λ _ _=>Nat.zero_le _)).mp ht t (Finset.mem_univ _)
 simp[qH hp,cF,he,aN]
lemma oJ (h:wz) :fx:=by
 intro k j w hw
 simp_rw [ou]
 change mD w=cF w
 suffices ∀(n:ℕ) (w:Fin j→aI k),ll w=n→(∀t,di (w t))→
  mD w=cF w from this _ w rfl hw
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih=>
  intro v hn hv
  by_cases Cy:∃i t,t∈aF i v
  ·obtain⟨i,t,ht⟩:=Cy
   rw[h k j v hv i t ht,su v i t ht]
   refine GJ rfl λ s _=> ?_
   rw[ih _ ((A3 ht s).trans_eq hn) _ rfl (pk hv i t s)]
  ·push Not at Cy
   exact pz v hv Cy
end PairRecurrence
section ForcedPartner
open scoped Classical
def mS {k:ℕ} :(w:aI k)→Fin (aj w)→Fin (aj w)
 | none,x=>x
 | some ⟨i,_⟩,x=>(λ z:Fin (i.val+1)=>z+1) x
lemma se {k n m:ℕ} {w:aI k} {i:Fin k} (hw:w=some ⟨i,∅⟩)
 (r:Fin (aj w)→Fin n) (c:Fin (aj w)→Fin m)
 (hr:Gw r) (hc:Gw c)
 (x y:Fin (aj w)) (h:y=x∨y=mS w x) :
 aB (aU w r c (r y) (c x)) (aH w r c (r y) (c x))=0:=by
 subst w
 change Fin (i.val+1)→Fin n at r
 change Fin (i.val+1)→Fin m at c
 change Fin (i.val+1) at x y
 by_cases hi:i.val=0
 ·have hx:x=0:=Fin.ext (by omega)
  have hy:y=0:=Fin.ext (by omega)
  norm_num [aU,aH,dM,aW,hi,hx,hy,bT,aB,aN]
 have hm:∃e:c6 i.val,e9 e=y∧e.1=x:=by
  rcases h with h|h <;> subst y
  ·exact⟨⟨x,true⟩,rfl,rfl⟩
  ·exact⟨⟨x,false⟩,rfl,rfl⟩
 obtain⟨e,ey,ex⟩:=hm
 have hh:ia (r∘e9) (λ h:c6 i.val=>c h.1) (r y) (c x)=1:=by
  unfold ia
  rw[Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  ·simp[ey,ex,bT]
  intro l _ hl
  unfold bT
  apply if_neg
  intro he
  apply hl
  exact os (S:= ∅) (by simp) (by simp) ((hr he.1).trans ey.symm)
   ((hc he.2).trans ex.symm) (λ hz=>hi hz.1)
 simp[aU,aH,dM,aW,hi,hh,aB,aN]
lemma ma {k n m:ℕ} (w:aI k) (r:Fin (aj w)→Fin n)
 (c:Fin (aj w)→Fin m) (u:Fin n) (v:Fin m)
 (h:¬((∃x,r x=u)∧(∃y,c y=v))) :
 aU w r c u v=0∧aH w r c u v=0:=by
 cases w with
 | none=>exact⟨rfl,rfl⟩
 | some p=>
  obtain⟨i,S⟩:=p
  change Fin (i.val+1)→Fin n at r
  change Fin (i.val+1)→Fin m at c
  constructor
  ·change dM S r c u v=0
   unfold dM
   split
   ·apply Finset.sum_eq_zero
    intro e _
    apply if_neg
    exact λ p=>h ⟨⟨e9 e,p.1⟩,⟨e.1,p.2⟩⟩
   ·rfl
  ·change aW S r c u v=0
   unfold aW
   split
   ·apply if_neg
    exact λ p=>h ⟨⟨(0:Fin (i.val+1)),p.1⟩,⟨(0:Fin (i.val+1)),p.2⟩⟩
   ·rfl
variable {k j:ℕ} {w:Fin j→aI k}
def ak (r:Setoid (ax w)) (t:Fin j) (x:Fin (aj (w t))) :=
 dC r ⟨t,x⟩
def cR (r:Setoid (ax w)) (t l:Fin j) (x:Fin (aj (w t))) :Prop:=
 ∃y,ak r l y=ak r t x
lemma jM {r s:Setoid (ax w)} (hn:b5 w r s≠0)
 {i:Fin k} {t:Fin j} (ht:t∈aF i w) (x y:Fin (aj (w t)))
 (he:y=x∨y=mS (w t) x) :
 ∃l≠t,cR r t l y∧cR s t l x:=by
 let u:=ak r t y
 let v:=ak s t x
 let E:=λ l=>aU (w l) (ak r l) (ak s l) u v
 let D:=λ l=>aH (w l) (ak r l) (ak s l) u v
 by_contra! h
 have kQ (l:Fin j) (hl:l≠t) :E l=0∧D l=0:=
  ma _ _ _ _ _ (λ p=>h l hl p.1 p.2)
 dsimp only[b5] at hn
 split at hn
 ·next hd=>
  apply hn
  apply Ib (Finset.mem_univ u)
  apply Ib (Finset.mem_univ v)
  change aB (∑l,E l) (∑l,D l)=0
  rw[Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (λ l _ hl=>(kQ l hl).1),
   Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (λ l _ hl=>(kQ l hl).2)]
  exact se (bI.mp ht) _ _ (hd t).1 (hd t).2 x y he
 ·exact hn rfl
lemma eD {r:Setoid (ax w)} (hr:eW r)
 {t l p:Fin j} (hl:l≠t) (hp:p≠t) {x:Fin (aj (w t))}
 (af:cR r t l x) (ag:cR r t p x) :l=p:=by
 obtain⟨y,hy⟩:=af
 obtain⟨z,hz⟩:=ag
 let a:ax w:=⟨t,x⟩
 let b:ax w:=⟨l,y⟩
 let c:ax w:=⟨p,z⟩
 have he:({c,b,a} :Finset (ax w)) ⊆ Gy.filter
  (λ u=>dC r u=dC r a) :=by
  intro u hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simp only[Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  ·exact hz
  ·exact hy
  ·exact rfl
 by_contra h
 have FA:b≠a:=λ he=>hl (congrArg GH he)
 have Fs:c≠a:=λ he=>hp (congrArg GH he)
 have yH:c≠b:=λ he=>h (congrArg GH he.symm)
 have hh:=(HV he).trans (hr _)
 simp[yH,Fs,FA] at hh
lemma uW {u:aI k} {i:Fin k} (hu:u=some ⟨i,∅⟩)
 (P:Fin (aj u)→Prop) (h:∀x,P x↔P (mS u x))
 {x:Fin (aj u)} (hx:P x) :∀y,P y:=by
 subst u
 intro y
 exact(fF (i:=i.val) P h y).mpr ((fF (i:=i.val) P h x).mp hx)
lemma o7 {r s:Setoid (ax w)} (hr:cb w r s) (hn:b5 w r s≠0)
 {i:Fin k} {t l:Fin j} (ht:t∈aF i w) (hl:l≠t)
 {a:Fin (aj (w t))} (ha:cR r t l a) :
 ∀x,cR r t l x∧cR s t l x:=by
 have he (x) :cR r t l x↔cR s t l x:=by
  obtain⟨p,hp,af,ag⟩:=jM hn ht x x (Or.inl rfl)
  exact⟨λ hx=>(eD hr.1 hp hl af hx) ▸ ag,
   λ hx=>(eD hr.2.1 hp hl ag hx) ▸ af⟩
 have hf (x) :cR r t l x↔cR r t l (mS (w t) x) :=by
  obtain⟨p,hp,af,ag⟩:=jM hn ht x _ (Or.inr rfl)
  rw[he x]
  exact⟨λ hx=>(eD hr.2.1 hp hl ag hx) ▸ af,
   λ hx=>(eD hr.1 hp hl af hx) ▸ ag⟩
 have hh:=uW (bI.mp ht) (cR r t l) hf ha
 exact λ x=>⟨hh x,(he x).mp (hh x)⟩
lemma pc {r s:Setoid (ax w)} (hn:b5 w r s≠0) (t:Fin j) :
 bZ (w t) (ak r t) (ak s t) :=by
 dsimp only[b5] at hn
 split at hn
 ·next h=>exact h t
 ·exact(hn rfl).elim
lemma qV {r s:Setoid (ax w)} (hr:cb w r s) (hn:b5 w r s≠0)
 {i:Fin k} {t l:Fin j} (ht:t∈aF i w) (hl:l≠t)
 {a:Fin (aj (w t))} (ha:cR r t l a) :
 aj (w t)≤aj (w l) :=by
 have hh (x) :=(o7 hr hn ht hl ha x).1
 unfold cR at hh
 choose f hf using hh
 have EX:Gw f:=by
  intro x y he
  apply (pc hn t).1
  rw[←hf x,←hf y,he]
 simpa using Fintype.card_le_of_injective f EX
lemma qm {r s:Setoid (ax w)} (hr:cb w r s)
 {t l:Fin j} (hl:l≠t) {a:Fin (aj (w t))} (ha:cR r t l a) :
 ∃i,l∈aF i w:=by
 by_contra! h
 have hp:eo (w l) :=by
  have he:∀i,w l≠some ⟨i,∅⟩:=λ i e=>h i (bI.mpr e)
  have hs:=(iI (hr.2.2 l)).1
  revert he hs
  cases w l with
  | none=>exact λ _ _=>trivial
  | some p=>
   obtain⟨i,S⟩:=p
   intro he hs
   exact Or.resolve_left hs (λ e=>he i (by rw[e]))
 obtain⟨b,hb⟩:=ha
 have hh:aK r ⟨l,b⟩:=((fm hp _ _).mp (hr.2.2 l) b).1
 exact hl (congrArg GH (hh ⟨t,a⟩ hb.symm).symm)
lemma tf {r s:Setoid (ax w)} (hr:cb w r s) (hn:b5 w r s≠0)
 {i:Fin k} {t l:Fin j} (ht:t∈aF i w) (hl:l≠t)
 {a:Fin (aj (w t))} (ha:cR r t l a) :
 l∈aF i w:=by
 obtain⟨p,hp⟩:=qm hr hl ha
 have hf:=qV hr hn ht hl ha
 obtain⟨b,hb⟩:=ha
 have mE:cR r l t b:=⟨a,hb.symm⟩
 have he:=le_antisymm hf (qV hr hn hp hl.symm mE)
 rw[bI.mp ht,bI.mp hp,aj,aj] at he
 have e:i=p:=Fin.ext (Nat.succ.inj he)
 exact e.symm ▸ hp
lemma pW {r s:Setoid (ax w)} (hr:cb w r s) (hn:b5 w r s≠0)
 {i:Fin k} {t:Fin j} (ht:t∈aF i w) :
 ∃! l,l∈(aF i w).erase t∧∀x,cR r t l x∧cR s t l x:=by
 have hl:0 < aj (w t) :=by rw[bI.mp ht,aj];omega
 let x:Fin (aj (w t)) :=⟨0,hl⟩
 obtain⟨l,zf,ha,_⟩:=jM hn ht x x (Or.inl rfl)
 refine⟨l,⟨GO.mpr ⟨zf,tf hr hn ht zf ha⟩,
  o7 hr hn ht zf ha⟩,?_⟩
 exact λ p hp=>eD hr.1 (GO.mp hp.1).1 zf (hp.2 x).1 ha
end ForcedPartner
section FixedPartner
open scoped Classical
def bm {k j:ℕ} (w:Fin j→aI k) (t l:Fin j)
 (r s:Setoid (ax w)) :ℝ:=
 if (aS w=2*(aA r+aA s)∧cb w r s)∧
  (∀x,cR r t l x∧cR s t l x) then b5 w r s else 0
def gI {k j:ℕ} (w:Fin j→aI k) (t l:Fin j) :ℝ:=
 ∑r:Setoid (ax w),∑s:Setoid (ax w),bm w t l r s
lemma qK {k j:ℕ} {w:Fin j→aI k} {i:Fin k} {t:Fin j}
 (ht:t∈aF i w) :
 mD w=∑l∈(aF i w).erase t,gI w t l:=by
 unfold mD gI
 conv_rhs=>rw[IT]
 refine GJ rfl λ r _=> ?_
 conv_rhs=>rw[IT]
 refine GJ rfl λ s _=> ?_
 by_cases h:aS w=2*(aA r+aA s)∧cb w r s
 ·rw[if_pos h]
  by_cases hn:b5 w r s=0
  ·simp[bm,hn]
  obtain⟨l,⟨hl,yq⟩,hu⟩:=pW h.2 hn ht
  rw[Finset.sum_eq_single_of_mem l hl]
  ·unfold bm
   rw[if_pos ⟨h,yq⟩]
  intro p hp ze
  unfold bm
  exact if_neg λ he=>ze (hu p ⟨hp,he.2⟩)
 ·simp[bm,h]
def oA:Prop:=
 ∀(k j:ℕ) (w:Fin j→aI k),(∀t,di (w t))→∀(i:Fin k) (t l:Fin j),
  t∈aF i w→l∈(aF i w).erase t→
   gI w t l=(bO i:ℝ)*mD (aM w t l)
lemma nB (hf:oA) :fx:=by
 apply oJ
 intro k j w hw i t ht
 rw[qK ht]
 exact GJ rfl λ l hl=>hf k j w hw i t l ht hl
lemma bq {D:Type} [Fintype D] (r:Setoid D) (x y:D) :
 dC r x=dC r y↔r.r x y:=
 (Fintype.equivFin (Quotient r)).injective.eq_iff.trans Quotient.eq
lemma cq {D:Type} [Fintype D] (r:Setoid D) (x:D) :
 aK r x↔∀y,r.r y x→y=x:=by
 unfold aK
 simp_rw [bq]
lemma eN {D:Type} [Fintype D] (r:Setoid D) :
 eW r↔∀a:D,(Gy.filter (λ x=>r.r x a)).card≤2:=by
 constructor
 ·intro h a
  have j9:(Gy.filter (λ x=>r.r x a))=
   (Gy.filter (λ x=>dC r x=dC r a)) :=by
   ext x;simp[bq]
  rw[j9];exact h (dC r a)
 ·intro h y
  obtain⟨a,rfl⟩:=dz r y
  have j9:(Gy.filter (λ x=>dC r x=dC r a))=
   (Gy.filter (λ x=>r.r x a)) :=by
   ext x;simp[bq]
  rw[j9];exact h a
lemma ek {D:Type} [Fintype D] {r:Setoid D} (hr:eW r)
 {a b c:D} (kr:r.r a b) (xQ:r.r a c) (Fz:b≠c) (rR:a≠b) (CV:a≠c) :
 False:=by
 have cQ:({a,b,c} :Finset D) ⊆ Gy.filter (λ x=>r.r x a) :=by
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simp only[Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  ·exact r.refl _
  ·exact r.symm kr
  ·exact r.symm xQ
 have hc:=(HV cQ).trans ((eN r).mp hr a)
 simp[rR,CV,Fz] at hc
lemma pd {k n m n' m' :ℕ} (w:aI k)
 (r:Fin (aj w)→Fin n) (c:Fin (aj w)→Fin m) (u:Fin n) (v:Fin m)
 (r' :Fin (aj w)→Fin n') (c' :Fin (aj w)→Fin m') (u' :Fin n') (v' :Fin m')
 (hr:∀x,r x=u↔r' x=u') (hc:∀y,c y=v↔c' y=v') :
 aU w r c u v=aU w r' c' u' v'∧
 aH w r c u v=aH w r' c' u' v' :=by
 cases w with
 | none=>exact⟨rfl,rfl⟩
 | some p=>
  obtain⟨i,S⟩:=p
  change Fin (i.val+1)→Fin n at r
  change Fin (i.val+1)→Fin m at c
  change Fin (i.val+1)→Fin n' at r'
  change Fin (i.val+1)→Fin m' at c'
  constructor
  ·change dM S r c u v=dM S r' c' u' v'
   unfold dM ia
   split_ifs
   ·refine GJ rfl λ e _=> ?_
    exact congrArg bT (propext (and_congr (hr (e9 e)) (hc e.1)))
   ·rfl
  ·change aW S r c u v=aW S r' c' u' v'
   unfold aW
   split_ifs
   ·exact congrArg bT (propext (and_congr (hr (0:Fin (i.val+1))) (hc (0:Fin (i.val+1)))))
   ·rfl
lemma mF {k n m n' m' :ℕ} {w₁ w₂:aI k} (hw:w₁=w₂)
 (je:Fin (aj w₁)→Fin n) (c₁:Fin (aj w₁)→Fin m) (u₁:Fin n) (qB:Fin m)
 (jd:Fin (aj w₂)→Fin n') (c₂:Fin (aj w₂)→Fin m') (u₂:Fin n') (qA:Fin m')
 (uQ:aj w₁=aj w₂)
 (hr:∀x,je x=u₁↔jd (finCongr uQ x)=u₂)
 (hc:∀y,c₁ y=qB↔c₂ (finCongr uQ y)=qA) :
 aU w₁ je c₁ u₁ qB=aU w₂ jd c₂ u₂ qA∧
 aH w₁ je c₁ u₁ qB=aH w₂ jd c₂ u₂ qA:=by
 subst hw
 exact pd w₁ je c₁ u₁ qB jd c₂ u₂ qA hr hc
lemma ry {k:ℕ} {w₁ w₂:aI k} (hw:w₁=w₂)
 (tT C₁:Fin (aj w₁)→Prop) (y6 li:Fin (aj w₂)→Prop)
 (uQ:aj w₁=aj w₂)
 (hR:∀x,tT x↔y6 (finCongr uQ x))
 (hC:∀y,C₁ y↔li (finCongr uQ y)) :
 iA w₁ tT C₁↔iA w₂ y6 li:=by
 subst hw
 have eR:tT=y6:=funext λ x=>propext (hR x)
 have eC:C₁=li:=funext λ y=>propext (hC y)
 rw[eR,eC]
lemma pA {k:ℕ} (u:aI k) :aj (fh u)=aj u:=by
 cases u <;> rfl
lemma fl {k:ℕ} (u:aI k) :eo (fh u) :=by
 cases u with
 | none=>trivial
 | some _=>rfl
lemma a6 {k j:ℕ} (w:Fin j→aI k) (t l u:Fin j) :
 aj (aM w t l u)=aj (w u) :=by
 unfold aM
 split
 ·exact pA _
 ·rfl
def dJ {k j:ℕ} (w:Fin j→aI k) (t l:Fin j) :
 ax (aM w t l) ≃ ax w:=
 Equiv.sigmaCongrRight λ u=>finCongr (a6 w t l u)
def aX {A B:Type} (e:A ≃ B) (r:Setoid B) :Setoid A where
 r x y:=r.r (e x) (e y)
 iseqv:=⟨λ x=>r.refl (e x),λ h=>r.symm h,λ af ag=>r.trans af ag⟩
def ob {A B:Type} (e:A ≃ B) :Setoid B ≃ Setoid A where
 toFun:=aX e
 invFun:=aX e.symm
 left_inv r:=by ext x y;change r.r (e (e.symm x)) (e (e.symm y))↔r.r x y;simp
 right_inv r:=by ext x y;change r.r (e.symm (e x)) (e.symm (e y))↔r.r x y;simp
def kE {A B:Type} (e:A ≃ B) (r:Setoid B) :
 Quotient (aX e r) ≃ Quotient r where
 toFun:= Quotient.lift (λ a=>Quotient.mk r (e a)) (λ _ _ h=>Quotient.sound h)
 invFun:= Quotient.lift (λ b=>Quotient.mk (aX e r) (e.symm b))
  (λ _ _ h=>Quotient.sound (by change r.r (e (e.symm _)) (e (e.symm _));simpa using h))
 left_inv q:= Quotient.inductionOn q λ a=>by simp
 right_inv q:= Quotient.inductionOn q λ b=>by simp
def fQ {A B:Type} [Fintype A] [Fintype B]
 (e:A ≃ B) (r:Setoid B) :
 Fin (aA (aX e r)) ≃ Fin (aA r) :=
 (Fintype.equivFin _).symm.trans ((kE e r).trans (Fintype.equivFin _))
lemma gy {A B:Type} [Fintype A] [Fintype B]
 (e:A ≃ B) (r:Setoid B) (a:A) :
 fQ e r (dC (aX e r) a)=dC r (e a) :=by
 change (Fintype.equivFin (Quotient r))
  (kE e r ((Fintype.equivFin (Quotient (aX e r))).symm
   ((Fintype.equivFin (Quotient (aX e r))) (Quotient.mk (aX e r) a))))=
  (Fintype.equivFin (Quotient r)) (Quotient.mk r (e a))
 rw[Equiv.symm_apply_apply]
 rfl
lemma kC {A B:Type} [Fintype A] [Fintype B] (e:A ≃ B) (r:Setoid B) :
 aA (aX e r)=aA r:=by
 have h:=Fintype.card_congr (fQ e r)
 simpa using h
lemma k6 {A B:Type} [Fintype A] [Fintype B]
 (e:A ≃ B) (r:Setoid B) (a:A) :
 aK (aX e r) a↔aK r (e a) :=by
 rw[cq,cq]
 constructor
 ·intro h b hb
  have h' :=h (e.symm b) (by change r.r (e (e.symm b)) (e a);simpa using hb)
  simpa using congrArg e h'
 ·intro h y hy
  exact e.injective (h (e y) hy)
lemma jX {A B:Type} [Fintype A] [Fintype B]
 (e:A ≃ B) (r:Setoid B) :
 eW (aX e r)↔eW r:=by
 rw[eN,eN]
 have uc (a:A) :
  (Gy.filter (λ x=>(aX e r).r x a)).card=
  (Gy.filter (λ y=>r.r y (e a))).card:=by
  refine Finset.card_bij (λ x _=>e x) ?_ ?_ ?_
  ·intro x hx
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  ·intro x₁ _ gd _ h
   exact e.injective h
  ·intro y hy
   refine⟨e.symm y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply y⟩
   change r.r (e (e.symm y)) (e a)
   simpa using(Finset.mem_filter.mp hy).2
 constructor
 ·intro h b
  have:=h (e.symm b)
  rw[uc (e.symm b),e.apply_symm_apply] at this
  exact this
 ·intro h a
  rw[uc a]
  exact h (e a)
def cm {k j:ℕ} (w:Fin j→aI k) (t l:Fin j)
 (au s₀:Setoid (ax w)) :Prop:=
 aS (aM w t l)=2*(aA au+aA s₀)∧
 eW au∧eW s₀∧
 (∀x,aK au ⟨t,x⟩∧aK s₀ ⟨t,x⟩)∧
 (∀y,aK au ⟨l,y⟩∧aK s₀ ⟨l,y⟩)∧
 (∀u,u≠t→u≠l→iA (w u) (λ x=>aK au ⟨u,x⟩) (λ x=>aK s₀ ⟨u,x⟩))
def bR {k j:ℕ} (w:Fin j→aI k) (t l:Fin j)
 (au s₀:Setoid (ax w)) :ℝ:=
 if ∀u,u≠t→u≠l→bZ (w u) (ak au u) (ak s₀ u) then
  ∏u:Fin (aA au),∏v:Fin (aA s₀),
   aB
    (∑m∈(Gy.erase t).erase l,aU (w m) (ak au m) (ak s₀ m) u v)
    (∑m∈(Gy.erase t).erase l,aH (w m) (ak au m) (ak s₀ m) u v)
 else 0
lemma kn {k j:ℕ} (w:Fin j→aI k) (t l:Fin j)
 (au s₀:Setoid (ax w)) :
 cb (aM w t l) (aX (dJ w t l) au) (aX (dJ w t l) s₀)↔
  eW au∧eW s₀∧
  (∀x,aK au ⟨t,x⟩∧aK s₀ ⟨t,x⟩)∧
  (∀y,aK au ⟨l,y⟩∧aK s₀ ⟨l,y⟩)∧
  (∀u,u≠t→u≠l→iA (w u) (λ x=>aK au ⟨u,x⟩) (λ x=>aK s₀ ⟨u,x⟩)) :=by
 let e:=dJ w t l
 unfold cb
 rw[jX e au,jX e s₀]
 have zk (u:Fin j) (x:Fin (aj (aM w t l u))) :
  (aK (aX e au) ⟨u,x⟩↔aK au ⟨u,finCongr (a6 w t l u) x⟩)∧
  (aK (aX e s₀) ⟨u,x⟩↔aK s₀ ⟨u,finCongr (a6 w t l u) x⟩) :=
  ⟨k6 e au ⟨u,x⟩,k6 e s₀ ⟨u,x⟩⟩
 have Bh:iA (aM w t l t)
  (λ x=>aK (aX e au) ⟨t,x⟩) (λ x=>aK (aX e s₀) ⟨t,x⟩)↔
  ∀x,aK au ⟨t,x⟩∧aK s₀ ⟨t,x⟩:=by
  have hp:eo (aM w t l t) :=by simp only[aM,true_or, ↓reduceIte];exact fl _
  rw[fm hp]
  simp_rw [λ x=>(zk t x).1,λ x=>(zk t x).2]
  exact(finCongr (a6 w t l t)).forall_congr_left
 have ze:iA (aM w t l l)
  (λ x=>aK (aX e au) ⟨l,x⟩) (λ x=>aK (aX e s₀) ⟨l,x⟩)↔
  ∀y,aK au ⟨l,y⟩∧aK s₀ ⟨l,y⟩:=by
  have hp:eo (aM w t l l) :=by simp only[aM,or_true, ↓reduceIte];exact fl _
  rw[fm hp]
  simp_rw [λ x=>(zk l x).1,λ x=>(zk l x).2]
  exact(finCongr (a6 w t l l)).forall_congr_left
 have zS (u:Fin j) (lL:u≠t) (lM:u≠l) :
  iA (aM w t l u)
   (λ x=>aK (aX e au) ⟨u,x⟩) (λ x=>aK (aX e s₀) ⟨u,x⟩)↔
  iA (w u) (λ x=>aK au ⟨u,x⟩) (λ x=>aK s₀ ⟨u,x⟩) :=by
  exact ry (by simp[aM,lL,lM]) _ _ _ _ (a6 w t l u)
   (λ x=>(zk u x).1) (λ x=>(zk u x).2)
 refine and_congr_right λ _=>and_congr_right λ _=> ?_
 constructor
 ·intro h
  exact⟨Bh.mp (h t),ze.mp (h l),λ u lL lM=>(zS u lL lM).mp (h u)⟩
 ·rintro ⟨ht,hl,ho⟩ u
  by_cases lL:u=t
  ·subst lL;exact Bh.mpr ht
  ·by_cases lM:u=l
   ·subst lM;exact ze.mpr hl
   ·exact(zS u lL lM).mpr (ho u lL lM)
lemma dK {k j:ℕ} {w:Fin j→aI k} {r:Setoid (ax w)} {u:Fin j}
 (h:∀x,aK r ⟨u,x⟩) :Gw (ak r u) :=by
 intro x₁ gd he
 have hs:(⟨u,x₁⟩:ax w)=⟨u,gd⟩:=h gd ⟨u,x₁⟩ he
 simpa using hs
lemma jS {k j:ℕ} (w:Fin j→aI k) (t l:Fin j)
 (au s₀:Setoid (ax w))
 (ht:∀x,aK au ⟨t,x⟩∧aK s₀ ⟨t,x⟩)
 (hl:∀y,aK au ⟨l,y⟩∧aK s₀ ⟨l,y⟩) :
 b5 (aM w t l) (aX (dJ w t l) au) (aX (dJ w t l) s₀)=
  bR w t l au s₀:=by
 let e:=dJ w t l
 let r' :=aX e au
 let s' :=aX e s₀
 let er:=fQ e au
 let ec:=fQ e s₀
 have tv (u:Fin j) (x:Fin (aj (aM w t l u))) :
  er (ak r' u x)=ak au u (finCongr (a6 w t l u) x) :=
  gy e au ⟨u,x⟩
 have tu (u:Fin j) (x:Fin (aj (aM w t l u))) :
  ec (ak s' u x)=ak s₀ u (finCongr (a6 w t l u) x) :=
  gy e s₀ ⟨u,x⟩
 have xa (u:Fin j) :
  bZ (aM w t l u) (ak r' u) (ak s' u)↔
   bZ (w u) (ak au u) (ak s₀ u) :=by
  unfold bZ
  have yc:Gw (ak r' u)↔Gw (ak au u) :=by
   rw[←er.injective.of_comp_iff,show er∘ak r' u=ak au u∘finCongr (a6 w t l u)
    from funext (tv u)]
   exact⟨λ h x₁ gd he=>
    (finCongr (a6 w t l u)).symm.injective (h (by simp[he])),
    λ h=>h.comp (finCongr _).injective⟩
  have x9:Gw (ak s' u)↔Gw (ak s₀ u) :=by
   rw[←ec.injective.of_comp_iff,show ec∘ak s' u=ak s₀ u∘finCongr (a6 w t l u)
    from funext (tu u)]
   exact⟨λ h x₁ gd he=>
    (finCongr (a6 w t l u)).symm.injective (h (by simp[he])),
    λ h=>h.comp (finCongr _).injective⟩
  exact and_congr yc x9
 have pN:(∀u,bZ (aM w t l u) (ak r' u) (ak s' u))↔
  (∀u,u≠t→u≠l→bZ (w u) (ak au u) (ak s₀ u)) :=by
  simp_rw [xa]
  constructor
  ·intro h u _ _;exact h u
  ·intro h u
   by_cases lL:u=t
   ·subst lL
    exact⟨dK λ x=>(ht x).1,dK λ x=>(ht x).2⟩
   ·by_cases lM:u=l
    ·subst lM
     exact⟨dK λ y=>(hl y).1,dK λ y=>(hl y).2⟩
    ·exact h u lL lM
 unfold b5 bR
 change (if ∀u,bZ (aM w t l u) (ak r' u) (ak s' u) then
  ∏u,∏v,aB (∑m,aU (aM w t l m) (ak r' m) (ak s' m) u v)
   (∑m,aH (aM w t l m) (ak r' m) (ak s' m) u v) else 0)= _
 rw[if_congr pN rfl rfl]
 split_ifs with hd
 ·rw[←er.symm.prod_comp]
  refine GX rfl λ cx _=> ?_
  rw[←ec.symm.prod_comp]
  refine GX rfl λ cC _=> ?_
  congr 1
  ·rw[←Finset.sum_subset (Hl _ _ |>.trans (Hl _ _))]
   ·refine GJ rfl λ m hm=> ?_
    have qw:m≠l:=(GO.mp hm).1
    have qs:m≠t:=(GO.mp (GO.mp hm).2).1
    exact(mF (by simp[aM,qs,qw])
     (ak r' m) (ak s' m) (er.symm cx) (ec.symm cC)
     (ak au m) (ak s₀ m) cx cC (a6 w t l m)
     (λ x=>by rw[←er.injective.eq_iff,er.apply_symm_apply,tv])
     (λ y=>by rw[←ec.injective.eq_iff,ec.apply_symm_apply,tu])).1
   ·intro m _ hm
    have c8:m=t∨m=l:=by
     by_contra h
     push Not at h
     exact hm (GO.mpr ⟨h.2,GO.mpr ⟨h.1,Finset.mem_univ m⟩⟩)
    have hp:eo (aM w t l m) :=by
     simp only[aM,c8, ↓reduceIte];exact fl _
    exact(fp hp _ _ _ _).1
  ·rw[←Finset.sum_subset (Hl _ _ |>.trans (Hl _ _))]
   ·refine GJ rfl λ m hm=> ?_
    have qw:m≠l:=(GO.mp hm).1
    have qs:m≠t:=(GO.mp (GO.mp hm).2).1
    exact(mF (by simp[aM,qs,qw])
     (ak r' m) (ak s' m) (er.symm cx) (ec.symm cC)
     (ak au m) (ak s₀ m) cx cC (a6 w t l m)
     (λ x=>by rw[←er.injective.eq_iff,er.apply_symm_apply,tv])
     (λ y=>by rw[←ec.injective.eq_iff,ec.apply_symm_apply,tu])).2
   ·intro m _ hm
    have c8:m=t∨m=l:=by
     by_contra h
     push Not at h
     exact hm (GO.mpr ⟨h.2,GO.mpr ⟨h.1,Finset.mem_univ m⟩⟩)
    have hp:eo (aM w t l m) :=by
     simp only[aM,c8, ↓reduceIte];exact fl _
    exact(fp hp _ _ _ _).2
 ·rfl
lemma oU {k j:ℕ} (w:Fin j→aI k) (t l:Fin j) :
 mD (aM w t l)=
  ∑au:Setoid (ax w),∑s₀:Setoid (ax w),
   if cm w t l au s₀ then bR w t l au s₀ else 0:=by
 let e:=dJ w t l
 unfold mD
 rw[←(ob e).sum_comp]
 refine GJ rfl λ au _=> ?_
 rw[←(ob e).sum_comp]
 refine GJ rfl λ s₀ _=> ?_
 change (if aS (aM w t l)=2*(aA (aX e au)+aA (aX e s₀))∧
  cb (aM w t l) (aX e au) (aX e s₀) then
   b5 (aM w t l) (aX e au) (aX e s₀) else 0)= _
 rw[kC e au,kC e s₀,kn]
 split_ifs
 ·next h1 _=>exact jS w t l au s₀ h1.2.2.2.1 h1.2.2.2.2.1
 ·next h1 h2=>exact(h2 h1).elim
 ·next h1 h2=>exact(h1 h2).elim
 ·rfl
def bn {k j:ℕ} {w:Fin j→aI k} (t l:Fin j)
 (r:Setoid (ax w)) :Setoid (ax w) where
 r a b:=a=b∨(a.1≠t∧a.1≠l∧b.1≠t∧b.1≠l∧r.r a b)
 iseqv:=
  ⟨λ _=>Or.inl rfl,
   λ h=>h.elim (λ e=>Or.inl e.symm)
    (λ⟨h1,h2,h3,h4,hr⟩=>Or.inr ⟨h3,h4,h1,h2,r.symm hr⟩),
   λ af ag=>by
    rcases af with rfl | ⟨kT,mh,nO,nN,w4⟩
    ·exact ag
    ·rcases ag with rfl | ⟨_,_,ue,wI,B9⟩
     ·exact Or.inr ⟨kT,mh,nO,nN,w4⟩
     ·exact Or.inr ⟨kT,mh,ue,wI,r.trans w4 B9⟩⟩
def aG {k j n:ℕ} {w:Fin j→aI k} (t l:Fin j) (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) (au:Setoid (ax w)) :Setoid (ax w) where
 r a b:=(bn t l au).r a b∨
  (∃x:Fin n,a=⟨t,et x⟩∧b=⟨l,el (π x)⟩)∨
  (∃x:Fin n,a=⟨l,el (π x)⟩∧b=⟨t,et x⟩)
 iseqv:=
  ⟨λ a=>Or.inl ((bn t l au).refl a),
   λ h=>by
    rcases h with h | ⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
    ·exact Or.inl ((bn t l au).symm h)
    ·exact Or.inr (Or.inr ⟨x,rfl,rfl⟩)
    ·exact Or.inr (Or.inl ⟨x,rfl,rfl⟩),
   λ {a b c} af ag=>by
    rcases af with (rfl | ⟨kT,mh,nO,nN,w4⟩) | ⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
    ·exact ag
    ·rcases ag with (rfl | ⟨_,_,ue,wI,B9⟩) | ⟨x,he,_⟩ | ⟨x,he,_⟩
     ·exact Or.inl (Or.inr ⟨kT,mh,nO,nN,w4⟩)
     ·exact Or.inl (Or.inr ⟨kT,mh,ue,wI,au.trans w4 B9⟩)
     ·exact(nO (congrArg GH he)).elim
     ·exact(nN (congrArg GH he)).elim
    ·rcases ag with (rfl | ⟨nO,nN,_,_,_⟩) | ⟨y,he,_⟩ | ⟨y,he,rfl⟩
     ·exact Or.inr (Or.inl ⟨x,rfl,rfl⟩)
     ·exact(nN rfl).elim
     ·exact(c8 (congrArg GH he)).elim
     ·have zv:x=y:=π.injective (el.injective (by simpa using he))
      subst zv
      exact Or.inl (Or.inl rfl)
    ·rcases ag with (rfl | ⟨nO,nN,_,_,_⟩) | ⟨y,he,rfl⟩ | ⟨y,he,_⟩
     ·exact Or.inr (Or.inr ⟨x,rfl,rfl⟩)
     ·exact(nO rfl).elim
     ·have zv:x=y:=et.injective (by simpa using he)
      subst zv
      exact Or.inl (Or.inl rfl)
     ·exact(c8.symm (congrArg GH he)).elim⟩
def bD {k j:ℕ} {w:Fin j→aI k} (t l:Fin j) (r:Setoid (ax w)) :Prop:=
 eW r∧∀x,cR r t l x
def bk {k j:ℕ} {w:Fin j→aI k} (t l:Fin j) (au:Setoid (ax w)) :Prop:=
 eW au∧(∀x,aK au ⟨t,x⟩)∧(∀y,aK au ⟨l,y⟩)
lemma aP {k j:ℕ} {w:Fin j→aI k} {t l:Fin j}
 {au:Setoid (ax w)} (bG:bk t l au) :
 bn t l au=au:=by
 ext a b
 change (a=b∨(a.1≠t∧a.1≠l∧b.1≠t∧b.1≠l∧au.r a b))↔au.r a b
 constructor
 ·rintro (rfl | ⟨_,_,_,_,h⟩)
  ·exact au.refl _
  ·exact h
 ·intro h
  by_cases kT:a.1=t
  ·cases a with | mk u x=>
   subst kT
   exact Or.inl (((cq au ⟨u,x⟩).mp (bG.2.1 x) b (au.symm h)).symm)
  ·by_cases mh:a.1=l
   ·cases a with | mk u y=>
    subst mh
    exact Or.inl (((cq au ⟨u,y⟩).mp (bG.2.2 y) b (au.symm h)).symm)
   ·by_cases nO:b.1=t
    ·cases b with | mk u x=>
     subst nO
     exact Or.inl ((cq au ⟨u,x⟩).mp (bG.2.1 x) a h)
    ·by_cases nN:b.1=l
     ·cases b with | mk u y=>
      subst nN
      exact Or.inl ((cq au ⟨u,y⟩).mp (bG.2.2 y) a h)
     ·exact Or.inr ⟨kT,mh,nO,nN,h⟩
lemma sa {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) {au:Setoid (ax w)} (bG:bk t l au) :
 bn t l (aG t l c8 et el π au)=au:=by
 conv_rhs=>rw[←aP bG]
 ext a b
 change (a=b∨(a.1≠t∧a.1≠l∧b.1≠t∧b.1≠l∧
  (aG t l c8 et el π au).r a b))↔(bn t l au).r a b
 constructor
 ·rintro (rfl | ⟨kT,mh,nO,nN,hm⟩)
  ·exact(bn t l au).refl _
  ·rcases hm with hs | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
   ·exact hs
   ·exact(kT rfl).elim
   ·exact(mh rfl).elim
 ·rintro (rfl | ⟨kT,mh,nO,nN,h⟩)
  ·exact Or.inl rfl
  ·exact Or.inr ⟨kT,mh,nO,nN,Or.inl (Or.inr ⟨kT,mh,nO,nN,h⟩)⟩
lemma eb {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) {au:Setoid (ax w)} (bG:bk t l au) :
 bD t l (aG t l c8 et el π au) :=by
 let r:=aG t l c8 et el π au
 constructor
 ·rw[eN]
  intro a
  by_cases kT:a.1=t
  ·cases a with | mk u x=>
   subst kT
   let x₀:=et.symm x
   have hx:et x₀=x:=et.apply_symm_apply x
   have cQ:Gy.filter (λ z=>r.r z ⟨u,x⟩) ⊆
    ({⟨u,x⟩,⟨l,el (π x₀)⟩} :Finset (ax w)) :=by
    intro z hz
    have xC:r.r z ⟨u,x⟩:=(Finset.mem_filter.mp hz).2
    simp only[Finset.mem_insert,Finset.mem_singleton]
    rcases xC with (rfl | ⟨_,_,hu,_,_⟩) | ⟨y,rfl,he⟩ | ⟨y,rfl,he⟩
    ·exact Or.inl rfl
    ·exact(hu rfl).elim
    ·exact(c8 (congrArg GH he).symm).elim
    ·have hy:y=x₀:=et.injective (by rw[hx];simpa using he.symm)
     subst hy
     exact Or.inr rfl
   exact(HV cQ).trans Finset.card_le_two
  ·by_cases mh:a.1=l
   ·cases a with | mk u y=>
    subst mh
    let oB:=el.symm y
    have hy:el oB=y:=el.apply_symm_apply y
    have cQ:Gy.filter (λ z=>r.r z ⟨u,y⟩) ⊆
     ({⟨u,y⟩,⟨t,et (π.symm oB)⟩} :Finset (ax w)) :=by
     intro z hz
     have xC:r.r z ⟨u,y⟩:=(Finset.mem_filter.mp hz).2
     simp only[Finset.mem_insert,Finset.mem_singleton]
     rcases xC with (rfl | ⟨_,_,_,hu,_⟩) | ⟨x,rfl,he⟩ | ⟨x,rfl,he⟩
     ·exact Or.inl rfl
     ·exact(hu rfl).elim
     ·have hx:π x=oB:=el.injective (by rw[hy];simpa using he.symm)
      have pH:x=π.symm oB:=by rw[←hx,Equiv.symm_apply_apply]
      subst pH
      exact Or.inr rfl
     ·exact(c8 (congrArg GH he)).elim
    exact(HV cQ).trans Finset.card_le_two
   ·have Af:Gy.filter (λ z=>r.r z a)=
     Gy.filter (λ z=>au.r z a) :=by
     ext z
     simp only[Finset.mem_filter,Finset.mem_univ,true_and]
     constructor
     ·intro xC
      rcases xC with hs | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      ·rwa [aP bG] at hs
      ·exact(mh rfl).elim
      ·exact(kT rfl).elim
     ·intro xC
      exact Or.inl (by rwa [aP bG])
    rw[Af]
    exact(eN au).mp bG.1 a
 ·intro x
  refine⟨el (π (et.symm x)),?_⟩
  rw[ak,ak,bq]
  exact Or.inr (Or.inr ⟨et.symm x,rfl,by simp⟩)
lemma eQ {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j}
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 {r:Setoid (ax w)} (hr:bD t l r) (x:Fin n) :
 ∃y:Fin n,r.r ⟨t,et x⟩ ⟨l,el y⟩:=by
 obtain⟨y,hy⟩:=hr.2 (et x)
 exact⟨el.symm y,r.symm ((bq r _ _).mp (by simpa[ak] using hy))⟩
def e6 {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 {r:Setoid (ax w)} (hr:bD t l r) :Fin n ≃ Fin n:=
 let f:Fin n→Fin n:=λ x=>Classical.choose (eQ et el hr x)
 have hf:∀x,r.r ⟨t,et x⟩ ⟨l,el (f x)⟩:=
  λ x=>Classical.choose_spec (eQ et el hr x)
 have vO:Gw f:=by
  intro x₁ gd he
  by_contra lN
  have af:r.r ⟨l,el (f x₁)⟩ ⟨t,et x₁⟩:=r.symm (hf x₁)
  have ag:r.r ⟨l,el (f x₁)⟩ ⟨t,et gd⟩:=he ▸ r.symm (hf gd)
  exact ek hr.1 af ag
   (λ h=>lN (et.injective (by simpa using h)))
   (λ h=>c8 (congrArg GH h))
   (λ h=>c8 (congrArg GH h))
 Equiv.ofBijective f (Finite.injective_iff_bijective.mp vO)
lemma cP {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 {r:Setoid (ax w)} (hr:bD t l r) (x:Fin n) :
 r.r ⟨t,et x⟩ ⟨l,el (e6 c8 et el hr x)⟩:=
 Classical.choose_spec (eQ et el hr x)
lemma ml {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 {r:Setoid (ax w)} (hr:bD t l r) {x y:Fin n}
 (h:r.r ⟨t,et x⟩ ⟨l,el y⟩) :
 y=e6 c8 et el hr x:=by
 by_contra lN
 exact ek hr.1 h (cP c8 et el hr x)
  (λ he=>lN (el.injective (by simpa using he)))
  (λ he=>c8.symm (congrArg GH he))
  (λ he=>c8.symm (congrArg GH he))
lemma qM {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) {au:Setoid (ax w)} (bG:bk t l au) :
 e6 c8 et el (eb c8 et el π bG)=π:=by
 apply Equiv.ext
 intro x
 exact(ml c8 et el (eb c8 et el π bG)
  (Or.inr (Or.inl ⟨x,rfl,rfl⟩))).symm
lemma jk {k j:ℕ} {w:Fin j→aI k} {t l:Fin j}
 {r:Setoid (ax w)} (hr:bD t l r) :
 bk t l (bn t l r) :=by
 refine⟨?_,?_,?_⟩
 ·rw[eN]
  intro a
  by_cases ha:a.1=t∨a.1=l
  ·have cQ:Gy.filter (λ z=>(bn t l r).r z a) ⊆ {a} :=by
    intro z hz
    simp only[Finset.mem_singleton]
    rcases(Finset.mem_filter.mp hz).2 with rfl | ⟨_,_,kT,mh,_⟩
    ·rfl
    ·exact(ha.elim kT mh).elim
   exact(HV cQ).trans (by simp)
  ·push Not at ha
   have cQ:Gy.filter (λ z=>(bn t l r).r z a) ⊆
    Gy.filter (λ z=>r.r z a) :=by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases(Finset.mem_filter.mp hz).2 with rfl | ⟨_,_,_,_,xC⟩
    ·exact r.refl _
    ·exact xC
   exact(HV cQ).trans ((eN r).mp hr.1 a)
 ·intro x
  rw[cq]
  rintro z (rfl | ⟨_,_,ht,_,_⟩)
  ·rfl
  ·exact(ht rfl).elim
 ·intro y
  rw[cq]
  rintro z (rfl | ⟨_,_,_,hl,_⟩)
  ·rfl
  ·exact(hl rfl).elim
lemma sw {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 {r:Setoid (ax w)} (hr:bD t l r) :
 aG t l c8 et el (e6 c8 et el hr) (bn t l r)=r:=by
 let π:=e6 c8 et el hr
 have zc:bn t l (bn t l r)=bn t l r:=
  aP (jk hr)
 ext a b
 change ((bn t l (bn t l r)).r a b∨
  (∃x,a=⟨t,et x⟩∧b=⟨l,el (π x)⟩)∨
  (∃x,a=⟨l,el (π x)⟩∧b=⟨t,et x⟩))↔r.r a b
 rw[zc]
 constructor
 ·rintro ((rfl | ⟨_,_,_,_,kr⟩) | ⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩)
  ·exact r.refl _
  ·exact kr
  ·exact cP c8 et el hr x
  ·exact r.symm (cP c8 et el hr x)
 ·intro kr
  by_cases kT:a.1=t
  ·cases a with | mk u x=>
   subst kT
   let x₀:=et.symm x
   have hx:et x₀=x:=et.apply_symm_apply x
   by_cases nO:b=⟨u,x⟩
   ·exact Or.inl (Or.inl nO.symm)
   ·by_cases nN:b=⟨l,el (π x₀)⟩
    ·exact Or.inr (Or.inl ⟨x₀,by simp[hx],nN⟩)
    ·exfalso
     exact ek hr.1 kr (hx ▸ cP c8 et el hr x₀) nN
      (Ne.symm nO) (λ h=>c8.symm (congrArg GH h))
  ·by_cases mh:a.1=l
   ·cases a with | mk u y=>
    subst mh
    let oB:=el.symm y
    have hy:el oB=y:=el.apply_symm_apply y
    let x₀:=π.symm oB
    have Bg:el (π x₀)=y:=by simp[x₀,hy]
    have mV:r.r ⟨u,y⟩ ⟨t,et x₀⟩:=
     Bg ▸ r.symm (cP c8 et el hr x₀)
    by_cases nO:b=⟨u,y⟩
    ·exact Or.inl (Or.inl nO.symm)
    ·by_cases nN:b=⟨t,et x₀⟩
     ·exact Or.inr (Or.inr ⟨x₀,by simp[Bg],nN⟩)
     ·exfalso
      exact ek hr.1 kr mV nN
       (Ne.symm nO) (λ h=>c8 (congrArg GH h))
   ·by_cases nO:b.1=t
    ·cases b with | mk u x=>
     subst nO
     let x₀:=et.symm x
     have hx:et x₀=x:=et.apply_symm_apply x
     exfalso
     exact ek hr.1 (r.symm kr) (hx ▸ cP c8 et el hr x₀)
      (λ h=>mh (congrArg GH h))
      (λ h=>kT (congrArg GH h).symm)
      (λ h=>c8.symm (congrArg GH h))
    ·by_cases nN:b.1=l
     ·cases b with | mk u y=>
      subst nN
      let oB:=el.symm y
      have hy:el oB=y:=el.apply_symm_apply y
      let x₀:=π.symm oB
      have Bg:el (π x₀)=y:=by simp[x₀,hy]
      exfalso
      exact ek hr.1 (r.symm kr)
       (Bg ▸ r.symm (cP c8 et el hr x₀))
       (λ h=>kT (congrArg GH h))
       (λ h=>mh (congrArg GH h).symm)
       (λ h=>c8 (congrArg GH h))
     ·exact Or.inl (Or.inr ⟨kT,mh,nO,nN,kr⟩)
def eH {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l))) :
 {r:Setoid (ax w)//bD t l r} ≃
  {au:Setoid (ax w)//bk t l au}×(Fin n ≃ Fin n) where
 toFun r:=(⟨bn t l r.1,jk r.2⟩,e6 c8 et el r.2)
 invFun p:=⟨aG t l c8 et el p.2 p.1.1,eb c8 et el p.2 p.1.2⟩
 left_inv r:=Subtype.ext (sw c8 et el r.2)
 right_inv p:=Prod.ext (Subtype.ext (sa c8 et el p.2 p.1.2))
  (qM c8 et el p.2 p.1.2)
def pq {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) {au:Setoid (ax w)} (bG:bk t l au) :
 Quotient au ≃ Quotient (aG t l c8 et el π au) ⊕ Fin n:=
 let r:=aG t l c8 et el π au
 have eP:∀a b,au.r a b→ r.r a b:=
  λ a b h=>Or.inl ((aP bG).symm ▸ h)
 let wN:ax w→Quotient r ⊕ Fin n:=λ a=>
  if h:a.1=l then Sum.inr (el.symm (finCongr (by rw[h]) a.2))
  else Sum.inl (Quotient.mk r a)
 let rH:ax w→Quotient au:=λ a=>
  if h:a.1=l then Quotient.mk au ⟨t,et (π.symm (el.symm (finCongr (by rw[h]) a.2)))⟩
  else Quotient.mk au a
 have BX:∀a b,au.r a b→wN a=wN b:=by
  intro a b kr
  by_cases ha:a.1=l
  ·cases a with | mk u y=>
   subst ha
   have j9:b=⟨u,y⟩:=(cq au ⟨u,y⟩).mp (bG.2.2 y) b (au.symm kr)
   subst j9;rfl
  ·by_cases hb:b.1=l
   ·cases b with | mk u y=>
    subst hb
    have j9:a=⟨u,y⟩:=(cq au ⟨u,y⟩).mp (bG.2.2 y) a kr
    subst j9;exact(ha rfl).elim
   ·simp only[wN,ha,hb, ↓reduceDIte]
    exact congrArg Sum.inl (Quotient.sound (eP a b kr))
 have z8:∀a b,r.r a b→ rH a=rH b:=by
  intro a b kr
  rcases kr with hs | ⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
  ·rw[aP bG] at hs
   by_cases ha:a.1=l
   ·cases a with | mk u y=>
    subst ha
    have j9:b=⟨u,y⟩:=(cq au ⟨u,y⟩).mp (bG.2.2 y) b (au.symm hs)
    subst j9;rfl
   ·by_cases hb:b.1=l
    ·cases b with | mk u y=>
     subst hb
     have j9:a=⟨u,y⟩:=(cq au ⟨u,y⟩).mp (bG.2.2 y) a hs
     subst j9;exact(ha rfl).elim
    ·simp only[rH,ha,hb, ↓reduceDIte]
     exact Quotient.sound hs
  ·simp[rH,c8.symm]
  ·simp[rH,c8.symm]
 {toFun:= Quotient.lift wN BX
  invFun:=Sum.elim (Quotient.lift rH z8) (λ y=>Quotient.mk au ⟨l,el y⟩)
  left_inv:=λ q=>Quotient.inductionOn q λ a=>by
   cases a with | mk u z=>
   by_cases hu:u=l
   ·subst hu
    simp[wN]
   ·simp only[Quotient.lift_mk,wN,hu, ↓reduceDIte,Sum.elim_inl,rH]
  right_inv:=λ s=>by
   rcases s with q | y
   ·refine Quotient.inductionOn q λ a=> ?_
    cases a with | mk u z=>
    by_cases hu:u=l
    ·subst hu
     simp only[Sum.elim_inl,Quotient.lift_mk,rH, ↓reduceDIte,wN,c8.symm]
     congr 1
     apply Quotient.sound
     refine Or.inr (Or.inl ⟨π.symm (el.symm (finCongr rfl z)),rfl,?_⟩)
     simp
    ·simp only[Sum.elim_inl,Quotient.lift_mk,rH,hu, ↓reduceDIte,wN]
     rfl
   ·simp[wN] }
lemma n8 {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) {au:Setoid (ax w)} (bG:bk t l au) :
 aA au=aA (aG t l c8 et el π au)+n:=by
 have hc:=Fintype.card_congr (pq c8 et el π bG)
 simpa[aA] using hc
lemma gD {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) {au:Setoid (ax w)} (bG:bk t l au)
 {u:Fin j} (lL:u≠t) (lM:u≠l) (z:Fin (aj (w u))) :
 aK (aG t l c8 et el π au) ⟨u,z⟩↔aK au ⟨u,z⟩:=by
 rw[cq,cq]
 have mV (a:ax w) :(aG t l c8 et el π au).r a ⟨u,z⟩↔au.r a ⟨u,z⟩:=by
  constructor
  ·rintro (hs | ⟨_,_,he⟩ | ⟨_,_,he⟩)
   ·rwa [aP bG] at hs
   ·exact(lM (congrArg GH he)).elim
   ·exact(lL (congrArg GH he)).elim
  ·intro h
   exact Or.inl (by rwa [aP bG])
 simp_rw [mV]
lemma iN {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) (au:Setoid (ax w)) (x:Fin (aj (w t))) :
 ¬aK (aG t l c8 et el π au) ⟨t,x⟩:=by
 rw[cq]
 intro h
 have hr:(aG t l c8 et el π au).r ⟨l,el (π (et.symm x))⟩ ⟨t,x⟩:=
  Or.inr (Or.inr ⟨et.symm x,rfl,by simp⟩)
 exact c8 (congrArg GH (h _ hr))
lemma iO {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) (au:Setoid (ax w)) (y:Fin (aj (w l))) :
 ¬aK (aG t l c8 et el π au) ⟨l,y⟩:=by
 rw[cq]
 intro h
 have hr:(aG t l c8 et el π au).r ⟨t,et (π.symm (el.symm y))⟩ ⟨l,y⟩:=
  Or.inr (Or.inl ⟨π.symm (el.symm y),rfl,by simp⟩)
 exact c8.symm (congrArg GH (h _ hr))
lemma cL {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) (au:Setoid (ax w)) :
 Gw (ak (aG t l c8 et el π au) t) :=by
 intro x₁ gd h
 have hr:(aG t l c8 et el π au).r ⟨t,x₁⟩ ⟨t,gd⟩:=(bq _ _ _).mp h
 rcases hr with (he | ⟨oP,_,_,_,_⟩) | ⟨_,_,he⟩ | ⟨_,he,_⟩
 ·simpa using he
 ·exact(oP rfl).elim
 ·exact(c8 (congrArg GH he).symm).elim
 ·exact(c8 (congrArg GH he).symm).elim
lemma dS {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) (au:Setoid (ax w)) :
 Gw (ak (aG t l c8 et el π au) l) :=by
 intro BF BB h
 have hr:(aG t l c8 et el π au).r ⟨l,BF⟩ ⟨l,BB⟩:=(bq _ _ _).mp h
 rcases hr with (he | ⟨_,zf,_,_,_⟩) | ⟨_,he,_⟩ | ⟨_,_,he⟩
 ·simpa using he
 ·exact(zf rfl).elim
 ·exact(c8 (congrArg GH he)).elim
 ·exact(c8 (congrArg GH he)).elim
lemma b6 {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) {au:Setoid (ax w)} (bG:bk t l au)
 {u:Fin j} (lL:u≠t) (lM:u≠l) :
 Gw (ak (aG t l c8 et el π au) u)↔
  Gw (ak au u) :=by
 have mV (x₁ gd:Fin (aj (w u))) :
  ak (aG t l c8 et el π au) u x₁=ak (aG t l c8 et el π au) u gd↔
   ak au u x₁=ak au u gd:=by
  rw[ak,ak,ak,ak,bq,bq]
  constructor
  ·rintro (hs | ⟨_,he,_⟩ | ⟨_,he,_⟩)
   ·rwa [aP bG] at hs
   ·exact(lL (congrArg GH he)).elim
   ·exact(lM (congrArg GH he)).elim
  ·intro h
   exact Or.inl (by rwa [aP bG])
 exact⟨λ vO x₁ gd h=>vO ((mV x₁ gd).mpr h),
  λ vO x₁ gd h=>vO ((mV x₁ gd).mp h)⟩
def lk {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) {au:Setoid (ax w)} (bG:bk t l au) :
 Fin (aA au)→Fin (aA (aG t l c8 et el π au)) :=
 let r:=aG t l c8 et el π au
 let BG:Quotient au→Quotient r:=
  Quotient.lift (λ a=>Quotient.mk r a) (λ _ _ h=>
   Quotient.sound (Or.inl ((aP bG).symm ▸ h)))
 λ cx=>Fintype.equivFin (Quotient r) (BG ((Fintype.equivFin (Quotient au)).symm cx))
lemma fO {k j n:ℕ} {w:Fin j→aI k} {t l:Fin j} (c8:l≠t)
 (et:Fin n ≃ Fin (aj (w t))) (el:Fin n ≃ Fin (aj (w l)))
 (π:Fin n ≃ Fin n) {au:Setoid (ax w)} (bG:bk t l au) (a:ax w) :
 lk c8 et el π bG (dC au a)=dC (aG t l c8 et el π au) a:=by
 simp only[lk,dC,Equiv.symm_apply_apply,Quotient.lift_mk]
 rfl
def dw (i:ℕ) (a b:Fin (i+1)) :ℕ:=
 if i≠0 then bT (a=b)+bT (a=b+1) else 0
def dx (i:ℕ) :ℕ:=
 if i=0 then 1 else 0
def dj (i:ℕ) (π_r bh:Fin (i+1) ≃ Fin (i+1)) :ℝ:=
 ∏a:Fin (i+1),∏b:Fin (i+1),
  aB (dw i a b+dw i (π_r a) (bh b))
   (dx i+dx i)
lemma lE {k n m:ℕ} (i:Fin k)
 (f:Fin (i.val+1)→Fin n) (g:Fin (i.val+1)→Fin m)
 (hf:Gw f) (hg:Gw g)
 (a b:Fin (i.val+1)) :
 aU (some ⟨i, ∅⟩:aI k) f g (f a) (g b)=dw i.val a b:=by
 change dM ∅ f g (f a) (g b)=dw i.val a b
 unfold dM dw
 simp only[true_and]
 split_ifs with h1
 ·unfold ia
  rw[Fintype.sum_prod_type]
  simp only[Fintype.sum_bool,Function.comp_apply,e9, ↓reduceIte,Bool.false_eq_true,
   hf.eq_iff,hg.eq_iff,Finset.sum_add_distrib]
  congr 1
  ·rw[Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
   ·simp[bT,eq_comm]
   ·intro c _ hc
    simp[bT,hc]
  ·rw[Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
   ·simp[bT,eq_comm]
   ·intro c _ hc
    simp[bT,hc]
 ·rfl
lemma g8 {k n m:ℕ} {w:aI k} {i:Fin k} (hw:w=some ⟨i, ∅⟩)
 (f:Fin (aj w)→Fin n) (g:Fin (aj w)→Fin m)
 (hf:Gw f) (hg:Gw g)
 (a b:Fin (i.val+1)) :
 aU w f g (f (finCongr (by rw[hw];rfl) a)) (g (finCongr (by rw[hw];rfl) b))=
  dw i.val a b:=by
 subst hw
 exact lE i f g hf hg a b
lemma kj {k n m:ℕ} (i:Fin k)
 (f:Fin (i.val+1)→Fin n) (g:Fin (i.val+1)→Fin m)
 (a b:Fin (i.val+1)) :
 aH (some ⟨i, ∅⟩:aI k) f g (f a) (g b)=dx i.val:=by
 change aW ∅ f g (f a) (g b)=dx i.val
 unfold aW dx
 simp only[true_and]
 split_ifs with h1
 ·have ha:a=0:=Fin.ext (by omega)
  have hb:b=0:=Fin.ext (by omega)
  simp[ha,hb,bT]
 ·rfl
lemma fU {k n m:ℕ} {w:aI k} {i:Fin k} (hw:w=some ⟨i, ∅⟩)
 (f:Fin (aj w)→Fin n) (g:Fin (aj w)→Fin m)
 (a b:Fin (i.val+1)) :
 aH w f g (f (finCongr (by rw[hw];rfl) a)) (g (finCongr (by rw[hw];rfl) b))=
  dx i.val:=by
 subst hw
 exact kj i f g a b
lemma cX:aB 0 0=1:=by
 norm_num [aB,aN]
lemma hO:aB 1 0=0:=by
 norm_num [aB,aN]
lemma mA:aB 2 0=1:=by
 norm_num [aB,aN]
lemma mB:aB 0 2=2:=by
 norm_num [aB,aN]
lemma qj {k j:ℕ} {w:Fin j→aI k} {i:Fin k} {t l:Fin j}
 (ht:t∈aF i w) (hl:l∈(aF i w).erase t)
 {au s₀:Setoid (ax w)} (bG:bk t l au) (j7:bk t l s₀)
 (π_r bh:Fin (i.val+1) ≃ Fin (i.val+1)) :
 let fB:l≠t:=(GO.mp hl).1
 let wF:w t=some ⟨i, ∅⟩:=bI.mp ht
 let wG:w l=some ⟨i, ∅⟩:=bI.mp (GO.mp hl).2
 let et:Fin (i.val+1) ≃ Fin (aj (w t)) :=finCongr (by rw[wF];rfl)
 let el:Fin (i.val+1) ≃ Fin (aj (w l)) :=finCongr (by rw[wG];rfl)
 b5 w (aG t l fB et el π_r au) (aG t l fB et el bh s₀)=
  dj i.val π_r bh*bR w t l au s₀:=by
 intro fB wF wG et el
 let r:=aG t l fB et el π_r au
 let s:=aG t l fB et el bh s₀
 have pN:(∀u,bZ (w u) (ak r u) (ak s u))↔
  (∀u,u≠t→u≠l→bZ (w u) (ak au u) (ak s₀ u)) :=by
  constructor
  ·intro h u lL lM
   exact⟨(b6 fB et el π_r bG lL lM).mp (h u).1,
    (b6 fB et el bh j7 lL lM).mp (h u).2⟩
  ·intro h u
   by_cases lL:u=t
   ·subst lL
    exact⟨cL fB et el π_r au,cL fB et el bh s₀⟩
   ·by_cases lM:u=l
    ·subst lM
     exact⟨dS fB et el π_r au,dS fB et el bh s₀⟩
    ·exact⟨(b6 fB et el π_r bG lL lM).mpr (h u lL lM).1,
      (b6 fB et el bh j7 lL lM).mpr (h u lL lM).2⟩
 unfold b5 bR
 change (if ∀u,bZ (w u) (ak r u) (ak s u) then
  ∏u,∏v,aB (∑m,aU (w m) (ak r m) (ak s m) u v)
   (∑m,aH (w m) (ak r m) (ak s m) u v) else 0)= _
 by_cases hd:∀u,u≠t→u≠l→bZ (w u) (ak au u) (ak s₀ u)
 ·rw[if_pos (pN.mpr hd),if_pos hd]
  let gX:Fin (aA r)→Prop:=λ u=>∃a:Fin (i.val+1),ak r t (et a)=u
  let gq:Fin (aA s)→Prop:=λ v=>∃b:Fin (i.val+1),ak s t (et b)=v
  let fS:Fin (aA au)→Prop:=λ cx=>
   (∃a:Fin (i.val+1),ak au t (et a)=cx)∨
   (∃b:Fin (i.val+1),ak au l (el b)=cx)
  let fR:Fin (aA s₀)→Prop:=λ cC=>
   (∃a:Fin (i.val+1),ak s₀ t (et a)=cC)∨
   (∃b:Fin (i.val+1),ak s₀ l (el b)=cC)
  have nL (a:Fin (i.val+1)) :ak r t (et a)=ak r l (el (π_r a)) :=
   (bq r _ _).mpr (Or.inr (Or.inl ⟨a,rfl,rfl⟩))
  have nK (b:Fin (i.val+1)) :ak s t (et b)=ak s l (el (bh b)) :=
   (bq s _ _).mpr (Or.inr (Or.inl ⟨b,rfl,rfl⟩))
  have q3 {u:Fin (aA r)} (hu:gX u) {m:Fin j} (qs:m≠t) (qw:m≠l) :
   ∀z,ak r m z≠u:=by
   obtain⟨a,rfl⟩:=hu
   intro z hz
   have mV:r.r ⟨m,z⟩ ⟨t,et a⟩:=(bq r _ _).mp hz
   rcases mV with (he | ⟨_,_,oP,_,_⟩) | ⟨_,_,he⟩ | ⟨_,he,_⟩
   ·exact qs (congrArg GH he)
   ·exact oP rfl
   ·exact fB (congrArg GH he).symm
   ·exact qw (congrArg GH he)
  have uO {v:Fin (aA s)} (hv:gq v) {m:Fin j} (qs:m≠t) (qw:m≠l) :
   ∀z,ak s m z≠v:=by
   obtain⟨b,rfl⟩:=hv
   intro z hz
   have mV:s.r ⟨m,z⟩ ⟨t,et b⟩:=(bq s _ _).mp hz
   rcases mV with (he | ⟨_,_,oP,_,_⟩) | ⟨_,_,he⟩ | ⟨_,he,_⟩
   ·exact qs (congrArg GH he)
   ·exact oP rfl
   ·exact fB (congrArg GH he).symm
   ·exact qw (congrArg GH he)
  have t9 {u:Fin (aA r)} (hu:¬gX u) :∀x,ak r t x≠u:=
   λ x hx=>hu ⟨et.symm x,by simpa using hx⟩
  have rK {u:Fin (aA r)} (hu:¬gX u) :∀y,ak r l y≠u:=
   λ y hy=>hu ⟨π_r.symm (el.symm y),by rw[nL];simpa using hy⟩
  have w6 {v:Fin (aA s)} (hv:¬gq v) :∀x,ak s t x≠v:=
   λ x hx=>hv ⟨et.symm x,by simpa using hx⟩
  have ua {v:Fin (aA s)} (hv:¬gq v) :∀y,ak s l y≠v:=
   λ y hy=>hv ⟨bh.symm (el.symm y),by rw[nK];simpa using hy⟩
  let F:=λ(u:Fin (aA r)) (v:Fin (aA s))=>
   aB (∑m,aU (w m) (ak r m) (ak s m) u v)
    (∑m,aH (w m) (ak r m) (ak s m) u v)
  change (∏u,∏v,F u v)= _
  rw[←Hu Gy gX]
  have wd:(∏u∈Gy.filter gX,∏v,F u v)=dj i.val π_r bh:=by
   have mf (u:Fin (aA r)) (hu:u∈Gy.filter gX) :
    (∏v,F u v)= ∏v∈Gy.filter gq,F u v:=by
    rw[←Hu Gy gq]
    have h1:(∏v∈Gy.filter (λ v=>¬gq v),F u v)=1:=by
     refine HL λ v hv=> ?_
     have DK:¬gq v:=(Finset.mem_filter.mp hv).2
     have hz (m:Fin j) :aU (w m) (ak r m) (ak s m) u v=0∧
      aH (w m) (ak r m) (ak s m) u v=0:=by
      apply ma
      rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      by_cases qs:m=t
      ·subst qs;exact w6 DK y hy
      ·by_cases qw:m=l
       ·subst qw;exact ua DK y hy
       ·exact q3 (Finset.mem_filter.mp hu).2 qs qw x hx
     simp[F,λ m=>(hz m).1,λ m=>(hz m).2,cX]
    rw[h1,mul_one]
   rw[GX rfl mf]
   unfold dj
   symm
   refine Jt (λ a _=>ak r t (et a)) ?_ ?_ ?_ ?_
   ·intro a _;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,rfl⟩⟩
   ·intro a₁ _ a₂ _ h
    exact et.injective (cL fB et el π_r au h)
   ·intro u hu
    obtain⟨a,ha⟩:=(Finset.mem_filter.mp hu).2
    exact⟨a,Finset.mem_univ a,ha⟩
   ·intro a _
    refine Jt (λ b _=>ak s t (et b)) ?_ ?_ ?_ ?_
    ·intro b _;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b,rfl⟩⟩
    ·intro b₁ _ b₂ _ h
     exact et.injective (cL fB et el bh s₀ h)
    ·intro v hv
     obtain⟨b,hb⟩:=(Finset.mem_filter.mp hv).2
     exact⟨b,Finset.mem_univ b,hb⟩
    ·intro b _
     dsimp only[F]
     have kQ (m:Fin j) (qs:m≠t) (qw:m≠l) :
      aU (w m) (ak r m) (ak s m) (ak r t (et a)) (ak s t (et b))=0∧
      aH (w m) (ak r m) (ak s m) (ak r t (et a)) (ak s t (et b))=0:=
      ma _ _ _ _ _ λ⟨⟨x,hx⟩,_⟩=>q3 ⟨a,rfl⟩ qs qw x hx
     have x6:(∑m,aU (w m) (ak r m) (ak s m) (ak r t (et a)) (ak s t (et b)))=
      dw i.val a b+dw i.val (π_r a) (bh b) :=by
      rw[←Finset.add_sum_erase _ _ (Finset.mem_univ t),
       ←Finset.add_sum_erase _ _ (GO.mpr ⟨fB,Finset.mem_univ l⟩)]
      have ti:(∑m∈(Gy.erase t).erase l,
       aU (w m) (ak r m) (ak s m) (ak r t (et a)) (ak s t (et b)))=0:=by
       refine Finset.sum_eq_zero λ m hm=> ?_
       exact(kQ m (GO.mp (GO.mp hm).2).1
        (GO.mp hm).1).1
      rw[ti,add_zero]
      have E5:aU (w t) (ak r t) (ak s t) (ak r t (et a)) (ak s t (et b))=
       dw i.val a b:=
       g8 wF (ak r t) (ak s t)
        (cL fB et el π_r au) (cL fB et el bh s₀) a b
      have Fb:aU (w l) (ak r l) (ak s l) (ak r t (et a)) (ak s t (et b))=
       dw i.val (π_r a) (bh b) :=by
       rw[nL a,nK b]
       exact g8 wG (ak r l) (ak s l)
        (dS fB et el π_r au) (dS fB et el bh s₀)
        (π_r a) (bh b)
      rw[E5,Fb]
     have me:(∑m,aH (w m) (ak r m) (ak s m) (ak r t (et a)) (ak s t (et b)))=
      dx i.val+dx i.val:=by
      rw[←Finset.add_sum_erase _ _ (Finset.mem_univ t),
       ←Finset.add_sum_erase _ _ (GO.mpr ⟨fB,Finset.mem_univ l⟩)]
      have ti:(∑m∈(Gy.erase t).erase l,
       aH (w m) (ak r m) (ak s m) (ak r t (et a)) (ak s t (et b)))=0:=by
       refine Finset.sum_eq_zero λ m hm=> ?_
       exact(kQ m (GO.mp (GO.mp hm).2).1
        (GO.mp hm).1).2
      rw[ti,add_zero]
      have Ff:aH (w t) (ak r t) (ak s t) (ak r t (et a)) (ak s t (et b))=
       dx i.val:=
       fU wF (ak r t) (ak s t) a b
      have Fh:aH (w l) (ak r l) (ak s l) (ak r t (et a)) (ak s t (et b))=
       dx i.val:=by
       rw[nL a,nK b]
       exact fU wG (ak r l) (ak s l) (π_r a) (bh b)
      rw[Ff,Fh]
     rw[x6,me]
  have FZ:(∏u∈Gy.filter (λ u=>¬gX u),∏v,F u v)=
   ∏cx:Fin (aA au),∏cC:Fin (aA s₀),
    aB
     (∑m∈(Gy.erase t).erase l,aU (w m) (ak au m) (ak s₀ m) cx cC)
     (∑m∈(Gy.erase t).erase l,aH (w m) (ak au m) (ak s₀ m) cx cC) :=by
   have mf (u:Fin (aA r)) (hu:u∈Gy.filter (λ u=>¬gX u)) :
    (∏v,F u v)= ∏v∈Gy.filter (λ v=>¬gq v),F u v:=by
    rw[←Hu Gy gq]
    have h1:(∏v∈Gy.filter gq,F u v)=1:=by
     refine HL λ v hv=> ?_
     have DL:¬gX u:=(Finset.mem_filter.mp hu).2
     have hz (m:Fin j) :aU (w m) (ak r m) (ak s m) u v=0∧
      aH (w m) (ak r m) (ak s m) u v=0:=by
      apply ma
      rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      by_cases qs:m=t
      ·subst qs;exact t9 DL x hx
      ·by_cases qw:m=l
       ·subst qw;exact rK DL x hx
       ·exact uO (Finset.mem_filter.mp hv).2 qs qw y hy
     simp[F,λ m=>(hz m).1,λ m=>(hz m).2,cX]
    rw[h1,one_mul]
   rw[GX rfl mf]
   let F₀:=λ(cx:Fin (aA au)) (cC:Fin (aA s₀))=>
    aB
     (∑m∈(Gy.erase t).erase l,aU (w m) (ak au m) (ak s₀ m) cx cC)
     (∑m∈(Gy.erase t).erase l,aH (w m) (ak au m) (ak s₀ m) cx cC)
   change _= ∏cx,∏cC,F₀ cx cC
   have B5:(∏cx,∏cC,F₀ cx cC)=
    ∏cx∈Gy.filter (λ cx=>¬fS cx),
     ∏cC∈Gy.filter (λ cC=>¬fR cC),F₀ cx cC:=by
    have yi {cx:Fin (aA au)} (j6:fS cx) {m:Fin j} (qs:m≠t) (qw:m≠l) :
     ∀z,ak au m z≠cx:=by
     intro z hz
     rcases j6 with ⟨a,rfl⟩ | ⟨b,rfl⟩
     ·exact qs (congrArg GH (bG.2.1 (et a) ⟨m,z⟩ hz))
     ·exact qw (congrArg GH (bG.2.2 (el b) ⟨m,z⟩ hz))
    have yh {cC:Fin (aA s₀)} (j5:fR cC) {m:Fin j} (qs:m≠t) (qw:m≠l) :
     ∀z,ak s₀ m z≠cC:=by
     intro z hz
     rcases j5 with ⟨a,rfl⟩ | ⟨b,rfl⟩
     ·exact qs (congrArg GH (j7.2.1 (et a) ⟨m,z⟩ hz))
     ·exact qw (congrArg GH (j7.2.2 (el b) ⟨m,z⟩ hz))
    rw[←Hu Gy fS]
    have ha:(∏cx∈Gy.filter fS,∏cC,F₀ cx cC)=1:=by
     refine HL λ cx j6=>HL λ cC _=> ?_
     have hz (m:Fin j) (hm:m∈(Gy.erase t).erase l) :
      aU (w m) (ak au m) (ak s₀ m) cx cC=0∧
      aH (w m) (ak au m) (ak s₀ m) cx cC=0:=
      ma _ _ _ _ _ λ⟨⟨x,hx⟩,_⟩=>
       yi (Finset.mem_filter.mp j6).2
        (GO.mp (GO.mp hm).2).1
        (GO.mp hm).1 x hx
     simp[F₀,Finset.sum_eq_zero λ m hm=>(hz m hm).1,
      Finset.sum_eq_zero λ m hm=>(hz m hm).2,cX]
    rw[ha,one_mul]
    refine GX rfl λ cx _=> ?_
    rw[←Hu Gy fR]
    have hb:(∏cC∈Gy.filter fR,F₀ cx cC)=1:=by
     refine HL λ cC j5=> ?_
     have hz (m:Fin j) (hm:m∈(Gy.erase t).erase l) :
      aU (w m) (ak au m) (ak s₀ m) cx cC=0∧
      aH (w m) (ak au m) (ak s₀ m) cx cC=0:=
      ma _ _ _ _ _ λ⟨_,⟨y,hy⟩⟩=>
       yh (Finset.mem_filter.mp j5).2
        (GO.mp (GO.mp hm).2).1
        (GO.mp hm).1 y hy
     simp[F₀,Finset.sum_eq_zero λ m hm=>(hz m hm).1,
      Finset.sum_eq_zero λ m hm=>(hz m hm).2,cX]
    rw[hb,one_mul]
   rw[B5]
   let wC:=lk fB et el π_r bG
   let wB:=lk fB et el bh j7
   have kP (a:ax w) :wC (dC au a)=dC r a:=fO fB et el π_r bG a
   have kO (a:ax w) :wB (dC s₀ a)=dC s a:=fO fB et el bh j7 a
   have pE {cx:Fin (aA au)} (j6:¬fS cx) :¬gX (wC cx) :=by
    obtain⟨a,rfl⟩:=dz au cx
    have kT:a.1≠t:=λ h=>by
     cases a with | mk u x=>subst h;exact j6 (Or.inl ⟨et.symm x,by simp[ak]⟩)
    have mh:a.1≠l:=λ h=>by
     cases a with | mk u y=>subst h;exact j6 (Or.inr ⟨el.symm y,by simp[ak]⟩)
    rw[kP]
    rintro ⟨x,hx⟩
    have mV:r.r ⟨t,et x⟩ a:=(bq r _ _).mp hx
    rcases mV with (rfl | ⟨oP,_,_,_,_⟩) | ⟨_,_,rfl⟩ | ⟨_,he,_⟩
    ·exact kT rfl
    ·exact oP rfl
    ·exact mh rfl
    ·exact fB (congrArg GH he).symm
   have vx {cC:Fin (aA s₀)} (j5:¬fR cC) :¬gq (wB cC) :=by
    obtain⟨a,rfl⟩:=dz s₀ cC
    have kT:a.1≠t:=λ h=>by
     cases a with | mk u x=>subst h;exact j5 (Or.inl ⟨et.symm x,by simp[ak]⟩)
    have mh:a.1≠l:=λ h=>by
     cases a with | mk u y=>subst h;exact j5 (Or.inr ⟨el.symm y,by simp[ak]⟩)
    rw[kO]
    rintro ⟨x,hx⟩
    have mV:s.r ⟨t,et x⟩ a:=(bq s _ _).mp hx
    rcases mV with (rfl | ⟨oP,_,_,_,_⟩) | ⟨_,_,rfl⟩ | ⟨_,he,_⟩
    ·exact kT rfl
    ·exact oP rfl
    ·exact mh rfl
    ·exact fB (congrArg GH he).symm
   have sC {u₁ u₂:Fin (aA au)} (h1:¬fS u₁) (h2:¬fS u₂)
    (j9:wC u₁=wC u₂) :u₁=u₂:=by
    obtain⟨a₁,rfl⟩:=dz au u₁
    obtain⟨a₂,rfl⟩:=dz au u₂
    have kT:a₁.1≠t:=λ h=>by
     cases a₁ with | mk u x=>subst h;exact h1 (Or.inl ⟨et.symm x,by simp[ak]⟩)
    have yL:a₁.1≠l:=λ h=>by
     cases a₁ with | mk u y=>subst h;exact h1 (Or.inr ⟨el.symm y,by simp[ak]⟩)
    rw[kP,kP,bq] at j9
    rw[bq]
    rcases j9 with hs | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
    ·rwa [aP bG] at hs
    ·exact(kT rfl).elim
    ·exact(yL rfl).elim
   have sB {qB qA:Fin (aA s₀)} (h1:¬fR qB) (h2:¬fR qA)
    (j9:wB qB=wB qA) :qB=qA:=by
    obtain⟨a₁,rfl⟩:=dz s₀ qB
    obtain⟨a₂,rfl⟩:=dz s₀ qA
    have kT:a₁.1≠t:=λ h=>by
     cases a₁ with | mk u x=>subst h;exact h1 (Or.inl ⟨et.symm x,by simp[ak]⟩)
    have yL:a₁.1≠l:=λ h=>by
     cases a₁ with | mk u y=>subst h;exact h1 (Or.inr ⟨el.symm y,by simp[ak]⟩)
    rw[kO,kO,bq] at j9
    rw[bq]
    rcases j9 with hs | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
    ·rwa [aP j7] at hs
    ·exact(kT rfl).elim
    ·exact(yL rfl).elim
   have uJ {u:Fin (aA r)} (hu:¬gX u) :
    ∃cx,¬fS cx∧wC cx=u:=by
    obtain⟨a,rfl⟩:=dz r u
    have kT:a.1≠t:=λ h=>by
     cases a with | mk m x=>subst h;exact hu ⟨et.symm x,by simp[ak]⟩
    have mh:a.1≠l:=λ h=>by
     cases a with | mk m y=>subst h;exact rK hu y rfl
    refine⟨dC au a,?_,fO fB et el π_r bG a⟩
    rintro (⟨x,hx⟩ | ⟨y,hy⟩)
    ·exact kT (congrArg GH (bG.2.1 (et x) a hx.symm))
    ·exact mh (congrArg GH (bG.2.2 (el y) a hy.symm))
   have uI {v:Fin (aA s)} (hv:¬gq v) :
    ∃cC,¬fR cC∧wB cC=v:=by
    obtain⟨a,rfl⟩:=dz s v
    have kT:a.1≠t:=λ h=>by
     cases a with | mk m x=>subst h;exact hv ⟨et.symm x,by simp[ak]⟩
    have mh:a.1≠l:=λ h=>by
     cases a with | mk m y=>subst h;exact ua hv y rfl
    refine⟨dC s₀ a,?_,fO fB et el bh j7 a⟩
    rintro (⟨x,hx⟩ | ⟨y,hy⟩)
    ·exact kT (congrArg GH (j7.2.1 (et x) a hx.symm))
    ·exact mh (congrArg GH (j7.2.2 (el y) a hy.symm))
   symm
   refine Jt (λ cx _=>wC cx) ?_ ?_ ?_ ?_
   ·intro cx j6
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,pE (Finset.mem_filter.mp j6).2⟩
   ·intro u₁ zC u₂ zB j9
    exact sC (Finset.mem_filter.mp zC).2 (Finset.mem_filter.mp zB).2 j9
   ·intro u hu
    obtain⟨cx,j6,j9⟩:=uJ (Finset.mem_filter.mp hu).2
    exact⟨cx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j6⟩,j9⟩
   ·intro cx j6
    have tA:¬fS cx:=(Finset.mem_filter.mp j6).2
    refine Jt (λ cC _=>wB cC) ?_ ?_ ?_ ?_
    ·intro cC j5
     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,vx (Finset.mem_filter.mp j5).2⟩
    ·intro qB zy qA zx j9
     exact sB (Finset.mem_filter.mp zy).2 (Finset.mem_filter.mp zx).2 j9
    ·intro v hv
     obtain⟨cC,j5,j9⟩:=uI (Finset.mem_filter.mp hv).2
     exact⟨cC,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j5⟩,j9⟩
    ·intro cC j5
     have yf:¬fR cC:=(Finset.mem_filter.mp j5).2
     dsimp only[F₀,F]
     have hcongr (m:Fin j) (hm:m∈(Gy.erase t).erase l) :
      aU (w m) (ak au m) (ak s₀ m) cx cC=
       aU (w m) (ak r m) (ak s m) (wC cx) (wB cC)∧
      aH (w m) (ak au m) (ak s₀ m) cx cC=
       aH (w m) (ak r m) (ak s m) (wC cx) (wB cC) :=by
      have qw:m≠l:=(GO.mp hm).1
      have qs:m≠t:=(GO.mp (GO.mp hm).2).1
      refine pd (w m) _ _ _ _ _ _ _ _ ?_ ?_
      ·intro x
       constructor
       ·intro hx
        rw[←hx,ak,ak,kP]
       ·intro hx
        have yg:¬fS (ak au m x) :=by
         rintro (⟨a,ha⟩ | ⟨b,hb⟩)
         ·exact qs (congrArg GH (bG.2.1 (et a) ⟨m,x⟩ ha.symm))
         ·exact qw (congrArg GH (bG.2.2 (el b) ⟨m,x⟩ hb.symm))
        exact sC yg tA (by rw[ak,kP];exact hx)
      ·intro y
       constructor
       ·intro hy
        rw[←hy,ak,ak,kO]
       ·intro hy
        have yg:¬fR (ak s₀ m y) :=by
         rintro (⟨a,ha⟩ | ⟨b,hb⟩)
         ·exact qs (congrArg GH (j7.2.1 (et a) ⟨m,y⟩ ha.symm))
         ·exact qw (congrArg GH (j7.2.2 (el b) ⟨m,y⟩ hb.symm))
        exact sB yg yf (by rw[ak,kO];exact hy)
     have zr (m:Fin j) (hm:m=t∨m=l) :
      aU (w m) (ak r m) (ak s m) (wC cx) (wB cC)=0∧
      aH (w m) (ak r m) (ak s m) (wC cx) (wB cC)=0:=by
      apply ma
      rintro ⟨⟨x,hx⟩,_⟩
      rcases hm with rfl | rfl
      ·exact t9 (pE tA) x hx
      ·exact rK (pE tA) x hx
     congr 1
     ·rw[GJ rfl λ m hm=>(hcongr m hm).1]
      refine Finset.sum_subset ((Hl _ _).trans (Hl _ _)) ?_
      intro m _ hm
      have x4:m=t∨m=l:=by
       by_contra h
       push Not at h
       exact hm (GO.mpr ⟨h.2,GO.mpr ⟨h.1,Finset.mem_univ m⟩⟩)
      exact(zr m x4).1
     ·rw[GJ rfl λ m hm=>(hcongr m hm).2]
      refine Finset.sum_subset ((Hl _ _).trans (Hl _ _)) ?_
      intro m _ hm
      have x4:m=t∨m=l:=by
       by_contra h
       push Not at h
       exact hm (GO.mpr ⟨h.2,GO.mpr ⟨h.1,Finset.mem_univ m⟩⟩)
      exact(zr m x4).2
  rw[wd,FZ]
 ·rw[if_neg (mt pN.mp hd),if_neg hd,mul_zero]
def f9 {n:ℕ} (π_r bh:Fin (n+1) ≃ Fin (n+1)) :Prop:=
 ∀a b:Fin (n+1),(a=b∨a=b+1)↔(π_r a=bh b∨π_r a=bh b+1)
def cG {n:ℕ} (d:Fin (n+1)) :Fin (n+1) ≃ Fin (n+1) where
 toFun x:=d+x
 invFun x:=x-d
 left_inv x:=add_sub_cancel_left d x
 right_inv x:=add_sub_cancel d x
def cE {n:ℕ} (d:Fin (n+1)) :Fin (n+1) ≃ Fin (n+1) where
 toFun x:=d-x
 invFun x:=d-x
 left_inv x:=sub_sub_cancel d x
 right_inv x:=sub_sub_cancel d x
lemma cp {n:ℕ} (hn:n≠0) (x:Fin (n+1)) :x+1≠x:=by
 have:NeZero n:=⟨hn⟩
 intro h
 exact(Fin.zero_ne_one' (n:=n)) (Js (show x+0=x+1 by simpa using h.symm))
lemma oK {n:ℕ} (hn:n≠0) (a b:Fin (n+1)) :
 dw n a b=if a=b∨a=b+1 then 1 else 0:=by
 unfold dw bT
 by_cases h1:a=b
 ·subst h1
  simp[hn,(cp hn a).symm]
 ·by_cases h2:a=b+1
  ·subst h2
   simp[hn,cp hn b]
  ·simp[hn,h1,h2]
lemma l9 {n:ℕ} (hn:n≠0) (π_r bh:Fin (n+1) ≃ Fin (n+1)) :
 dj n π_r bh=if f9 π_r bh then 1 else 0:=by
 unfold dj
 have hd:dx n=0:=by simp[dx,hn]
 simp_rw [hd,add_zero,oK hn]
 split_ifs with hc
 ·refine HL λ a _=>HL λ b _=> ?_
  by_cases kr:a=b∨a=b+1
  ·have rR:π_r a=bh b∨π_r a=bh b+1:=(hc a b).mp kr
   simp[kr,rR,mA]
  ·have rR:¬(π_r a=bh b∨π_r a=bh b+1) :=mt (hc a b).mpr kr
   simp[kr,rR,cX]
 ·unfold f9 at hc
  push Not at hc
  obtain⟨a,b,lN⟩:=hc
  refine Ib (Finset.mem_univ a) ?_
  refine Ib (Finset.mem_univ b) ?_
  by_cases kr:a=b∨a=b+1
  ·have rR:¬(π_r a=bh b∨π_r a=bh b+1) :=by tauto
   simp[kr,rR,hO]
  ·have rR:π_r a=bh b∨π_r a=bh b+1:=by tauto
   simp[kr,rR,hO]
lemma nh {n:ℕ} (hn:n≠0) {π_r bh:Fin (n+1) ≃ Fin (n+1)}
 (hc:f9 π_r bh) :
 (π_r=cG (π_r 0)∧bh=cG (π_r 0))∨
 (π_r=cE (π_r 0)∧bh=cE (π_r 0-1)) :=by
 let d:=π_r 0
 have h0:π_r 0=bh 0∨π_r 0=bh 0+1:=(hc 0 0).mp (Or.inl rfl)
 rcases h0 with h0 | h0
 ·left
  have iR (x:Fin (n+1)) :π_r x=d+x∧bh x=d+x:=by
   induction x using Fin.induction with
   | zero=>exact⟨by simp[d],by rw[←h0];simp[d]⟩
   | succ x ih=>
    have hs:x.castSucc+1=x.succ:=by
     apply Fin.ext
     rw[Fin.val_add_one_of_lt x.castSucc_lt_last]
     rfl
    have lN:x.castSucc+1≠x.castSucc:=cp hn x.castSucc
    have w4:π_r (x.castSucc+1)=bh x.castSucc∨
     π_r (x.castSucc+1)=bh x.castSucc+1:=(hc _ _).mp (Or.inr rfl)
    have pL:π_r (x.castSucc+1)=d+(x.castSucc+1) :=by
     rcases w4 with h | h
     ·exfalso
      exact lN (π_r.injective (h.trans (ih.2.trans ih.1.symm)))
     ·rw[h,ih.2];abel
    have ue:π_r (x.castSucc+1)=bh (x.castSucc+1)∨
     π_r (x.castSucc+1)=bh (x.castSucc+1)+1:=(hc _ _).mp (Or.inl rfl)
    have hc_eq:bh (x.castSucc+1)=d+(x.castSucc+1) :=by
     rcases ue with h | h
     ·exact h.symm.trans pL
     ·exfalso
      have h' :bh (x.castSucc+1)=bh x.castSucc:=by
       have:=pL.symm.trans h
       rw[ih.2]
       have F1:bh (x.castSucc+1)+1=(d+x.castSucc)+1:=by
        rw[←this];abel
       exact add_right_cancel F1
      exact lN (bh.injective h')
    rw[←hs]
    exact⟨pL,hc_eq⟩
  exact⟨Equiv.ext λ x=>(iR x).1,Equiv.ext λ x=>(iR x).2⟩
 ·right
  have iR (x:Fin (n+1)) :π_r x=d-x∧bh x=(d-1)-x:=by
   induction x using Fin.induction with
   | zero=>
    refine⟨by simp[d],?_⟩
    have:bh 0+1=d:=h0.symm
    calc
     bh 0=(bh 0+1)-1:=by abel
     _=d-1:=by rw[this]
     _=(d-1)-0:=by abel
   | succ x ih=>
    have hs:x.castSucc+1=x.succ:=by
     apply Fin.ext
     rw[Fin.val_add_one_of_lt x.castSucc_lt_last]
     rfl
    have lN:x.castSucc+1≠x.castSucc:=cp hn x.castSucc
    have w4:π_r (x.castSucc+1)=bh x.castSucc∨
     π_r (x.castSucc+1)=bh x.castSucc+1:=(hc _ _).mp (Or.inr rfl)
    have pL:π_r (x.castSucc+1)=d-(x.castSucc+1) :=by
     rcases w4 with h | h
     ·rw[h,ih.2];abel
     ·exfalso
      have h' :π_r (x.castSucc+1)=π_r x.castSucc:=by
       rw[h,ih.2,ih.1];abel
      exact lN (π_r.injective h')
    have ue:π_r (x.castSucc+1)=bh (x.castSucc+1)∨
     π_r (x.castSucc+1)=bh (x.castSucc+1)+1:=(hc _ _).mp (Or.inl rfl)
    have hc_eq:bh (x.castSucc+1)=(d-1)-(x.castSucc+1) :=by
     rcases ue with h | h
     ·exfalso
      have h' :bh (x.castSucc+1)=bh x.castSucc:=by
       rw[←h,pL,ih.2];abel
      exact lN (bh.injective h')
     ·have h' :bh (x.castSucc+1)+1=d-(x.castSucc+1) :=h.symm.trans pL
      calc
       bh (x.castSucc+1)=(bh (x.castSucc+1)+1)-1:=by abel
       _=(d-(x.castSucc+1))-1:=by rw[h']
       _=(d-1)-(x.castSucc+1) :=by abel
    rw[←hs]
    exact⟨pL,hc_eq⟩
  exact⟨Equiv.ext λ x=>(iR x).1,Equiv.ext λ x=>(iR x).2⟩
lemma nT {n:ℕ} (d:Fin (n+1)) :
 f9 (cG d) (cG d) :=by
 intro a b
 simp only[cG,Equiv.coe_fn_mk]
 constructor
 ·rintro (rfl | rfl)
  ·exact Or.inl rfl
  ·exact Or.inr (by abel)
 ·rintro (h | h)
  ·exact Or.inl (Js h)
  ·exact Or.inr (Js (by rw[h];abel))
lemma nR {n:ℕ} (d:Fin (n+1)) :
 f9 (cE d) (cE (d-1)) :=by
 intro a b
 simp only[cE,Equiv.coe_fn_mk]
 constructor
 ·rintro (rfl | rfl)
  ·exact Or.inr (by abel)
  ·exact Or.inl (by abel)
 ·rintro (h | h)
  ·right
   have ha:a=d-(d-a) :=by abel
   rw[ha,h];abel
  ·left
   have ha:a=d-(d-a) :=by abel
   rw[ha,h];abel
def eF {n:ℕ} (hn:n≠0) :
 Fin (n+1)×Bool ≃
  {p:(Fin (n+1) ≃ Fin (n+1))×(Fin (n+1) ≃ Fin (n+1))//f9 p.1 p.2} :=
 Equiv.ofBijective
  (λ q=>if q.2 then ⟨(cE q.1,cE (q.1-1)),nR q.1⟩
   else ⟨(cG q.1,cG q.1),nT q.1⟩)
  (by
   constructor
   ·rintro ⟨d₁,b₁⟩ ⟨d₂,b₂⟩ h
    have h1:=congrArg (λ x=>x.1.1 0) h
    have h2:=congrArg (λ x=>x.1.2 0) h
    cases b₁ <;> cases b₂
    ·simp[cG] at h1
     exact Prod.ext h1 rfl
    ·simp[cG,cE] at h1 h2
     subst h1
     exfalso
     exact cp hn (d₁-1) (by rw[sub_add_cancel];exact h2)
    ·simp[cG,cE] at h1 h2
     subst h1
     exfalso
     exact cp hn (d₁-1) (by rw[sub_add_cancel];exact h2.symm)
    ·simp[cE] at h1
     exact Prod.ext h1 rfl
   ·rintro ⟨⟨π_r,bh⟩,hc⟩
    rcases nh hn hc with ⟨hr,xN⟩ | ⟨hr,xN⟩
    ·exact⟨(π_r 0,false),Subtype.ext (Prod.ext hr.symm xN.symm)⟩
    ·exact⟨(π_r 0,true),Subtype.ext (Prod.ext hr.symm xN.symm)⟩)
lemma pe {k:ℕ} (i:Fin k) :
 (∑π_r:Fin (i.val+1) ≃ Fin (i.val+1),
  ∑bh:Fin (i.val+1) ≃ Fin (i.val+1),
   dj i.val π_r bh)=(bO i:ℝ) :=by
 by_cases hi:i.val=0
 ·have xA:∀π:Fin (i.val+1) ≃ Fin (i.val+1),π=Equiv.refl _:=by
   intro π
   apply Equiv.ext
   intro x
   have hx:x=0:=Fin.ext (by omega)
   have hy:π x=0:=Fin.ext (by omega)
   exact hy.trans hx.symm
  rw[Finset.sum_eq_single_of_mem (Equiv.refl _) (Finset.mem_univ _)
   (λ π _ lN=>(lN (xA π)).elim)]
  rw[Finset.sum_eq_single_of_mem (Equiv.refl _) (Finset.mem_univ _)
   (λ π _ lN=>(lN (xA π)).elim)]
  have EI:dj i.val (Equiv.refl _) (Equiv.refl _)=2:=by
   unfold dj
   have h0:(0:Fin (i.val+1))∈(Gy:Finset (Fin (i.val+1))) :=Finset.mem_univ _
   rw[HI (0:Fin (i.val+1)) h0
    (λ a _ ha=>(ha (Fin.ext (by omega))).elim)]
   rw[HI (0:Fin (i.val+1)) h0
    (λ b _ hb=>(hb (Fin.ext (by omega))).elim)]
   simp[dw,dx,hi,mB]
  rw[EI]
  simp[bO,hi]
 ·simp_rw [l9 hi]
  let P:Finset (Fin (i.val+1) ≃ Fin (i.val+1)) :=Gy
  change (∑x∈P,∑y∈P,if f9 x y then (1:ℝ) else 0)= _
  rw[←Finset.sum_product']
  rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have uc:((P×ˢ P).filter (λ p=>f9 p.1 p.2)).card=
   (Gy:Finset (Fin (i.val+1)×Bool)).card:=by
   symm
   refine Finset.card_bij (λ q _=>(eF hi q).1) ?_ ?_ ?_
   ·intro q _
    exact Finset.mem_filter.mpr
     ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,(eF hi q).2⟩
   ·intro Ed _ Ec _ h
    exact(eF hi).injective (Subtype.ext h)
   ·intro p hp
    refine⟨(eF hi).symm ⟨p,(Finset.mem_filter.mp hp).2⟩,Finset.mem_univ _,?_⟩
    exact congrArg Subtype.val ((eF hi).apply_symm_apply _)
  rw[uc]
  simp only[Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
   Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
   Nat.cast_ofNat,bO,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_add,
   NNReal.coe_natCast,NNReal.coe_one]
  ring
lemma m9 {k j:ℕ} {w:Fin j→aI k} {i:Fin k} {t l:Fin j}
 (ht:t∈aF i w) (hl:l∈(aF i w).erase t) :
 aS (aM w t l)=aS w+4*(i.val+1) :=by
 have fB:l≠t:=(GO.mp hl).1
 have wF:w t=some ⟨i, ∅⟩:=bI.mp ht
 have wG:w l=some ⟨i, ∅⟩:=bI.mp (GO.mp hl).2
 have Fk:bg (w t)=2*(i.val+1) :=by rw[wF];simp[bg]
 have Fj:bg (w l)=2*(i.val+1) :=by rw[wG];simp[bg]
 have CA:bg (fh (w t))=4*(i.val+1) :=by
  rw[wF];simp only[fh,bg,Finset.card_univ,c6,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_bool];omega
 have Cz:bg (fh (w l))=4*(i.val+1) :=by
  rw[wG];simp only[fh,bg,Finset.card_univ,c6,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_bool];omega
 unfold aS
 rw[←Finset.add_sum_erase _ _ (Finset.mem_univ t),
  ←Finset.add_sum_erase _ _ (GO.mpr ⟨fB,Finset.mem_univ l⟩)]
 conv_rhs=>
  rw[←Finset.add_sum_erase _ _ (Finset.mem_univ t),
   ←Finset.add_sum_erase _ _ (GO.mpr ⟨fB,Finset.mem_univ l⟩)]
 have vI:
  (∑u∈(Gy.erase t).erase l,bg (aM w t l u))=
  ∑u∈(Gy.erase t).erase l,bg (w u) :=by
  refine GJ rfl λ u hu=> ?_
  have Ew:u≠l:=(GO.mp hu).1
  have Eu:u≠t:=(GO.mp (GO.mp hu).2).1
  simp[aM,Ew,Eu]
 rw[vI]
 have EB:aM w t l t=fh (w t) :=by simp[aM]
 have ED:aM w t l l=fh (w l) :=by simp[aM]
 rw[EB,ED,CA,Cz,Fk,Fj]
 omega
lemma eA {k:ℕ} {w:aI k} {i:Fin k} (hw:w=some ⟨i, ∅⟩)
 {R C:Fin (aj w)→Prop} (hR:∀x,¬R x) (hC:∀x,¬C x) :
 iA w R C:=by
 subst hw
 exact Or.inl ⟨rfl,λ x=>⟨hR x,hC x⟩⟩
theorem lD:oA:=by
 intro k j w _hw i t l ht hl
 have fB:l≠t:=(GO.mp hl).1
 have wF:w t=some ⟨i, ∅⟩:=bI.mp ht
 have wG:w l=some ⟨i, ∅⟩:=bI.mp (GO.mp hl).2
 let et:Fin (i.val+1) ≃ Fin (aj (w t)) :=finCongr (by rw[wF];rfl)
 let el:Fin (i.val+1) ≃ Fin (aj (w l)) :=finCongr (by rw[wG];rfl)
 have Bp:aS (aM w t l)=aS w+4*(i.val+1) :=
  m9 ht hl
 rw[oU w t l]
 unfold gI
 have wW (r:Setoid (ax w)) (hr:¬bD t l r) :
  (∑s:Setoid (ax w),bm w t l r s)=0:=by
  refine Finset.sum_eq_zero λ s _=> ?_
  unfold bm
  exact if_neg λ h=>hr ⟨h.1.2.1,λ x=>(h.2 x).1⟩
 have wV (r s:Setoid (ax w)) (hs:¬bD t l s) :
  bm w t l r s=0:=by
  unfold bm
  exact if_neg λ h=>hs ⟨h.1.2.2.1,λ x=>(h.2 x).2⟩
 rw[←Finset.sum_subset (I8 (bD t l) Gy)
  (λ r _ hr=>wW r λ h=>hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]
 rw[Finset.sum_subtype _ (p:=bD t l) (by simp)]
 have tD (r:{r:Setoid (ax w)//bD t l r}) :
  (∑s:Setoid (ax w),bm w t l r.1 s)=
   ∑s:{s:Setoid (ax w)//bD t l s},bm w t l r.1 s.1:=by
  rw[←Finset.sum_subset (I8 (bD t l) Gy)
   (λ s _ hs=>wV r.1 s λ h=>hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]
  exact Finset.sum_subtype _ (p:=bD t l) (by simp) _
 simp_rw [tD]
 rw[←(eH fB et el).symm.sum_comp]
 simp_rw [←(eH fB et el).symm.sum_comp]
 rw[Fintype.sum_prod_type]
 simp_rw [Fintype.sum_prod_type]
 have iR (au:{au:Setoid (ax w)//bk t l au})
  (s₀:{s₀:Setoid (ax w)//bk t l s₀})
  (π_r bh:Fin (i.val+1) ≃ Fin (i.val+1)) :
  bm w t l ((eH fB et el).symm (au,π_r)).1
   ((eH fB et el).symm (s₀,bh)).1=
  if cm w t l au.1 s₀.1 then
   dj i.val π_r bh*bR w t l au.1 s₀.1
  else 0:=by
  change bm w t l (aG t l fB et el π_r au.1)
   (aG t l fB et el bh s₀.1)= _
  let r:=aG t l fB et el π_r au.1
  let s:=aG t l fB et el bh s₀.1
  have zP:bD t l r:=eb fB et el π_r au.2
  have hs_m:bD t l s:=eb fB et el bh s₀.2
  have Ao:
   ((aS w=2*(aA r+aA s)∧cb w r s)∧
    (∀x,cR r t l x∧cR s t l x))↔
   cm w t l au.1 s₀.1:=by
   have F9:aA au.1=aA r+(i.val+1) :=n8 fB et el π_r au.2
   have B0:aA s₀.1=aA s+(i.val+1) :=n8 fB et el bh s₀.2
   have vU:aS w=2*(aA r+aA s)↔
    aS (aM w t l)=2*(aA au.1+aA s₀.1) :=by
    omega
   have sF:cb w r s↔
    ∀u,u≠t→u≠l→iA (w u) (λ x=>aK au.1 ⟨u,x⟩) (λ x=>aK s₀.1 ⟨u,x⟩) :=by
    unfold cb
    have Bh:iA (w t) (λ x=>aK r ⟨t,x⟩) (λ x=>aK s ⟨t,x⟩) :=
     eA wF
      (iN fB et el π_r au.1)
      (iN fB et el bh s₀.1)
    have ze:iA (w l) (λ y=>aK r ⟨l,y⟩) (λ y=>aK s ⟨l,y⟩) :=
     eA wG
      (iO fB et el π_r au.1)
      (iO fB et el bh s₀.1)
    have zS (u:Fin j) (lL:u≠t) (lM:u≠l) :
     iA (w u) (λ x=>aK r ⟨u,x⟩) (λ x=>aK s ⟨u,x⟩)↔
      iA (w u) (λ x=>aK au.1 ⟨u,x⟩) (λ x=>aK s₀.1 ⟨u,x⟩) :=by
     have eR:(λ x=>aK r ⟨u,x⟩)=(λ x=>aK au.1 ⟨u,x⟩) :=
      funext λ x=>propext (gD fB et el π_r au.2 lL lM x)
     have eS:(λ x=>aK s ⟨u,x⟩)=(λ x=>aK s₀.1 ⟨u,x⟩) :=
      funext λ x=>propext (gD fB et el bh s₀.2 lL lM x)
     rw[eR,eS]
    constructor
    ·intro h u lL lM
     exact(zS u lL lM).mp (h.2.2 u)
    ·intro h
     refine⟨zP.1,hs_m.1,λ u=> ?_⟩
     by_cases lL:u=t
     ·subst lL;exact Bh
     ·by_cases lM:u=l
      ·subst lM;exact ze
      ·exact(zS u lL lM).mpr (h u lL lM)
   unfold cm
   constructor
   ·intro h
    exact⟨vU.mp h.1.1,au.2.1,s₀.2.1,
     λ x=>⟨au.2.2.1 x,s₀.2.2.1 x⟩,
     λ y=>⟨au.2.2.2 y,s₀.2.2.2 y⟩,
     sF.mp h.1.2⟩
   ·intro h
    exact⟨⟨vU.mpr h.1,sF.mpr h.2.2.2.2.2⟩,
     λ x=>⟨zP.2 x,hs_m.2 x⟩⟩
  unfold bm
  rw[if_congr Ao rfl rfl]
  split_ifs with h
  ·exact qj ht hl au.2 s₀.2 π_r bh
  ·rfl
 simp_rw [iR]
 have zG (au:{au:Setoid (ax w)//bk t l au}) :
  (∑π_r:Fin (i.val+1) ≃ Fin (i.val+1),
   ∑s₀:{s₀:Setoid (ax w)//bk t l s₀},
    ∑bh:Fin (i.val+1) ≃ Fin (i.val+1),
     if cm w t l au.1 s₀.1 then
      dj i.val π_r bh*bR w t l au.1 s₀.1
     else 0)=
  ∑s₀:{s₀:Setoid (ax w)//bk t l s₀},
   if cm w t l au.1 s₀.1 then
    (bO i:ℝ)*bR w t l au.1 s₀.1
   else 0:=by
  rw[IT]
  refine GJ rfl λ s₀ _=> ?_
  by_cases h:cm w t l au.1 s₀.1
  ·simp only[h, ↓reduceIte,←Finset.sum_mul,pe]
  ·simp[h]
 simp_rw [zG]
 have vH:
  (∑au:Setoid (ax w),∑s₀:Setoid (ax w),
   if cm w t l au s₀ then bR w t l au s₀ else 0)=
  ∑au:{au:Setoid (ax w)//bk t l au},
   ∑s₀:{s₀:Setoid (ax w)//bk t l s₀},
    if cm w t l au.1 s₀.1 then bR w t l au.1 s₀.1 else 0:=by
  have Ei (au:Setoid (ax w)) (hr:¬bk t l au) :
   (∑s₀:Setoid (ax w),
    if cm w t l au s₀ then bR w t l au s₀ else 0)=0:=by
   refine Finset.sum_eq_zero λ s₀ _=> ?_
   exact if_neg λ h=>hr ⟨h.2.1,λ x=>(h.2.2.2.1 x).1,λ y=>(h.2.2.2.2.1 y).1⟩
  have Eh (au s₀:Setoid (ax w)) (hs:¬bk t l s₀) :
   (if cm w t l au s₀ then bR w t l au s₀ else 0)=0:=
   if_neg λ h=>hs ⟨h.2.2.1,λ x=>(h.2.2.2.1 x).2,λ y=>(h.2.2.2.2.1 y).2⟩
  rw[←Finset.sum_subset (I8 (bk t l) Gy)
   (λ au _ hr=>Ei au λ h=>hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]
  rw[Finset.sum_subtype _ (p:=bk t l) (by simp)]
  refine GJ rfl λ au _=> ?_
  rw[←Finset.sum_subset (I8 (bk t l) Gy)
   (λ s₀ _ hs=>Eh au.1 s₀ λ h=>hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]
  exact Finset.sum_subtype _ (p:=bk t l) (by simp) _
 rw[vH,Finset.mul_sum]
 refine GJ rfl λ au _=> ?_
 rw[Finset.mul_sum]
 refine GJ rfl λ s₀ _=> ?_
 split_ifs <;> ring
end FixedPartner
end DiagramCounting
section Variational
end Variational
theorem kt
 (vR:∀(U V:El ℝ),GB U→ GB V→
  ∀a b:ℝ,0 < a→0 < b→phiRS U V a b=0→∀M:ℕ→ℕ,
   Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a)→
    Gz (λ n:ℕ=>ef U V b n (M n)/n) atTop (𝓝 0)) :
 type_of% @OMA.S_arxiv_1802_07309.main:=by
 apply gJ vR
 intro U V hu hv a b ha hb _ M hm
 exact ng hu hv ha hb M hm
  (nH hu hv ha (nV (nB lD) a b ha hb))
end OMA.Rectangular
namespace OMA.FreeEnergyHJ
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
section GaussianIBP
lemma cB (z:ℝ) :
 HasDerivAt (Gr 0 1) (-z*Gr 0 1 z) z:=by
 have CD:Gr 0 1=λ x:ℝ=>(√(2*Real.pi))⁻¹*Gs (-(x^2)/2) :=by
  ext x
  simp[gaussianPDFReal_def]
 rw[CD]
 have h1:HasDerivAt (λ x:ℝ=> -(x^2)/2) (-z) z:=by
  have zb:HasDerivAt (λ x:ℝ=>x^2) (2*z) z:=by
   simpa using hasDerivAt_pow 2 z
  have w9:=zb.neg.div_const 2
  have jO: -(2*z)/2= -z:=by ring
  rwa [jO] at w9
 have h2:=(h1.exp).const_mul (√(2*Real.pi))⁻¹
 have jO:(√(2*Real.pi))⁻¹*(Gs (-(z^2)/2)* -z)=
  -z*((√(2*Real.pi))⁻¹*Gs (-(z^2)/2)) :=by ring
 rwa [jO] at h2
lemma aR {f:ℝ→ℝ} :
 qu f (Gq 0 1)↔qu (λ z=>Gr 0 1 z*f z) volume:=by
 rw[Hc 0 Ic,IW
  (Ie 0 1).aemeasurable (GK _ λ _=>gaussianPDF_lt_top)]
 simp[gaussianPDF,smul_eq_mul,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)]
lemma m8 {f f' :ℝ→ℝ}
 (hd:∀z,HasDerivAt f (f' z) z)
 (hf:qu f (Gq 0 1))
 (BN:qu (λ z=>z*f z) (Gq 0 1))
 (Cw:qu f' (Gq 0 1)) :
 ∫z,z*f z∂(Gq 0 1)=∫z,f' z∂(Gq 0 1) :=by
 have h1:qu (λ z=>Gr 0 1 z*f z) volume:=
  aR.mp hf
 have h2:qu (λ z=>Gr 0 1 z*(z*f z)) volume:=
  aR.mp BN
 have h3:qu (λ z=>Gr 0 1 z*f' z) volume:=
  aR.mp Cw
 have tG:∀z,HasDerivAt (λ x=>Gr 0 1 x*f x)
  (Gr 0 1 z*f' z-Gr 0 1 z*(z*f z)) z:=by
  intro z
  have h:=(cB z).mul (hd z)
  have jO: -z*Gr 0 1 z*f z+Gr 0 1 z*f' z=
   Gr 0 1 z*f' z-Gr 0 1 z*(z*f z) :=by ring
  rwa [jO] at h
 have kQ:=IX tG (h3.sub h2) h1
 rw[G7 h3 h2] at kQ
 rw[HW Ic,
  HW Ic]
 simp only[smul_eq_mul]
 linarith
end GaussianIBP
section EfronStein
lemma cZ {α:Type*} [MeasurableSpace α] {μ:El α}
 [dP μ] {f:α→ℝ} (fT:qu (λ x=>f x^2) μ)
 (m0:qu f μ) (c:ℝ) :
 ∫x,(f x-c)^2∂μ=(∫x,f x^2∂μ)-2*c*(∫x,f x∂μ)+c^2:=by
 have cQ:∀x,(f x-c)^2=f x^2-(2*c)*f x+c^2:=λ x=>by ring
 simp_rw [cQ]
 have h1:qu (λ x=>(2*c)*f x) μ:=m0.const_mul (2*c)
 have h2:qu (λ x=>f x^2-(2*c)*f x) μ:=fT.sub h1
 rw[GW h2 (GN (c^2)),G7 fT h1,
  integral_const_mul,integral_const]
 simp[Measure.real_def]
lemma cN {α:Type*} [MeasurableSpace α] {μ:El α}
 [IsFiniteMeasure μ] {f:α→ℝ} (fT:qu (λ x=>f x^2) μ)
 (m0:qu f μ) (c:ℝ) :
 qu (λ x=>(f x-c)^2) μ:=by
 have cQ:(λ x=>(f x-c)^2)=λ x=>f x^2-(2*c)*f x+c^2:=by
  ext x;ring
 rw[cQ]
 exact(fT.sub (m0.const_mul (2*c))).add (GN (c^2))
lemma fM {α:Type*} [MeasurableSpace α] {μ:El α}
 [dP μ] {f:α→ℝ} (fT:qu (λ x=>f x^2) μ)
 (m0:qu f μ) :
 ∫x,(f x-∫y,f y∂μ)^2∂μ=(∫x,f x^2∂μ)-(∫y,f y∂μ)^2:=by
 rw[cZ fT m0]
 ring
lemma dG {α:Type*} [MeasurableSpace α] {μ:El α}
 [dP μ] {f:α→ℝ} (fT:qu (λ x=>f x^2) μ)
 (m0:qu f μ) :
 ∫x,(f x-∫y,f y∂μ)^2∂μ=
  (1/2)*∫x,∫y,(f x-f y)^2∂μ∂μ:=by
 rw[fM fT m0]
 have mf:∀x,∫y,(f x-f y)^2∂μ=
  f x^2-(2*∫y,f y∂μ)*f x+∫y,f y^2∂μ:=by
  intro x
  have Ch:∀y,(f x-f y)^2=(f y-f x)^2:=λ y=>by ring
  simp_rw [Ch]
  rw[cZ fT m0 (f x)]
  ring
 simp_rw [mf]
 have h1:qu (λ x=>(2*∫y,f y∂μ)*f x) μ:=m0.const_mul _
 have h2:qu (λ x=>f x^2-(2*∫y,f y∂μ)*f x) μ:=fT.sub h1
 rw[GW h2 (GN _),G7 fT h1,
  integral_const_mul,integral_const]
 simp only[Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]
 ring
lemma bF {α:Type*} [MeasurableSpace α] {μ:El α}
 [dP μ] {f:α→ℝ} (fT:qu (λ x=>f x^2) μ)
 (m0:qu f μ) :
 (∫x,f x∂μ)^2≤∫x,f x^2∂μ:=by
 have yj:0≤∫x,(f x-∫y,f y∂μ)^2∂μ:=Hq λ x=>sq_nonneg _
 rw[fM fT m0] at yj
 linarith
lemma cS {α:Type*} [MeasurableSpace α] {μ:El α}
 [IsFiniteMeasure μ] {f:α→ℝ} (hm:AEStronglyMeasurable f μ)
 (fT:qu (λ x=>f x^2) μ) :qu f μ:=by
 have tE:qu (λ x=>f x^2+1) μ:=fT.add (GN (1:ℝ))
 refine tE.mono' hm (GK _ λ x=> ?_)
 rw[Real.norm_eq_abs]
 nlinarith[sq_nonneg (|f x| - 1),sq_abs (f x)]
lemma jU {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
 {μ:El α} {ν:El β} [dP μ] [dP ν]
 {f:α×β→ℝ} (hm:AEStronglyMeasurable f (μ.prod ν))
 (fT:qu (λ p=>f p^2) (μ.prod ν)) :
 ∫p,(f p-∫q,f q∂(μ.prod ν))^2∂(μ.prod ν)=
  (∫x,∫y,(f (x,y)-∫y',f (x,y')∂ν)^2∂ν∂μ)+
  ∫x,((∫y,f (x,y)∂ν)-∫q,f q∂(μ.prod ν))^2∂μ:=by
 have m0:qu f (μ.prod ν) :=cS hm fT
 set m:=∫q,f q∂(μ.prod ν)
 let g:α→ℝ:=λ x=>∫y,f (x,y)∂ν
 have vf:qu g μ:=m0.integral_prod_left
 have qx:qu (λ x=>g x^2) μ:=by
  refine fT.integral_prod_left.mono' (vf.aestronglyMeasurable.pow 2) ?_
  filter_upwards [fT.prod_right_ae,m0.prod_right_ae] with x s4 uL
  rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact bF s4 uL
 have h1:qu (λ p=>(f p-m)^2) (μ.prod ν) :=cN fT m0 m
 rw[G9 _ h1]
 have iR:∀ᵐ x∂μ,∫y,(f (x,y)-m)^2∂ν=
  (∫y,(f (x,y)-g x)^2∂ν)+(g x-m)^2:=by
  filter_upwards [fT.prod_right_ae,m0.prod_right_ae] with x s4 uL
  rw[cZ s4 uL m,fM s4 uL]
  change (∫y,f (x,y)^2∂ν)-2*m*g x+m^2=
   ((∫y,f (x,y)^2∂ν)-g x^2)+(g x-m)^2
  ring
 rw[GQ iR]
 have vN:qu (λ x=>(g x-m)^2) μ:=cN qx vf m
 have yw:qu (λ x=>∫y,(f (x,y)-g x)^2∂ν) μ:=by
  have cQ:∀ᵐ x∂μ,(∫y,(f (x,y)-m)^2∂ν)-(g x-m)^2=
   ∫y,(f (x,y)-g x)^2∂ν:=by
   filter_upwards [iR] with x hx;linarith
  exact(h1.integral_prod_left.sub vN).congr cQ
 exact GW yw vN
lemma b7 {ι α:Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
 (μ:ι→El α) [∀i,dP (μ i)] (i:ι) :
 qv (λ p:(ι→α)×α=>Gv p.1 i p.2)
  ((GG μ).prod (μ i)) (GG μ) :=by
 have hm:Measurable (λ p:(ι→α)×α=>Gv p.1 i p.2) :=by
  refine Hf _ λ j=> ?_
  by_cases h:j=i
  ·subst h;simp only[Function.update_self];exact GZ
  ·simp only[Function.update_of_ne h];exact(GS j).comp GR
 refine⟨hm,(Jb λ s hs=> ?_).symm⟩
 rw[H8 hm (HZ hs)]
 have vJ:(λ p:(ι→α)×α=>Gv p.1 i p.2) ⁻¹' (Set.univ.pi s)=
  (Set.univ.pi (Gv s i Set.univ))×ˢ (s i) :=by
  ext ⟨x,z⟩
  simp only[Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
  constructor
  ·intro h
   refine⟨λ j=> ?_,by simpa using h i⟩
   by_cases hj:j=i
   ·subst hj;simp
   ·simpa[hj] using h j
  ·rintro ⟨hx,hz⟩ j
   by_cases hj:j=i
   ·subst hj;simpa using hz
   ·simpa[hj] using hx j
 rw[vJ,Measure.prod_prod,Measure.pi_pi]
 rw[←HG Gy (λ j=>μ j (Gv s i Set.univ j)) (Finset.mem_univ i),
  Function.update_self,measure_univ,one_mul,mul_comm,
  ←HG Gy (λ j=>μ j (s j)) (Finset.mem_univ i)]
 congr 1
 refine GX rfl λ j hj=> ?_
 rw[Function.update_of_ne (GO.mp hj).1]
lemma kd {α:Type*} [MeasurableSpace α] :
 ∀(n:ℕ) (μ:Fin n→El α) [∀i,dP (μ i)]
  (f:(Fin n→α)→ℝ),
  Measurable f→ qu (λ x=>f x^2) (GG μ)→
  ∫x,(f x-∫y,f y∂(GG μ))^2∂(GG μ)≤
   (1/2)*∑i:Fin n,∫x,∫z,(f x-f (Gv x i z))^2
    ∂(μ i)∂(GG μ)
 | 0,μ,_,f,_,_=>by
  have yF:∀x y:Fin 0→α,f x=f y:=λ x y=>congrArg f (Subsingleton.elim x y)
  have lO:∀x:Fin 0→α,f x=∫y,f y∂(GG μ) :=by
   intro x
   rw[GQ (GK _ λ y=>(yF x y).symm),integral_const]
   simp[Measure.real_def]
  have h0:∫x,(f x-∫y,f y∂(GG μ))^2∂(GG μ)=0:=by
   have hz:∀x:Fin 0→α,(f x-∫y,f y∂(GG μ))^2=0:=by
    intro x;rw[lO x,sub_self,zero_pow two_ne_zero]
   simp_rw [hz];exact integral_zero _ _
  simp[h0]
 | n+1,μ,hprob,f,hf,fT=>by
  let e:=MeasurableEquiv.piFinSuccAbove (λ _:Fin (n+1)=>α) (0:Fin (n+1))
  let fb:=μ 0
  let gK:El (Fin n→α) :=GG (λ i:Fin n=>μ i.succ)
  have mW:qv e (GG μ) (fb.prod gK) :=
   measurePreserving_piFinSuccAbove μ 0
  let G:(Fin n→α)×α→ℝ:=λ p=>f (e.symm (p.2,p.1))
  have ui:Measurable G:=hf.comp (e.symm.measurable.comp Jf)
  let eE:(Fin (n+1)→α) ≃ᵐ (Fin n→α)×α:=e.trans MeasurableEquiv.prodComm
  have rL:qv eE (GG μ) (gK.prod fb) :=
   Hz.comp mW
  have sH:∀p:(Fin n→α)×α,eE.symm p=e.symm (p.2,p.1) :=λ _=>rfl
  have pV:∀x,G (eE x)=f x:=λ x=>by
   change f (e.symm ((eE x).2,(eE x).1))=f x
   rw[←sH];simp
  have wJ:qu (λ p=>G p^2) (gK.prod fb) :=by
   have Ck:AEStronglyMeasurable (λ p=>G p^2) ((GG μ).map eE) :=
    (ui.pow_const 2).aestronglyMeasurable
   rw[←rL.map_eq,Hj Ck rL.measurable.aemeasurable]
   exact fT.congr (GK _ λ x=>by simp[pV x])
  have AT:qu G (gK.prod fb) :=cS ui.aestronglyMeasurable wJ
  set mG:=∫q,G q∂(gK.prod fb)
  have yo:∫y,f y∂(GG μ)=mG:=by
   dsimp only[mG]
   rw[←rL.map_eq,integral_map rL.measurable.aemeasurable ui.aestronglyMeasurable]
   exact GQ (GK _ λ x=>(pV x).symm)
  have zA:∫x,(f x-∫y,f y∂(GG μ))^2∂(GG μ)=
   ∫p,(G p-mG)^2∂(gK.prod fb) :=by
   rw[yo]
   have BR:AEStronglyMeasurable (λ p=>(G p-mG)^2) ((GG μ).map eE) :=
    ((ui.sub GU).pow_const 2).aestronglyMeasurable
   rw[←rL.map_eq,integral_map rL.measurable.aemeasurable BR]
   exact GQ (GK _ λ x=>by simp[pV x])
  rw[zA,jU ui.aestronglyMeasurable wJ]
  have x5:(∫x',∫z0,(G (x',z0)-∫z',G (x',z')∂fb)^2∂fb∂gK)=
   (1/2)*∫x,∫z,(f x-f (Gv x 0 z))^2∂(μ 0)∂(GG μ) :=by
   have xP:∀ᵐ x'∂gK,∫z0,(G (x',z0)-∫z',G (x',z')∂fb)^2∂fb=
    (1/2)*∫z0,∫z,(G (x',z0)-G (x',z))^2∂fb∂fb:=by
    filter_upwards [wJ.prod_right_ae,AT.prod_right_ae] with x' s4 uL
    exact dG s4 uL
   rw[GQ xP,integral_const_mul]
   congr 1
   have Bk:Measurable (λ p:(Fin n→α)×α=>∫z,(G p-G (p.1,z))^2∂fb) :=by
    have hq:Measurable (λ q:((Fin n→α)×α)×α=>(G q.1-G (q.1.1,q.2))^2) :=
     ((ui.comp GR).sub
      (ui.comp ((GR.comp GR).prodMk GZ))).pow_const 2
    exact hq.stronglyMeasurable.integral_prod_right'.measurable
   have yp:∫x,∫z,(f x-f (Gv x 0 z))^2∂(μ 0)∂(GG μ)=
    ∫p,∫z,(G p-G (p.1,z))^2∂fb∂(gK.prod fb) :=by
    rw[←rL.map_eq,integral_map rL.measurable.aemeasurable Bk.aestronglyMeasurable]
    refine GQ (GK _ λ x=> ?_)
    refine GQ (GK _ λ z=> ?_)
    have j9:e.symm (z,(e x).2)=Gv x 0 z:=by
     ext j
     refine Fin.cases ?_ ?_ j
     ·simp[e]
     ·intro i;simp[e,Fin.tail]
    change (f x-f (Gv x 0 z))^2=(G (eE x)-G ((eE x).1,z))^2
    rw[pV x]
    congr 2
    change f (Gv x 0 z)=f (e.symm (z,(e x).2))
    rw[j9]
   rw[yp]
   have z9:qu (λ p:(Fin n→α)×α=>∫z,(G p-G (p.1,z))^2∂fb) (gK.prod fb) :=by
    have AH:∀ᵐ p∂(gK.prod fb),qu (λ z=>G (p.1,z)^2) fb:=
     (G5 (μ:=gK) (ν:=fb)).quasiMeasurePreserving.ae wJ.prod_right_ae
    have uS:∀ᵐ p∂(gK.prod fb),
     ‖∫z,(G p-G (p.1,z))^2∂fb‖ ≤2*G p^2+2*∫z,G (p.1,z)^2∂fb:=by
     filter_upwards [AH] with p Bi
     rw[Real.norm_eq_abs,abs_of_nonneg (Hq λ _=>sq_nonneg _)]
     have h1:qu (λ z=>2*G (p.1,z)^2) fb:=Bi.const_mul 2
     have h2:qu (λ z=>2*G p^2+2*G (p.1,z)^2) fb:=
      (GN _).add h1
     calc
      ∫z,(G p-G (p.1,z))^2∂fb
      ≤∫z,(2*G p^2+2*G (p.1,z)^2)∂fb:=by
       refine HN (GK _ λ _=>sq_nonneg _) h2 (GK _ λ z=> ?_)
       nlinarith[sq_nonneg (G p+G (p.1,z))]
      _=2*G p^2+2*∫z,G (p.1,z)^2∂fb:=by
       rw[GW (GN _) h1,integral_const,integral_const_mul]
       simp[Measure.real_def]
    have yx:qu (λ p:(Fin n→α)×α=>∫z,G (p.1,z)^2∂fb) (gK.prod fb) :=
     wJ.integral_prod_left.comp_fst fb
    have tE:qu (λ p:(Fin n→α)×α=>
     2*G p^2+2*∫z,G (p.1,z)^2∂fb) (gK.prod fb) :=
     (wJ.const_mul 2).add (yx.const_mul 2)
    exact tE.mono' Bk.aestronglyMeasurable uS
   exact(G9 _ z9).symm
  let g:(Fin n→α)→ℝ:=λ x'=>∫z0,G (x',z0)∂fb
  have vQ:Measurable g:=ui.stronglyMeasurable.integral_prod_right'.measurable
  have qx:qu (λ x'=>g x'^2) gK:=by
   refine wJ.integral_prod_left.mono' (vQ.pow_const 2).aestronglyMeasurable ?_
   filter_upwards [wJ.prod_right_ae,AT.prod_right_ae] with x' s4 uL
   rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
   exact bF s4 uL
  have w7:∫q,G q∂(gK.prod fb)=∫y',g y'∂gK:=G9 _ AT
  have EY:=kd n (λ i:Fin n=>μ i.succ) g vQ qx
  rw[x5,w7,Fin.sum_univ_succ,mul_add]
  gcongr
  refine EY.trans ?_
  rw[Finset.mul_sum,Finset.mul_sum]
  refine G0 λ i _=> ?_
  gcongr
  have jP:qv (λ p:(Fin n→α)×α=>Gv p.1 i p.2)
   (gK.prod (μ i.succ)) gK:=
   b7 (λ k:Fin n=>μ k.succ) i
  let D:((Fin n→α)×α)×α→ℝ:=λ q=>
   (G (q.1.1,q.2)-G (Gv q.1.1 i q.1.2,q.2))^2
  have C8:Measurable D:=by
   have h1:Measurable (λ q:((Fin n→α)×α)×α=>G (q.1.1,q.2)) :=
    ui.comp ((GR.comp GR).prodMk GZ)
   have h2:Measurable (λ q:((Fin n→α)×α)×α=>G (Gv q.1.1 i q.1.2,q.2)) :=
    ui.comp ((jP.measurable.comp GR).prodMk GZ)
   exact(h1.sub h2).pow_const 2
  have lQ:qu D ((gK.prod (μ i.succ)).prod fb) :=by
   have h1:qu (λ q:((Fin n→α)×α)×α=>G (q.1.1,q.2)^2)
    ((gK.prod (μ i.succ)).prod fb) :=by
    have oo:qv (λ q:((Fin n→α)×α)×α=>(q.1.1,q.2))
     ((gK.prod (μ i.succ)).prod fb) (gK.prod fb) :=
     (G5 (μ:=gK) (ν:=μ i.succ)).prod (MeasurePreserving.id fb)
    have pJ:=wJ
    rw[←oo.map_eq,Hj (ui.pow_const 2).aestronglyMeasurable
     oo.measurable.aemeasurable] at pJ
    exact pJ
   have h2:qu (λ q:((Fin n→α)×α)×α=>G (Gv q.1.1 i q.1.2,q.2)^2)
    ((gK.prod (μ i.succ)).prod fb) :=by
    have zX:qv (λ q:((Fin n→α)×α)×α=>(Gv q.1.1 i q.1.2,q.2))
     ((gK.prod (μ i.succ)).prod fb) (gK.prod fb) :=
     jP.prod (MeasurePreserving.id fb)
    have pJ:=wJ
    rw[←zX.map_eq,Hj (ui.pow_const 2).aestronglyMeasurable
     zX.measurable.aemeasurable] at pJ
    exact pJ
   have tE:qu (λ q:((Fin n→α)×α)×α=>
    2*G (q.1.1,q.2)^2+2*G (Gv q.1.1 i q.1.2,q.2)^2)
    ((gK.prod (μ i.succ)).prod fb) :=(h1.const_mul 2).add (h2.const_mul 2)
   refine tE.mono' C8.aestronglyMeasurable (GK _ λ q=> ?_)
   rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
   change (G (q.1.1,q.2)-G (Gv q.1.1 i q.1.2,q.2))^2≤
    2*G (q.1.1,q.2)^2+2*G (Gv q.1.1 i q.1.2,q.2)^2
   nlinarith[sq_nonneg (G (q.1.1,q.2)+G (Gv q.1.1 i q.1.2,q.2))]
  have sJ:qu (λ p:(Fin n→α)×α=>(g p.1-g (Gv p.1 i p.2))^2)
   (gK.prod (μ i.succ)) :=by
   have h1:qu (λ p:(Fin n→α)×α=>g p.1^2) (gK.prod (μ i.succ)) :=
    qx.comp_fst (μ i.succ)
   have h2:qu (λ p:(Fin n→α)×α=>g (Gv p.1 i p.2)^2)
    (gK.prod (μ i.succ)) :=by
    have pJ:=qx
    rw[←jP.map_eq,Hj (vQ.pow_const 2).aestronglyMeasurable
     jP.measurable.aemeasurable] at pJ
    exact pJ
   have tE:qu (λ p:(Fin n→α)×α=>
    2*g p.1^2+2*g (Gv p.1 i p.2)^2) (gK.prod (μ i.succ)) :=
    (h1.const_mul 2).add (h2.const_mul 2)
   refine tE.mono'
    (((vQ.comp GR).sub (vQ.comp jP.measurable)).pow_const 2).aestronglyMeasurable
    (GK _ λ p=> ?_)
   rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
   nlinarith[sq_nonneg (g p.1+g (Gv p.1 i p.2))]
  have rM:∀ᵐ p∂(gK.prod (μ i.succ)),
   (g p.1-g (Gv p.1 i p.2))^2≤∫z0,D (p,z0)∂fb:=by
   have yK:∀ᵐ p∂(gK.prod (μ i.succ)),qu (λ z0=>G (p.1,z0)) fb:=
    (G5 (μ:=gK) (ν:=μ i.succ)).quasiMeasurePreserving.ae AT.prod_right_ae
   have yJ:∀ᵐ p∂(gK.prod (μ i.succ)),qu (λ z0=>G (Gv p.1 i p.2,z0)) fb:=
    jP.quasiMeasurePreserving.ae AT.prod_right_ae
   filter_upwards [yK,yJ,lQ.prod_right_ae] with p DJ Bi EK
   have cQ:g p.1-g (Gv p.1 i p.2)=
    ∫z0,(G (p.1,z0)-G (Gv p.1 i p.2,z0))∂fb:=
    (G7 DJ Bi).symm
   rw[cQ]
   exact bF EK (DJ.sub Bi)
  have vE:∫x',∫z,(g x'-g (Gv x' i z))^2∂(μ i.succ)∂gK≤
   ∫p,∫z0,D (p,z0)∂fb∂(gK.prod (μ i.succ)) :=by
   rw[←G9 _ sJ]
   exact HB sJ lQ.integral_prod_left rM
  refine vE.trans_eq ?_
  rw[←G9 _ lQ]
  let assoc:((Fin n→α)×α)×α ≃ᵐ ((Fin n→α)×α)×α:=
   (MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl (Fin n→α)).prodCongr MeasurableEquiv.prodComm).trans
     MeasurableEquiv.prodAssoc.symm)
  have rQ:qv assoc ((gK.prod (μ i.succ)).prod fb) ((gK.prod fb).prod (μ i.succ)) :=by
   have h1:=G4 gK (μ i.succ) fb
   have h2:=(MeasurePreserving.id gK).prod (Hz (μ:=μ i.succ) (ν:=fb))
   have h3:=(G4 gK fb (μ i.succ)).symm
   exact h3.comp (h2.comp h1)
  have t6:qv (eE.prodCongr (MeasurableEquiv.refl α))
   ((GG μ).prod (μ i.succ)) ((gK.prod fb).prod (μ i.succ)) :=
   rL.prod (MeasurePreserving.id (μ i.succ))
  let D' :((Fin n→α)×α)×α→ℝ:=λ q=>
   (G q.1-G (Gv q.1.1 i q.2,q.1.2))^2
  have xo:Measurable D' :=by
   have h1:Measurable (λ q:((Fin n→α)×α)×α=>G q.1) :=ui.comp GR
   have h2:Measurable (λ q:((Fin n→α)×α)×α=>G (Gv q.1.1 i q.2,q.1.2)) :=
    ui.comp ((jP.measurable.comp ((GR.comp GR).prodMk GZ)).prodMk
     (GZ.comp GR))
   exact(h1.sub h2).pow_const 2
  have xS:∀q,D' (assoc q)=D q:=λ⟨⟨_,_⟩,_⟩=>rfl
  have v9:qu D' ((gK.prod fb).prod (μ i.succ)) :=by
   rw[←rQ.map_eq,Hj xo.aestronglyMeasurable rQ.measurable.aemeasurable]
   exact lQ.congr (GK _ λ q=>(xS q).symm)
  have C7:∫q,D q∂((gK.prod (μ i.succ)).prod fb)=∫q,D' q∂((gK.prod fb).prod (μ i.succ)) :=by
   rw[←rQ.map_eq,integral_map rQ.measurable.aemeasurable xo.aestronglyMeasurable]
   exact GQ (GK _ λ q=>(xS q).symm)
  rw[C7,←t6.map_eq,integral_map t6.measurable.aemeasurable xo.aestronglyMeasurable]
  have q5:∀q:(Fin (n+1)→α)×α,
   D' ((eE.prodCongr (MeasurableEquiv.refl α)) q)=
    (f q.1-f (Gv q.1 i.succ q.2))^2:=by
   rintro ⟨x,z⟩
   have h2:e.symm ((eE x).2,Gv (eE x).1 i z)=Gv x i.succ z:=by
    ext j
    refine Fin.cases ?_ ?_ j
    ·simp[e,eE,MeasurableEquiv.prodComm,(Fin.succ_ne_zero i).symm]
    ·intro k
     by_cases hk:k=i
     ·subst hk;simp[e,eE,MeasurableEquiv.prodComm]
     ·simp[e,eE,MeasurableEquiv.prodComm,hk,Fin.tail]
   change (G (eE x)-G (Gv (eE x).1 i z,(eE x).2))^2= _
   rw[pV x]
   congr 2
   change f (e.symm ((eE x).2,Gv (eE x).1 i z))= _
   rw[h2]
  have hint_f:qu (λ q:(Fin (n+1)→α)×α=>
   (f q.1-f (Gv q.1 i.succ q.2))^2) ((GG μ).prod (μ i.succ)) :=by
   rw[←t6.map_eq,Hj xo.aestronglyMeasurable t6.measurable.aemeasurable] at v9
   exact v9.congr (GK _ q5)
  rw[GQ (GK _ q5),G9 _ hint_f]
lemma p0 {ι α:Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
 (μ:ι→El α) [∀i,dP (μ i)]
 (f:(ι→α)→ℝ) (hf:Measurable f) (fT:qu (λ x=>f x^2) (GG μ)) :
 ∫x,(f x-∫y,f y∂(GG μ))^2∂(GG μ)≤
  (1/2)*∑i:ι,∫x,∫z,(f x-f (Gv x i z))^2
   ∂(μ i)∂(GG μ) :=by
 let e:ι ≃ Fin (GI ι) :=Fintype.equivFin ι
 let eqv:(Fin (GI ι)→α) ≃ᵐ (ι→α) :=
  MeasurableEquiv.piCongrLeft (λ _:ι=>α) e.symm
 have mW:qv eqv (GG (λ k=>μ (e.symm k))) (GG μ) :=
  measurePreserving_piCongrLeft μ e.symm
 let g:(Fin (GI ι)→α)→ℝ:=λ x=>f (eqv x)
 have vQ:Measurable g:=hf.comp eqv.measurable
 have qx:qu (λ x=>g x^2) (GG (λ k=>μ (e.symm k))) :=by
  have pJ:=fT
  rw[←mW.map_eq,Hj (hf.pow_const 2).aestronglyMeasurable mW.measurable.aemeasurable] at pJ
  exact pJ
 set mg:=∫y,g y∂(GG (λ k=>μ (e.symm k)))
 have lO:∫y,f y∂(GG μ)=mg:=by
  dsimp only[mg]
  rw[←mW.map_eq,integral_map mW.measurable.aemeasurable hf.aestronglyMeasurable]
 have uM:∫x,(f x-∫y,f y∂(GG μ))^2∂(GG μ)=
  ∫x,(g x-mg)^2∂(GG (λ k=>μ (e.symm k))) :=by
  rw[lO]
  have BR:AEStronglyMeasurable (λ x=>(f x-mg)^2) (GG μ) :=
   ((hf.sub GU).pow_const 2).aestronglyMeasurable
  rw[←mW.map_eq,integral_map mW.measurable.aemeasurable (mW.map_eq ▸ BR)]
 rw[uM]
 refine(kd (GI ι) (λ k=>μ (e.symm k)) g vQ qx).trans_eq ?_
 congr 1
 rw[←Equiv.sum_comp e.symm]
 refine GJ rfl λ k _=> ?_
 have hm_in:Measurable (λ x:ι→α=>∫z,(f x-f (Gv x (e.symm k) z))^2∂(μ (e.symm k))) :=by
  have hq:Measurable (λ p:(ι→α)×α=>(f p.1-f (Gv p.1 (e.symm k) p.2))^2) :=by
   have BU:=(b7 μ (e.symm k)).measurable
   exact((hf.comp GR).sub (hf.comp BU)).pow_const 2
  exact hq.stronglyMeasurable.integral_prod_right'.measurable
 rw[←mW.map_eq,integral_map mW.measurable.aemeasurable hm_in.aestronglyMeasurable]
 refine GQ (GK _ λ x=> ?_)
 refine GQ (GK _ λ z=> ?_)
 have wX:eqv (Gv x k z)=Gv (eqv x) (e.symm k) z:=by
  ext j
  simp only[eqv,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,Equiv.symm_symm]
  by_cases hj:j=e.symm k
  ·subst hj;simp
  ·have lN:e j≠k:=λ h=>hj (e.injective (by simp[h]))
   simp[hj,lN,Equiv.piCongrLeft_apply]
 simp[g,wX]
lemma iC {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
 {μ:El α} {ν:El β} [dP μ] [dP ν]
 {f:α×β→ℝ} (hm:Measurable f)
 (fT:qu (λ p=>f p^2) (μ.prod ν))
 {C₁ li:ℝ}
 (Bw:∀ᵐ y∂ν,∫x,(f (x,y)-∫x',f (x',y)∂μ)^2∂μ≤C₁)
 (Bv:∀ᵐ x∂μ,∫y,(f (x,y)-∫y',f (x,y')∂ν)^2∂ν≤li) :
 ∫p,(f p-∫q,f q∂(μ.prod ν))^2∂(μ.prod ν)≤C₁+li:=by
 have m0:qu f (μ.prod ν) :=cS hm.aestronglyMeasurable fT
 rw[jU hm.aestronglyMeasurable fT]
 set g:α→ℝ:=λ x=>∫y,f (x,y)∂ν
 have vQ:Measurable g:=hm.stronglyMeasurable.integral_prod_right'.measurable
 have vf:qu g μ:=m0.integral_prod_left
 have qx:qu (λ x=>g x^2) μ:=by
  refine fT.integral_prod_left.mono' (vQ.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [fT.prod_right_ae,m0.prod_right_ae] with x s4 uL
  rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact bF s4 uL
 have vC:∫x,∫y,(f (x,y)-∫y',f (x,y')∂ν)^2∂ν∂μ≤li:=by
  have hv_int:qu (λ x=>∫y,(f (x,y)-g x)^2∂ν) μ:=by
   have cQ:∀ᵐ x∂μ,(∫y,(f (x,y)-∫q,f q∂(μ.prod ν))^2∂ν) -
    (g x-∫q,f q∂(μ.prod ν))^2=∫y,(f (x,y)-g x)^2∂ν:=by
    filter_upwards [fT.prod_right_ae,m0.prod_right_ae] with x s4 uL
    rw[cZ s4 uL,fM s4 uL]
    change (∫y,f (x,y)^2∂ν)-2*(∫q,f q∂(μ.prod ν))*g x+
     (∫q,f q∂(μ.prod ν))^2-(g x-∫q,f q∂(μ.prod ν))^2=
     (∫y,f (x,y)^2∂ν)-g x^2
    ring
   have h1:=cN fT m0 (∫q,f q∂(μ.prod ν))
   have h2:=cN qx vf (∫q,f q∂(μ.prod ν))
   exact(h1.integral_prod_left.sub h2).congr cQ
  calc
   ∫x,∫y,(f (x,y)-g x)^2∂ν∂μ
   ≤∫_x,li∂μ:=HB hv_int (GN li) Bv
   _=li:=by simp[Measure.real_def]
 have vD:∫x,(g x-∫q,f q∂(μ.prod ν))^2∂μ≤C₁:=by
  have lO:∫q,f q∂(μ.prod ν)=∫y,g y∂μ:=G9 _ m0
  rw[lO,dG qx vf]
  let D:(α×α)×β→ℝ:=λ q=>(f (q.1.1,q.2)-f (q.1.2,q.2))^2
  have C8:Measurable D:=
   ((hm.comp ((GR.comp GR).prodMk GZ)).sub
    (hm.comp ((GZ.comp GR).prodMk GZ))).pow_const 2
  have lQ:qu D ((μ.prod μ).prod ν) :=by
   have h1:qu (λ q:(α×α)×β=>f (q.1.1,q.2)^2) ((μ.prod μ).prod ν) :=by
    have oo:qv (λ q:(α×α)×β=>(q.1.1,q.2)) ((μ.prod μ).prod ν) (μ.prod ν) :=by
     have Bk:Measurable (λ q:(α×α)×β=>(q.1.1,q.2)) :=
      (GR.comp GR).prodMk GZ
     refine⟨Bk,?_⟩
     have h1:=(G5 (μ:=μ) (ν:=μ)).prod (MeasurePreserving.id ν)
     exact h1.map_eq
    rw[←oo.map_eq,Hj (fT.aestronglyMeasurable) oo.measurable.aemeasurable] at fT
    exact fT
   have h2:qu (λ q:(α×α)×β=>f (q.1.2,q.2)^2) ((μ.prod μ).prod ν) :=by
    have oo:qv (λ q:(α×α)×β=>(q.1.2,q.2)) ((μ.prod μ).prod ν) (μ.prod ν) :=by
     have Ck:Measurable (λ q:(α×α)×β=>(q.1.2,q.2)) :=
      (GZ.comp GR).prodMk GZ
     refine⟨Ck,?_⟩
     have h1:=(G6 (μ:=μ) (ν:=μ)).prod (MeasurePreserving.id ν)
     exact h1.map_eq
    rw[←oo.map_eq,Hj (fT.aestronglyMeasurable) oo.measurable.aemeasurable] at fT
    exact fT
   refine((h1.const_mul 2).add (h2.const_mul 2)).mono' C8.aestronglyMeasurable (GK _ λ q=> ?_)
   rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
   dsimp [D]
   nlinarith[sq_nonneg (f (q.1.1,q.2)+f (q.1.2,q.2))]
  have v7:qu (λ p:α×α=>(g p.1-g p.2)^2) (μ.prod μ) :=by
   refine((qx.comp_fst μ).const_mul 2 |>.add ((qx.comp_snd μ).const_mul 2)).mono'
    (((vQ.comp GR).sub (vQ.comp GZ)).pow_const 2).aestronglyMeasurable
    (GK _ λ p=> ?_)
   rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
   dsimp only[Pi.add_apply]
   nlinarith[sq_nonneg (g p.1+g p.2)]
  have rM:∀ᵐ p∂(μ.prod μ),(g p.1-g p.2)^2≤∫y,D (p,y)∂ν:=by
   have yK:∀ᵐ p∂(μ.prod μ),qu (λ y=>f (p.1,y)^2) ν:=
    (G5 (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae fT.prod_right_ae
   have yJ:∀ᵐ p∂(μ.prod μ),qu (λ y=>f (p.2,y)^2) ν:=
    (G6 (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae fT.prod_right_ae
   have AJ:∀ᵐ p∂(μ.prod μ),qu (λ y=>f (p.1,y)) ν:=
    (G5 (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae m0.prod_right_ae
   have AI:∀ᵐ p∂(μ.prod μ),qu (λ y=>f (p.2,y)) ν:=
    (G6 (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae m0.prod_right_ae
   filter_upwards [yK,yJ,AJ,AI] with p h1 h2 uk Dg
   have wZ:g p.1-g p.2=∫y,(f (p.1,y)-f (p.2,y))∂ν:=(G7 uk Dg).symm
   rw[wZ]
   have w0:qu (λ y=>(f (p.1,y)-f (p.2,y))^2) ν:=by
    refine((h1.const_mul 2).add (h2.const_mul 2)).mono'
     (((uk.aestronglyMeasurable.sub Dg.aestronglyMeasurable).pow 2)) (GK _ λ y=> ?_)
    rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    dsimp only[Pi.add_apply]
    nlinarith[sq_nonneg (f (p.1,y)+f (p.2,y))]
   exact bF w0 (uk.sub Dg)
  have vE:∫x,∫x',(g x-g x')^2∂μ∂μ≤∫y,∫x,∫x',(f (x,y)-f (x',y))^2∂μ∂μ∂ν:=by
   calc
    ∫x,∫x',(g x-g x')^2∂μ∂μ
    =∫p,(g p.1-g p.2)^2∂(μ.prod μ) :=(G9 _ v7).symm
    _≤∫p,∫y,D (p,y)∂ν∂(μ.prod μ) :=HB v7 lQ.integral_prod_left rM
    _=∫y,∫p,D (p,y)∂(μ.prod μ)∂ν:=integral_integral_swap lQ
    _=∫y,∫x,∫x',(f (x,y)-f (x',y))^2∂μ∂μ∂ν:=by
     refine GQ ?_
     filter_upwards [lQ.prod_left_ae] with y hy
     exact G9 _ hy
  have BZ:(1/2)*∫y,∫x,∫x',(f (x,y)-f (x',y))^2∂μ∂μ∂ν=
   ∫y,∫x,(f (x,y)-∫x',f (x',y)∂μ)^2∂μ∂ν:=by
   rw[←integral_const_mul]
   refine GQ ?_
   filter_upwards [fT.prod_left_ae,m0.prod_left_ae] with y BO BP
   exact(dG BO BP).symm
  have BY:∫y,∫x,(f (x,y)-∫x',f (x',y)∂μ)^2∂μ∂ν≤C₁:=by
   have yv:qu (λ y=>(1/2)*∫p,D (p,y)∂(μ.prod μ)) ν:=
    lQ.integral_prod_right.const_mul (1/2)
   have w8:qu (λ y=>∫x,(f (x,y)-∫x',f (x',y)∂μ)^2∂μ) ν:=by
    refine yv.congr ?_
    filter_upwards [lQ.prod_left_ae,fT.prod_left_ae,m0.prod_left_ae] with y FV BO BP
    rw[G9 _ FV,←dG BO BP]
   calc
    ∫y,∫x,(f (x,y)-∫x',f (x',y)∂μ)^2∂μ∂ν
    ≤∫_y,C₁∂ν:=HB w8 (GN C₁) Bw
    _=C₁:=by simp[Measure.real_def]
  linarith
 linarith
end EfronStein
section OneDimConvexGrad
lemma fX {φ o6 dZ ct:ℝ→ℝ}
 {η S δ A:ℝ} (jr:0 < δ) (gA:δ≤η/2) (hA:0≤A)
 (wU:∀x∈Gx (η/2) (S+η/2),HasDerivAt φ (o6 x) x)
 (tZ:MonotoneOn (λ x=>o6 x+A*x) (Gx (η/2) (S+η/2)))
 (uS:∀x∈Gx (η/2) (S+η/2),HasDerivAt dZ (ct x) x)
 (kS:MonotoneOn ct (Gx (η/2) (S+η/2)))
 {h:ℝ} (hh:h∈Gx η S) :
 (o6 h-ct h)^2≤
  18*((φ (h+δ)-dZ (h+δ))^2+(φ h-dZ h)^2+
   (φ (h-δ)-dZ (h-δ))^2)/δ^2+
  3*A^2*δ^2+
  3*(ct (h+δ)-ct (h-δ))^2:=by
 have om:Gx h (h+δ) ⊆ Gx (η/2) (S+η/2) :=λ x hx=>
  ⟨by linarith[hh.1,hx.1],by linarith[hh.2,hx.2,gA]⟩
 have pK:Gx (h-δ) h ⊆ Gx (η/2) (S+η/2) :=λ x hx=>
  ⟨by linarith[hh.1,hx.1,gA],by linarith[hh.2,hx.2]⟩
 have kR:h∈Gx (η/2) (S+η/2) :=om ⟨Hd,by linarith⟩
 have hp_mem:h+δ∈Gx (η/2) (S+η/2) :=om ⟨by linarith,Hd⟩
 have hm_mem:h-δ∈Gx (η/2) (S+η/2) :=pK ⟨Hd,by linarith⟩
 have xj:ContinuousOn φ (Gx h (h+δ)) :=λ x hx=>
  (wU x (om hx)).continuousAt.continuousWithinAt
 obtain⟨c1,ue,w2⟩:=HS φ o6 (by linarith:h < h+δ)
  xj (λ x hx=>wU x (om ⟨hx.1.le,hx.2.le⟩))
 have xe:c1∈Gx (η/2) (S+η/2) :=om ⟨ue.1.le,ue.2.le⟩
 have BV:o6 h≤(φ (h+δ)-φ h)/δ+A*δ:=by
  have Ci:=tZ kR xe ue.1.le
  have h1:o6 c1=(φ (h+δ)-φ h)/δ:=by simpa[add_sub_cancel_left] using w2
  nlinarith[ue.2]
 have v5:ContinuousOn dZ (Gx h (h+δ)) :=λ x hx=>
  (uS x (om hx)).continuousAt.continuousWithinAt
 obtain⟨b1,nO,v4⟩:=HS dZ ct (by linarith:h < h+δ)
  v5 (λ x hx=>uS x (om ⟨hx.1.le,hx.2.le⟩))
 have xh:b1∈Gx (η/2) (S+η/2) :=om ⟨nO.1.le,nO.2.le⟩
 have Bb:(dZ (h+δ)-dZ h)/δ≤ ct (h+δ) :=by
  have h1:ct b1=(dZ (h+δ)-dZ h)/δ:=by simpa[add_sub_cancel_left] using v4
  linarith[kS xh hp_mem nO.2.le]
 have xl:ContinuousOn φ (Gx (h-δ) h) :=λ x hx=>
  (wU x (pK hx)).continuousAt.continuousWithinAt
 obtain⟨c2,wI,w1⟩:=HS φ o6 (by linarith:h-δ < h)
  xl (λ x hx=>wU x (pK ⟨hx.1.le,hx.2.le⟩))
 have xd:c2∈Gx (η/2) (S+η/2) :=pK ⟨wI.1.le,wI.2.le⟩
 have Cl:(φ h-φ (h-δ))/δ-A*δ≤o6 h:=by
  have Ci:=tZ xd kR wI.2.le
  have h1:o6 c2=(φ h-φ (h-δ))/δ:=by
   have:h-(h-δ)=δ:=by ring
   simpa[this] using w1
  nlinarith[wI.1]
 have v8:ContinuousOn dZ (Gx (h-δ) h) :=λ x hx=>
  (uS x (pK hx)).continuousAt.continuousWithinAt
 obtain⟨b2,nN,v3⟩:=HS dZ ct (by linarith:h-δ < h)
  v8 (λ x hx=>uS x (pK ⟨hx.1.le,hx.2.le⟩))
 have xg:b2∈Gx (η/2) (S+η/2) :=pK ⟨nN.1.le,nN.2.le⟩
 have Bl:ct (h-δ)≤(dZ h-dZ (h-δ))/δ:=by
  have h1:ct b2=(dZ h-dZ (h-δ))/δ:=by
   have:h-(h-δ)=δ:=by ring
   simpa[this] using v3
  linarith[kS hm_mem xg nN.1.le]
 set dp:=φ (h+δ)-dZ (h+δ)
 set d0:=φ h-dZ h
 set dm:=φ (h-δ)-dZ (h-δ)
 have Fx:ct (h-δ)≤ ct h:=kS hm_mem kR (by linarith)
 have Fw:ct h≤ ct (h+δ) :=kS kR hp_mem (by linarith)
 have hU:o6 h-ct h≤(|dp| + |d0| + |dm|)/δ+A*δ+(ct (h+δ)-ct (h-δ)) :=by
  have h1:(φ (h+δ)-φ h)/δ-(dZ (h+δ)-dZ h)/δ=(dp-d0)/δ:=by ring
  have h2:(dp-d0)/δ≤(|dp| + |d0| + |dm|)/δ:=by
   apply GV _ jr.le
   linarith[le_abs_self dp,neg_le_abs d0,abs_nonneg dm]
  linarith
 have hL: -(o6 h-ct h)≤(|dp| + |d0| + |dm|)/δ+A*δ+(ct (h+δ)-ct (h-δ)) :=by
  have h1:(dZ h-dZ (h-δ))/δ-(φ h-φ (h-δ))/δ=(dm-d0)/δ:=by ring
  have h2:(dm-d0)/δ≤(|dp| + |d0| + |dm|)/δ:=by
   apply GV _ jr.le
   linarith[le_abs_self dm,neg_le_abs d0,abs_nonneg dp]
  linarith
 have AK: |o6 h-ct h| ≤(|dp| + |d0| + |dm|)/δ+A*δ+(ct (h+δ)-ct (h-δ)) :=
  abs_le.mpr ⟨by linarith,hU⟩
 have B2:(o6 h-ct h)^2≤
  ((|dp| + |d0| + |dm|)/δ+A*δ+(ct (h+δ)-ct (h-δ)))^2:=by
  rw[←sq_abs (o6 h-ct h)]
  exact Hr (abs_nonneg _) AK 2
 have zI:∀u v w:ℝ,(u+v+w)^2≤3*(u^2+v^2+w^2) :=λ u v w=>by
  nlinarith[sq_nonneg (u-v),sq_nonneg (v-w),sq_nonneg (w-u)]
 have B1:((|dp| + |d0| + |dm|)/δ)^2≤3*(dp^2+d0^2+dm^2)/δ^2:=by
  rw[div_pow]
  apply GV _ (sq_nonneg δ)
  have:=zI |dp| |d0| |dm|
  simpa[sq_abs] using this
 have uR:=B2.trans (zI _ _ _)
 have FX:(A*δ)^2=A^2*δ^2:=by ring
 have Df:3*((|dp| + |d0| + |dm|)/δ)^2≤3*(3*(dp^2+d0^2+dm^2)/δ^2) :=
  mul_le_mul_of_nonneg_left B1 (by norm_num)
 have h9:3*(3*(dp^2+d0^2+dm^2)/δ^2)≤
  18*(dp^2+d0^2+dm^2)/δ^2:=by
  have Ah:3*(3*(dp^2+d0^2+dm^2)/δ^2)=9*((dp^2+d0^2+dm^2)/δ^2) :=by ring
  have E9:18*(dp^2+d0^2+dm^2)/δ^2=18*((dp^2+d0^2+dm^2)/δ^2) :=by ring
  have yj:0≤(dp^2+d0^2+dm^2)/δ^2:=by positivity
  linarith
 rw[FX] at uR
 linarith[uR,Df,h9]
lemma ix {Ω:Type*} [MeasurableSpace Ω] {P:El Ω}
 [dP P]
 {F dF:Ω→ℝ→ℝ} {cJ cH:ℝ→ℝ} {A:Ω→ℝ}
 {η S δ V M_A L:ℝ} (F4:0 < η) (ce:η≤S) (jr:0 < δ) (gA:δ≤η/2)
 (hL:0≤L) (AZ:∀ω,0≤A ω)
 (FT:∀ω,∀x∈Gx (η/2) (S+η/2),HasDerivAt (F ω) (dF ω x) x)
 (yR:∀ω,MonotoneOn (λ x=>dF ω x+A ω*x) (Gx (η/2) (S+η/2)))
 (uS:∀x∈Gx (η/2) (S+η/2),HasDerivAt cJ (cH x) x)
 (kS:MonotoneOn cH (Gx (η/2) (S+η/2)))
 (uf:∀x∈Gx (η/2) (S+η/2),0≤ cH x∧cH x≤L)
 (hV:∀x∈Gx (η/2) (S+η/2),
  qu (λ ω=>(F ω x-cJ x)^2) P∧∫ω,(F ω x-cJ x)^2∂P≤V)
 (wa:qu (λ ω=>A ω^2) P∧∫ω,A ω^2∂P≤M_A)
 (xb:∀h∈Gx η S,qu (λ ω=>(dF ω h-cH h)^2) P)
 (yN:IntervalIntegrable (λ h=>∫ω,(dF ω h-cH h)^2∂P) volume η S) :
 ∫h in η..S,∫ω,(dF ω h-cH h)^2∂P≤
  54*(S-η)*V/δ^2+3*(S-η)*M_A*δ^2+6*L^2*δ:=by
 have yd:∀h∈Gx η S,
  ∫ω,(dF ω h-cH h)^2∂P≤
   54*V/δ^2+3*M_A*δ^2+3*(cH (h+δ)-cH (h-δ))^2:=by
  intro h hh
  have hp_mem:h+δ∈Gx (η/2) (S+η/2) :=
   ⟨by linarith[hh.1,gA],by linarith[hh.2,gA]⟩
  have kR:h∈Gx (η/2) (S+η/2) :=
   ⟨by linarith[hh.1],by linarith[hh.2]⟩
  have hm_mem:h-δ∈Gx (η/2) (S+η/2) :=
   ⟨by linarith[hh.1,gA],by linarith[hh.2,gA]⟩
  have wd:qu (λ ω=>(F ω (h+δ)-cJ (h+δ))^2+(F ω h-cJ h)^2) P:=
   (hV _ hp_mem).1.add (hV _ kR).1
  have Dj:qu (λ ω=>(F ω (h+δ)-cJ (h+δ))^2+(F ω h-cJ h)^2+
   (F ω (h-δ)-cJ (h-δ))^2) P:=wd.add (hV _ hm_mem).1
  have h1:qu (λ ω=>18*((F ω (h+δ)-cJ (h+δ))^2+(F ω h-cJ h)^2+
   (F ω (h-δ)-cJ (h-δ))^2)/δ^2) P:=
   (Dj.const_mul 18).div_const (δ^2)
  have h2:qu (λ ω=>3*A ω^2*δ^2) P:=(wa.1.const_mul 3).mul_const (δ^2)
  have A1:qu (λ ω=>18*((F ω (h+δ)-cJ (h+δ))^2+(F ω h-cJ h)^2+
   (F ω (h-δ)-cJ (h-δ))^2)/δ^2+3*A ω^2*δ^2) P:=h1.add h2
  have AU:qu (λ ω=>
   18*((F ω (h+δ)-cJ (h+δ))^2+(F ω h-cJ h)^2+
    (F ω (h-δ)-cJ (h-δ))^2)/δ^2+
   3*A ω^2*δ^2+3*(cH (h+δ)-cH (h-δ))^2) P:=
   A1.add (GN _)
  have eP:=Hb (xb h hh) AU λ ω=>
   fX jr gA (AZ ω) (FT ω) (yR ω) uS kS hh
  refine eP.trans ?_
  rw[GW A1 (GN _),GW h1 h2,
   integral_div,integral_const_mul,GW wd (hV _ hm_mem).1,
   GW (hV _ hp_mem).1 (hV _ kR).1,
   integral_mul_const,integral_const_mul,integral_const]
  simp only[Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]
  have Dx:=(hV _ hp_mem).2
  have BT:=(hV _ kR).2
  have F7:=(hV _ hm_mem).2
  have ha:=wa.2
  have w9:18*((∫ω,(F ω (h+δ)-cJ (h+δ))^2∂P)+
   (∫ω,(F ω h-cJ h)^2∂P)+(∫ω,(F ω (h-δ)-cJ (h-δ))^2∂P))/δ^2≤
   54*V/δ^2:=by
   apply GV _ (sq_nonneg δ)
   linarith
  nlinarith[sq_nonneg δ]
 have dD:∀a b:ℝ,
  a∈Gx (η/2) (S+η/2)→b∈Gx (η/2) (S+η/2)→
  IntervalIntegrable cH volume a b:=by
  intro a b ha hb
  exact(kS.mono (Io ha hb)).intervalIntegrable
 have tw:IntervalIntegrable (λ h=>cH (h+δ)) volume η S:=by
  have:=(dD (η+δ) (S+δ) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩).comp_add_right δ
  simpa[add_sub_cancel_right] using this
 have tB:IntervalIntegrable (λ h=>cH (h-δ)) volume η S:=by
  have:=(dD (η-δ) (S-δ) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩).comp_sub_right δ
  simpa[sub_add_cancel] using this
 have w5:∀h∈Gx η S,
  ∫ω,(dF ω h-cH h)^2∂P≤
   54*V/δ^2+3*M_A*δ^2+3*L*(cH (h+δ)-cH (h-δ)) :=by
  intro h hh
  refine(yd h hh).trans ?_
  have hp_mem:h+δ∈Gx (η/2) (S+η/2) :=
   ⟨by linarith[hh.1,gA],by linarith[hh.2,gA]⟩
  have hm_mem:h-δ∈Gx (η/2) (S+η/2) :=
   ⟨by linarith[hh.1,gA],by linarith[hh.2,gA]⟩
  have Ak:0≤ cH (h+δ)-cH (h-δ) :=
   HY.mpr (kS hm_mem hp_mem (by linarith))
  have Al:cH (h+δ)-cH (h-δ)≤L:=by
   linarith[(uf _ hp_mem).2,(uf _ hm_mem).1]
  nlinarith
 have v6:IntervalIntegrable (λ h=>
  54*V/δ^2+3*M_A*δ^2+3*L*(cH (h+δ)-cH (h-δ))) volume η S:=
  H3.add ((tw.sub tB).const_mul (3*L))
 have iR:=intervalIntegral.integral_mono_on ce yN v6 w5
 refine iR.trans ?_
 rw[intervalIntegral.integral_add H3 ((tw.sub tB).const_mul (3*L)),
  intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
  intervalIntegral.integral_sub tw tB,
  intervalIntegral.integral_comp_add_right cH δ,
  intervalIntegral.integral_comp_sub_right cH δ]
 have x8:(∫x in (η+δ)..(S+δ),cH x)-(∫x in (η-δ)..(S-δ),cH x)=
  (∫x in (S-δ)..(S+δ),cH x)-(∫x in (η-δ)..(η+δ),cH x) :=by
  have h1:=intervalIntegral.integral_add_adjacent_intervals
   (dD (η-δ) (η+δ) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)
   (dD (η+δ) (S+δ) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)
  have h2:=intervalIntegral.integral_add_adjacent_intervals
   (dD (η-δ) (S-δ) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)
   (dD (S-δ) (S+δ) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)
  linarith
 rw[x8]
 have Ey:∫x in (S-δ)..(S+δ),cH x≤2*δ*L:=by
  have eP:=intervalIntegral.integral_mono_on (by linarith:S-δ≤S+δ)
   (dD (S-δ) (S+δ) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)
   H3
   (λ x hx=>(uf x ⟨by linarith[hx.1,ce,gA],by linarith[hx.2,gA]⟩).2)
  rw[intervalIntegral.integral_const,smul_eq_mul] at eP
  linarith
 have yI:0≤∫x in (η-δ)..(η+δ),cH x:=by
  have eP:=intervalIntegral.integral_mono_on (by linarith:η-δ≤η+δ)
   H3
   (dD (η-δ) (η+δ) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)
   (λ x hx=>(uf x ⟨by linarith[hx.1,gA],by linarith[hx.2,ce,gA]⟩).1)
  simpa using eP
 have Cv:3*L*((∫x in (S-δ)..(S+δ),cH x) -
  ∫x in (η-δ)..(η+δ),cH x)≤6*L^2*δ:=by nlinarith
 have CT:(S-η)*(54*V/δ^2+3*M_A*δ^2)=
  54*(S-η)*V/δ^2+3*(S-η)*M_A*δ^2:=by ring
 linarith
end OneDimConvexGrad
section TriangleHJ
lemma aQ {X:Type*} [TopologicalSpace X]
 {K:Set X} {c d a:ℝ} {f:X→ℝ→ℝ} {g:X→ℝ}
 (ha:a∈Gx c d) (D0:c≤d)
 (hg_cont:ContinuousOn g K) (hg_mem:∀p∈K,g p∈Gx c d)
 (hf_cont:ContinuousOn (λ q:X×ℝ=>f q.1 q.2) (K×ˢ Gx c d)) :
 ContinuousOn (λ p=>∫x in a..(g p),f p x) K:=by
 intro p₀ j8
 rw[ContinuousWithinAt,Ht]
 intro ε rI
 have q6:IsCompact (Gx c d) :=Hw
 have h1:∀x∈Gx c d,ContinuousWithinAt (λ q:X×ℝ=>f q.1 q.2) (K×ˢ Gx c d) (p₀,x) :=
  λ x hx=>hf_cont (p₀,x) ⟨j8,hx⟩
 set L:=d-c+1
 have hL:0 < L:=by linarith
 have AO:∃M:ℝ,0≤M∧∀x∈Gx c d, |f p₀ x| ≤M:=by
  obtain⟨M,hM⟩:=q6.exists_bound_of_continuousOn
   (hf_cont.comp (continuousOn_const.prodMk G3) λ x hx=>⟨j8,hx⟩)
  exact⟨max M 0,Ho _ _,λ x hx=>
   (show |f p₀ x| ≤M by simpa[Real.norm_eq_abs] using hM x hx).trans (Hk _ _)⟩
 obtain⟨M,FL,hM⟩:=AO
 have zD:∀ᶠ p in 𝓝[K] p₀,∀x∈Gx c d, |f p x-f p₀ x| < ε/(4*L) :=by
  have f4:0 < ε/(8*L) :=by positivity
  have yD:∀x∈Gx c d,∃U∈𝓝[K] p₀,∃r > 0,
   ∀p∈U,∀y∈Gx c d, |y-x| < r→ |f p y-f p₀ x| < ε/(8*L) :=by
   intro x hx
   have sG:(λ q:X×ℝ=>f q.1 q.2) ⁻¹' Metric.ball (f p₀ x) (ε/(8*L))∈
    𝓝[K×ˢ Gx c d] (p₀,x) :=
    h1 x hx (HO _ f4)
   rw[nhdsWithin_prod_eq] at sG
   obtain⟨U,hU,V,hV,FD⟩:=Filter.mem_prod_iff.mp sG
   rw[mem_nhdsWithin_iff_exists_mem_nhds_inter] at hV
   obtain⟨W,hW,FC⟩:=hV
   obtain⟨r,hr,q8⟩:=Metric.mem_nhds_iff.mp hW
   refine⟨U,hU,r,hr,λ p hp y hy Fc=> ?_⟩
   have Eo:y∈V:=FC ⟨q8 (by simpa[Real.dist_eq] using Fc),hy⟩
   simpa[Real.dist_eq] using FD (show(p,y)∈U×ˢ V from⟨hp,Eo⟩)
  choose U hU r hr DF using λ x:Gx c d=>yD x.1 x.2
  have vK:∀x:Gx c d,IsOpen (Metric.ball x.1 (r x)) :=λ _=>Metric.isOpen_ball
  have CJ:Gx c d ⊆ ⋃ x:Gx c d,Metric.ball x.1 (r x) :=λ y hy=>
   Set.mem_iUnion.mpr ⟨⟨y,hy⟩,I9 (hr ⟨y,hy⟩)⟩
  obtain⟨s,hs⟩:=q6.elim_finite_subcover (λ x:Gx c d=>Metric.ball x.1 (r x)) vK CJ
  have FE:(⋂ x∈s,U x)∈𝓝[K] p₀:=(Filter.biInter_finset_mem s).mpr λ x _=>hU x
  filter_upwards [FE] with p EJ y hy
  obtain⟨xi,Er,En⟩:=Set.mem_iUnion₂.mp (hs hy)
  have Cd:p∈U xi:=Set.mem_iInter₂.mp EJ xi Er
  have zT:p₀∈U xi:=mem_of_mem_nhdsWithin j8 (hU xi)
  have t4: |y-xi.1| < r xi:=by simpa[Real.dist_eq] using En
  have m0:=DF xi p Cd y hy t4
  have fT:=DF xi p₀ zT y hy t4
  have vB:=abs_sub_le (f p y) (f p₀ xi.1) (f p₀ y)
  rw[abs_sub_comm (f p₀ xi.1) (f p₀ y)] at vB
  have Fa:ε/(8*L)+ε/(8*L)=ε/(4*L) :=by
   have CZ:L≠0:=hL.ne'
   field_simp [CZ];ring
  linarith
 have Ac:∀ᶠ p in 𝓝[K] p₀, |g p-g p₀| < ε/(2*(M+ε/(4*L)+1)) :=by
  have:=Ht.mp (hg_cont p₀ j8) (ε/(2*(M+ε/(4*L)+1))) (by positivity)
  filter_upwards [this] with p hp
  simpa[Real.dist_eq] using hp
 filter_upwards [zD,Ac,self_mem_nhdsWithin] with p t8 EZ hp
 have rN:∀u v:ℝ,u∈Gx c d→v∈Gx c d→ IntervalIntegrable (f p) volume u v:=by
  intro u v hu hv
  exact(hf_cont.comp (continuousOn_const.prodMk G3)
   λ x hx=>⟨hp,Io hu hv hx⟩).intervalIntegrable
 have vS:∀u v:ℝ,u∈Gx c d→v∈Gx c d→ IntervalIntegrable (f p₀) volume u v:=by
  intro u v hu hv
  exact(hf_cont.comp (continuousOn_const.prodMk G3)
   λ x hx=>⟨j8,Io hu hv hx⟩).intervalIntegrable
 have x7:=intervalIntegral.integral_add_adjacent_intervals
  (rN a (g p₀) ha (hg_mem p₀ j8)) (rN (g p₀) (g p) (hg_mem p₀ j8) (hg_mem p hp))
 have ub:(∫x in a..(g p),f p x)-(∫x in a..(g p₀),f p₀ x)=
  (∫x in a..(g p₀),(f p x-f p₀ x))+(∫x in (g p₀)..(g p),f p x) :=by
  rw[intervalIntegral.integral_sub (rN a (g p₀) ha (hg_mem p₀ j8))
   (vS a (g p₀) ha (hg_mem p₀ j8))]
  linarith
 rw[Real.dist_eq,ub]
 have Be: |∫x in a..(g p₀),(f p x-f p₀ x)| ≤(ε/(4*L))* |g p₀-a| :=by
  have:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=g p₀)
   (f:=λ x=>f p x-f p₀ x) (C:=ε/(4*L)) λ x hx=>by
    rw[Real.norm_eq_abs]
    exact(t8 x (Io ha (hg_mem p₀ j8) (HR hx))).le
  simpa[Real.norm_eq_abs] using this
 have E0: |g p₀-a| ≤L:=by
  have h1:=hg_mem p₀ j8
  rw[abs_le]
  exact⟨by linarith[h1.1,ha.2],by linarith[h1.2,ha.1]⟩
 have EA: |∫x in a..(g p₀),(f p x-f p₀ x)| ≤ε/4:=by
  calc
   |∫x in a..(g p₀),(f p x-f p₀ x)| ≤(ε/(4*L))* |g p₀-a| :=Be
   _≤(ε/(4*L))*L:=mul_le_mul_of_nonneg_left E0 (by positivity)
   _=ε/4:=by field_simp [hL.ne']
 have za: |∫x in (g p₀)..(g p),f p x| ≤(M+ε/(4*L)+1)* |g p-g p₀| :=by
  have:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=g p₀) (b:=g p)
   (f:=f p) (C:=M+ε/(4*L)+1) λ x hx=>by
    rw[Real.norm_eq_abs]
    have pH:=Io (hg_mem p₀ j8) (hg_mem p hp) (HR hx)
    have h1:=t8 x pH
    have h2:=hM x pH
    have h3:=abs_sub_abs_le_abs_sub (f p x) (f p₀ x)
    linarith
  simpa[Real.norm_eq_abs] using this
 have Ez: |∫x in (g p₀)..(g p),f p x| < ε/2:=by
  have cI:0 < M+ε/(4*L)+1:=by positivity
  calc
   |∫x in (g p₀)..(g p),f p x| ≤(M+ε/(4*L)+1)* |g p-g p₀| :=za
   _ < (M+ε/(4*L)+1)*(ε/(2*(M+ε/(4*L)+1))) :=
    Iu EZ cI
   _=ε/2:=by field_simp [cI.ne']
 exact(abs_add_le _ _).trans_lt (by linarith)
lemma cW {f f' :ℝ→ℝ→ℝ} {a br b' al:ℝ}
 {b:ℝ→ℝ} {ε:ℝ} (rI:0 < ε)
 (hb:HasDerivAt b b' al) (Br:b al=br)
 (lP:ContinuousOn (λ p:ℝ×ℝ=>f p.1 p.2)
  (Gx (al-ε) (al+ε)×ˢ Gx (min a (br-(|b'| +1)* ε)) (max a (br+(|b'| +1)* ε))))
 (ub:∀t∈Set.Ioo (al-ε) (al+ε),∀x∈Gx (min a br) (max a br),
  HasDerivAt (λ s=>f s x) (f' t x) t)
 (hf'_cont:ContinuousOn (λ x=>f' al x) (Gx (min a br) (max a br)))
 {M:ℝ} (hf'_bd:∀t∈Set.Ioo (al-ε) (al+ε),∀x∈Gx (min a br) (max a br),
  |f' t x| ≤M) :
 HasDerivAt (λ t=>∫x in a..(b t),f t x)
  ((∫x in a..br,f' al x)+b'*f al br) al:=by
 have yB:HasDerivAt (λ t=>∫x in a..br,f t x) (∫x in a..br,f' al x) al:=by
  have hs_mem:Set.Ioo (al-ε) (al+ε)∈𝓝 al:=Ioo_mem_nhds (by linarith) (by linarith)
  have h1:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (μ:=volume) (a:=a) (b:=br) (F:=f) (F' :=f') (x₀:=al) (s:=Set.Ioo (al-ε) (al+ε))
   (bound:=λ _=>M)
   hs_mem
   (IH hs_mem λ t ht=>by
    refine(ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc)
    refine(lP.comp (continuousOn_const.prodMk G3) λ x hx=> ?_).mono HR
    rw[Set.uIcc] at hx
    exact⟨⟨ht.1.le,ht.2.le⟩,⟨(min_le_min_left a (by nlinarith[abs_nonneg b'])).trans hx.1,
     hx.2.trans (max_le_max_left a (by nlinarith[abs_nonneg b']))⟩⟩)
   ((lP.comp (continuousOn_const.prodMk G3) (by
    intro x hx
    rw[Set.uIcc] at hx
    exact⟨⟨by linarith,by linarith⟩,⟨(min_le_min_left a (by nlinarith[abs_nonneg b'])).trans hx.1,
     hx.2.trans (max_le_max_left a (by nlinarith[abs_nonneg b']))⟩⟩)).intervalIntegrable)
   ((hf'_cont.mono HR).aestronglyMeasurable measurableSet_uIoc)
   (GK _ λ x hx t ht=>by
    rw[Real.norm_eq_abs];exact hf'_bd t ht x (HR hx))
   H3
   (GK _ λ x hx t ht=>ub t ht x (HR hx))
  exact h1.2
 have yl:HasDerivAt (λ t=>∫x in br..(b t),f al x) (b'*f al br) al:=by
  have yb:HasDerivAt (λ u=>∫x in br..u,f al x) (f al br) br:=by
   refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
   ·simp
   ·have vK:IsOpen (Set.Ioo (br-(|b'| +1)* ε) (br+(|b'| +1)* ε)) :=isOpen_Ioo
    have ym:br∈Set.Ioo (br-(|b'| +1)* ε) (br+(|b'| +1)* ε) :=
     ⟨by nlinarith[abs_nonneg b'],by nlinarith[abs_nonneg b']⟩
    have CK:ContinuousOn (λ x=>f al x) (Set.Ioo (br-(|b'| +1)* ε) (br+(|b'| +1)* ε)) :=
     lP.comp (continuousOn_const.prodMk G3) λ x hx=>
      ⟨⟨by linarith,by linarith⟩,⟨(min_le_right a _).trans hx.1.le,hx.2.le.trans (Ho a _)⟩⟩
    exact ContinuousOn.stronglyMeasurableAtFilter vK CK br ym
   ·have sG:(al,br)∈interior (Gx (al-ε) (al+ε)×ˢ
     Gx (min a (br-(|b'| +1)* ε)) (max a (br+(|b'| +1)* ε))) :=by
     rw[interior_prod_eq,IJ,IJ]
     exact⟨⟨by linarith,by linarith⟩,
      ⟨IZ (min_le_right a _) (by nlinarith[abs_nonneg b']),
       Iq (by nlinarith[abs_nonneg b']) (Ho a _)⟩⟩
    exact(lP.continuousAt (Jd.mp sG)).comp (Jg.prodMk continuousAt_id)
  have w3:HasDerivAt (λ u=>∫x in br..u,f al x) (f al br) (b al) :=Br.symm ▸ yb
  have hcomp:HasDerivAt (λ t=>∫x in br..(b t),f al x) (f al br*b') al:=w3.comp al hb
  simpa[mul_comm] using hcomp
 have B8:HasDerivAt (λ t=>∫x in br..(b t),(f t x-f al x)) 0 al:=by
  rw[hasDerivAt_iff_tendsto_slope_zero]
  simp only[Br,intervalIntegral.integral_same,sub_zero,smul_eq_mul]
  rw[Ht]
  intro η f4
  have sG:(al,br)∈interior (Gx (al-ε) (al+ε)×ˢ
   Gx (min a (br-(|b'| +1)* ε)) (max a (br+(|b'| +1)* ε))) :=by
   rw[interior_prod_eq,IJ,IJ]
   exact⟨⟨by linarith,by linarith⟩,
    ⟨IZ (min_le_right a _) (by nlinarith[abs_nonneg b']),
     Iq (by nlinarith[abs_nonneg b']) (Ho a _)⟩⟩
  have Fu:ContinuousAt (λ p:ℝ×ℝ=>f p.1 p.2) (al,br) :=
   lP.continuousAt (Jd.mp sG)
  obtain⟨va,BM,q8⟩:=Metric.continuousAt_iff.mp Fu (η/(4*(|b'| +1))) (by positivity)
  have CM:Gz (λ s:ℝ=>(s⁻¹)*(b (al+s)-br)) (𝓝[≠] 0) (𝓝 b') :=by
   have:=hasDerivAt_iff_tendsto_slope_zero.mp hb
   simpa[Br,smul_eq_mul] using this
  have CS:∀ᶠ s in 𝓝[≠] 0, |s⁻¹*(b (al+s)-br)-b'| < 1:=
   Ht.mp CM 1 zero_lt_one
  have CQ:∀ᶠ s in 𝓝[≠] 0, |s| < min ε (min (va/2) (va/(2*(|b'| +1)))) :=by
   have cI:0 < min ε (min (va/2) (va/(2*(|b'| +1)))) :=by positivity
   exact IH (Ji (HO 0 cI)) λ s hs=>by
    simpa[Real.dist_eq] using hs
  filter_upwards [CS,CQ,self_mem_nhdsWithin] with s ve wH DE
  have Dz:s≠0:=DE
  have DC: |s| < va/2:=Iq wH ((min_le_right _ _).trans (min_le_left _ _))
  have zL: |s| < va/(2*(|b'| +1)) :=Iq wH ((min_le_right _ _).trans (min_le_right _ _))
  have uN: |b (al+s)-br| ≤(|b'| +1)* |s| :=by
   have h1: |s⁻¹*(b (al+s)-br)| ≤ |b'| +1:=by
    have:=abs_sub_abs_le_abs_sub (s⁻¹*(b (al+s)-br)) b'
    linarith
   rw[abs_mul,abs_inv] at h1
   have zc:0 < |s| :=abs_pos.mpr Dz
   have:=(inv_mul_le_iff₀ zc).mp h1
   linarith
  have AA:∀x∈Set.uIcc br (b (al+s)), |f (al+s) x-f al x| ≤η/(2*(|b'| +1)) :=by
   intro x hx
   have BQ: |x-br| ≤ |b (al+s)-br| :=by
    rcases Set.mem_uIcc.mp hx with ⟨h1,h2⟩ | ⟨h1,h2⟩
    ·rw[abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)];linarith
    ·rw[Jn (by linarith),Jn (by linarith)];linarith
   have zw: |x-br| < va:=by
    have cI:0 < |b'| +1:=by positivity
    have yk:(|b'| +1)* |s| < va/2:=by
     have:=Iu zL cI
     have q1:(|b'| +1)*(va/(2*(|b'| +1)))=va/2:=by field_simp [cI.ne']
     linarith
    linarith
   have Fo:dist (al+s,x) (al,br) < va:=by
    rw[Prod.dist_eq]
    exact max_lt (by rw[Real.dist_eq,add_sub_cancel_left];linarith)
     (by rw[Real.dist_eq];exact zw)
   have Fm:dist (al,x) (al,br) < va:=by
    rw[Prod.dist_eq]
    exact max_lt (by simpa[Real.dist_eq] using BM)
     (by rw[Real.dist_eq];exact zw)
   have m0:=q8 Fo
   have fT:=q8 Fm
   rw[Real.dist_eq] at m0 fT
   have vB:=abs_sub_le (f (al+s) x) (f al br) (f al x)
   rw[abs_sub_comm (f al br) (f al x)] at vB
   have E4:η/(4*(|b'| +1))+η/(4*(|b'| +1))=η/(2*(|b'| +1)) :=by
    have Fv: |b'| +1≠0:=by positivity
    field_simp [Fv];ring
   linarith
  rw[Real.dist_eq,sub_zero,abs_mul,abs_inv]
  have q2: |∫x in br..(b (al+s)),(f (al+s) x-f al x)| ≤
   (η/(2*(|b'| +1)))* |b (al+s)-br| :=by
   have:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=br) (b:=b (al+s))
    (f:=λ x=>f (al+s) x-f al x) (C:=η/(2*(|b'| +1)))
    (λ x hx=>by rw[Real.norm_eq_abs];exact AA x (HR hx))
   simpa[Real.norm_eq_abs,abs_sub_comm] using this
  have zc:0 < |s| :=abs_pos.mpr Dz
  calc
   |s|⁻¹* |∫x in br..(b (al+s)),(f (al+s) x-f al x)|
   ≤ |s|⁻¹*((η/(2*(|b'| +1)))*((|b'| +1)* |s|)) :=by
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr zc.le)
    exact q2.trans (mul_le_mul_of_nonneg_left uN (by positivity))
   _=η/2:=by
    have cI:(|b'| +1)≠0:=by positivity
    field_simp [zc.ne',cI]
   _ < η:=by linarith
 have oQ:=(yB.add yl).add B8
 rw[add_zero] at oQ
 refine oQ.congr_of_eventuallyEq ?_
 have CM:∀ᶠ t in 𝓝 al, |t-al| < ε∧ |b t-br| < (|b'| +1)* ε:=by
  have hc:ContinuousAt b al:=hb.continuousAt
  have h1:=HO al rI
  have h2:∀ᶠ t in 𝓝 al, |b t-br| < (|b'| +1)* ε:=by
   obtain⟨δ,jr,q8⟩:=Metric.continuousAt_iff.mp hc ((|b'| +1)* ε) (by positivity)
   exact IH (HO al jr) λ t ht=>by
    simpa[Real.dist_eq,Br] using q8 ht
  exact(IH h1 λ t ht=>by simpa[Real.dist_eq] using ht).and h2
 filter_upwards [CM] with t ⟨Be,za⟩
 have rO:∀u v:ℝ,
  u∈Gx (min a (br-(|b'| +1)* ε)) (max a (br+(|b'| +1)* ε))→
  v∈Gx (min a (br-(|b'| +1)* ε)) (max a (br+(|b'| +1)* ε))→
  IntervalIntegrable (λ x=>f t x) volume u v:=by
  intro u v hu hv
  refine(lP.comp (continuousOn_const.prodMk G3) λ x hx=> ?_).intervalIntegrable
  rw[Set.uIcc] at hx
  refine⟨⟨by linarith[(abs_le.mp Be.le).1],by linarith[(abs_le.mp Be.le).2]⟩,?_⟩
  exact⟨(le_min hu.1 hv.1).trans hx.1,hx.2.trans (Iv hu.2 hv.2)⟩
 have vY:∀u v:ℝ,
  u∈Gx (min a (br-(|b'| +1)* ε)) (max a (br+(|b'| +1)* ε))→
  v∈Gx (min a (br-(|b'| +1)* ε)) (max a (br+(|b'| +1)* ε))→
  IntervalIntegrable (λ x=>f al x) volume u v:=by
  intro u v hu hv
  refine(lP.comp (continuousOn_const.prodMk G3) λ x hx=> ?_).intervalIntegrable
  rw[Set.uIcc] at hx
  exact⟨⟨by linarith,by linarith⟩,⟨(le_min hu.1 hv.1).trans hx.1,hx.2.trans (Iv hu.2 hv.2)⟩⟩
 have CW:a∈Gx (min a (br-(|b'| +1)* ε)) (max a (br+(|b'| +1)* ε)) :=
  ⟨min_le_left _ _,Hk _ _⟩
 have ug:br∈Gx (min a (br-(|b'| +1)* ε)) (max a (br+(|b'| +1)* ε)) :=
  ⟨(min_le_right _ _).trans (by nlinarith[abs_nonneg b']),
   (by nlinarith[abs_nonneg b'] :br≤br+(|b'| +1)* ε).trans (Ho _ _)⟩
 have v0:b t∈Gx (min a (br-(|b'| +1)* ε)) (max a (br+(|b'| +1)* ε)) :=
  ⟨(min_le_right _ _).trans (by linarith[(abs_le.mp za.le).1]),
   (show b t≤br+(|b'| +1)* ε by linarith[(abs_le.mp za.le).2]).trans (Ho _ _)⟩
 have x7:=intervalIntegral.integral_add_adjacent_intervals
  (rO a br CW ug) (rO br (b t) ug v0)
 have cQ:=intervalIntegral.integral_sub (rO br (b t) ug v0) (vY br (b t) ug v0)
 dsimp only[Pi.add_apply]
 linarith
lemma oE {f:ℝ→ℝ→ℝ} {η B:ℝ} (hB:2*η≤B)
 (hf:ContinuousOn (λ p:ℝ×ℝ=>f p.1 p.2) (Gx η (B-η)×ˢ Gx η (B-η))) :
 (∫af in η..(B-η),∫ag in η..(B-af),f af ag)=
  ∫ag in η..(B-η),∫af in η..(B-ag),f af ag:=by
 let S:=Set.Ioc η (B-η)
 let g:ℝ→ℝ→ℝ:=λ af ag=>if af+ag≤B then f af ag else 0
 have zO:∀af∈S,(∫ag in η..(B-af),f af ag)=∫ag in S,g af ag:=by
  intro af av
  have eP:η≤B-af:=by linarith[av.2]
  rw[intervalIntegral.integral_of_le eP]
  have cQ:Set.Ioc η (B-af) ⊆ S:=λ x hx=>⟨hx.1,by linarith[hx.2,av.1]⟩
  rw[←IS Hg,←IS Hg]
  refine GQ (GK _ λ ag=> ?_)
  by_cases h1:ag∈S
  ·have uk:ag∈Set.Ioc η (B-η) :=h1
   rw[H4 uk]
   dsimp only[g]
   by_cases h2:af+ag≤B
   ·rw[if_pos h2,H4 (show ag∈Set.Ioc η (B-af) from⟨uk.1,by linarith⟩)]
   ·rw[if_neg h2,Hm (λ hm=>h2 (by linarith[hm.2]))]
  ·have uk:ag ∉ Set.Ioc η (B-η) :=h1
   rw[Hm uk,Hm (λ hm=>h1 (cQ hm))]
 have zN:∀ag∈S,(∫af in η..(B-ag),f af ag)=∫af in S,g af ag:=by
  intro ag aC
  have eP:η≤B-ag:=by linarith[aC.2]
  rw[intervalIntegral.integral_of_le eP]
  have cQ:Set.Ioc η (B-ag) ⊆ S:=λ x hx=>⟨hx.1,by linarith[hx.2,aC.1]⟩
  rw[←IS Hg,←IS Hg]
  refine GQ (GK _ λ af=> ?_)
  by_cases h1:af∈S
  ·have uk:af∈Set.Ioc η (B-η) :=h1
   rw[H4 uk]
   dsimp only[g]
   by_cases h2:af+ag≤B
   ·rw[if_pos h2,H4 (show af∈Set.Ioc η (B-ag) from⟨uk.1,by linarith⟩)]
   ·rw[if_neg h2,Hm (λ hm=>h2 (by linarith[hm.2]))]
  ·have uk:af ∉ Set.Ioc η (B-η) :=h1
   rw[Hm uk,Hm (λ hm=>h1 (cQ hm))]
 rw[intervalIntegral.integral_of_le (by linarith:η≤B-η),
  intervalIntegral.integral_of_le (by linarith:η≤B-η),
  setIntegral_congr_fun Hg zO,
  setIntegral_congr_fun Hg zN]
 have tC:qu (Function.uncurry g) ((volume.restrict S).prod (volume.restrict S)) :=by
  have hcomp:IsCompact (Gx η (B-η)×ˢ Gx η (B-η)) :=Hw.prod Hw
  obtain⟨C,hC⟩:=hcomp.exists_bound_of_continuousOn hf
  have zY:AEStronglyMeasurable (Function.uncurry g) ((volume.restrict S).prod (volume.restrict S)) :=by
   have hf_m:AEStronglyMeasurable (Function.uncurry f) ((volume.restrict S).prod (volume.restrict S)) :=by
    have cQ:S×ˢ S ⊆ Gx η (B-η)×ˢ Gx η (B-η) :=
     Iy Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    rw[I0]
    exact(hf.mono cQ).aestronglyMeasurable (Hg.prod Hg)
   have B3:MeasurableSet {p:ℝ×ℝ | p.1+p.2≤B} :=
    measurableSet_le (GR.add GZ) GU
   have B6:Function.uncurry g=Set.indicator {p:ℝ×ℝ | p.1+p.2≤B} (Function.uncurry f) :=by
    ext ⟨af,ag⟩;simp[g,Set.indicator]
   rw[B6]
   exact hf_m.indicator B3
  have uR:IsFiniteMeasure ((volume.restrict S).prod (volume.restrict S)) :=by
   have:IsFiniteMeasure (volume.restrict S) :=⟨by simp[S,Real.volume_Ioc]⟩
   infer_instance
  refine(GN (max C 0)).mono' zY ?_
  rw[I0,ae_restrict_iff' (Hg.prod Hg)]
  refine GK _ λ p hp=> ?_
  change ‖if p.1+p.2≤B then f p.1 p.2 else 0‖ ≤ max C 0
  split_ifs
  ·exact(hC p ⟨Set.Ioc_subset_Icc_self hp.1,Set.Ioc_subset_Icc_self hp.2⟩).trans (Hk _ _)
  ·simp
 exact integral_integral_swap tC
lemma kv {v a₁ a₂:ℝ→ℝ→ℝ} {η B R:ℝ} (hB:2*η≤B)
 (pI:∀af ag,0≤v af ag) (pU:∀af ag,0≤a₁ af ag)
 (pT:∀af ag,0≤a₂ af ag) (ha_sum:∀af ag,a₁ af ag+a₂ af ag≤R)
 (Am:ContinuousOn (λ p:ℝ×ℝ=>v p.1 p.2) (Gx η (B-η)×ˢ Gx η (B-η)))
 (Au:ContinuousOn (λ p:ℝ×ℝ=>a₁ p.1 p.2) (Gx η (B-η)×ˢ Gx η (B-η)))
 (Ar:ContinuousOn (λ p:ℝ×ℝ=>a₂ p.1 p.2) (Gx η (B-η)×ˢ Gx η (B-η))) :
 (∫af in η..(B-η),(v af (B-af)*a₁ af (B-af)-v η (B-af)*a₁ η (B-af)))+
 (∫af in η..(B-η),(v af (B-af)*a₂ af (B-af)-v af η*a₂ af η)) -
 (∫af in η..(B-η),R*v af (B-af))≤0:=by
 have eP:η≤B-η:=by linarith
 have sI:∀ {F:ℝ→ℝ→ℝ},
  ContinuousOn (λ p:ℝ×ℝ=>F p.1 p.2) (Gx η (B-η)×ˢ Gx η (B-η))→
  ContinuousOn (λ af=>F af (B-af)) (Gx η (B-η)) :=λ hF=>
  hF.comp (G3.prodMk (continuousOn_const.sub G3))
   λ af av=>by
    show af∈Gx η (B-η)∧B-af∈Gx η (B-η)
    exact⟨av,⟨by linarith[av.2],by linarith[av.1]⟩⟩
 have xL:∀ {F:ℝ→ℝ→ℝ},
  ContinuousOn (λ p:ℝ×ℝ=>F p.1 p.2) (Gx η (B-η)×ˢ Gx η (B-η))→
  ContinuousOn (λ af=>F η (B-af)) (Gx η (B-η)) :=λ hF=>
  hF.comp (continuousOn_const.prodMk (continuousOn_const.sub G3))
   λ af av=>by
    show η∈Gx η (B-η)∧B-af∈Gx η (B-η)
    exact⟨⟨Hd,eP⟩,⟨by linarith[av.2],by linarith[av.1]⟩⟩
 have yI:∀ {F:ℝ→ℝ→ℝ},
  ContinuousOn (λ p:ℝ×ℝ=>F p.1 p.2) (Gx η (B-η)×ˢ Gx η (B-η))→
  ContinuousOn (λ af=>F af η) (Gx η (B-η)) :=λ hF=>
  hF.comp (G3.prodMk continuousOn_const)
   λ af av=>by
    show af∈Gx η (B-η)∧η∈Gx η (B-η)
    exact⟨av,⟨Hd,eP⟩⟩
 have zh:IntervalIntegrable (λ af=>v af (B-af)*a₁ af (B-af)-v η (B-af)*a₁ η (B-af))
  volume η (B-η) :=
  (((sI Am).mul (sI Au)).sub ((xL Am).mul (xL Au))).intervalIntegrable_of_Icc eP
 have zg:IntervalIntegrable (λ af=>v af (B-af)*a₂ af (B-af)-v af η*a₂ af η)
  volume η (B-η) :=
  (((sI Am).mul (sI Ar)).sub ((yI Am).mul (yI Ar))).intervalIntegrable_of_Icc eP
 have DV:IntervalIntegrable (λ af=>R*v af (B-af)) volume η (B-η) :=
  (continuousOn_const.mul (sI Am)).intervalIntegrable_of_Icc eP
 rw[←intervalIntegral.integral_add zh zg,←intervalIntegral.integral_sub (zh.add zg) DV]
 have Cp:=intervalIntegral.integral_mono_on eP ((zh.add zg).sub DV)
  (H3 (c:=(0:ℝ)))
  λ af _=>by
   have h1:0≤v η (B-af)*a₁ η (B-af) :=mul_nonneg (pI _ _) (pU _ _)
   have h2:0≤v af η*a₂ af η:=mul_nonneg (pI _ _) (pT _ _)
   have h3:v af (B-af)*(a₁ af (B-af)+a₂ af (B-af)-R)≤0:=
    mul_nonpos_of_nonneg_of_nonpos (pI _ _) (by linarith[ha_sum af (B-af)])
   linarith
 simpa using Cp
private def ay (T η ρ R t:ℝ) :ℝ:=R*(T-t)+2*ρ+2*η
private lemma jV (T η ρ R t:ℝ) :HasDerivAt (ay T η ρ R) (-R) t:=by
 unfold ay
 have h1:HasDerivAt (λ s=>T-s) (-1) t:=(Hx t).const_sub T
 have h2:=((h1.const_mul R).add_const (2*ρ)).add_const (2*η)
 have jO:R*(-1)= -R:=by ring
 rwa [jO] at h2
private lemma jW (T η ρ R:ℝ) :Continuous (ay T η ρ R) :=by
 unfold ay
 exact(((HA.mul (HA.sub Jm)).add HA).add
  HA)
private lemma gO {v:ℝ→ℝ→ℝ→ℝ} {al T η ρ R iu jA vL:ℝ}
 (dk:al≤T) (f4:0 < η) (uK:0 < ρ) (hR:0 < R)
 (dV:ContinuousOn (λ p:ℝ×ℝ×ℝ=>v p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al)))
 (q0:al≤ iu) (vy:jA≤T)
 (z4:vL≤ay T η ρ R jA-η/2) (zZ:vL≤ay T η ρ R al) :
 ContinuousOn (λ p:ℝ×ℝ=>∫ag in η..(ay T η ρ R p.1-p.2),v p.1 p.2 ag)
  (Gx iu jA×ˢ Gx (η/2) vL) :=by
 have xR:0≤R*(T-al) :=mul_nonneg hR.le (HY.mpr dk)
 have AN:η/2≤ay T η ρ R al:=by unfold ay;linarith
 have Ft:ContinuousOn (λ p:ℝ×ℝ=>ay T η ρ R p.1-p.2)
  (Gx iu jA×ˢ Gx (η/2) vL) :=
  (((jW T η ρ R).comp continuous_fst).sub continuous_snd).continuousOn
 have yp:Continuous (λ q:(ℝ×ℝ)×ℝ=>(q.1.1,q.1.2,q.2)) :=
  (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
 have hf_cont:ContinuousOn (λ q:(ℝ×ℝ)×ℝ=>v q.1.1 q.1.2 q.2)
  ((Gx iu jA×ˢ Gx (η/2) vL)×ˢ Gx (η/2) (ay T η ρ R al)) :=
  dV.comp yp.continuousOn λ⟨⟨t,af⟩,ag⟩ ⟨⟨ht,av⟩,aC⟩=>
   ⟨⟨q0.trans ht.1,ht.2.trans vy⟩,⟨av.1,av.2.trans zZ⟩,aC⟩
 refine aQ (X:=ℝ×ℝ) (c:=η/2) (d:=ay T η ρ R al) (a:=η)
  (f:=λ p ag=>v p.1 p.2 ag) (g:=λ p=>ay T η ρ R p.1-p.2)
  ⟨by linarith,by unfold ay;linarith⟩ AN Ft ?_ hf_cont
 rintro ⟨t,af⟩ ⟨ht,av⟩
 have h1:R*(T-jA)≤R*(T-t) :=mul_le_mul_of_nonneg_left (by linarith[ht.2]) hR.le
 have h2:R*(T-t)≤R*(T-al) :=mul_le_mul_of_nonneg_left (by linarith[ht.1,q0]) hR.le
 exact⟨by unfold ay at z4 ⊢;linarith[av.2],
  by unfold ay;linarith[av.1]⟩
private lemma l5 {v:ℝ→ℝ→ℝ→ℝ} {al T η ρ R:ℝ}
 (dk:al≤T) (f4:0 < η) (uK:0 < ρ) (hR:0 < R)
 (dV:ContinuousOn (λ p:ℝ×ℝ×ℝ=>v p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al))) :
 ContinuousOn (λ t=>∫af in η..(ay T η ρ R t-η),∫ag in η..(ay T η ρ R t-af),v t af ag)
  (Gx al T) :=by
 intro t ht
 set δ:=η/(4*R)
 have jr:0 < δ:=by positivity
 let iu:=max al (t-δ)
 let jA:=min T (t+δ)
 have tn:iu≤t:=Iv ht.1 (by linarith)
 have x3:t≤jA:=le_min ht.2 (by linarith)
 have yO:ContinuousOn (λ p:ℝ×ℝ=>∫ag in η..(ay T η ρ R p.1-p.2),v p.1 p.2 ag)
  (Gx iu jA×ˢ Gx (η/2) (ay T η ρ R iu-η)) :=by
  refine gO dk f4 uK hR dV (Hk _ _) (min_le_left _ _) ?_ ?_
  ·unfold ay
   have ub:jA-iu≤2*δ:=by
    have:jA≤t+δ:=min_le_right _ _
    have:t-δ≤ iu:=Ho _ _
    linarith
   have Gj:R*(jA-iu)≤η/2:=by
    have:R*(2*δ)=η/2:=by dsimp [δ];field_simp [hR.ne'];ring
    nlinarith
   linarith
  ·unfold ay;nlinarith[Hk al (t-δ)]
 have CL:ContinuousOn (λ s=>ay T η ρ R s-η) (Gx iu jA) :=
  ((jW T η ρ R).sub HA).continuousOn
 have yM:ContinuousOn
  (λ s=>∫af in η..(ay T η ρ R s-η),∫ag in η..(ay T η ρ R s-af),v s af ag)
  (Gx iu jA) :=
  aQ (c:=η/2) (d:=ay T η ρ R iu-η) (a:=η)
   (f:=λ s af=>∫ag in η..(ay T η ρ R s-af),v s af ag)
   (g:=λ s=>ay T η ρ R s-η)
   ⟨by linarith,by unfold ay;nlinarith[tn,ht.2]⟩
   (by unfold ay;nlinarith[tn,ht.2])
   CL
   (λ s hs=>⟨by unfold ay;nlinarith[hs.2,min_le_left T (t+δ)],
    by unfold ay;nlinarith[hs.1]⟩)
   yO
 have zW:Gx iu jA∈𝓝[Gx al T] t:=by
  rw[mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine⟨Set.Ioo (t-δ) (t+δ),Ioo_mem_nhds (by linarith) (by linarith),λ s hs=> ?_⟩
  exact⟨Iv hs.2.1 hs.1.1.le,le_min hs.2.2 hs.1.2.le⟩
 exact(yM t ⟨tn,x3⟩).mono_of_mem_nhdsWithin zW
private lemma ki {v vt:ℝ→ℝ→ℝ→ℝ} {al T η ρ R t ε s af xt:ℝ}
 (BA:al < T) (f4:0 < η) (uK:0 < ρ) (hR:0 < R)
 (ht:t∈Set.Ioo al T) (pG:al≤t-ε) (pF:t+ε≤T) (oj:(R+1)* ε≤η/4)
 (hs:s∈Set.Ioo (t-ε) (t+ε)) (av:af∈Gx η (ay T η ρ R t-η))
 (dV:ContinuousOn (λ p:ℝ×ℝ×ℝ=>v p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al)))
 (f6:ContinuousOn (λ p:ℝ×ℝ×ℝ=>vt p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al)))
 (xk:∀p∈Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al),
  ‖vt p.1 p.2.1 p.2.2‖ ≤xt)
 (yC:∀u∈Set.Ioo al T,∀x∈Gx (η/2) (ay T η ρ R al),
  ∀y∈Gx (η/2) (ay T η ρ R al),HasDerivAt (λ w=>v w x y) (vt u x y) u) :
 HasDerivAt (λ u=>∫ag in η..(ay T η ρ R u-af),v u af ag)
  ((∫ag in η..(ay T η ρ R s-af),vt s af ag)-R*v s af (ay T η ρ R s-af)) s:=by
 set ur:=min (s-(t-ε)) ((t+ε)-s)/2
 have BL:0 < ur:=by
  have h1:0 < s-(t-ε) :=by linarith[hs.1]
  have h2:0 < (t+ε)-s:=by linarith[hs.2]
  positivity
 have t3:ur≤ε:=by
  have h1:ur≤(s-(t-ε))/2:=GV (min_le_left _ _) (by norm_num)
  have h2:ur≤((t+ε)-s)/2:=GV (min_le_right _ _) (by norm_num)
  linarith
 have ve:al≤ s-ur:=by
  have:ur≤(s-(t-ε))/2:=GV (min_le_left _ _) (by norm_num)
  linarith[hs.1]
 have wH:s+ur≤T:=by
  have:ur≤((t+ε)-s)/2:=GV (min_le_right _ _) (by norm_num)
  linarith[hs.2]
 have Db:η/2+(R+1)*ur≤ay T η ρ R s-af:=by
  unfold ay at av ⊢
  have: |s-t| ≤ε:=abs_le.mpr ⟨by linarith[hs.1],by linarith[hs.2]⟩
  nlinarith[av.2,(abs_le.mp this).2,oj,t3]
 have yT:ay T η ρ R s-af+(R+1)*ur≤ay T η ρ R al:=by
  unfold ay;nlinarith[av.1,ve,oj,t3]
 have o4:af∈Gx (η/2) (ay T η ρ R al) :=
  ⟨by linarith[av.1],by unfold ay at av ⊢;nlinarith[ht.1,av.2]⟩
 have tF:=cW (f:=λ u ag=>v u af ag)
  (f' :=λ u ag=>vt u af ag) (a:=η) (br:=ay T η ρ R s-af) (b' := -R) (al:=s)
  (b:=λ u=>ay T η ρ R u-af) (ε:=ur) BL ((jV T η ρ R s).sub_const af) rfl ?_ ?_ ?_ (M:=xt) ?_
 ·simpa[sub_eq_add_neg,neg_mul] using tF
 ·refine dV.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk Jo)) ?_
  rintro ⟨u,ag⟩ ⟨hu,aC⟩
  have Bm:η/2≤ min η (ay T η ρ R s-af-(|-R| +1)*ur) :=by
   rw[abs_neg,abs_of_pos hR];exact le_min (by linarith) (by linarith)
  have Bn:max η (ay T η ρ R s-af+(|-R| +1)*ur)≤ay T η ρ R al:=by
   rw[abs_neg,abs_of_pos hR];exact Iv (by unfold ay;nlinarith) yT
  exact⟨⟨ve.trans hu.1,hu.2.trans wH⟩,o4,⟨Bm.trans aC.1,aC.2.trans Bn⟩⟩
 ·intro u hu ag aC
  exact yC u ⟨by linarith[ve,hu.1],by linarith[wH,hu.2]⟩ af o4 ag
   ⟨(le_min (by linarith) (by nlinarith:η/2≤ay T η ρ R s-af)).trans aC.1,
    aC.2.trans (Iv (by unfold ay;nlinarith) (by nlinarith:ay T η ρ R s-af≤ay T η ρ R al))⟩
 ·refine f6.comp (continuousOn_const.prodMk (continuousOn_const.prodMk G3)) ?_
  intro ag aC
  exact⟨⟨by linarith[ve],by linarith[wH]⟩,o4,
   ⟨(le_min (by linarith) (by nlinarith:η/2≤ay T η ρ R s-af)).trans aC.1,
    aC.2.trans (Iv (by unfold ay;nlinarith) (by nlinarith:ay T η ρ R s-af≤ay T η ρ R al))⟩⟩
 ·intro u hu ag aC
  have hp:(u,af,ag)∈Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al) :=
   ⟨⟨by linarith[ve,hu.1],by linarith[wH,hu.2]⟩,o4,
    ⟨(le_min (by linarith) (by nlinarith:η/2≤ay T η ρ R s-af)).trans aC.1,
     aC.2.trans (Iv (by unfold ay;nlinarith) (by nlinarith:ay T η ρ R s-af≤ay T η ρ R al))⟩⟩
  simpa[Real.norm_eq_abs] using xk (u,af,ag) hp
private lemma l0 {v vt a₁ dt a₂ dN lz lY r:ℝ→ℝ→ℝ→ℝ}
 {al T η ρ R E t:ℝ} (dk:al < T) (f4:0 < η) (uK:0 < ρ) (hR:0 < R)
 (ht:t∈Set.Ioo al T)
 (pI:∀af ag,0≤v t af ag) (pU:∀af ag,0≤a₁ t af ag)
 (pT:∀af ag,0≤a₂ t af ag) (ha_sum:∀af ag,a₁ t af ag+a₂ t af ag≤R)
 (dV:ContinuousOn (λ p:ℝ×ℝ×ℝ=>v p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al)))
 (pR:ContinuousOn (λ p:ℝ×ℝ×ℝ=>a₁ p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al)))
 (pQ:ContinuousOn (λ p:ℝ×ℝ×ℝ=>a₂ p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al)))
 (f6:ContinuousOn (λ p:ℝ×ℝ×ℝ=>vt p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al)))
 (pP:ContinuousOn (λ p:ℝ×ℝ×ℝ=>lz p.1 p.2.1 p.2.2*a₁ p.1 p.2.1 p.2.2+
  v p.1 p.2.1 p.2.2*dt p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al)))
 (pO:ContinuousOn (λ p:ℝ×ℝ×ℝ=>lY p.1 p.2.1 p.2.2*a₂ p.1 p.2.1 p.2.2+
  v p.1 p.2.1 p.2.2*dN p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al)))
 (rP:ContinuousOn (λ p:ℝ×ℝ×ℝ=>r p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al)))
 (vW:∀af∈Gx (η/2) (ay T η ρ R al),∀ag∈Gx (η/2) (ay T η ρ R al),
  HasDerivAt (λ x=>v t x ag*a₁ t x ag)
   (lz t af ag*a₁ t af ag+v t af ag*dt t af ag) af)
 (vV:∀af∈Gx (η/2) (ay T η ρ R al),∀ag∈Gx (η/2) (ay T η ρ R al),
  HasDerivAt (λ y=>v t af y*a₂ t af y)
   (lY t af ag*a₂ t af ag+v t af ag*dN t af ag) ag)
 (ye:∀af∈Gx (η/2) (ay T η ρ R al),∀ag∈Gx (η/2) (ay T η ρ R al),
  vt t af ag≤(lz t af ag*a₁ t af ag+v t af ag*dt t af ag)+
   (lY t af ag*a₂ t af ag+v t af ag*dN t af ag)+r t af ag)
 (xD:(∫af in η..(ay T η ρ R t-η),∫ag in η..(ay T η ρ R t-af),r t af ag)≤E) :
 (∫af in η..(ay T η ρ R t-η),
  ((∫ag in η..(ay T η ρ R t-af),vt t af ag)-R*v t af (ay T η ρ R t-af)))≤E:=by
 set B:=ay T η ρ R t
 have iS:η≤B-η:=by dsimp [B];unfold ay;nlinarith[ht.2]
 have f5:Gx η (B-η) ⊆ Gx (η/2) (ay T η ρ R al) :=λ x hx=>
  ⟨by linarith[hx.1],by dsimp [B] at hx;unfold ay at hx ⊢;nlinarith[ht.1,hx.2]⟩
 have yU:∀ {F:ℝ→ℝ→ℝ→ℝ},
  ContinuousOn (λ p:ℝ×ℝ×ℝ=>F p.1 p.2.1 p.2.2)
   (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ Gx (η/2) (ay T η ρ R al))→
  ContinuousOn (λ p:ℝ×ℝ=>F t p.1 p.2) (Gx η (B-η)×ˢ Gx η (B-η)) :=λ hF=>
  hF.comp (continuousOn_const.prodMk (continuousOn_fst.prodMk Jo))
   λ p hp=>⟨⟨ht.1.le,ht.2.le⟩,f5 hp.1,f5 hp.2⟩
 have Av:=yU dV
 have Ay:=yU pR
 have Ax:=yU pQ
 have xM:=yU f6
 have ud:=yU (F:=λ s x y=>lz s x y*a₁ s x y+v s x y*dt s x y) pP
 have vZ:=yU (F:=λ s x y=>lY s x y*a₂ s x y+v s x y*dN s x y) pO
 have Aw:=yU rP
 have h_inner:∀(F:ℝ→ℝ→ℝ),
  ContinuousOn (λ p:ℝ×ℝ=>F p.1 p.2) (Gx η (B-η)×ˢ Gx η (B-η))→
  ∀af∈Gx η (B-η),IntervalIntegrable (λ ag=>F af ag) volume η (B-af) :=λ F hF af av=>
  (hF.comp (continuousOn_const.prodMk G3) λ ag aC=>by
   show af∈Gx η (B-η)∧ag∈Gx η (B-η)
   exact⟨av,⟨aC.1,by linarith[aC.2,av.1]⟩⟩).intervalIntegrable_of_Icc (by linarith[av.2])
 have o5:∀(F:ℝ→ℝ→ℝ),
  ContinuousOn (λ p:ℝ×ℝ=>F p.1 p.2) (Gx η (B-η)×ˢ Gx η (B-η))→
  IntervalIntegrable (λ af=>∫ag in η..(B-af),F af ag) volume η (B-η) :=λ F hF=>
  (aQ (c:=η) (d:=B-η) (a:=η)
   (f:=F) (g:=λ af=>B-af) ⟨Hd,iS⟩ iS
   (continuousOn_const.sub G3)
   (λ af av=>⟨by linarith[av.2],by linarith[av.1]⟩) hF).intervalIntegrable_of_Icc iS
 have sD:∀af∈Gx η (B-η),
  (∫ag in η..(B-af),vt t af ag)≤
   (∫ag in η..(B-af),(lz t af ag*a₁ t af ag+v t af ag*dt t af ag))+
   (∫ag in η..(B-af),(lY t af ag*a₂ t af ag+v t af ag*dN t af ag))+
   (∫ag in η..(B-af),r t af ag) :=by
  intro af av
  have h1:=h_inner (λ x y=>lz t x y*a₁ t x y+v t x y*dt t x y) ud af av
  have h2:=h_inner (λ x y=>lY t x y*a₂ t x y+v t x y*dN t x y) vZ af av
  have hr:=h_inner (r t) Aw af av
  have eP:=intervalIntegral.integral_mono_on (by linarith[av.2] :η≤B-af)
   (h_inner (vt t) xM af av) ((h1.add h2).add hr) λ ag aC=>
   ye af (f5 av) ag (f5 ⟨aC.1,by linarith[aC.2,av.1]⟩)
  rw[intervalIntegral.integral_add (h1.add h2) hr,intervalIntegral.integral_add h1 h2] at eP
  exact eP
 have xc:ContinuousOn (λ af=>R*v t af (B-af)) (Gx η (B-η)) :=
  continuousOn_const.mul (Av.comp (G3.prodMk (continuousOn_const.sub G3))
   λ af av=>by
    show af∈Gx η (B-η)∧B-af∈Gx η (B-η)
    exact⟨av,⟨by linarith[av.2],by linarith[av.1]⟩⟩)
 have C3:=o5 (vt t) xM
 have Bu:=o5 (λ x y=>lz t x y*a₁ t x y+v t x y*dt t x y) ud
 have Bt:=o5 (λ x y=>lY t x y*a₂ t x y+v t x y*dN t x y) vZ
 have C4:=o5 (r t) Aw
 have C5:IntervalIntegrable (λ af=>R*v t af (B-af)) volume η (B-η) :=
  xc.intervalIntegrable_of_Icc iS
 have C2:(∫af in η..(B-η),((∫ag in η..(B-af),vt t af ag)-R*v t af (B-af)))≤
  (∫af in η..(B-η),∫ag in η..(B-af),
   (lz t af ag*a₁ t af ag+v t af ag*dt t af ag))+
  (∫af in η..(B-η),∫ag in η..(B-af),
   (lY t af ag*a₂ t af ag+v t af ag*dN t af ag))+
  (∫af in η..(B-η),∫ag in η..(B-af),r t af ag) -
  (∫af in η..(B-η),R*v t af (B-af)) :=by
  have eP:=intervalIntegral.integral_mono_on iS (C3.sub C5) (((Bu.add Bt).add C4).sub C5)
   λ af av=>by linarith[sD af av]
  rw[intervalIntegral.integral_sub ((Bu.add Bt).add C4) C5,
   intervalIntegral.integral_add (Bu.add Bt) C4,
   intervalIntegral.integral_add Bu Bt] at eP
  exact eP
 have D3:(∫af in η..(B-η),∫ag in η..(B-af),
  (lY t af ag*a₂ t af ag+v t af ag*dN t af ag))=
  ∫af in η..(B-η),(v t af (B-af)*a₂ t af (B-af)-v t af η*a₂ t af η) :=by
  refine intervalIntegral.integral_congr λ af av=> ?_
  rw[I1 iS] at av
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
   (λ ag aC=>by
    rw[I1 (by linarith[av.2])] at aC
    exact vV af (f5 av) ag (f5 ⟨aC.1,by linarith[aC.2,av.1]⟩))
   (h_inner (λ x y=>lY t x y*a₂ t x y+v t x y*dN t x y) vZ af av)
 have D4:(∫af in η..(B-η),∫ag in η..(B-af),
  (lz t af ag*a₁ t af ag+v t af ag*dt t af ag))=
  ∫af in η..(B-η),(v t af (B-af)*a₁ t af (B-af)-v t η (B-af)*a₁ t η (B-af)) :=by
  rw[oE (by linarith:2*η≤B) ud]
  have iR:(∫ag in η..(B-η),∫af in η..(B-ag),
   (lz t af ag*a₁ t af ag+v t af ag*dt t af ag))=
   ∫ag in η..(B-η),(v t (B-ag) ag*a₁ t (B-ag) ag-v t η ag*a₁ t η ag) :=by
   refine intervalIntegral.integral_congr λ ag aC=> ?_
   rw[I1 iS] at aC
   have pM:IntervalIntegrable (λ af=>lz t af ag*a₁ t af ag+v t af ag*dt t af ag)
    volume η (B-ag) :=
    (ud.comp (G3.prodMk continuousOn_const) λ af av=>by
     show af∈Gx η (B-η)∧ag∈Gx η (B-η)
     exact⟨⟨av.1,by linarith[av.2,aC.1]⟩,aC⟩).intervalIntegrable_of_Icc (by linarith[aC.2])
   exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (λ af av=>by
     rw[I1 (by linarith[aC.2])] at av
     exact vW af (f5 ⟨av.1,by linarith[av.2,aC.1]⟩) ag (f5 aC))
    pM
  rw[iR]
  have Ap:=intervalIntegral.integral_comp_sub_left
   (λ ag=>v t (B-ag) ag*a₁ t (B-ag) ag-v t η ag*a₁ t η ag) B
   (a:=η) (b:=B-η)
  have Ah:B-(B-η)=η:=by ring
  rw[Ah] at Ap
  rw[←Ap]
  refine intervalIntegral.integral_congr λ af _=> ?_
  have:B-(B-af)=af:=by ring
  rw[this]
 have Bq:=kv (by linarith:2*η≤B)
  pI pU pT ha_sum Av Ay Ax
 linarith
lemma jB {v vt a₁ dt a₂ dN lz lY r:ℝ→ℝ→ℝ→ℝ}
 {al T η ρ R E:ℝ} (dk:al < T) (f4:0 < η) (uK:0 < ρ) (hR:0 < R)
 (pI:∀t af ag,0≤v t af ag)
 (pU:∀t af ag,0≤a₁ t af ag)
 (pT:∀t af ag,0≤a₂ t af ag)
 (ha_sum:∀t∈Gx al T,∀af ag,a₁ t af ag+a₂ t af ag≤R)
 (dV:ContinuousOn (λ p:ℝ×ℝ×ℝ=>v p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (R*(T-al)+2*ρ+2*η)×ˢ
   Gx (η/2) (R*(T-al)+2*ρ+2*η)))
 (pR:ContinuousOn (λ p:ℝ×ℝ×ℝ=>a₁ p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (R*(T-al)+2*ρ+2*η)×ˢ
   Gx (η/2) (R*(T-al)+2*ρ+2*η)))
 (pQ:ContinuousOn (λ p:ℝ×ℝ×ℝ=>a₂ p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (R*(T-al)+2*ρ+2*η)×ˢ
   Gx (η/2) (R*(T-al)+2*ρ+2*η)))
 (f6:ContinuousOn (λ p:ℝ×ℝ×ℝ=>vt p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (R*(T-al)+2*ρ+2*η)×ˢ
   Gx (η/2) (R*(T-al)+2*ρ+2*η)))
 (pP:ContinuousOn (λ p:ℝ×ℝ×ℝ=>lz p.1 p.2.1 p.2.2*a₁ p.1 p.2.1 p.2.2+
  v p.1 p.2.1 p.2.2*dt p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (R*(T-al)+2*ρ+2*η)×ˢ
   Gx (η/2) (R*(T-al)+2*ρ+2*η)))
 (pO:ContinuousOn (λ p:ℝ×ℝ×ℝ=>lY p.1 p.2.1 p.2.2*a₂ p.1 p.2.1 p.2.2+
  v p.1 p.2.1 p.2.2*dN p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (R*(T-al)+2*ρ+2*η)×ˢ
   Gx (η/2) (R*(T-al)+2*ρ+2*η)))
 (rP:ContinuousOn (λ p:ℝ×ℝ×ℝ=>r p.1 p.2.1 p.2.2)
  (Gx al T×ˢ Gx (η/2) (R*(T-al)+2*ρ+2*η)×ˢ
   Gx (η/2) (R*(T-al)+2*ρ+2*η)))
 (yC:∀t∈Set.Ioo al T,∀af∈Gx (η/2) (R*(T-al)+2*ρ+2*η),
  ∀ag∈Gx (η/2) (R*(T-al)+2*ρ+2*η),
  HasDerivAt (λ s=>v s af ag) (vt t af ag) t)
 (vW:∀t∈Set.Ioo al T,∀af∈Gx (η/2) (R*(T-al)+2*ρ+2*η),
  ∀ag∈Gx (η/2) (R*(T-al)+2*ρ+2*η),
  HasDerivAt (λ x=>v t x ag*a₁ t x ag)
   (lz t af ag*a₁ t af ag+v t af ag*dt t af ag) af)
 (vV:∀t∈Set.Ioo al T,∀af∈Gx (η/2) (R*(T-al)+2*ρ+2*η),
  ∀ag∈Gx (η/2) (R*(T-al)+2*ρ+2*η),
  HasDerivAt (λ y=>v t af y*a₂ t af y)
   (lY t af ag*a₂ t af ag+v t af ag*dN t af ag) ag)
 (ye:∀t∈Set.Ioo al T,∀af∈Gx (η/2) (R*(T-al)+2*ρ+2*η),
  ∀ag∈Gx (η/2) (R*(T-al)+2*ρ+2*η),
  vt t af ag≤(lz t af ag*a₁ t af ag+v t af ag*dt t af ag)+
   (lY t af ag*a₂ t af ag+v t af ag*dN t af ag)+r t af ag)
 (xD:∀t∈Set.Ioo al T,
  (∫af in η..(R*(T-t)+2*ρ+η),∫ag in η..(R*(T-t)+2*ρ+2*η-af),
   r t af ag)≤E) :
 (∫af in η..(2*ρ+η),∫ag in η..(2*ρ+2*η-af),v T af ag)≤
  (∫af in η..(R*(T-al)+2*ρ+η),
   ∫ag in η..(R*(T-al)+2*ρ+2*η-af),v al af ag)+E*(T-al) :=by
 have AL:ay T η ρ R al=R*(T-al)+2*ρ+2*η:=rfl
 have q7:IsCompact (Gx al T×ˢ Gx (η/2) (ay T η ρ R al)×ˢ
  Gx (η/2) (ay T η ρ R al)) :=
  Hw.prod (Hw.prod Hw)
 obtain⟨Mv,FK⟩:=q7.exists_bound_of_continuousOn dV
 obtain⟨xt,xk⟩:=q7.exists_bound_of_continuousOn f6
 let J:ℝ→ℝ:=λ t=>∫af in η..(ay T η ρ R t-η),
  ∫ag in η..(ay T η ρ R t-af),v t af ag
 have xm:ContinuousOn J (Gx al T) :=l5 dk.le f4 uK hR dV
 have sK:∀t∈Set.Ioo al T,∃d:ℝ,HasDerivAt J d t∧d≤E:=by
  intro t ht
  set ε:=min (min (t-al) (T-t)) (η/(4*(R+1)))/2
  have rI:0 < ε:=by
   have h1:0 < t-al:=by linarith[ht.1]
   have h2:0 < T-t:=by linarith[ht.2]
   have h3:0 < η/(4*(R+1)) :=by positivity
   positivity
  have pG:al≤t-ε:=by
   have h1:ε≤(t-al)/2:=
    GV ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
   linarith[ht.1]
  have pF:t+ε≤T:=by
   have h1:ε≤(T-t)/2:=
    GV ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
   linarith[ht.2]
  have oj:(R+1)* ε≤η/4:=by
   have h1:ε≤(η/(4*(R+1)))/2:=
    GV (min_le_right _ _) (by norm_num)
   have cI:(0:ℝ) < R+1:=by linarith
   have:=mul_le_mul_of_nonneg_left h1 cI.le
   have q1:(R+1)*((η/(4*(R+1)))/2)=η/8:=by field_simp [cI.ne'];ring
   linarith
  have iS:η≤ay T η ρ R t-η:=by unfold ay;nlinarith[ht.2]
  have sL:ContinuousOn
   (λ p:ℝ×ℝ=>∫ag in η..(ay T η ρ R p.1-p.2),v p.1 p.2 ag)
   (Gx (t-ε) (t+ε)×ˢ
    Gx (min η (ay T η ρ R t-η-(|-R| +1)* ε))
     (max η (ay T η ρ R t-η+(|-R| +1)* ε))) :=by
   rw[abs_neg,abs_of_pos hR]
   have Bm:η/2≤ min η (ay T η ρ R t-η-(R+1)* ε) :=
    le_min (by linarith) (by unfold ay;nlinarith[ht.2,oj])
   have Ct:max η (ay T η ρ R t-η+(R+1)* ε)≤ay T η ρ R (t+ε)-η/2:=
    Iv (by unfold ay;nlinarith[pF]) (by unfold ay;nlinarith[oj])
   have Cs:max η (ay T η ρ R t-η+(R+1)* ε)≤ay T η ρ R al:=
    Iv (by unfold ay;nlinarith) (by unfold ay;nlinarith[pG,oj])
   exact(gO dk.le f4 uK hR dV pG pF Ct Cs).mono
    (Iy Set.Subset.rfl λ x hx=>⟨Bm.trans hx.1,hx.2⟩)
  let dI:ℝ→ℝ→ℝ:=λ s af=>
   (∫ag in η..(ay T η ρ R s-af),vt s af ag)-R*v s af (ay T η ρ R s-af)
  have vX:ContinuousOn (λ af=>dI t af)
   (Gx (min η (ay T η ρ R t-η)) (max η (ay T η ρ R t-η))) :=by
   rw[min_eq_left iS,Jh iS]
   have ue:ContinuousOn (λ af=>∫ag in η..(ay T η ρ R t-af),vt t af ag)
    (Gx η (ay T η ρ R t-η)) :=by
    refine aQ (c:=η/2) (d:=ay T η ρ R al) (a:=η)
     (f:=λ af ag=>vt t af ag) (g:=λ af=>ay T η ρ R t-af)
     ⟨by linarith,by unfold ay;nlinarith⟩ (by unfold ay;nlinarith)
     (continuousOn_const.sub G3)
     (λ af av=>⟨by linarith[av.2],by unfold ay;nlinarith[ht.1,av.1]⟩) ?_
    refine f6.comp (continuousOn_const.prodMk (continuousOn_fst.prodMk Jo)) ?_
    rintro ⟨af,ag⟩ ⟨av,aC⟩
    show t∈Gx al T∧af∈Gx (η/2) (ay T η ρ R al)∧
     ag∈Gx (η/2) (ay T η ρ R al)
    exact⟨⟨ht.1.le,ht.2.le⟩,
     ⟨by linarith[av.1],by unfold ay at av ⊢;nlinarith[ht.1,av.2]⟩,aC⟩
   have wI:ContinuousOn (λ af=>R*v t af (ay T η ρ R t-af))
    (Gx η (ay T η ρ R t-η)) :=by
    refine continuousOn_const.mul (dV.comp
     (continuousOn_const.prodMk (G3.prodMk (continuousOn_const.sub G3))) ?_)
    intro af av
    show t∈Gx al T∧af∈Gx (η/2) (ay T η ρ R al)∧
     ay T η ρ R t-af∈Gx (η/2) (ay T η ρ R al)
    exact⟨⟨ht.1.le,ht.2.le⟩,
     ⟨by linarith[av.1],by unfold ay at av ⊢;nlinarith[ht.1,av.2]⟩,
     ⟨by linarith[av.2],by unfold ay;nlinarith[ht.1,av.1]⟩⟩
   exact ue.sub wI
  have AP:=cW
   (f:=λ s af=>∫ag in η..(ay T η ρ R s-af),v s af ag)
   (f' :=dI) (a:=η) (br:=ay T η ρ R t-η)
   (b' := -R) (al:=t) (b:=λ s=>ay T η ρ R s-η) (ε:=ε) rI
   ((jV T η ρ R t).sub_const η) rfl
   sL
   (λ s hs af av=>by
    rw[min_eq_left iS,Jh iS] at av
    exact ki dk f4 uK hR ht pG pF oj hs av
     dV f6 xk yC)
   vX (M:=(ay T η ρ R al+1)*max xt 0+R*max Mv 0) ?_
  ·have yP:(∫ag in η..(ay T η ρ R t-(ay T η ρ R t-η)),v t (ay T η ρ R t-η) ag)=0:=by
    have:ay T η ρ R t-(ay T η ρ R t-η)=η:=by ring
    rw[this,intervalIntegral.integral_same]
   rw[yP,mul_zero,add_zero] at AP
   refine⟨∫af in η..(ay T η ρ R t-η),dI t af,AP,?_⟩
   refine l0 dk f4 uK hR ht (pI t) (pU t) (pT t)
    (ha_sum t ⟨ht.1.le,ht.2.le⟩) dV pR pQ f6 pP pO rP
    (vW t ht) (vV t ht) (ye t ht) ?_
   have h1:ay T η ρ R t-η=R*(T-t)+2*ρ+η:=by unfold ay;ring
   rw[h1];exact xD t ht
  ·intro s hs af av
   rw[min_eq_left iS,Jh iS] at av
   have vF:al≤ s:=by linarith[pG,hs.1]
   have zM:s≤T:=by linarith[pF,hs.2]
   have tJ:η/2≤ay T η ρ R s-af:=by unfold ay at av ⊢;nlinarith[av.2,hs.2,oj]
   have tK:ay T η ρ R s-af≤ay T η ρ R al:=by unfold ay;nlinarith[av.1,vF]
   have wc:af∈Gx (η/2) (ay T η ρ R al) :=
    ⟨by linarith[av.1],by unfold ay at av ⊢;nlinarith[ht.1,av.2]⟩
   have Ce: |∫ag in η..(ay T η ρ R s-af),vt s af ag| ≤
    (max xt 0)* |ay T η ρ R s-af-η| :=by
    have:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=η) (b:=ay T η ρ R s-af)
     (f:=λ ag=>vt s af ag) (C:=max xt 0) λ ag aC=>by
      have yW:ag∈Gx (η/2) (ay T η ρ R al) :=
       Io ⟨by linarith,by unfold ay;nlinarith⟩ ⟨tJ,tK⟩
        (HR aC)
      exact(xk (s,af,ag) ⟨⟨vF,zM⟩,wc,yW⟩).trans (Hk _ _)
    simpa[Real.norm_eq_abs] using this
   have uQ: |ay T η ρ R s-af-η| ≤ay T η ρ R al+1:=by
    rw[abs_le];exact⟨by linarith[tJ],by linarith[tK]⟩
   have Dw: |v s af (ay T η ρ R s-af)| ≤ max Mv 0:=by
    have h1:=FK (s,af,ay T η ρ R s-af) ⟨⟨vF,zM⟩,wc,⟨tJ,tK⟩⟩
    rw[Real.norm_eq_abs] at h1
    exact h1.trans (Hk _ _)
   dsimp [dI]
   have vB:=abs_sub (∫ag in η..(ay T η ρ R s-af),vt s af ag) (R*v s af (ay T η ρ R s-af))
   rw[abs_mul,abs_of_pos hR] at vB
   have DQ:max xt 0* |ay T η ρ R s-af-η| ≤(ay T η ρ R al+1)*max xt 0:=by
    nlinarith[Ho xt 0]
   nlinarith[Ho Mv 0]
 have AG:AntitoneOn (λ t=>J t-E*t) (Gx al T) :=by
  refine antitoneOn_of_deriv_nonpos (convex_Icc al T)
   (xm.sub (continuousOn_const.mul G3)) ?_ ?_
  ·intro t ht
   rw[IJ] at ht
   obtain⟨d,hd,_⟩:=sK t ht
   exact(hd.sub ((Hx t).const_mul E)).differentiableAt.differentiableWithinAt
  ·intro t ht
   rw[IJ] at ht
   obtain⟨d,hd,Gf⟩:=sK t ht
   have hE:HasDerivAt (λ s=>E*s) E t:=by
    simpa[mul_one] using(Hx t).const_mul E
   have CF:HasDerivAt (λ s=>J s-E*s) (d-E) t:=hd.sub hE
   rw[CF.deriv]
   linarith
 have eP:=AG ⟨Hd,dk.le⟩ ⟨dk.le,Hd⟩ dk.le
 dsimp only[J] at eP
 have De:ay T η ρ R T-η=2*ρ+η:=by unfold ay;ring
 have Dd:∀af,ay T η ρ R T-af=2*ρ+2*η-af:=λ _=>by unfold ay;ring
 have AY:ay T η ρ R al-η=R*(T-al)+2*ρ+η:=by unfold ay;ring
 have AW:∀af,ay T η ρ R al-af=R*(T-al)+2*ρ+2*η-af:=λ _=>by unfold ay;ring
 simp_rw [De,Dd,AY,AW] at eP
 linarith
end TriangleHJ
section SoftmaxSupersol
lemma mz {m:ℕ} (w a b:Fin m→ℝ)
 (xy:∀k,0≤w k) (x1:∑k,w k=1)
 (oq:∀j k,0≤(a j-a k)*(b j-b k)) :
 (∑k,w k*a k)*(∑k,w k*b k)≤∑k,w k*a k*b k:=by
 have Ge:2*((∑k,w k*a k*b k)-(∑k,w k*a k)*(∑k,w k*b k))=
  ∑j:Fin m,∑k:Fin m,w j*w k*(a j-a k)*(b j-b k) :=by
  have h1:∀j k:Fin m,
   w j*w k*(a j-a k)*(b j-b k)=
    (w j*a j*b j)*w k+w j*(w k*a k*b k) -
    (w j*a j)*(w k*b k)-(w j*b j)*(w k*a k) :=λ j k=>by ring
  simp_rw [h1,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,x1]
  ring
 have yj:0≤∑j:Fin m,∑k:Fin m,w j*w k*(a j-a k)*(b j-b k) :=
  Hi λ j _=>Hi λ k _=>by
   have:w j*w k*(a j-a k)*(b j-b k)=(w j*w k)*((a j-a k)*(b j-b k)) :=by ring
   rw[this]
   exact mul_nonneg (mul_nonneg (xy j) (xy k)) (oq j k)
 linarith
lemma gx {m:ℕ} (hm:0 < m) {lam:ℝ} (fJ:0 < lam)
 (a b:Fin m→ℝ) {D:ℝ} (hD:∀k, |a k-b k| ≤D) :
 |(1/lam)*Gu (∑k,Gs (lam*a k)) -
  (1/lam)*Gu (∑k,Gs (lam*b k))| ≤D:=by
 have lN:(Gy:Finset (Fin m)).Nonempty:=⟨⟨0,hm⟩,Finset.mem_univ _⟩
 have xF:0 < ∑k:Fin m,Gs (lam*a k) :=
  H6 (λ k _=>Real.exp_pos _) lN
 have xE:0 < ∑k:Fin m,Gs (lam*b k) :=
  H6 (λ k _=>Real.exp_pos _) lN
 have yt:∑k:Fin m,Gs (lam*a k)≤
  Gs (lam*D)*∑k:Fin m,Gs (lam*b k) :=by
  rw[Finset.mul_sum]
  refine G0 λ k _=> ?_
  rw[←Real.exp_add]
  exact G1.mpr (by nlinarith[(abs_le.mp (hD k)).2])
 have yr:∑k:Fin m,Gs (lam*b k)≤
  Gs (lam*D)*∑k:Fin m,Gs (lam*a k) :=by
  rw[Finset.mul_sum]
  refine G0 λ k _=> ?_
  rw[←Real.exp_add]
  exact G1.mpr (by nlinarith[(abs_le.mp (hD k)).1])
 have xK:Gu (∑k,Gs (lam*a k))-Gu (∑k,Gs (lam*b k))≤lam*D:=by
  have:=IU xF yt
  rw[Ju (Real.exp_pos _).ne' xE.ne',Real.log_exp] at this
  linarith
 have xJ:Gu (∑k,Gs (lam*b k))-Gu (∑k,Gs (lam*a k))≤lam*D:=by
  have:=IU xE yr
  rw[Ju (Real.exp_pos _).ne' xF.ne',Real.log_exp] at this
  linarith
 rw[abs_le]
 constructor
 ·have:(1/lam)*(Gu (∑k,Gs (lam*a k))-Gu (∑k,Gs (lam*b k)))≥
   (1/lam)*(-(lam*D)) :=by nlinarith[IY.mpr fJ]
  have q1:(1/lam)*(-(lam*D))= -D:=by field_simp [fJ.ne']
  linarith
 ·have:(1/lam)*(Gu (∑k,Gs (lam*a k))-Gu (∑k,Gs (lam*b k)))≤
   (1/lam)*(lam*D) :=by nlinarith[IY.mpr fJ]
  have q1:(1/lam)*(lam*D)=D:=by field_simp [fJ.ne']
  linarith
lemma iw {ψ vh:ℝ→ℝ}
 (lP:ContinuousOn ψ (Set.Ici 0))
 (hd:∀x > 0,HasDerivAt ψ (vh x) x)
 (oq:MonotoneOn vh (Set.Ioi 0))
 {y:ℝ} (hy:0 < y) {x:ℝ} (hx:0≤x) :
 ψ y+vh y*(x-y)≤ψ x:=by
 rcases lt_trichotomy x y with zv | rfl | Em
 ·obtain⟨c,hc,tq⟩:=HS ψ vh zv
   (lP.mono λ z hz=>hx.trans hz.1)
   (λ z hz=>hd z (IZ hx hz.1))
  have EO:vh c≤vh y:=oq (IZ hx hc.1) hy hc.2.le
  have j9:ψ y-ψ x=vh c*(y-x) :=by
   have:y-x≠0:=by linarith
   field_simp [this] at tq
   linarith
  nlinarith
 ·simp
 ·obtain⟨c,hc,tq⟩:=HS ψ vh Em
   (lP.mono λ z hz=>hy.le.trans hz.1)
   (λ z hz=>hd z (lt_trans hy hz.1))
  have EO:vh y≤vh c:=oq hy (lt_trans hy hc.1) hc.1.le
  have j9:ψ x-ψ y=vh c*(x-y) :=by
   have:x-y≠0:=by linarith
   field_simp [this] at tq
   linarith
  nlinarith
def ah (η S:ℝ) (N:ℕ) (k:Fin (N+1)) :ℝ:=
 η+(k.val:ℝ)*(S-η)/(N:ℝ)
def cf (ψ₁ ψ₂ ai:ℝ→ℝ) (η S lam:ℝ) (N:ℕ) (t af ag:ℝ) :ℝ:=
 (1/lam)*Gu (∑k:Fin (N+1),
  Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
   ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))))
def bV (ψ₁ ψ₂ ai:ℝ→ℝ) (η S lam:ℝ) (N:ℕ) (t af ag:ℝ)
 (k:Fin (N+1)) :ℝ:=
 Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
  ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k)))/
 ∑j:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N j))+
  ai (ah η S N j)*(ag-ah η S N j)+ψ₂ (ah η S N j)))
def c7 (ψ₁ aL ψ₂ ai:ℝ→ℝ) (η S lam:ℝ) (N:ℕ) (t af ag:ℝ) :ℝ:=
 ∑k:Fin (N+1),bV ψ₁ ψ₂ ai η S lam N t af ag k*
  (ai (ah η S N k)*aL (af+t*ai (ah η S N k)))
def cO (ψ₁ aL ψ₂ ai:ℝ→ℝ) (η S lam:ℝ) (N:ℕ) (t af ag:ℝ) :ℝ:=
 ∑k:Fin (N+1),bV ψ₁ ψ₂ ai η S lam N t af ag k*
  aL (af+t*ai (ah η S N k))
def bC (ψ₁ ψ₂ ai:ℝ→ℝ) (η S lam:ℝ) (N:ℕ) (t af ag:ℝ) :ℝ:=
 ∑k:Fin (N+1),bV ψ₁ ψ₂ ai η S lam N t af ag k*ai (ah η S N k)
def dH (ψ₁ aL ψ₂ ai:ℝ→ℝ) (η S lam:ℝ) (N:ℕ) (t af ag:ℝ) :ℝ:=
 lam*(c7 ψ₁ aL ψ₂ ai η S lam N t af ag -
  cO ψ₁ aL ψ₂ ai η S lam N t af ag*bC ψ₁ ψ₂ ai η S lam N t af ag)
lemma gj (ψ₁ ψ₂ ai:ℝ→ℝ) (η S lam:ℝ) (N:ℕ) (t af ag:ℝ) (k:Fin (N+1)) :
 0≤bV ψ₁ ψ₂ ai η S lam N t af ag k:=by
 unfold bV
 exact div_nonneg (Real.exp_pos _).le (Hi λ _ _=>(Real.exp_pos _).le)
lemma mI (ψ₁ ψ₂ ai:ℝ→ℝ) (η S lam:ℝ) (N:ℕ) (t af ag:ℝ) :
 ∑k:Fin (N+1),bV ψ₁ ψ₂ ai η S lam N t af ag k=1:=by
 unfold bV
 rw[←Finset.sum_div]
 have cI:0 < ∑j:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N j))+
  ai (ah η S N j)*(ag-ah η S N j)+ψ₂ (ah η S N j))) :=
  H6 (λ _ _=>Real.exp_pos _) Ha
 exact div_self cI.ne'
lemma kl {ψ₁ aL ψ₂ ai:ℝ→ℝ} {η S lam:ℝ} (f4:0 < η) (ce:η≤S)
 (fJ:0 < lam) (N:ℕ)
 (sA:∀x > 0,HasDerivAt ψ₁ (aL x) x)
 (df:∀x > 0,0≤ai x)
 {t af ag:ℝ} (ht:0≤t) (av:0 < af) :
 HasDerivAt (λ s=>cf ψ₁ ψ₂ ai η S lam N s af ag)
  (c7 ψ₁ aL ψ₂ ai η S lam N t af ag) t:=by
 have bE:∀k:Fin (N+1),0 < ah η S N k:=λ k=>by
  unfold ah;have:0≤(k.val:ℝ)*(S-η)/(N:ℝ) :=by positivity
  linarith
 have me:HasDerivAt (λ s=>∑k:Fin (N+1),
  Gs (lam*(ψ₁ (af+s*ai (ah η S N k))+
   ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))))
  (∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
   ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k)))*
   (lam*(aL (af+t*ai (ah η S N k))*ai (ah η S N k)))) t:=by
  refine HM λ k _=> ?_
  have hz:0≤ai (ah η S N k) :=df _ (bE k)
  have tH:HasDerivAt (λ s=>af+s*ai (ah η S N k)) (ai (ah η S N k)) t:=by
   simpa using((Hx t).mul_const (ai (ah η S N k))).const_add af
  have h1:HasDerivAt (λ s=>ψ₁ (af+s*ai (ah η S N k)))
   (aL (af+t*ai (ah η S N k))*ai (ah η S N k)) t:=
   (sA _ (by nlinarith)).comp t tH
  exact(((h1.add_const _).add_const _).const_mul lam).exp
 have kU:0 < ∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
  ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))) :=
  H6 (λ _ _=>Real.exp_pos _) Ha
 have qL:=(me.log kU.ne').const_mul (1/lam)
 have jO:(1/lam)*((∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
  ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k)))*
  (lam*(aL (af+t*ai (ah η S N k))*ai (ah η S N k))))/
  ∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
  ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))))=
  c7 ψ₁ aL ψ₂ ai η S lam N t af ag:=by
  unfold c7 bV
  rw[Finset.sum_div,Finset.mul_sum]
  refine GJ rfl λ k _=> ?_
  field_simp [fJ.ne',kU.ne']
 rwa [jO] at qL
lemma jE {ψ₁ aL ψ₂ ai:ℝ→ℝ} {η S lam:ℝ} (f4:0 < η) (ce:η≤S)
 (fJ:0 < lam) (N:ℕ)
 (sA:∀x > 0,HasDerivAt ψ₁ (aL x) x)
 (df:∀x > 0,0≤ai x)
 {t af ag:ℝ} (ht:0≤t) (av:0 < af) :
 HasDerivAt (λ x=>cf ψ₁ ψ₂ ai η S lam N t x ag)
  (cO ψ₁ aL ψ₂ ai η S lam N t af ag) af:=by
 have bE:∀k:Fin (N+1),0 < ah η S N k:=λ k=>by
  unfold ah
  have tI:0≤S-η:=HY.mpr ce
  have:0≤(k.val:ℝ)*(S-η)/(N:ℝ) :=by positivity
  linarith
 have me:HasDerivAt (λ x=>∑k:Fin (N+1),
  Gs (lam*(ψ₁ (x+t*ai (ah η S N k))+
   ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))))
  (∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
   ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k)))*
   (lam*aL (af+t*ai (ah η S N k)))) af:=by
  refine HM λ k _=> ?_
  have hz:0≤ai (ah η S N k) :=df _ (bE k)
  have h1:HasDerivAt (λ x=>ψ₁ (x+t*ai (ah η S N k)))
   (aL (af+t*ai (ah η S N k))) af:=by
   have tH:HasDerivAt (λ x=>x+t*ai (ah η S N k)) 1 af:=
    (Hx af).add_const _
   have hcomp:HasDerivAt (λ x=>ψ₁ (x+t*ai (ah η S N k)))
    (aL (af+t*ai (ah η S N k))*1) af:=
    (sA (af+t*ai (ah η S N k)) (by nlinarith)).comp af tH
   simpa[mul_one] using hcomp
  exact(((h1.add_const _).add_const _).const_mul lam).exp
 have kU:0 < ∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
  ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))) :=
  H6 (λ _ _=>Real.exp_pos _) Ha
 have qL:=(me.log kU.ne').const_mul (1/lam)
 have jO:(1/lam)*((∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
  ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k)))*
  (lam*aL (af+t*ai (ah η S N k))))/
  ∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
  ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))))=
  cO ψ₁ aL ψ₂ ai η S lam N t af ag:=by
  unfold cO bV
  rw[Finset.sum_div,Finset.mul_sum]
  refine GJ rfl λ k _=> ?_
  field_simp [fJ.ne',kU.ne']
 rwa [jO] at qL
lemma jD {ψ₁ ψ₂ ai:ℝ→ℝ} {η S lam:ℝ} (fJ:0 < lam) (N:ℕ)
 (t af ag:ℝ) :
 HasDerivAt (λ y=>cf ψ₁ ψ₂ ai η S lam N t af y)
  (bC ψ₁ ψ₂ ai η S lam N t af ag) ag:=by
 have me:HasDerivAt (λ y=>∑k:Fin (N+1),
  Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
   ai (ah η S N k)*(y-ah η S N k)+ψ₂ (ah η S N k))))
  (∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
   ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k)))*
   (lam*ai (ah η S N k))) ag:=by
  refine HM λ k _=> ?_
  have h1:HasDerivAt (λ y=>ai (ah η S N k)*(y-ah η S N k))
   (ai (ah η S N k)) ag:=by
   simpa using((Hx ag).sub_const (ah η S N k)).const_mul (ai (ah η S N k))
  exact(((h1.const_add _).add_const _).const_mul lam).exp
 have kU:0 < ∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
  ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))) :=
  H6 (λ _ _=>Real.exp_pos _) Ha
 have qL:=(me.log kU.ne').const_mul (1/lam)
 have jO:(1/lam)*((∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
  ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k)))*
  (lam*ai (ah η S N k)))/
  ∑k:Fin (N+1),Gs (lam*(ψ₁ (af+t*ai (ah η S N k))+
  ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))))=
  bC ψ₁ ψ₂ ai η S lam N t af ag:=by
  unfold bC bV
  rw[Finset.sum_div,Finset.mul_sum]
  refine GJ rfl λ k _=> ?_
  field_simp [fJ.ne',kU.ne']
 rwa [jO] at qL
lemma jc {ψ₁ aL ψ₂ ai:ℝ→ℝ} {η S lam:ℝ} (f4:0 < η) (ce:η≤S)
 (N:ℕ) (sA:∀x > 0,HasDerivAt ψ₁ (aL x) x) (df:∀x > 0,0≤ai x)
 {t af ag:ℝ} (ht:0≤t) (av:0 < af) :
 HasDerivAt (λ x=>bC ψ₁ ψ₂ ai η S lam N t x ag)
  (dH ψ₁ aL ψ₂ ai η S lam N t af ag) af:=by
 have bE:∀k:Fin (N+1),0 < ah η S N k:=λ k=>by
  unfold ah
  have tI:0≤S-η:=HY.mpr ce
  have:0≤(k.val:ℝ)*(S-η)/(N:ℝ) :=by positivity
  linarith
 let E:ℝ→Fin (N+1)→ℝ:=λ x k=>
  Gs (lam*(ψ₁ (x+t*ai (ah η S N k))+
   ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k)))
 have D5:∀k:Fin (N+1),HasDerivAt (λ x=>E x k)
  (E af k*(lam*aL (af+t*ai (ah η S N k)))) af:=λ k=>by
  have hz:0≤ai (ah η S N k) :=df _ (bE k)
  have h1:HasDerivAt (λ x=>ψ₁ (x+t*ai (ah η S N k)))
   (aL (af+t*ai (ah η S N k))) af:=by
   have tH:HasDerivAt (λ x=>x+t*ai (ah η S N k)) 1 af:=
    (Hx af).add_const _
   have hcomp:HasDerivAt (λ x=>ψ₁ (x+t*ai (ah η S N k)))
    (aL (af+t*ai (ah η S N k))*1) af:=
    (sA (af+t*ai (ah η S N k)) (by nlinarith)).comp af tH
   simpa[mul_one] using hcomp
  exact(((h1.add_const _).add_const _).const_mul lam).exp
 have CX:HasDerivAt (λ x=>∑k:Fin (N+1),E x k*ai (ah η S N k))
  (∑k:Fin (N+1),E af k*(lam*aL (af+t*ai (ah η S N k)))*ai (ah η S N k)) af:=
  HM λ k _=>(D5 k).mul_const _
 have C9:HasDerivAt (λ x=>∑k:Fin (N+1),E x k)
  (∑k:Fin (N+1),E af k*(lam*aL (af+t*ai (ah η S N k)))) af:=
  HM λ k _=>D5 k
 have kU:0 < ∑k:Fin (N+1),E af k:=H6 (λ _ _=>Real.exp_pos _) Ha
 have hq:HasDerivAt (λ x=>(∑k:Fin (N+1),E x k*ai (ah η S N k))/∑k:Fin (N+1),E x k)
  (((∑k:Fin (N+1),E af k*(lam*aL (af+t*ai (ah η S N k)))*ai (ah η S N k))*
   (∑k:Fin (N+1),E af k) -
   (∑k:Fin (N+1),E af k*ai (ah η S N k))*
    (∑k:Fin (N+1),E af k*(lam*aL (af+t*ai (ah η S N k)))))/
   (∑k:Fin (N+1),E af k)^2) af:=CX.div C9 kU.ne'
 have Cu:(λ x=>(∑k:Fin (N+1),E x k*ai (ah η S N k))/∑k:Fin (N+1),E x k)=
  λ x=>bC ψ₁ ψ₂ ai η S lam N t x ag:=by
  ext x;unfold bC bV;simp[E,Finset.sum_div,mul_div_right_comm]
 rw[Cu] at hq
 have jO:((∑k:Fin (N+1),E af k*(lam*aL (af+t*ai (ah η S N k)))*ai (ah η S N k))*
  (∑k:Fin (N+1),E af k) -
  (∑k:Fin (N+1),E af k*ai (ah η S N k))*
   (∑k:Fin (N+1),E af k*(lam*aL (af+t*ai (ah η S N k)))))/
  (∑k:Fin (N+1),E af k)^2=
  dH ψ₁ aL ψ₂ ai η S lam N t af ag:=by
  set Z:=∑k:Fin (N+1),E af k
  have hZ:Z≠0:=kU.ne'
  have h1:c7 ψ₁ aL ψ₂ ai η S lam N t af ag=
   (∑k:Fin (N+1),E af k*(ai (ah η S N k)*aL (af+t*ai (ah η S N k))))/Z:=by
   unfold c7 bV
   rw[Finset.sum_div]
   refine GJ rfl λ k _=> ?_
   dsimp only[E,Z];ring
  have h2:cO ψ₁ aL ψ₂ ai η S lam N t af ag=
   (∑k:Fin (N+1),E af k*aL (af+t*ai (ah η S N k)))/Z:=by
   unfold cO bV
   rw[Finset.sum_div]
   refine GJ rfl λ k _=> ?_
   dsimp only[E,Z];ring
  have h3:bC ψ₁ ψ₂ ai η S lam N t af ag=
   (∑k:Fin (N+1),E af k*ai (ah η S N k))/Z:=by
   unfold bC bV
   rw[Finset.sum_div]
   refine GJ rfl λ k _=> ?_
   dsimp only[E,Z];ring
  have h4:(∑k:Fin (N+1),E af k*(lam*aL (af+t*ai (ah η S N k)))*ai (ah η S N k))=
   lam*∑k:Fin (N+1),E af k*(ai (ah η S N k)*aL (af+t*ai (ah η S N k))) :=by
   rw[Finset.mul_sum];exact GJ rfl λ k _=>by ring
  have h5:(∑k:Fin (N+1),E af k*(lam*aL (af+t*ai (ah η S N k))))=
   lam*∑k:Fin (N+1),E af k*aL (af+t*ai (ah η S N k)) :=by
   rw[Finset.mul_sum];exact GJ rfl λ k _=>by ring
  unfold dH
  rw[h1,h2,h3,h4,h5]
  set S1:=∑k:Fin (N+1),E af k*(ai (ah η S N k)*aL (af+t*ai (ah η S N k)))
  set S2:=∑k:Fin (N+1),E af k*aL (af+t*ai (ah η S N k))
  set S3:=∑k:Fin (N+1),E af k*ai (ah η S N k)
  change (lam*S1*Z-S3*(lam*S2))/Z^2=lam*(S1/Z-S2/Z*(S3/Z))
  field_simp [hZ]
 rwa [jO] at hq
lemma mK {ψ₁ aL ψ₂ ai:ℝ→ℝ} {η S lam:ℝ} (f4:0 < η) (ce:η≤S)
 (fJ:0 < lam) (N:ℕ)
 (qY:MonotoneOn aL (Set.Ioi 0)) (df:∀x > 0,0≤ai x)
 {t af ag:ℝ} (ht:0≤t) (av:0 < af) :
 cO ψ₁ aL ψ₂ ai η S lam N t af ag*bC ψ₁ ψ₂ ai η S lam N t af ag≤
  c7 ψ₁ aL ψ₂ ai η S lam N t af ag∧
 0≤dH ψ₁ aL ψ₂ ai η S lam N t af ag:=by
 have bE:∀k:Fin (N+1),0 < ah η S N k:=λ k=>by
  unfold ah
  have tI:0≤S-η:=HY.mpr ce
  have:0≤(k.val:ℝ)*(S-η)/(N:ℝ) :=by positivity
  linarith
 have Aq:=mz
  (w:=bV ψ₁ ψ₂ ai η S lam N t af ag)
  (a:=λ k=>ai (ah η S N k))
  (b:=λ k=>aL (af+t*ai (ah η S N k)))
  (gj _ _ _ _ _ _ _ _ _ _) (mI _ _ _ _ _ _ _ _ _ _) λ j k=>by
   have F6:0≤ai (ah η S N j) :=df _ (bE j)
   have F5:0≤ai (ah η S N k) :=df _ (bE k)
   rcases le_total (ai (ah η S N j)) (ai (ah η S N k)) with Gd | Gb
   ·have hm:=qY (by nlinarith:0 < af+t*ai (ah η S N j))
     (by nlinarith:0 < af+t*ai (ah η S N k)) (by nlinarith)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
   ·have hm:=qY (by nlinarith:0 < af+t*ai (ah η S N k))
     (by nlinarith:0 < af+t*ai (ah η S N j)) (by nlinarith)
    exact mul_nonneg (by linarith) (by linarith)
 have DW:cO ψ₁ aL ψ₂ ai η S lam N t af ag*bC ψ₁ ψ₂ ai η S lam N t af ag≤
  c7 ψ₁ aL ψ₂ ai η S lam N t af ag:=by
  unfold cO bC c7
  rw[mul_comm]
  refine Aq.trans_eq ?_
  refine GJ rfl λ k _=>by ring
 exact⟨DW,mul_nonneg fJ.le (HY.mpr DW)⟩
lemma jC {ψ₁ ψ₂ ai:ℝ→ℝ} {η S lam L₂:ℝ} (f4:0 < η) (ce:η < S)
 (fJ:0 < lam) {N:ℕ} (hN:0 < N)
 (vw:∀x y,0≤x→0≤y→ |ψ₂ x-ψ₂ y| ≤L₂* |x-y|)
 (f0:∀x > 0,0≤ai x∧ai x≤L₂)
 {af ag:ℝ} (aC:ag∈Gx η S) :
 ψ₁ af+ψ₂ ag-2*L₂*(S-η)/(N:ℝ)≤ cf ψ₁ ψ₂ ai η S lam N 0 af ag:=by
 have tI:0 < S-η:=by linarith
 have Bs:(0:ℝ) < N:=I2.mpr hN
 let idx:=min N (Nat.floor ((ag-η)*(N:ℝ)/(S-η)))
 let k0:Fin (N+1) :=⟨idx,Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
 have pN: |ag-ah η S N k0| ≤(S-η)/(N:ℝ) :=by
  unfold ah
  have hq_nn:0≤(ag-η)*(N:ℝ)/(S-η) :=by
   have:0≤ag-η:=by linarith[aC.1]
   positivity
  by_cases zj:Nat.floor ((ag-η)*(N:ℝ)/(S-η))≤N
  ·have hk:(k0.val:ℝ)=(Nat.floor ((ag-η)*(N:ℝ)/(S-η)) :ℝ) :=by
    simp[k0,idx,Nat.min_eq_right zj]
   rw[hk]
   have h1:=Nat.floor_le hq_nn
   have h2:=Nat.lt_floor_add_one ((ag-η)*(N:ℝ)/(S-η))
   have Bm:(Nat.floor ((ag-η)*(N:ℝ)/(S-η)) :ℝ)*(S-η)/(N:ℝ)≤ag-η:=by
    rw[IE Bs];have:=(IF tI).mp h1;linarith
   have Bn:ag-η≤((Nat.floor ((ag-η)*(N:ℝ)/(S-η)) :ℝ)+1)*(S-η)/(N:ℝ) :=by
    rw[IF Bs];have:=(div_lt_iff₀ tI).mp h2;linarith
   rw[abs_le]
   have FB:((Nat.floor ((ag-η)*(N:ℝ)/(S-η)) :ℝ)+1)*(S-η)/(N:ℝ)=
    (Nat.floor ((ag-η)*(N:ℝ)/(S-η)) :ℝ)*(S-η)/(N:ℝ)+(S-η)/(N:ℝ) :=by ring
   exact⟨by linarith[div_nonneg tI.le Bs.le],by linarith⟩
  ·have Ad:N≤Nat.floor ((ag-η)*(N:ℝ)/(S-η)) :=le_of_not_ge zj
   have hk:(k0.val:ℝ)=(N:ℝ) :=by simp[k0,idx,Nat.min_eq_left Ad]
   rw[hk]
   have CY:(N:ℝ)≤(ag-η)*(N:ℝ)/(S-η) :=
    (Nat.cast_le.mpr Ad).trans (Nat.floor_le hq_nn)
   have DY:S≤ag:=by
    have:=(IF tI).mp CY
    nlinarith[aC.2]
   have FU:ag=S:=le_antisymm aC.2 DY
   have q1:η+(N:ℝ)*(S-η)/(N:ℝ)=S:=by field_simp [Bs.ne'];ring
   rw[FU,q1,sub_self,abs_zero]
   positivity
 have t7:0 < ah η S N k0:=by
  unfold ah
  have:0≤(k0.val:ℝ)*(S-η)/(N:ℝ) :=by positivity
  linarith
 have Bf:ψ₁ af+ai (ah η S N k0)*(ag-ah η S N k0)+ψ₂ (ah η S N k0)≤
  cf ψ₁ ψ₂ ai η S lam N 0 af ag:=by
  unfold cf
  simp only[zero_mul,add_zero]
  have eP:Gs (lam*(ψ₁ af+ai (ah η S N k0)*(ag-ah η S N k0)+ψ₂ (ah η S N k0)))≤
   ∑k:Fin (N+1),Gs (lam*(ψ₁ af+ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))) :=
   H5 (f:=λ k:Fin (N+1)=>Gs (lam*(ψ₁ af+ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))))
    (λ _ _=>(Real.exp_pos _).le) (Finset.mem_univ k0)
  have qL:=IU (Real.exp_pos _) eP
  rw[Real.log_exp] at qL
  have yk:=mul_le_mul_of_nonneg_left qL (one_div_nonneg.mpr fJ.le)
  have q1:(1/lam)*(lam*(ψ₁ af+ai (ah η S N k0)*(ag-ah η S N k0)+ψ₂ (ah η S N k0)))=
   ψ₁ af+ai (ah η S N k0)*(ag-ah η S N k0)+ψ₂ (ah η S N k0) :=by
   field_simp [fJ.ne']
  linarith
 have Cm:=vw ag (ah η S N k0) (by linarith[aC.1]) t7.le
 have zt:=f0 _ t7
 have vD: |ai (ah η S N k0)*(ag-ah η S N k0)| ≤L₂*((S-η)/(N:ℝ)) :=by
  rw[abs_mul,abs_of_nonneg zt.1]
  exact mul_le_mul zt.2 pN (abs_nonneg _) (by linarith)
 have vC: |ψ₂ ag-ψ₂ (ah η S N k0)| ≤L₂*((S-η)/(N:ℝ)) :=
  Cm.trans (mul_le_mul_of_nonneg_left pN (by linarith))
 have CT:2*L₂*(S-η)/(N:ℝ)=2*(L₂*((S-η)/(N:ℝ))) :=by ring
 linarith[(abs_le.mp vD).1,(abs_le.mp vC).2]
lemma jl {ψ₁ ψ₂ ai:ℝ→ℝ} {η S lam T:ℝ} (fJ:0 < lam) (N:ℕ)
 (hbound:∀k:Fin (N+1),
  ψ₁ (T*ai (ah η S N k))-ai (ah η S N k)*ah η S N k+ψ₂ (ah η S N k)≤0) :
 cf ψ₁ ψ₂ ai η S lam N T 0 0≤Gu ((N+1:ℕ) :ℝ)/lam:=by
 unfold cf
 have wY:∑k:Fin (N+1),Gs (lam*(ψ₁ (0+T*ai (ah η S N k))+
  ai (ah η S N k)*(0-ah η S N k)+ψ₂ (ah η S N k)))≤((N+1:ℕ) :ℝ) :=by
  calc
   ∑k:Fin (N+1),Gs (lam*(ψ₁ (0+T*ai (ah η S N k))+
    ai (ah η S N k)*(0-ah η S N k)+ψ₂ (ah η S N k)))
   ≤∑_k:Fin (N+1),(1:ℝ) :=G0 λ k _=>by
    rw[←Real.exp_zero]
    refine G1.mpr (mul_nonpos_of_nonneg_of_nonpos fJ.le ?_)
    have:=hbound k
    simpa[zero_add,zero_sub,mul_neg,sub_eq_add_neg] using this
   _=((N+1:ℕ) :ℝ) :=by simp
 have cI:0 < ∑k:Fin (N+1),Gs (lam*(ψ₁ (0+T*ai (ah η S N k))+
  ai (ah η S N k)*(0-ah η S N k)+ψ₂ (ah η S N k))) :=
  H6 (λ _ _=>Real.exp_pos _) Ha
 have qL:=IU cI wY
 have yk:=mul_le_mul_of_nonneg_left qL (one_div_nonneg.mpr fJ.le)
 have DX:(1/lam)*Gu ((N+1:ℕ) :ℝ)=Gu ((N+1:ℕ) :ℝ)/lam:=
  one_div_mul_eq_div _ _
 linarith
lemma mJ {ψ₁ ψ₂ ai:ℝ→ℝ} {η S lam L₂:ℝ} (f4:0 < η) (ce:η≤S)
 (N:ℕ) (f0:∀x > 0,0≤ai x∧ai x≤L₂) (t af ag:ℝ) :
 0≤bC ψ₁ ψ₂ ai η S lam N t af ag∧
  bC ψ₁ ψ₂ ai η S lam N t af ag≤L₂:=by
 have bE:∀k:Fin (N+1),0 < ah η S N k:=λ k=>by
  unfold ah;have:0≤(k.val:ℝ)*(S-η)/(N:ℝ) :=by
   have:0≤S-η:=by linarith
   positivity
  linarith
 unfold bC
 refine⟨Hi λ k _=>mul_nonneg (gj _ _ _ _ _ _ _ _ _ _ k)
  (f0 _ (bE k)).1,?_⟩
 calc
  ∑k:Fin (N+1),bV ψ₁ ψ₂ ai η S lam N t af ag k*ai (ah η S N k)
  ≤∑k:Fin (N+1),bV ψ₁ ψ₂ ai η S lam N t af ag k*L₂:=
   G0 λ k _=>mul_le_mul_of_nonneg_left
    (f0 _ (bE k)).2 (gj _ _ _ _ _ _ _ _ _ _ k)
  _=L₂:=by rw[←Finset.sum_mul,mI,one_mul]
lemma ph {ψ₁ ψ₂ ai:ℝ→ℝ} {η S lam L₁ L₂:ℝ} (f4:0 < η) (ce:η≤S)
 (fJ:0 < lam) (N:ℕ)
 (pC:∀x y,0≤x→0≤y→ |ψ₁ x-ψ₁ y| ≤L₁* |x-y|)
 (f0:∀x > 0,0≤ai x∧ai x≤L₂)
 {t af iQ ag kN:ℝ} (ht:0≤t) (av:0≤af) (vP:0≤ iQ) :
 |cf ψ₁ ψ₂ ai η S lam N t af ag-cf ψ₁ ψ₂ ai η S lam N t iQ kN| ≤
  L₁* |af-iQ| +L₂* |ag-kN| :=by
 have bE:∀k:Fin (N+1),0 < ah η S N k:=λ k=>by
  unfold ah;have:0≤(k.val:ℝ)*(S-η)/(N:ℝ) :=by
   have:0≤S-η:=by linarith
   positivity
  linarith
 unfold cf
 refine gx (Nat.succ_pos N) fJ _ _ λ k=> ?_
 have hz:=f0 _ (bE k)
 have h1:=pC (af+t*ai (ah η S N k)) (iQ+t*ai (ah η S N k))
  (by nlinarith) (by nlinarith)
 have uk: |ψ₁ (af+t*ai (ah η S N k))-ψ₁ (iQ+t*ai (ah η S N k))| ≤L₁* |af-iQ| :=by
  have:(af+t*ai (ah η S N k))-(iQ+t*ai (ah η S N k))=af-iQ:=by ring
  rwa [this] at h1
 have h2: |ai (ah η S N k)*(ag-kN)| ≤L₂* |ag-kN| :=by
  rw[abs_mul,abs_of_nonneg hz.1]
  exact mul_le_mul_of_nonneg_right hz.2 (abs_nonneg _)
 have cQ:(ψ₁ (af+t*ai (ah η S N k))+ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k)) -
  (ψ₁ (iQ+t*ai (ah η S N k))+ai (ah η S N k)*(kN-ah η S N k)+ψ₂ (ah η S N k))=
  (ψ₁ (af+t*ai (ah η S N k))-ψ₁ (iQ+t*ai (ah η S N k)))+
  ai (ah η S N k)*(ag-kN) :=by ring
 rw[cQ]
 exact(abs_add_le _ _).trans (by linarith)
lemma pg {ψ₁ ψ₂ ai:ℝ→ℝ} {η S lam L₁ L₂:ℝ} (f4:0 < η) (ce:η≤S)
 (fJ:0 < lam) (FM:0≤L₁) (N:ℕ)
 (pC:∀x y,0≤x→0≤y→ |ψ₁ x-ψ₁ y| ≤L₁* |x-y|)
 (f0:∀x > 0,0≤ai x∧ai x≤L₂)
 {t t' af ag:ℝ} (ht:0≤t) (oP:0≤t') (av:0≤af) :
 |cf ψ₁ ψ₂ ai η S lam N t af ag-cf ψ₁ ψ₂ ai η S lam N t' af ag| ≤
  L₁*L₂* |t-t'| :=by
 have bE:∀k:Fin (N+1),0 < ah η S N k:=λ k=>by
  unfold ah;have:0≤(k.val:ℝ)*(S-η)/(N:ℝ) :=by
   have:0≤S-η:=by linarith
   positivity
  linarith
 unfold cf
 refine gx (Nat.succ_pos N) fJ _ _ λ k=> ?_
 have hz:=f0 _ (bE k)
 have h1:=pC (af+t*ai (ah η S N k)) (af+t'*ai (ah η S N k))
  (by nlinarith) (by nlinarith)
 have cQ:(ψ₁ (af+t*ai (ah η S N k))+ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k)) -
  (ψ₁ (af+t'*ai (ah η S N k))+ai (ah η S N k)*(ag-ah η S N k)+ψ₂ (ah η S N k))=
  ψ₁ (af+t*ai (ah η S N k))-ψ₁ (af+t'*ai (ah η S N k)) :=by ring
 rw[cQ]
 refine h1.trans ?_
 have tH:(af+t*ai (ah η S N k))-(af+t'*ai (ah η S N k))=
  (t-t')*ai (ah η S N k) :=by ring
 rw[tH,abs_mul,abs_of_nonneg hz.1]
 have:L₁*(|t-t'| *ai (ah η S N k))≤L₁*(|t-t'| *L₂) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _)) FM
 linarith
lemma kk {ψ₁ ψ₂ ai:ℝ→ℝ} {η S lam:ℝ} (f4:0 < η) (ce:η≤S)
 (N:ℕ) (tY:ContinuousOn ψ₁ (Set.Ioi 0)) (df:∀x > 0,0≤ai x)
 (k:Fin (N+1)) :
 ContinuousOn (λ p:ℝ×ℝ×ℝ=>bV ψ₁ ψ₂ ai η S lam N p.1 p.2.1 p.2.2 k)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=by
 have bE:∀j:Fin (N+1),0 < ah η S N j:=λ j=>by
  unfold ah;have:0≤(j.val:ℝ)*(S-η)/(N:ℝ) :=by
   have:0≤S-η:=by linarith
   positivity
  linarith
 have uj:∀j:Fin (N+1),ContinuousOn (λ p:ℝ×ℝ×ℝ=>
  Gs (lam*(ψ₁ (p.2.1+p.1*ai (ah η S N j))+
   ai (ah η S N j)*(p.2.2-ah η S N j)+ψ₂ (ah η S N j))))
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=λ j=>by
  have nJ:ContinuousOn (λ p:ℝ×ℝ×ℝ=>ψ₁ (p.2.1+p.1*ai (ah η S N j)))
   (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=
   tY.comp (by fun_prop) λ p hp=>by
    have hz:=df _ (bE j)
    have h1:0≤p.1:=hp.1
    have h2:0 < p.2.1:=hp.2.1
    show 0 < p.2.1+p.1*ai (ah η S N j)
    nlinarith
  have Cn:ContinuousOn (λ p:ℝ×ℝ×ℝ=>
   ai (ah η S N j)*(p.2.2-ah η S N j))
   (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=
   continuousOn_const.mul (Jo.snd.sub continuousOn_const)
  exact Jc.comp_continuousOn
   (continuousOn_const.mul ((nJ.add Cn).add continuousOn_const))
 unfold bV
 refine(uj k).div (continuousOn_finsetSum _ λ j _=>uj j) λ p _=> ?_
 exact(H6 (λ j _=>Real.exp_pos _) Ha).ne'
lemma gl {ψ₁ aL ψ₂ ai:ℝ→ℝ} {η S lam:ℝ} (f4:0 < η) (ce:η≤S)
 (N:ℕ) (tY:ContinuousOn ψ₁ (Set.Ioi 0)) (x0:ContinuousOn aL (Set.Ioi 0))
 (df:∀x > 0,0≤ai x) :
 ContinuousOn (λ p:ℝ×ℝ×ℝ=>cf ψ₁ ψ₂ ai η S lam N p.1 p.2.1 p.2.2)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ)∧
 ContinuousOn (λ p:ℝ×ℝ×ℝ=>c7 ψ₁ aL ψ₂ ai η S lam N p.1 p.2.1 p.2.2)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ)∧
 ContinuousOn (λ p:ℝ×ℝ×ℝ=>cO ψ₁ aL ψ₂ ai η S lam N p.1 p.2.1 p.2.2)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ)∧
 ContinuousOn (λ p:ℝ×ℝ×ℝ=>bC ψ₁ ψ₂ ai η S lam N p.1 p.2.1 p.2.2)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ)∧
 ContinuousOn (λ p:ℝ×ℝ×ℝ=>dH ψ₁ aL ψ₂ ai η S lam N p.1 p.2.1 p.2.2)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=by
 have bE:∀j:Fin (N+1),0 < ah η S N j:=λ j=>by
  unfold ah;have:0≤(j.val:ℝ)*(S-η)/(N:ℝ) :=by
   have:0≤S-η:=by linarith
   positivity
  linarith
 have hW:∀k,ContinuousOn (λ p:ℝ×ℝ×ℝ=>bV ψ₁ ψ₂ ai η S lam N p.1 p.2.1 p.2.2 k)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=kk f4 ce N tY df
 have pD:∀j:Fin (N+1),
  ContinuousOn (λ p:ℝ×ℝ×ℝ=>aL (p.2.1+p.1*ai (ah η S N j)))
   (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=λ j=>
  x0.comp (by fun_prop) λ p hp=>by
   have hz:=df _ (bE j)
   have h1:0≤p.1:=hp.1
   have h2:0 < p.2.1:=hp.2.1
   show 0 < p.2.1+p.1*ai (ah η S N j)
   nlinarith
 have hG:ContinuousOn (λ p:ℝ×ℝ×ℝ=>cf ψ₁ ψ₂ ai η S lam N p.1 p.2.1 p.2.2)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=by
  unfold cf
  refine continuousOn_const.mul (ContinuousOn.log (continuousOn_finsetSum _ λ j _=> ?_) λ p _=> ?_)
  ·have nJ:ContinuousOn (λ p:ℝ×ℝ×ℝ=>ψ₁ (p.2.1+p.1*ai (ah η S N j)))
    (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=
    tY.comp (by fun_prop) λ p hp=>by
     have hz:=df _ (bE j)
     have h1:0≤p.1:=hp.1
     have h2:0 < p.2.1:=hp.2.1
     show 0 < p.2.1+p.1*ai (ah η S N j)
     nlinarith
   exact Jc.comp_continuousOn
    (continuousOn_const.mul ((nJ.add (by fun_prop)).add continuousOn_const))
  ·exact(H6 (λ j _=>Real.exp_pos _) Ha).ne'
 have D1:ContinuousOn (λ p:ℝ×ℝ×ℝ=>c7 ψ₁ aL ψ₂ ai η S lam N p.1 p.2.1 p.2.2)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=by
  unfold c7
  exact continuousOn_finsetSum _ λ k _=>(hW k).mul (continuousOn_const.mul (pD k))
 have AS:ContinuousOn (λ p:ℝ×ℝ×ℝ=>cO ψ₁ aL ψ₂ ai η S lam N p.1 p.2.1 p.2.2)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=by
  unfold cO
  exact continuousOn_finsetSum _ λ k _=>(hW k).mul (pD k)
 have AQ:ContinuousOn (λ p:ℝ×ℝ×ℝ=>bC ψ₁ ψ₂ ai η S lam N p.1 p.2.1 p.2.2)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=by
  unfold bC
  exact continuousOn_finsetSum _ λ k _=>(hW k).mul continuousOn_const
 have yQ:ContinuousOn (λ p:ℝ×ℝ×ℝ=>dH ψ₁ aL ψ₂ ai η S lam N p.1 p.2.1 p.2.2)
  (Set.Ici 0×ˢ Set.Ioi 0×ˢ Set.univ) :=by
  unfold dH
  exact continuousOn_const.mul (D1.sub (AS.mul AQ))
 exact⟨hG,D1,AS,AQ,yQ⟩
end SoftmaxSupersol
section SmoothPos
def aZ (δ x:ℝ) :ℝ:=
 (Gt (x^2+δ^2)+x)/2
def bP (δ x:ℝ) :ℝ:=
 (x/Gt (x^2+δ^2)+1)/2
lemma ei {δ:ℝ} (Dr:0 < δ) (x:ℝ) :0≤aZ δ x:=by
 unfold aZ
 have h1: |x| ≤Gt (x^2+δ^2) :=by
  rw[←Real.sqrt_sq_eq_abs]
  exact IA (by nlinarith)
 linarith[neg_le_abs x]
lemma rD {δ:ℝ} (Dr:0 < δ) (x:ℝ) :x≤aZ δ x:=by
 unfold aZ
 have h1:x≤Gt (x^2+δ^2) :=by
  refine(le_abs_self x).trans ?_
  rw[←Real.sqrt_sq_eq_abs]
  exact IA (by nlinarith)
 linarith
lemma nx {δ:ℝ} (jr:0 < δ) (x:ℝ) :
 aZ δ x≤ max x 0+δ/2:=by
 unfold aZ
 have h1:Gt (x^2+δ^2)≤ |x| +δ:=by
  rw[Real.sqrt_le_left (by positivity)]
  have zb: |x| ^2=x^2:=sq_abs x
  nlinarith[abs_nonneg x]
 rcases le_total x 0 with hx | hx
 ·rw[Jn hx] at h1;rw[Jh hx];linarith
 ·rw[abs_of_nonneg hx] at h1;rw[max_eq_left hx];linarith
lemma mL {δ:ℝ} (jr:0 < δ) (x:ℝ) :
 0≤bP δ x∧bP δ x≤1:=by
 unfold bP
 have cI:0 < Gt (x^2+δ^2) :=Iz.mpr (by positivity)
 have AK: |x| ≤Gt (x^2+δ^2) :=by
  rw[←Real.sqrt_sq_eq_abs]
  exact IA (by nlinarith)
 have h1: -1≤x/Gt (x^2+δ^2) :=by
  rw[IF cI];linarith[neg_le_abs x]
 have h2:x/Gt (x^2+δ^2)≤1:=by
  rw[IE cI];linarith[le_abs_self x]
 exact⟨by linarith,by linarith⟩
lemma kA {δ:ℝ} (jr:0 < δ) (x:ℝ) :
 HasDerivAt (aZ δ) (bP δ x) x:=by
 unfold aZ bP
 have cI:x^2+δ^2≠0:=by positivity
 have zb:HasDerivAt (λ y:ℝ=>y^2+δ^2) (2*x) x:=by
  simpa using(hasDerivAt_pow 2 x).add_const (δ^2)
 have EE:HasDerivAt (λ y:ℝ=>Gt (y^2+δ^2))
  (1/(2*Gt (x^2+δ^2))*(2*x)) x:=
  (Real.hasDerivAt_sqrt cI).comp x zb
 have oQ:=(EE.add (Hx x)).div_const 2
 have jO:(1/(2*Gt (x^2+δ^2))*(2*x)+1)/2=
  (x/Gt (x^2+δ^2)+1)/2:=by
  have ya:Gt (x^2+δ^2)≠0:=(Iz.mpr (by positivity)).ne'
  field_simp [ya]
 rwa [jO] at oQ
lemma kB (δ:ℝ) :Continuous (aZ δ) :=by
 unfold aZ
 exact((Real.continuous_sqrt.comp ((continuous_pow 2).add HA)).add Jm).div_const 2
lemma km {δ:ℝ} (jr:0 < δ) :Continuous (bP δ) :=by
 unfold bP
 have lN:∀x:ℝ,Gt (x^2+δ^2)≠0:=λ x=>
  (Iz.mpr (by positivity)).ne'
 exact((Jm.div (Real.continuous_sqrt.comp ((continuous_pow 2).add HA)) lN).add
  HA).div_const 2
end SmoothPos
section LogIntLip
lemma og {Θ:Type*} [MeasurableSpace Θ] {μ:El Θ} [dP μ]
 {oX oW:Θ→ℝ} (Dh:Measurable oX) (F0:Measurable oW)
 {C₁ li D:ℝ} (Bw:∀θ, |oX θ| ≤C₁) (Bv:∀θ, |oW θ| ≤li)
 (hD:∀θ, |oX θ-oW θ| ≤D) :
 |Gu (∫θ,Gs (oX θ)∂μ)-Gu (∫θ,Gs (oW θ)∂μ)| ≤D:=by
 have pM:qu (λ θ=>Gs (oX θ)) μ:=
  (GN (Gs C₁)).mono' Dh.exp.aestronglyMeasurable
   (GK _ λ θ=>by
    rw[Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact G1.mpr ((le_abs_self _).trans (Bw θ)))
 have q4:qu (λ θ=>Gs (oW θ)) μ:=
  (GN (Gs li)).mono' F0.exp.aestronglyMeasurable
   (GK _ λ θ=>by
    rw[Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact G1.mpr ((le_abs_self _).trans (Bv θ)))
 have xH:0 < ∫θ,Gs (oX θ)∂μ:=by
  have eP:Gs (-C₁)≤∫θ,Gs (oX θ)∂μ:=by
   calc
    Gs (-C₁)=∫F3,Gs (-C₁)∂μ:=by simp[Measure.real_def]
    _≤∫θ,Gs (oX θ)∂μ:=
     Hb (GN _) pM λ θ=>
      G1.mpr (by linarith[(abs_le.mp (Bw θ)).1])
  exact Iq (Real.exp_pos _) eP
 have xG:0 < ∫θ,Gs (oW θ)∂μ:=by
  have eP:Gs (-li)≤∫θ,Gs (oW θ)∂μ:=by
   calc
    Gs (-li)=∫F3,Gs (-li)∂μ:=by simp[Measure.real_def]
    _≤∫θ,Gs (oW θ)∂μ:=
     Hb (GN _) q4 λ θ=>
      G1.mpr (by linarith[(abs_le.mp (Bv θ)).1])
  exact Iq (Real.exp_pos _) eP
 have yt:∫θ,Gs (oX θ)∂μ≤Gs D*∫θ,Gs (oW θ)∂μ:=by
  rw[←integral_const_mul]
  refine Hb pM (q4.const_mul _) λ θ=> ?_
  rw[←Real.exp_add]
  exact G1.mpr (by linarith[(abs_le.mp (hD θ)).2])
 have yr:∫θ,Gs (oW θ)∂μ≤Gs D*∫θ,Gs (oX θ)∂μ:=by
  rw[←integral_const_mul]
  refine Hb q4 (pM.const_mul _) λ θ=> ?_
  rw[←Real.exp_add]
  exact G1.mpr (by linarith[(abs_le.mp (hD θ)).1])
 have xK:=IU xH yt
 have xJ:=IU xG yr
 rw[Ju (Real.exp_pos _).ne' xG.ne',Real.log_exp] at xK
 rw[Ju (Real.exp_pos _).ne' xH.ne',Real.log_exp] at xJ
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma iz:
 ∫x,∫y,(x-y)^2∂(Gq 0 1)∂(Gq 0 1)=2:=by
 have lO:∫x:ℝ,x∂(Gq 0 1)=0:=by simp
 have uM:∫x:ℝ,x^2∂(Gq 0 1)=1:=by
  have hv:=variance_id_gaussianReal (μ:=0) (v:=1)
  rw[variance_eq_integral (by fun_prop)] at hv
  simpa[lO] using hv
 have pM:qu (λ x:ℝ=>x) (Gq 0 1) :=IsGaussian.integrable_id
 have q4:qu (λ x:ℝ=>x^2) (Gq 0 1) :=
  Hv (X:=id) (μ:=Gq 0 1) (by simp) 2
 have mf:∀x:ℝ,∫y,(x-y)^2∂(Gq 0 1)=x^2+1:=by
  intro x
  have Cx:∀y:ℝ,(x-y)^2=x^2-(2*x)*y+y^2:=λ y=>by ring
  simp_rw [Cx]
  have h1:qu (λ y:ℝ=>(2*x)*y) (Gq 0 1) :=pM.const_mul (2*x)
  have h2:qu (λ y:ℝ=>x^2-(2*x)*y) (Gq 0 1) :=
   (GN _).sub h1
  rw[GW h2 q4,G7 (GN _) h1,
   integral_const,integral_const_mul,lO,uM]
  simp[Measure.real_def]
 simp_rw [mf]
 rw[GW q4 (GN _),uM,integral_const]
 simp[Measure.real_def]
 norm_num
end LogIntLip
end OMA.FreeEnergyHJ
namespace OMA.FreeEnergyHJ.Channel
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
section BasicGaussian
def bt (ι:Type*) [Fintype ι] :El (ι→ℝ) :=
 GG λ _:ι=>Gq 0 1
instance y9 (ι:Type*) [Fintype ι] :dP (bt ι) :=by
 unfold bt;infer_instance
lemma cB (z:ℝ) :
 HasDerivAt (Gr 0 1) (-z*Gr 0 1 z) z:=by
 have h1:HasDerivAt (λ x:ℝ=> -(x-0)^2/(2*((1:NNReal) :ℝ))) (-z) z:=
  ((((Hx z).sub_const 0).pow 2).neg.div_const _).congr_deriv (by simp;ring)
 exact(h1.exp.const_mul _).congr_deriv (by simp only[Gr];ring)
lemma aR {f:ℝ→ℝ} :
 qu f (Gq 0 1)↔qu (λ z=>Gr 0 1 z*f z) volume:=by
 rw[Hc 0 Ic,IW
  (Ie 0 1).aemeasurable (GK _ λ _=>gaussianPDF_lt_top)]
 simp[gaussianPDF,smul_eq_mul,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)]
lemma m8 {f f' :ℝ→ℝ}
 (hd:∀z,HasDerivAt f (f' z) z)
 (hf:qu f (Gq 0 1))
 (BN:qu (λ z=>z*f z) (Gq 0 1))
 (Cw:qu f' (Gq 0 1)) :
 ∫z,z*f z∂(Gq 0 1)=∫z,f' z∂(Gq 0 1) :=by
 have h1:=aR.mp hf
 have h2:=aR.mp BN
 have h3:=aR.mp Cw
 have tG:∀z,HasDerivAt (λ x=>Gr 0 1 x*f x)
  (Gr 0 1 z*f' z-Gr 0 1 z*(z*f z)) z:=by
  intro z
  have h:=(cB z).mul (hd z)
  have jO: -z*Gr 0 1 z*f z+Gr 0 1 z*f' z=
   Gr 0 1 z*f' z-Gr 0 1 z*(z*f z) :=by ring
  rwa [jO] at h
 have kQ:=IX tG (h3.sub h2) h1
 rw[G7 h3 h2] at kQ
 rw[HW Ic,
  HW Ic]
 simp only[smul_eq_mul]
 linarith
lemma b7 {ι α:Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
 (μ:ι→El α) [∀i,dP (μ i)] (i:ι) :
 qv (λ p:(ι→α)×α=>Gv p.1 i p.2)
  ((GG μ).prod (μ i)) (GG μ) :=by
 have hm:Measurable (λ p:(ι→α)×α=>Gv p.1 i p.2) :=by
  refine Hf _ λ j=> ?_
  by_cases h:j=i
  ·subst h;simp only[Function.update_self];exact GZ
  ·simp only[Function.update_of_ne h];exact(GS j).comp GR
 refine⟨hm,(Jb λ s hs=> ?_).symm⟩
 rw[H8 hm (HZ hs)]
 have vJ:(λ p:(ι→α)×α=>Gv p.1 i p.2) ⁻¹' (Set.univ.pi s)=
  (Set.univ.pi (Gv s i Set.univ))×ˢ (s i) :=by
  ext ⟨x,z⟩
  simp only[Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
  constructor
  ·intro h
   refine⟨λ j=> ?_,by simpa using h i⟩
   by_cases hj:j=i
   ·subst hj;simp
   ·simpa[hj] using h j
  ·rintro ⟨hx,hz⟩ j
   by_cases hj:j=i
   ·subst hj;simpa using hz
   ·simpa[hj] using hx j
 rw[vJ,Measure.prod_prod,Measure.pi_pi]
 rw[←HG Gy (λ j=>μ j (Gv s i Set.univ j)) (Finset.mem_univ i),
  Function.update_self,measure_univ,one_mul,mul_comm,
  ←HG Gy (λ j=>μ j (s j)) (Finset.mem_univ i)]
 congr 1
 refine GX rfl λ j hj=> ?_
 rw[Function.update_of_ne (GO.mp hj).1]
lemma oR {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι) {F F' :(ι→ℝ)→ℝ}
 (hd:∀z t,HasDerivAt (λ s=>F (Gv z e s)) (F' (Gv z e t)) t)
 (hF:qu F (bt ι)) (Dt:qu (λ z=>z e*F z) (bt ι))
 (yS:qu F' (bt ι)) :
 ∫z,z e*F z∂(bt ι)=∫z,F' z∂(bt ι) :=by
 have mW:qv (λ p:(ι→ℝ)×ℝ=>Gv p.1 e p.2)
  ((bt ι).prod (Gq 0 1)) (bt ι) :=
  b7 (λ _:ι=>Gq 0 1) e
 have hI:∀ {G:(ι→ℝ)→ℝ},qu G (bt ι)→∫z,G z∂(bt ι)=
  ∫z,∫t,G (Gv z e t)∂(Gq 0 1)∂(bt ι) :=by
  intro G h
  refine Eq.trans ?_ (G9 _ (mW.integrable_comp_of_integrable h))
  conv_lhs=>rw[←mW.map_eq]
  exact integral_map mW.measurable.aemeasurable (mW.map_eq.symm ▸ h.aestronglyMeasurable)
 rw[hI Dt,hI yS]
 refine GQ ?_
 filter_upwards [(mW.integrable_comp_of_integrable hF).prod_right_ae,
  (mW.integrable_comp_of_integrable Dt).prod_right_ae,
  (mW.integrable_comp_of_integrable yS).prod_right_ae] with z h1 h2 h3
 simp only[Function.comp_def,Function.update_self] at h1 h2 h3 ⊢
 exact m8 (hd z) h1 h2 h3
lemma gH (a:ℝ) :
 (Gq 0 1).map (λ x=>a+x)=
  (Gq 0 1).withDensity (λ x=>GA (Gs (x*a-a^2/2))) :=by
 rw[gaussianReal_map_const_add,zero_add,Hc _ Ic,
  Hc _ Ic,
  ←Jq _ (Ie _ _) (by fun_prop)]
 congr 1
 funext x
 simp only[Pi.mul_apply,gaussianPDF,←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
 simp only[Gr,NNReal.coe_one,sub_zero,mul_assoc,←Real.exp_add]
 congr 3;ring
lemma iy {ι α:Type*} [Fintype ι] [MeasurableSpace α]
 (μ:ι→El α) [∀i,dP (μ i)]
 (f:ι→α→ℝ≥0∞) (hf:∀i,Measurable (f i)) :
 ∫⁻ x,∏i:ι,f i (x i)∂(GG μ)= ∏i:ι,∫⁻ t,f i t∂(μ i) :=by
 rw[lintegral_prod_eq_prod_lintegral_of_indepFun Gy (λ i (x:ι→α)=>f i (x i))
  (iIndepFun_pi λ i=>(hf i).aemeasurable) λ i=>(hf i).comp (GS i)]
 refine GX rfl λ i _=> ?_
 exact(He μ i).lintegral_comp (hf i)
lemma vk {ι:Type*} [Fintype ι] (a:ι→ℝ) :
 (bt ι).map (λ x e=>a e+x e)=
  (bt ι).withDensity (λ y=>GA (Gs (∑e,(y e*a e-a e^2/2)))) :=by
 have:∀e:ι,dP ((Gq 0 1).map (λ x=>a e+x)) :=
  λ e=>G8 (by fun_prop)
 rw[bt,Jl (μ:=λ _:ι=>Gq 0 1)
  (f:=λ e x=>a e+x) (λ e=>(by fun_prop:Measurable (λ x=>a e+x)).aemeasurable)]
 refine Jb λ s hs=> ?_
 rw[H7 _ (HZ hs)]
 have zQ:∀y:ι→ℝ,
  GA (Gs (∑e,(y e*a e-a e^2/2)))=
   ∏e,GA (Gs (y e*a e-a e^2/2)) :=by
  intro y
  rw[Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (λ _ _=>(Real.exp_pos _).le)]
 simp_rw [zQ]
 rw[←lintegral_indicator (HZ hs)]
 have Cr:∀y:ι→ℝ,
  (Set.univ.pi s).indicator (λ y=>∏e,GA (Gs (y e*a e-a e^2/2))) y=
   ∏e,(s e).indicator (λ t=>GA (Gs (t*a e-a e^2/2))) (y e) :=by
  intro y
  by_cases hy:y∈Set.univ.pi s
  ·rw[H4 hy]
   refine GX rfl λ e _=> ?_
   rw[H4 (hy e trivial)]
  ·rw[Hm hy]
   simp only[Set.mem_pi,Set.mem_univ,forall_true_left,not_forall] at hy
   obtain⟨e,he⟩:=hy
   symm
   exact Ib (Finset.mem_univ e) (Hm he _)
 simp_rw [Cr]
 rw[iy (λ _:ι=>Gq 0 1)
  (λ e=>(s e).indicator (λ t=>GA (Gs (t*a e-a e^2/2))))
  (λ e=>((by fun_prop:Measurable λ t=>GA (Gs (t*a e-a e^2/2))).indicator (hs e)))]
 refine GX rfl λ e _=> ?_
 rw[lintegral_indicator (hs e),←H7 _ (hs e),←gH]
lemma j0 {ι:Type*} [Fintype ι] (a:ι→ℝ) {F:(ι→ℝ)→ℝ≥0∞} (hF:Measurable F) :
 ∫⁻ z,F (λ e=>a e+z e)∂(bt ι)=
  ∫⁻ y,GA (Gs (∑e,(y e*a e-a e^2/2)))*F y∂(bt ι) :=by
 rw[←lintegral_map hF (by fun_prop:Measurable λ(x:ι→ℝ) e=>a e+x e),vk,
  lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]
 rfl
lemma jG (c d:ℝ) (h:c^2+d^2=1) :
 qv (λ p:ℝ×ℝ=>c*p.1+d*p.2)
  ((Gq 0 1).prod (Gq 0 1)) (Gq 0 1) :=by
 have hi:=indepFun_prod (μ:=Gq 0 1) (ν:=Gq 0 1)
  (X:=λ x=>c*x) (Y:=λ y=>d*y) (by fun_prop) (by fun_prop)
 have hc:((Gq 0 1).prod (Gq 0 1)).map (λ p=>c*p.1)=
  Gq (c*0) (⟨c^2,sq_nonneg c⟩*1) :=by
  rw[←Function.comp_def,←Jr (by fun_prop) GR,
   Measure.map_fst_prod,measure_univ,one_smul]
  exact Ig c
 have hd:((Gq 0 1).prod (Gq 0 1)).map (λ p=>d*p.2)=
  Gq (d*0) (⟨d^2,sq_nonneg d⟩*1) :=by
  rw[←Function.comp_def,←Jr (by fun_prop) GZ,
   Measure.map_snd_prod,measure_univ,one_smul]
  exact Ig d
 refine⟨by fun_prop,?_⟩
 have oQ:=I5 hi hc hd
 rw[mul_zero,mul_zero,zero_add] at oQ
 refine oQ.trans ?_
 apply congrArg (Gq 0)
 ext
 change c^2*(1:ℝ)+d^2*(1:ℝ)=1
 simpa using h
lemma uB {ι:Type*} [Fintype ι] (c d:ℝ) (h:c^2+d^2=1) :
 qv (λ p:(ι→ℝ)×(ι→ℝ)=>λ e=>c*p.1 e+d*p.2 e)
  ((bt ι).prod (bt ι)) (bt ι) :=by
 have he:qv (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm
  ((bt ι).prod (bt ι))
  (GG λ _:ι=>(Gq 0 1).prod (Gq 0 1)) :=
  (HJ ℝ ℝ ι
   (λ _=>Gq 0 1) (λ _=>Gq 0 1)).symm
 have hr:=jG c d h
 have:∀_:ι,dP (((Gq 0 1).prod (Gq 0 1)).map
  (λ p:ℝ×ℝ=>c*p.1+d*p.2)) :=λ _=>by rw[hr.map_eq];infer_instance
 have hh:qv (λ x:ι→ℝ×ℝ=>λ e=>c*(x e).1+d*(x e).2)
  (GG λ _:ι=>(Gq 0 1).prod (Gq 0 1)) (bt ι) :=by
  refine⟨Hf _ (λ e=>hr.measurable.comp (GS e)),?_⟩
  rw[bt,Jl
   (μ:=λ _:ι=>(Gq 0 1).prod (Gq 0 1))
   (f:=λ(_:ι) (p:ℝ×ℝ)=>c*p.1+d*p.2)
   (λ _=>hr.measurable.aemeasurable)]
  simp only[hr.map_eq]
 exact hh.comp he
lemma dU (k:ℕ) :
 qu (λ x:ℝ=>x^k) (Gq 0 1) :=
 Hv (X:=id) (μ:=Gq 0 1) (by simp) k
lemma b8 {ι:Type*} [Fintype ι] (k:ℕ) :
 qu (λ z:ι→ℝ=>(∑e:ι, |z e|)^k) (bt ι) :=by
 rcases k with _ | k
 ·simp
 have h:∀e:ι,qu (λ z:ι→ℝ=> |z e| ^(k+1)) (bt ι) :=λ e=>by
  have h:=((He (λ _:ι=>Gq 0 1)
   e).integrable_comp_of_integrable (dU (k+1))).abs
  simp only[abs_pow,Function.comp_def,Function.eval] at h
  exact h
 refine((Hh Gy λ e _=>h e).const_mul ((GI ι:ℝ)^k)).mono'
  ((Finset.measurable_sum _ λ e _=>(GS e).abs).pow_const (k+1)).aestronglyMeasurable
  (GK _ λ z=> ?_)
 rw[Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Hi λ _ _=>abs_nonneg _) _)]
 exact pow_sum_le_card_mul_sum_pow (λ _ _=>abs_nonneg _) k
lemma cA {ι₁ ι₂:Type*} [Fintype ι₁] [Fintype ι₂] :
 qv (λ p:(ι₁→ℝ)×(ι₂→ℝ)=>Sum.elim p.1 p.2)
  ((bt ι₁).prod (bt ι₂)) (bt (ι₁ ⊕ ι₂)) :=by
 have hm:Measurable (λ p:(ι₁→ℝ)×(ι₂→ℝ)=>Sum.elim p.1 p.2) :=by
  refine Hf _ λ x=> ?_
  rcases x with i | j
  ·exact(GS i).comp GR
  ·exact(GS j).comp GZ
 refine⟨hm,(Jb λ s hs=> ?_).symm⟩
 have vJ:(λ p:(ι₁→ℝ)×(ι₂→ℝ)=>Sum.elim p.1 p.2) ⁻¹' (Set.univ.pi s)=
  (Set.univ.pi λ i:ι₁=>s (Sum.inl i))×ˢ (Set.univ.pi λ j:ι₂=>s (Sum.inr j)) :=by
  ext
  simp
 rw[H8 hm (HZ hs),vJ,Measure.prod_prod,bt,bt,Measure.pi_pi,
  Measure.pi_pi,Fintype.prod_sum_type]
end BasicGaussian
section Avg
variable {Θ:Type*} [MeasurableSpace Θ] {μ:El Θ}
lemma vv [IsFiniteMeasure μ] {F:Θ→ℝ} (hF:Measurable F) {C:ℝ} (h:∀x, |F x| ≤C) :
 qu F μ:=
 (GN C).mono' hF.aestronglyMeasurable (GK _ h)
def y4 (μ:El Θ) (h f:Θ→ℝ) :ℝ:=
 (∫θ,f θ*Gs (h θ)∂μ)/∫θ,Gs (h θ)∂μ
variable [dP μ]
lemma pB {f h:Θ→ℝ} (hf:Measurable f) (hh:Measurable h) {C D:ℝ} (hC:∀x, |f x| ≤C)
 (hD:∀x, |h x| ≤D) :qu (λ θ=>f θ*Gs (h θ)) μ:=by
 refine vv (hf.mul hh.exp) (C:=C*Gs D) λ x=> ?_
 rw[abs_mul,I3]
 exact mul_le_mul (hC x) (G1.2 ((le_abs_self _).trans (hD x))) (Real.exp_pos _).le
  ((abs_nonneg _).trans (hC x))
lemma wh {h:Θ→ℝ} (hh:Measurable h) {D:ℝ} (hD:∀x, |h x| ≤D) :
 qu (λ θ=>Gs (h θ)) μ∧0 < ∫θ,Gs (h θ)∂μ∧
  |Gu (∫θ,Gs (h θ)∂μ)| ≤D:=by
 have hi:qu (λ θ=>Gs (h θ)) μ:=by
  simpa using pB (μ:=μ) (f:=λ _=>1) GU hh (C:=1) (by simp) hD
 have h0:=I6 hi
 have h1:=Hb (GN _) hi λ x=>G1.2 (abs_le.1 (hD x)).1
 have h2:=Hb hi (GN _) λ x=>G1.2 (abs_le.1 (hD x)).2
 simp only[integral_const,probReal_univ,one_smul] at h1 h2
 exact⟨hi,h0,abs_le.2 ⟨(Real.le_log_iff_exp_le h0).2 h1,(Real.log_le_iff_le_exp h0).2 h2⟩⟩
lemma wx {f g h:Θ→ℝ} (hh:Measurable h) {D:ℝ} (hD:∀x, |h x| ≤D)
 (hf:Measurable f) (hg:Measurable g) {Cf Cg:ℝ} (uT:∀θ, |f θ| ≤Cf)
 (xp:∀θ, |g θ| ≤Cg) (eP:∀θ,f θ≤g θ) :y4 μ h f≤y4 μ h g:=
 GV (Hb (pB hf hh uT hD) (pB hg hh xp hD) λ θ=>
  mul_le_mul_of_nonneg_right (eP θ) (Real.exp_pos _).le) (wh hh hD).2.1.le
variable {g g' h h' :ℝ→Θ→ℝ} {t ε C:ℝ} (rI:0 < ε) (hC:1≤C)
 (hg:∀s,Measurable (g s)) (hh:∀s,Measurable (h s))
 (yA:∀s,Measurable (g' s)) (Bo:∀s,Measurable (h' s))
 (b:∀s∈Metric.ball t ε,∀θ, |g s θ| ≤C∧ |h s θ| ≤C∧ |g' s θ| ≤C∧ |h' s θ| ≤C)
 (dg:∀s∈Metric.ball t ε,∀θ,HasDerivAt (λ s=>g s θ) (g' s θ) s)
 (dh:∀s∈Metric.ball t ε,∀θ,HasDerivAt (λ s=>h s θ) (h' s θ) s)
include rI hC hg hh yA Bo b dg dh
lemma A5:
 HasDerivAt (λ s=>∫θ,g s θ*Gs (h s θ)∂μ)
  (∫θ,(g' t θ+g t θ*h' t θ)*Gs (h t θ)∂μ) t:=by
 have ht:=I9 (x:=t) rI
 refine(Hs
  (F:=λ s θ=>g s θ*Gs (h s θ))
  (F' :=λ s θ=>(g' s θ+g s θ*h' s θ)*Gs (h s θ))
  (bound:=λ _=>(C+C*C)*Gs C) (HO t rI)
  (.of_forall λ s=>((hg s).mul (hh s).exp).aestronglyMeasurable)
  (pB (hg t) (hh t) (λ θ=>(b t ht θ).1) (λ θ=>(b t ht θ).2.1))
  (((yA t).add ((hg t).mul (Bo t))).mul (hh t).exp).aestronglyMeasurable
  (GK _ λ θ s hs=> ?_) (GN _) (GK _ λ θ s hs=> ?_)).2
 ·obtain⟨b1,b2,b3,b4⟩:=b s hs θ
  rw[Real.norm_eq_abs,abs_mul,I3]
  refine mul_le_mul ((abs_add_le _ _).trans (HP b3 ?_))
   (G1.2 ((le_abs_self _).trans b2)) (Real.exp_pos _).le (by positivity)
  rw[abs_mul]
  exact mul_le_mul b1 b4 (abs_nonneg _) (by linarith)
 ·exact((dg s hs θ).mul (dh s hs θ).exp).congr_deriv (by ring)
lemma A7:
 HasDerivAt (λ s=>∫θ,Gs (h s θ)∂μ) (∫θ,h' t θ*Gs (h t θ)∂μ) t∧
 HasDerivAt (λ s=>y4 μ (h s) (g s))
  (y4 μ (h t) (λ θ=>g' t θ+g t θ*h' t θ)-y4 μ (h t) (g t)*y4 μ (h t) (h' t)) t:=by
 have h1:=A5 (μ:=μ) rI hC hg hh yA Bo b dg dh
 have h2:=A5 (μ:=μ) (g:=λ _ _=>1) (g' :=λ _ _=>0) rI hC (λ _=>GU) hh
  (λ _=>GU) Bo (λ s hs θ=>⟨by simpa using hC,(b s hs θ).2.1,
   by simpa using HT.trans hC,(b s hs θ).2.2.2⟩) (λ s _ _=>Ja s 1) dh
 simp only[one_mul,zero_add] at h2
 have h0:=(wh (μ:=μ) (hh t) λ θ=>(b t (I9 rI) θ).2.1).2.1
 exact⟨h2,(h1.div h2 h0.ne').congr_deriv (by unfold y4;field_simp)⟩
end Avg
section AbstractChannel
variable {Θ ι₀ ι:Type*} [MeasurableSpace Θ] [Fintype ι₀] [Fintype ι]
abbrev Om (Θ ι₀ ι:Type*) :=Θ×(ι₀→ℝ)×(ι→ℝ)
def ao (μ:El Θ) (ι₀ ι:Type*) [Fintype ι₀] [Fintype ι] :
 El (Θ×(ι₀→ℝ)×(ι→ℝ)) :=
 μ.prod ((bt ι₀).prod (bt ι))
instance xu (μ:El Θ) [dP μ] :
 dP (ao μ ι₀ ι) :=by
 unfold ao;infer_instance
def cM (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ)
 (θ:Θ) (oB:ι₀→ℝ) (y:ι→ℝ) :ℝ:=
 Gs ((∑e,(B θ e*oB e-B θ e^2/2))+
  ∑e,(Gt (2*r)*φ θ e*y e-r*φ θ e^2))
def jx (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ)
 (θ:Θ) (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :ℝ:=
 (∑e,(B θ e*ω.2.1 e+B θ e*B ω.1 e-B θ e^2/2))+
  ∑e,(Gt (2*r)*φ θ e*ω.2.2 e+2*r*φ θ e*φ ω.1 e-r*φ θ e^2)
def fW (μ:El Θ) (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ)
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :ℝ:=
 ∫θ,Gs (jx B φ r θ ω)∂μ
def kq (μ:El Θ) (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ)
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :ℝ:=
 Gu (fW μ B φ r ω)
def aq (μ:El Θ) (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ)
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) (f:Θ→ℝ) :ℝ:=
 (∫θ,f θ*Gs (jx B φ r θ ω)∂μ)/fW μ B φ r ω
def gC (μ:El Θ) (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ) :ℝ:=
 ∫ω,kq μ B φ r ω∂(ao μ ι₀ ι)
def c5 (φ:Θ→ι→ℝ) (r:ℝ)
 (θ:Θ) (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :ℝ:=
 ∑e,((ω.2.2 e/Gt (2*r))*φ θ e+2*φ θ e*φ ω.1 e-φ θ e^2)
def cw (μ:El Θ) (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ)
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :ℝ:=
 aq μ B φ r ω (λ θ=>c5 φ r θ ω)
def fv (μ:El Θ) (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ)
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :ℝ:=
 aq μ B φ r ω (λ θ=>c5 φ r θ ω^2)-cw μ B φ r ω^2 -
  (1/(2*r*Gt (2*r)))*∑e,ω.2.2 e*aq μ B φ r ω (λ θ=>φ θ e)
def bH (μ:El Θ) (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ) :ℝ:=
 ∑e:ι,∫ω,aq μ B φ r ω (λ θ=>φ θ e)^2∂(ao μ ι₀ ι)
def iZ (μ:El Θ) (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ) :ℝ:=
 ∫ω,fv μ B φ r ω∂(ao μ ι₀ ι)
lemma vj {κ:Type*} [Fintype κ] {b b' z:κ→ℝ} {M α β:ℝ} (Ds:0≤α) (tg:0≤β)
 (hb:∀e, |b e| ≤M) (mE:∀e, |b' e| ≤M) :
 |∑e,(α*(b e*z e)+β*(b e*b' e)-β/2*b e^2)| ≤
  α*M*(∑e, |z e|)+(GI κ:ℝ)*(3/2*β*M^2) :=by
 rw[Finset.mul_sum,←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const,←Finset.sum_add_distrib]
 refine(IB _ _).trans (G0 λ e _=> ?_)
 have hM:=(abs_nonneg _).trans (hb e)
 have h1: |α*(b e*z e)| ≤α*M* |z e| :=by
  rw[abs_mul,abs_mul,abs_of_nonneg Ds,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb e) (abs_nonneg _)) Ds
 have h2: |β*(b e*b' e)| ≤β*(M*M) :=by
  rw[abs_mul,abs_mul,abs_of_nonneg tg]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hb e) (mE e) (abs_nonneg _) hM) tg
 have h3: |β/2*b e^2| ≤β/2*M^2:=by
  rw[abs_mul,abs_of_nonneg (by positivity:0≤β/2),abs_pow]
  exact mul_le_mul_of_nonneg_left (Hr (abs_nonneg _) (hb e) 2) (by positivity)
 have h4:=abs_sub (α*(b e*z e)+β*(b e*b' e)) (β/2*b e^2)
 have h5:=abs_add_le (α*(b e*z e)) (β*(b e*b' e))
 linarith
omit [MeasurableSpace Θ] in
lemma eV {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} {MB cU r:ℝ}
 (b9:0≤MB) (aJ:0≤ cU) (hr:0≤ r)
 (hB:∀θ e, |B θ e| ≤MB) (bd:∀θ e, |φ θ e| ≤ cU)
 (θ:Θ) (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 |jx B φ r θ ω| ≤
  MB*(∑e, |ω.2.1 e|)+(GI ι₀:ℝ)*(3*MB^2/2)+
  Gt (2*r)*cU*(∑e, |ω.2.2 e|)+(GI ι:ℝ)*(3*r*cU^2) :=by
 have h1:=vj (z:=ω.2.1) HT HT (hB θ) (hB ω.1)
 have h2:=vj (z:=ω.2.2) (Real.sqrt_nonneg (2*r)) (mul_nonneg two_pos.le hr) (bd θ) (bd ω.1)
 refine((abs_add_le _ _).trans (HP
  (le_of_eq_of_le (congrArg _ (GJ rfl λ e _=>by ring)) h1)
  (le_of_eq_of_le (congrArg _ (GJ rfl λ e _=>by ring)) h2))).trans (HU (by ring))
omit [MeasurableSpace Θ] [Fintype ι₀] in
lemma i7 {φ:Θ→ι→ℝ} {cU r:ℝ} (aJ:0≤ cU) (hr:0 < r)
 (bd:∀θ e, |φ θ e| ≤ cU) (θ:Θ) (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 |c5 φ r θ ω| ≤
  (cU/Gt (2*r))*(∑e, |ω.2.2 e|)+(GI ι:ℝ)*(3*cU^2) :=by
 have h2:=vj (z:=ω.2.2) (inv_nonneg.2 (Real.sqrt_nonneg (2*r))) two_pos.le (bd θ) (bd ω.1)
 exact(le_of_eq_of_le (congrArg _ (GJ rfl λ e _=>by ring)) h2).trans (HU (by ring))
omit [Fintype ι₀] [Fintype ι] in
lemma vb {κ β:Type*} {A:Θ→κ→ℝ} (hA:Measurable A) [MeasurableSpace β] {T:β→Θ}
 (hT:Measurable T) (e:κ) :Measurable λ p=>A (T p) e:=
 (GS e).comp (hA.comp hT)
lemma g6 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ) (r:ℝ) :
 Measurable (λ p:Θ×(Θ×(ι₀→ℝ)×(ι→ℝ))=>jx B φ r p.1 p.2) :=by
 have t:Measurable λ p:Θ×(Θ×(ι₀→ℝ)×(ι→ℝ))=>p.2:=GZ
 have h1:=vb bu (β:=Θ×(Θ×(ι₀→ℝ)×(ι→ℝ))) GR
 have h2:=vb aw (β:=Θ×(Θ×(ι₀→ℝ)×(ι→ℝ))) GR
 exact(Finset.measurable_sum _ λ e _=>
  (((h1 e).mul ((GS e).comp t.snd.fst)).add ((h1 e).mul (vb bu t.fst e))).sub
   (((h1 e).pow_const 2).div_const 2)).add (Finset.measurable_sum _ λ e _=>
  (((GU.mul (h2 e)).mul ((GS e).comp t.snd.snd)).add
   ((GU.mul (h2 e)).mul (vb aw t.fst e))).sub (GU.mul ((h2 e).pow_const 2)))
omit [Fintype ι₀] in
lemma eM {φ:Θ→ι→ℝ} (aw:Measurable φ) (r:ℝ) :
 Measurable (λ p:Θ×(Θ×(ι₀→ℝ)×(ι→ℝ))=>c5 φ r p.1 p.2) :=by
 have t:Measurable λ p:Θ×(Θ×(ι₀→ℝ)×(ι→ℝ))=>p.2:=GZ
 have h2:=vb aw (β:=Θ×(Θ×(ι₀→ℝ)×(ι→ℝ))) GR
 exact Finset.measurable_sum _ λ e _=>
  (((((GS e).comp t.snd.snd).div_const _).mul (h2 e)).add
   ((GU.mul (h2 e)).mul (vb aw t.fst e))).sub ((h2 e).pow_const 2)
omit [MeasurableSpace Θ] in
lemma jv (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) {r:ℝ} (hr:0 < r)
 (θ:Θ) (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 HasDerivAt (λ s=>jx B φ s θ ω) (c5 φ r θ ω) r:=by
 refine(HM λ e _=> ?_).const_add _
 have h0:=((Hx r).const_mul (2:ℝ))
 have h1:=h0.sqrt (by simp[hr.ne'])
 refine((((h1.mul_const (φ θ e)).mul_const (ω.2.2 e)).add ((h0.mul_const (φ θ e)).mul_const
  (φ ω.1 e))).sub ((Hx r).mul_const (φ θ e^2))).congr_deriv ?_
 simp only[id,mul_one]
 field_simp
omit [MeasurableSpace Θ] [Fintype ι₀] in
lemma m4 (φ:Θ→ι→ℝ) {r:ℝ} (hr:0 < r) (θ:Θ) (ω:Om Θ ι₀ ι) :
 HasDerivAt (λ s=>c5 φ s θ ω)
  (-(1/(2*r*Gt (2*r)))*∑e,ω.2.2 e*φ θ e) r:=by
 rw[Finset.mul_sum]
 refine HM λ e _=> ?_
 have h0:=((Hx r).const_mul (2:ℝ))
 have h1:=h0.sqrt (by simp[hr.ne'])
 have h2:Gt (2*r)≠0:=by positivity
 refine(((((Ja r (ω.2.2 e)).div h1 h2).mul_const (φ θ e)).add_const
  (2*φ θ e*φ ω.1 e)).sub_const (φ θ e^2)).congr_deriv ?_
 have h3:Gt (2*r)^2=2*r:=Real.sq_sqrt (by positivity)
 simp only[id,mul_one,h3]
 field_simp
 ring
def Bd {α:Type*} [MeasurableSpace α] (f:α→ℝ) :Prop:=Measurable f∧∃C,∀x, |f x| ≤C
section BdLemmas
variable {α:Type*} [MeasurableSpace α] {f g:α→ℝ}
lemma Bd.mk' (hf:Measurable f) {C:ℝ} (h:∀x, |f x| ≤C) :Bd f:=⟨hf,C,h⟩
lemma Bd.const (c:ℝ) :Bd (λ _:α=>c) :=⟨GU, |c|,λ _=>Hd⟩
lemma Bd.mul (hf:Bd f) (hg:Bd g) :Bd (λ x=>f x*g x) :=by
 obtain⟨hf,C,hC⟩:=hf
 obtain⟨hg,D,hD⟩:=hg
 exact⟨hf.mul hg,C*D,λ x=>(abs_mul _ _).trans_le
  (mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x)))⟩
lemma Bd.add (hf:Bd f) (hg:Bd g) :Bd (λ x=>f x+g x) :=by
 obtain⟨hf,C,hC⟩:=hf
 obtain⟨hg,D,hD⟩:=hg
 exact⟨hf.add hg,C+D,λ x=>(abs_add_le _ _).trans (HP (hC x) (hD x))⟩
lemma Bd.cmul (hf:Bd f) (c:ℝ) :Bd (λ x=>c*f x) :=(Bd.const c).mul hf
lemma Bd.sub (hf:Bd f) (hg:Bd g) :Bd (λ x=>f x-g x) :=by
 simpa[sub_eq_add_neg] using hf.add (hg.cmul (-1))
lemma Bd.pow2 (hf:Bd f) :Bd (λ x=>f x^2) :=by simpa[sq] using hf.mul hf
lemma Bd.sum {κ:Type*} (s:Finset κ) {f:κ→α→ℝ} (h:∀k∈s,Bd (f k)) :
 Bd (λ x=>∑k∈s,f k x) :=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using Bd.const (α:=α) 0
 | insert a s ha ih=>
  simp only[Finset.sum_insert ha]
  exact(h a (by simp)).add (ih λ k hk=>h k (by simp[hk]))
lemma Bd.comp {β:Type*} [MeasurableSpace β] {T:β→α} (hf:Bd f) (hT:Measurable T) :
 Bd (λ x=>f (T x)) :=⟨hf.1.comp hT,hf.2.imp λ _ h x=>h _⟩
lemma Bd.int {ν:El α} [IsFiniteMeasure ν] (hf:Bd f) :qu f ν:=
 hf.2.elim λ _ h=>vv hf.1 h
end BdLemmas
lemma aY {μ:El Θ} [dP μ] (k:ℕ) :
 qu (λ ω:Θ×(ι₀→ℝ)×(ι→ℝ)=>(∑e:ι, |ω.2.2 e|)^k) (ao μ ι₀ ι) :=
 ((b8 (ι:=ι) k).comp_snd (bt ι₀)).comp_snd μ
lemma vu {μ:El Θ} [dP μ] {F:Om Θ ι₀ ι→ℝ} (hF:Measurable F) {C:ℝ}
 (k:ℕ) (h:∀ω, |F ω| ≤C*(1+∑e, |ω.2.2 e|)^k) :qu F (ao μ ι₀ ι) :=by
 have h1:qu (λ ω:Om Θ ι₀ ι=>C*(1+∑e, |ω.2.2 e|)^k) (ao μ ι₀ ι) :=by
  refine Integrable.const_mul ?_ C
  simp_rw [add_pow,one_pow,one_mul]
  exact Hh _ λ m _=>(aY (k-m)).mul_const _
 exact h1.mono' hF.aestronglyMeasurable (GK _ h)
lemma Bd.zint {μ:El Θ} [dP μ] {F:Om Θ ι₀ ι→ℝ} (hF:Bd F) (e:ι) :
 qu (λ ω=>ω.2.2 e*F ω) (ao μ ι₀ ι) :=by
 obtain⟨hF,C,hC⟩:=hF
 refine vu (C:=C) (by fun_prop) 1 λ ω=> ?_
 rw[abs_mul,pow_one,mul_comm]
 have:=H5 (f:=λ e=> |ω.2.2 e|) (λ _ _=>abs_nonneg _) (Finset.mem_univ e)
 exact mul_le_mul (hC ω) (by linarith) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
lemma yY {μ:El Θ} [dP μ] {F F' :ℝ→Om Θ ι₀ ι→ℝ} {t ε C:ℝ} (k:ℕ)
 (rI:0 < ε) (hF:∀s,Measurable (F s)) (hi:qu (F t) (ao μ ι₀ ι))
 (yS:∀s,Measurable (F' s))
 (b:∀s∈Metric.ball t ε,∀ω, |F' s ω| ≤C*(1+∑e, |ω.2.2 e|)^k)
 (d:∀s∈Metric.ball t ε,∀ω,HasDerivAt (λ s=>F s ω) (F' s ω) s) :
 HasDerivAt (λ s=>∫ω,F s ω∂(ao μ ι₀ ι)) (∫ω,F' t ω∂(ao μ ι₀ ι)) t:=by
 have hm:Measurable λ ω:Om Θ ι₀ ι=>C*(1+∑e, |ω.2.2 e|)^k:=by fun_prop
 have hb:=b t (I9 rI)
 exact(Hs (HO t rI)
  (.of_forall λ s=>(hF s).aestronglyMeasurable) hi (yS t).aestronglyMeasurable
  (GK _ λ ω s hs=>b s hs ω)
  (vu (C:=C) hm k λ ω=>(abs_of_nonneg ((abs_nonneg _).trans (hb ω))).le)
  (GK _ λ ω s hs=>d s hs ω)).2
lemma bS {μ:El Θ} [SFinite μ]
 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ) (r:ℝ) :
 Measurable (kq μ B φ r) :=
 ((g6 bu aw r).comp Jf).exp.stronglyMeasurable.integral_prod_right'.measurable.log
lemma bK {μ:El Θ} [SFinite μ]
 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ) (r:ℝ)
 {F:Θ→(Θ×(ι₀→ℝ)×(ι→ℝ))→ℝ}
 (FR:Measurable (λ p:Θ×(Θ×(ι₀→ℝ)×(ι→ℝ))=>F p.1 p.2)) :
 Measurable (λ ω=>aq μ B φ r ω (λ θ=>F θ ω)) :=by
 have h:=((g6 bu aw r).comp Jf).exp
 exact((FR.comp Jf).mul h).stronglyMeasurable.integral_prod_right'.measurable.div
  h.stronglyMeasurable.integral_prod_right'.measurable
lemma bx {μ:El Θ} [SFinite μ]
 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ) (r:ℝ)
 {f:Θ→ℝ} (hf:Measurable f) :
 Measurable (λ ω=>aq μ B φ r ω f) :=
 bK bu aw r (hf.comp GR)
lemma bL {μ:El Θ} [SFinite μ]
 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ) (r:ℝ) :
 Measurable (cw μ B φ r) :=
 bK bu aw r (eM aw r)
lemma iW {μ:El Θ} [SFinite μ]
 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ) (r:ℝ) :
 Measurable (fv μ B φ r) :=by
 have h1:=bK (μ:=μ) bu aw r
  (F:=λ θ ω=>c5 φ r θ ω^2) ((eM (ι₀:=ι₀) aw r).pow_const 2)
 have h2:=bL (μ:=μ) bu aw r
 have h3:∀e,Measurable (λ ω=>aq μ B φ r ω λ θ=>φ θ e) :=λ e=>
  bx bu aw r (by fun_prop)
 unfold fv
 fun_prop
lemma bJ {μ:El Θ} (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ)
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) (c:ℝ) (f:Θ→ℝ) :
 aq μ B φ r ω (λ θ=>c*f θ)=c*aq μ B φ r ω f:=by
 simp only[aq,mul_assoc,integral_const_mul,mul_div_assoc]
def kH (MB cU R:ℝ) (ω:Om Θ ι₀ ι) :ℝ:=
 MB*(∑e, |ω.2.1 e|)+(GI ι₀:ℝ)*(3*MB^2/2)+
  Gt (2*R)*cU*(∑e, |ω.2.2 e|)+(GI ι:ℝ)*(3*R*cU^2)
omit [MeasurableSpace Θ] in
lemma rG {MB cU s R:ℝ} (aJ:0≤ cU) (h:s≤R) (ω:Om Θ ι₀ ι) :kH MB cU s ω≤kH MB cU R ω:=by
 unfold kH
 gcongr
lemma vq (μ:El Θ) [dP μ] (MB cU R:ℝ) :
 qu (kH MB cU R) (ao μ ι₀ ι) :=by
 have h1:=((b8 (ι:=ι₀) 1).comp_fst (bt ι)).comp_snd μ
 have h2:=aY (μ:=μ) (ι₀:=ι₀) (ι:=ι) 1
 simp only[pow_one] at h1 h2
 exact(((h1.const_mul MB).add (GN _)).add (h2.const_mul _)).add (GN _)
section Posterior
variable {μ:El Θ} [dP μ]
 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ)
 {MB cU r:ℝ} (b9:0≤MB) (aJ:0≤ cU) (hr:0≤ r)
 (hB:∀θ e, |B θ e| ≤MB) (bd:∀θ e, |φ θ e| ≤ cU)
omit [dP μ] in
include bu aw in
lemma jw (r:ℝ) (ω:Om Θ ι₀ ι) :Measurable λ θ=>jx B φ r θ ω:=
 (g6 bu aw r).comp (Ih.prodMk GU)
include bu aw b9 aJ hr hB bd
lemma rV (ω:Om Θ ι₀ ι) :qu (λ θ=>Gs (jx B φ r θ ω)) μ∧0 < fW μ B φ r ω∧
 |kq μ B φ r ω| ≤kH MB cU r ω:=
 wh (jw bu aw r ω) λ θ=>eV b9 aJ hr hB bd θ ω
lemma g7 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 qu (λ θ=>Gs (jx B φ r θ ω)) μ:=
 (rV bu aw b9 aJ hr hB bd ω).1
lemma gL (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :0 < fW μ B φ r ω:=
 (rV bu aw b9 aJ hr hB bd ω).2.1
lemma nF (ω:Om Θ ι₀ ι) ⦃f:Θ→ℝ⦄ (hf:Bd f) :
 qu (λ θ=>f θ*Gs (jx B φ r θ ω)) μ:=
 hf.2.elim λ _ h=>pB hf.1 (jw bu aw r ω) h λ θ=>eV b9 aJ hr hB bd θ ω
lemma f7 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) (c:ℝ) :aq μ B φ r ω (λ _=>c)=c:=by
 unfold aq
 rw[integral_const_mul]
 exact mul_div_cancel_right₀ _ (gL bu aw b9 aJ hr hB bd ω).ne'
lemma mj (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) {f g:Θ→ℝ} (hf:Measurable f) (hg:Measurable g)
 {Cf Cg:ℝ} (uT:∀θ, |f θ| ≤Cf) (xp:∀θ, |g θ| ≤Cg) (eP:∀θ,f θ≤g θ) :
 aq μ B φ r ω f≤aq μ B φ r ω g:=
 wx (jw bu aw r ω) (λ θ=>eV b9 aJ hr hB bd θ ω) hf hg uT xp eP
lemma cj (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) {f:Θ→ℝ} (hf:Measurable f) {C:ℝ}
 (hC:∀θ, |f θ| ≤C) : |aq μ B φ r ω f| ≤C:=by
 have h1:=mj (μ:=μ) bu aw b9 aJ hr hB bd ω GU hf (λ _=>Hd) hC
  λ θ=>(abs_le.1 (hC θ)).1
 have h2:=mj (μ:=μ) bu aw b9 aJ hr hB bd ω hf GU hC (λ _=>Hd)
  λ θ=>(abs_le.1 (hC θ)).2
 rw[f7 bu aw b9 aJ hr hB bd ω] at h1 h2
 exact abs_le.2 ⟨h1,h2⟩
lemma ra (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) {f g:Θ→ℝ} (hf:Measurable f) (hg:Measurable g)
 {Cf Cg:ℝ} (uT:∀θ, |f θ| ≤Cf) (xp:∀θ, |g θ| ≤Cg) :
 aq μ B φ r ω (λ θ=>f θ+g θ)=aq μ B φ r ω f+aq μ B φ r ω g:=by
 have h:=nF (μ:=μ) bu aw b9 aJ hr hB bd ω
 simp only[aq,←add_div,add_mul]
 rw[GW (h ⟨hf,_,uT⟩) (h ⟨hg,_,xp⟩)]
lemma lu (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) {f g:Θ→ℝ} (hf:Measurable f) (hg:Measurable g)
 {Cf Cg:ℝ} (uT:∀θ, |f θ| ≤Cf) (xp:∀θ, |g θ| ≤Cg) :
 aq μ B φ r ω (λ θ=>f θ-g θ)=aq μ B φ r ω f-aq μ B φ r ω g:=by
 have h:=nF (μ:=μ) bu aw b9 aJ hr hB bd ω
 simp only[aq,←sub_div,sub_mul]
 rw[G7 (h ⟨hf,_,uT⟩) (h ⟨hg,_,xp⟩)]
lemma lr (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) {κ:Type*} (s:Finset κ) (f:κ→Θ→ℝ)
 (hf:∀k∈s,Measurable (f k)) (hC:∀k∈s,∃C,∀θ, |f k θ| ≤C) :
 aq μ B φ r ω (λ θ=>∑k∈s,f k θ)=∑k∈s,aq μ B φ r ω (f k) :=by
 have h:=nF (μ:=μ) bu aw b9 aJ hr hB bd ω
 simp only[aq,←Finset.sum_div,Finset.sum_mul]
 rw[integral_finsetSum _ λ k hk=>h ⟨hf k hk,hC k hk⟩]
lemma kV (ω:Om Θ ι₀ ι) {f:Θ→ℝ} (hf:Bd f) :
 aq μ B φ r ω f^2≤aq μ B φ r ω (λ θ=>f θ^2) :=by
 set m:=aq μ B φ r ω f with hm
 obtain⟨h1,C,h2⟩:=hf.cmul (2*m)
 obtain⟨h3,D,h4⟩:=Bd.const (α:=Θ) (m^2)
 obtain⟨h5,E,h6⟩:=(hf.cmul (2*m)).sub (Bd.const (m^2))
 obtain⟨h7,F,h8⟩:=hf.pow2
 have h:=mj (μ:=μ) bu aw b9 aJ hr hB bd ω h5 h7 h6 h8
  λ θ=>by nlinarith only[sq_nonneg (f θ-m)]
 rw[lu bu aw b9 aJ hr hB bd ω h1 h3 h2 h4,bJ,
  f7 bu aw b9 aJ hr hB bd,←hm] at h
 linarith only[h]
lemma Bd.aq {f:Θ→ℝ} (hf:Bd f) :Bd λ ω:Om Θ ι₀ ι=>aq μ B φ r ω f:=
 ⟨bx bu aw r hf.1,hf.2.imp λ _ h ω=>cj bu aw b9 aJ hr hB bd ω hf.1 h⟩
lemma eI:qu (kq μ B φ r) (ao μ ι₀ ι) :=
 (vq μ MB cU r).mono' (bS bu aw r).aestronglyMeasurable
  (GK _ λ ω=>(rV bu aw b9 aJ hr hB bd ω).2.2)
omit [MeasurableSpace Θ] [dP μ] [Fintype ι₀] [Fintype ι] bu aw b9 aJ hr hB bd in
variable (B φ r) in
def jn (ω:Om Θ ι₀ ι) :(ι₀→ℝ)×(ι→ℝ) :=
 (λ e=>B ω.1 e+ω.2.1 e,λ e=>Gt (2*r)*φ ω.1 e+ω.2.2 e)
omit [dP μ] b9 aJ hr hB bd in
lemma gp:Measurable (jn B φ r (ι₀:=ι₀) (ι:=ι)) :=by
 have h1:=vb bu (β:=Om Θ ι₀ ι) GR
 have h2:=vb aw (β:=Om Θ ι₀ ι) GR
 exact(Hf _ λ e=>(h1 e).add ((GS e).comp GZ.fst)).prodMk
  (Hf _ λ e=>((h2 e).const_mul _).add ((GS e).comp GZ.snd))
omit [MeasurableSpace Θ] [dP μ] bu aw b9 aJ hB bd in
lemma pY (θ:Θ) (ω:Om Θ ι₀ ι) :
 Gs (jx B φ r θ ω)=cM B φ r θ (jn B φ r ω).1 (jn B φ r ω).2:=by
 have h:=Real.mul_self_sqrt (by positivity:0≤2*r)
 refine congrArg Gs (congrArg₂ _ (GJ rfl λ e _=> ?_) (GJ rfl λ e _=> ?_))
 ·simp only[jn]
  ring
 ·simp only[jn]
  linear_combination -φ θ e*φ ω.1 e*h
omit [dP μ] b9 aJ hr hB bd in
lemma da:
 Measurable (λ p:Om Θ ι₀ ι=>cM B φ r p.1 p.2.1 p.2.2) :=by
 have h1:=vb bu (β:=Om Θ ι₀ ι) GR
 have h2:=vb aw (β:=Om Θ ι₀ ι) GR
 exact((Finset.measurable_sum _ λ e _=>((h1 e).mul ((GS e).comp GZ.fst)).sub
  (((h1 e).pow_const 2).div_const 2)).add (Finset.measurable_sum _ λ e _=>
  (((h2 e).const_mul _).mul ((GS e).comp GZ.snd)).sub
   (((h2 e).pow_const 2).const_mul r))).exp
omit b9 aJ hB bd in
lemma sr {F:Om Θ ι₀ ι→ℝ≥0∞} (hF:Measurable F) :
 ∫⁻ ω,F (ω.1,jn B φ r ω)∂(ao μ ι₀ ι)=
  ∫⁻ ω,GA (cM B φ r ω.1 ω.2.1 ω.2.2)*F ω∂(ao μ ι₀ ι) :=by
 have hK:=(da (r:=r) bu aw).ennreal_ofReal
 have hT:=GR.prodMk (gp (r:=r) bu aw)
 have hL:Measurable λ ω:Om Θ ι₀ ι=>F (ω.1,jn B φ r ω) :=hF.comp hT
 have hM:Measurable λ ω:Om Θ ι₀ ι=>GA (cM B φ r ω.1 ω.2.1 ω.2.2)*F ω:=hK.mul hF
 unfold ao
 rw[lintegral_prod _ hL.aemeasurable,lintegral_prod _ hM.aemeasurable]
 refine Il λ θ=> ?_
 have m:Measurable λ p:(ι₀→ℝ)×(ι→ℝ)=>(θ,p) :=GU.prodMk Ih
 refine(lintegral_prod _ (hL.comp m).aemeasurable).trans
  (Eq.trans ?_ (lintegral_prod _ (hM.comp m).aemeasurable).symm)
 have zb:=Real.sq_sqrt (by positivity:0≤2*r)
 have h1:∀w:ι₀→ℝ,∫⁻ z,F (θ,w,λ e=>Gt (2*r)*φ θ e+z e)∂(bt ι)=
  ∫⁻ y,GA (Gs (∑e,(Gt (2*r)*φ θ e*y e-r*φ θ e^2)))*F (θ,w,y)
   ∂(bt ι) :=by
  intro w
  refine(j0 (λ e=>Gt (2*r)*φ θ e) (F:=λ y=>F (θ,w,y))
   (hF.comp (m.comp (GU.prodMk Ih)))).trans (Il λ y=> ?_)
  congr 4
  ext e
  rw[mul_pow,zb]
  ring
 have h2:Measurable λ p:(ι₀→ℝ)×(ι→ℝ)=>
  GA (Gs (∑e,(Gt (2*r)*φ θ e*p.2 e-r*φ θ e^2)))*F (θ,p) :=
  (by fun_prop:Measurable λ p:(ι₀→ℝ)×(ι→ℝ)=>
   GA (Gs (∑e,(Gt (2*r)*φ θ e*p.2 e-r*φ θ e^2)))).mul (hF.comp m)
 simp only[Function.comp_def,jn]
 simp_rw [h1]
 rw[j0 (λ e=>B θ e) (F:=λ w=>∫⁻ y,GA (Gs
  (∑e,(Gt (2*r)*φ θ e*y e-r*φ θ e^2)))*F (θ,w,y)∂(bt ι)) h2.lintegral_prod_right']
 refine Il λ w=> ?_
 refine(lintegral_const_mul _ (h2.comp ((GU (a:=w)).prodMk Ih))).symm.trans
  (Il λ y=> ?_)
 simp only[Function.comp_def,id,cM,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc,mul_comm (w _)]
omit b9 aJ hB bd in
lemma tX {F:Om Θ ι₀ ι→ℝ} (hF:Measurable F) :
 ∫ω,F (ω.1,jn B φ r ω)∂(ao μ ι₀ ι)=
  ∫ω,cM B φ r ω.1 ω.2.1 ω.2.2*F ω∂(ao μ ι₀ ι) :=by
 have hK:=da (r:=r) bu aw
 have hT:=GR.prodMk (gp (r:=r) bu aw)
 have h:(ao μ ι₀ ι).map (λ ω=>(ω.1,jn B φ r ω))=
  (ao μ ι₀ ι).withDensity λ ω=>GA (cM B φ r ω.1 ω.2.1 ω.2.2) :=by
  refine Measure.ext_of_lintegral _ λ G hG=> ?_
  rw[lintegral_map hG hT,sr bu aw hr hG,
   lintegral_withDensity_eq_lintegral_mul _ hK.ennreal_ofReal hG]
  rfl
 rw[←integral_map hT.aemeasurable hF.aestronglyMeasurable,h,
  IV hK.ennreal_ofReal (GK _ λ _=>ENNReal.ofReal_lt_top)]
 simp only[smul_eq_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,cM]
omit [dP μ] bu aw b9 aJ hr hB bd in
variable (μ B φ r) in
def gY (f:Θ→ℝ) (y:(ι₀→ℝ)×(ι→ℝ)) :ℝ:=
 (∫θ,f θ*cM B φ r θ y.1 y.2∂μ)/∫θ,cM B φ r θ y.1 y.2∂μ
omit [dP μ] bu aw b9 aJ hB bd in
lemma m7 (ω:Om Θ ι₀ ι) (f:Θ→ℝ) :aq μ B φ r ω f=gY μ B φ r f (jn B φ r ω) :=by
 simp only[aq,fW,gY,pY hr]
omit [MeasurableSpace Θ] [Fintype ι₀] [Fintype ι] [dP μ] bu aw b9 aJ hr hB bd in
lemma qW [Nonempty Θ] (y:(ι₀→ℝ)×(ι→ℝ)) :∃ω:Om Θ ι₀ ι,jn B φ r ω=y:=by
 obtain⟨θ⟩:= ‹Nonempty Θ›
 exact⟨(θ,λ e=>y.1 e-B θ e,λ e=>y.2 e-Gt (2*r)*φ θ e),by simp[jn]⟩
lemma Bd.gY {f:Θ→ℝ} (hf:Bd f) :Bd (gY μ B φ r f) :=by
 have:=Ii μ
 have h:=(da (r:=r) bu aw).comp Jf
 refine⟨((hf.1.comp GZ).mul h).stronglyMeasurable.integral_prod_right'.measurable.div
  h.stronglyMeasurable.integral_prod_right'.measurable,hf.2.imp λ C hC y=> ?_⟩
 obtain⟨ω,rfl⟩:=qW (B:=B) (φ:=φ) (r:=r) y
 rw[←m7 hr]
 exact cj bu aw b9 aJ hr hB bd ω hf.1 hC
lemma zo {f:Θ→ℝ} (hf:Bd f) {H:(ι₀→ℝ)×(ι→ℝ)→ℝ} (hH:Bd H) :
 ∫ω,f ω.1*H (jn B φ r ω)∂(ao μ ι₀ ι)=
  ∫ω,aq μ B φ r ω f*H (jn B φ r ω)∂(ao μ ι₀ ι) :=by
 have:=Ii μ
 have hg:=Bd.gY (μ:=μ) bu aw b9 aJ hr hB bd hf
 have hK:=da (r:=r) bu aw
 have FQ:qu (λ ω:Om Θ ι₀ ι=>cM B φ r ω.1 ω.2.1 ω.2.2) (ao μ ι₀ ι) :=by
  refine⟨hK.aestronglyMeasurable,?_⟩
  have h:=sr (μ:=μ) bu aw hr (F:=λ _=>1) GU
  simp only[mul_one,lintegral_const,measure_univ] at h
  have hp:∀ω:Om Θ ι₀ ι,0≤ cM B φ r ω.1 ω.2.1 ω.2.2:=λ _=>(Real.exp_pos _).le
  rw[hasFiniteIntegral_iff_ofReal (GK _ hp),←h]
  exact ENNReal.one_lt_top
 have hm:∀ {G:Om Θ ι₀ ι→ℝ},Bd G→
  qu (λ ω=>cM B φ r ω.1 ω.2.1 ω.2.2*G ω) (ao μ ι₀ ι) :=λ hG=>
  hG.2.elim λ C hC=>FQ.mul_bdd (c:=C) hG.1.aestronglyMeasurable (GK _ hC)
 have h1:=(hf.comp GR).mul (hH.comp (GZ (α:=Θ)))
 have h2:=(hg.comp (GZ (α:=Θ))).mul (hH.comp (GZ (α:=Θ)))
 simp_rw [m7 hr]
 rw[tX bu aw hr h1.1,tX bu aw hr h2.1]
 refine(Ij _ (hm h1)).trans (Eq.trans ?_ (Ij _ (hm h2)).symm)
 refine GQ (GK _ λ y=> ?_)
 obtain⟨ω,rfl⟩:=qW (B:=B) (φ:=φ) (r:=r) y
 have h0:=(gL (μ:=μ) bu aw b9 aJ hr hB bd ω).ne'
 simp only[fW,pY hr] at h0
 simp only[←mul_assoc,integral_mul_const]
 simp only[gY,mul_comm (cM _ _ _ _ _ _)]
 field_simp
lemma xv {f g₁ g₂ g₃:Θ→ℝ} (hf:Bd f) (af:Bd g₁) (ag:Bd g₂) (BK:Bd g₃) :
 ∫ω,f ω.1*(aq μ B φ r ω g₁*aq μ B φ r ω g₂*aq μ B φ r ω g₃)∂(ao μ ι₀ ι)=
  ∫ω,aq μ B φ r ω f*(aq μ B φ r ω g₁*aq μ B φ r ω g₂*aq μ B φ r ω g₃)
   ∂(ao μ ι₀ ι) :=by
 have h:∀ {g:Θ→ℝ},Bd g→Bd (Channel.gY μ B φ r g) :=λ hg=>
  Bd.gY bu aw b9 aJ hr hB bd hg
 have:=zo (μ:=μ) bu aw b9 aJ hr hB bd hf (((h af).mul (h ag)).mul (h BK))
 simpa only[←m7 hr] using this
lemma dq {g f:Θ→ℝ} (hg:Measurable g) (hf:Measurable f)
 {Cg Cf:ℝ} (xp:∀θ, |g θ| ≤Cg) (uT:∀θ, |f θ| ≤Cf) :
 ∫ω,g ω.1*aq μ B φ r ω f∂(ao μ ι₀ ι)=
  ∫ω,aq μ B φ r ω g*aq μ B φ r ω f∂(ao μ ι₀ ι) :=by
 simpa only[f7 bu aw b9 aJ hr hB bd,mul_one] using
  xv (μ:=μ) bu aw b9 aJ hr hB bd ⟨hg,_,xp⟩ ⟨hf,_,uT⟩ (Bd.const 1) (Bd.const 1)
end Posterior
theorem eu {μ:El Θ} [dP μ]
 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ)
 {MB cU je jd:ℝ} (b9:0≤MB) (aJ:0≤ cU) (sE:0≤je) (wd:je≤jd)
 (hB:∀θ e, |B θ e| ≤MB) (bd:∀θ e, |φ θ e| ≤ cU)
 {f:Θ→ℝ} (hf:Measurable f) {Cf:ℝ} (uT:∀θ, |f θ| ≤Cf) :
 ∫ω,aq μ B φ je ω f^2∂(ao μ ι₀ ι)≤
  ∫ω,aq μ B φ jd ω f^2∂(ao μ ι₀ ι) :=by
 rcases wd.eq_or_lt with rfl | fB
 ·exact Hd
 have vG:=sE.trans_lt fB
 have Ag:Bd f:=⟨hf,_,uT⟩
 have hq:je/jd≤1:=(div_le_one vG).2 wd
 set c:=Gt (je/jd) with hc
 set d:=Gt (1-je/jd) with hd
 have D0:c^2+d^2=1:=by
  rw[hc,hd,Real.sq_sqrt (by positivity),Real.sq_sqrt (by linarith)]
  ring
 have Fq:c*Gt (2*jd)=Gt (2*je) :=by
  rw[hc,←Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
 let R:Om Θ ι₀ ι×(ι→ℝ)→Om Θ ι₀ ι:=λ p=>(p.1.1,p.1.2.1,λ e=>c*p.1.2.2 e+d*p.2 e)
 have hR:qv R ((ao μ ι₀ ι).prod (bt ι)) (ao μ ι₀ ι) :=
  ((MeasurePreserving.id μ).prod ((MeasurePreserving.id (bt ι₀)).prod (uB (ι:=ι) c d D0))).comp
   (((MeasurePreserving.id μ).prod (G4 (bt ι₀) (bt ι) (bt ι))).comp
    (G4 μ ((bt ι₀).prod (bt ι)) (bt ι)))
 have hI:∀ {G:Om Θ ι₀ ι→ℝ},Bd G→∫ω,G ω∂(ao μ ι₀ ι)=
  ∫x,∫ω,G (R (ω,x))∂(ao μ ι₀ ι)∂(bt ι) :=by
  intro G hG
  refine Eq.trans ?_ (Ij _ (hG.comp hR.measurable).int)
  conv_lhs=>rw[←hR.map_eq]
  exact integral_map hR.measurable.aemeasurable hG.1.aestronglyMeasurable
 have hg:=Bd.aq (μ:=μ) bu aw b9 aJ sE hB bd Ag
 have qx:=Bd.aq (μ:=μ) bu aw b9 aJ vG.le hB bd Ag
 have hy:=Bd.gY (μ:=μ) bu aw b9 aJ sE hB bd Ag
 have DZ:=(Ag.comp (GR (β:=(ι₀→ℝ)×(ι→ℝ)))).mul hg
 have hJ:∀ {G:Om Θ ι₀ ι→ℝ},Bd G→ qu (λ x=>∫ω,G (R (ω,x))∂(ao μ ι₀ ι)) (bt ι) :=
  λ hG=>(hG.comp hR.measurable).int.integral_prod_right
 have hk:∀x,∫ω,f (R (ω,x)).1*aq μ B φ je (R (ω,x)) f∂(ao μ ι₀ ι)≤
  1/2*(∫ω,aq μ B φ jd ω f^2∂(ao μ ι₀ ι))+
   1/2*∫ω,aq μ B φ je (R (ω,x)) f^2∂(ao μ ι₀ ι) :=by
  intro x
  have hT:Measurable λ y:(ι₀→ℝ)×(ι→ℝ)=>(y.1,λ e=>c*y.2 e+d*x e) :=by fun_prop
  have hH:=hy.comp hT
  have he:∀ω:Om Θ ι₀ ι,aq μ B φ je (R (ω,x)) f=
   gY μ B φ je f ((jn B φ jd ω).1,λ e=>c*(jn B φ jd ω).2 e+d*x e) :=by
   intro ω
   rw[m7 sE]
   refine congrArg _ (Prod.ext rfl (funext λ e=> ?_))
   simp only[jn,R,←Fq]
   ring
  simp only[he]
  have C6:=hH.comp (gp (r:=jd) (ι₀:=ι₀) bu aw)
  refine(zo bu aw b9 aJ vG.le hB bd Ag hH).trans_le ?_
  rw[←integral_const_mul,←integral_const_mul,←GW (qx.pow2.cmul _).int (C6.pow2.cmul _).int]
  refine Hb (qx.mul C6).int ((qx.pow2.cmul _).add (C6.pow2.cmul _)).int λ ω=> ?_
  nlinarith only[sq_nonneg (aq μ B φ jd ω f-gY μ B φ je f
   ((jn B φ jd ω).1,λ e=>c*(jn B φ jd ω).2 e+d*x e))]
 have h1:=dq (μ:=μ) bu aw b9 aJ sE hB bd hf hf uT uT
 have h2:=Hb (hJ DZ) ((GN _).add ((hJ hg.pow2).const_mul (1/2))) hk
 simp only[Pi.add_apply] at h2
 rw[GW (GN _) ((hJ hg.pow2).const_mul (1/2)),integral_const_mul,integral_const_mul,←hI DZ,
  ←hI hg.pow2,h1,integral_const,probReal_univ,one_smul] at h2
 simp only[←sq] at h2
 linarith only[h2]
def kD (ι:Type*) [Fintype ι] (cU ρ:ℝ) :ℝ:=
 cU/Gt (2*ρ)+(GI ι:ℝ)*(3*cU^2)
omit [MeasurableSpace Θ] [Fintype ι₀] in
lemma s6 (ω:Om Θ ι₀ ι) :0≤∑e, |ω.2.2 e| :=Hi λ _ _=>abs_nonneg _
omit [MeasurableSpace Θ] [Fintype ι₀] in
lemma xx {cU ρ s:ℝ} (aJ:0≤ cU) (uK:0 < ρ) (hs:ρ≤ s) (ω:Om Θ ι₀ ι) :
 0≤kD ι cU ρ*(1+∑e, |ω.2.2 e|)∧(cU/Gt (2*s))*(∑e, |ω.2.2 e|)+
  (GI ι:ℝ)*(3*cU^2)≤kD ι cU ρ*(1+∑e, |ω.2.2 e|) :=by
 have h0:=s6 ω
 have h1:cU/Gt (2*s)≤ cU/Gt (2*ρ) :=by gcongr
 have h2:0≤ cU/Gt (2*ρ) :=by positivity
 have h3:0≤(GI ι:ℝ)*(3*cU^2) :=by positivity
 unfold kD
 refine⟨by positivity,?_⟩
 nlinarith only[mul_le_mul_of_nonneg_right h1 h0,h2,mul_nonneg h3 h0]
omit [MeasurableSpace Θ] [Fintype ι₀] in
lemma fu {φ:Θ→ι→ℝ} {cU ρ s:ℝ} (aJ:0≤ cU) (bd:∀θ e, |φ θ e| ≤ cU) (uK:0 < ρ)
 (hs:ρ≤ s) (ω:Om Θ ι₀ ι) :
 0≤kD ι cU ρ*(1+∑e, |ω.2.2 e|)∧∀θ, |c5 φ s θ ω| ≤kD ι cU ρ*(1+∑e, |ω.2.2 e|) :=
 (xx aJ uK hs ω).imp_right λ h θ=>(i7 aJ (uK.trans_le hs) bd θ ω).trans h
omit [MeasurableSpace Θ] [Fintype ι₀] in
lemma tW {M:ℝ} (ω:Om Θ ι₀ ι) {x:ι→ℝ} (hx:∀e, |x e| ≤M) :
 |∑e,ω.2.2 e*x e| ≤M*∑e, |ω.2.2 e| :=by
 rw[Finset.mul_sum]
 refine(IB _ _).trans (G0 λ e _=> ?_)
 rw[abs_mul,mul_comm]
 exact mul_le_mul_of_nonneg_right (hx e) (abs_nonneg _)
section Deriv
variable {μ:El Θ} [dP μ]
 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ)
 {MB cU r:ℝ} (b9:0≤MB) (aJ:0≤ cU) (hr:0 < r)
 (hB:∀θ e, |B θ e| ≤MB) (bd:∀θ e, |φ θ e| ≤ cU)
omit [Fintype ι] [dP μ] in
include aw bd in
lemma qy (e:ι) :Bd λ θ=>φ θ e:=⟨vb aw Ih e,cU,λ θ=>bd θ e⟩
omit [Fintype ι₀] [dP μ] in
include aw in
lemma gM (r:ℝ) (ω:Om Θ ι₀ ι) :Measurable λ θ=>c5 φ r θ ω:=
 have h:=vb aw Ih
 Finset.measurable_sum _ λ e _=>(((h e).const_mul _).add (((h e).const_mul 2).mul_const _)).sub
  ((h e).pow_const 2)
omit [Fintype ι₀] [dP μ] in
include aw aJ hr bd in
lemma p5 (ω:Om Θ ι₀ ι) :Bd λ θ=>c5 φ r θ ω:=
 Bd.mk' (gM aw r ω) (fu aJ bd hr Hd ω).2
include bu aw b9 aJ hr hB bd
lemma rY (ω:Om Θ ι₀ ι) {g g' :ℝ→Θ→ℝ} (hg:∀s,Measurable (g s)) (yA:∀s,Measurable (g' s))
 {C:ℝ} (b:∀s,r/2≤ s→∀θ, |g s θ| ≤C∧ |g' s θ| ≤C)
 (dg:∀s,0 < s→∀θ,HasDerivAt (λ s=>g s θ) (g' s θ) s) :
 HasDerivAt (λ s=>fW μ B φ s ω) (∫θ,c5 φ r θ ω*Gs (jx B φ r θ ω)∂μ) r∧
 HasDerivAt (λ s=>aq μ B φ s ω (g s))
  (aq μ B φ r ω (λ θ=>g' r θ+g r θ*c5 φ r θ ω)-aq μ B φ r ω (g r)*cw μ B φ r ω) r:=by
 have h2:=Ir hr
 have k0:=(fu (s:=r/2) aJ bd h2 Hd ω).1
 have hb:∀s∈Metric.ball r (r/2),r/2≤ s∧s≤2*r:=λ s hs=>by
  rw[Real.ball_eq_Ioo] at hs
  constructor <;> linarith[hs.1,hs.2]
 refine A7 (g:=g) (g' :=g') (h:=λ s θ=>jx B φ s θ ω) (h' :=λ s θ=>c5 φ s θ ω) (ε:=r/2)
  (C:=1+ |C| + |kH MB cU (2*r) ω| +kD ι cU (r/2)*(1+∑e, |ω.2.2 e|)) h2
  (by linarith[abs_nonneg C,abs_nonneg (kH MB cU (2*r) ω)]) hg (λ s=>jw bu aw s ω) yA
  (λ s=>gM aw s ω) (λ s hs θ=> ?_)
  (λ s hs θ=>dg s (h2.trans_le (hb s hs).1) θ)
  (λ s hs θ=>jv B φ (h2.trans_le (hb s hs).1) θ ω)
 obtain⟨h3,h4⟩:=hb s hs
 obtain⟨b1,b2⟩:=b s h3 θ
 have h5:=(eV b9 aJ (h2.le.trans h3) hB bd θ ω).trans (rG aJ h4 ω)
 have h6:=(fu aJ bd h2 h3 ω).2 θ
 have h7:=le_abs_self C
 have h8:=le_abs_self (kH MB cU (2*r) ω)
 have h9:=abs_nonneg (kH MB cU (2*r) ω)
 have D7:=abs_nonneg C
 exact⟨by linarith only[b1,k0,h7,h9],by linarith only[h5,k0,h8,D7],by linarith only[b2,k0,h7,h9],
  by linarith only[h6,h9,D7]⟩
lemma gZ (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 HasDerivAt (λ s=>fW μ B φ s ω)
  (∫θ,c5 φ r θ ω*Gs (jx B φ r θ ω)∂μ) r:=
 (rY bu aw b9 aJ hr hB bd ω (g:=λ _ _=>0) (g' :=λ _ _=>0) (C:=0)
  (λ _=>GU) (λ _=>GU) (λ _ _ _=>by simp)
  λ s _ _=>Ja s 0).1
theorem iT (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 HasDerivAt (λ s=>kq μ B φ s ω) (cw μ B φ r ω) r:=
 (gZ bu aw b9 aJ hr hB bd ω).log (gL bu aw b9 aJ hr.le hB bd ω).ne'
lemma q9 (ω:Om Θ ι₀ ι) : |∑e,ω.2.2 e*aq μ B φ r ω (λ θ=>φ θ e)| ≤ cU*∑e, |ω.2.2 e| :=
 tW ω λ e=>cj bu aw b9 aJ hr.le hB bd ω (qy aw bd e).1 λ θ=>bd θ e
theorem g5 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 HasDerivAt (λ s=>cw μ B φ s ω) (fv μ B φ r ω) r:=by
 have h2:=Ir hr
 have hS:=s6 ω
 have m:Measurable λ θ=>∑e,ω.2.2 e*φ θ e:=
  Finset.measurable_sum _ λ e _=>(qy aw bd e).1.const_mul _
 have hs:∀θ, |∑e,ω.2.2 e*φ θ e| ≤ cU*∑e, |ω.2.2 e| :=λ θ=>tW ω (bd θ)
 have h1:=(rY (μ:=μ) bu aw b9 aJ hr hB bd ω (g:=λ s θ=>c5 φ s θ ω)
  (g' :=λ s θ=> -(1/(2*s*Gt (2*s)))*∑e,ω.2.2 e*φ θ e)
  (C:=kD ι cU (r/2)*(1+∑e, |ω.2.2 e|)+
   1/(2*(r/2)*Gt (2*(r/2)))*(cU*∑e, |ω.2.2 e|))
  (λ s=>gM aw s ω)
  (λ s=>m.const_mul _) (λ s h θ=> ?_) λ s h θ=>m4 φ h θ ω).2
 ·refine h1.congr_deriv ?_
  have d:=p5 aw aJ hr bd ω
  have a1:Bd λ θ=> -(1/(2*r*Gt (2*r)))*∑e,ω.2.2 e*φ θ e:=Bd.cmul ⟨m,_,hs⟩ _
  rw[ra bu aw b9 aJ hr.le hB bd ω a1.1 (d.mul d).1 a1.2.choose_spec (d.mul d).2.choose_spec,
   bJ,lr bu aw b9 aJ hr.le hB bd ω _ _ (λ e _=>((qy aw bd e).cmul _).1)
    (λ e _=>((qy aw bd e).cmul _).2)]
  simp only[bJ,fv,cw,sq]
  ring
 ·have DE:=h2.trans_le h
  obtain⟨k0,k1⟩:=fu aJ bd h2 h ω
  have k2:0≤1/(2*(r/2)*Gt (2*(r/2)))*(cU*∑e, |ω.2.2 e|) :=by positivity
  refine⟨(k1 θ).trans (by linarith only[k2]),Ix ?_ (by linarith only[k0] :
   1/(2*(r/2)*Gt (2*(r/2)))*(cU*∑e, |ω.2.2 e|)≤_)⟩
  rw[abs_mul,abs_neg,abs_of_pos (by positivity:0 < 1/(2*s*Gt (2*s)))]
  exact mul_le_mul (by gcongr) (hs θ) (abs_nonneg _) (by positivity)
lemma r3 (ω:Om Θ ι₀ ι) : |cw μ B φ r ω| ≤
 (cU/Gt (2*r))*(∑e, |ω.2.2 e|)+(GI ι:ℝ)*(3*cU^2) :=
 cj bu aw b9 aJ hr.le hB bd ω (p5 aw aJ hr bd ω).1 λ θ=>i7 aJ hr bd θ ω
lemma qS (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 |fv μ B φ r ω| ≤
  2*((cU/Gt (2*r))*(∑e, |ω.2.2 e|)+(GI ι:ℝ)*(3*cU^2))^2+
  (cU/(2*r*Gt (2*r)))*(∑e, |ω.2.2 e|) :=by
 have h1:=r3 (μ:=μ) bu aw b9 aJ hr hB bd ω
 have h2:=cj (μ:=μ) bu aw b9 aJ hr.le hB bd ω (p5 aw aJ hr bd ω).pow2.1
  λ θ=>(abs_pow _ 2).trans_le (Hr (abs_nonneg _) (i7 aJ hr bd θ ω) 2)
 have h3:=Hr (abs_nonneg _) h1 2
 have h4:=q9 (μ:=μ) bu aw b9 aJ hr hB bd ω
 have h5:0 < 1/(2*r*Gt (2*r)) :=by positivity
 have h6:=mul_le_mul_of_nonneg_left h4 h5.le
 rw[←abs_pow] at h3
 rw[←abs_of_pos h5,←abs_mul,abs_of_pos h5] at h6
 unfold fv
 refine(abs_sub _ _).trans ?_
 have h7:=abs_sub (aq μ B φ r ω λ θ=>c5 φ r θ ω^2) (cw μ B φ r ω^2)
 have h8:1/(2*r*Gt (2*r))*(cU*∑e, |ω.2.2 e|)=
  cU/(2*r*Gt (2*r))*∑e, |ω.2.2 e| :=by ring
 linarith only[h7,h2,h3,h6,h8]
theorem uV (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 -(cU/(2*r*Gt (2*r)))*(∑e, |ω.2.2 e|)≤fv μ B φ r ω:=by
 have h1:=kV (μ:=μ) bu aw b9 aJ hr.le hB bd ω (p5 aw aJ hr bd ω)
 have h5:0 < 1/(2*r*Gt (2*r)) :=by positivity
 have h6:=mul_le_mul_of_nonneg_left
  ((le_abs_self _).trans (q9 (μ:=μ) bu aw b9 aJ hr hB bd ω)) h5.le
 have h8:1/(2*r*Gt (2*r))*(cU*∑e, |ω.2.2 e|)=
  cU/(2*r*Gt (2*r))*∑e, |ω.2.2 e| :=by ring
 unfold fv cw
 linarith only[h1,h6,h8]
end Deriv
section Cont
variable {μ:El Θ} [dP μ]
 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ)
 {MB cU:ℝ} (b9:0≤MB) (aJ:0≤ cU)
 (hB:∀θ e, |B θ e| ≤MB) (bd:∀θ e, |φ θ e| ≤ cU)
lemma xU {au:ℝ} :∀ᶠ s in 𝓝[Set.Ici (0:ℝ)] au,0≤ s∧s≤au+1:=by
 filter_upwards [self_mem_nhdsWithin,Ji (Iic_mem_nhds (by linarith:au < au+1))]
  with s ve wH
 exact⟨ve,wH⟩
include bu aw b9 aJ hB bd
lemma wm {au:ℝ} {f:Θ→ℝ} (hf:Bd f) (ω:Om Θ ι₀ ι) :
 ContinuousWithinAt (λ s=>∫θ,f θ*Gs (jx B φ s θ ω)∂μ) (Set.Ici 0) au:=by
 obtain⟨hf,C,hC⟩:=hf
 refine IL
  (bound:=λ _=>C*Gs (kH MB cU (au+1) ω))
  (.of_forall λ s=>(hf.mul (jw bu aw s ω).exp).aestronglyMeasurable) ?_ (GN _)
  (GK _ λ θ=> ?_)
 ·filter_upwards [xU] with s ⟨h0,h1⟩
  refine GK _ λ θ=> ?_
  rw[Real.norm_eq_abs,abs_mul,I3]
  exact mul_le_mul (hC θ) (G1.2 ((le_abs_self _).trans
   ((eV b9 aJ h0 hB bd θ ω).trans (rG aJ h1 ω)))) (Real.exp_pos _).le
   ((abs_nonneg _).trans (hC θ))
 ·have h:Continuous λ s=>jx B φ s θ ω:=by
   unfold jx
   fun_prop
  exact(HA.mul (Jc.comp h)).continuousWithinAt
lemma y2 {au:ℝ} (ω:Om Θ ι₀ ι) :ContinuousWithinAt (λ s=>fW μ B φ s ω) (Set.Ici 0) au:=by
 have h:=wm (μ:=μ) (au:=au) bu aw b9 aJ hB bd (Bd.const 1) ω
 simp only[one_mul] at h
 exact h
theorem mw:ContinuousOn (gC μ B φ) (Set.Ici 0) :=by
 intro au bG
 refine IL (bound:=kH MB cU (au+1))
  (.of_forall λ s=>(bS bu aw s).aestronglyMeasurable) ?_ (vq μ _ _ _)
  (GK _ λ ω=>(y2 bu aw b9 aJ hB bd ω).log (gL bu aw b9 aJ bG hB bd ω).ne')
 filter_upwards [xU] with s ⟨h3,h4⟩
 exact GK _ λ ω=>(rV bu aw b9 aJ h3 hB bd ω).2.2.trans (rG aJ h4 ω)
end Cont
section IBP
variable [DecidableEq ι] {μ:El Θ} [dP μ]
 {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (bu:Measurable B) (aw:Measurable φ)
 {MB cU r:ℝ} (b9:0≤MB) (aJ:0≤ cU) (hr:0 < r)
 (hB:∀θ e, |B θ e| ≤MB) (bd:∀θ e, |φ θ e| ≤ cU)
omit [MeasurableSpace Θ] in
lemma uh (θ eY:Θ) (w:ι₀→ℝ) (z:ι→ℝ) (e:ι) (s t:ℝ) :
 jx B φ r θ (eY,w,Gv z e s)=
  jx B φ r θ (eY,w,Gv z e t)+Gt (2*r)*φ θ e*(s-t) :=by
 rw[←sub_eq_iff_eq_add']
 simp only[jx]
 rw[add_sub_add_left_eq_sub,←Finset.sum_sub_distrib,Finset.sum_eq_single e]
 ·simp only[Function.update_self]
  ring
 ·intro j _ hj
  simp only[Function.update_of_ne hj,sub_self]
 ·simp
include bu aw b9 aJ hr hB bd
lemma uo (eY:Θ) (w:ι₀→ℝ) (z:ι→ℝ) (e:ι) (t:ℝ) {f:Θ→ℝ} (hf:Bd f) :
 HasDerivAt (λ s=>aq μ B φ r (eY,w,Gv z e s) f)
  (Gt (2*r)*(aq μ B φ r (eY,w,Gv z e t) (λ θ=>f θ*φ θ e) -
   aq μ B φ r (eY,w,Gv z e t) f*
    aq μ B φ r (eY,w,Gv z e t) (λ θ=>φ θ e))) t:=by
 obtain⟨hf,C,hC⟩:=hf
 set K:=kH MB cU r (eY,w,Gv z e t)
 have h1:0≤Gt (2*r)*cU:=by positivity
 have h2:=le_abs_self C
 have h3:=le_abs_self K
 have h4:=abs_nonneg C
 have h5:=abs_nonneg K
 have h6:∀θ, |Gt (2*r)*φ θ e| ≤Gt (2*r)*cU:=λ θ=>by
  rw[abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (bd θ e) (Real.sqrt_nonneg _)
 refine(A7 (g:=λ _=>f) (g' :=λ _ _=>0) (ε:=1)
  (h:=λ s θ=>jx B φ r θ (eY,w,Gv z e s))
  (h' :=λ _ θ=>Gt (2*r)*φ θ e) (C:=1+ |C| + |K| +Gt (2*r)*cU) one_pos
  (by linarith only[h1,h4,h5]) (λ _=>hf) (λ s=>jw bu aw r _) (λ _=>GU)
  (λ _=>(qy aw bd e).1.const_mul _) (λ s hs θ=>⟨?_,?_,?_,?_⟩)
  (λ s _ θ=>Ja s _) (λ s _ θ=> ?_)).2.congr_deriv ?_
 ·linarith only[hC θ,h1,h2,h5]
 ·have h7: |s-t| ≤1:=by simpa[Real.dist_eq] using(Metric.mem_ball.1 hs).le
  have h8:=eV b9 aJ hr.le hB bd θ (eY,w,Gv z e t)
  change _≤K at h8
  rw[uh θ eY w z e s t]
  refine(abs_add_le _ _).trans ?_
  rw[abs_mul (Gt (2*r)*φ θ e)]
  linarith only[h8,h3,h4,mul_le_mul (h6 θ) h7 (abs_nonneg _) h1]
 ·rw[abs_zero]
  linarith only[h1,h4,h5]
 ·linarith only[h6 θ,h4,h5]
 ·refine HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall λ s=>uh θ eY w z e s t)
  simpa using(((Hx s).sub_const t).const_mul (Gt (2*r)*φ θ e)).const_add
   (jx B φ r θ (eY,w,Gv z e t))
 ·change aq μ B φ r (eY,w,Gv z e t) _-aq μ B φ r (eY,w,Gv z e t) _*
   aq μ B φ r (eY,w,Gv z e t) _= _
  have h9:(λ θ=>0+f θ*(Gt (2*r)*φ θ e))=
   λ θ=>Gt (2*r)*(f θ*φ θ e) :=by
   ext θ
   ring
  rw[h9,bJ,bJ]
  ring
lemma BJ {c f g:Θ→ℝ} (hc:Bd c) (hf:Bd f) (hg:Bd g) (e:ι) :
 ∫ω,c ω.1*(ω.2.2 e*(aq μ B φ r ω f*aq μ B φ r ω g))∂(ao μ ι₀ ι)=
  Gt (2*r)*∫ω,c ω.1*((aq μ B φ r ω (λ θ=>f θ*φ θ e) -
   aq μ B φ r ω f*aq μ B φ r ω (λ θ=>φ θ e))*aq μ B φ r ω g+
   aq μ B φ r ω f*(aq μ B φ r ω (λ θ=>g θ*φ θ e) -
   aq μ B φ r ω g*aq μ B φ r ω (λ θ=>φ θ e)))∂(ao μ ι₀ ι) :=by
 have b:=qy aw bd e
 have G:=λ {h:Θ→ℝ}=>Bd.aq (μ:=μ) (f:=h) bu aw b9 aJ hr.le hB bd
 have hF:=(G hf).mul (G hg)
 have yS:=((((G (hf.mul b)).sub ((G hf).mul (G b))).mul (G hg)).add
  ((G hf).mul ((G (hg.mul b)).sub ((G hg).mul (G b)))))
 have xN:=hc.comp (GR (β:=(ι₀→ℝ)×(ι→ℝ)))
 have mW:=G4 μ (bt ι₀) (bt ι)
 have hJ:∀ {H:Om Θ ι₀ ι→ℝ},qu H (ao μ ι₀ ι)→∫ω,H ω∂(ao μ ι₀ ι)=
  ∫q,∫z,H (q.1,q.2,z)∂(bt ι)∂(μ.prod (bt ι₀)) :=λ {H} h=>
  (mW.integral_comp' H).symm.trans (G9 _ (mW.integrable_comp_of_integrable h))
 have hz:=hF.zint (μ:=μ) e
 have Ek:qu (λ ω:Om Θ ι₀ ι=>c ω.1*(ω.2.2 e*(aq μ B φ r ω f*aq μ B φ r ω g)))
  (ao μ ι₀ ι) :=
  ((xN.mul hF).zint (μ:=μ) e).congr (GK _ λ ω=>mul_left_comm _ _ _)
 rw[hJ Ek,hJ (xN.mul yS).int,←integral_const_mul]
 refine GQ ?_
 filter_upwards [(mW.integrable_comp_of_integrable hz).prod_right_ae] with q hq
 have m:Measurable λ z:ι→ℝ=>((q.1,q.2,z) :Om Θ ι₀ ι) :=
  GU.prodMk (GU.prodMk Ih)
 have key:=oR e (F:=λ z=>aq μ B φ r (q.1,q.2,z) f*aq μ B φ r (q.1,q.2,z) g)
  (λ z t=>((uo (μ:=μ) bu aw b9 aJ hr hB bd q.1 q.2 z e t hf).mul
   (uo bu aw b9 aJ hr hB bd q.1 q.2 z e t hg)).congr_deriv (by ring))
  (hF.comp m).int hq ((yS.comp m).cmul (Gt (2*r))).int
 rw[integral_const_mul] at key
 rw[integral_const_mul,integral_const_mul,key]
 ring
lemma xY {c g₁ g₂:Θ→ℝ} (hc:Bd c) (af:Bd g₁) (ag:Bd g₂) :
 ∫ω,c ω.1*(aq μ B φ r ω g₁*aq μ B φ r ω (λ θ=>g₂ θ*c5 φ r θ ω))∂(ao μ ι₀ ι)=
  ∑e,∫ω,c ω.1*(aq μ B φ r ω (λ θ=>g₁ θ*φ θ e)*aq μ B φ r ω (λ θ=>g₂ θ*φ θ e) -
   2*aq μ B φ r ω g₁*aq μ B φ r ω (λ θ=>φ θ e)*aq μ B φ r ω (λ θ=>g₂ θ*φ θ e)+
   2*φ ω.1 e*aq μ B φ r ω g₁*aq μ B φ r ω (λ θ=>g₂ θ*φ θ e))∂(ao μ ι₀ ι) :=by
 have G:=λ {h:Θ→ℝ}=>Bd.aq (μ:=μ) (f:=h) bu aw b9 aJ hr.le hB bd
 have b:=qy aw bd
 have hs:0 < Gt (2*r) :=by positivity
 have c' :∀ {h:Θ→ℝ},Bd h→Bd λ ω:Om Θ ι₀ ι=>h ω.1:=λ h=>h.comp GR
 have hX:∀ω:Om Θ ι₀ ι,aq μ B φ r ω (λ θ=>g₂ θ*c5 φ r θ ω)=
  ∑e,((ω.2.2 e/Gt (2*r)+2*φ ω.1 e)*aq μ B φ r ω (λ θ=>g₂ θ*φ θ e) -
   aq μ B φ r ω (λ θ=>g₂ θ*φ θ e*φ θ e)) :=by
  intro ω
  have h3:(λ θ=>g₂ θ*c5 φ r θ ω)=λ θ=>∑e,((ω.2.2 e/Gt (2*r)+2*φ ω.1 e)*
   (g₂ θ*φ θ e)-g₂ θ*φ θ e*φ θ e) :=by
   ext θ
   rw[c5,Finset.mul_sum]
   exact GJ rfl λ e _=>by ring
  have h4:=λ e=>(ag.mul (b e)).cmul (ω.2.2 e/Gt (2*r)+2*φ ω.1 e)
  have h5:=λ e=>(ag.mul (b e)).mul (b e)
  rw[h3,lr bu aw b9 aJ hr.le hB bd ω _ _ (λ e _=>((h4 e).sub (h5 e)).1)
   λ e _=>((h4 e).sub (h5 e)).2]
  refine GJ rfl λ e _=> ?_
  rw[lu bu aw b9 aJ hr.le hB bd ω (h4 e).1 (h5 e).1 (h4 e).2.choose_spec (h5 e).2.choose_spec,
   bJ]
 have i1:∀e,qu (λ ω:Om Θ ι₀ ι=>(Gt (2*r))⁻¹*(c ω.1*(ω.2.2 e*
  (aq μ B φ r ω g₁*aq μ B φ r ω (λ θ=>g₂ θ*φ θ e))))) (ao μ ι₀ ι) :=λ e=>
  ((((c' hc).mul ((G af).mul (G (ag.mul (b e))))).zint (μ:=μ) e).congr
   (GK _ λ ω=>mul_left_comm _ _ _)).const_mul _
 have i2:=λ e=>((c' hc).mul (((((c' (b e)).cmul 2).mul (G af)).mul (G (ag.mul (b e)))).sub
  ((G af).mul (G ((ag.mul (b e)).mul (b e)))))).int (ν:=ao μ ι₀ ι)
 simp_rw [hX]
 refine Eq.trans (GQ (GK _ λ ω=> ?_)) ((integral_finsetSum Gy
  λ e _=>(i1 e).add (i2 e)).trans (GJ rfl λ e _=> ?_))
 ·simp only[Finset.mul_sum,Pi.add_apply]
  refine GJ rfl λ e _=> ?_
  ring
 ·have h6:=BJ (μ:=μ) bu aw b9 aJ hr hB bd hc af (ag.mul (b e)) e
  have i3:=((c' hc).mul ((((G (af.mul (b e))).sub ((G af).mul (G (b e)))).mul (G (ag.mul (b e)))).add
   ((G af).mul ((G ((ag.mul (b e)).mul (b e))).sub ((G (ag.mul (b e))).mul (G (b e))))))).int (ν:=ao μ ι₀ ι)
  refine Eq.trans ((GW (i1 e) (i2 e)).trans (congrArg (· +_) ?_))
   ((GW i3 (i2 e)).symm.trans (GQ (GK _ λ ω=> ?_)))
  ·rw[integral_const_mul,h6,inv_mul_cancel_left₀ hs.ne']
  ·ring
lemma ft:∫ω,cw μ B φ r ω∂(ao μ ι₀ ι)=bH μ B φ r:=by
 have h:=xY (μ:=μ) bu aw b9 aJ hr hB bd (Bd.const 1) (Bd.const 1) (Bd.const 1)
 simp only[one_mul,f7 bu aw b9 aJ hr.le hB bd,mul_one] at h
 refine h.trans (GJ rfl λ e _=> ?_)
 have b:=qy aw bd e
 have G:=Bd.aq (μ:=μ) bu aw b9 aJ hr.le hB bd b
 have n:=dq (μ:=μ) bu aw b9 aJ hr.le hB bd b.1 b.1 b.2.choose_spec b.2.choose_spec
 have i:=((b.comp (GR (β:=(ι₀→ℝ)×(ι→ℝ)))).mul G).int (ν:=ao μ ι₀ ι)
 have h1:=G7 (i.const_mul 2) (G.mul G).int
 rw[integral_const_mul,n] at h1
 refine Eq.trans (GQ (GK _ λ ω=> ?_)) (h1.trans ?_)
 ·ring
 ·simp only[sq]
  ring
lemma lx {s:ℝ} (hs:s∈Metric.ball r (r/2)) :r/2≤ s∧0 < s:=by
 rw[Real.ball_eq_Ioo] at hs
 constructor <;> linarith[hs.1,hs.2]
theorem g4:HasDerivAt (gC μ B φ) (bH μ B φ r) r:=
 (yY (C:=kD ι cU (r/2)) 1 (Ir hr) (bS bu aw)
  (eI bu aw b9 aJ hr.le hB bd) (bL bu aw) (λ s hs ω=>by
   obtain⟨h1,h2⟩:=lx bu aw b9 aJ hr hB bd hs
   rw[pow_one]
   exact cj bu aw b9 aJ h2.le hB bd ω (p5 aw aJ h2 bd ω).1
    (fu aJ bd (Ir hr) h1 ω).2)
  λ s hs ω=>iT bu aw b9 aJ (lx bu aw b9 aJ hr hB bd hs).2 hB bd ω).congr_deriv
  (ft bu aw b9 aJ hr hB bd)
omit [DecidableEq ι] in
lemma sP (ω:Om Θ ι₀ ι) : |cw μ B φ r ω| ≤kD ι cU r*(1+∑e, |ω.2.2 e|) :=
 cj bu aw b9 aJ hr.le hB bd ω (gM aw r ω) (fu aJ bd hr Hd ω).2
omit [DecidableEq ι] in
lemma lF:qu (λ ω=>cw μ B φ r ω^2) (ao μ ι₀ ι) :=
 vu (C:=kD ι cU r^2) ((bL bu aw r).pow_const 2) 2 λ ω=>by
  rw[abs_pow,←mul_pow]
  exact Hr (abs_nonneg _) (sP bu aw b9 aJ hr hB bd ω) 2
omit [DecidableEq ι] in
lemma jy {c:Om Θ ι₀ ι→ℝ} (hc:Bd c) :
 qu (λ ω=>c ω*cw μ B φ r ω) (ao μ ι₀ ι) :=by
 obtain⟨hc,C,hC⟩:=hc
 refine vu (C:=C*kD ι cU r) (hc.mul (bL bu aw r)) 1 λ ω=> ?_
 rw[abs_mul,pow_one,mul_assoc]
 exact mul_le_mul (hC ω) (sP bu aw b9 aJ hr hB bd ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
theorem gB:HasDerivAt (bH μ B φ) (iZ μ B φ r) r:=by
 have h2:=Ir hr
 have hi:qu (cw μ B φ r) (ao μ ι₀ ι) :=by
  simpa only[one_mul] using jy (μ:=μ) bu aw b9 aJ hr hB bd (Bd.const 1)
 refine(yY (F:=cw μ B φ) (C:=2*kD ι cU (r/2)^2+cU/(2*(r/2)*Gt (2*(r/2)))) 2 h2
  (bL bu aw) hi (iW bu aw) (λ s hs ω=> ?_)
  λ s hs ω=>g5 bu aw b9 aJ (lx bu aw b9 aJ hr hB bd hs).2 hB bd
   ω).congr_of_eventuallyEq ?_
 ·obtain⟨h3,h4⟩:=lx bu aw b9 aJ hr hB bd hs
  obtain⟨k0,k1⟩:=xx aJ h2 h3 ω
  have hS:=s6 ω
  refine(qS bu aw b9 aJ h4 hB bd ω).trans ?_
  have h5:=Hr (by positivity) k1 2
  have h6:cU/(2*s*Gt (2*s))≤ cU/(2*(r/2)*Gt (2*(r/2))) :=by gcongr
  have h7:=mul_le_mul h6 (by nlinarith only[hS] :∑e, |ω.2.2 e| ≤(1+∑e, |ω.2.2 e|)^2) hS (by positivity)
  rw[mul_pow] at h5
  linarith only[h5,h7]
 ·filter_upwards [Ioi_mem_nhds hr] with s hs
  exact(ft bu aw b9 aJ hs hB bd).symm
lemma tQ:iZ μ B φ r=∑e,(∫ω,φ ω.1 e*aq μ B φ r ω (λ θ=>φ θ e*c5 φ r θ ω)
 ∂(ao μ ι₀ ι)-∫ω,φ ω.1 e*(aq μ B φ r ω (λ θ=>φ θ e)*cw μ B φ r ω)
 ∂(ao μ ι₀ ι)) :=by
 have h2:=Ir hr
 refine(gB bu aw b9 aJ hr hB bd).unique (HM λ e _=> ?_)
 have b:=qy aw bd e
 have b' :=b.comp (GR (β:=(ι₀→ℝ)×(ι→ℝ)))
 have hm:∀s,Measurable λ ω:Om Θ ι₀ ι=>aq μ B φ s ω (λ θ=>φ θ e*c5 φ s θ ω) :=λ s=>
  bK bu aw s (F:=λ θ ω=>φ θ e*c5 φ s θ ω)
   ((b.1.comp GR).mul (eM aw s))
 have hb:∀s,r/2≤ s→∀ω:Om Θ ι₀ ι, |aq μ B φ s ω (λ θ=>φ θ e*c5 φ s θ ω)| ≤
  cU*(kD ι cU (r/2)*(1+∑e, |ω.2.2 e|)) :=λ s hs ω=>
  cj bu aw b9 aJ (h2.le.trans hs) hB bd ω (b.1.mul (gM aw s ω)) λ θ=>by
   change |φ θ e*c5 φ s θ ω| ≤_
   rw[abs_mul]
   exact mul_le_mul (bd θ e) ((fu aJ bd h2 hs ω).2 θ) (abs_nonneg _) aJ
 have hd:=yY (μ:=μ) (t:=r) (F:=λ s ω=>φ ω.1 e*aq μ B φ s ω (λ θ=>φ θ e))
  (F' :=λ s ω=>φ ω.1 e*(aq μ B φ s ω (λ θ=>φ θ e*c5 φ s θ ω) -
   aq μ B φ s ω (λ θ=>φ θ e)*cw μ B φ s ω)) (C:=cU*(2*cU*kD ι cU (r/2))) 1 h2
  (λ s=>b'.1.mul (bx bu aw s b.1))
  (b'.mul (Bd.aq (μ:=μ) bu aw b9 aJ hr.le hB bd b)).int
  (λ s=>b'.1.mul ((hm s).sub ((bx bu aw s b.1).mul (bL bu aw s))))
  (λ s hs ω=> ?_) (λ s hs ω=> ?_)
 ·have i1:qu (λ ω:Om Θ ι₀ ι=>φ ω.1 e*aq μ B φ r ω (λ θ=>φ θ e*c5 φ r θ ω))
   (ao μ ι₀ ι) :=vu (C:=cU*(cU*kD ι cU (r/2))) (b'.1.mul (hm r)) 1 λ ω=>by
   rw[abs_mul,pow_one,mul_assoc,mul_assoc]
   exact mul_le_mul (bd _ e) (hb r (by linarith) ω) (abs_nonneg _) aJ
  have i2:=jy (μ:=μ) bu aw b9 aJ hr hB bd (b'.mul (Bd.aq (μ:=μ) bu aw b9 aJ hr.le hB bd b))
  simp only[mul_assoc] at i2
  rw[←G7 i1 i2]
  simp only[←mul_sub]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  have:=dq (μ:=μ) bu aw b9 aJ (le_of_lt hs) hB bd b.1 b.1 (λ θ=>bd θ e) (λ θ=>bd θ e)
  simp only[sq]
  exact this.symm
 ·obtain⟨h3,h4⟩:=lx bu aw b9 aJ hr hB bd hs
  have h5:=hb s h3 ω
  have h6:=mul_le_mul (cj (μ:=μ) bu aw b9 aJ h4.le hB bd ω b.1 λ θ=>bd θ e)
   (cj (μ:=μ) bu aw b9 aJ h4.le hB bd ω (gM aw s ω) (fu aJ bd h2 h3 ω).2)
   (abs_nonneg _) aJ
  rw[←abs_mul] at h6
  rw[abs_mul,pow_one,mul_assoc]
  refine mul_le_mul (bd _ e) ((abs_sub _ _).trans ((HP h5 h6).trans (HU ?_))) (abs_nonneg _) aJ
  ring
 ·obtain⟨h3,h4⟩:=lx bu aw b9 aJ hr hB bd hs
  have h:=(rY (μ:=μ) bu aw b9 aJ h4 hB bd ω (g:=λ _ θ=>φ θ e) (g' :=λ _ _=>0) (C:=cU)
   (λ _=>b.1) (λ _=>GU) (λ _ _ θ=>⟨bd θ e,by simpa using aJ⟩)
   λ s _ _=>Ja s _).2
  simp only[zero_add] at h
  exact h.const_mul (φ ω.1 e)
theorem mP:
 (∫ω,(∑e:ι,∑f:ι,aq μ B φ r ω (λ θ=>φ θ e*φ θ f)^2)∂(ao μ ι₀ ι)) -
  bH μ B φ r^2≤
 iZ μ B φ r+∫ω,(cw μ B φ r ω-bH μ B φ r)^2∂(ao μ ι₀ ι) :=by
 have b:=qy aw bd
 have G:=λ {h:Θ→ℝ}=>Bd.aq (μ:=μ) (f:=h) bu aw b9 aJ hr.le hB bd
 have c' :∀ {h:Θ→ℝ},Bd h→Bd λ ω:Om Θ ι₀ ι=>h ω.1:=λ h=>h.comp GR
 have g1:=f7 (μ:=μ) bu aw b9 aJ hr.le hB bd
 have N:=λ {f g₁ g₂ g₃:Θ→ℝ}=>xv (μ:=μ) (f:=f) (g₁:=g₁) (g₂:=g₂) (g₃:=g₃)
  bu aw b9 aJ hr.le hB bd
 have o:=Bd.const (α:=Θ) 1
 let s:ι→ι→Om Θ ι₀ ι→ℝ:=λ e f ω=>aq μ B φ r ω (λ θ=>φ θ e*φ θ f)^2
 let p:ι→ι→Om Θ ι₀ ι→ℝ:=λ e f ω=>aq μ B φ r ω (λ θ=>φ θ e*φ θ f)*
  (aq μ B φ r ω (λ θ=>φ θ e)*aq μ B φ r ω (λ θ=>φ θ f))
 let q:ι→ι→Om Θ ι₀ ι→ℝ:=λ e f ω=>aq μ B φ r ω (λ θ=>φ θ e)^2*
  aq μ B φ r ω (λ θ=>φ θ f)^2
 have hs:∀e f,Bd (s e f) :=λ e f=>(G ((b e).mul (b f))).pow2
 have hp:∀e f,Bd (p e f) :=λ e f=>(G ((b e).mul (b f))).mul ((G (b e)).mul (G (b f)))
 have hq:∀e f,Bd (q e f) :=λ e f=>(G (b e)).pow2.mul (G (b f)).pow2
 have n1:∀e f,∫ω,φ ω.1 e*φ ω.1 f*aq μ B φ r ω (λ θ=>φ θ e*φ θ f)∂(ao μ ι₀ ι)=
  ∫ω,s e f ω∂(ao μ ι₀ ι) :=λ e f=>by
  simpa only[g1,mul_one,←sq] using N ((b e).mul (b f)) ((b e).mul (b f)) o o
 have n2:∀e f,∫ω,φ ω.1 e*φ ω.1 f*(aq μ B φ r ω (λ θ=>φ θ e)*aq μ B φ r ω (λ θ=>φ θ f))
  ∂(ao μ ι₀ ι)=∫ω,p e f ω∂(ao μ ι₀ ι) :=λ e f=>by
  simpa only[g1,mul_one] using N ((b e).mul (b f)) (b e) (b f) o
 have n3:∀e f,∫ω,φ ω.1 e*(aq μ B φ r ω (λ θ=>φ θ e*φ θ f)*aq μ B φ r ω (λ θ=>φ θ f))
  ∂(ao μ ι₀ ι)=∫ω,p e f ω∂(ao μ ι₀ ι) :=λ e f=>by
  have:=N (b e) ((b e).mul (b f)) (b f) o
  simp only[g1,mul_one] at this
  exact this.trans (GQ (GK _ λ ω=>mul_left_comm _ _ _))
 have n4:∀e f,∫ω,φ ω.1 e*(aq μ B φ r ω (λ θ=>φ θ e)*aq μ B φ r ω (λ θ=>φ θ f)*
  aq μ B φ r ω (λ θ=>φ θ f))∂(ao μ ι₀ ι)=∫ω,q e f ω∂(ao μ ι₀ ι) :=λ e f=>
  (N (b e) (b e) (b f) (b f)).trans (GQ (GK _ λ ω=>by simp only[q];ring))
 have j1:=λ e f=>(((c' (b e)).mul (c' (b f))).mul (G ((b e).mul (b f)))).int (ν:=ao μ ι₀ ι)
 have j2:=λ e f=>(((c' (b e)).mul (c' (b f))).mul ((G (b e)).mul (G (b f)))).int (ν:=ao μ ι₀ ι)
 have j3:=λ e f=>((c' (b e)).mul ((G ((b e).mul (b f))).mul (G (b f)))).int (ν:=ao μ ι₀ ι)
 have j4:=λ e f=>((c' (b e)).mul (((G (b e)).mul (G (b f))).mul (G (b f)))).int (ν:=ao μ ι₀ ι)
 have A:∀e,∫ω,φ ω.1 e*aq μ B φ r ω (λ θ=>φ θ e*c5 φ r θ ω)∂(ao μ ι₀ ι)=
  ∑f,(2*∫ω,s e f ω∂(ao μ ι₀ ι)-∫ω,p e f ω∂(ao μ ι₀ ι)) :=λ e=>by
  have h:=xY (μ:=μ) bu aw b9 aJ hr hB bd (b e) o (b e)
  simp only[g1,one_mul,mul_one] at h
  refine h.trans (GJ rfl λ f _=> ?_)
  rw[←n1,←n3,←integral_const_mul,←G7 ((j1 e f).const_mul 2) (j3 e f)]
  refine GQ (GK _ λ ω=> ?_)
  ring
 have E:∀e,∫ω,φ ω.1 e*(aq μ B φ r ω (λ θ=>φ θ e)*cw μ B φ r ω)∂(ao μ ι₀ ι)=
  ∑f,(3*∫ω,p e f ω∂(ao μ ι₀ ι)-2*∫ω,q e f ω∂(ao μ ι₀ ι)) :=λ e=>by
  have h:=xY (μ:=μ) bu aw b9 aJ hr hB bd (b e) (b e) o
  simp only[one_mul] at h
  refine h.trans (GJ rfl λ f _=> ?_)
  have h1:3*∫ω,p e f ω∂(ao μ ι₀ ι)=∫ω,p e f ω∂(ao μ ι₀ ι)+2*∫ω,p e f ω∂(ao μ ι₀ ι) :=by
   ring
  rw[h1]
  nth_rw 1 [←n3]
  rw[←n2,←n4,←integral_const_mul,←integral_const_mul,
   ←GW (j3 e f) ((j2 e f).const_mul 2)]
  refine Eq.trans (GQ (GK _ λ ω=> ?_))
   (G7 ((j3 e f).add ((j2 e f).const_mul 2)) ((j4 e f).const_mul 2))
  simp only[Pi.add_apply]
  ring
 let Q:Om Θ ι₀ ι→ℝ:=λ ω=>∑e,φ ω.1 e*aq μ B φ r ω (λ θ=>φ θ e)
 have hQ:Bd Q:=Bd.sum _ λ e _=>(c' (b e)).mul (G (b e))
 have FH:∫ω,Q ω*cw μ B φ r ω∂(ao μ ι₀ ι)=
  ∑e,∑f,(3*∫ω,p e f ω∂(ao μ ι₀ ι)-2*∫ω,q e f ω∂(ao μ ι₀ ι)) :=by
  simp only[←E,Q,Finset.sum_mul]
  rw[integral_finsetSum _ λ e _=>jy bu aw b9 aJ hr hB bd ((c' (b e)).mul (G (b e)))]
  simp only[mul_assoc]
 have FJ:∫ω,Q ω^2∂(ao μ ι₀ ι)=∑e,∑f,∫ω,p e f ω∂(ao μ ι₀ ι) :=by
  simp only[←n2,sq,Q,Finset.sum_mul_sum]
  have h:=λ e f=>(((c' (b e)).mul (G (b e))).mul ((c' (b f)).mul (G (b f)))).int (ν:=ao μ ι₀ ι)
  rw[integral_finsetSum _ λ e _=>Hh _ λ f _=>h e f]
  refine GJ rfl λ e _=> ?_
  rw[integral_finsetSum _ λ f _=>h e f]
  exact GJ rfl λ f _=>GQ (GK _ λ ω=>mul_mul_mul_comm _ _ _ _)
 have hV:2*∫ω,Q ω*cw μ B φ r ω∂(ao μ ι₀ ι)-bH μ B φ r^2 -
  ∫ω,Q ω^2∂(ao μ ι₀ ι)≤∫ω,(cw μ B φ r ω-bH μ B φ r)^2∂(ao μ ι₀ ι) :=by
  set D:=bH μ B φ r
  have k1:=jy (μ:=μ) bu aw b9 aJ hr hB bd (hQ.cmul 2)
  have k2:=jy (μ:=μ) bu aw b9 aJ hr hB bd (Bd.const (2*D))
  have k3:=(hQ.pow2.sub (Bd.const (D^2))).int (ν:=ao μ ι₀ ι)
  have k4:=lF (μ:=μ) bu aw b9 aJ hr hB bd
  have h:=Hb (((k1.sub k2).sub k3)) ((k4.sub k2).add (GN (D^2))) λ ω=>by
   simp only[Pi.sub_apply,Pi.add_apply]
   nlinarith only[sq_nonneg (cw μ B φ r ω-Q ω)]
  have h1:∫ω,(cw μ B φ r ω-D)^2∂(ao μ ι₀ ι)=
   ∫ω,(cw μ B φ r ω^2-2*D*cw μ B φ r ω+D^2)∂(ao μ ι₀ ι) :=by
   refine GQ (GK _ λ ω=> ?_)
   ring
  rw[h1]
  refine Ix (HU ?_) h
  have h2:=G7 (k1.sub k2) k3
  have h3:=G7 k1 k2
  have h4:=G7 (hQ.pow2.int (ν:=ao μ ι₀ ι)) (GN (D^2))
  simp only[Pi.sub_apply,mul_assoc,integral_const_mul,integral_const,probReal_univ,one_smul,
   ft bu aw b9 aJ hr hB bd] at h2 h3 h4 ⊢
  rw[h2,h3,h4]
  ring
 have hP:0≤∑e,∑f,(∫ω,s e f ω∂(ao μ ι₀ ι)+∫ω,p e f ω∂(ao μ ι₀ ι) -
  2*∫ω,q e f ω∂(ao μ ι₀ ι)) :=by
  have h:∀e f,∫ω,s e f ω∂(ao μ ι₀ ι)+∫ω,p e f ω∂(ao μ ι₀ ι) -
   2*∫ω,q e f ω∂(ao μ ι₀ ι)=∫ω,(s e f ω+p e f ω-2*q e f ω)∂(ao μ ι₀ ι) :=λ e f=>by
   rw[←integral_const_mul,←GW (hs e f).int (hp e f).int]
   exact(G7 ((hs e f).int.add (hp e f).int) ((hq e f).cmul 2).int).symm
  have h' :=λ e f=>(((hs e f).add (hp e f)).sub ((hq e f).cmul 2))
  simp only[h]
  simp_rw [←integral_finsetSum _ λ f _=>(h' _ f).int (ν:=ao μ ι₀ ι)]
  rw[←integral_finsetSum _ λ e _=>(Bd.sum _ λ f _=>h' e f).int]
  refine Hq λ ω=> ?_
  have u:=Bd.sum Gy λ e _=>(b e).cmul (aq μ B φ r ω (λ θ=>φ θ e))
  have h1:=kV (μ:=μ) bu aw b9 aJ hr.le hB bd ω u
  have h2:∀θ,(∑e,aq μ B φ r ω (λ θ=>φ θ e)*φ θ e)^2=∑e,∑f,
   (aq μ B φ r ω (λ θ=>φ θ e)*aq μ B φ r ω (λ θ=>φ θ f))*(φ θ e*φ θ f) :=λ θ=>by
   rw[sq,Finset.sum_mul_sum]
   exact GJ rfl λ e _=>GJ rfl λ f _=>mul_mul_mul_comm _ _ _ _
  have h3:=λ e f=>((b e).mul (b f)).cmul
   (aq μ B φ r ω (λ θ=>φ θ e)*aq μ B φ r ω (λ θ=>φ θ f))
  have S:=lr (μ:=μ) (κ:=ι) bu aw b9 aJ hr.le hB bd ω Gy
  simp only[h2] at h1
  rw[S _ (λ e _=>((b e).cmul _).1) (λ e _=>((b e).cmul _).2),
   S _ (λ e _=>(Bd.sum _ λ f _=>h3 e f).1) (λ e _=>(Bd.sum _ λ f _=>h3 e f).2)] at h1
  simp only[S _ (λ f _=>(h3 _ f).1) (λ f _=>(h3 _ f).2),bJ] at h1
  rw[sq,Finset.sum_mul_sum] at h1
  have h4:0≤∑e,∑f,(aq μ B φ r ω (λ θ=>φ θ e*φ θ f) -
   aq μ B φ r ω (λ θ=>φ θ e)*aq μ B φ r ω (λ θ=>φ θ f))^2:=
   Hi λ _ _=>Hi λ _ _=>sq_nonneg _
  rw[←HY] at h1
  refine(add_nonneg h4 (mul_nonneg (by norm_num:(0:ℝ)≤3) h1)).trans (HU ?_)
  simp only[←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib,s,p,q]
  refine GJ rfl λ e _=>GJ rfl λ f _=> ?_
  ring
 have hS:∫ω,(∑e:ι,∑f:ι,aq μ B φ r ω (λ θ=>φ θ e*φ θ f)^2)∂(ao μ ι₀ ι)=
  ∑e,∑f,∫ω,s e f ω∂(ao μ ι₀ ι) :=by
  rw[integral_finsetSum _ λ e _=>(Bd.sum _ λ f _=>hs e f).int]
  exact GJ rfl λ e _=>integral_finsetSum _ λ f _=>(hs e f).int
 rw[hS,tQ bu aw b9 aJ hr hB bd]
 rw[FH,FJ] at hV
 simp only[A,E]
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hV hP ⊢
 linarith only[hV,hP]
end IBP
end AbstractChannel
end OMA.FreeEnergyHJ.Channel
namespace OMA.FreeEnergyHJ.Rect
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_1802_07309
open OMA.FreeEnergyHJ OMA.FreeEnergyHJ.Channel
open scoped ENNReal NNReal BigOperators
section ClampAndPi
lemma bA {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
 {μ:El α} {ν:El β} {f:α→β} (mW:qv f μ ν)
 {g:β→ℝ} (hg:Measurable g) :
 ∫x,g (f x)∂μ=∫y,g y∂ν:=by
 rw[←integral_map mW.measurable.aemeasurable (mW.map_eq ▸ hg.aestronglyMeasurable),mW.map_eq]
def cl (K x:ℝ) :ℝ:=max (-K) (min K x)
lemma e8 {K:ℝ} (hK:0≤K) (x:ℝ) : |cl K x| ≤K:=by
 unfold cl
 rw[abs_le]
 exact⟨Hk _ _,Iv (by linarith) (min_le_left _ _)⟩
lemma mx {K x:ℝ} (hx: |x| ≤K) :cl K x=x:=by
 unfold cl
 rw[min_eq_right (abs_le.mp hx).2,Jh (abs_le.mp hx).1]
lemma fP (K:ℝ) :Measurable (cl K) :=by
 unfold cl
 exact GU.max (GU.min Ih)
lemma sV {P:El ℝ} [dP P] {K:ℝ}
 (hK:∀ᵐ x∂P, |x| ≤K) (n:ℕ) :
 ∀ᵐ u∂(GG λ _:Fin n=>P),∀i:Fin n,cl K (u i)=u i:=by
 rw[ae_all_iff]
 intro i
 have mW:qv (λ u:Fin n→ℝ=>u i) (GG λ _:Fin n=>P) P:=
  MeasureTheory.measurePreserving_eval (λ _:Fin n=>P) i
 filter_upwards [mW.quasiMeasurePreserving.ae hK] with u hu
 exact mx hu
lemma vn {f f' :ℝ→ℝ} {a b C:ℝ} (ha:0≤a) (kr:a≤b) (hc:ContinuousOn f (Set.Ici 0))
 (hd:∀r > 0,HasDerivAt f (f' r) r) (hC:∀r > 0,r∈Set.Ioo a b→f' r≤C) :
 f b-f a≤C*(b-a) :=
 (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (hc.mono λ _ h=>ha.trans h.1)
  (λ x hx=>by
   rw[IJ] at hx
   exact(hd x (ha.trans_lt hx.1)).differentiableAt.differentiableWithinAt)
  (λ x hx=>by
   rw[IJ] at hx
   rw[(hd x (ha.trans_lt hx.1)).deriv]
   exact hC x (ha.trans_lt hx.1) hx) a ⟨Hd,kr⟩ b ⟨kr,Hd⟩ kr
lemma xX {f f' :ℝ→ℝ} {a b C:ℝ} (ha:0≤a) (kr:a≤b) (hc:ContinuousOn f (Set.Ici 0))
 (hd:∀r > 0,HasDerivAt f (f' r) r) (hC:∀r > 0,r∈Set.Ioo a b→C≤f' r) :
 C*(b-a)≤f b-f a:=by
 have:=vn ha kr hc.neg (λ r hr=>(hd r hr).neg) (C:= -C) λ r hr h=>neg_le_neg (hC r hr h)
 simp only[Pi.neg_apply] at this
 linarith
lemma eJ {f f' :ℝ→ℝ} {L:ℝ} (hL:0≤L)
 (hc:ContinuousOn f (Set.Ici 0))
 (hd:∀r > 0,HasDerivAt f (f' r) r)
 (uS:∀r > 0,0≤f' r∧f' r≤L)
 {x y:ℝ} (hx:0≤x) (hy:0≤y) :
 |f x-f y| ≤L* |x-y| :=by
 have eP:∀a b:ℝ,0≤a→a≤b→ |f b-f a| ≤L*(b-a) :=by
  intro a b ha kr
  have h1:=xX ha kr hc hd λ r hr _=>(uS r hr).1
  have h2:=vn ha kr hc hd λ r hr _=>(uS r hr).2
  exact abs_le.2 ⟨by nlinarith,h2⟩
 rcases le_total x y with h | h
 ·rw[abs_sub_comm (f x),abs_sub_comm x,abs_of_nonneg (HY.2 h)]
  exact eP x y hx h
 ·rw[abs_of_nonneg (HY.2 h)]
  exact eP y x hy h
lemma dn {f:ℝ→ℝ} {d x:ℝ} (hx:0 < x)
 (oq:MonotoneOn f (Set.Ici 0)) (hd:HasDerivAt f d x) :0≤d:=by
 have h:=oq.derivWithin_nonneg (x:=x)
 rwa [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx.le)] at h
end ClampAndPi
section GenericChannel
variable {Θ ι₀ ι:Type*} [MeasurableSpace Θ] [Fintype ι₀] [Fintype ι]
structure ox (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (M N:ℝ) :Prop where
 a:Measurable B
 b:Measurable φ
 c:0≤M
 d:0≤N
 e:∀θ i, |B θ i| ≤M
 f:∀θ i, |φ θ i| ≤N
variable {μ:El Θ} [dP μ] {B:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} {M N r C:ℝ}
 {f:Θ→ℝ} (h:ox B φ M N)
include h
lemma ox.ev (i:ι) :Measurable λ θ=>φ θ i:=(GS i).comp h.b
lemma ox.hamM (s:ℝ) (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :Measurable λ θ=>jx B φ s θ ω:=by
 have:=h.a
 have:=h.b
 unfold jx
 fun_prop
lemma ox.dHamM (s:ℝ) (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :Measurable λ θ=>c5 φ s θ ω:=by
 have:=h.b
 unfold c5
 fun_prop
lemma ox.sq_meas (hf:Measurable f) :Measurable λ ω=>aq μ B φ r ω f^2:=
 (bx h.a h.b r hf).pow_const 2
section
variable (hr:0≤ r) (hf:Measurable f) (hC:∀θ, |f θ| ≤C)
include hr hf hC
lemma ox.gle
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) : |aq μ B φ r ω f| ≤C:=
 cj h.a h.b h.c h.d hr h.e h.f ω hf hC
lemma ox.sq_le
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :aq μ B φ r ω f^2≤C^2:=
 sq_le_sq' (abs_le.1 (h.gle hr hf hC ω)).1 (abs_le.1 (h.gle hr hf hC ω)).2
lemma ox.fE:
 qu (λ ω=>aq μ B φ r ω f^2) (ao μ ι₀ ι) :=
 (GN (C^2)).mono' (h.sq_meas hf).aestronglyMeasurable
  (GK _ λ ω=>by
   rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
   exact h.sq_le hr hf hC ω)
end
lemma ox.dfree_bd (hr:0≤ r) :0≤bH μ B φ r∧bH μ B φ r≤GI ι*N^2:=by
 refine⟨Hi λ _ _=>Hq λ _=>sq_nonneg _,?_⟩
 refine(G0 λ i _=>(Hb (h.fE hr (h.ev i) λ θ=>h.f θ i)
  (GN _) (h.sq_le hr (h.ev i) λ θ=>h.f θ i))).trans_eq ?_
 simp
lemma ox.fbd (hr:0≤ r) {n:ℕ} (hn:0 < n) (hC:GI ι*N^2/n=C) :
 0≤bH μ B φ r/n∧bH μ B φ r/n≤C:=
 hC ▸ ⟨div_nonneg (h.dfree_bd hr).1 n.cast_nonneg,
  GV (h.dfree_bd hr).2 n.cast_nonneg⟩
lemma ox.mono {je jd:ℝ} (hr:0≤je) (wd:je≤jd) :bH μ B φ je≤bH μ B φ jd:=
 G0 λ i _=>eu h.a h.b h.c h.d hr wd h.e h.f
  (h.ev i) λ θ=>h.f θ i
lemma ox.hasD (hr:0 < r) :HasDerivAt (gC μ B φ) (bH μ B φ r) r:=by
 classical exact g4 h.a h.b h.c h.d hr h.e h.f
lemma ox.hasD2 (hr:0 < r) :HasDerivAt (bH μ B φ) (iZ μ B φ r) r:=by
 classical exact gB h.a h.b h.c h.d hr h.e h.f
lemma ox.cont:ContinuousOn (gC μ B φ) (Set.Ici 0) :=
 mw h.a h.b h.c h.d h.e h.f
omit [MeasurableSpace Θ] [Fintype ι₀] h in
lemma fu (hN:0≤N) (hr:0 < r) {s:ℝ} (hs:r/2 < s) (hf:∀θ i, |φ θ i| ≤N) (θ:Θ)
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 |c5 φ s θ ω| ≤N/√r*(∑e, |ω.2.2 e|)+(GI ι:ℝ)*(3*N^2) :=by
 refine(i7 hN (by linarith) hf θ ω).trans (add_le_add_left (mul_le_mul_of_nonneg_right
  (div_le_div_of_nonneg_left hN (Iz.2 hr) (IA (by linarith)))
  (Hi λ _ _=>abs_nonneg _)) _)
def tL {Θ ι₀ ι:Type*} [MeasurableSpace Θ] [Fintype ι₀] [Fintype ι] (μ:El Θ)
 (B:Θ→ι₀→ℝ) (φ:Θ→ι→ℝ) (r:ℝ) (f:Θ→ℝ) (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :ℝ:=
 2*aq μ B φ r ω f*(aq μ B φ r ω (λ θ=>f θ*c5 φ r θ ω) -
  aq μ B φ r ω f*aq μ B φ r ω (λ θ=>c5 φ r θ ω))
lemma ox.gsqD_meas (hf:Measurable f) :Measurable (tL μ B φ r f) :=by
 have h1:=bx (μ:=μ) h.a h.b r hf
 have h2:=eM (ι₀:=ι₀) h.b r
 exact(h1.const_mul 2).mul ((bK h.a h.b r
  (F:=λ θ ω=>f θ*c5 φ r θ ω) ((hf.comp GR).mul h2)).sub
   (h1.mul (bK h.a h.b r h2)))
section
variable (hr:0 < r) (hf:Measurable f) (hC:∀θ, |f θ| ≤C)
include hr hf hC
lemma ox.numD
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 HasDerivAt (λ s=>∫θ,f θ*Gs (jx B φ s θ ω)∂μ)
  (∫θ,f θ*c5 φ r θ ω*Gs (jx B φ r θ ω)∂μ) r:=by
 have hm:=λ s=>(h.hamM s ω).exp
 have AV:=(abs_nonneg _).trans (hC ω.1)
 have hN:=h.d
 obtain⟨E,hE⟩:∃E,∀s∈Set.Ioo (r/2) (2*r),∀θ,jx B φ s θ ω≤E:=by
  refine⟨M*(∑e, |ω.2.1 e|)+(GI ι₀:ℝ)*(3*M^2/2)+
   √(2*(2*r))*N*(∑e, |ω.2.2 e|)+(GI ι:ℝ)*(3*(2*r)*N^2),
   λ s hs θ=>(le_abs_self _).trans ((eV h.c hN (by linarith[hs.1]) h.e h.f θ ω).trans ?_)⟩
  have h2:=hs.2.le
  gcongr
 have hD:=λ s (hs:s∈Set.Ioo (r/2) (2*r)) θ=>fu hN hr hs.1 h.f θ ω
 generalize N/√r*(∑e, |ω.2.2 e|)+(GI ι:ℝ)*(3*N^2)=D at hD
 have h1:∀θ,∀s∈Set.Ioo (r/2) (2*r),
  ‖f θ*c5 φ s θ ω*Gs (jx B φ s θ ω)‖ ≤C*D*Gs E:=λ θ s hs=>by
  rw[norm_mul,norm_mul,Real.norm_eq_abs (Gs _),I3]
  exact mul_le_mul (mul_le_mul (hC θ) (hD s hs θ) (abs_nonneg _) AV)
   (G1.2 (hE s hs θ)) (Real.exp_pos _).le
   (mul_nonneg AV ((abs_nonneg _).trans (hD s hs θ)))
 have h2:∀θ,∀s∈Set.Ioo (r/2) (2*r),HasDerivAt (λ s=>f θ*Gs (jx B φ s θ ω))
  (f θ*c5 φ s θ ω*Gs (jx B φ s θ ω)) s:=λ θ s hs=>by
  have h1:=hs.1
  refine((jv B φ (by linarith) θ ω).exp.const_mul (f θ)).congr_deriv ?_
  ring
 have h3:qu (λ θ=>f θ*Gs (jx B φ r θ ω)) μ:=
  ((g7 h.a h.b h.c hN hr.le h.e h.f ω).const_mul C).mono'
   (hf.mul (hm r)).aestronglyMeasurable (GK _ λ θ=>by
    rw[norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,I3]
    exact mul_le_mul_of_nonneg_right (hC θ) (Real.exp_pos _).le)
 have h4:=Hs (μ:=μ) (s:=Set.Ioo (r/2) (2*r))
  (F:=λ s θ=>f θ*Gs (jx B φ s θ ω))
  (Ioo_mem_nhds (by linarith) (by linarith))
  (HQ λ s=>(hf.mul (hm s)).aestronglyMeasurable) h3
  ((hf.mul (h.dHamM r ω)).mul (hm r)).aestronglyMeasurable (GK _ h1) (GN _) (GK _ h2)
 exact h4.2
lemma ox.gibbsD
 (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 HasDerivAt (λ s=>aq μ B φ s ω f^2) (tL μ B φ r f ω) r:=by
 have hZ:=(gL (μ:=μ) h.a h.b h.c h.d hr.le h.e h.f ω).ne'
 have h1:HasDerivAt (λ s=>aq μ B φ s ω f) (aq μ B φ r ω (λ θ=>f θ*c5 φ r θ ω) -
  aq μ B φ r ω f*aq μ B φ r ω (λ θ=>c5 φ r θ ω)) r:=by
  refine HasDerivAt.congr_deriv ((h.numD (μ:=μ) hr hf hC ω).div
   (gZ h.a h.b h.c h.d hr h.e h.f ω) hZ) ?_
  unfold aq
  field_simp
 refine(h1.pow 2).congr_deriv ?_
 unfold tL
 simp
lemma ox.intD:
 HasDerivAt (λ s=>∫ω,aq μ B φ s ω f^2∂(ao μ ι₀ ι))
  (∫ω,tL μ B φ r f ω∂(ao μ ι₀ ι)) r:=by
 have hN:=h.d
 have hi:qu (λ ω:Θ×(ι₀→ℝ)×(ι→ℝ)=>∑e, |ω.2.2 e|) (ao μ ι₀ ι) :=by
  simpa using aY (μ:=μ) (ι₀:=ι₀) (ι:=ι) 1
 have h1:∀ω:Θ×(ι₀→ℝ)×(ι→ℝ),∀s∈Set.Ioo (r/2) (2*r), ‖tL μ B φ s f ω‖ ≤
  2*C*(2*(C*(N/√r*(∑e, |ω.2.2 e|)+(GI ι:ℝ)*(3*N^2)))) :=by
  intro ω s hs
  have h3:0 < s:=by linarith[hs.1]
  have AV:=(abs_nonneg _).trans (hC ω.1)
  have hd:=h.dHamM s ω
  have hD:=λ θ=>fu hN hr hs.1 h.f θ ω
  generalize N/√r*(∑e, |ω.2.2 e|)+(GI ι:ℝ)*(3*N^2)=D at hD ⊢
  have g1:=h.gle (μ:=μ) h3.le hf hC ω
  have g2:=h.gle (μ:=μ) h3.le hd hD ω
  have g3:=h.gle (μ:=μ) h3.le (f:=λ θ=>f θ*c5 φ s θ ω) (hf.mul hd) (λ θ=>by
   rw[abs_mul]
   exact mul_le_mul (hC θ) (hD θ) (abs_nonneg _) AV) ω
  unfold tL
  rw[norm_mul,norm_mul,Real.norm_two]
  refine mul_le_mul (mul_le_mul_of_nonneg_left g1 zero_le_two) ((norm_sub_le _ _).trans ?_)
   (norm_nonneg _) (by positivity)
  rw[norm_mul,two_mul]
  exact HP g3 (mul_le_mul g1 g2 (abs_nonneg _) AV)
 have h4:=Hs (μ:=ao μ ι₀ ι)
  (s:=Set.Ioo (r/2) (2*r)) (F:=λ s ω=>aq μ B φ s ω f^2) (F' :=λ s=>tL μ B φ s f)
  (Ioo_mem_nhds (by linarith) (by linarith))
  (HQ λ s=>(h.sq_meas hf).aestronglyMeasurable)
  (h.fE hr.le hf hC) (h.gsqD_meas hf).aestronglyMeasurable (GK _ h1)
  ((((hi.const_mul _).add (GN _)).const_mul C).const_mul 2 |>.const_mul (2*C))
  (GK _ λ ω s hs=>h.gibbsD (by linarith[hs.1]) hf hC ω)
 exact h4.2
end
lemma ox.zo (hr:0≤ r) {κ:Type*} [Fintype κ] {g:κ→Θ→ℝ} (hg:∀k,Measurable (g k))
 (hC:∀k θ, |g k θ| ≤C) :
 qu (λ ω=>aq μ B φ r ω (λ θ=>∑k,g k θ*g k ω.1)) (ao μ ι₀ ι)∧
 ∫ω,aq μ B φ r ω (λ θ=>∑k,g k θ*g k ω.1)∂(ao μ ι₀ ι)=
  ∑k,∫ω,aq μ B φ r ω (g k)^2∂(ao μ ι₀ ι) :=by
 have e:∀ω:Θ×(ι₀→ℝ)×(ι→ℝ),aq μ B φ r ω (λ θ=>∑k,g k θ*g k ω.1)=
  ∑k,g k ω.1*aq μ B φ r ω (g k) :=λ ω=>by
  simp only[mul_comm (g _ _) (g _ ω.1)]
  rw[lr h.a h.b h.c h.d hr h.e h.f ω _ (λ k θ=>g k ω.1*g k θ)
   (λ k _=>(hg k).const_mul _) λ k _=>⟨|g k ω.1| *C,λ θ=>by
    rw[abs_mul]
    exact mul_le_mul_of_nonneg_left (hC k θ) (abs_nonneg _)⟩]
  simp only[bJ]
 have hi:∀k,qu (λ ω=>g k ω.1*aq μ B φ r ω (g k)) (ao μ ι₀ ι) :=λ k=>
  (GN (C*C)).mono' (((hg k).comp GR).mul
   (bx h.a h.b r (hg k))).aestronglyMeasurable (GK _ λ ω=>by
    rw[norm_mul]
    exact mul_le_mul (hC k _) (h.gle hr (hg k) (hC k) ω) (abs_nonneg _)
     ((abs_nonneg _).trans (hC k ω.1)))
 simp only[e]
 refine⟨Hh _ λ k _=>hi k,?_⟩
 rw[integral_finsetSum _ λ k _=>hi k]
 refine GJ rfl λ k _=> ?_
 rw[dq h.a h.b h.c h.d hr h.e h.f (hg k) (hg k) (hC k) (hC k)]
 simp only[sq]
lemma ox.amgm (hr:0≤ r) {g:Θ→ℝ} (hf:Measurable f) (hg:Measurable g)
 (hC:∀θ, |f θ| ≤C) {D:ℝ} (hD:∀θ, |g θ| ≤D) (c:ℝ) (ω:Θ×(ι₀→ℝ)×(ι→ℝ)) :
 2*aq μ B φ r ω (λ θ=>f θ*g θ)+2*c*(aq μ B φ r ω f-aq μ B φ r ω g)-c^2
  ≤aq μ B φ r ω (λ θ=>f θ*f θ)+aq μ B φ r ω (λ θ=>g θ*g θ) :=by
 have mb:∀ {u v:Θ→ℝ} {a b:ℝ},(∀θ, |u θ| ≤a)→(∀θ, |v θ| ≤b)→
  ∀θ, |u θ*v θ| ≤a*b:=λ hu hv θ=>by
  rw[abs_mul]
  exact mul_le_mul (hu θ) (hv θ) (abs_nonneg _) ((abs_nonneg _).trans (hu θ))
 have h1:=kV (μ:=μ) h.a h.b h.c h.d hr h.e h.f ω (Bd.mk' (hf.sub hg)
  (C:=C+D) λ θ=>(norm_sub_le (f θ) (g θ)).trans (HP (hC θ) (hD θ)))
 have e:(λ θ=>(f-g) θ^2)=λ θ=>(f θ*f θ+g θ*g θ)-2*(f θ*g θ) :=by
  ext θ
  simp only[Pi.sub_apply]
  ring
 have h2:aq μ B φ r ω (f-g)= _:=lu h.a h.b h.c h.d hr h.e h.f ω hf hg hC hD
 rw[e,lu (f:=λ θ=>f θ*f θ+g θ*g θ) (g:=λ θ=>2*(f θ*g θ))
  h.a h.b h.c h.d hr h.e h.f ω ((hf.mul hf).add (hg.mul hg)) ((hf.mul hg).const_mul 2)
  (λ θ=>(abs_add_le _ _).trans (HP (mb hC hC θ) (mb hD hD θ)))
  (mb (λ _=>Hd) (mb hC hD)),ra (f:=λ θ=>f θ*f θ)
  (g:=λ θ=>g θ*g θ) h.a h.b h.c h.d hr h.e h.f ω (hf.mul hf) (hg.mul hg)
  (mb hC hC) (mb hD hD),bJ,h2] at h1
 nlinarith[sq_nonneg (aq μ B φ r ω f-aq μ B φ r ω g-c)]
lemma ox.ov (hr:0≤ r) {κ ν:Type} [Fintype κ] [Fintype ν] {u:κ→Θ→ℝ} {v:ν→Θ→ℝ}
 (hu:∀k,Measurable (u k)) (hv:∀k,Measurable (v k))
 (hC:∀k θ, |u k θ| ≤C) (hD:∀k θ, |v k θ| ≤C) (c:ℝ) :
 2*(∑p:κ×ν,∫ω,aq μ B φ r ω (λ θ=>u p.1 θ*v p.2 θ)^2∂(ao μ ι₀ ι))+
  2*c*((∑i,∫ω,aq μ B φ r ω (u i)^2∂(ao μ ι₀ ι)) -
   ∑j,∫ω,aq μ B φ r ω (v j)^2∂(ao μ ι₀ ι))-c^2≤
 (∑p:κ×κ,∫ω,aq μ B φ r ω (λ θ=>u p.1 θ*u p.2 θ)^2∂(ao μ ι₀ ι))+
  ∑p:ν×ν,∫ω,aq μ B φ r ω (λ θ=>v p.1 θ*v p.2 θ)^2∂(ao μ ι₀ ι) :=by
 have mb:∀ {x y:ℝ}, |x| ≤C→ |y| ≤C→ |x*y| ≤C*C:=λ hx hy=>by
  rw[abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
 have e:∀ {κ ν:Type} [Fintype κ] [Fintype ν] (u:κ→Θ→ℝ) (v:ν→Θ→ℝ) (θ o0:Θ),
  ∑p:κ×ν,u p.1 θ*v p.2 θ*(u p.1 o0*v p.2 o0)=
   (∑i,u i θ*u i o0)*∑j,v j θ*v j o0:=λ u v θ o0=>by
  rw[Finset.sum_mul_sum,Fintype.sum_prod_type]
  exact GJ rfl λ i _=>GJ rfl λ j _=>by ring
 have sm:∀ {κ:Type} [Fintype κ] {u:κ→Θ→ℝ},(∀k,Measurable (u k))→
  (∀k θ, |u k θ| ≤C)→∀o0,Measurable (λ θ=>∑i,u i θ*u i o0)∧
   ∀θ, |∑i,u i θ*u i o0| ≤∑_i:κ,C*C:=λ hu hC o0=>
  ⟨Finset.measurable_sum _ λ i _=>(hu i).mul_const _,λ θ=>
   (IB _ _).trans (G0 λ i _=>mb (hC i θ) (hC i o0))⟩
 have a1:=h.zo (μ:=μ) hr hu hC
 have a2:=h.zo (μ:=μ) hr hv hD
 have a3:=h.zo (μ:=μ) hr (g:=λ(p:κ×ν) θ=>u p.1 θ*v p.2 θ)
  (λ p=>(hu p.1).mul (hv p.2)) λ p θ=>mb (hC p.1 θ) (hD p.2 θ)
 have a4:=h.zo (μ:=μ) hr (g:=λ(p:κ×κ) θ=>u p.1 θ*u p.2 θ)
  (λ p=>(hu p.1).mul (hu p.2)) λ p θ=>mb (hC p.1 θ) (hC p.2 θ)
 have a5:=h.zo (μ:=μ) hr (g:=λ(p:ν×ν) θ=>v p.1 θ*v p.2 θ)
  (λ p=>(hv p.1).mul (hv p.2)) λ p θ=>mb (hD p.1 θ) (hD p.2 θ)
 simp only[e] at a3 a4 a5
 have key:=Hb (((a3.1.const_mul 2).add ((a1.1.sub a2.1).const_mul (2*c))).sub
  (GN (c^2))) (a4.1.add a5.1) λ ω=>h.amgm (μ:=μ) hr (sm hu hC ω.1).1
   (sm hv hD ω.1).1 (sm hu hC ω.1).2 (sm hv hD ω.1).2 c ω
 rw[integral_sub' ((a3.1.const_mul 2).add ((a1.1.sub a2.1).const_mul (2*c))) (GN _),
  integral_add' (a3.1.const_mul 2) ((a1.1.sub a2.1).const_mul (2*c)),integral_add' a4.1 a5.1] at key
 simp only[integral_const_mul] at key
 rw[integral_sub' a1.1 a2.1,a1.2,a2.2,a3.2,a4.2,a5.2] at key
 simpa using key
lemma ox.ovv (hr:0 < r) :
 (∑p:ι×ι,∫ω,aq μ B φ r ω (λ θ=>φ θ p.1*φ θ p.2)^2∂(ao μ ι₀ ι)) -
  bH μ B φ r^2≤
 iZ μ B φ r+∫ω,(cw μ B φ r ω-bH μ B φ r)^2∂(ao μ ι₀ ι) :=by
 classical
 have hi:∀i j,qu (λ ω=>aq μ B φ r ω (λ θ=>φ θ i*φ θ j)^2)
  (ao μ ι₀ ι) :=λ i j=>h.fE hr.le ((h.ev i).mul (h.ev j)) (C:=N*N) λ θ=>by
  rw[abs_mul]
  exact mul_le_mul (h.f θ i) (h.f θ j) (abs_nonneg _) h.d
 have:=mP (μ:=μ) h.a h.b h.c h.d hr h.e h.f
 rw[integral_finsetSum _ λ i _=>Hh _ λ j _=>hi i j] at this
 simp only[integral_finsetSum _ λ j _=>hi _ j] at this
 rwa [Fintype.sum_prod_type]
end GenericChannel
section ScalarPsi
def fa (P:El ℝ) (K r:ℝ) :ℝ:=
 gC P (λ _:ℝ=>Empty.elim) (λ x (_:Unit)=>cl K x) r
def gQ (P:El ℝ) (K r:ℝ) :ℝ:=
 bH P (λ _:ℝ=>Empty.elim) (λ x (_:Unit)=>cl K x) r
lemma ta {K:ℝ} (hK:0≤K) :
 ox (λ _:ℝ=>(Empty.elim:Empty→ℝ)) (λ x (_:Unit)=>cl K x) 0 K:=
 ⟨GU,Hf _ λ _=>fP K,Hd,hK,
  λ _ e=>e.elim,λ x _=>e8 hK x⟩
variable (P:El ℝ) [dP P]
lemma uF (K:ℝ) :fa P K 0=0:=by
 unfold fa gC kq fW jx
 simp[Measure.real_def]
lemma iJ {K:ℝ} (hK:0≤K) :
 ContinuousOn (fa P K) (Set.Ici 0) :=(ta hK).cont
lemma gn {K r:ℝ} (hK:0≤K) (hr:0 < r) :
 HasDerivAt (fa P K) (gQ P K r) r:=(ta hK).hasD hr
lemma l7 {K:ℝ} (hK:0≤K) :
 ContinuousOn (gQ P K) (Set.Ioi 0) :=λ _ hr=>
 ((ta hK).hasD2 hr).continuousAt.continuousWithinAt
lemma jJ {K r:ℝ} (hK:0≤K) (hr:0 < r) :
 0≤gQ P K r∧gQ P K r≤K^2:=by
 unfold gQ
 simpa using(ta hK).dfree_bd (μ:=P) hr.le
lemma pw {K:ℝ} (hK:0≤K) :
 MonotoneOn (gQ P K) (Set.Ioi 0) :=λ _ hr _ _ h=>(ta hK).mono (le_of_lt hr) h
lemma pv {K x y:ℝ} (hK:0≤K) (hx:0≤x) (hy:0≤y) :
 |fa P K x-fa P K y| ≤K^2* |x-y| :=
 eJ (sq_nonneg K) (iJ P hK)
  (λ r hr=>gn P hK hr) (λ r hr=>jJ P hK hr) hx hy
lemma BH {P:El ℝ} [dP P] {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
 {μ:El α} {ν:El β} [SFinite μ] [SFinite ν] {f:α→ℝ} {g:β→ℝ} (hf:qv f μ P)
 (hg:qv g ν (Gq 0 1)) :
 qv (λ p:α×β=>(f p.1,(Empty.elim:Empty→ℝ),λ _:Unit=>g p.2))
  (μ.prod ν) (ao P Empty Unit) :=by
 have h1:qv (λ z:ℝ=>λ _:Unit=>z) (Gq 0 1) (bt Unit) :=
  (measurePreserving_funUnique (Gq 0 1) Unit).symm
 have h2:qv (λ u:Unit→ℝ=>((Empty.elim:Empty→ℝ),u)) (bt Unit)
  ((bt Empty).prod (bt Unit)) :=by
  refine⟨GU.prodMk Ih,?_⟩
  rw[show bt Empty=Measure.dirac Empty.elim from Measure.pi_of_empty _ _,Measure.dirac_prod]
 exact hf.prod ((h2.comp h1).comp hg)
lemma od {P:El ℝ} [dP P] {K r:ℝ} (hK:0≤K) (hr:0≤ r)
 (hP:∀ᵐ x∂P, |x| ≤K) :
 psi P (2*r)=fa P K r:=by
 have h:=ta hK
 have hq:=(BH (MeasurePreserving.id P) (MeasurePreserving.id (Gq 0 1))).comp
  (Hz (μ:=Gq 0 1) (ν:=P))
 unfold psi fa gC
 rw[←bA hq (bS h.a h.b r)]
 refine Eq.trans ?_ (G9 _
  (hq.integrable_comp_of_integrable (eI h.a h.b h.c h.d hr h.e h.f))).symm
 refine GQ (GK _ λ z=>GQ ?_)
 filter_upwards [hP] with xs Ep
 unfold kq fW jx
 congr 1
 refine GQ ?_
 filter_upwards [hP] with x hx
 simp only[Function.comp,Prod.swap,id,Finset.univ_eq_empty,Finset.sum_empty,zero_add,
  Finset.univ_unique,Finset.sum_singleton,mx hx,mx Ep]
 congr 1
 ring
lemma lB {U V:El ℝ} [dP U] [dP V]
 {K a b:ℝ} (hK:0≤K) (ha:0 < a) (hb:0 < b) (hz:phiRS U V a b=0)
 (hU:∀ᵐ x∂U, |x| ≤K) (hV:∀ᵐ x∂V, |x| ≤K) {y:ℝ} (hy:0 < y) :
 fa U K ((b/2)*(a*gQ V K y))-(a*gQ V K y)*y+a*fa V K y≤0:=by
 have h0:=mul_nonneg ha.le (jJ V hK hy).1
 obtain⟨q,hq⟩:∃q,q=a*gQ V K y:=⟨_,rfl⟩
 rw[←hq] at h0 ⊢
 rw[←EReal.coe_nonpos,←hz]
 refine le_iSup₂_of_le q h0 (le_iInf₂ λ p hp=>EReal.coe_le_coe_iff.2 ?_)
 have hp:0≤p:=hp
 have h1:=mul_le_mul_of_nonneg_left (iw (iJ V hK)
  (λ r hr=>gn V hK hr) (pw V hK) hy (by positivity:0≤b*p/2)) ha.le
 have h2:a*(fa V K y+gQ V K y*(b*p/2-y))=a*fa V K y+q*(b*p/2-y) :=by
  rw[hq]
  ring
 rw[rsPotential,show b*q=2*(b/2*q) by ring,od hK (by positivity) hU,
  show psi V (b*p)=fa V K (b*p/2) by
   rw[←od hK (by positivity) hV,mul_div_cancel₀ _ two_ne_zero]]
 linarith
end ScalarPsi
section RectModel
abbrev bB (n m:ℕ) :=(Fin n→ℝ)×(Fin m→ℝ)
def aD (U V:El ℝ) (n m:ℕ) :El (bB n m) :=
 (GG λ _:Fin n=>U).prod (GG λ _:Fin m=>V)
instance wR (U V:El ℝ) [dP U] [dP V] (n m:ℕ) :
 dP (aD U V n m) :=by
 unfold aD;infer_instance
abbrev uq (n m:ℕ) :=(Fin n×Fin m→ℝ)×(Fin n→ℝ)×(Fin m→ℝ)
def kJ (n m:ℕ) :El (uq n m) :=
 (bt (Fin n×Fin m)).prod ((bt (Fin n)).prod (bt (Fin m)))
instance wD (n m:ℕ) :dP (kJ n m) :=by
 unfold kJ;infer_instance
abbrev jj (n m:ℕ) :=bB n m×uq n m
def ck (U V:El ℝ) (n m:ℕ) :El (jj n m) :=
 (aD U V n m).prod (kJ n m)
instance xV (U V:El ℝ) [dP U] [dP V] (n m:ℕ) :
 dP (ck U V n m) :=by
 unfold ck;infer_instance
def o9 {n m:ℕ} (ω:jj n m) :bB n m×(Fin n ⊕ Fin m→ℝ)×(Fin n×Fin m→ℝ) :=
 (ω.1,Sum.elim ω.2.2.1 ω.2.2.2,ω.2.1)
def pa {n m:ℕ} (ω:jj n m) :bB n m×((Fin n×Fin m) ⊕ Fin m→ℝ)×(Fin n→ℝ) :=
 (ω.1,Sum.elim ω.2.1 ω.2.2.2,ω.2.2.1)
def n6 {n m:ℕ} (ω:jj n m) :bB n m×((Fin n×Fin m) ⊕ Fin n→ℝ)×(Fin m→ℝ) :=
 (ω.1,Sum.elim ω.2.1 ω.2.2.1,ω.2.2.2)
lemma nQ {α β γ:Type*} [MeasurableSpace α] {f:α→β→ℝ} {g:α→γ→ℝ} (hf:Measurable f)
 (hg:Measurable g) (c d:ℝ) :
 Measurable λ θ=>(Sum.elim (λ i=>c*f θ i) λ j=>d*g θ j:β ⊕ γ→ℝ) :=
 Hf _ λ e=>by
  cases e
  exacts [((GS _).comp hf).const_mul c,((GS _).comp hg).const_mul d]
lemma rW {β γ:Type*} {f:β→ℝ} {g:γ→ℝ} {A B:ℝ} (hf:∀i, |f i| ≤A) (hg:∀i, |g i| ≤B)
 (c d:ℝ) (e:β ⊕ γ) : |(Sum.elim (λ i=>√c*f i) λ j=>√d*g j:β ⊕ γ→ℝ) e| ≤
  max (√c*A) (√d*B) :=by
 cases e <;> simp only[Sum.elim_inl,Sum.elim_inr,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
 exacts [(mul_le_mul_of_nonneg_left (hf _) (Real.sqrt_nonneg _)).trans (Hk _ _),
  (mul_le_mul_of_nonneg_left (hg _) (Real.sqrt_nonneg _)).trans (Ho _ _)]
lemma xw {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {μ:El α} {ν:El β}
 {f:α→β} (hf:qv f μ ν) {F:β→ℝ} (hF:Measurable F) (n c:ℝ) :
 ∫ω,(F (f ω)/n-c/n)^2∂μ=(∫ω,(F ω-c)^2∂ν)/n^2:=by
 simp only[←sub_div,div_pow,integral_div]
 rw[←bA hf ((hF.sub_const c).pow_const 2)]
lemma ln {r:ℝ} (hr:0≤ r) (a b z:ℝ) :√(2*r)*a*z+
 √(2*r)*a*(√(2*r)*b)-(√(2*r)*a)^2/2=
  √(2*r)*a*z+2*r*a*b-r*a^2:=by
 linear_combination (a*b-a^2/2)*Real.mul_self_sqrt (show 0≤2*r by linarith)
section
variable (K:ℝ) (n m:ℕ)
def ej (θ:bB n m) (e:Fin n×Fin m) :ℝ:=
 cl K (θ.1 e.1)*cl K (θ.2 e.2)/√(n:ℝ)
def bX (θ:bB n m) (i:Fin n) :ℝ:=cl K (θ.1 i)
def cy (θ:bB n m) (j:Fin m) :ℝ:=cl K (θ.2 j)
lemma cz:Measurable (bX K n m) :=
 Hf _ λ i=>(fP K).comp ((GS i).comp GR)
lemma dO:Measurable (cy K n m) :=
 Hf _ λ j=>(fP K).comp ((GS j).comp GZ)
lemma e5:Measurable (ej K n m) :=
 Hf _ λ e=>(((GS e.1).comp (cz K n m)).mul
  ((GS e.2).comp (dO K n m))).div_const _
def ip (af ag:ℝ) (θ:bB n m) :Fin n ⊕ Fin m→ℝ:=
 Sum.elim (λ i=>√(2*af)*bX K n m θ i) (λ j=>√(2*ag)*cy K n m θ j)
def eX (t ag:ℝ) (θ:bB n m) :(Fin n×Fin m) ⊕ Fin m→ℝ:=
 Sum.elim (λ e=>√(2*t)*ej K n m θ e) (λ j=>√(2*ag)*cy K n m θ j)
def ez (t af:ℝ) (θ:bB n m) :(Fin n×Fin m) ⊕ Fin n→ℝ:=
 Sum.elim (λ e=>√(2*t)*ej K n m θ e) (λ i=>√(2*af)*bX K n m θ i)
lemma ja (af ag:ℝ) :Measurable (ip K n m af ag) :=
 nQ (cz K n m) (dO K n m) _ _
lemma gb (t ag:ℝ) :Measurable (eX K n m t ag) :=
 nQ (e5 K n m) (dO K n m) _ _
lemma ga (t af:ℝ) :Measurable (ez K n m t af) :=
 nQ (e5 K n m) (cz K n m) _ _
def fD (t af ag:ℝ) (θ:bB n m) (ω:jj n m) :ℝ:=
 (∑e:Fin n×Fin m,
  (√(2*t)*ej K n m θ e*ω.2.1 e+
   2*t*ej K n m θ e*ej K n m ω.1 e-t*ej K n m θ e^2))+
 (∑i:Fin n,
  (√(2*af)*bX K n m θ i*ω.2.2.1 i+
   2*af*bX K n m θ i*bX K n m ω.1 i-af*bX K n m θ i^2))+
 (∑j:Fin m,
  (√(2*ag)*cy K n m θ j*ω.2.2.2 j+
   2*ag*cy K n m θ j*cy K n m ω.1 j-ag*cy K n m θ j^2))
def A6 (ag:ℝ) (θ:bB n m) (ω:jj n m) :ℝ:=
 c5 (cy K n m) ag θ (n6 ω)
end
lemma iK {K:ℝ} (hK:0≤K) (n m:ℕ) (θ:bB n m) (e:Fin n×Fin m) :
 |ej K n m θ e| ≤K^2/√(n:ℝ) :=by
 rw[ej,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),abs_mul,sq]
 exact GV (mul_le_mul (e8 hK _) (e8 hK _) (abs_nonneg _) hK)
  (Real.sqrt_nonneg _)
lemma dT {K:ℝ} (hK:0≤K) (n m:ℕ) (θ:bB n m) (i:Fin n) :
 |bX K n m θ i| ≤K:=e8 hK _
lemma fk {K:ℝ} (hK:0≤K) (n m:ℕ) (θ:bB n m) (j:Fin m) :
 |cy K n m θ j| ≤K:=e8 hK _
section
variable (U V:El ℝ) (K:ℝ) (n m:ℕ) (t af ag:ℝ)
def k7 (ω:jj n m) :ℝ:=
 ∫θ,Gs (fD K n m t af ag θ ω)∂(aD U V n m)
def Fn (ω:jj n m) :ℝ:=
 Gu (k7 U V K n m t af ag ω)/(n:ℝ)
def ew (ω:jj n m)
 (f:bB n m→ℝ) :ℝ:=
 (∫θ,f θ*Gs (fD K n m t af ag θ ω)∂(aD U V n m))/k7 U V K n m t af ag ω
def cJ:ℝ:=
 ∫ω,Fn U V K n m t af ag ω∂(ck U V n m)
def sZ:ℝ:=
 bH (aD U V n m) (ip K n m af ag) (ej K n m) t/(n:ℝ)
def f8:ℝ:=
 bH (aD U V n m) (eX K n m t ag) (bX K n m) af/(n:ℝ)
def kg:ℝ:=
 bH (aD U V n m) (ez K n m t af) (cy K n m) ag/(n:ℝ)
def qr:ℝ:=
 iZ (aD U V n m) (eX K n m t ag) (bX K n m) af/(n:ℝ)
def qn:ℝ:=
 iZ (aD U V n m) (ez K n m t af) (cy K n m) ag/(n:ℝ)
def y0 (ω:jj n m) :ℝ:=
 cw (aD U V n m) (eX K n m t ag) (bX K n m) af (pa ω)/(n:ℝ)
def yZ (ω:jj n m) :ℝ:=
 cw (aD U V n m) (ez K n m t af) (cy K n m) ag (n6 ω)/(n:ℝ)
def qo:ℝ:=
 (1/(n:ℝ))*∑i:Fin n,∫ω,
  (2*ew U V K n m t af ag ω (λ θ=>bX K n m θ i)*
   (ew U V K n m t af ag ω (λ θ=>bX K n m θ i*A6 K n m ag θ ω) -
    ew U V K n m t af ag ω (λ θ=>bX K n m θ i)*
     ew U V K n m t af ag ω (λ θ=>A6 K n m ag θ ω)))∂(ck U V n m)
def m6:ℝ:=
 ∫ω,(y0 U V K n m t af ag ω-f8 U V K n m t af ag)^2∂(ck U V n m)
def m5:ℝ:=
 ∫ω,(yZ U V K n m t af ag ω-kg U V K n m t af ag)^2∂(ck U V n m)
def oc:ℝ:=
 (1/2)*((1/(n:ℝ))*qr U V K n m t af ag+
  (1/(n:ℝ))*qn U V K n m t af ag+
  m6 U V K n m t af ag+m5 U V K n m t af ag)
variable {t af ag}
lemma ii (av:0≤af) (aC:0≤ag)
 (θ:bB n m) (ω:jj n m) :
 fD K n m t af ag θ ω=jx (ip K n m af ag) (ej K n m) t θ (o9 ω) :=by
 unfold fD jx ip o9
 simp only[Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ln av,ln aC]
 try ring
lemma lf (ht:0≤t) (aC:0≤ag)
 (θ:bB n m) (ω:jj n m) :
 fD K n m t af ag θ ω=jx (eX K n m t ag) (bX K n m) af θ (pa ω) :=by
 unfold fD jx eX pa
 simp only[Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ln ht,ln aC]
 try ring
lemma ld (ht:0≤t) (av:0≤af)
 (θ:bB n m) (ω:jj n m) :
 fD K n m t af ag θ ω=jx (ez K n m t af) (cy K n m) ag θ (n6 ω) :=by
 unfold fD jx ez n6
 simp only[Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ln ht,ln av]
 try ring
lemma sW (av:0≤af) (aC:0≤ag)
 (ω:jj n m) :
 Fn U V K n m t af ag ω=kq (aD U V n m) (ip K n m af ag) (ej K n m) t (o9 ω)/(n:ℝ) :=by
 unfold Fn k7 kq fW;simp_rw [ii K n m av aC]
lemma oz (ht:0≤t) (aC:0≤ag)
 (ω:jj n m) :
 Fn U V K n m t af ag ω=kq (aD U V n m) (eX K n m t ag) (bX K n m) af (pa ω)/(n:ℝ) :=by
 unfold Fn k7 kq fW;simp_rw [lf K n m ht aC]
lemma oy (ht:0≤t) (av:0≤af)
 (ω:jj n m) :
 Fn U V K n m t af ag ω=kq (aD U V n m) (ez K n m t af) (cy K n m) ag (n6 ω)/(n:ℝ) :=by
 unfold Fn k7 kq fW;simp_rw [ld K n m ht av]
lemma ka (av:0≤af) (aC:0≤ag)
 (ω:jj n m) (f:bB n m→ℝ) :
 ew U V K n m t af ag ω f=aq (aD U V n m) (ip K n m af ag) (ej K n m) t (o9 ω) f:=by
 unfold ew k7 aq fW;simp_rw [ii K n m av aC]
lemma kb (ht:0≤t) (aC:0≤ag)
 (ω:jj n m) (f:bB n m→ℝ) :
 ew U V K n m t af ag ω f=aq (aD U V n m) (eX K n m t ag) (bX K n m) af (pa ω) f:=by
 unfold ew k7 aq fW;simp_rw [lf K n m ht aC]
lemma gu (ht:0≤t) (av:0≤af)
 (ω:jj n m) (f:bB n m→ℝ) :
 ew U V K n m t af ag ω f=aq (aD U V n m) (ez K n m t af) (cy K n m) ag (n6 ω) f:=by
 unfold ew k7 aq fW;simp_rw [ld K n m ht av]
end
lemma n5 {K:ℝ} (hK:0≤K) (n m:ℕ) (t ag:ℝ) (θ:bB n m) (e:(Fin n×Fin m) ⊕ Fin m) :
 |eX K n m t ag θ e| ≤ max (√(2*t)*(K^2/√(n:ℝ))) (√(2*ag)*K) :=
 rW (iK hK n m θ) (fk hK n m θ) _ _ e
lemma n0 {K:ℝ} (hK:0≤K) (n m:ℕ) (t af:ℝ) (θ:bB n m) (e:(Fin n×Fin m) ⊕ Fin n) :
 |ez K n m t af θ e| ≤ max (√(2*t)*(K^2/√(n:ℝ))) (√(2*af)*K) :=
 rW (iK hK n m θ) (dT hK n m θ) _ _ e
lemma rh {K:ℝ} (hK:0≤K) (n m:ℕ) (af ag:ℝ) (θ:bB n m) (e:Fin n ⊕ Fin m) :
 |ip K n m af ag θ e| ≤ max (√(2*af)*K) (√(2*ag)*K) :=
 rW (dT hK n m θ) (fk hK n m θ) _ _ e
lemma wQ {K:ℝ} (hK:0≤K) (n m:ℕ) (af ag:ℝ) :
 ox (ip K n m af ag) (ej K n m) (max (√(2*af)*K) (√(2*ag)*K))
  (K^2/√n) :=
 ⟨ja K n m af ag,e5 K n m,le_max_of_le_left (by positivity),by positivity,
  rh hK n m af ag,iK hK n m⟩
lemma uD {K:ℝ} (hK:0≤K) (n m:ℕ) (t ag:ℝ) :ox (eX K n m t ag) (bX K n m)
 (max (√(2*t)*(K^2/√n)) (√(2*ag)*K)) K:=
 ⟨gb K n m t ag,cz K n m,Ik (by positivity),hK,n5 hK n m t ag,
  dT hK n m⟩
lemma si {K:ℝ} (hK:0≤K) (n m:ℕ) (t af:ℝ) :ox (ez K n m t af) (cy K n m)
 (max (√(2*t)*(K^2/√n)) (√(2*af)*K)) K:=
 ⟨ga K n m t af,dO K n m,Ik (by positivity),hK,n0 hK n m t af,
  fk hK n m⟩
lemma Ef (n m:ℕ) :qv (λ(w:Fin n×Fin m→ℝ) i j=>w (i,j))
 (bt (Fin n×Fin m)) (GD n m) :=by
 have h:qv (MeasurableEquiv.curry (Fin n) (Fin m) ℝ).symm (GD n m)
  (bt (Fin n×Fin m)) :=by
  refine⟨MeasurableEquiv.measurable _,(Jb λ s hs=> ?_).symm⟩
  rw[H8 (MeasurableEquiv.measurable _) (HZ hs),
   show(MeasurableEquiv.curry (Fin n) (Fin m) ℝ).symm ⁻¹' (Set.univ.pi s)=
    Set.univ.pi λ i=>Set.univ.pi λ j=>s (i,j) by
    ext w
    simp[Set.mem_pi],GD,Measure.pi_pi]
  simp only[Measure.pi_pi]
  rw[Fintype.prod_prod_type]
 exact h.symm
lemma nZ {U V:El ℝ} [dP U] [dP V]
 {K b:ℝ} (hK:0≤K) (hb:0≤b) {n m:ℕ} (hn:0 < n)
 (hU:∀ᵐ x∂U, |x| ≤K) (hV:∀ᵐ x∂V, |x| ≤K) :
 cJ U V K n m (b/2) 0 0=
  (∫Y,Gu (GC U V b n m Y)∂GF U V b n m)/(n:ℝ) :=by
 have hF:qv (λ p:bB n m×(Fin n→Fin m→ℝ)=>
  λ i j=>√(b/n)*p.1.1 i*p.1.2 j+p.2 i j)
  ((aD U V n m).prod (GD n m)) (GF U V b n m) :=⟨by fun_prop,rfl⟩
 have hs:=hF.comp ((MeasurePreserving.id (aD U V n m)).prod ((Ef n m).comp
  (G5 (μ:=bt (Fin n×Fin m)) (ν:=(bt (Fin n)).prod (bt (Fin m))))))
 have hL:Measurable λ Y=>Gu (GC U V b n m Y) :=by
  unfold GC
  have hi:Measurable (λ q:((Fin n→Fin m→ℝ)×(Fin n→ℝ))×(Fin m→ℝ)=>
   Gs (∑i:Fin n,∑j:Fin m,
    (√(b/n)*q.1.1 i j*q.1.2 i*q.2 j-b/(2*n)*q.1.2 i^2*q.2 j^2))) :=by
   fun_prop
  exact(hi.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable).log
 have xP:∀ᵐ p:bB n m∂(aD U V n m),
  (∀i,cl K (p.1 i)=p.1 i)∧∀j,cl K (p.2 j)=p.2 j:=
  (G5.quasiMeasurePreserving.ae (sV hU n)).and
   (G6.quasiMeasurePreserving.ae (sV hV m))
 unfold cJ Fn
 rw[integral_div,←bA hs hL]
 congr 1
 refine GQ ?_
 filter_upwards [(G5 (μ:=aD U V n m)
  (ν:=kJ n m)).quasiMeasurePreserving.ae xP] with ω ⟨hu,hv⟩
 have hq:√(n:ℝ)≠0:=(Iz.2 (I2.2 hn)).ne'
 let G:bB n m→ℝ:=λ θ=>Gs (∑i:Fin n,∑j:Fin m,
  (√(b/n)*(√(b/n)*ω.1.1 i*ω.1.2 j+ω.2.1 (i,j))*θ.1 i*θ.2 j -
   b/(2*n)*θ.1 i^2*θ.2 j^2))
 have e:∀θ:bB n m,(∀i,cl K (θ.1 i)=θ.1 i)∧(∀j,cl K (θ.2 j)=θ.2 j)→
  Gs (fD K n m (b/2) 0 0 θ ω)=G θ:=λ θ wE=>by
  simp only[G,fD,ej,wE.1,wE.2,hu,hv,mul_zero,Real.sqrt_zero,zero_mul,sub_zero,
   Finset.sum_const_zero,add_zero,Fintype.sum_prod_type]
  congr 1
  refine GJ rfl λ i _=>GJ rfl λ j _=> ?_
  have key:∀s q u v x y w:ℝ,q≠0→s*(u*v/q)*w+s^2*(u*v/q)*(x*y/q) -
   s^2/2*(u*v/q)^2=s/q*(s/q*x*y+w)*u*v -
    s^2/(2*q^2)*u^2*v^2:=λ s q u v x y w hq=>by
   field_simp
   ring
  have:=key (√b) (√n) (θ.1 i) (θ.2 j) (ω.1.1 i) (ω.1.2 j) (ω.2.1 (i,j)) hq
  rw[Real.sq_sqrt hb,Real.sq_sqrt (Nat.cast_nonneg n)] at this
  rw[Real.sqrt_div hb,show 2*(b/2)=b by ring]
  exact this
 have h:=wQ hK n m 0 0
 have hi:=(g7 (μ:=aD U V n m) h.a h.b h.c h.d (show 0≤b/2 by linarith) h.e h.f
  (o9 ω)).congr (g:=G) (by
   filter_upwards [xP] with θ wE
   rw[←e θ wE,ii K n m Hd Hd])
 refine congrArg Gu (Eq.trans (GQ ?_) (G9 _ hi))
 filter_upwards [xP] with θ wE using e θ wE
variable (U V:El ℝ) [dP U] [dP V]
lemma kK (n m:ℕ) :
 qv (o9 (n:=n) (m:=m)) (ck U V n m)
  (ao (aD U V n m) (Fin n ⊕ Fin m) (Fin n×Fin m)) :=
 (MeasurePreserving.id _).prod ((cA.prod (MeasurePreserving.id _)).comp
  Hz)
lemma gU (n m:ℕ) :
 qv (pa (n:=n) (m:=m)) (ck U V n m)
  (ao (aD U V n m) ((Fin n×Fin m) ⊕ Fin m) (Fin n)) :=
 (MeasurePreserving.id _).prod ((cA.prod (MeasurePreserving.id _)).comp
  ((G4 (bt (Fin n×Fin m)) (bt (Fin m)) (bt (Fin n))).symm.comp
   ((MeasurePreserving.id _).prod Hz)))
lemma fY (n m:ℕ) :
 qv (n6 (n:=n) (m:=m)) (ck U V n m)
  (ao (aD U V n m) ((Fin n×Fin m) ⊕ Fin n) (Fin m)) :=
 (MeasurePreserving.id _).prod ((cA.prod (MeasurePreserving.id _)).comp
  (G4 (bt (Fin n×Fin m)) (bt (Fin n)) (bt (Fin m))).symm)
lemma Dk (K:ℝ) (n m:ℕ) {t af ag:ℝ} (av:0≤af) (aC:0≤ag) {f:bB n m→ℝ} (hf:Measurable f) :
 ∫ω,ew U V K n m t af ag ω f^2∂(ck U V n m)=
  ∫ω,aq (aD U V n m) (ip K n m af ag) (ej K n m) t ω f^2∂(ao (aD U V n m) _ _) :=by
 simp only[ka U V K n m av aC]
 exact(bA (kK U V n m) ((bx (μ:=aD U V n m) (ja K n m _ _) (e5 K n m) _
  hf).pow_const 2) :)
lemma yX (K:ℝ) (n m:ℕ) {t af ag:ℝ} (ht:0≤t) (aC:0≤ag) {f:bB n m→ℝ} (hf:Measurable f) :
 ∫ω,ew U V K n m t af ag ω f^2∂(ck U V n m)=
  ∫ω,aq (aD U V n m) (eX K n m t ag) (bX K n m) af ω f^2∂(ao (aD U V n m) _ _) :=by
 simp only[kb U V K n m ht aC]
 exact(bA (gU U V n m) ((bx (μ:=aD U V n m) (gb K n m _ _) (cz K n m) _
  hf).pow_const 2) :)
lemma A4 (K:ℝ) (n m:ℕ) {t af ag:ℝ} (ht:0≤t) (av:0≤af) {f:bB n m→ℝ} (hf:Measurable f) :
 ∫ω,ew U V K n m t af ag ω f^2∂(ck U V n m)=
  ∫ω,aq (aD U V n m) (ez K n m t af) (cy K n m) ag ω f^2∂(ao (aD U V n m) _ _) :=by
 simp only[gu U V K n m ht av]
 exact(bA (fY U V n m) ((bx (μ:=aD U V n m) (ga K n m _ _) (dO K n m) _
  hf).pow_const 2) :)
lemma oZ (K:ℝ) (n m:ℕ) {t af ag:ℝ} (ht:0≤t) (aC:0≤ag) :
 f8 U V K n m t af ag=
  (1/(n:ℝ))*∑i:Fin n,∫ω,ew U V K n m t af ag ω (λ θ=>bX K n m θ i)^2
   ∂(ck U V n m) :=by
 unfold f8 bH
 rw[one_div_mul_eq_div]
 congr 1
 exact GJ rfl λ i _=>(yX U V K n m ht aC ((GS i).comp
  (cz K n m))).symm
lemma io (K:ℝ) (n m:ℕ) {t af ag:ℝ} (ht:0≤t) (av:0≤af) (aC:0≤ag) :
 f8 U V K n m t af ag=(1/(n:ℝ))*∑i:Fin n,∫ω,aq (aD U V n m) (ez K n m t af)
  (cy K n m) ag ω (λ θ=>bX K n m θ i)^2∂(ao (aD U V n m) _ _) :=by
 rw[oZ U V K n m ht aC]
 congr 1
 exact GJ rfl λ i _=>A4 U V K n m ht av ((GS i).comp (cz K n m))
variable {K:ℝ} (hK:0≤K)
include hK
lemma r4 {n m:ℕ} (hn:0 < n) {t af ag:ℝ} (ht:0≤t) :
 0≤ sZ U V K n m t af ag∧sZ U V K n m t af ag≤((m:ℝ)/n)*K^4:=
 (wQ hK n m af ag).fbd ht hn (by
  rw[div_pow,Real.sq_sqrt n.cast_nonneg,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  push_cast
  field_simp)
lemma ep {n m:ℕ} (hn:0 < n) {t af ag:ℝ} (av:0≤af) :
 0≤f8 U V K n m t af ag∧f8 U V K n m t af ag≤K^2:=
 (uD hK n m t ag).fbd av hn (by
  rw[Fintype.card_fin]
  field_simp)
lemma fy {n m:ℕ} (hn:0 < n) {t af ag:ℝ} (aC:0≤ag) :
 0≤kg U V K n m t af ag∧kg U V K n m t af ag≤((m:ℝ)/n)*K^2:=
 (si hK n m t af).fbd aC hn (by
  rw[Fintype.card_fin]
  field_simp)
lemma oY {n m:ℕ} (hn:0 < n) {af ag:ℝ} (av:0≤af) (aC:0≤ag) :
 cJ U V K n m 0 af ag=fa U K af+((m:ℝ)/n)*fa V K ag:=by
 have h:=ta hK
 let W:ℝ→ℝ×(Empty→ℝ)×(Unit→ℝ)→ℝ→ℝ:=λ r ω x=>
  Gs (jx (λ _:ℝ=>Empty.elim) (λ x (_:Unit)=>cl K x) r x ω)
 let Z:El ℝ→ℝ→ℝ×(Empty→ℝ)×(Unit→ℝ)→ℝ:=λ P r ω=>∫x,W r ω x∂P
 let p:Fin n→jj n m→ℝ×(Empty→ℝ)×(Unit→ℝ) :=λ i ω=>
  (ω.1.1 i,Empty.elim,λ _=>ω.2.2.1 i)
 let q:Fin m→jj n m→ℝ×(Empty→ℝ)×(Unit→ℝ) :=λ i ω=>
  (ω.1.2 i,Empty.elim,λ _=>ω.2.2.2 i)
 have m1:∀i,qv (p i) (ck U V n m) (ao U Empty Unit) :=λ i=>
  BH (f:=λ θ:bB n m=>θ.1 i) (g:=λ q:uq n m=>q.2.1 i)
   ((He (λ _:Fin n=>U) i).comp G5)
   (((He (λ _:Fin n=>Gq 0 1) i).comp G5).comp
    G6)
 have m2:∀i,qv (q i) (ck U V n m) (ao V Empty Unit) :=λ i=>
  BH (f:=λ θ:bB n m=>θ.2 i) (g:=λ q:uq n m=>q.2.2 i)
   ((He (λ _:Fin m=>V) i).comp G6)
   (((He (λ _:Fin m=>Gq 0 1) i).comp G6).comp
    G6)
 have hZ:∀(P:El ℝ) [dP P] {r:ℝ},0≤ r→∀ω,Z P r ω≠0:=
  λ P _ r hr ω=>(gL (μ:=P) h.a h.b h.c h.d hr h.e h.f ω).ne'
 have e:∀ω,Gu (k7 U V K n m 0 af ag ω)=
  (∑i,Gu (Z U af (p i ω)))+∑j,Gu (Z V ag (q j ω)) :=λ ω=>by
  have e1:k7 U V K n m 0 af ag ω=(∏i,Z U af (p i ω))* ∏j,Z V ag (q j ω) :=by
   change _=(∏i,∫x,W af (p i ω) x∂U)* ∏j,∫x,W ag (q j ω) x∂V
   rw[←Hp λ i=>W af (p i ω),
    ←Hp λ j=>W ag (q j ω),←H9]
   refine GQ (GK _ λ θ=> ?_)
   simp[W,fD,jx,bX,cy,p,q,←Real.exp_sum,←Real.exp_add]
  rw[e1,Ju (Finset.prod_ne_zero_iff.2 λ i _=>hZ U av _)
   (Finset.prod_ne_zero_iff.2 λ i _=>hZ V aC _),Real.log_prod λ i _=>hZ U av _,
   Real.log_prod λ i _=>hZ V aC _]
 have i1:∀i,qu (λ ω=>Gu (Z U af (p i ω))) (ck U V n m) :=λ i=>
  (m1 i).integrable_comp_of_integrable (eI h.a h.b h.c h.d av h.e h.f)
 have i2:∀i,qu (λ ω=>Gu (Z V ag (q i ω))) (ck U V n m) :=λ i=>
  (m2 i).integrable_comp_of_integrable (eI h.a h.b h.c h.d aC h.e h.f)
 have v1:∀i,∫ω,Gu (Z U af (p i ω))∂(ck U V n m)=fa U K af:=λ i=>
  bA (g:=kq U _ _ af) (m1 i) (bS h.a h.b af)
 have v2:∀i,∫ω,Gu (Z V ag (q i ω))∂(ck U V n m)=fa V K ag:=λ i=>
  bA (g:=kq V _ _ ag) (m2 i) (bS h.a h.b ag)
 have r5:(n:ℝ)≠0:=Nat.cast_ne_zero.2 hn.ne'
 unfold cJ Fn
 simp only[e,integral_div]
 rw[GW (Hh _ λ i _=>i1 i) (Hh _ λ i _=>i2 i),
  integral_finsetSum _ λ i _=>i1 i,integral_finsetSum _ λ i _=>i2 i]
 simp only[v1,v2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 field_simp
section
variable (n m:ℕ) {t af ag:ℝ}
lemma lT (av:0≤af) (aC:0≤ag) :
 cJ U V K n m t af ag=gC (aD U V n m) (ip K n m af ag) (ej K n m) t/(n:ℝ) :=by
 unfold cJ gC
 simp only[sW U V K n m av aC,integral_div]
 rw[←bA (kK U V n m) (bS (μ:=aD U V n m) (ja K n m _ _) (e5 K n m) _)]
lemma ji (ht:0≤t) (aC:0≤ag) :
 cJ U V K n m t af ag=gC (aD U V n m) (eX K n m t ag) (bX K n m) af/(n:ℝ) :=by
 unfold cJ gC
 simp only[oz U V K n m ht aC,integral_div]
 rw[←bA (gU U V n m) (bS (μ:=aD U V n m) (gb K n m _ _) (cz K n m) _)]
lemma jh (ht:0≤t) (av:0≤af) :
 cJ U V K n m t af ag=gC (aD U V n m) (ez K n m t af) (cy K n m) ag/(n:ℝ) :=by
 unfold cJ gC
 simp only[oy U V K n m ht av,integral_div]
 rw[←bA (fY U V n m) (bS (μ:=aD U V n m) (ga K n m _ _) (dO K n m) _)]
lemma i9 (ht:0 < t) (av:0≤af) (aC:0≤ag) :
 HasDerivAt (λ s=>cJ U V K n m s af ag) (sZ U V K n m t af ag) t:=by
 simp only[lT U V hK n m av aC]
 exact((wQ hK n m af ag).hasD ht).div_const _
lemma ik (ht:0≤t) (av:0 < af) (aC:0≤ag) :
 HasDerivAt (λ s=>cJ U V K n m t s ag) (f8 U V K n m t af ag) af:=by
 simp only[ji U V hK n m ht aC]
 exact((uD hK n m t ag).hasD av).div_const _
lemma ij (ht:0≤t) (av:0≤af) (aC:0 < ag) :
 HasDerivAt (λ s=>cJ U V K n m t af s) (kg U V K n m t af ag) ag:=by
 simp only[jh U V hK n m ht av]
 exact((si hK n m t af).hasD aC).div_const _
lemma gG (ht:0≤t) (av:0 < af) (aC:0≤ag) :
 HasDerivAt (λ s=>f8 U V K n m t s ag) (qr U V K n m t af ag) af:=
 ((uD hK n m t ag).hasD2 av).div_const _
lemma gE (ht:0≤t) (av:0≤af) (aC:0 < ag) :
 HasDerivAt (λ s=>kg U V K n m t af s) (qn U V K n m t af ag) ag:=
 ((si hK n m t af).hasD2 aC).div_const _
lemma lG {af ag:ℝ} (av:0≤af) (aC:0≤ag) :
 ContinuousOn (λ s=>cJ U V K n m s af ag) (Set.Ici 0) :=by
 simp only[lT U V hK n m av aC]
 exact((wQ hK n m af ag).cont).div_const _
lemma lh {t ag:ℝ} (ht:0≤t) (aC:0≤ag) :
 ContinuousOn (λ s=>cJ U V K n m t s ag) (Set.Ici 0) :=by
 simp only[ji U V hK n m ht aC]
 exact((uD hK n m t ag).cont).div_const _
lemma lg {t af:ℝ} (ht:0≤t) (av:0≤af) :
 ContinuousOn (λ s=>cJ U V K n m t af s) (Set.Ici 0) :=by
 simp only[jh U V hK n m ht av]
 exact((si hK n m t af).cont).div_const _
lemma lV {t ag:ℝ} (ht:0≤t) (aC:0≤ag) :
 MonotoneOn (λ s=>f8 U V K n m t s ag) (Set.Ici 0) :=
 λ _ hs _ _ h=>GV ((uD hK n m t ag).mono hs h) (Nat.cast_nonneg n)
lemma lU {t af:ℝ} (ht:0≤t) (av:0≤af) :
 MonotoneOn (λ s=>kg U V K n m t af s) (Set.Ici 0) :=
 λ _ hs _ _ h=>GV ((si hK n m t af).mono hs h) (Nat.cast_nonneg n)
lemma qT {t af:ℝ} (ht:0≤t) (av:0≤af) :
 MonotoneOn (λ s=>f8 U V K n m t af s) (Set.Ici 0) :=by
 intro s₁ xB Eb zF wd
 have h:=si hK n m t af
 dsimp only
 rw[io U V K n m ht av xB,io U V K n m ht av zF]
 exact mul_le_mul_of_nonneg_left (G0 λ i _=>eu h.a h.b h.c h.d
  xB wd h.e h.f ((GS i).comp (cz K n m)) λ θ=>dT hK n m θ i)
  (by positivity)
lemma gF (ht:0≤t) (av:0≤af) (aC:0 < ag) :
 HasDerivAt (λ s=>f8 U V K n m t af s) (qo U V K n m t af ag) ag:=by
 have h:=si hK n m t af
 have hf:∀i,Measurable λ θ:bB n m=>bX K n m θ i:=λ i=>
  (GS i).comp (cz K n m)
 refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq ((HM (u:=Gy) λ i _=>
  h.intD (μ:=aD U V n m) aC (hf i) λ θ=>dT hK n m θ i).const_mul (1/(n:ℝ))) ?_) ?_
 ·filter_upwards [lt_mem_nhds aC] with s hs using io U V K n m ht av (le_of_lt hs)
 ·unfold qo A6
  congr 1
  refine GJ rfl λ i _=> ?_
  simp only[gu U V K n m ht av]
  exact(bA (fY U V n m) (h.gsqD_meas (μ:=aD U V n m) (hf i)) :).symm
lemma qU (ht:0≤t) (av:0≤af) (aC:0 < ag) :
 0≤qo U V K n m t af ag:=
 dn aC (qT U V hK n m ht av)
  (gF U V hK n m ht av aC)
end
lemma tU {n m:ℕ} (hn:0 < n) {iu jA af ag:ℝ}
 (q0:0≤ iu) (vy:0≤jA) (av:0≤af) (aC:0≤ag) :
 |cJ U V K n m iu af ag-cJ U V K n m jA af ag| ≤(((m:ℝ)/n)*K^4)* |iu-jA| :=
 eJ (by positivity) (lG U V hK n m av aC)
  (λ s hs=>i9 U V hK n m hs av aC)
  (λ s hs=>r4 U V hK hn hs.le) q0 vy
lemma sY {n m:ℕ} (hn:0 < n) {t af iQ ag:ℝ}
 (ht:0≤t) (av:0≤af) (vP:0≤ iQ) (aC:0≤ag) :
 |cJ U V K n m t af ag-cJ U V K n m t iQ ag| ≤K^2* |af-iQ| :=
 eJ (sq_nonneg K) (lh U V hK n m ht aC)
  (λ s hs=>ik U V hK n m ht hs aC)
  (λ s hs=>ep U V hK hn hs.le) av vP
lemma sX {n m:ℕ} (hn:0 < n) {t af ag kN:ℝ}
 (ht:0≤t) (av:0≤af) (aC:0≤ag) (yy:0≤kN) :
 |cJ U V K n m t af ag-cJ U V K n m t af kN| ≤(((m:ℝ)/n)*K^2)* |ag-kN| :=
 eJ (by positivity) (lg U V hK n m ht av)
  (λ s hs=>ij U V hK n m ht av hs)
  (λ s hs=>fy U V hK hn hs.le) aC yy
lemma mZ {n m:ℕ} (hn:0 < n) {t af ag:ℝ} (ht:0 < t) (av:0 < af) (aC:0 < ag) :
 sZ U V K n m t af ag-f8 U V K n m t af ag*kg U V K n m t af ag≤
  oc U V K n m t af ag:=by
 have r5:(0:ℝ) < n:=I2.2 hn
 have h1:=uD hK n m t ag
 have h2:=si hK n m t af
 have e2:∀ {f:bB n m→ℝ},Measurable f→_:=λ hf=>
  (yX U V K n m (af:=af) ht.le aC.le hf).symm.trans (A4 U V K n m ht.le av.le hf)
 have eT:∀ {f:bB n m→ℝ},Measurable f→_:=λ hf=>
  (yX U V K n m (af:=af) ht.le aC.le hf).symm.trans (Dk U V K n m av.le aC.le hf)
 have key:=h1.ov (μ:=aD U V n m) av.le (u:=λ i θ=>bX K n m θ i)
  (v:=λ j θ=>cy K n m θ j) h1.ev h2.ev (λ i θ=>dT hK n m θ i)
  (λ j θ=>fk hK n m θ j) (bH (aD U V n m) (eX K n m t ag) (bX K n m) af -
   bH (aD U V n m) (ez K n m t af) (cy K n m) ag)
 have aT:=GJ (s₁:=Gy) rfl λ(p:Fin n×Fin m) _=>
  eT (f:=λ θ=>bX K n m θ p.1*cy K n m θ p.2) ((h1.ev p.1).mul (h2.ev p.2))
 have e:∀p:Fin n×Fin m,(λ θ=>bX K n m θ p.1*cy K n m θ p.2)=
  λ θ=>√n*ej K n m θ p:=λ p=>by
  ext θ
  unfold ej bX cy
  rw[mul_div_cancel₀ _ (Iz.2 r5).ne']
 have a2:=GJ (s₁:=Gy) rfl λ j _=>e2 (h2.ev j)
 have a3:=GJ (s₁:=Gy) rfl λ(p:Fin m×Fin m) _=>
  e2 (f:=λ θ=>cy K n m θ p.1*cy K n m θ p.2) ((h2.ev p.1).mul (h2.ev p.2))
 rw[aT,a2,a3] at key
 simp only[e,bJ,mul_pow,Real.sq_sqrt r5.le,integral_const_mul,←Finset.mul_sum] at key
 have o1:=h1.ovv (μ:=aD U V n m) av
 have o2:=h2.ovv (μ:=aD U V n m) aC
 have g1:=xw (gU U V n m) (bL (μ:=aD U V n m) h1.a h1.b af) n
  (bH (aD U V n m) (eX K n m t ag) (bX K n m) af)
 have g2:=xw (fY U V n m) (bL (μ:=aD U V n m) h2.a h2.b ag) n
  (bH (aD U V n m) (ez K n m t af) (cy K n m) ag)
 have F2:∀ {T a b d1 d2 V1 V2 X Y:ℝ},2*(n*T)+2*(a-b)*(a-b)-(a-b)^2≤X+Y→
  X-a^2≤d1+V1→Y-b^2≤d2+V2→T/n-a/n*(b/n)≤
   1/2*(1/n*(d1/n)+1/n*(d2/n)+V1/(n:ℝ)^2+V2/(n:ℝ)^2) :=by
  intro T a b d1 d2 V1 V2 X Y k k1 k2
  rw[←HY,show 1/2*(1/n*(d1/n)+1/n*(d2/n)+V1/(n:ℝ)^2+V2/(n:ℝ)^2) -
   (T/n-a/n*(b/n))=(d1+d2+V1+V2-2*(n*T)+2*a*b)/(2*(n:ℝ)^2) by
    field_simp
    ring]
  exact div_nonneg (by nlinarith) (by positivity)
 unfold oc m6 m5 y0 yZ f8 kg
 rw[g1,g2]
 exact F2 key o1 o2
end RectModel
end OMA.FreeEnergyHJ.Rect
namespace OMA.FreeEnergyHJ.Rect
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_1802_07309
open OMA.FreeEnergyHJ OMA.FreeEnergyHJ.Channel Set
open scoped ENNReal NNReal BigOperators
section RectModel
abbrev R3:=ℝ×ℝ×ℝ
section GoodFamilies
def bl {Ω:Type*} [MeasurableSpace Ω] (N:Ω→ℝ) (B:Set (R3))
 (f:R3→Ω→ℝ) :Prop:=
 (∀ω,1≤N ω)∧(∀p∈B,Measurable (f p))∧(∀ω,ContinuousOn (λ p=>f p ω) B)∧
  ∃C:ℝ,0≤C∧∃k:ℕ,∀p∈B,∀ω, |f p ω| ≤C*N ω^k
variable {Ω Θ:Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] {N:Ω→ℝ} {B:Set (R3)}
 {f g:R3→Ω→ℝ}
lemma bl.mul (hf:bl N B f) (hg:bl N B g) :bl N B (λ p ω=>f p ω*g p ω) :=by
 obtain⟨hN,f1,f2,C,hC,k,f3⟩:=hf
 obtain⟨_,g1,g2,D,hD,l,g3⟩:=hg
 refine⟨hN,λ p hp=>(f1 p hp).mul (g1 p hp),λ ω=>(f2 ω).mul (g2 ω),C*D,
  by positivity,k+l,λ p hp ω=> ?_⟩
 rw[abs_mul]
 calc
  _≤(C*N ω^k)*(D*N ω^l) :=
   mul_le_mul (f3 p hp ω) (g3 p hp ω) (abs_nonneg _) ((abs_nonneg _).trans (f3 p hp ω))
  _= _:=by ring
lemma bl.add (hf:bl N B f) (hg:bl N B g) :bl N B (λ p ω=>f p ω+g p ω) :=by
 obtain⟨hN,f1,f2,C,hC,k,f3⟩:=hf
 obtain⟨_,g1,g2,D,hD,l,g3⟩:=hg
 refine⟨hN,λ p hp=>(f1 p hp).add (g1 p hp),λ ω=>(f2 ω).add (g2 ω),C+D,
  by positivity,k+l,λ p hp ω=> ?_⟩
 have h1:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hN ω) (Nat.le_add_right k l)) hC
 have h2:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hN ω) (Nat.le_add_left l k)) hD
 have h3:=abs_add_le (f p ω) (g p ω)
 linarith[f3 p hp ω,g3 p hp ω]
lemma bl.neg (hf:bl N B f) :bl N B (λ p ω=> -f p ω) :=by
 obtain⟨hN,f1,f2,C,hC,k,f3⟩:=hf
 exact⟨hN,λ p hp=>(f1 p hp).neg,λ ω=>(f2 ω).neg,C,hC,k,λ p hp ω=>by
  rw[abs_neg];exact f3 p hp ω⟩
lemma bl.sub (hf:bl N B f) (hg:bl N B g) :bl N B (λ p ω=>f p ω-g p ω) :=by
 simpa only[sub_eq_add_neg] using hf.add hg.neg
lemma bl.sq (hf:bl N B f) :bl N B (λ p ω=>f p ω^2) :=by
 simpa only[pow_two] using hf.mul hf
lemma bl.congr (hf:bl N B f) (h:∀p∈B,∀ω,g p ω=f p ω) :bl N B g:=by
 obtain⟨hN,f1,f2,C,hC,k,f3⟩:=hf
 exact⟨hN,λ p hp=>by rw[funext (h p hp)];exact f1 p hp,
  λ ω=>(f2 ω).congr λ p hp=>h p hp ω,C,hC,k,λ p hp ω=>by
   rw[h p hp];exact f3 p hp ω⟩
lemma bl.det (hN:∀ω,1≤N ω) (hB:IsCompact B) {c:R3→ℝ} (hc:ContinuousOn c B) :
 bl N B (λ p _=>c p) :=by
 obtain⟨C,hC⟩:=hB.exists_bound_of_continuousOn hc
 exact⟨hN,λ _ _=>GU,λ _=>hc,max C 0,Ho _ _,0,λ p hp ω=>by
  rw[pow_zero,mul_one];exact(hC p hp).trans (Hk _ _)⟩
lemma bl.rv (hN:∀ω,1≤N ω) {X:Ω→ℝ} (hX:Measurable X) {C:ℝ} (hC:0≤C) (k:ℕ)
 (h:∀ω, |X ω| ≤C*N ω^k) :bl N B (λ _=>X) :=
 ⟨hN,λ _ _=>hX,λ _=>continuousOn_const,C,hC,k,λ _ _=>h⟩
lemma bl.sum {κ:Type*} (s:Finset κ) (hN:∀ω,1≤N ω) {f:κ→R3→Ω→ℝ}
 (h:∀i,bl N B (f i)) :bl N B (λ p ω=>∑i∈s,f i p ω) :=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact⟨hN,λ _ _=>by simp,λ _=>by simp[continuousOn_const],0,Hd,0,by simp⟩
 | insert a s ha ih=>simpa only[Finset.sum_insert ha] using(h a).add ih
lemma bl.divc (hf:bl N B f) (c:ℝ) :bl N B (λ p ω=>f p ω/ c) :=by
 simpa only[div_eq_mul_inv] using hf.mul
  (bl.rv (X:=λ _=>c⁻¹) hf.1 GU (abs_nonneg c⁻¹) 0 (by simp))
lemma bl.integrable {P:El Ω} (hf:bl N B f) (hI:∀k:ℕ,qu (λ ω=>N ω^k) P)
 {p:R3} (hp:p∈B) :qu (f p) P:=by
 obtain⟨_,f1,_,C,_,k,f3⟩:=hf
 exact((hI k).const_mul C).mono' (f1 p hp).aestronglyMeasurable (GK _ λ ω=>f3 p hp ω)
lemma bl.integral {P:El Ω} (hf:bl N B f) (hI:∀k:ℕ,qu (λ ω=>N ω^k) P) :
 ContinuousOn (λ p=>∫ω,f p ω∂P) B:=by
 obtain⟨_,f1,f2,C,_,k,f3⟩:=hf
 exact continuousOn_of_dominated (λ p hp=>(f1 p hp).aestronglyMeasurable)
  (λ p hp=>GK _ λ ω=>f3 p hp ω) ((hI k).const_mul C) (GK _ f2)
variable {μ:El Θ} [dP μ] {H F:R3→Θ×Ω→ℝ}
lemma bl.exp_aux (hH:bl (λ q:Θ×Ω=>N q.2) B H) (hF:bl (λ q:Θ×Ω=>N q.2) B F) :
 (∀p∈B,Measurable λ ω=>∫θ,F p (θ,ω)*Gs (H p (θ,ω))∂μ)∧
 (∀ω,ContinuousOn (λ p=>∫θ,F p (θ,ω)*Gs (H p (θ,ω))∂μ) B)∧
 (∀p∈B,∀ω,qu (λ θ=>F p (θ,ω)*Gs (H p (θ,ω))) μ) :=by
 obtain⟨_,h1,h2,C,_,k,h3⟩:=hH
 obtain⟨_,f1,f2,D,_,l,f3⟩:=hF
 have hm:∀p∈B,Measurable λ q:Θ×Ω=>F p q*Gs (H p q) :=
  λ p hp=>(f1 p hp).mul (h1 p hp).exp
 have hb:∀p∈B,∀ω θ, ‖F p (θ,ω)*Gs (H p (θ,ω))‖ ≤
  D*N ω^l*Gs (C*N ω^k) :=λ p hp ω θ=>by
  rw[Real.norm_eq_abs,abs_mul,I3]
  exact mul_le_mul (f3 p hp (θ,ω)) (G1.mpr ((le_abs_self _).trans (h3 p hp (θ,ω))))
   (Real.exp_pos _).le ((abs_nonneg _).trans (f3 p hp (θ,ω)))
 have DR:∀p∈B,∀ω,AEStronglyMeasurable (λ θ=>F p (θ,ω)*Gs (H p (θ,ω))) μ:=
  λ p hp ω=>((hm p hp).comp Jk).aestronglyMeasurable
 exact⟨λ p hp=>(hm p hp).stronglyMeasurable.integral_prod_left'.measurable,
  λ ω=>continuousOn_of_dominated (λ p hp=>DR p hp ω) (λ p hp=>GK _ (hb p hp ω))
   (GN _) (GK _ λ θ=>(f2 (θ,ω)).mul (h2 (θ,ω)).rexp),
  λ p hp ω=>(GN _).mono' (DR p hp ω) (GK _ (hb p hp ω))⟩
lemma bl.Z_aux (hH:bl (λ q:Θ×Ω=>N q.2) B H) :
 (∀p∈B,Measurable λ ω=>∫θ,Gs (H p (θ,ω))∂μ)∧
 (∀ω,ContinuousOn (λ p=>∫θ,Gs (H p (θ,ω))∂μ) B)∧
 (∀p∈B,∀ω,qu (λ θ=>Gs (H p (θ,ω))) μ) :=by
 simpa only[one_mul] using hH.exp_aux (μ:=μ) (F:=λ _ _=>1)
  (bl.rv hH.1 GU HT 0 (by simp))
lemma bl.aq (hH:bl (λ q:Θ×Ω=>N q.2) B H) (hF:bl (λ q:Θ×Ω=>N q.2) B F) :
 bl N B (λ p ω=>(∫θ,F p (θ,ω)*Gs (H p (θ,ω))∂μ)/
  ∫θ,Gs (H p (θ,ω))∂μ) :=by
 obtain⟨eY⟩:=Ii μ
 obtain⟨z1,z2,z3⟩:=hH.Z_aux (μ:=μ)
 obtain⟨n1,n2,n3⟩:=hH.exp_aux (μ:=μ) hF
 have hN:∀ω,1≤N ω:=λ ω=>hH.1 (eY,ω)
 obtain⟨_,_,_,D,hD,l,f3⟩:=hF
 have hZ:∀p∈B,∀ω,0 < ∫θ,Gs (H p (θ,ω))∂μ:=λ p hp ω=>I6 (z3 p hp ω)
 refine⟨hN,λ p hp=>(n1 p hp).div (z1 p hp),
  λ ω=>(n2 ω).div (z2 ω) λ p hp=>(hZ p hp ω).ne',D,hD,l,λ p hp ω=> ?_⟩
 rw[abs_div,abs_of_pos (hZ p hp ω),IE (hZ p hp ω),←integral_const_mul]
 refine(abs_integral_le_integral_abs).trans (Hb (n3 p hp ω).abs ((z3 p hp ω).const_mul _) λ θ=> ?_)
 dsimp only
 rw[abs_mul,I3]
 exact mul_le_mul_of_nonneg_right (f3 p hp (θ,ω)) (Real.exp_pos _).le
lemma bl.log (hH:bl (λ q:Θ×Ω=>N q.2) B H) :
 bl N B (λ p ω=>Gu (∫θ,Gs (H p (θ,ω))∂μ)) :=by
 obtain⟨eY⟩:=Ii μ
 obtain⟨z1,z2,z3⟩:=hH.Z_aux (μ:=μ)
 obtain⟨hN,h1,_,C,hC,k,h3⟩:=hH
 refine⟨λ ω=>hN (eY,ω),λ p hp=>(z1 p hp).log,
  λ ω=>(z2 ω).log λ p hp=>(I6 (z3 p hp ω)).ne',C,hC,k,λ p hp ω=> ?_⟩
 have h:=og (μ:=μ) (oX:=λ θ=>H p (θ,ω)) (oW:=λ _=>0) (C₁:=C*N ω^k) (li:=0)
  (D:=C*N ω^k)
  ((h1 p hp).comp Jk) GU (λ θ=>h3 p hp (θ,ω)) (by simp)
  (λ θ=>by simpa using h3 p hp (θ,ω))
 simpa using h
end GoodFamilies
section RectGood
variable {n m:ℕ} {B:Set (R3)}
def nE (ω:jj n m) :ℝ:=
 1+(∑e, |ω.2.1 e|)+(∑i, |ω.2.2.1 i|)+∑j, |ω.2.2.2 j|
def nS (q:bB n m×jj n m) :ℝ:=nE q.2
lemma gS (ω:jj n m) :1≤nE ω:=by
 have h1:0≤∑e, |ω.2.1 e| :=by positivity
 have h2:0≤∑i, |ω.2.2.1 i| :=by positivity
 have h3:0≤∑j, |ω.2.2.2 j| :=by positivity
 unfold nE;linarith
lemma jo (ω:jj n m) :
 (∀e, |ω.2.1 e| ≤nE ω)∧(∀i, |ω.2.2.1 i| ≤nE ω)∧∀j, |ω.2.2.2 j| ≤nE ω:=by
 have h1:0≤∑e, |ω.2.1 e| :=by positivity
 have h2:0≤∑i, |ω.2.2.1 i| :=by positivity
 have h3:0≤∑j, |ω.2.2.2 j| :=by positivity
 unfold nE
 refine⟨λ e=> ?_,λ i=> ?_,λ j=> ?_⟩
 ·linarith[H5 (λ e _=>abs_nonneg (ω.2.1 e)) (Finset.mem_univ e)]
 ·linarith[H5 (λ e _=>abs_nonneg (ω.2.2.1 e)) (Finset.mem_univ i)]
 ·linarith[H5 (λ e _=>abs_nonneg (ω.2.2.2 e)) (Finset.mem_univ j)]
lemma rB (U V:El ℝ) [dP U] [dP V] (k:ℕ) :
 qu (λ ω:jj n m=>nE ω^k) (ck U V n m) :=by
 have aux:∀X Y:jj n m→ℝ,(∀ω,0≤X ω)→(∀ω,0≤Y ω)→Measurable X→Measurable Y→
  qu (λ ω=>X ω^k) (ck U V n m)→ qu (λ ω=>Y ω^k) (ck U V n m)→
  qu (λ ω=>(X ω+Y ω)^k) (ck U V n m) :=λ X Y hX hY mX mY iX iY=>
  ((iX.add iY).const_mul (2^(k-1))).mono' ((mX.add mY).pow_const k).aestronglyMeasurable
   (GK _ λ ω=>by
    rw[Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (add_nonneg (hX ω) (hY ω)) k)]
    exact add_pow_le (hX ω) (hY ω) k)
 have h1:=(kK U V n m).integrable_comp_of_integrable
  (aY (μ:=aD U V n m) (ι₀:=Fin n ⊕ Fin m) (ι:=Fin n×Fin m) k)
 have h2:=(gU U V n m).integrable_comp_of_integrable
  (aY (μ:=aD U V n m) (ι₀:=(Fin n×Fin m) ⊕ Fin m) (ι:=Fin n) k)
 have h3:=(fY U V n m).integrable_comp_of_integrable
  (aY (μ:=aD U V n m) (ι₀:=(Fin n×Fin m) ⊕ Fin n) (ι:=Fin m) k)
 have p1:∀ω:jj n m,0≤∑e, |ω.2.1 e| :=λ _=>by positivity
 have p2:∀ω:jj n m,0≤∑i, |ω.2.2.1 i| :=λ _=>by positivity
 have p3:∀ω:jj n m,0≤∑j, |ω.2.2.2 j| :=λ _=>by positivity
 have i1:=aux (λ _=>1) _ (λ _=>HT) p1 GU (by fun_prop)
  (by simp) h1
 have i2:=aux _ _ (λ ω=>add_nonneg HT (p1 ω)) p2 (by fun_prop) (by fun_prop) i1 h2
 exact aux _ _ (λ ω=>add_nonneg (add_nonneg HT (p1 ω)) (p2 ω)) p3 (by fun_prop) (by fun_prop) i2 h3
lemma lq {Ω κ:Type*} [MeasurableSpace Ω] [Fintype κ] {N:Ω→ℝ} (hN:∀ω,1≤N ω)
 (hB:IsCompact B) {c r:R3→ℝ} (hc:ContinuousOn c B) (hr:ContinuousOn r B)
 {φ o6 z:κ→Ω→ℝ} {M:ℝ} (hM:0≤M) (h1:∀e,Measurable (φ e)) (h2:∀e,Measurable (o6 e))
 (h3:∀e,Measurable (z e)) (b1:∀e ω, |φ e ω| ≤M) (b2:∀e ω, |o6 e ω| ≤M)
 (b3:∀e ω, |z e ω| ≤N ω) :
 bl N B (λ p ω=>∑e,(c p*φ e ω*z e ω+2*r p*φ e ω*o6 e ω-r p*φ e ω^2)) :=by
 refine bl.sum _ hN λ e=> ?_
 have g1:bl N B (λ _=>φ e) :=bl.rv hN (h1 e) hM 0 (by simpa using b1 e)
 have g2:bl N B (λ _=>o6 e) :=bl.rv hN (h2 e) hM 0 (by simpa using b2 e)
 have g3:bl N B (λ _=>z e) :=bl.rv hN (h3 e) HT 1 (by simpa using b3 e)
 exact((((bl.det hN hB hc).mul g1).mul g3).add
  (((bl.det hN hB (continuousOn_const.mul hr)).mul g1).mul g2)).sub ((bl.det hN hB hr).mul g1.sq)
variable (U V:El ℝ) [dP U] [dP V] {K:ℝ}
lemma tM (hK:0≤K) (hB:IsCompact B) :
 bl nS B (λ p q=>fD K n m p.1 p.2.1 p.2.2 q.1 q.2) :=by
 have hN:∀q:bB n m×jj n m,1≤nE q.2:=λ q=>gS q.2
 have m1:=e5 K n m
 have m2:=cz K n m
 have m3:=dO K n m
 refine((lq hN hB (c:=λ p=>√(2*p.1)) (r:=λ p=>p.1) (by fun_prop) (by fun_prop)
  (φ:=λ e q=>ej K n m q.1 e) (o6:=λ e q=>ej K n m q.2.1 e) (z:=λ e q=>q.2.2.1 e)
  (M:=K^2/√n) (by positivity) (by fun_prop) (by fun_prop) (by fun_prop)
  (λ e q=>iK hK n m _ e) (λ e q=>iK hK n m _ e) (λ e q=>(jo q.2).1 e)).add
  (lq hN hB (c:=λ p=>√(2*p.2.1)) (r:=λ p=>p.2.1) (by fun_prop) (by fun_prop)
  (φ:=λ e q=>bX K n m q.1 e) (o6:=λ e q=>bX K n m q.2.1 e) (z:=λ e q=>q.2.2.2.1 e)
  (M:=K) hK (by fun_prop) (by fun_prop) (by fun_prop)
  (λ e q=>dT hK n m _ e) (λ e q=>dT hK n m _ e) (λ e q=>(jo q.2).2.1 e))).add
  (lq hN hB (c:=λ p=>√(2*p.2.2)) (r:=λ p=>p.2.2) (by fun_prop) (by fun_prop)
  (φ:=λ e q=>cy K n m q.1 e) (o6:=λ e q=>cy K n m q.2.1 e) (z:=λ e q=>q.2.2.2.2 e)
  (M:=K) hK (by fun_prop) (by fun_prop) (by fun_prop)
  (λ e q=>fk hK n m _ e) (λ e q=>fk hK n m _ e) (λ e q=>(jo q.2).2.2 e))
lemma fK (hK:0≤K) (hB:IsCompact B) {F:R3→bB n m→jj n m→ℝ}
 (hF:bl nS B (λ p q=>F p q.1 q.2)) :
 bl nE B (λ p ω=>ew U V K n m p.1 p.2.1 p.2.2 ω (λ θ=>F p θ ω)) :=
 (tM hK hB).aq (μ:=aD U V n m) hF
lemma tN (hK:0≤K) (hB:IsCompact B) :
 bl nE B (λ p ω=>Fn U V K n m p.1 p.2.1 p.2.2 ω) :=by
 refine(((tM hK hB).log (μ:=aD U V n m)).mul
  (bl.det gS hB (c:=λ _=>(n:ℝ)⁻¹) continuousOn_const)).congr λ p _ ω=> ?_
 unfold Fn k7;rw[div_eq_mul_inv]
lemma nP {ι₀ ι:Type*} [Fintype ι₀] [Fintype ι] (hK:0≤K) (hB:IsCompact B)
 {v:jj n m→bB n m×(ι₀→ℝ)×(ι→ℝ)} {b:R3→bB n m→ι₀→ℝ}
 {φ:bB n m→ι→ℝ} {r:R3→ℝ} (hv:Measurable v) (Dx:∀ω,(v ω).1=ω.1)
 (BT:∀ω e, |(v ω).2.2 e| ≤nE ω) (bd:Measurable φ) {M:ℝ} (hM:0≤M) (hb:∀θ e, |φ θ e| ≤M)
 (hr:ContinuousOn r B) (DG:∀p∈B,0 < r p)
 (hG:∀p∈B,∀ω f,aq (aD U V n m) (b p) φ (r p) (v ω) f=
  ew U V K n m p.1 p.2.1 p.2.2 ω f) :
 bl nS B (λ p q=>c5 φ (r p) q.1 (v q.2))∧
 bl nE B (λ p ω=>cw (aD U V n m) (b p) φ (r p) (v ω))∧
 bl nE B (λ p ω=>fv (aD U V n m) (b p) φ (r p) (v ω)) :=by
 have hs:∀p∈B,√(2*r p)≠0:=λ p hp=>(Iz.mpr (by linarith[DG p hp])).ne'
 have DB:ContinuousOn (λ p=>√(2*r p)) B:=(continuousOn_const.mul hr).sqrt
 have hN:∀q:bB n m×jj n m,1≤nE q.2:=λ q=>gS q.2
 have g0:bl nS B (λ p q=>c5 φ (r p) q.1 (v q.2)) :=by
  refine(lq hN hB (c:=λ p=>(√(2*r p))⁻¹) (r:=λ _=>1) (DB.inv₀ hs)
   continuousOn_const (φ:=λ e q=>φ q.1 e) (o6:=λ e q=>φ q.2.1 e)
   (z:=λ e q=>(v q.2).2.2 e) hM (by fun_prop) (by fun_prop) (by fun_prop) (λ e q=>hb _ e)
   (λ e q=>hb _ e) (λ e q=>BT q.2 e)).congr λ p _ q=> ?_
  unfold c5
  refine GJ rfl λ e _=> ?_
  rw[Dx];ring
 have g1:bl nE B (λ p ω=>cw (aD U V n m) (b p) φ (r p) (v ω)) :=
  (fK U V hK hB g0).congr λ p hp ω=>hG p hp ω _
 refine⟨g0,g1,?_⟩
 refine(((fK U V hK hB (F:=λ p θ ω=>c5 φ (r p) θ (v ω)^2) g0.sq).sub g1.sq).sub
  ((bl.det gS hB (c:=λ p=>1/(2*r p*√(2*r p)))
   (continuousOn_const.div ((continuousOn_const.mul hr).mul DB)
    λ p hp=>mul_ne_zero (by linarith[DG p hp]) (hs p hp))).mul
   (bl.sum Gy gS λ e=>
    (bl.rv gS (X:=λ ω=>(v ω).2.2 e) (by fun_prop) HT 1 (by simpa using λ ω=>BT ω e)).mul
     (fK U V hK hB (F:=λ _ θ _=>φ θ e)
      (bl.rv hN (by fun_prop) hM 0 (by simpa using λ(q:bB n m) (_:jj n m)=>hb q e)))))).congr
  λ p hp ω=> ?_
 unfold fv
 simp only[hG p hp ω]
end RectGood
section Concentration
lemma kW {ι:Type*} [Fintype ι] [DecidableEq ι] (ν:El ℝ) [dP ν]
 {f:(ι→ℝ)→ℝ} (hf:Measurable f) (fT:qu (λ x=>f x^2) (GG λ _:ι=>ν))
 {g:ℝ→ℝ} (hg:MemLp g 2 ν) {L D:ℝ} (hD:∫x,∫z,(g x-g z)^2∂ν∂ν≤2*D)
 (h:∀x i z, |f x-f (Gv x i z)| ≤L* |g (x i)-g z|) :
 ∫x,(f x-∫y,f y∂(GG λ _:ι=>ν))^2∂(GG λ _:ι=>ν)≤
  GI ι*(L^2*D) :=by
 have key:∀i:ι,∫x,∫z,(f x-f (Gv x i z))^2∂ν∂(GG λ _:ι=>ν)≤
  L^2*(2*D) :=λ i=>by
  have tC:qu (λ q:ℝ×ℝ=>(g q.1-g q.2)^2) (ν.prod ν) :=
   ((hg.comp_measurePreserving G5).sub
    (hg.comp_measurePreserving G6)).integrable_sq
  have h1:=tC.integral_prod_left
  have mp:=He (λ _:ι=>ν) i
  have e:=integral_map (φ:=λ x:ι→ℝ=>x i) mp.measurable.aemeasurable
   (f:=λ x=>∫z,(g x-g z)^2∂ν) (by rw[mp.map_eq];exact h1.aestronglyMeasurable)
  rw[mp.map_eq] at e
  calc
   _≤∫x,L^2*∫z,(g (x i)-g z)^2∂ν∂(GG λ _:ι=>ν) :=by
    refine HN (GK _ λ x=>Hq λ z=>sq_nonneg _)
     ((mp.integrable_comp_of_integrable h1).const_mul _) ?_
    filter_upwards [mp.quasiMeasurePreserving.ae tC.prod_right_ae] with x hx
    rw[←integral_const_mul]
    refine HN (GK _ λ z=>sq_nonneg _) (hx.const_mul _)
     (GK _ λ z=> ?_)
    have:=Hr (abs_nonneg _) (h x i z) 2
    rwa [sq_abs,mul_pow,sq_abs] at this
   _≤_:=by
    rw[integral_const_mul,←e]
    exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)
 refine(p0 (λ _=>ν) f hf fT).trans ?_
 have hs:=G0 λ i (_:i∈Gy)=>key i
 rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
 linarith
lemma gg {ι:Type*} [Fintype ι] [DecidableEq ι] (g:ℝ→ℝ) (x:ι→ℝ) (i:ι) (z:ℝ) :
 ∑k, |g (x k)-g (Gv x i z k)| = |g (x i)-g z| :=by
 rw[Finset.sum_eq_single i (λ k _ hk=>by simp[Function.update_of_ne hk]) (by simp)]
 simp
lemma qh {κ:Type*} [Fintype κ] {φ a b z z' :κ→ℝ} {r R M:ℝ} (hr:0≤ r) (hR:r≤R)
 (bd:∀e, |φ e| ≤M) :
 |(∑e,(√(2*r)*φ e*z e+2*r*φ e*a e-r*φ e^2)) -
  ∑e,(√(2*r)*φ e*z' e+2*r*φ e*b e-r*φ e^2)| ≤
 √(2*R)*M*(∑e, |z e-z' e|)+2*R*M*∑e, |a e-b e| :=by
 rw[←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
 refine(IB _ _).trans (G0 λ e _=> ?_)
 have h1:√(2*r)*φ e*z e+2*r*φ e*a e-r*φ e^2 -
  (√(2*r)*φ e*z' e+2*r*φ e*b e-r*φ e^2)=
  √(2*r)*φ e*(z e-z' e)+2*r*φ e*(a e-b e) :=by ring
 rw[h1]
 refine(abs_add_le _ _).trans (HP ?_ ?_)
 ·rw[abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (IA (by linarith)) (bd e) (abs_nonneg _)
   (Real.sqrt_nonneg _)) (abs_nonneg _)
 ·rw[abs_mul,abs_mul,abs_of_nonneg (by linarith:0≤2*r)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (bd e) (abs_nonneg _) (by linarith)) (abs_nonneg _)
lemma wS {K:ℝ} (hK:0≤K) (n m:ℕ) (θ o0:bB n m) :
 ∑e, |ej K n m θ e-ej K n m o0 e| ≤
  K/√n*(m*(∑i, |bX K n m θ i-bX K n m o0 i|)+
   n*∑j, |cy K n m θ j-cy K n m o0 j|) :=by
 have h:∀i j, |ej K n m θ (i,j)-ej K n m o0 (i,j)| ≤
  K/√n*(|bX K n m θ i-bX K n m o0 i| + |cy K n m θ j-cy K n m o0 j|) :=λ i j=>by
  have h1:ej K n m θ (i,j)-ej K n m o0 (i,j)=
   ((bX K n m θ i-bX K n m o0 i)*cy K n m θ j+
    bX K n m o0 i*(cy K n m θ j-cy K n m o0 j))/√n:=by
   unfold ej bX cy;ring
  rw[h1,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_mul_eq_mul_div]
  refine GV ((abs_add_le _ _).trans ?_) (Real.sqrt_nonneg _)
  rw[abs_mul,abs_mul]
  nlinarith[mul_le_mul_of_nonneg_left (fk hK n m θ j) (abs_nonneg (bX K n m θ i-bX K n m o0 i)),
   mul_le_mul_of_nonneg_right (dT hK n m o0 i) (abs_nonneg (cy K n m θ j-cy K n m o0 j))]
 rw[Fintype.sum_prod_type]
 refine(G0 λ i _=>G0 λ j _=>h i j).trans (HU ?_)
 simp only[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  nsmul_eq_mul]
variable (U V:El ℝ) [dP U] [dP V] {K:ℝ}
lemma y8 (hK:0≤K) {n m:ℕ} (hn:0 < n) {T S A t af ag:ℝ} (vM:(m:ℝ)/n≤A)
 (ht:0 < t∧t≤T) (av:0 < af∧af≤S) (aC:0 < ag∧ag≤S) (ω kh:jj n m) :
 |Fn U V K n m t af ag ω-Fn U V K n m t af ag kh| ≤
  (√(2*T)*(K^2/√n)*(∑e, |ω.2.1 e-kh.2.1 e|)+
   √(2*S)*K*(∑i, |ω.2.2.1 i-kh.2.2.1 i|)+
   √(2*S)*K*(∑j, |ω.2.2.2 j-kh.2.2.2 j|)+
   (2*T*K^3*A+2*S*K)*(∑i, |bX K n m ω.1 i-bX K n m kh.1 i|)+
   (2*T*K^3+2*S*K)*∑j, |cy K n m ω.1 j-cy K n m kh.1 j|)/n:=by
 have r5:(0:ℝ) < n:=I2.mpr hn
 obtain⟨_,h1,_,C,_,k,h3⟩:=tM (n:=n) (m:=m) hK (isCompact_singleton (x:=(t,af,ag)))
 have hm:Measurable (λ q:bB n m×jj n m=>fD K n m t af ag q.1 q.2) :=h1 (t,af,ag) rfl
 have z6:∀ω,Measurable (λ θ=>fD K n m t af ag θ ω) :=λ ω=>by
  have h:=hm.comp (Jk (y:=ω))
  exact h
 have hb:∀θ ω, |fD K n m t af ag θ ω| ≤C*nE ω^k:=λ θ ω=>h3 (t,af,ag) rfl (θ,ω)
 have Ea:∀a b c a' b' c' :ℝ, |a+b+c-(a'+b'+c')| ≤ |a-a'| + |b-b'| + |c-c'| :=
  λ a b c a' b' c'=>by
   have h:=abs_add_three (a-a') (b-b') (c-c')
   rwa [show a-a'+(b-b')+(c-c')=a+b+c-(a'+b'+c') by ring] at h
 unfold Fn
 rw[←sub_div,abs_div,abs_of_pos r5]
 refine GV (og (μ:=aD U V n m) (oX:=λ θ=>fD K n m t af ag θ ω)
  (oW:=λ θ=>fD K n m t af ag θ kh) (z6 ω) (z6 kh)
  (λ θ=>hb θ ω) (λ θ=>hb θ kh) λ θ=> ?_) r5.le
 have c1:=qh (φ:=ej K n m θ) (a:=ej K n m ω.1) (b:=ej K n m kh.1) (z:=ω.2.1) (z' :=kh.2.1)
  ht.1.le ht.2 (iK hK n m θ)
 have c2:=qh (φ:=bX K n m θ) (a:=bX K n m ω.1) (b:=bX K n m kh.1) (z:=ω.2.2.1) (z' :=kh.2.2.1)
  av.1.le av.2 (dT hK n m θ)
 have c3:=qh (φ:=cy K n m θ) (a:=cy K n m ω.1) (b:=cy K n m kh.1) (z:=ω.2.2.2) (z' :=kh.2.2.2)
  aC.1.le aC.2 (fk hK n m θ)
 have hT:0≤T:=ht.1.le.trans ht.2
 have p1:0≤∑i, |bX K n m ω.1 i-bX K n m kh.1 i| :=by positivity
 have c4:2*T*(K^2/√n)*(∑e, |ej K n m ω.1 e-ej K n m kh.1 e|)≤
  2*T*K^3*A*(∑i, |bX K n m ω.1 i-bX K n m kh.1 i|)+
  2*T*K^3*∑j, |cy K n m ω.1 j-cy K n m kh.1 j| :=by
  refine(mul_le_mul_of_nonneg_left (wS hK n m ω.1 kh.1) (by positivity)).trans ?_
  have e:2*T*(K^2/√n)*(K/√n*(m*(∑i, |bX K n m ω.1 i-bX K n m kh.1 i|)+
   n*∑j, |cy K n m ω.1 j-cy K n m kh.1 j|))=
   2*T*K^3*(m/n)*(∑i, |bX K n m ω.1 i-bX K n m kh.1 i|)+
   2*T*K^3*∑j, |cy K n m ω.1 j-cy K n m kh.1 j| :=by
   generalize ∑i, |bX K n m ω.1 i-bX K n m kh.1 i| =a
   generalize ∑j, |cy K n m ω.1 j-cy K n m kh.1 j| =b
   field_simp
   rw[Real.sq_sqrt r5.le]
   try ring
  rw[e]
  have:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vM (by positivity:0≤2*T*K^3)) p1
  linarith
 unfold fD
 refine((Ea _ _ _ _ _ _).trans (HP (HP c1 c2) c3)).trans ?_
 linarith
lemma wM (hK:0≤K) {n m:ℕ} {f:jj n m→ℝ} (hf:Measurable f)
 (fT:qu (λ ω=>f ω^2) (ck U V n m)) {lW lZ l₁ l₂:ℝ}
 (hL:∀ω kh:jj n m, |f ω-f kh| ≤lW*(∑e, |ω.2.1 e-kh.2.1 e|)+lZ*(∑i, |ω.2.2.1 i-kh.2.2.1 i|)+
  lZ*(∑j, |ω.2.2.2 j-kh.2.2.2 j|)+l₁*(∑i, |cl K (ω.1.1 i)-cl K (kh.1.1 i)|)+
  l₂*∑j, |cl K (ω.1.2 j)-cl K (kh.1.2 j)|) :
 ∫ω,(f ω-∫kh,f kh∂(ck U V n m))^2∂(ck U V n m)≤
  (n*(l₁^2*(2*K^2))+m*(l₂^2*(2*K^2)))+
   ((n*m:ℕ)*(lW^2*1)+(n*(lZ^2*1)+m*(lZ^2*1))) :=by
 have vf:MemLp (id:ℝ→ℝ) 2 (Gq 0 1) :=memLp_id_gaussianReal 2
 have Da:∫x,∫z,(id x-id z)^2∂(Gq 0 1)∂(Gq 0 1)≤2*1:=by
  simpa using iz.le
 have qx:∀(P:El ℝ) [dP P],MemLp (cl K) 2 P:=λ P _=>
  MemLp.of_bound (fP K).aestronglyMeasurable K (GK _ (e8 hK))
 have D6:∀(P:El ℝ) [dP P],∫x,∫z,(cl K x-cl K z)^2∂P∂P≤2*(2*K^2) :=λ P _=>by
  have hb:∀x z, ‖(cl K x-cl K z)^2‖ ≤2*(2*K^2) :=λ x z=>by
   rw[Real.norm_eq_abs,abs_pow]
   have h1:=Hr (abs_nonneg _) ((abs_sub (cl K x) (cl K z)).trans
    (HP (e8 hK x) (e8 hK z))) 2
   linarith
  have h1:∀x, ‖∫z,(cl K x-cl K z)^2∂P‖ ≤2*(2*K^2) :=λ x=>by
   simpa using norm_integral_le_of_norm_le_const (μ:=P) (GK _ (hb x))
  exact(le_abs_self _).trans (by simpa using norm_integral_le_of_norm_le_const (μ:=P) (GK _ h1))
 have hs:=λ {ι:Type} [Fintype ι] [DecidableEq ι] (x:ι→ℝ) i z=>gg (λ x=>x) x i z
 refine iC (μ:=aD U V n m) (ν:=kJ n m) hf fT ?_ ?_
 ·filter_upwards [fT.prod_left_ae] with w hw
  refine iC (f:=λ θ=>f (θ,w)) (hf.comp (by fun_prop)) hw ?_ ?_
  ·filter_upwards [hw.prod_left_ae] with v hv
   have h:=kW U (f:=λ u=>f ((u,v),w)) (hf.comp (by fun_prop)) hv (qx U) (L:=l₁) (D6 U)
    λ u i z=>(hL _ _).trans (HU (by simp[gg]))
   rwa [Fintype.card_fin] at h
  ·filter_upwards [hw.prod_right_ae] with u hu
   have h:=kW V (f:=λ v=>f ((u,v),w)) (hf.comp (by fun_prop)) hu (qx V) (L:=l₂) (D6 V)
    λ v i z=>(hL _ _).trans (HU (by simp[gg]))
   rwa [Fintype.card_fin] at h
 ·filter_upwards [fT.prod_right_ae] with θ wE
  refine iC (f:=λ w=>f (θ,w)) (hf.comp (by fun_prop)) wE ?_ ?_
  ·filter_upwards [wE.prod_left_ae] with z hz
   have h:=kW (Gq 0 1) (f:=λ w=>f (θ,w,z)) (hf.comp (by fun_prop)) hz vf (L:=lW) Da
    λ w i z=>(hL _ _).trans (HU (by simp[hs]))
   rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  ·filter_upwards [wE.prod_right_ae] with w hw
   refine iC (f:=λ z=>f (θ,w,z)) (hf.comp (by fun_prop)) hw ?_ ?_
   ·filter_upwards [hw.prod_left_ae] with z2 hz
    have h:=kW (Gq 0 1) (f:=λ z1=>f (θ,w,z1,z2)) (hf.comp (by fun_prop)) hz vf (L:=lZ) Da
     λ w i z=>(hL _ _).trans (HU (by simp[hs]))
    rwa [Fintype.card_fin] at h
   ·filter_upwards [hw.prod_right_ae] with z1 hz
    have h:=kW (Gq 0 1) (f:=λ z2=>f (θ,w,z1,z2)) (hf.comp (by fun_prop)) hz vf (L:=lZ) Da
     λ w i z=>(hL _ _).trans (HU (by simp[hs]))
    rwa [Fintype.card_fin] at h
lemma uw (hK:0≤K) {T S A:ℝ} (hT:0≤T) (hS:0≤S) (hA:0≤A) :
 ∃C,0≤C∧∀(n m:ℕ),0 < n→(m:ℝ)/n≤A→∀t af ag:ℝ,(0 < t∧t≤T)→(0 < af∧af≤S)→
  (0 < ag∧ag≤S)→
  ∫ω,(Fn U V K n m t af ag ω-cJ U V K n m t af ag)^2∂(ck U V n m)≤C/n:=by
 obtain⟨a₁,AF⟩:∃a,a=2*T*K^3*A+2*S*K:=⟨_,rfl⟩
 obtain⟨a₂,AB⟩:∃a,a=2*T*K^3+2*S*K:=⟨_,rfl⟩
 refine⟨a₁^2*(2*K^2)+2*S*K^2+A*(a₂^2*(2*K^2)+2*T*K^4+2*S*K^2),
  by positivity,λ n m hn vM t af ag ht av aC=> ?_⟩
 have r5:(0:ℝ) < n:=I2.mpr hn
 have hg:=tN (n:=n) (m:=m) U V hK (isCompact_singleton (x:=(t,af,ag)))
 have hL:=y8 U V hK hn vM ht av aC
 rw[←AF,←AB] at hL
 refine(wM U V hK (hg.2.1 _ rfl) (hg.sq.integrable (rB U V) rfl)
  (lW:=√(2*T)*(K^2/√n)/n) (lZ:=√(2*S)*K/n) (l₁:=a₁/n) (l₂:=a₂/n)
  λ ω kh=>(hL ω kh).trans (HU (by unfold bX cy;ring))).trans ?_
 have e1:(√(2*T)*(K^2/√n)/n)^2=2*T*K^4/n/n^2:=by
  rw[div_pow,mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt r5.le];ring
 have e2:(√(2*S)*K/n)^2=2*S*K^2/n^2:=by
  rw[div_pow,mul_pow,Real.sq_sqrt (by positivity)]
 rw[e1,e2,Nat.cast_mul]
 have eP:(m:ℝ)/n*(a₂^2*(2*K^2)+2*T*K^4+2*S*K^2)≤
  A*(a₂^2*(2*K^2)+2*T*K^4+2*S*K^2) :=mul_le_mul_of_nonneg_right vM (by positivity)
 refine Ix (HU ?_) (GV
  (HP (le_refl (a₁^2*(2*K^2)+2*S*K^2)) eP) r5.le)
 field_simp
 ring
end Concentration
section ResBound
lemma jg (ι:Type*) [Fintype ι] :
 ∫z:ι→ℝ,(∑i, |z i|)^2∂(bt ι)≤(GI ι:ℝ)^2:=by
 have mp:∀i:ι,qv (λ z:ι→ℝ=>z i) (bt ι) (Gq 0 1) :=λ i=>
  He (λ _=>Gq 0 1) i
 have tC:∀i:ι,qu (λ z:ι→ℝ=>z i^2) (bt ι) :=λ i=>
  (mp i).integrable_comp_of_integrable (dU 2)
 have lO:∀i:ι,∫z:ι→ℝ,z i^2∂(bt ι)=1:=λ i=>by
  rw[bA (mp i) (g:=λ x=>x^2) (by fun_prop)]
  have hv:=variance_id_gaussianReal (μ:=0) (v:=1)
  rw[variance_eq_integral (by fun_prop)] at hv
  simpa using hv
 calc
  _≤∫z:ι→ℝ,((GI ι:ℝ)*∑i,z i^2)∂(bt ι) :=
   Hb (b8 2)
    ((Hh _ λ i _=>tC i).const_mul _) λ z=>by
     simpa[sq_abs] using sq_sum_le_card_mul_sum_sq (s:=Gy) (f:=λ i=> |z i|)
  _= _:=by
   rw[integral_const_mul,integral_finsetSum _ λ i _=>tC i]
   simp_rw [lO]
   simp[sq]
lemma rg {Ω Θ ι₀ ι:Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype ι₀] [Fintype ι]
 [DecidableEq ι] {P:El Ω} [dP P] {μ:El Θ} [dP μ]
 {v:Ω→Θ×(ι₀→ℝ)×(ι→ℝ)} (hv:qv v P (ao μ ι₀ ι))
 {b:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (xO:Measurable b) (aw:Measurable φ) {MB K:ℝ} (b9:0≤MB)
 (hK:0≤K) (hb:∀θ e, |b θ e| ≤MB) (bd:∀θ e, |φ θ e| ≤K) {n:ℕ} (hn:0 < n)
 {η S V A L:ℝ} (f4:0 < η) (ce:η≤S) (Gg:0≤V) (hL:0≤L)
 (hA:(GI ι:ℝ)/n≤A) (oq:MonotoneOn (λ x=>bH μ b φ x/n) (Ici 0))
 (uS:∀x∈Icc (η/2) (S+η/2),0≤bH μ b φ x/n∧bH μ b φ x/n≤L)
 (hV:∀x∈Icc (η/2) (S+η/2),
  qu (λ ω=>(kq μ b φ x (v ω)/n-gC μ b φ x/n)^2) P∧
  ∫ω,(kq μ b φ x (v ω)/n-gC μ b φ x/n)^2∂P≤V/n)
 (Fl:∀h∈Icc η S,qu (λ ω=>(cw μ b φ h (v ω)/n-bH μ b φ h/n)^2) P)
 (hI:IntervalIntegrable (λ h=>∫ω,(cw μ b φ h (v ω)/n-bH μ b φ h/n)^2∂P) volume η S) :
 ∫h in η..S,∫ω,(cw μ b φ h (v ω)/n-bH μ b φ h/n)^2∂P≤
  (216*(S-η)*V/η^2+3*(S-η)*(K/(η*√η)*A)^2*(η/2)^2+3*L^2*η)/
   √(√n) :=by
 have r5:(0:ℝ) < n:=I2.mpr hn
 have ve:1≤√n:=Jp.mpr (Nat.one_le_cast.mpr hn)
 have DI:1≤√(√n) :=Jp.mpr ve
 have EH:√(√n)^4=n:=by
  rw[show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (by linarith),Real.sq_sqrt r5.le]
 set q:=√(√n)
 have zd:0 < q:=by linarith
 set c:=K/(η*√η)
 have hc:0≤ c:=by positivity
 have hd:∀ω,∀x∈Icc (η/2) (S+η/2),
  HasDerivAt (λ x=>cw μ b φ x (v ω)/n+c*((∑i, |(v ω).2.2 i|)/n)*x)
   (fv μ b φ x (v ω)/n+c*((∑i, |(v ω).2.2 i|)/n)) x:=λ ω x hx=>
  ((g5 xO aw b9 hK (by linarith[hx.1]) hb bd (v ω)).div_const _).add
   (by simpa using(Hx x).const_mul (c*((∑i, |(v ω).2.2 i|)/n)))
 have yj:∀ω,∀x∈Icc (η/2) (S+η/2),
  0≤fv μ b φ x (v ω)/n+c*((∑i, |(v ω).2.2 i|)/n) :=λ ω x hx=>by
  have DY:=uV (μ:=μ) xO aw b9 hK (by linarith[hx.1]) hb bd (v ω) (r:=x)
  have CB:η*√η≤2*x*√(2*x) :=
   mul_le_mul (by linarith[hx.1]) (IA (by linarith[hx.1])) (Real.sqrt_nonneg _)
    (by linarith[hx.1])
  have w9:K/(2*x*√(2*x))≤ c:=
   div_le_div_of_nonneg_left hK (mul_pos f4 (Iz.mpr f4)) CB
  have yk:=mul_le_mul_of_nonneg_right w9 (Hi λ i (_:i∈Gy)=>
   abs_nonneg ((v ω).2.2 i))
  rw[←mul_div_assoc,←add_div]
  exact div_nonneg (by linarith) r5.le
 have FY:qu (λ ω=>(c*((∑i, |(v ω).2.2 i|)/n))^2) P∧
  ∫ω,(c*((∑i, |(v ω).2.2 i|)/n))^2∂P≤(c*A)^2:=by
  have mp:qv (λ ω=>(v ω).2.2) P (bt ι) :=
   (G6.comp G6).comp hv
  have e:(λ ω=>(c*((∑i, |(v ω).2.2 i|)/n))^2)=λ ω=>(c/n)^2*(∑i, |(v ω).2.2 i|)^2:=by
   ext ω;ring
  rw[e]
  refine⟨(mp.integrable_comp_of_integrable (b8 2)).const_mul _,?_⟩
  rw[integral_const_mul,bA mp (g:=λ z=>(∑i, |z i|)^2) (by fun_prop)]
  refine(mul_le_mul_of_nonneg_left (jg ι) (sq_nonneg _)).trans ?_
  rw[←mul_pow,div_mul_eq_mul_div,mul_div_assoc]
  exact Hr (by positivity) (mul_le_mul_of_nonneg_left hA hc) 2
 have jr:0 < η/2/q:=by positivity
 have h:=ix (P:=P) (F:=λ ω x=>kq μ b φ x (v ω)/n)
  (dF:=λ ω x=>cw μ b φ x (v ω)/n) (cJ:=λ x=>gC μ b φ x/n)
  (cH:=λ x=>bH μ b φ x/n) (A:=λ ω=>c*((∑i, |(v ω).2.2 i|)/n)) f4 ce jr
  (div_le_self (by linarith) DI) hL (λ ω=>by positivity)
  (λ ω x hx=>(iT xO aw b9 hK (by linarith[hx.1]) hb bd (v ω)).div_const _)
  (λ ω=>monotoneOn_of_deriv_nonneg (convex_Icc _ _)
   (λ x hx=>(hd ω x hx).continuousAt.continuousWithinAt)
   (λ x hx=>(hd ω x (interior_subset hx)).differentiableAt.differentiableWithinAt)
   (λ x hx=>by rw[(hd ω x (interior_subset hx)).deriv];exact yj ω x (interior_subset hx)))
  (λ x hx=>(g4 xO aw b9 hK (by linarith[hx.1]) hb bd).div_const _)
  (oq.mono λ x hx=>by have:=hx.1;simp only[Set.mem_Ici];linarith) uS hV FY Fl hI
 refine h.trans ?_
 have hS:0≤S-η:=by linarith
 have Cc:1/q^2≤1/q:=one_div_le_one_div_of_le zd (by nlinarith)
 have e1:54*(S-η)*(V/n)/(η/2/q)^2=216*(S-η)*V/η^2*(1/q^2) :=by
  rw[←EH];field_simp;ring
 have e2:3*(S-η)*(c*A)^2*(η/2/q)^2=
  3*(S-η)*(c*A)^2*(η/2)^2*(1/q^2) :=by ring
 have e3:6*L^2*(η/2/q)=3*L^2*η*(1/q) :=by ring
 have h1:=mul_le_mul_of_nonneg_left Cc (by positivity:0≤216*(S-η)*V/η^2)
 have h2:=mul_le_mul_of_nonneg_left Cc (by positivity:0≤3*(S-η)*(c*A)^2*(η/2)^2)
 rw[e1,e2,e3,div_eq_mul_one_div (_+_+_) q]
 linarith
lemma o8 {Ω Θ ι₀ ι:Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype ι₀] [Fintype ι]
 [DecidableEq ι] {P:El Ω} {μ:El Θ} [dP μ]
 {v:Ω→Θ×(ι₀→ℝ)×(ι→ℝ)} (hv:qv v P (ao μ ι₀ ι))
 {b:Θ→ι₀→ℝ} {φ:Θ→ι→ℝ} (xO:Measurable b) (aw:Measurable φ) {MB K r:ℝ} (b9:0≤MB)
 (hK:0≤K) (hb:∀θ e, |b θ e| ≤MB) (bd:∀θ e, |φ θ e| ≤K) (hr:0 < r) :
 bH μ b φ r=∫ω,cw μ b φ r (v ω)∂P∧iZ μ b φ r=∫ω,fv μ b φ r (v ω)∂P:=by
 constructor
 ·rw[bA hv (bL xO aw r),ft xO aw b9 hK hr hb bd]
 ·rw[bA hv (iW xO aw r)];rfl
variable (U V:El ℝ) [dP U] [dP V] {K:ℝ}
lemma ny (hK:0≤K) {n m:ℕ} {B:Set (R3)} (hB:IsCompact B)
 (cI:∀p∈B,0 < p.1∧0 < p.2.1∧0 < p.2.2) :
 (ContinuousOn (λ p=>cJ U V K n m p.1 p.2.1 p.2.2) B∧
  ContinuousOn (λ p=>sZ U V K n m p.1 p.2.1 p.2.2) B∧
  ContinuousOn (λ p=>f8 U V K n m p.1 p.2.1 p.2.2) B∧
  ContinuousOn (λ p=>kg U V K n m p.1 p.2.1 p.2.2) B∧
  ContinuousOn (λ p=>qo U V K n m p.1 p.2.1 p.2.2) B∧
  ContinuousOn (λ p=>qr U V K n m p.1 p.2.1 p.2.2) B∧
  ContinuousOn (λ p=>qn U V K n m p.1 p.2.1 p.2.2) B)∧
 bl nE B (λ p ω=>(y0 U V K n m p.1 p.2.1 p.2.2 ω-f8 U V K n m p.1 p.2.1 p.2.2)^2)∧
 bl nE B (λ p ω=>(yZ U V K n m p.1 p.2.1 p.2.2 ω-kg U V K n m p.1 p.2.1 p.2.2)^2) :=by
 have hI:=rB (n:=n) (m:=m) U V
 obtain⟨_,gT,_⟩:=nP U V hK hB (v:=o9) (b:=λ p=>ip K n m p.2.1 p.2.2)
  (φ:=ej K n m) (r:=λ p=>p.1) (kK U V n m).measurable (λ _=>rfl)
  (λ ω e=>(jo ω).1 e) (e5 K n m) (M:=K^2/√n) (by positivity) (iK hK n m)
  (by fun_prop) (λ p hp=>(cI p hp).1)
  (λ p hp ω f=>(ka U V K n m (cI p hp).2.1.le (cI p hp).2.2.le ω f).symm)
 obtain⟨_,g1,k1⟩:=nP U V hK hB (v:=pa) (b:=λ p=>eX K n m p.1 p.2.2)
  (φ:=bX K n m) (r:=λ p=>p.2.1) (gU U V n m).measurable (λ _=>rfl)
  (λ ω e=>(jo ω).2.1 e) (cz K n m) hK (dT hK n m)
  (by fun_prop) (λ p hp=>(cI p hp).2.1)
  (λ p hp ω f=>(kb U V K n m (cI p hp).1.le (cI p hp).2.2.le ω f).symm)
 obtain⟨d2,g2,k2⟩:=nP U V hK hB (v:=n6) (b:=λ p=>ez K n m p.1 p.2.1)
  (φ:=cy K n m) (r:=λ p=>p.2.2) (fY U V n m).measurable (λ _=>rfl)
  (λ ω e=>(jo ω).2.2 e) (dO K n m) hK (fk hK n m)
  (by fun_prop) (λ p hp=>(cI p hp).2.2)
  (λ p hp ω f=>(gu U V K n m (cI p hp).1.le (cI p hp).2.1.le ω f).symm)
 have vT:=λ p hp=>o8 (kK U V n m) (ja K n m p.2.1 p.2.2) (e5 K n m)
  (Ik (by positivity)) (by positivity) (rh hK n m p.2.1 p.2.2) (iK hK n m)
  (cI p hp).1
 have v1:=λ p hp=>o8 (gU U V n m) (gb K n m p.1 p.2.2) (cz K n m)
  (Ik (by positivity)) hK (n5 hK n m p.1 p.2.2) (dT hK n m) (cI p hp).2.1
 have v2:=λ p hp=>o8 (fY U V n m) (ga K n m p.1 p.2.1) (dO K n m)
  (Ik (by positivity)) hK (n0 hK n m p.1 p.2.1) (fk hK n m) (cI p hp).2.2
 have c1:ContinuousOn (λ p=>f8 U V K n m p.1 p.2.1 p.2.2) B:=
  ((g1.integral hI).div_const (n:ℝ)).congr λ p hp=>congrArg (· /(n:ℝ)) (v1 p hp).1
 have c2:ContinuousOn (λ p=>kg U V K n m p.1 p.2.1 p.2.2) B:=
  ((g2.integral hI).div_const (n:ℝ)).congr λ p hp=>congrArg (· /(n:ℝ)) (v2 p hp).1
 have hN:∀q:bB n m×jj n m,1≤nE q.2:=λ q=>gS q.2
 refine⟨⟨(tN U V hK hB).integral hI,
  ((gT.integral hI).div_const (n:ℝ)).congr λ p hp=>congrArg (· /(n:ℝ)) (vT p hp).1,c1,c2,?_,
  ((k1.integral hI).div_const (n:ℝ)).congr λ p hp=>congrArg (· /(n:ℝ)) (v1 p hp).2,
  ((k2.integral hI).div_const (n:ℝ)).congr λ p hp=>congrArg (· /(n:ℝ)) (v2 p hp).2⟩,
  ((g1.divc n).sub (bl.det gS hB c1)).sq,((g2.divc n).sub (bl.det gS hB c2)).sq⟩
 unfold qo
 refine continuousOn_const.mul (continuousOn_finsetSum _ λ i _=> ?_)
 have a0:bl nS B (λ _ q=>bX K n m q.1 i) :=
  bl.rv hN (by have:=cz K n m;fun_prop) hK 0 (by simpa using λ(q:bB n m) (_:jj n m)=>dT hK n m q i)
 have a:=fK U V hK hB (F:=λ _ θ _=>bX K n m θ i) a0
 exact(((bl.rv gS (X:=λ _=>2) GU zero_le_two 0 (by simp)).mul a).mul
  ((fK U V hK hB (F:=λ p θ ω=>bX K n m θ i*A6 K n m p.2.2 θ ω) (a0.mul d2)).sub
   (a.mul (fK U V hK hB (F:=λ p θ ω=>A6 K n m p.2.2 θ ω) d2)))).integral hI
end ResBound
section Residual
lemma fE {G:ℝ→ℝ→ℝ} {η S:ℝ} (ce:η≤S)
 (hG:ContinuousOn (λ p:ℝ×ℝ=>G p.1 p.2) (Icc η S×ˢ Icc η S)) :
 qu (λ p:ℝ×ℝ=>G p.1 p.2) ((volume.restrict (Ioc η S)).prod (volume.restrict (Ioc η S)))∧
 ∫x in η..S,∫y in η..S,G x y=∫p,G p.1 p.2∂((volume.restrict (Ioc η S)).prod (volume.restrict (Ioc η S)))∧
 ∀c,((∀y∈Icc η S,∫x in η..S,G x y≤ c)∨(∀x∈Icc η S,∫y in η..S,G x y≤ c))→
  ∫p,G p.1 p.2∂((volume.restrict (Ioc η S)).prod (volume.restrict (Ioc η S)))≤(S-η)*c:=by
 set ρ:=volume.restrict (Ioc η S)
 have hi:qu (λ p:ℝ×ℝ=>G p.1 p.2) (ρ.prod ρ) :=by
  rw[I0]
  exact(hG.integrableOn_compact (Hw.prod Hw)).mono_set
   (Iy Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
 have hc:∀c:ℝ,∫_,c∂ρ=(S-η)*c:=λ c=>by
  simp[ρ,Measure.real,ce,ENNReal.toReal_ofReal]
 have xP:∀ᵐ x∂ρ,x∈Icc η S:=by
  filter_upwards [Je Hg] with x hx using Set.Ioc_subset_Icc_self hx
 refine⟨hi,?_,λ c h=> ?_⟩
 ·rw[G9 _ hi];simp only[intervalIntegral.integral_of_le ce];rfl
 ·simp only[intervalIntegral.integral_of_le ce] at h
  rw[←hc c]
  rcases h with h | h
  ·rw[Ij _ hi]
   refine HB hi.integral_prod_right (GN _) ?_
   filter_upwards [xP] with y hy using h y hy
  ·rw[G9 _ hi]
   refine HB hi.integral_prod_left (GN _) ?_
   filter_upwards [xP] with y hy using h y hy
lemma vr {α:Type*} [MeasurableSpace α] {ρ:El α} {f₁ f₂ f₃ f₄:α→ℝ} (h1:qu f₁ ρ)
 (h2:qu f₂ ρ) (h3:qu f₃ ρ) (h4:qu f₄ ρ) (c d:ℝ) :
 ∫x,d*(c*f₁ x+c*f₂ x+f₃ x+f₄ x)∂ρ=
  d*(c*(∫x,f₁ x∂ρ)+c*(∫x,f₂ x∂ρ)+(∫x,f₃ x∂ρ)+∫x,f₄ x∂ρ) :=by
 rw[integral_const_mul,
  GW (f:=λ x=>c*f₁ x+c*f₂ x+f₃ x) (((h1.const_mul c).add (h2.const_mul c)).add h3) h4,
  GW (f:=λ x=>c*f₁ x+c*f₂ x) ((h1.const_mul c).add (h2.const_mul c)) h3,
  GW (h1.const_mul c) (h2.const_mul c),integral_const_mul,integral_const_mul]
lemma tV {wA G₂:ℝ→ℝ→ℝ} {η S:ℝ} (ce:η≤S)
 (h1:ContinuousOn (λ p:ℝ×ℝ=>wA p.1 p.2) (Icc η S×ˢ Icc η S))
 (h2:ContinuousOn (λ p:ℝ×ℝ=>G₂ p.1 p.2) (Icc η S×ˢ Icc η S))
 (h:∀x∈Icc η S,∀y∈Icc η S,wA x y≤G₂ x y) :
 ∫x in η..S,∫y in η..S,wA x y≤∫x in η..S,∫y in η..S,G₂ x y:=by
 rw[(fE ce h1).2.1,(fE ce h2).2.1]
 refine HB (fE ce h1).1 (fE ce h2).1 ?_
 rw[I0]
 filter_upwards [Je (Hg.prod Hg)] with p hp
 exact h _ (Set.Ioc_subset_Icc_self hp.1) _ (Set.Ioc_subset_Icc_self hp.2)
lemma nI {G:ℝ→ℝ→ℝ} {a b c c' :ℝ} {g g' :ℝ→ℝ} (xQ:a≤ c) (yG:c≤ c') (yH:c'≤b)
 (hG:ContinuousOn (λ p:ℝ×ℝ=>G p.1 p.2) (Icc a b×ˢ Icc a b))
 (h0:∀x∈Icc a b,∀y∈Icc a b,0≤G x y) (hg:Continuous g) (yA:Continuous g')
 (h1:∀x∈Icc a c,a≤g x∧g x≤g' x) (h2:∀x∈Icc a c',a≤g' x∧g' x≤b) :
 ∫x in a..c,∫y in a..g x,G x y≤∫x in a..c',∫y in a..g' x,G x y:=by
 have kr:a≤b:=xQ.trans (yG.trans yH)
 have cg:ContinuousOn (λ x=>∫y in a..g x,G x y) (Icc a c) :=
  aQ ⟨Hd,kr⟩ kr hg.continuousOn
   (λ x hx=>⟨(h1 x hx).1,(h1 x hx).2.trans (h2 x ⟨hx.1,hx.2.trans yG⟩).2⟩)
   (hG.mono (Iy (Set.Icc_subset_Icc_right (yG.trans yH)) Set.Subset.rfl))
 have cg' :ContinuousOn (λ x=>∫y in a..g' x,G x y) (Icc a c') :=
  aQ ⟨Hd,kr⟩ kr yA.continuousOn h2
   (hG.mono (Iy (Set.Icc_subset_Icc_right yH) Set.Subset.rfl))
 refine(intervalIntegral.integral_mono_on xQ (cg.intervalIntegrable_of_Icc xQ)
  ((cg'.mono (Set.Icc_subset_Icc_right yG)).intervalIntegrable_of_Icc xQ) λ x hx=> ?_).trans ?_
 ·have pH:x∈Icc a c' :=⟨hx.1,hx.2.trans yG⟩
  have BQ:x∈Icc a b:=⟨pH.1,pH.2.trans yH⟩
  refine intervalIntegral.integral_mono_interval Hd (h1 x hx).1 (h1 x hx).2 ?_ ?_
  ·filter_upwards [Je Hg] with y hy
   exact h0 x BQ y ⟨hy.1.le,hy.2.trans (h2 x pH).2⟩
  ·exact Ip (h2 x pH).1
    (hG.comp (f:=λ y=>(x,y)) (by fun_prop) λ y hy=>⟨BQ,hy.1,hy.2.trans (h2 x pH).2⟩)
 ·refine intervalIntegral.integral_mono_interval Hd xQ yG ?_ (cg'.intervalIntegrable_of_Icc (xQ.trans yG))
  filter_upwards [Je Hg] with x hx
  have pH:x∈Icc a c' :=⟨hx.1.le,hx.2⟩
  exact intervalIntegral.integral_nonneg (h2 x pH).1 λ y hy=>
   h0 x ⟨pH.1,pH.2.trans yH⟩ y ⟨hy.1,hy.2.trans (h2 x pH).2⟩
variable (U V:El ℝ) [dP U] [dP V] {K:ℝ}
lemma mU (hK:0≤K) {al T η S A:ℝ} (jt:0 < al) (hT:al≤T) (f4:0 < η) (ce:η≤S)
 (hA:0≤A) :∃C,0≤C∧∀(n m:ℕ),0 < n→(m:ℝ)/n≤A→∀t∈Icc al T,
  ∫af in η..S,∫ag in η..S,oc U V K n m t af ag≤C/√(√n) :=by
 obtain⟨W,hW,uM⟩:=uw U V hK (jt.le.trans hT) (by linarith:0≤S+η/2) hA
 set Gc:=216*(S-η)*W/η^2+3*(S-η)*(K/(η*√η)*(1+A))^2*(η/2)^2+
  3*((1+A)*K^2)^2*η
 have hS:0≤S-η:=by linarith
 have Gm:0≤Gc:=by positivity
 refine⟨1/2*((S-η)*K^2+(S-η)*(A*K^2)+(S-η)*Gc+(S-η)*Gc),by positivity,
  λ n m hn vM t ht=> ?_⟩
 have r5:(0:ℝ) < n:=I2.mpr hn
 have ve:1≤√n:=Jp.mpr (Nat.one_le_cast.mpr hn)
 have DI:1≤√(√n) :=Jp.mpr ve
 have Cc:√(√n)^2=√n:=Real.sq_sqrt (by linarith)
 have wH:√n^2=n:=Real.sq_sqrt r5.le
 set q:=√(√n)
 have zd:0 < q:=by linarith
 have DH:1/(n:ℝ)≤1/q:=one_div_le_one_div_of_le zd (by nlinarith)
 have vd:0 < t:=jt.trans_le ht.1
 set J:=Icc (η/2) (S+η/2)
 have hJ:∀x∈J,0 < x∧x≤S+η/2:=λ x hx=>⟨by linarith[hx.1],hx.2⟩
 have cQ:∀x∈Icc η S,x∈J:=λ x hx=>⟨by linarith[hx.1],by linarith[hx.2]⟩
 have hB:IsCompact (({t} :Set ℝ)×ˢ J×ˢ J) :=isCompact_singleton.prod (Hw.prod Hw)
 obtain⟨⟨c0,_,_,_,_,Dq,Dp⟩,g1,g2⟩:=ny U V hK (n:=n) (m:=m) hB λ p hp=>
  ⟨by rw[Set.mem_singleton_iff.mp hp.1];exact vd,(hJ _ hp.2.1).1,(hJ _ hp.2.2).1⟩
 have hI:=rB (n:=n) (m:=m) U V
 have g0:=((tN (n:=n) (m:=m) U V hK hB).sub (bl.det gS hB c0)).sq
 have hV:∀x∈J,∀y∈J,qu (λ ω=>(Fn U V K n m t x y ω-cJ U V K n m t x y)^2) (ck U V n m)∧
  ∫ω,(Fn U V K n m t x y ω-cJ U V K n m t x y)^2∂(ck U V n m)≤W/n:=λ x hx y hy=>
  ⟨g0.integrable hI (p:=(t,x,y)) ⟨rfl,hx,hy⟩,uM n m hn vM t x y ⟨vd,ht.2⟩ (hJ x hx) (hJ y hy)⟩
 have hr:∀ {G:ℝ→ℝ→ℝ→ℝ},ContinuousOn (λ p:R3=>G p.1 p.2.1 p.2.2) (({t} :Set ℝ)×ˢ J×ˢ J)→
  ContinuousOn (λ p:ℝ×ℝ=>G t p.1 p.2) (Icc η S×ˢ Icc η S) :=λ hG=>
  hG.comp (f:=λ p:ℝ×ℝ=>(t,p.1,p.2)) (by fun_prop) λ p hp=>⟨rfl,cQ _ hp.1,cQ _ hp.2⟩
 have zh:∀ {G:ℝ→ℝ→ℝ},ContinuousOn (λ p:ℝ×ℝ=>G p.1 p.2) (Icc η S×ˢ Icc η S)→
  ∀y∈Icc η S,IntervalIntegrable (λ x=>G x y) volume η S:=λ hG y hy=>
  Ip ce (hG.comp (f:=λ x=>(x,y)) (by fun_prop) λ x hx=>⟨hx,hy⟩)
 have zg:∀ {G:ℝ→ℝ→ℝ},ContinuousOn (λ p:ℝ×ℝ=>G p.1 p.2) (Icc η S×ˢ Icc η S)→
  ∀x∈Icc η S,IntervalIntegrable (λ y=>G x y) volume η S:=λ hG x hx=>
  Ip ce (hG.comp (f:=λ y=>(x,y)) (by fun_prop) λ y hy=>⟨hx,hy⟩)
 have d1:=hr (G:=qr U V K n m) Dq
 have d2:=hr (G:=qn U V K n m) Dp
 have d3:=hr (G:=m6 U V K n m) (g1.integral hI)
 have d4:=hr (G:=m5 U V K n m) (g2.integral hI)
 have uR:(0:ℝ)≤(1+A)*K^2:=by positivity
 have b1:=(fE ce d1).2.2 (K^2) (Or.inl λ y hy=>by
  rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=λ x=>f8 U V K n m t x y) (λ x hx=>by
   rw[I1 ce] at hx
   exact gG U V hK n m vd.le (hJ x (cQ x hx)).1 (hJ y (cQ y hy)).1.le) (zh d1 y hy)]
  linarith[(ep U V hK hn (by linarith:0≤S) (m:=m) (t:=t) (ag:=y)).2,
   (ep U V hK hn f4.le (m:=m) (t:=t) (ag:=y)).1])
 have b2:=(fE ce d2).2.2 (A*K^2) (Or.inr λ x hx=>by
  rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=λ y=>kg U V K n m t x y) (λ y hy=>by
   rw[I1 ce] at hy
   exact gE U V hK n m vd.le (hJ x (cQ x hx)).1.le (hJ y (cQ y hy)).1) (zg d2 x hx)]
  linarith[(fy U V hK hn (by linarith:0≤S) (m:=m) (t:=t) (af:=x)).2,
   (fy U V hK hn f4.le (m:=m) (t:=t) (af:=x)).1,mul_le_mul_of_nonneg_right vM (sq_nonneg K)])
 have b3:=(fE ce d3).2.2 (Gc/q) (Or.inl λ y hy=>by
  have zu:=cQ y hy
  refine rg (gU U V n m) (gb K n m t y) (cz K n m)
   (Ik (by positivity)) hK (n5 hK n m t y) (dT hK n m) hn f4 ce hW uR ?_
   ((lV U V hK n m vd.le (hJ y zu).1.le))
   (λ x hx=>⟨(ep U V hK hn (hJ x hx).1.le (m:=m) (t:=t) (ag:=y)).1,
    (ep U V hK hn (hJ x hx).1.le (m:=m) (t:=t) (ag:=y)).2.trans (by nlinarith[mul_nonneg hA (sq_nonneg K)])⟩)
   (λ x hx=> ?_) (λ x hx=>g1.integrable hI (p:=(t,x,y)) ⟨rfl,cQ x hx,zu⟩) (zh d3 y hy)
  ·rw[Fintype.card_fin,div_self r5.ne'];linarith
  ·have h:=hV x hx y zu
   simp only[oz U V K n m vd.le (hJ y zu).1.le,ji U V hK n m vd.le (hJ y zu).1.le] at h
   exact h)
 have b4:=(fE ce d4).2.2 (Gc/q) (Or.inr λ x hx=>by
  have pH:=cQ x hx
  refine rg (fY U V n m) (ga K n m t x) (dO K n m)
   (Ik (by positivity)) hK (n0 hK n m t x) (fk hK n m) hn f4 ce hW uR ?_
   ((lU U V hK n m vd.le (hJ x pH).1.le))
   (λ y hy=>⟨(fy U V hK hn (hJ y hy).1.le (m:=m) (t:=t) (af:=x)).1,
    (fy U V hK hn (hJ y hy).1.le (m:=m) (t:=t) (af:=x)).2.trans
     (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg K))⟩)
   (λ y hy=> ?_) (λ y hy=>g2.integrable hI (p:=(t,x,y)) ⟨rfl,pH,cQ y hy⟩) (zg d4 x hx)
  ·rw[Fintype.card_fin];linarith
  ·have h:=hV x pH y hy
   simp only[oy U V K n m vd.le (hJ x pH).1.le,jh U V hK n m vd.le (hJ x pH).1.le] at h
   exact h)
 have dr:ContinuousOn (λ p:ℝ×ℝ=>oc U V K n m t p.1 p.2) (Icc η S×ˢ Icc η S) :=
  continuousOn_const.mul ((((continuousOn_const.mul d1).add (continuousOn_const.mul d2)).add d3).add d4)
 rw[(fE ce dr).2.1]
 refine(vr (fE ce d1).1 (fE ce d2).1 (fE ce d3).1 (fE ce d4).1 (1/(n:ℝ)) (1/2)).le.trans ?_
 have e1:=(mul_le_mul_of_nonneg_left b1 (by positivity:0≤1/(n:ℝ))).trans
  (mul_le_mul_of_nonneg_right DH (by positivity:0≤(S-η)*K^2))
 have e2:=(mul_le_mul_of_nonneg_left b2 (by positivity:0≤1/(n:ℝ))).trans
  (mul_le_mul_of_nonneg_right DH (by positivity:0≤(S-η)*(A*K^2)))
 have e3:1/2*((S-η)*K^2+(S-η)*(A*K^2)+(S-η)*Gc+(S-η)*Gc)/q=
  1/2*(1/q*((S-η)*K^2)+1/q*((S-η)*(A*K^2))+(S-η)*(Gc/q)+(S-η)*(Gc/q)) :=by
  ring
 rw[e3]
 linarith
end Residual
section MainFreeEnergy
lemma uC (U V:El ℝ) [dP U] [dP V] {K:ℝ} (hK:0≤K)
 {n m:ℕ} {B:Set (R3)} (hB:IsCompact B) (cI:∀p∈B,0 < p.1∧0 < p.2.1∧0 < p.2.2) :
 ContinuousOn (λ p=>oc U V K n m p.1 p.2.1 p.2.2) B∧
 ∀t x y,0 < t→0 < x→0 < y→0≤oc U V K n m t x y:=by
 obtain⟨⟨_,_,_,_,_,Dq,Dp⟩,g1,g2⟩:=ny U V hK (n:=n) (m:=m) hB cI
 have hI:=rB (n:=n) (m:=m) U V
 refine⟨continuousOn_const.mul ((((continuousOn_const.mul Dq).add (continuousOn_const.mul Dp)).add
  (g1.integral hI)).add (g2.integral hI)),λ t x y ht h1 h2=> ?_⟩
 have Gp:0≤qr U V K n m t x y:=dn h1
  (lV U V hK n m ht.le h2.le) (gG U V hK n m ht.le h1 h2.le)
 have Gn:0≤qn U V K n m t x y:=dn h2
  (lU U V hK n m ht.le h1.le) (gE U V hK n m ht.le h1.le h2)
 have vf:0≤ m6 U V K n m t x y:=Hq λ _=>sq_nonneg _
 have qx:0≤ m5 U V K n m t x y:=Hq λ _=>sq_nonneg _
 unfold oc
 positivity
lemma D8 {δ:ℝ} (jr:0 < δ) {p q:ℝ→ℝ} {p' q' x:ℝ} (hp:HasDerivAt p p' x) (hq:HasDerivAt q q' x) :
 HasDerivAt (λ s=>aZ δ (p s-q s)) (bP δ (p x-q x)*(p'-q')) x:=
 (kA jr _).comp x (hp.sub hq)
lemma un {δ:ℝ} (jr:0 < δ) {p q r:ℝ→ℝ} {p' q' r' x:ℝ} (hp:HasDerivAt p p' x)
 (hq:HasDerivAt q q' x) (hr:HasDerivAt r r' x) :
 HasDerivAt (λ s=>aZ δ (p s-q s)*r s)
  (bP δ (p x-q x)*(p'-q')*r x+aZ δ (p x-q x)*r') x:=
 (D8 jr hp hq).mul hr
lemma wT {F u₁ u₂ gt g₁ g₂ r s s' um f₁₂:ℝ} (h1:g₁*g₂≤gt) (h2:0≤um) (h3:F-u₁*u₂≤ r)
 (h4:0≤ s'∧s'≤1) (h5:0≤ s) (h6:0≤ r) (h7:0≤f₁₂) :
 s'*(F-gt)≤(s'*(u₁-g₁)*g₂+s*um)+(s'*(u₂-g₂)*u₁+s*f₁₂)+r:=by
 have t:=mul_le_mul_of_nonneg_left (show(F-u₁*u₂)-(gt-g₁*g₂)≤ r by linarith) h4.1
 linarith[mul_le_of_le_one_left h6 h4.2,mul_nonneg h5 h2,mul_nonneg h5 h7]
set_option maxHeartbeats 400000 in
lemma xq {u ut u1 u2 zm res g gt A2 wK wg:ℝ→ℝ→ℝ→ℝ} {al T η S δ R E c₁ c₂:ℝ} (jt:0 < al)
 (dk:al < T) (f4:0 < η) (jr:0 < δ) (xR:0 < R) (hS:R*(T-al)+2*η+2*η≤S)
 {D:Set (R3)} (FW:D=Icc al T×ˢ Icc (η/2) S×ˢ Icc (η/2) S)
 (cu:ContinuousOn (λ p:R3=>u p.1 p.2.1 p.2.2) D)
 (cut:ContinuousOn (λ p:R3=>ut p.1 p.2.1 p.2.2) D)
 (Bz:ContinuousOn (λ p:R3=>u1 p.1 p.2.1 p.2.2) D)
 (Dm:ContinuousOn (λ p:R3=>u2 p.1 p.2.1 p.2.2) D)
 (y1:ContinuousOn (λ p:R3=>zm p.1 p.2.1 p.2.2) D)
 (cr:ContinuousOn (λ p:R3=>res p.1 p.2.1 p.2.2) D)
 (cg:ContinuousOn (λ p:R3=>g p.1 p.2.1 p.2.2) D)
 (Dn:ContinuousOn (λ p:R3=>gt p.1 p.2.1 p.2.2) D)
 (y3:ContinuousOn (λ p:R3=>A2 p.1 p.2.1 p.2.2) D)
 (wq:ContinuousOn (λ p:R3=>wK p.1 p.2.1 p.2.2) D)
 (wt:ContinuousOn (λ p:R3=>wg p.1 p.2.1 p.2.2) D)
 (hb:∀t x y,0≤wK t x y∧0≤u1 t (max x 0) y∧wK t x y+u1 t (max x 0) y≤R)
 (hd:∀t x y,0 < t→0 < x→0 < y→HasDerivAt (λ s=>u s x y) (ut t x y) t∧
  HasDerivAt (λ s=>u t s y) (u1 t x y) x∧HasDerivAt (λ s=>u t x s) (u2 t x y) y∧
  HasDerivAt (λ s=>u1 t x s) (zm t x y) y∧HasDerivAt (λ s=>g s x y) (gt t x y) t∧
  HasDerivAt (λ s=>g t s y) (A2 t x y) x∧HasDerivAt (λ s=>g t x s) (wK t x y) y∧
  HasDerivAt (λ s=>wK t s y) (wg t x y) x)
 (hi:∀t x y,0 < t→0 < x→0 < y→A2 t x y*wK t x y≤gt t x y∧0≤wg t x y∧
  ut t x y-u1 t x y*u2 t x y≤ res t x y∧0≤zm t x y∧0≤ res t x y)
 (hE:∀t∈Icc al T,∫af in η..S,∫ag in η..S,res t af ag≤E)
 (uP:∀x∈Icc η (2*η),∀y∈Icc η (2*η),c₁≤aZ δ (u T x y-g T x y))
 (BW:∀x∈Icc η S,∀y∈Icc η S,aZ δ (u al x y-g al x y)≤ c₂) :
 η^2*c₁≤(S-η)^2*c₂+E*(T-al) :=by
 subst FW
 have FF:0 < R*(T-al) :=mul_pos xR (by linarith)
 have ce:η≤S:=by linarith
 set D:=Icc al T×ˢ Icc (η/2) S×ˢ Icc (η/2) S
 have cI:∀p∈D,0 < p.1∧0 < p.2.1∧0 < p.2.2:=λ p hp=>
  ⟨by linarith[hp.1.1],by linarith[hp.2.1.1],by linarith[hp.2.2.1]⟩
 have cd:ContinuousOn (λ p:R3=>u p.1 p.2.1 p.2.2-g p.1 p.2.1 p.2.2) D:=cu.sub (cg)
 have cv:ContinuousOn (λ p:R3=>aZ δ (u p.1 p.2.1 p.2.2-g p.1 p.2.1 p.2.2)) D:=
  (kB δ).comp_continuousOn cd
 have Dl:ContinuousOn (λ p:R3=>bP δ (u p.1 p.2.1 p.2.2-g p.1 p.2.1 p.2.2)) D:=
  (km jr).comp_continuousOn cd
 have D9:ContinuousOn (λ p:R3=>u1 p.1 (max p.2.1 0) p.2.2) D:=Bz.congr λ p hp=>by
  dsimp only;rw[max_eq_left (cI p hp).2.1.le]
 have cQ:Icc al T×ˢ Icc (η/2) (R*(T-al)+2*η+2*η)×ˢ
  Icc (η/2) (R*(T-al)+2*η+2*η) ⊆ D:=
  Iy Set.Subset.rfl (Iy (Set.Icc_subset_Icc_right hS) (Set.Icc_subset_Icc_right hS))
 have hp:∀t∈Ioo al T,∀x∈Icc (η/2) (R*(T-al)+2*η+2*η),
  ∀y∈Icc (η/2) (R*(T-al)+2*η+2*η),(0 < t∧0 < x∧0 < y)∧(t,x,y)∈D:=
  λ t ht x hx y hy=>have h:(t,x,y)∈D:=cQ ⟨⟨ht.1.le,ht.2.le⟩,hx,hy⟩
   ⟨cI _ h,h⟩
 have slice:∀ {G:ℝ→ℝ→ℝ→ℝ},ContinuousOn (λ p:R3=>G p.1 p.2.1 p.2.2) D→∀t∈Icc al T,
  ContinuousOn (λ p:ℝ×ℝ=>G t p.1 p.2) (Icc η S×ˢ Icc η S) :=λ hG t ht=>
  hG.comp (f:=λ p:ℝ×ℝ=>(t,p.1,p.2)) (by fun_prop) λ p hp=>
   ⟨ht,⟨by linarith[hp.1.1],hp.1.2⟩,⟨by linarith[hp.2.1],hp.2.2⟩⟩
 have key:=jB (v:=λ t x y=>aZ δ (u t x y-g t x y))
  (vt:=λ t x y=>bP δ (u t x y-g t x y)*(ut t x y-gt t x y))
  (a₁:=wK) (dt:=wg) (a₂:=λ t x y=>u1 t (max x 0) y) (dN:=zm)
  (lz:=λ t x y=>bP δ (u t x y-g t x y)*(u1 t x y-A2 t x y))
  (lY:=λ t x y=>bP δ (u t x y-g t x y)*(u2 t x y-wK t x y))
  (r:=res) (E:=E) dk f4 f4 xR
 replace key:=key (λ t x y=>ei jr _) (λ t x y=>(hb t x y).1) (λ t x y=>(hb t x y).2.1)
  (λ t _ x y=>(hb t x y).2.2)
 have k1:=Dl.mul (cut.sub (Dn))
 have k2:=((Dl.mul (Bz.sub (y3))).mul (wq)).add (cv.mul (wt))
 have k3:=((Dl.mul (Dm.sub (wq))).mul D9).add (cv.mul y1)
 replace key:=key (cv.mono cQ) ((wq).mono cQ) (D9.mono cQ)
  (k1.mono cQ) (k2.mono cQ) (k3.mono cQ) (cr.mono cQ)
 replace key:=key (λ t ht x hx y hy=>by
  obtain⟨⟨h1,h2,h3⟩,_⟩:=hp t ht x hx y hy
  obtain⟨d1,d2,d3,d4,d5,d6,d7,d8⟩:=hd t x y h1 h2 h3
  exact D8 jr d1 d5)
 replace key:=key (λ t ht x hx y hy=>by
  obtain⟨⟨h1,h2,h3⟩,_⟩:=hp t ht x hx y hy
  obtain⟨d1,d2,d3,d4,d5,d6,d7,d8⟩:=hd t x y h1 h2 h3
  exact un jr d2 d6 d8)
 replace key:=key (λ t ht x hx y hy=>by
  obtain⟨⟨h1,h2,h3⟩,_⟩:=hp t ht x hx y hy
  obtain⟨d1,d2,d3,d4,d5,d6,d7,d8⟩:=hd t x y h1 h2 h3
  simp only[max_eq_left h2.le]
  exact un jr d3 d7 d4)
 have Ee:∀t∈Ioo al T,∀x∈Icc (η/2) (R*(T-al)+2*η+2*η),
  ∀y∈Icc (η/2) (R*(T-al)+2*η+2*η),
  bP δ (u t x y-g t x y)*(ut t x y-gt t x y)≤
   (bP δ (u t x y-g t x y)*(u1 t x y-A2 t x y)*wK t x y+
    aZ δ (u t x y-g t x y)*wg t x y)+
   (bP δ (u t x y-g t x y)*(u2 t x y-wK t x y)*u1 t (max x 0) y+
    aZ δ (u t x y-g t x y)*zm t x y)+res t x y:=λ t ht x hx y hy=>by
  obtain⟨⟨h1,h2,h3⟩,_⟩:=hp t ht x hx y hy
  obtain⟨i1,i2,i3,i4,i5⟩:=hi t x y h1 h2 h3
  rw[max_eq_left h2.le]
  exact wT i1 i2 i3 (mL jr _) (ei jr _) i5 i4
 replace key:=key Ee
 replace key:=key (λ t ht=>by
  have h1:0≤R*(T-t) :=mul_nonneg xR.le (by linarith[ht.2])
  have h2:R*(T-t)≤R*(T-al) :=mul_le_mul_of_nonneg_left (by linarith[ht.1]) xR.le
  have oP:t∈Icc al T:=⟨ht.1.le,ht.2.le⟩
  exact(nI (G:=res t) (b:=S) (c' :=S) (g:=λ x=>R*(T-t)+2*η+2*η-x) (g' :=λ _=>S)
   (by linarith) (by linarith) Hd (slice cr t oP)
   (λ x hx y hy=>(hi t x y (by linarith[ht.1]) (by linarith[hx.1]) (by linarith[hy.1])).2.2.2.2)
   (by fun_prop) (by fun_prop) (λ x hx=>⟨by linarith[hx.2],by linarith[hx.1]⟩)
   (λ x hx=>⟨ce,Hd⟩)).trans (hE t oP))
 have sT:=slice (G:=λ t x y=>aZ δ (u t x y-g t x y)) cv T ⟨dk.le,Hd⟩
 have s0:=slice (G:=λ t x y=>aZ δ (u t x y-g t x y)) cv al ⟨Hd,dk.le⟩
 have l1:=tV (η:=η) (S:=2*η) (wA:=λ _ _=>c₁) (G₂:=λ x y=>aZ δ (u T x y-g T x y)) (by linarith) continuousOn_const
  (sT.mono (Iy (Set.Icc_subset_Icc_right (by linarith)) (Set.Icc_subset_Icc_right (by linarith)))) uP
 have l2:=nI (G:=λ x y=>aZ δ (u T x y-g T x y)) (b:=S) (c:=2*η) (c' :=2*η+η) (g:=λ _=>2*η)
  (g' :=λ x=>2*η+2*η-x) (by linarith) (by linarith) (by linarith) sT
  (λ x _ y _=>ei jr _) (by fun_prop) (by fun_prop)
  (λ x hx=>⟨by linarith,by linarith[hx.2]⟩) (λ x hx=>⟨by linarith[hx.2],by linarith[hx.1]⟩)
 have l3:=nI (G:=λ x y=>aZ δ (u al x y-g al x y)) (b:=S) (c:=R*(T-al)+2*η+η) (c' :=S)
  (g:=λ x=>R*(T-al)+2*η+2*η-x) (g' :=λ _=>S) (by linarith) (by linarith) Hd s0
  (λ x _ y _=>ei jr _) (by fun_prop) (by fun_prop)
  (λ x hx=>⟨by linarith[hx.2],by linarith[hx.1]⟩) (λ x hx=>⟨ce,Hd⟩)
 have l4:=tV (wA:=λ x y=>aZ δ (u al x y-g al x y)) (G₂:=λ _ _=>c₂) ce s0 continuousOn_const BW
 simp only[intervalIntegral.integral_const,smul_eq_mul] at l1 l4
 linarith[l1,l2,l3,l4,key]
lemma uZ (U V:El ℝ) [dP U] [dP V] {K:ℝ} (hK:0≤K)
 {n m:ℕ} (hn:0 < n) {ψ₁ aL ψ₂ ai:ℝ→ℝ} {L₂ al T η S lam δ R E c₁ c₂:ℝ} (N:ℕ)
 (jt:0 < al) (dk:al < T) (f4:0 < η) (fJ:0 < lam) (jr:0 < δ) (xR:0 < R) (hR:K^2+L₂≤R)
 (hS:R*(T-al)+2*η+2*η≤S) (Bx:∀x > 0,HasDerivAt ψ₁ (aL x) x)
 (Di:ContinuousOn aL (Ioi 0)) (Dh:MonotoneOn aL (Ioi 0))
 (yV:∀x > 0,0≤ai x∧ai x≤L₂)
 (hE:∀t∈Icc al T,∫af in η..S,∫ag in η..S,oc U V K n m t af ag≤E)
 (uP:∀x∈Icc η (2*η),∀y∈Icc η (2*η),
  c₁≤aZ δ (cJ U V K n m T x y-cf ψ₁ ψ₂ ai η S lam N T x y))
 (BW:∀x∈Icc η S,∀y∈Icc η S,
  aZ δ (cJ U V K n m al x y-cf ψ₁ ψ₂ ai η S lam N al x y)≤ c₂) :
 η^2*c₁≤(S-η)^2*c₂+E*(T-al) :=by
 have FF:0 < R*(T-al) :=mul_pos xR (by linarith)
 have ce:η≤S:=by linarith
 have wb:∀x > 0,0≤ai x:=λ x hx=>(yV x hx).1
 have hD:IsCompact (Icc al T×ˢ Icc (η/2) S×ˢ Icc (η/2) S) :=
  Hw.prod (Hw.prod Hw)
 have cI:∀p∈Icc al T×ˢ Icc (η/2) S×ˢ Icc (η/2) S,0 < p.1∧0 < p.2.1∧0 < p.2.2:=
  λ p hp=>⟨by linarith[hp.1.1],by linarith[hp.2.1.1],by linarith[hp.2.2.1]⟩
 obtain⟨⟨cu,cut,Bz,Dm,y1,_,_⟩,_,_⟩:=ny U V hK (n:=n) (m:=m) hD cI
 obtain⟨cr,EG⟩:=uC U V hK (n:=n) (m:=m) hD cI
 have zJ:Icc al T×ˢ Icc (η/2) S×ˢ Icc (η/2) S ⊆ Ici 0×ˢ Ioi 0×ˢ Set.univ:=
  λ p hp=>⟨(cI p hp).1.le,(cI p hp).2.1,trivial⟩
 obtain⟨cg,Dn,y3,wq,wt⟩:=gl (ψ₁:=ψ₁) (aL:=aL) (ψ₂:=ψ₂)
  (ai:=ai) (lam:=lam) f4 ce N (λ x hx=>(Bx x hx).continuousAt.continuousWithinAt) Di wb
 refine xq jt dk f4 jr xR hS rfl cu cut Bz Dm y1 cr (cg.mono zJ) (Dn.mono zJ) (y3.mono zJ)
  (wq.mono zJ) (wt.mono zJ) (λ t x y=> ?_) (λ t x y h1 h2 h3=> ?_) (λ t x y h1 h2 h3=> ?_) hE uP BW
 ·have h1:=mJ (ψ₁:=ψ₁) (ψ₂:=ψ₂) (lam:=lam) f4 ce N yV t x y
  have h2:=ep U V hK hn (Ho x 0) (m:=m) (t:=t) (ag:=y)
  exact⟨h1.1,h2.1,by linarith[h1.2,h2.2]⟩
 ·exact⟨i9 U V hK n m h1 h2.le h3.le,ik U V hK n m h1.le h2 h3.le,
   ij U V hK n m h1.le h2.le h3,gF U V hK n m h1.le h2.le h3,
   kl f4 ce fJ N Bx wb h1.le h2,jE f4 ce fJ N Bx wb h1.le h2,
   jD fJ N t x y,jc f4 ce N Bx wb h1.le h2⟩
 ·obtain⟨s1,s2⟩:=mK (ψ₂:=ψ₂) f4 ce fJ N Dh wb h1.le h2 (ag:=y)
  exact⟨s1,s2,mZ U V hK hn h1 h2 h3,qU U V hK n m h1.le h2.le h3,EG t x y h1 h2 h3⟩
end MainFreeEnergy
section MainTheorem
lemma pj {C e:ℝ} (hC:0≤C) (he:0 < e) :∃x > 0,∀y≤x,C*y≤e:=by
 refine⟨e/(C+1),by positivity,λ y hy=>(mul_le_mul_of_nonneg_left hy hC).trans ?_⟩
 rw[←mul_div_assoc,IE (by positivity)]
 nlinarith
theorem r6 {U V:El ℝ} (hu:GB U) (hv:GB V)
 {a b:ℝ} (ha:0 < a) (hb:0 < b) (hz:phiRS U V a b=0)
 {M:ℕ→ℕ} (hm:Gz (λ n:ℕ=>(M n:ℝ)/n) atTop (𝓝 a))
 {ε:ℝ} (rI:0 < ε) :
 ∀ᶠ n in atTop,
  (∫Y,Gu (GC U V b n (M n) Y)∂GF U V b n (M n))/(n:ℝ)≤ε:=by
 have:=hu.1
 have:=hv.1
 obtain⟨Ku,FO⟩:=hu.2.2.2
 obtain⟨Kv,FN⟩:=hv.2.2.2
 set K:=max (1:ℝ) (max Ku Kv)
 have Gl:1≤K:=Hk _ _
 have hK:0≤K:=by linarith
 have hU:∀ᵐ x∂U, |x| ≤K:=by
  filter_upwards [FO] with x hx;exact hx.trans ((Hk Ku Kv).trans (Ho 1 _))
 have hV:∀ᵐ x∂V, |x| ≤K:=by
  filter_upwards [FN] with x hx;exact hx.trans ((Ho Ku Kv).trans (Ho 1 _))
 set A:=a+1
 have hA:0 < A:=by linarith
 set L:=K^2+A*K^2
 have hL:0 < L:=by positivity
 have he:0 < ε/8:=by positivity
 obtain⟨η,f4,zq⟩:=pj (C:=4*L) (by positivity) he
 replace zq:=zq η Hd
 set T:=b/2
 have hT:0 < T:=Ir hb
 set S:=(L+1)*T+4*η
 have Gk:0 < (L+1)*T:=by positivity
 have ce:η < S:=by linarith
 have Gh:0≤S:=by linarith
 have Gi:0≤S-η:=by linarith
 have Ai:0 < η^2*(ε/8) :=by positivity
 obtain⟨iu,q0,h1⟩:=pj (C:=(S-η)^2*(2*(K^2*(A*K^2)))) (by positivity) Ai
 obtain⟨al,jt,vz,dk⟩:∃al,0 < al∧al≤ iu∧al < T:=
  ⟨min iu (T/2),lt_min q0 (by linarith),min_le_left _ _,(min_le_right _ _).trans_lt (by linarith)⟩
 replace h1:=h1 al vz
 obtain⟨x,hx,h2⟩:=pj (C:=(S-η)^2*(2*(A*K^2)*(S-η))) (by positivity) Ai
 obtain⟨k,hk⟩:=exists_nat_one_div_lt hx
 replace h2:=h2 _ hk.le
 obtain⟨y,hy,h3⟩:=pj (C:=Gu ((k+1+1:ℕ) :ℝ)) (Real.log_natCast_nonneg _) he
 replace h3:=h3 y Hd
 obtain⟨δ,jr,h4⟩:=pj (C:=(S-η)^2/2) (by positivity) Ai
 replace h4:=h4 δ Hd
 obtain⟨z,Ej,h5⟩:=pj (C:=(S-η)^2*(K^2*S)) (by positivity) Ai
 obtain⟨W,hW,B7⟩:=mU U V hK jt dk.le f4 ce.le hA.le
 obtain⟨w,hw,h6⟩:=pj (C:=W*T) (by positivity) Ai
 have hq:Gz (λ n:ℕ=>√(√(n:ℝ))) atTop atTop:=
  Jj.comp (Jj.comp HK)
 have xT:∀x y,0≤x→0≤y→ |fa U K x-fa U K y| ≤K^2* |x-y| :=λ x y=>pv U hK
 have A0:∀x y,0≤x→0≤y→ |a*fa V K x-a*fa V K y| ≤A*K^2* |x-y| :=λ x y hx hy=>by
  rw[←mul_sub,abs_mul,abs_of_pos ha,mul_assoc]
  exact mul_le_mul (by linarith) (pv V hK hx hy) (abs_nonneg _) hA.le
 have yV:∀x > 0,0≤a*gQ V K x∧a*gQ V K x≤A*K^2:=λ x hx=>
  have h:=jJ V hK hx
  ⟨mul_nonneg ha.le h.1,mul_le_mul (by linarith) h.2 h.1 hA.le⟩
 have E1:=jl (ψ₁:=fa U K) (ψ₂:=λ r=>a*fa V K r)
  (ai:=λ r=>a*gQ V K r) (η:=η) (S:=S) (T:=T) (IY.mpr hy) (k+1) λ j=>
   lB hK ha hb hz hU hV (by unfold ah;positivity)
 have EP:Gu ((k+1+1:ℕ) :ℝ)/(1/y)=Gu ((k+1+1:ℕ) :ℝ)*y:=by
  rw[div_div_eq_mul_div,div_one]
 rw[EP] at E1
 filter_upwards [IP 0,Ht.mp hm 1 one_pos,Ht.mp hm z Ej,
  hq.eventually_ge_atTop (1/w)] with n hn DO DN DM
 rw[Real.dist_eq] at DO DN
 have vM:(M n:ℝ)/n≤A:=by linarith[(abs_lt.mp DO).2]
 have zd:0 < √(√n) :=(IY.mpr hw).trans_le DM
 replace h5:=h5 _ DN.le
 replace h6:=h6 _ ((one_div_le hw zd).mp DM)
 rw[←nZ hK hb.le hn hU hV]
 set q:=√(√n)
 suffices h:η^2*(cJ U V K n (M n) T 0 0-Gu ((k+1+1:ℕ) :ℝ)*y-4*L*η)≤
  (S-η)^2*(2*(K^2*(A*K^2))*al+2*(A*K^2)*(S-η)*(1/(k+1))+
   |(M n:ℝ)/n-a| *(K^2*S)+δ/2)+W/q*(T-al) by
  have e1:W/q*(T-al)≤W*T*(1/q) :=by
   have:=mul_nonneg (div_nonneg hW zd.le) jt.le
   have e:W*T*(1/q)=W/q*T:=by ring
   rw[e];linarith
  have e2:=le_of_mul_le_mul_left (b:=cJ U V K n (M n) T 0 0-Gu ((k+1+1:ℕ) :ℝ)*y-4*L*η)
   (c:=5*(ε/8)) (by linarith) (by positivity:0 < η^2)
  linarith
 refine uZ U V hK hn (ψ₁:=fa U K) (aL:=gQ U K) (ψ₂:=λ r=>a*fa V K r)
  (ai:=λ r=>a*gQ V K r) (L₂:=A*K^2) (lam:=1/y) (R:=L+1) (k+1) jt dk f4
  (IY.mpr hy) jr (by linarith) (by linarith) ?_ (λ x hx=>gn U hK hx)
  (l7 U hK) (pw U hK) yV (B7 n (M n) hn vM) (λ x₁ t5 gd qZ=> ?_)
  (λ x₁ t5 gd qZ=> ?_)
 ·have:0≤(L+1)*al:=by positivity
  linarith
 ·have tj:0≤x₁:=f4.le.trans t5.1
  have rJ:0≤gd:=f4.le.trans qZ.1
  have u1:=sY U V hK hn hT.le tj Hd rJ (m:=M n)
  have u2:=sX U V hK hn hT.le Hd rJ Hd (m:=M n)
  have u3:=ph (ψ₂:=λ r=>a*fa V K r) f4 ce.le (IY.mpr hy) (k+1) xT yV hT.le tj Hd (ag:=gd) (kN:=0)
  rw[sub_zero,abs_of_nonneg tj] at u1 u3
  rw[sub_zero,abs_of_nonneg rJ] at u2 u3
  have m1:=mul_le_mul_of_nonneg_left t5.2 (sq_nonneg K)
  have m2:=mul_le_mul_of_nonneg_left qZ.2 (by positivity:0≤A*K^2)
  have m3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right vM (sq_nonneg K)) rJ
  refine Ix ?_ (rD jr _)
  have eL:4*L*η=2*(K^2*(2*η))+2*(A*K^2*(2*η)) :=by ring
  linarith[(abs_le.mp u1).1,(abs_le.mp u2).1,(abs_le.mp u3).2]
 ·have tj:0 < x₁:=f4.trans_le t5.1
  have rJ:0 < gd:=f4.trans_le qZ.1
  have u1:=tU U V hK hn jt.le Hd tj.le rJ.le (m:=M n)
  have u2:=pg (ψ₂:=λ r=>a*fa V K r) f4 ce.le (IY.mpr hy) (sq_nonneg K) (k+1) xT yV jt.le Hd tj.le (ag:=gd)
  rw[sub_zero,abs_of_pos jt] at u1 u2
  have u3:=oY U V hK hn tj.le rJ.le (m:=M n)
  have u4:=jC (ψ₁:=fa U K) (af:=x₁) f4 ce (IY.mpr hy) k.succ_pos A0 yV qZ
  have u5: |fa V K gd| ≤K^2*S:=by
   have h:=pv V hK rJ.le Hd
   rw[uF V K,sub_zero,sub_zero,abs_of_pos rJ] at h
   exact h.trans (mul_le_mul_of_nonneg_left qZ.2 (sq_nonneg K))
  have u6:((M n:ℝ)/n-a)*fa V K gd≤ |(M n:ℝ)/n-a| *(K^2*S) :=
   (le_abs_self _).trans (by rw[abs_mul];exact mul_le_mul_of_nonneg_left u5 (abs_nonneg _))
  have u7:(M n:ℝ)/n*K^4*al≤K^2*(A*K^2)*al:=by
   have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right vM (by positivity:0≤K^4)) jt.le
   linarith
  have u8:2*(A*K^2)*(S-η)/((k+1:ℕ) :ℝ)=2*(A*K^2)*(S-η)*(1/(k+1)) :=by
   push_cast;ring
  have yj:0≤2*(K^2*(A*K^2))*al+2*(A*K^2)*(S-η)*(1/(k+1))+
   |(M n:ℝ)/n-a| *(K^2*S) :=by positivity
  refine(nx jr _).trans (HP (Iv ?_ yj) Hd)
  simp only[Nat.succ_eq_add_one] at u4
  rw[u8] at u4
  linarith[(abs_le.mp u1).2,(abs_le.mp u2).1]
end MainTheorem
end RectModel
end OMA.FreeEnergyHJ.Rect
open OMA.S_arxiv_1802_07309 OMA.Rectangular MeasureTheory Filter Topology in
theorem OMA.solution:type_of% @OMA.S_arxiv_1802_07309.main:=by
 apply kt
 intro U V hu hv a b ha hb hz M hm
 have:=hu.1
 have:=hv.1
 obtain⟨k,hk,hs⟩:=n7 hu hv (Ir hb) (half_lt_self hb)
 refine tendsto_order.mpr ⟨?_,?_⟩
 ·intro c hc
  refine HQ λ n=>hc.trans_le (div_nonneg ?_ (Nat.cast_nonneg n))
  apply Ix _ (hs n (M n))
  apply mul_nonneg hk.le
  exact Hq λ y=>div_nonneg (fs hu hv _ _) (a9 (Ir hb).le y).le
 ·intro c hc
  filter_upwards [OMA.FreeEnergyHJ.Rect.r6 hu hv ha hb hz hm (Ir hc)] with n hn
  exact IZ hn (half_lt_self hc)
