import OMAReductions.R_molecular_ground_state_density_strictly_positive_R1
-- Credit: @longvvy
open OMA.S_molecular_ground_state_density_strictly_positive
open OMA.R_molecular_ground_state_density_strictly_positive_R1
open MeasureTheory Filter Topology Metric BigOperators
namespace H2Proof
private alias z11:=Eventually.of_forall
private alias z12:=HasCompactSupport.of_support_subset_isCompact
private alias z13:=Complex.continuous_ofReal
private alias z14:=Complex.norm_real
private alias z15:=Real.continuous_exp
private alias z16:=Real.norm_of_nonneg
private alias z17:=Real.exp_pos
private alias z18:=Finset.sum_congr
private alias z19:=Finset.sum_le_sum
private alias z20:=Finset.abs_sum_le_sum_abs
private alias z21:=Finset.mem_univ
private alias z22:=Finset.mul_prod_erase
private alias z23:=Finset.measurable_sum
private alias z24:=Finset.mul_sum
private alias z25:=ENNReal.ofReal_mul
private alias z26:=ENNReal.ofReal_ne_top
private alias z27:=ENNReal.rpow_lt_top_of_nonneg
private alias z28:=ENNReal.ofReal_le_ofReal
private alias z29:=ENNReal.rpow_natCast
private alias z30:=ENNReal.mul_lt_top
private alias z31:=ENNReal.rpow_mul
private alias z32:=ENNReal.ofReal_pow
private alias z33:=ENNReal.mul_rpow_of_nonneg
private alias z34:=mul_le_mul_of_nonneg_left
private alias z35:=mul_le_mul_of_nonneg_right
private alias z36:=integral_congr_ae
private alias z37:=ofReal_integral_eq_lintegral_ofReal
private alias z38:=image_eq_zero_of_notMem_tsupport
private alias z39:=measurable_const
private alias z40:=continuous_const
private alias z41:=lintegral_const_mul'
private alias z42:=measurable_fst
private alias z43:=measurable_snd
private alias z44:=tendsto_const_nhds
private alias z45:=measurableSet_Ioi
private alias z46:=integral_const_mul
private alias z47:=lintegral_congr
private alias z48:=norm_nonneg
private alias z49:=sq_nonneg
private alias z50:=one_ne_zero
private alias z51:=Real.rpow_pos_of_pos
private alias z52:=Real.exp_add
private alias z53:=Real.rpow_mul
private alias z54:=Real.rpow_neg
private alias z55:=Real.sqrt_mul
private alias z56:=Real.rpow_add
private alias z57:=ENNReal.rpow_one
private alias z58:=Nat.cast_ofNat
private alias z59:=HasDerivAt.fun_sum
private alias z60:=Finset.sum_const
private alias z61:=ContDiff.sum
private alias z62:=abs_of_nonneg
private alias z63:=abs_nonneg
private alias z64:=zero_le
private alias z65:=mul_nonneg
private alias z66:=div_nonneg
abbrev Conf (N:ℕ):=Fin N → E3
def p214 {N:ℕ} (u g:Conf N→ℂ) (i:Fin N) (a:Fin 3):Prop :=
 ∀ φ : Conf N→ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ →
  ∫ x,u x*(fderiv ℝ φ x (dir i a):ℂ)=-∫ x,g x*(φ x:ℂ)
lemma p186 {N:ℕ}
  (ψ : (Fin N → Fin 2) → Conf N→ℂ)
  (g:(Fin N → Fin 2) → Fin N → Fin 3 → Conf N→ℂ) :
  IsWeakGrad ψ g ↔ ∀ s i a,p214 (ψ s) (g s i a) i a:=by
 constructor
 · intro h s i a φ hφ hs; exact h φ hφ hs s i a
 · intro h φ hφ hs s i a; exact h s i a φ hφ hs
lemma p97 {N:ℕ} {u g₁ g₂ : Conf N→ℂ} {i:Fin N} {a:Fin 3}
  (h₁ : p214 u g₁ i a) (h₂ : p214 u g₂ i a)
  (hg₁ : MemLp g₁ 2) (hg₂ : MemLp g₂ 2) :
  g₁ =ᵐ[volume] g₂:=by
 refine ae_eq_of_integral_contDiff_smul_eq (hg₁.locallyIntegrable one_le_two)
  (hg₂.locallyIntegrable one_le_two) fun φ hφ hs=>?_
 have h1:=h₁ φ (hφ.of_le (by simp)) hs
 have h2:=h₂ φ (hφ.of_le (by simp)) hs
 have heq:∫ x,g₁ x*(φ x:ℂ)=∫ x,g₂ x*(φ x:ℂ):=by
  apply neg_injective
  rw [← h1,← h2]
 simpa [Complex.real_smul,mul_comm] using heq
lemma p229 {N:ℕ}
  {ψ : (Fin N → Fin 2) → Conf N→ℂ}
  {g:(Fin N → Fin 2) → Fin N → Fin 3 → Conf N→ℂ}
  (hg_mem:∀ s i a,MemLp (g s i a) 2) (hg:IsWeakGrad ψ g) :
  kinetic ψ=(1 / 2:ℝ)*∑ s,∑ i,∑ a,∫ x,‖g s i a x‖^2:=by
 have hgw:=(p186 ψ g).mp hg
 have hset:{e | ∃ g',(∀ s i a,MemLp (g' s i a) 2) ∧ IsWeakGrad ψ g' ∧
   e=(1 / 2:ℝ)*∑ s,∑ i,∑ a,∫ x,‖g' s i a x‖^2} =
   {(1 / 2:ℝ)*∑ s,∑ i,∑ a,∫ x,‖g s i a x‖^2}:=by
  ext e
  simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
  constructor
  ·
   rintro ⟨g',hg'_mem,hg',rfl⟩
   have hg'w:=(p186 ψ g').mp hg'
   congr 1
   refine z18 rfl fun s _=>z18 rfl fun i _ =>
    z18 rfl fun a _=>z36 ?_
   filter_upwards [p97 (hg'w s i a) (hgw s i a) (hg'_mem s i a) (hg_mem s i a)]
    with x hx
   rw [hx]
  ·
   rintro rfl
   exact ⟨g,hg_mem,hg,rfl⟩
 unfold kinetic
 rw [hset,csInf_singleton]
noncomputable def p222:(Fin 3→ℝ) ≃ᵐ E3 :=
 Homeomorph.toMeasurableEquiv
  {toFun:=WithLp.toLp 2
   invFun:=WithLp.ofLp
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl
   continuous_toFun:=PiLp.continuous_toLp 2 (fun _:Fin 3=>ℝ)
   continuous_invFun:=PiLp.continuous_ofLp 2 (fun _:Fin 3=>ℝ) }
lemma p78:MeasurePreserving p222 volume volume :=
 PiLp.volume_preserving_toLp (Fin 3)
@[simp] lemma e3MeasEquiv_ofLp (y:Fin 3→ℝ):(p222 y).ofLp=y:=rfl
lemma p128 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g:E→ℝ} (hg:ContDiff ℝ 1 g) (v:E) :
  Continuous (fun x:E=>fderiv ℝ g x v) :=
 (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hg.continuous_fderiv z50)
lemma p215 (a:Fin 3):Continuous (fun x:E3=>x.ofLp a) :=
 (EuclideanSpace.proj (𝕜:=ℝ) a).continuous
lemma p144 (a:Fin 3):ContDiff ℝ 1 (fun x:E3=>x.ofLp a) :=
 (EuclideanSpace.proj (𝕜:=ℝ) a).contDiff
lemma p230 (z:E3):‖z‖^2=∑ a:Fin 3,(z.ofLp a)^2:=by
 rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs,sq_abs]
lemma p163 (a b:Fin 3) :
  (EuclideanSpace.single a (1:ℝ)).ofLp b=if b=a then 1 else 0 :=
 PiLp.single_apply 2 ℝ a (1:ℝ) b
noncomputable def p258 (t y:ℝ):ℝ :=
 (2*Real.pi*t)^(-(1 / 2:ℝ))*Real.exp (-(y^2 / (2*t)))
noncomputable def p252 (t y:ℝ):ℝ :=
 -(y / t)*p258 t y
lemma p231 {t:ℝ} (ht:0 < t) (y:ℝ):0 < p258 t y:=by
 unfold p258
 exact mul_pos (z51 (by positivity) _) (z17 _)
lemma p205 {t:ℝ} (ht:0 < t) (y:ℝ):0 ≤ p258 t y :=
 (p231 ht y).le
lemma p113 {t:ℝ} (ht:0 < t) (y:ℝ) :
  p258 t y=(Real.sqrt (2*Real.pi*t))⁻¹*Real.exp (-(y^2 / (2*t))):=by
 unfold p258
 rw [z54 (by positivity),← Real.sqrt_eq_rpow]
lemma p114 {t:ℝ} (ht:0 < t) (y:ℝ) :
  p258 t y=(Real.sqrt (2*Real.pi*t))⁻¹*Real.exp (-(1 / (2*t))*y^2):=by
 rw [p113 ht y]; congr 2; ring
lemma p164 {t:ℝ} (ht:0 < t):∫ y:ℝ,p258 t y=1:=by
 simp_rw [p114 ht]
 rw [z46,integral_gaussian (1 / (2*t))]
 have hp:Real.pi / (1 / (2*t))=2*Real.pi*t:=by
  have : 2*t≠0:=by positivity
  field_simp
 rw [hp,inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]
lemma p129 {t:ℝ} (ht:0 < t):Integrable (p258 t):=by
 have h:=(integrable_exp_neg_mul_sq (show (0:ℝ) < 1 / (2*t) by positivity)).const_mul
  ((Real.sqrt (2*Real.pi*t))⁻¹)
 exact h.congr (z11 fun y=>(p114 ht y).symm)
lemma p130 {t:ℝ} (ht:0 < t) (y:ℝ) :
  HasDerivAt (p258 t) (p252 t y) y:=by
 have ht0:t≠0:=ht.ne'
 have h1:HasDerivAt (fun x:ℝ=>-(x^2 / (2*t))) (-(y / t)) y:=by
  refine ((hasDerivAt_pow 2 y).div_const (2*t)).neg.congr_deriv ?_
  simp only [z58,show (2:ℕ) - 1=1 from rfl,pow_one]
  field_simp
 refine (h1.exp.const_mul ((2*Real.pi*t)^(-(1 / 2:ℝ)))).congr_deriv ?_
 dsimp [p258,p252]; ring
lemma p61 {t:ℝ} (ht:0 < t) (y:ℝ) :
  HasDerivAt (fun s=>p258 s y) ((1 / 2:ℝ)*((y^2 / t^2 - 1 / t)*p258 t y)) t:=by
 have ht0:t≠0:=ht.ne'
 have hpi:2*Real.pi≠0:=by positivity
 have hlin1:HasDerivAt (fun s:ℝ=>2*Real.pi*s) (2*Real.pi) t:=by
  simpa using (hasDerivAt_id t).const_mul (2*Real.pi)
 have hA:HasDerivAt (fun s:ℝ=>(2*Real.pi*s)^(-(1 / 2:ℝ)))
   (-(1 / 2:ℝ)*t⁻¹*(2*Real.pi*t)^(-(1 / 2:ℝ))) t:=by
  refine (hlin1.rpow_const (p:=-(1 / 2:ℝ)) (Or.inl (by positivity))).congr_deriv ?_
  rw [Real.rpow_sub (by positivity),Real.rpow_one]
  field_simp
 have hlin2:HasDerivAt (fun s:ℝ=>2*s) 2 t:=by
  simpa using (hasDerivAt_id t).const_mul 2
 have hdiv:HasDerivAt (fun s:ℝ=>-(y^2 / (2*s))) (y^2 / (2*t^2)) t:=by
  have hinv:=(hlin2.inv (by positivity:(2*t)≠0)).const_mul (y^2) |>.neg
  have hfun:(fun s:ℝ=>-(y^2 / (2*s)))=(-fun s:ℝ=>y^2*(fun s'=>2*s')⁻¹ s):=by
   funext s; change -(y^2 / (2*s))=-(y^2*(2*s)⁻¹); rw [div_eq_mul_inv]
  rw [hfun]
  refine hinv.congr_deriv ?_
  field_simp
 refine (hA.mul hdiv.exp).congr_deriv ?_
 unfold p258
 field_simp
 ring
lemma p62 {t:ℝ} (ht:0 < t) :
  Integrable (fun y:ℝ => |p252 t y|):=by
 have ht0:t≠0:=ht.ne'
 have heq:(fun y:ℝ => |p252 t y|) =
   fun y=>(Real.sqrt (2*Real.pi*t))⁻¹*t⁻¹*(|y| * Real.exp (-(1 / (2*t))*y^2)):=by
  funext y
  unfold p252
  rw [abs_mul,abs_neg,abs_div,abs_of_pos ht,abs_of_pos (p231 ht y),
   p114 ht y]
  ring
 rw [heq]
 apply Integrable.const_mul
 have h1:IntegrableOn (fun y:ℝ=>y*Real.exp (-(1 / (2*t))*y^2)) (Set.Ioi 0):=by
  have hderiv:∀ y∈Set.Ioi (0:ℝ),
    HasDerivAt (fun x:ℝ=>-t*Real.exp (-(1 / (2*t))*x^2))
     (y*Real.exp (-(1 / (2*t))*y^2)) y:=by
   intro y _
   have hd:HasDerivAt (fun x:ℝ=>-(1 / (2*t))*x^2) (-(y / t)) y:=by
    refine ((hasDerivAt_pow 2 y).const_mul (-(1 / (2*t)))).congr_deriv ?_
    simp only [z58,show (2:ℕ) - 1=1 from rfl,pow_one]
    field_simp
   refine (hd.exp.const_mul (-t)).congr_deriv ?_
   field_simp
  have hnonneg:∀ y∈Set.Ioi (0:ℝ),0 ≤ y*Real.exp (-(1 / (2*t))*y^2) :=
   fun y hy=>z65 (le_of_lt hy) (z17 _).le
  have hlim_top:Tendsto (fun x:ℝ=>-t*Real.exp (-(1 / (2*t))*x^2)) atTop (𝓝 0):=by
   have hcoef:-(1 / (2*t)) < 0:=neg_lt_zero.mpr (by positivity)
   have hbot:Tendsto (fun x:ℝ=>-(1 / (2*t))*x^2) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg hcoef (tendsto_pow_atTop (by norm_num:2≠0))
   simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (-t)
  exact integrableOn_Ioi_deriv_of_nonneg
   ((z40.mul (z15.comp
    (z40.mul (continuous_pow 2)))).continuousWithinAt)
   (fun y hy=>hderiv y hy) hnonneg hlim_top
 have hpos:IntegrableOn (fun y:ℝ => |y| * Real.exp (-(1 / (2*t))*y^2)) (Set.Ioi 0) :=
  h1.congr_fun (fun y hy=>by rw [abs_of_pos hy]) z45
 have hneg:IntegrableOn (fun y:ℝ => |y| * Real.exp (-(1 / (2*t))*y^2)) (Set.Iic 0):=by
  have hici:IntegrableOn (fun y:ℝ => |y| * Real.exp (-(1 / (2*t))*y^2)) (Set.Ici 0) :=
   hpos.congr_set_ae Ioi_ae_eq_Ici.symm
  have hcomp:=(Measure.measurePreserving_neg volume).integrableOn_comp_preimage
   (measurableEmbedding_neg (α:=ℝ)) (s:=Set.Ici 0)
   (f:=fun y:ℝ => |y| * Real.exp (-(1 / (2*t))*y^2))
  have hpre:(Neg.neg:ℝ→ℝ) ⁻¹' Set.Ici 0=Set.Iic 0:=by ext y; simp
  rw [hpre] at hcomp
  have hres:=hcomp.mpr hici
  simpa [Function.comp_def,abs_neg,neg_sq] using hres
 rw [← integrableOn_univ,← Set.Iic_union_Ioi (a:=(0:ℝ))]
 exact hneg.union hpos
lemma p79 {t:ℝ} (ht:0 < t) :
  ∫ y:ℝ,|p252 t y| = Real.sqrt (2 / (Real.pi*t)):=by
 have hpos:∫ y in Set.Ioi (0:ℝ),|p252 t y| = p258 t 0:=by
  have hcongr:∫ y in Set.Ioi (0:ℝ),|p252 t y| = ∫ y in Set.Ioi (0:ℝ),-p252 t y:=by
   refine setIntegral_congr_fun z45 fun y hy=>?_
   have hy0:0 < y:=hy
   unfold p252
   rw [abs_mul,abs_neg,abs_div,abs_of_pos ht,abs_of_pos hy0,
    abs_of_pos (p231 ht y)]
   ring
  rw [hcongr]
  have hderiv:∀ y∈Set.Ici (0:ℝ),HasDerivAt (fun x=>-p258 t x) (-p252 t y) y :=
   fun y _=>(p130 ht y).neg
  have hlim:Tendsto (fun x:ℝ=>-p258 t x) atTop (𝓝 0):=by
   have hbot:Tendsto (fun x:ℝ=>-(x^2 / (2*t))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
     ((tendsto_pow_atTop (by norm_num:2≠0)).atTop_div_const
      (show (0:ℝ) < 2*t by positivity))
   have:=(Real.tendsto_exp_atBot.comp hbot).const_mul ((2*Real.pi*t)^(-(1 / 2:ℝ)))
   simpa [p258] using this.neg
  have hnonneg:∀ y∈Set.Ioi (0:ℝ),0 ≤ -p252 t y:=by
   intro y hy
   have hy0:0 < y:=hy
   unfold p252
   have:=z65 (z66 hy0.le ht.le) (p205 ht y)
   linarith
  have hIoi:=integral_Ioi_of_hasDerivAt_of_nonneg'
   (fun y hy=>hderiv y hy) hnonneg hlim
  simpa using hIoi
 have hneg:∫ y in Set.Iic (0:ℝ),|p252 t y| = p258 t 0:=by
  have hev (y:ℝ):|p252 t (-y)| = |p252 t y| := by
   unfold p252 p258
   rw [neg_sq,show -(-y / t)=y / t by ring,abs_mul,abs_mul (-(y / t)),abs_neg]
  have h:=(Measure.measurePreserving_neg volume).setIntegral_preimage_emb
   (measurableEmbedding_neg (α:=ℝ)) (fun y => |p252 t y|) (Set.Ioi 0)
  have hpre:(Neg.neg:ℝ→ℝ) ⁻¹' Set.Ioi 0=Set.Iio 0:=by ext y; simp
  rw [hpre] at h
  have heq_set:∫ y in Set.Iio (0:ℝ),|p252 t y| = ∫ y in Set.Ioi (0:ℝ),|p252 t y| := by
   rw [← h]; exact setIntegral_congr_fun measurableSet_Iio fun y _=>(hev y).symm
  rw [← setIntegral_congr_set Iio_ae_eq_Iic,heq_set,hpos]
 have hunion:∫ y:ℝ,|p252 t y| =
   (∫ y in Set.Iic (0:ℝ),|p252 t y|)+∫ y in Set.Ioi (0:ℝ),|p252 t y| := by
  rw [← setIntegral_univ,← Set.Iic_union_Ioi (a:=(0:ℝ)),
   setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) z45
    (p62 ht).integrableOn (p62 ht).integrableOn]
 rw [hunion,hneg,hpos,p113 ht 0]
 simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,neg_zero,
  Real.exp_zero,mul_one]
 rw [← two_mul,show 2*(Real.sqrt (2*Real.pi*t))⁻¹=Real.sqrt (4 / (2*Real.pi*t)) by
  rw [Real.sqrt_div (by norm_num),show Real.sqrt 4=2 by norm_num,div_eq_mul_inv]]
 congr 1; ring
noncomputable def p259 (t:ℝ) (z:E3):ℝ :=
 ∏ a:Fin 3,p258 t (z.ofLp a)
noncomputable def p253 (t:ℝ) (a:Fin 3) (z:E3):ℝ :=
 -(z.ofLp a / t)*p259 t z
noncomputable def p265 {N:ℕ} (t:ℝ) (x:Conf N):ℝ :=
 ∏ i:Fin N,p259 t (x i)
noncomputable def p260 {N:ℕ} (t:ℝ) (i:Fin N) (a:Fin 3) (x:Conf N):ℝ :=
 -((x i).ofLp a / t)*p265 t x
lemma p232 {t:ℝ} (ht:0 < t) (z:E3):0 < p259 t z :=
 Finset.prod_pos fun _ _=>p231 ht _
lemma p206 {t:ℝ} (ht:0 < t) (z:E3):0 ≤ p259 t z :=
 (p232 ht z).le
lemma p238 {N:ℕ} {t:ℝ} (ht:0 < t) (x:Conf N):0 < p265 t x :=
 Finset.prod_pos fun _ _=>p232 ht _
lemma p216 {N:ℕ} {t:ℝ} (ht:0 < t) (x:Conf N):0 ≤ p265 t x :=
 (p238 ht x).le
lemma p239 {t:ℝ} (ht:0 < t) (z:E3) :
  p259 t z=(2*Real.pi*t)^(-(3 / 2:ℝ))*Real.exp (-(‖z‖^2 / (2*t))):=by
 unfold p259 p258
 rw [Fin.prod_univ_three,p230 z,Fin.sum_univ_three]
 have hp:(2*Real.pi*t)^(-(1 / 2:ℝ))*(2*Real.pi*t)^(-(1 / 2:ℝ)) *
   (2*Real.pi*t)^(-(1 / 2:ℝ))=(2*Real.pi*t)^(-(3 / 2:ℝ)):=by
  rw [← z56 (by positivity),← z56 (by positivity)]
  congr 1; ring
 have he:Real.exp (-(z.ofLp 0^2 / (2*t)))*Real.exp (-(z.ofLp 1^2 / (2*t))) *
   Real.exp (-(z.ofLp 2^2 / (2*t))) =
   Real.exp (-((z.ofLp 0^2+z.ofLp 1^2+z.ofLp 2^2) / (2*t))):=by
  rw [← z52,← z52]
  congr 1; ring
 calc
  (2*Real.pi*t)^(-(1 / 2:ℝ))*Real.exp (-(z.ofLp 0^2 / (2*t))) *
    ((2*Real.pi*t)^(-(1 / 2:ℝ))*Real.exp (-(z.ofLp 1^2 / (2*t)))) *
    ((2*Real.pi*t)^(-(1 / 2:ℝ))*Real.exp (-(z.ofLp 2^2 / (2*t))))
   = ((2*Real.pi*t)^(-(1 / 2:ℝ))*(2*Real.pi*t)^(-(1 / 2:ℝ)) *
     (2*Real.pi*t)^(-(1 / 2:ℝ))) *
    (Real.exp (-(z.ofLp 0^2 / (2*t)))*Real.exp (-(z.ofLp 1^2 / (2*t))) *
     Real.exp (-(z.ofLp 2^2 / (2*t)))):=by ring
  _=_:=by rw [hp,he]
lemma p233 {n:ℕ} (t:ℝ) (z:E3) (w:Conf n) :
  p265 t (Fin.cons z w)=p259 t z*p265 t w:=by
 unfold p265
 exact Fin.prod_univ_succ (fun i=>p259 t ((Fin.cons z w:Conf (n+1)) i))
lemma p1 {α : Type*} [MeasureSpace α] [SigmaFinite (volume:Measure α)]
  {m:ℕ} (f:Fin m→α→ℝ) (hf:∀ i,Integrable (f i)) :
  Integrable (fun x:Fin m→α=>∏ i,f i (x i)) ∧
  (∫ x:Fin m→α,∏ i,f i (x i))=∏ i,∫ a:α,f i a:=by
 induction m with
 | zero =>
  constructor
  ·
   simp only [Finset.univ_eq_empty,Finset.prod_empty]
   have hfin:(volume:Measure (Fin 0→α)) Set.univ=1:=by
    change (Measure.pi fun _:Fin 0=>(volume:Measure α)) Set.univ=1
    rw [Measure.pi_univ]; simp
   exact ⟨aestronglyMeasurable_const,by simp [HasFiniteIntegral,hfin]⟩
  ·
   simp only [Finset.univ_eq_empty,Finset.prod_empty,integral_const,smul_eq_mul,mul_one]
   rw [measureReal_def]
   change ((Measure.pi fun _:Fin 0=>(volume:Measure α)) Set.univ).toReal=1
   rw [Measure.pi_univ]; simp
 | succ k ih =>
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+1)=>α) 0
  have hm:=(volume_preserving_piFinSuccAbove (fun _:Fin (k+1)=>α) 0).symm
  obtain ⟨hrest_int,hrest_eq⟩:=ih (fun j=>f j.succ) (fun j=>hf j.succ)
  have hprod_int:Integrable (fun p:α × (Fin k→α)=>f 0 p.1*∏ j:Fin k,f j.succ (p.2 j))
    (volume.prod volume):=(hf 0).mul_prod hrest_int
  have hcomp:(fun p:α × (Fin k→α)=>∏ i:Fin (k+1),f i (e.symm p i)) =
    fun p=>f 0 p.1*∏ j:Fin k,f j.succ (p.2 j):=by
   funext p
   rw [Fin.prod_univ_succ]
   simp [e]
  constructor
  ·
   rw [← hm.integrable_comp_emb e.symm.measurableEmbedding]
   exact hprod_int.congr (z11 fun p=>(congrFun hcomp p).symm)
  ·
   rw [← hm.integral_comp e.symm.measurableEmbedding,
     show (fun p=>∏ i:Fin (k+1),f i (e.symm p i)) =
      fun p=>f 0 p.1*∏ j:Fin k,f j.succ (p.2 j) from hcomp]
   change ∫ p:α × (Fin k→α),f 0 p.1*∏ j:Fin k,f j.succ (p.2 j) ∂(volume.prod volume)=_
   rw [integral_prod_mul (f:=f 0) (g:=fun y:Fin k→α=>∏ j:Fin k,f j.succ (y j)),
     hrest_eq,Fin.prod_univ_succ]
lemma p131 {t:ℝ} (ht:0 < t):Integrable (p259 t):=by
 have hm:=p78
 rw [← hm.integrable_comp_emb p222.measurableEmbedding]
 exact (p1 (fun _:Fin 3=>p258 t)
  (fun _=>p129 ht)).1.congr (z11 fun y=>by
   simp [p259])
lemma p165 {t:ℝ} (ht:0 < t):∫ z:E3,p259 t z=1:=by
 rw [← p78.integral_comp p222.measurableEmbedding]
 have hcongr:(fun y:Fin 3→ℝ=>p259 t (p222 y)) =
   fun y=>∏ a:Fin 3,p258 t (y a):=by
  funext y; simp [p259]
 rw [hcongr,(p1 (fun _:Fin 3=>p258 t)
  (fun _=>p129 ht)).2]
 simp [p164 ht]
lemma p98 {t:ℝ} (ht:0 < t) (a:Fin 3) (z:E3) :
  |p253 t a z| = ∏ b:Fin 3,
   if b=a then |p252 t (z.ofLp b)| else p258 t (z.ofLp b):=by
 unfold p253 p259 p252
 rw [← z22 Finset.univ (fun b:Fin 3=>p258 t (z.ofLp b)) (z21 a)]
 rw [← z22 Finset.univ _ (z21 a)]
 simp only [↓reduceIte]
 rw [show -(z.ofLp a / t)*(p258 t (z.ofLp a)*∏ b∈Finset.univ.erase a,p258 t (z.ofLp b)) =
  (-(z.ofLp a / t)*p258 t (z.ofLp a))*∏ b∈Finset.univ.erase a,p258 t (z.ofLp b) by ring]
 rw [abs_mul]
 congr 1
 rw [Finset.abs_prod]
 refine Finset.prod_congr rfl fun b hb=>?_
 simp [Finset.ne_of_mem_erase hb,abs_of_pos (p231 ht _)]
lemma p63 {t:ℝ} (ht:0 < t) (a:Fin 3) :
  Integrable (fun z:E3 => |p253 t a z|):=by
 rw [← p78.integrable_comp_emb p222.measurableEmbedding]
 let f:Fin 3→ℝ→ℝ:=fun b y=>if b=a then |p252 t y| else p258 t y
 have hf:∀ b,Integrable (f b):=fun b=>by
  dsimp [f]; split_ifs
  · exact p62 ht
  · exact p129 ht
 exact (p1 f hf).1.congr
  (z11 fun y=>by
   dsimp [f,Function.comp_def]
   rw [p98 ht a (p222 y),e3MeasEquiv_ofLp])
lemma p80 {t:ℝ} (ht:0 < t) (a:Fin 3) :
  ∫ z:E3,|p253 t a z| = Real.sqrt (2 / (Real.pi*t)):=by
 rw [← p78.integral_comp p222.measurableEmbedding]
 let f:Fin 3→ℝ→ℝ:=fun b y=>if b=a then |p252 t y| else p258 t y
 have hf:∀ b,Integrable (f b):=fun b=>by
  dsimp [f]; split_ifs
  · exact p62 ht
  · exact p129 ht
 have hcongr:(fun y:Fin 3→ℝ => |p253 t a (p222 y)|) =
   fun y=>∏ b:Fin 3,f b (y b):=by
  funext y; dsimp [f]; rw [p98 ht a (p222 y),e3MeasEquiv_ofLp]
 change ∫ y:Fin 3→ℝ,|p253 t a (p222 y)| = _
 rw [hcongr,(p1 f hf).2]
 rw [← z22 Finset.univ _ (z21 a)]
 simp only [f,↓reduceIte,p79 ht]
 have hrest:∏ b∈Finset.univ.erase a,
   ∫ y:ℝ,(if b=a then |p252 t y| else p258 t y)=1 :=
  Finset.prod_eq_one fun b hb=>by simp [Finset.ne_of_mem_erase hb,p164 ht]
 rw [hrest,mul_one]
lemma p145 {N:ℕ} {t:ℝ} (ht:0 < t):Integrable (p265 (N:=N) t) :=
 (p1 (fun _:Fin N=>p259 t)
  (fun _=>p131 ht)).1
lemma p187 {N:ℕ} {t:ℝ} (ht:0 < t):∫ x:Conf N,p265 t x=1:=by
 unfold p265
 rw [(p1 (fun _:Fin N=>p259 t)
  (fun _=>p131 ht)).2]
 simp [p165 ht]
lemma p115 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3) (x:Conf N) :
  |p260 t i a x| = ∏ j:Fin N,
   if j=i then |p253 t a (x j)| else p259 t (x j):=by
 unfold p260 p265 p253
 rw [← z22 Finset.univ (fun j:Fin N=>p259 t (x j)) (z21 i)]
 rw [← z22 Finset.univ _ (z21 i)]
 simp only [↓reduceIte]
 rw [show -((x i).ofLp a / t)*(p259 t (x i)*∏ j∈Finset.univ.erase i,p259 t (x j)) =
  (-((x i).ofLp a / t)*p259 t (x i))*∏ j∈Finset.univ.erase i,p259 t (x j) by ring]
 rw [abs_mul]
 congr 1
 rw [Finset.abs_prod]
 refine Finset.prod_congr rfl fun j hj=>?_
 simp [Finset.ne_of_mem_erase hj,abs_of_pos (p232 ht _)]
lemma p74 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3) :
  Integrable (fun x:Conf N => |p260 t i a x|):=by
 let f:Fin N → E3→ℝ:=fun j z=>if j=i then |p253 t a z| else p259 t z
 have hf:∀ j,Integrable (f j):=fun j=>by
  dsimp [f]; split_ifs
  · exact p63 ht a
  · exact p131 ht
 exact (p1 f hf).1.congr
  (z11 fun x=>(p115 ht i a x).symm)
lemma p99 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3) :
  ∫ x:Conf N,|p260 t i a x| = Real.sqrt (2 / (Real.pi*t)):=by
 let f:Fin N → E3→ℝ:=fun j z=>if j=i then |p253 t a z| else p259 t z
 have hf:∀ j,Integrable (f j):=fun j=>by
  dsimp [f]; split_ifs
  · exact p63 ht a
  · exact p131 ht
 simp_rw [p115 ht i a]
 change ∫ x:Conf N,∏ j:Fin N,f j (x j)=_
 rw [(p1 f hf).2]
 rw [← z22 Finset.univ _ (z21 i)]
 simp only [f,↓reduceIte,p80 ht a]
 have hrest:∏ j∈Finset.univ.erase i,
   ∫ z:E3,(if j=i then |p253 t a z| else p259 t z)=1 :=
  Finset.prod_eq_one fun j hj=>by simp [Finset.ne_of_mem_erase hj,p165 ht]
 rw [hrest,mul_one]
lemma p234 {N:ℕ} (t:ℝ) (x:Conf N):p265 t (-x)=p265 t x:=by
 unfold p265 p259 p258; simp
lemma p235 {N:ℕ} (t:ℝ) (i:Fin N) (a:Fin 3) (x:Conf N) :
  p260 t i a (-x)=-p260 t i a x:=by
 unfold p260; rw [p234]
 change -(-(x i).ofLp a / t)*p265 t x=-(-((x i).ofLp a / t)*p265 t x); ring
lemma p38 {α : Type*} [MeasureSpace α] [SigmaFinite (volume:Measure α)]
  [InvolutiveNeg α] [MeasurableNeg α] (hα : MeasurePreserving (Neg.neg:α→α) volume volume)
  (hemb:MeasurableEmbedding (Neg.neg:α→α)) :
  ∀ {m:ℕ} (f:(Fin m→α) → ENNReal),∫⁻ x,f (-x)=∫⁻ x,f x
 | 0,f=>by
  have heq:(fun x:Fin 0→α=>f (-x))=f:=funext fun x=>congrArg f (Subsingleton.elim (-x) x)
  rw [heq]
 | k+1,f=>by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+1)=>α) 0
  have hm:=(volume_preserving_piFinSuccAbove (fun _:Fin (k+1)=>α) 0).symm
  have hcomp1:∫⁻ x:Fin (k+1)→α,f (-x) =
    ∫⁻ p:α × (Fin k→α),f (-(e.symm p)) ∂(volume.prod volume) :=
   (hm.lintegral_comp_emb e.symm.measurableEmbedding (fun x=>f (-x))).symm
  have hcomp2:∫⁻ x:Fin (k+1)→α,f x =
    ∫⁻ p:α × (Fin k→α),f (e.symm p) ∂(volume.prod volume) :=
   (hm.lintegral_comp_emb e.symm.measurableEmbedding f).symm
  rw [hcomp1,hcomp2]
  have hneg_e (p:α × (Fin k→α)):-(e.symm p)=e.symm (-p.1,-p.2):=by
   ext i; cases i using Fin.cases with
   | zero=>simp [e]
   | succ j=>simp [e]
  simp_rw [hneg_e]
  have hprod_neg:MeasurePreserving (fun p:α × (Fin k→α)=>(-p.1,-p.2))
    (volume.prod volume) (volume.prod volume) :=
   hα.prod (by
    refine ⟨measurable_neg,?_⟩
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    have hpre:(Neg.neg:(Fin k→α)→(Fin k→α)) ⁻¹' s={x | -x∈s}:=rfl
    rw [← lintegral_indicator_one hs,← lintegral_indicator_one (measurable_neg hs)]
    have hind:(fun x:Fin k→α=>({y | -y∈s}:Set (Fin k→α)).indicator (1:(Fin k→α) → ENNReal) x) =
      fun x=>s.indicator (1:(Fin k→α) → ENNReal) (-x):=by
     funext x; by_cases hx:-x∈s <;> simp [hx]
    change ∫⁻ x:Fin k→α,({y | -y∈s}:Set (Fin k→α)).indicator 1 x=_
    rw [hind]
    exact p38 hα hemb (s.indicator 1))
  have hneg_p_emb:MeasurableEmbedding (fun p:α × (Fin k→α)=>(-p.1,-p.2)) :=
   hemb.prodMap (measurableEmbedding_neg (α:=Fin k→α))
  exact hprod_neg.lintegral_comp_emb hneg_p_emb (fun p=>f (e.symm p))
lemma p25 {N:ℕ} (f:Conf N → ENNReal) :
  ∫⁻ x:Conf N,f (-x)=∫⁻ x:Conf N,f x :=
 p38 (Measure.measurePreserving_neg (volume:Measure E3))
  (measurableEmbedding_neg (α:=E3)) f
lemma p81 {N:ℕ} {K:Conf N→ℝ} (hK:Integrable K) (hKc:Continuous K)
  {f:Conf N→ℂ} (hf:AEMeasurable f volume) :
  ∫⁻ x:Conf N,‖∫ y:Conf N,(K (x - y):ℂ)*f y‖ₑ^2 ≤
   (∫⁻ z:Conf N,‖K z‖ₑ)^2*∫⁻ y:Conf N,‖f y‖ₑ^2:=by
 have hKm (x:Conf N):AEMeasurable (fun y:Conf N=>‖K (x - y)‖ₑ) volume :=
  (hKc.comp (z40.sub continuous_id)).measurable.enorm.aemeasurable
 have hstep (x:Conf N) :
   ‖∫ y:Conf N,(K (x - y):ℂ)*f y‖ₑ^2 ≤
    (∫⁻ y:Conf N,‖K (x - y)‖ₑ)*∫⁻ y:Conf N,‖K (x - y)‖ₑ*‖f y‖ₑ^2:=by
  calc
   ‖∫ y:Conf N,(K (x - y):ℂ)*f y‖ₑ^2
   _ ≤ (∫⁻ y:Conf N,‖(K (x - y):ℂ)*f y‖ₑ)^2:=by
    gcongr; exact enorm_integral_le_lintegral_enorm _
   _=(∫⁻ y:Conf N,‖K (x - y)‖ₑ^(1 / 2:ℝ) *
      (‖K (x - y)‖ₑ^(1 / 2:ℝ)*‖f y‖ₑ))^2:=by
    congr 1; refine z47 fun y=>?_
    rw [enorm_mul,← mul_assoc,
     ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    have hce:‖(K (x - y):ℂ)‖ₑ=‖K (x - y)‖ₑ:=by
     simp [enorm_eq_nnnorm,Complex.nnnorm_real]
    rw [hce]; norm_num
   _ ≤ ((∫⁻ y:Conf N,(‖K (x - y)‖ₑ^(1 / 2:ℝ))^(2:ℝ))^(1 / 2:ℝ) *
      (∫⁻ y:Conf N,(‖K (x - y)‖ₑ^(1 / 2:ℝ)*‖f y‖ₑ)^(2:ℝ))^(1 / 2:ℝ))^2:=by
    gcongr
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume
     (by constructor <;> norm_num:Real.HolderConjugate 2 2)
     ((hKm x).pow_const _) (((hKm x).pow_const _).mul hf.enorm)
   _=(∫⁻ y:Conf N,‖K (x - y)‖ₑ)*∫⁻ y:Conf N,‖K (x - y)‖ₑ*‖f y‖ₑ^2:=by
    have hsq (a:ENNReal):(a^(1 / 2:ℝ))^2=a:=by
     rw [← z29,← z31]; norm_num
    rw [mul_pow,hsq,hsq]
    congr 1
    · refine z47 fun y=>by rw [← z31]; norm_num
    ·
     refine z47 fun y=>?_
     rw [z33 _ _ (by norm_num:(0:ℝ) ≤ 2),
      ← z31]
     norm_num
 have hKint (x:Conf N):∫⁻ y:Conf N,‖K (x - y)‖ₑ=∫⁻ z:Conf N,‖K z‖ₑ:=by
  rw [show (fun y:Conf N=>‖K (x - y)‖ₑ)=fun y=>‖K (-(y - x))‖ₑ by
   funext y; congr 2; abel]
  rw [lintegral_sub_right_eq_self (fun z=>‖K (-z)‖ₑ) x]
  exact p25 (fun z:Conf N=>‖K z‖ₑ)
 calc
  ∫⁻ x:Conf N,‖∫ y:Conf N,(K (x - y):ℂ)*f y‖ₑ^2
  _ ≤ ∫⁻ x:Conf N,(∫⁻ z:Conf N,‖K z‖ₑ)*∫⁻ y:Conf N,‖K (x - y)‖ₑ*‖f y‖ₑ^2 :=
   lintegral_mono fun x=>by rw [← hKint x]; exact hstep x
  _=(∫⁻ z:Conf N,‖K z‖ₑ)*∫⁻ x:Conf N,∫⁻ y:Conf N,‖K (x - y)‖ₑ*‖f y‖ₑ^2 :=
   z41 _ _ (ne_of_lt hK.hasFiniteIntegral)
  _=(∫⁻ z:Conf N,‖K z‖ₑ)*∫⁻ y:Conf N,(∫⁻ x:Conf N,‖K (x - y)‖ₑ)*‖f y‖ₑ^2:=by
   congr 1
   have hmeas:AEMeasurable (fun p:Conf N × Conf N=>‖K (p.1 - p.2)‖ₑ*‖f p.2‖ₑ^2)
     (volume.prod volume) :=
    ((hKc.comp continuous_sub).measurable.enorm.aemeasurable).mul
     ((hf.comp_snd).enorm.pow_const 2)
   rw [lintegral_lintegral_swap hmeas]
   refine z47 fun y=>lintegral_mul_const'' _ ?_
   exact (hKc.comp (continuous_id.sub z40)).measurable.enorm.aemeasurable
  _=(∫⁻ z:Conf N,‖K z‖ₑ)^2*∫⁻ y:Conf N,‖f y‖ₑ^2:=by
   have hshift (y:Conf N):∫⁻ x:Conf N,‖K (x - y)‖ₑ=∫⁻ z:Conf N,‖K z‖ₑ :=
    lintegral_sub_right_eq_self (fun z=>‖K z‖ₑ) y
   simp_rw [hshift]
   rw [z41 _ _ (ne_of_lt hK.hasFiniteIntegral),← mul_assoc,sq]
lemma p6 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ : E→ℝ} (hs:HasCompactSupport φ) (v:E) :
  HasCompactSupport (fun x:E=>fderiv ℝ φ x v) :=
 z12 (hs.fderiv ℝ).isCompact fun x hx =>
  subset_tsupport _ (fun h=>hx (by simp [h]))
lemma p261 (a:Fin 3) (u φ : E3→ℝ)
  (hu:ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (hs:HasCompactSupport φ) :
  ∫ x:E3,u x*fderiv ℝ φ x (EuclideanSpace.single a 1) =
   -∫ x:E3,fderiv ℝ u x (EuclideanSpace.single a 1)*φ x:=by
 let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) a
 have hme:=(volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) a).symm
 let toE3:ℝ × (Fin 2→ℝ) → E3:=fun p=>p222 (e.symm p)
 have hmp:MeasurePreserving toE3 (volume.prod volume) volume:=p78.comp hme
 have hemb:MeasurableEmbedding toE3:=p222.measurableEmbedding.comp e.symm.measurableEmbedding
 have htoE3_apply (r:ℝ) (w:Fin 2→ℝ) (b:Fin 3) :
   (toE3 (r,w)).ofLp b=a.insertNth (α:=fun _=>ℝ) r w b:=by
  simp [toE3,e]
 have hcont_to (w:Fin 2→ℝ):Continuous (fun r:ℝ=>toE3 (r,w)):=by
  refine (PiLp.continuous_toLp 2 (fun _:Fin 3=>ℝ)).comp (continuous_pi fun b=>?_)
  by_cases hb : b=a
  ·
   subst hb
   have : (fun r:ℝ=>(e.symm (r,w)) b)=id:=by funext r; simp [e]
   rw [this]; exact continuous_id
  ·
   obtain ⟨j,rfl⟩:=Fin.exists_succAbove_eq hb
   have : (fun r:ℝ=>(e.symm (r,w)) (a.succAbove j))=fun _=>w j:=by funext r; simp [e]
   rw [this]; exact z40
 have hcomp_deriv (g:E3→ℝ) (hg:ContDiff ℝ 1 g) (s:ℝ) (w:Fin 2→ℝ) :
   HasDerivAt (fun r:ℝ=>g (toE3 (r,w)))
    (fderiv ℝ g (toE3 (s,w)) (EuclideanSpace.single a 1)) s:=by
  have hline:HasDerivAt (fun r:ℝ=>toE3 (r,w)) (EuclideanSpace.single a 1) s:=by
   have heq:(fun r:ℝ=>toE3 (r,w)) =
     fun r=>toE3 (s,w)+(r - s) • EuclideanSpace.single a (1:ℝ):=by
    funext r
    ext b
    change (toE3 (r,w)).ofLp b=(toE3 (s,w)).ofLp b+(r - s)*(EuclideanSpace.single a (1:ℝ)).ofLp b
    rw [htoE3_apply,htoE3_apply,p163]
    by_cases hb : b=a
    · subst hb; simp
    ·
     obtain ⟨j,rfl⟩:=Fin.exists_succAbove_eq hb
     simp [Fin.succAbove_ne]
   rw [heq]
   have hd:=((hasDerivAt_id s).sub_const s).smul_const (EuclideanSpace.single a (1:ℝ))
   exact (hd.const_add (toE3 (s,w))).congr_deriv (by simp)
  exact (hg.differentiable z50 (toE3 (s,w))).hasFDerivAt.comp_hasDerivAt s hline
 have hprod_eq (w:Fin 2→ℝ) :
   ∫ r:ℝ,u (toE3 (r,w))*fderiv ℝ φ (toE3 (r,w)) (EuclideanSpace.single a 1) =
    -∫ r:ℝ,fderiv ℝ u (toE3 (r,w)) (EuclideanSpace.single a 1)*φ (toE3 (r,w)):=by
  have hcs_r:HasCompactSupport (fun r:ℝ=>φ (toE3 (r,w))):=by
   have hce:IsClosedEmbedding (fun r:ℝ=>toE3 (r,w)):=by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap (hcont_to w) ?_ ?_
    ·
     intro r₁ r₂ hr
     have:=congrArg (fun x:E3=>x.ofLp a) hr
     simpa [htoE3_apply] using this
    ·
     intro s hs_closed
     have hsub:(fun r:ℝ=>toE3 (r,w)) '' s =
       (fun x:E3=>x.ofLp a) ⁻¹' s ∩
        ⋂ j:Fin 2,{x:E3 | x.ofLp (a.succAbove j)=w j}:=by
      ext x; constructor
      ·
       rintro ⟨r,hr,rfl⟩
       exact ⟨by simpa [htoE3_apply] using hr,Set.mem_iInter.mpr fun j=>by simp [htoE3_apply]⟩
      ·
       rintro ⟨hx1,hx2⟩
       refine ⟨x.ofLp a,hx1,?_⟩
       ext b
       rw [htoE3_apply]
       by_cases hb : b=a
       · subst hb; simp
       ·
        obtain ⟨j,rfl⟩:=Fin.exists_succAbove_eq hb
        simpa using (Set.mem_iInter.mp hx2 j).symm
     rw [hsub]
     refine IsClosed.inter (hs_closed.preimage (p215 a)) ?_
     exact isClosed_iInter fun j=>isClosed_eq (p215 (a.succAbove j)) z40
   exact hs.comp_isClosedEmbedding hce
  obtain ⟨R,hR⟩:=hcs_r.isCompact.isBounded.subset_closedBall (0:ℝ)
  have hzero (r:ℝ) (hr:R < |r|):φ (toE3 (r,w))=0:=by
   by_contra hne
   have hmem:r∈closedBall (0:ℝ) R:=hR (subset_tsupport _ hne)
   rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hmem
   linarith
  have hzero_d (r:ℝ) (hr:R < |r|) :
    fderiv ℝ φ (toE3 (r,w)) (EuclideanSpace.single a 1)=0:=by
   have hev:(fun s:ℝ=>φ (toE3 (s,w))) =ᶠ[𝓝 r] fun _=>(0:ℝ):=by
    filter_upwards [(isOpen_lt z40 continuous_abs).mem_nhds hr] with s hs_gt
    exact hzero s hs_gt
   exact (hcomp_deriv φ hφ r w).unique ((hasDerivAt_const r 0).congr_of_eventuallyEq hev)
  let M:ℝ:=max R 0+1
  have hMpos:0 < M:=by dsimp [M]; linarith [le_max_right R 0]
  have hRM:R < M:=by dsimp [M]; linarith [le_max_left R 0]
  have habs_of_not_Ioc (r:ℝ) (hr:r ∉ Set.Ioc (-M) M):R < |r| := by
   rw [Set.mem_Ioc,not_and_or,not_lt,not_le] at hr
   rcases hr with h | h
   · rw [abs_of_neg (by linarith)]; linarith
   · rw [abs_of_pos (by linarith)]; linarith
  have hL:∫ r:ℝ,u (toE3 (r,w))*fderiv ℝ φ (toE3 (r,w)) (EuclideanSpace.single a 1) =
    ∫ r in (-M)..M,u (toE3 (r,w))*fderiv ℝ φ (toE3 (r,w)) (EuclideanSpace.single a 1):=by
   rw [intervalIntegral.integral_of_le (by linarith:-M ≤ M)]
   symm
   exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr=>by
    rw [hzero_d r (habs_of_not_Ioc r hr),mul_zero]
  have hR':∫ r:ℝ,fderiv ℝ u (toE3 (r,w)) (EuclideanSpace.single a 1)*φ (toE3 (r,w)) =
    ∫ r in (-M)..M,fderiv ℝ u (toE3 (r,w)) (EuclideanSpace.single a 1)*φ (toE3 (r,w)):=by
   rw [intervalIntegral.integral_of_le (by linarith:-M ≤ M)]
   symm
   exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr=>by
    rw [hzero r (habs_of_not_Ioc r hr),mul_zero]
  rw [hL,hR']
  have hcu':Continuous (fun r:ℝ=>fderiv ℝ u (toE3 (r,w)) (EuclideanSpace.single a 1)) :=
   (p128 hu _).comp (hcont_to w)
  have hcφ':Continuous (fun r:ℝ=>fderiv ℝ φ (toE3 (r,w)) (EuclideanSpace.single a 1)) :=
   (p128 hφ _).comp (hcont_to w)
  have hibp:=intervalIntegral.integral_mul_deriv_eq_deriv_mul
   (a:=-M) (b:=M)
   (u:=fun r=>u (toE3 (r,w)))
   (u':=fun r=>fderiv ℝ u (toE3 (r,w)) (EuclideanSpace.single a 1))
   (v:=fun r=>φ (toE3 (r,w)))
   (v':=fun r=>fderiv ℝ φ (toE3 (r,w)) (EuclideanSpace.single a 1))
   (fun r _=>hcomp_deriv u hu r w)
   (fun r _=>hcomp_deriv φ hφ r w)
   (hcu'.intervalIntegrable (-M) M) (hcφ'.intervalIntegrable (-M) M)
  have hb1:φ (toE3 (M,w))=0:=hzero M (by rw [abs_of_pos hMpos]; exact hRM)
  have hb2:φ (toE3 (-M,w))=0:=hzero (-M) (by rw [abs_neg,abs_of_pos hMpos]; exact hRM)
  rw [hb1,hb2] at hibp
  linarith
 have hi1:Integrable (fun x:E3=>u x*fderiv ℝ φ x (EuclideanSpace.single a 1)) :=
  (hu.continuous.mul (p128 hφ _)).integrable_of_hasCompactSupport
   (p6 hs _).mul_left
 have hi2:Integrable (fun x:E3=>fderiv ℝ u x (EuclideanSpace.single a 1)*φ x) :=
  ((p128 hu _).mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
 rw [← hmp.integral_comp hemb,← hmp.integral_comp hemb]
 rw [integral_prod_symm (fun p=>u (toE3 p)*fderiv ℝ φ (toE3 p) (EuclideanSpace.single a 1))
    ((hmp.integrable_comp_emb hemb).mpr hi1),
   integral_prod_symm (fun p=>fderiv ℝ u (toE3 p) (EuclideanSpace.single a 1)*φ (toE3 p))
    ((hmp.integrable_comp_emb hemb).mpr hi2),
   ← integral_neg]
 exact z36 (z11 hprod_eq)
lemma p64 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g:E→ℝ} {x:E} (hg:DifferentiableAt ℝ g x) (v:E) :
  HasDerivAt (fun s:ℝ=>g (x+s • v)) (fderiv ℝ g x v) (0:ℝ):=by
 have hline:HasDerivAt (fun s:ℝ=>x+s • v) v (0:ℝ) :=
  (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
 have hfd:HasFDerivAt g (fderiv ℝ g x) (x+(0:ℝ) • v):=by
  simpa only [zero_smul,add_zero] using hg.hasFDerivAt
 exact hfd.comp_hasDerivAt (0:ℝ) hline
lemma p100 {φ : E3→ℝ} (hφ : ContDiff ℝ 1 φ) (hs:HasCompactSupport φ) (c:E3) :
  Integrable (fun x:E3=>φ x^2 / ‖x - c‖^2) ∧
  ∫ x:E3,φ x^2 / ‖x - c‖^2 ≤
   4*∑ a:Fin 3,∫ x:E3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2:=by
 have hφ2:ContDiff ℝ 1 (fun x:E3=>φ x^2):=hφ.pow 2
 have hs2:HasCompactSupport (fun x:E3=>φ x^2) :=
  z12 hs.isCompact fun x hx =>
   subset_tsupport _ (by simpa using hx)
 have hD_int_a (a:Fin 3):Integrable (fun x:E3 =>
   (fderiv ℝ φ x (EuclideanSpace.single a 1))^2) :=
  ((p128 hφ _).pow 2).integrable_of_hasCompactSupport
   (z12 (hs.fderiv ℝ).isCompact
    fun x hx=>subset_tsupport _ (fun h=>hx (by simp [h])))
 have hD_int:Integrable (fun x:E3 =>
   ∑ a:Fin 3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2) :=
  integrable_finsetSum Finset.univ fun a _=>hD_int_a a
 have hstep (ε : ℝ) (hε : 0 < ε) :
   ∫ x:E3,φ x^2 / (‖x - c‖^2+ε^2) ≤
    4*∑ a:Fin 3,∫ x:E3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2:=by
  let r2:E3→ℝ:=fun x=>‖x - c‖^2+ε^2
  let w:Fin 3 → E3→ℝ:=fun a x=>(x - c).ofLp a / r2 x
  have hr2_pos (x:E3):0 < r2 x:=by dsimp [r2]; positivity
  have hr2_cd:ContDiff ℝ 1 r2:=by
   have : r2=fun y:E3=>(∑ b:Fin 3,(y.ofLp b - c.ofLp b)^2)+ε^2:=by
    funext y; dsimp [r2]; rw [p230]; rfl
   rw [this]
   refine (z61 fun b _=>?_).add contDiff_const
   exact ((p144 b).sub contDiff_const).pow 2
  have hw_cd (a:Fin 3):ContDiff ℝ 1 (w a) :=
   ContDiff.div ((p144 a).comp (contDiff_id.sub contDiff_const)) hr2_cd
    (fun x=>(hr2_pos x).ne')
  have hdiv (x:E3) :
    ∑ a:Fin 3,fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
     (‖x - c‖^2+3*ε^2) / (r2 x)^2:=by
   have hterm (a:Fin 3) :
     fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
      (r2 x - 2*((x - c).ofLp a)^2) / (r2 x)^2:=by
    have hf:HasDerivAt (fun s:ℝ=>w a (x+s • EuclideanSpace.single a (1:ℝ)))
      (fderiv ℝ (w a) x (EuclideanSpace.single a (1:ℝ))) (0:ℝ) :=
     p64 ((hw_cd a).differentiable z50 x) _
    have hnum:HasDerivAt (fun s:ℝ=>(x+s • EuclideanSpace.single a (1:ℝ) - c).ofLp a) 1 0:=by
     have : (fun s:ℝ=>(x+s • EuclideanSpace.single a (1:ℝ) - c).ofLp a) =
       fun s=>(x - c).ofLp a+s:=by
      funext s
      change (x.ofLp a+s*(EuclideanSpace.single a (1:ℝ)).ofLp a) - c.ofLp a =
       (x.ofLp a - c.ofLp a)+s
      rw [p163]; simp; ring
     rw [this]
     exact ((hasDerivAt_id (0:ℝ)).const_add ((x - c).ofLp a)).congr_deriv (by simp)
    have hden:HasDerivAt (fun s:ℝ=>r2 (x+s • EuclideanSpace.single a (1:ℝ)))
      (2*(x - c).ofLp a) 0:=by
     have : (fun s:ℝ=>r2 (x+s • EuclideanSpace.single a (1:ℝ))) =
       fun s=>((x - c).ofLp a+s)^2 +
        (∑ b∈Finset.univ.erase a,((x - c).ofLp b)^2)+ε^2:=by
      funext s
      dsimp [r2]
      rw [p230,← Finset.add_sum_erase Finset.univ _ (z21 a)]
      congr 1; congr 1
      ·
       congr 1
       change (x.ofLp a+s*(EuclideanSpace.single a (1:ℝ)).ofLp a) - c.ofLp a =
        (x.ofLp a - c.ofLp a)+s
       rw [p163]; simp; ring
      ·
       refine z18 rfl fun b hb=>?_
       congr 1
       change (x.ofLp b+s*(EuclideanSpace.single a (1:ℝ)).ofLp b) - c.ofLp b =
        x.ofLp b - c.ofLp b
       rw [p163,if_neg (Finset.ne_of_mem_erase hb)]; ring
     rw [this]
     have hd:=((((hasDerivAt_id (0:ℝ)).const_add ((x - c).ofLp a)).pow 2).add_const
      (∑ b∈Finset.univ.erase a,((x - c).ofLp b)^2)).add_const (ε^2)
     exact hd.congr_deriv (by simp [two_mul])
    have hq:=hnum.fun_div hden (by simpa using (hr2_pos x).ne')
    rw [hf.unique hq]
    simp only [zero_smul,add_zero,one_mul]; ring
   simp_rw [hterm,← Finset.sum_div,Finset.sum_sub_distrib,z60,Finset.card_fin,
    nsmul_eq_mul,← z24,← p230 (x - c)]
   dsimp [r2]; ring
  have hibp_sum:∫ x:E3,(∑ a:Fin 3,fderiv ℝ (w a) x (EuclideanSpace.single a 1))*φ x^2 =
    -2*∫ x:E3,φ x*∑ a:Fin 3,w a x*fderiv ℝ φ x (EuclideanSpace.single a 1):=by
   have hiL (a:Fin 3):Integrable (fun x:E3 =>
     fderiv ℝ (w a) x (EuclideanSpace.single a 1)*φ x^2) :=
    ((p128 (hw_cd a) _).mul hφ2.continuous).integrable_of_hasCompactSupport
     hs2.mul_left
   have hiR (a:Fin 3):Integrable (fun x:E3 =>
     w a x*fderiv ℝ (fun y=>φ y^2) x (EuclideanSpace.single a 1)) :=
    ((hw_cd a).continuous.mul (p128 hφ2 _)).integrable_of_hasCompactSupport
     (p6 hs2 _).mul_left
   have hfd (x:E3) (a:Fin 3) :
     fderiv ℝ (fun y=>φ y^2) x (EuclideanSpace.single a 1) =
      2*φ x*fderiv ℝ φ x (EuclideanSpace.single a 1):=by
    have h1:=p64 (hφ2.differentiable z50 x) (EuclideanSpace.single a (1:ℝ))
    have h2:=p64 (hφ.differentiable z50 x) (EuclideanSpace.single a (1:ℝ))
    have h2p:HasDerivAt (fun s:ℝ=>φ (x+s • EuclideanSpace.single a (1:ℝ))^2)
      (2*φ x*fderiv ℝ φ x (EuclideanSpace.single a (1:ℝ))) (0:ℝ) :=
     (h2.pow 2).congr_deriv (by simp [mul_assoc])
    exact h1.unique h2p
   have hlhs:∫ x:E3,(∑ a:Fin 3,fderiv ℝ (w a) x (EuclideanSpace.single a 1))*φ x^2 =
     ∑ a:Fin 3,∫ x:E3,fderiv ℝ (w a) x (EuclideanSpace.single a 1)*φ x^2:=by
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum Finset.univ fun a _=>hiL a
   rw [hlhs]
   have hstep_a (a:Fin 3) :
     ∫ x:E3,fderiv ℝ (w a) x (EuclideanSpace.single a 1)*φ x^2 =
      -∫ x:E3,w a x*fderiv ℝ (fun y=>φ y^2) x (EuclideanSpace.single a 1):=by
    linarith [p261 a (w a) (fun y=>φ y^2) (hw_cd a) hφ2 hs2]
   simp_rw [hstep_a,Finset.sum_neg_distrib,← integral_finsetSum Finset.univ fun a _=>hiR a]
   rw [show -∫ x:E3,∑ a:Fin 3,w a x*fderiv ℝ (fun y=>φ y^2) x (EuclideanSpace.single a 1) =
     -∫ x:E3,2*(φ x*∑ a:Fin 3,w a x*fderiv ℝ φ x (EuclideanSpace.single a 1)) by
    congr 1; refine z36 (z11 fun x=>?_)
    simp_rw [hfd x]
    rw [z24,z24]
    exact z18 rfl fun a _=>by ring]
   rw [z46]; ring
  have hI_int:Integrable (fun x:E3=>φ x^2 / r2 x) :=
   (hφ2.continuous.div hr2_cd.continuous fun x=>(hr2_pos x).ne').integrable_of_hasCompactSupport
    (z12 hs2.isCompact fun x hx =>
     subset_tsupport _ (fun h=>hx (by simp [h])))
  have hL_int:Integrable (fun x:E3 =>
    (∑ a:Fin 3,fderiv ℝ (w a) x (EuclideanSpace.single a 1))*φ x^2) :=
   ((continuous_finsetSum Finset.univ fun a _ =>
    p128 (hw_cd a) _).mul hφ2.continuous).integrable_of_hasCompactSupport hs2.mul_left
  have hle1:∫ x:E3,φ x^2 / r2 x ≤
    ∫ x:E3,(∑ a:Fin 3,fderiv ℝ (w a) x (EuclideanSpace.single a 1))*φ x^2:=by
   refine integral_mono hI_int hL_int fun x=>?_
   rw [hdiv x]
   have hfrac:1 / r2 x ≤ (‖x - c‖^2+3*ε^2) / (r2 x)^2:=by
    rw [div_le_div_iff₀ (hr2_pos x) (pow_pos (hr2_pos x) 2)]
    dsimp [r2]; nlinarith [z49 ε,z49 ‖x - c‖]
   simpa [div_eq_inv_mul,mul_comm] using z35 hfrac (z49 (φ x))
  have hle2:-2*∫ x:E3,φ x*∑ a:Fin 3,w a x*fderiv ℝ φ x (EuclideanSpace.single a 1) ≤
    (1 / 2:ℝ)*(∫ x:E3,φ x^2 / r2 x) +
     2*∫ x:E3,∑ a:Fin 3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2:=by
   rw [← z46,← z46,← z46,
     ← integral_add (hI_int.const_mul _) (hD_int.const_mul _)]
   refine integral_mono ?_ ((hI_int.const_mul _).add (hD_int.const_mul _)) fun x=>?_
   ·
    have hcont:Continuous (fun y:E3=>φ y*∑ a:Fin 3,
      w a y*fderiv ℝ φ y (EuclideanSpace.single a 1)) :=
     hφ.continuous.mul (continuous_finsetSum Finset.univ fun a _ =>
      (hw_cd a).continuous.mul (p128 hφ _))
    exact (hcont.integrable_of_hasCompactSupport hs.mul_right).const_mul (-2)
   ·
    have hw_sq:∑ a:Fin 3,(w a x)^2 ≤ 1 / r2 x:=by
     dsimp [w]
     simp_rw [div_pow,← Finset.sum_div]
     rw [show (∑ i:Fin 3,(x.ofLp i - c.ofLp i)^2)=‖x - c‖^2 by rw [p230]; rfl]
     rw [div_le_div_iff₀ (pow_pos (hr2_pos x) 2) (hr2_pos x)]
     dsimp [r2]; nlinarith [z49 ε,z49 ‖x - c‖]
    have hcs:(∑ a:Fin 3,w a x*fderiv ℝ φ x (EuclideanSpace.single a 1))^2 ≤
      (∑ a:Fin 3,(w a x)^2) *
       ∑ a:Fin 3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2 :=
     Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hcs':(∑ a:Fin 3,w a x*fderiv ℝ φ x (EuclideanSpace.single a 1))^2 ≤
      (1 / r2 x)*∑ a:Fin 3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2 :=
     hcs.trans (z35 hw_sq (Finset.sum_nonneg fun _ _=>z49 _))
    set D:=∑ a:Fin 3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2
    set S:=∑ a:Fin 3,w a x*fderiv ℝ φ x (EuclideanSpace.single a 1)
    have hDnn:0 ≤ D:=Finset.sum_nonneg fun _ _=>z49 _
    have hSabs:|S| ≤ Real.sqrt (D / r2 x):=by
     rw [← Real.sqrt_sq_eq_abs]
     exact Real.sqrt_le_sqrt (by simpa [div_eq_inv_mul,mul_comm] using hcs')
    have hterm:-2*(φ x*S) ≤ 2*(|φ x| * Real.sqrt (D / r2 x)):=by
     calc
      -2*(φ x*S) ≤ 2 * |φ x*S| := by linarith [neg_le_abs (φ x*S)]
      _=2*(|φ x| * |S|):=by rw [abs_mul]
      _ ≤ 2*(|φ x| * Real.sqrt (D / r2 x)) :=
       z34 (z34 hSabs (z63 _)) (by norm_num)
    have hprod:2*(|φ x| * Real.sqrt (D / r2 x)) ≤ (1 / 2:ℝ)*(φ x^2 / r2 x)+2*D:=by
     rw [Real.sqrt_div hDnn]
     have hsq:0 ≤ (|φ x| / Real.sqrt (r2 x) - 2*Real.sqrt D)^2:=z49 _
     have hsq':(|φ x| / Real.sqrt (r2 x) - 2*Real.sqrt D)^2 =
       φ x^2 / r2 x - 4*(|φ x| * (Real.sqrt D / Real.sqrt (r2 x)))+4*D:=by
      ring_nf
      rw [sq_abs,Real.sq_sqrt hDnn,inv_pow,Real.sq_sqrt (hr2_pos x).le]
     linarith
    linarith
  have hDsum:∫ x:E3,∑ a:Fin 3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2 =
    ∑ a:Fin 3,∫ x:E3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2 :=
   integral_finsetSum Finset.univ fun a _=>hD_int_a a
  rw [hibp_sum] at hle1
  linarith [hle1.trans hle2,hDsum]
 have hfatou:∫⁻ x:E3,ENNReal.ofReal (φ x^2 / ‖x - c‖^2) ≤
   ENNReal.ofReal (4*∑ a:Fin 3,∫ x:E3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2):=by
  have hlim:∀ᵐ x:E3,
    ENNReal.ofReal (φ x^2 / ‖x - c‖^2) ≤
     liminf (fun k:ℕ=>ENNReal.ofReal (φ x^2 / (‖x - c‖^2+(1 / ((k:ℝ)+1))^2))) atTop:=by
   have hne:∀ᵐ x:E3,x≠c:=by simp [ae_iff,measure_singleton]
   filter_upwards [hne] with x hx
   have ht:Tendsto (fun k:ℕ=>ENNReal.ofReal (φ x^2 / (‖x - c‖^2+(1 / ((k:ℝ)+1))^2)))
     atTop (𝓝 (ENNReal.ofReal (φ x^2 / ‖x - c‖^2))):=by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hε : Tendsto (fun k:ℕ=>(1 / ((k:ℝ)+1))^2) atTop (𝓝 0):=by
     simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2
    have hden:Tendsto (fun k:ℕ=>‖x - c‖^2+(1 / ((k:ℝ)+1))^2)
      atTop (𝓝 (‖x - c‖^2)):=by simpa using z44.add hε
    exact z44.div hden (pow_ne_zero 2 (norm_sub_pos_iff.mpr hx).ne')
   exact ht.liminf_eq.symm.le
  calc
   ∫⁻ x:E3,ENNReal.ofReal (φ x^2 / ‖x - c‖^2)
   _ ≤ ∫⁻ x:E3,liminf (fun k:ℕ =>
      ENNReal.ofReal (φ x^2 / (‖x - c‖^2+(1 / ((k:ℝ)+1))^2))) atTop :=
    lintegral_mono_ae hlim
   _ ≤ liminf (fun k:ℕ=>∫⁻ x:E3,
      ENNReal.ofReal (φ x^2 / (‖x - c‖^2+(1 / ((k:ℝ)+1))^2))) atTop :=
    lintegral_liminf_le fun k=>by
     have hkpos:(0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
     exact (ENNReal.continuous_ofReal.comp
      (hφ2.continuous.div
       (((continuous_norm.comp (continuous_id.sub z40)).pow 2).add z40)
       fun x=>ne_of_gt (add_pos_of_nonneg_of_pos (z49 _) (pow_pos hkpos 2)))).measurable
   _ ≤ ENNReal.ofReal (4*∑ a:Fin 3,∫ x:E3,(fderiv ℝ φ x (EuclideanSpace.single a 1))^2):=by
    refine liminf_le_of_frequently_le' (z11 fun k=>?_).frequently
    have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
    have hint:Integrable (fun x:E3=>φ x^2 / (‖x - c‖^2+(1 / ((k:ℝ)+1))^2)) :=
     (hφ2.continuous.div
      (((continuous_norm.comp (continuous_id.sub z40)).pow 2).add z40)
      fun x=>ne_of_gt (add_pos_of_nonneg_of_pos (z49 _) (pow_pos hε 2)))
     |>.integrable_of_hasCompactSupport
      (z12 hs2.isCompact fun x hx =>
       subset_tsupport _ (fun h=>hx (by simp [h])))
    rw [← z37 hint
     (z11 fun x=>z66 (z49 _)
      (add_nonneg (z49 _) (z49 _)))]
    exact z28 (hstep _ hε)
 have hnonneg:∀ x:E3,0 ≤ φ x^2 / ‖x - c‖^2:=fun x=>z66 (z49 _) (z49 _)
 have hint_lim:Integrable (fun x:E3=>φ x^2 / ‖x - c‖^2):=by
  refine ⟨((hφ2.continuous.measurable).div
    ((continuous_norm.comp (continuous_id.sub z40)).pow 2).measurable).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (z11 hnonneg)]
  exact hfatou.trans_lt ENNReal.ofReal_lt_top
 refine ⟨hint_lim,?_⟩
 rw [← ENNReal.ofReal_le_ofReal_iff (z65 (by norm_num)
  (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>z49 _))]
 rw [z37 hint_lim (z11 hnonneg)]
 exact hfatou
lemma p188 {φ : E3→ℂ} (hφ : ContDiff ℝ 1 φ) (hs:HasCompactSupport φ) (c:E3) :
  ∫ x:E3,‖φ x‖^2 / ‖x - c‖^2 ≤
   4*∑ a:Fin 3,∫ x:E3,‖fderiv ℝ φ x (EuclideanSpace.single a 1)‖^2:=by
 have hre_cd:ContDiff ℝ 1 (fun x:E3=>(φ x).re):=Complex.reCLM.contDiff.comp hφ
 have him_cd:ContDiff ℝ 1 (fun x:E3=>(φ x).im):=Complex.imCLM.contDiff.comp hφ
 have hre_cs:HasCompactSupport (fun x:E3=>(φ x).re) :=
  z12 hs.isCompact fun x hx =>
   subset_tsupport _ (fun h=>hx (by simp [h]))
 have him_cs:HasCompactSupport (fun x:E3=>(φ x).im) :=
  z12 hs.isCompact fun x hx =>
   subset_tsupport _ (fun h=>hx (by simp [h]))
 have hre_fd (x:E3) (a:Fin 3) :
   fderiv ℝ (fun y:E3=>(φ y).re) x (EuclideanSpace.single a 1) =
    (fderiv ℝ φ x (EuclideanSpace.single a 1)).re:=by
  have h:=(Complex.reCLM.hasFDerivAt.comp x (hφ.differentiable z50 x).hasFDerivAt).fderiv
  change (fderiv ℝ (⇑Complex.reCLM ∘ φ) x) (EuclideanSpace.single a 1)=_
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L=>L (EuclideanSpace.single a 1)) h
 have him_fd (x:E3) (a:Fin 3) :
   fderiv ℝ (fun y:E3=>(φ y).im) x (EuclideanSpace.single a 1) =
    (fderiv ℝ φ x (EuclideanSpace.single a 1)).im:=by
  have h:=(Complex.imCLM.hasFDerivAt.comp x (hφ.differentiable z50 x).hasFDerivAt).fderiv
  change (fderiv ℝ (⇑Complex.imCLM ∘ φ) x) (EuclideanSpace.single a 1)=_
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L=>L (EuclideanSpace.single a 1)) h
 have hnorm_sq (z:ℂ):‖z‖^2=z.re^2+z.im^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]; ring
 obtain ⟨hre_int,h1⟩:=p100 hre_cd hre_cs c
 obtain ⟨him_int,h2⟩:=p100 him_cd him_cs c
 have hD_int (f:E3→ℝ) (hf:ContDiff ℝ 1 f) (hfs:HasCompactSupport f) (a:Fin 3) :
   Integrable (fun x:E3=>(fderiv ℝ f x (EuclideanSpace.single a 1))^2) :=
  ((p128 hf _).pow 2).integrable_of_hasCompactSupport
   (z12
    (p6 hfs (EuclideanSpace.single a 1)).isCompact
    fun x hx=>subset_tsupport _ (fun h=>hx (by simp [h])))
 have hlhs:∫ x:E3,‖φ x‖^2 / ‖x - c‖^2 =
   (∫ x:E3,(φ x).re^2 / ‖x - c‖^2)+∫ x:E3,(φ x).im^2 / ‖x - c‖^2:=by
  rw [← integral_add hre_int him_int]
  refine z36 (z11 fun x=>?_)
  dsimp only; rw [hnorm_sq,add_div]
 have hrhs:∑ a:Fin 3,∫ x:E3,‖fderiv ℝ φ x (EuclideanSpace.single a 1)‖^2 =
   (∑ a:Fin 3,∫ x:E3,(fderiv ℝ (fun y=>(φ y).re) x (EuclideanSpace.single a 1))^2) +
   ∑ a:Fin 3,∫ x:E3,(fderiv ℝ (fun y=>(φ y).im) x (EuclideanSpace.single a 1))^2:=by
  rw [← Finset.sum_add_distrib]
  refine z18 rfl fun a _=>?_
  rw [← integral_add (hD_int _ hre_cd hre_cs a) (hD_int _ him_cd him_cs a)]
  refine z36 (z11 fun x=>?_)
  dsimp only; rw [hre_fd,him_fd,hnorm_sq]
 rw [hlhs,hrhs]; linarith
noncomputable def p262:ContDiffBump (0:E3) :=
 ⟨1,2,zero_lt_one,one_lt_two⟩
noncomputable def p246 (R:ℝ) (x:E3):ℝ:=p262 (R⁻¹ • x)
lemma p132 (R:ℝ):ContDiff ℝ 1 (p246 R) :=
 (p262.contDiff (n:=1)).comp (contDiff_id.const_smul R⁻¹)
lemma p26 {R:ℝ} (hR:0 < R):HasCompactSupport (p246 R):=by
 refine z12 (isCompact_closedBall (0:E3) (2*R)) fun x hx=>?_
 have hmem:R⁻¹ • x∈Function.support p262:=hx
 rw [p262.support_eq,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
  abs_of_pos (inv_pos.mpr hR)] at hmem
 rw [mem_closedBall,dist_zero_right]
 have h2:(p262.rOut:ℝ)=2:=rfl
 rw [h2,inv_mul_lt_iff₀ hR] at hmem
 linarith
lemma p166 (R:ℝ) (x:E3):0 ≤ p246 R x:=p262.nonneg
lemma p167 (R:ℝ) (x:E3):p246 R x ≤ 1:=p262.le_one
lemma p168 {R:ℝ} (hR:0 < R) {x:E3} (hx:‖x‖ ≤ R):p246 R x=1:=by
 apply p262.one_of_mem_closedBall
 rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
 change R⁻¹*‖x‖ ≤ 1
 rw [inv_mul_le_iff₀ hR]; linarith
lemma p27 :
  ∃ M:ℝ,0 ≤ M ∧ ∀ (R:ℝ),0 < R→∀ (x:E3) (a:Fin 3),
   |fderiv ℝ (p246 R) x (EuclideanSpace.single a 1)| ≤ M / R:=by
 have hbd (a:Fin 3):∃ Ma:ℝ,0 ≤ Ma ∧ ∀ y:E3,
   |fderiv ℝ p262 y (EuclideanSpace.single a 1)| ≤ Ma:=by
  have hcont:Continuous (fun y:E3 => |fderiv ℝ p262 y (EuclideanSpace.single a 1)|) :=
   continuous_abs.comp (p128 (p262.contDiff (n:=1)) _)
  have hcs:HasCompactSupport (fun y:E3 => |fderiv ℝ p262 y (EuclideanSpace.single a 1)|) :=
   z12
    (p6 p262.hasCompactSupport _).isCompact
    fun y hy=>subset_tsupport _ (by simpa using hy)
  obtain ⟨Ma,hMa⟩:=hcont.bounded_above_of_compact_support hcs
  refine ⟨max Ma 0,le_max_right _ _,fun y=>?_⟩
  exact (le_abs_self _).trans ((hMa y).trans (le_max_left _ _))
 choose Ma hMa_nn hMa using hbd
 refine ⟨∑ a:Fin 3,Ma a,Finset.sum_nonneg fun a _=>hMa_nn a,fun R hR x a=>?_⟩
 have hfd:fderiv ℝ (p246 R) x (EuclideanSpace.single a 1) =
   R⁻¹*fderiv ℝ p262 (R⁻¹ • x) (EuclideanSpace.single a 1):=by
  have h1:=p64 ((p132 R).differentiable z50 x)
   (EuclideanSpace.single a (1:ℝ))
  have h2:=p64 ((p262.contDiff (n:=1)).differentiable z50 (R⁻¹ • x))
   (EuclideanSpace.single a (1:ℝ))
  have h2s:HasDerivAt (fun s:ℝ=>p262 (R⁻¹ • x+(R⁻¹*s) • EuclideanSpace.single a (1:ℝ)))
    (R⁻¹*fderiv ℝ p262 (R⁻¹ • x) (EuclideanSpace.single a 1)) (0:ℝ):=by
   have hlin:HasDerivAt (fun s:ℝ=>R⁻¹*s) R⁻¹ (0:ℝ):=by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul R⁻¹
   have h2':HasDerivAt (fun s:ℝ=>p262 (R⁻¹ • x+s • EuclideanSpace.single a (1:ℝ)))
     (fderiv ℝ p262 (R⁻¹ • x) (EuclideanSpace.single a (1:ℝ))) (R⁻¹*0):=by
    simpa only [mul_zero] using h2
   simpa [Function.comp_def,mul_comm] using h2'.comp (0:ℝ) hlin
  have heq:(fun s:ℝ=>p246 R (x+s • EuclideanSpace.single a (1:ℝ))) =
    fun s=>p262 (R⁻¹ • x+(R⁻¹*s) • EuclideanSpace.single a (1:ℝ)):=by
   funext s; simp [p246,smul_add,smul_smul]
  exact (heq ▸ h1).unique h2s
 rw [hfd,abs_mul,abs_of_pos (inv_pos.mpr hR),div_eq_inv_mul]
 refine z34 ((hMa a (R⁻¹ • x)).trans ?_) (inv_pos.mpr hR).le
 exact Finset.single_le_sum (fun b _=>hMa_nn b) (z21 a)
noncomputable def p254 {N:ℕ} (t:ℝ) (f:Conf N→ℂ) (x:Conf N):ℂ :=
 ∫ y:Conf N,(p265 t (x - y):ℂ)*f y
noncomputable def p247 {N:ℕ} (t:ℝ) (i:Fin N) (a:Fin 3) (f:Conf N→ℂ) (x:Conf N):ℂ :=
 ∫ y:Conf N,(p260 t i a (x - y):ℂ)*f y
lemma p51 {N:ℕ} {t:ℝ} (ht:0 < t)
  {f:Conf N→ℂ} (hf:AEMeasurable f volume) :
  ∫⁻ x:Conf N,‖p254 t f x‖ₑ^2 ≤ ∫⁻ y:Conf N,‖f y‖ₑ^2:=by
 have hcont:Continuous (p265 (N:=N) t):=by
  unfold p265 p259 p258
  exact continuous_finsetProd _ fun i _=>continuous_finsetProd _ fun a _ =>
   z40.mul (z15.comp
    ((((p215 a).comp (continuous_apply i)).pow 2 |>.div_const _).neg))
 have hle:=p81 (p145 ht) hcont hf
 have hnorm1:∫⁻ z:Conf N,‖p265 t z‖ₑ=1:=by
  have hnn:∀ z:Conf N,0 ≤ p265 t z:=p216 ht
  calc
   ∫⁻ z:Conf N,‖p265 t z‖ₑ
   _=∫⁻ z:Conf N,ENNReal.ofReal (p265 t z) :=
    z47 fun z=>by rw [Real.enorm_eq_ofReal (hnn z)]
   _=ENNReal.ofReal (∫ z:Conf N,p265 t z) :=
    (z37 (p145 ht) (z11 hnn)).symm
   _=1:=by rw [p187 ht,ENNReal.ofReal_one]
 simpa [p254,hnorm1] using hle
lemma p189 {N:ℕ} (t:ℝ) (f:Conf N→ℂ) (x:Conf N) :
  p254 t f x=∫ z:Conf N,(p265 t z:ℂ)*f (x - z):=by
 unfold p254
 rw [show (fun y:Conf N=>(p265 t (x - y):ℂ)*f y) =
   fun y=>(p265 t (-(y - x)):ℂ)*f y by funext y; congr 3; abel]
 have hneg:∫ z:Conf N,(p265 t (-z):ℂ)*f (z+x) =
   ∫ z:Conf N,(p265 t z:ℂ)*f (x - z):=by
  have hmp:MeasurePreserving (Neg.neg:Conf N → Conf N) volume volume:=by
   refine ⟨measurable_neg,?_⟩
   ext s hs
   rw [Measure.map_apply measurable_neg hs,← lintegral_indicator_one hs,
     ← lintegral_indicator_one (measurable_neg hs)]
   have hind:(fun z:Conf N=>((Neg.neg:Conf N → Conf N) ⁻¹' s).indicator (1:Conf N → ENNReal) z) =
     fun z=>s.indicator (1:Conf N → ENNReal) (-z):=by
    funext z; by_cases hz:-z∈s <;> simp [hz]
   rw [hind]
   exact p25 (s.indicator 1)
  rw [← hmp.integral_comp (measurableEmbedding_neg (α:=Conf N))]
  refine z36 (z11 fun z=>?_)
  simp [sub_eq_add_neg,add_comm]
 rw [← hneg]
 rw [show ∫ y:Conf N,(p265 t (-(y - x)):ℂ)*f y =
   ∫ y:Conf N,(p265 t (-(y - x)):ℂ)*f ((y - x)+x) by simp]
 exact integral_sub_right_eq_self (fun z:Conf N=>(p265 t (-z):ℂ)*f (z+x)) x
lemma p28 (N:ℕ) :
  MeasurePreserving (Neg.neg:Conf N → Conf N) volume volume:=by
 refine ⟨measurable_neg,?_⟩
 ext s hs
 rw [Measure.map_apply measurable_neg hs,← lintegral_indicator_one hs,
   ← lintegral_indicator_one (measurable_neg hs)]
 have hind:(fun z:Conf N=>((Neg.neg:Conf N → Conf N) ⁻¹' s).indicator (1:Conf N → ENNReal) z) =
   fun z=>s.indicator (1:Conf N → ENNReal) (-z):=by
  funext z; by_cases hz:-z∈s <;> simp [hz]
 rw [hind]
 exact p25 (s.indicator 1)
lemma p146 {N:ℕ} (t:ℝ):Continuous (p265 (N:=N) t):=by
 unfold p265 p259 p258
 refine continuous_finsetProd _ fun i _=>continuous_finsetProd _ fun a _ =>
  z40.mul (z15.comp ?_)
 have hc:Continuous (fun x:Conf N=>(x i).ofLp a) :=
  (p215 a).comp (continuous_apply i)
 exact ((hc.pow 2).div_const (2*t)).neg
lemma p133 {N:ℕ} (t:ℝ) (i:Fin N) (a:Fin 3) :
  Continuous (p260 (N:=N) t i a):=by
 unfold p260
 exact ((((p215 a).comp (continuous_apply i)).div_const t).neg).mul (p146 t)
lemma p82 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s:Finset ι) (f:ι → E→ℝ) (hf:∀ i∈s,ContDiff ℝ 1 (f i)) :
  ContDiff ℝ 1 (fun x=>∏ i∈s,f i x):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using contDiff_const
 | insert a t hat ih =>
  have hfun:(fun x=>∏ i∈insert a t,f i x)=fun x=>f a x*∏ i∈t,f i x:=by
   funext x; exact Finset.prod_insert hat
  rw [hfun]
  exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))
lemma p190 {N:ℕ} (t:ℝ):ContDiff ℝ 1 (p265 (N:=N) t):=by
 unfold p265 p259 p258
 refine p82 _ _ fun i _=>p82 _ _ fun a _=>?_
 refine contDiff_const.mul (Real.contDiff_exp.comp ?_)
 exact ((((EuclideanSpace.proj (𝕜:=ℝ) a).contDiff.comp (contDiff_apply ℝ E3 i)).pow 2).div_const _).neg
lemma p147 {N:ℕ} {t:ℝ} (ht:0 < t) (x:Conf N) (i:Fin N) (a:Fin 3) :
  HasDerivAt (fun s:ℝ=>p265 t (x+s • dir i a)) (p260 t i a x) (0:ℝ):=by
 have hfun:(fun s:ℝ=>p265 t (x+s • dir i a)) =
   fun s=>p258 t ((x i).ofLp a+s) *
    (∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b)) *
    (∏ j∈Finset.univ.erase i,p259 t (x j)):=by
  funext s
  unfold p265
  rw [← z22 Finset.univ (fun j=>p259 t ((x+s • dir i a) j)) (z21 i)]
  have hrest:∏ j∈Finset.univ.erase i,p259 t ((x+s • dir i a) j) =
    ∏ j∈Finset.univ.erase i,p259 t (x j):=by
   refine Finset.prod_congr rfl fun j hj=>?_
   have hne:j≠i:=Finset.ne_of_mem_erase hj
   congr 1; simp [dir,Pi.single_eq_of_ne hne]
  rw [hrest]
  unfold p259
  rw [← z22 Finset.univ (fun b=>p258 t (((x+s • dir i a) i).ofLp b))
   (z21 a)]
  have h0:((x+s • dir i a) i).ofLp a=(x i).ofLp a+s:=by
   change (x i).ofLp a+s*(Pi.single (M:=fun _=>E3) i (EuclideanSpace.single a (1:ℝ)) i).ofLp a=_
   rw [Pi.single_eq_same,p163]; simp
  have hrest_b:∏ b∈Finset.univ.erase a,p258 t (((x+s • dir i a) i).ofLp b) =
    ∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b):=by
   refine Finset.prod_congr rfl fun b hb=>?_
   congr 1
   change (x i).ofLp b+s*(Pi.single (M:=fun _=>E3) i (EuclideanSpace.single a (1:ℝ)) i).ofLp b=_
   rw [Pi.single_eq_same,p163,if_neg (Finset.ne_of_mem_erase hb)]; ring
  rw [h0,hrest_b]
 rw [hfun]
 have h1:HasDerivAt (fun s:ℝ=>p258 t ((x i).ofLp a+s)) (p252 t ((x i).ofLp a)) (0:ℝ):=by
  have hg:HasDerivAt (p258 t) (p252 t ((x i).ofLp a)) ((x i).ofLp a+0):=by
   simpa only [add_zero] using p130 ht ((x i).ofLp a)
  exact (hg.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add ((x i).ofLp a))).congr_deriv (by simp)
 refine ((h1.mul_const _).mul_const _).congr_deriv ?_
 unfold p260 p265 p259 p252
 rw [← z22 Finset.univ (fun j=>∏ b:Fin 3,p258 t ((x j).ofLp b)) (z21 i)]
 rw [← z22 Finset.univ (fun b=>p258 t ((x i).ofLp b)) (z21 a)]
 ring
lemma p148 {N:ℕ} {t:ℝ} (ht:0 < t) (x:Conf N) (i:Fin N) (a:Fin 3) :
  fderiv ℝ (p265 t) x (dir i a)=p260 t i a x :=
 (p64 ((p190 t).differentiable z50 x) (dir i a)).unique
  (p147 ht x i a)
lemma p169 {N:ℕ} {t:ℝ} (ht:0 < t):MemLp (p265 (N:=N) t) 2:=by
 have hbd (x:Conf N):p265 t x^2 ≤ ((2*Real.pi*t)^(-(3*(N:ℝ) / 2)))*p265 t x:=by
  have hle:p265 t x ≤ (2*Real.pi*t)^(-(3*(N:ℝ) / 2)):=by
   unfold p265
   calc
    ∏ i:Fin N,p259 t (x i)
    _ ≤ ∏ _i:Fin N,(2*Real.pi*t)^(-(3 / 2:ℝ)):=by
     refine Finset.prod_le_prod (fun _ _=>p206 ht _) fun i _=>?_
     rw [p239 ht]
     exact mul_le_of_le_one_right (z51 (by positivity) _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    _=((2*Real.pi*t)^(-(3 / 2:ℝ)))^N:=by simp
    _=(2*Real.pi*t)^(-(3*(N:ℝ) / 2)):=by
     rw [← Real.rpow_natCast,← z53 (by positivity)]; congr 1; ring
  nlinarith [p216 ht x]
 rw [memLp_two_iff_integrable_sq (p146 t).aestronglyMeasurable]
 refine ((p145 ht).const_mul ((2*Real.pi*t)^(-(3*(N:ℝ) / 2)))).mono'
  ((p146 t).pow 2).aestronglyMeasurable (z11 fun x=>?_)
 rw [z16 (z49 _)]
 exact hbd x
lemma p191 {t:ℝ} (ht:0 < t) (u:ℝ) :
  p258 t u ≤ 2*p258 (4*t) u:=by
 rw [p113 ht u,p113 (by positivity:0 < 4*t) u]
 have hsq:Real.sqrt (2*Real.pi*(4*t))=2*Real.sqrt (2*Real.pi*t):=by
  rw [show 2*Real.pi*(4*t)=4*(2*Real.pi*t) by ring,
    z55 (by norm_num:(0:ℝ) ≤ 4),show Real.sqrt 4=2 by norm_num]
 rw [hsq]
 have hcoef:(Real.sqrt (2*Real.pi*t))⁻¹=2*(2*Real.sqrt (2*Real.pi*t))⁻¹:=by
  field_simp
 rw [hcoef,mul_assoc]
 refine z34 (z34 ?_ (by positivity)) (by norm_num)
 refine Real.exp_le_exp.mpr (neg_le_neg ?_)
 exact div_le_div_of_nonneg_left (z49 u) (by positivity) (by linarith)
lemma p83 {t:ℝ} (ht:0 < t) (u s:ℝ) (hs:|s| ≤ Real.sqrt t) :
  |p252 t (u+s)| ≤ 2*Real.exp (1 / 4) / Real.sqrt t*p258 (4*t) u:=by
 have ht0:t≠0:=ht.ne'
 have hsrt:0 < Real.sqrt t:=Real.sqrt_pos.mpr ht
 have hs2:s^2 ≤ t:=by
  have:=(sq_le_sq₀ (z63 s) hsrt.le).mpr hs
  rwa [sq_abs,Real.sq_sqrt ht.le] at this
 have hlin:|u+s| * Real.exp (-((u+s)^2 / (4*t))) ≤ Real.sqrt t:=by
  set r := |u+s|
  have hx:r / Real.sqrt t ≤ Real.exp (r^2 / (4*t)):=by
   have h1:1+r^2 / (4*t) ≤ Real.exp (r^2 / (4*t)):=by
    linarith [Real.add_one_le_exp (r^2 / (4*t))]
   have h2:r / Real.sqrt t ≤ 1+r^2 / (4*t):=by
    have hsq0:0 ≤ (1 - r / (2*Real.sqrt t))^2:=z49 _
    have hsq':(r / (2*Real.sqrt t))^2=r^2 / (4*t):=by
     rw [div_pow,mul_pow,Real.sq_sqrt ht.le]; ring
    have hexp:(1 - r / (2*Real.sqrt t))^2=1 - r / Real.sqrt t+r^2 / (4*t):=by
     rw [sub_sq,hsq']; ring
    linarith
   exact h2.trans h1
  have hmul:r*Real.exp (-(r^2 / (4*t))) ≤ Real.sqrt t:=by
   rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (z17 _)]
   have:=(div_le_iff₀ hsrt).mp hx
   linarith
  simpa [r,sq_abs] using hmul
 have hexp2:Real.exp (-((u+s)^2 / (4*t))) ≤
   Real.exp (1 / 4)*Real.exp (-(u^2 / (8*t))):=by
  rw [← z52]
  refine Real.exp_le_exp.mpr ?_
  have : u^2 / 2 - s^2 ≤ (u+s)^2:=by nlinarith [z49 (u+2*s)]
  have hdiv:u^2 / (8*t) - 1 / 4 ≤ (u+s)^2 / (4*t):=by
   rw [show u^2 / (8*t) - 1 / 4=(u^2 / 2 - t) / (4*t) by field_simp; ring]
   exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith
 have hpref:(Real.sqrt (2*Real.pi*t))⁻¹=2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹:=by
  rw [show 2*Real.pi*(4*t)=4*(2*Real.pi*t) by ring,
    z55 (by norm_num:(0:ℝ) ≤ 4),show Real.sqrt 4=2 by norm_num]
  field_simp
 unfold p252
 rw [abs_mul,abs_neg,abs_div,abs_of_pos ht,abs_of_pos (p231 ht _),
   p113 ht (u+s),p113 (by positivity:0 < 4*t) u]
 rw [show -((u+s)^2 / (2*t))=-((u+s)^2 / (4*t))+-((u+s)^2 / (4*t)) by ring,
   z52,hpref]
 have hdiv_t:Real.sqrt t / t=1 / Real.sqrt t:=by
  rw [div_eq_div_iff ht0 hsrt.ne',one_mul,← sq,Real.sq_sqrt ht.le]
 calc
  |u+s| / t*((2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹) *
    (Real.exp (-((u+s)^2 / (4*t)))*Real.exp (-((u+s)^2 / (4*t)))))
  _=2 / t*(|u+s| * Real.exp (-((u+s)^2 / (4*t)))) *
    ((Real.sqrt (2*Real.pi*(4*t)))⁻¹*Real.exp (-((u+s)^2 / (4*t)))):=by ring
  _ ≤ 2 / t*Real.sqrt t *
    ((Real.sqrt (2*Real.pi*(4*t)))⁻¹*(Real.exp (1 / 4)*Real.exp (-(u^2 / (8*t))))):=by
   refine mul_le_mul (z34 hlin (by positivity))
    (z34 hexp2 (by positivity)) (by positivity) (by positivity)
  _=2*Real.exp (1 / 4) / Real.sqrt t *
    ((Real.sqrt (2*Real.pi*(4*t)))⁻¹*Real.exp (-(u^2 / (2*(4*t))))):=by
   rw [show 2 / t*Real.sqrt t=2*(Real.sqrt t / t) by ring,hdiv_t]
   ring_nf
lemma p101 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3)
  (x:Conf N) (s:ℝ) (hs:|s| ≤ Real.sqrt t) :
  |p260 t i a (x+s • dir i a)| ≤
   2^(3*N)*Real.exp (1 / 4) / Real.sqrt t*p265 (4*t) x:=by
 have ht4:0 < 4*t:=by positivity
 have hprod_d:|p260 t i a (x+s • dir i a)| =
   |p252 t ((x i).ofLp a+s)| *
    (∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b)) *
    (∏ j∈Finset.univ.erase i,p259 t (x j)):=by
  unfold p260 p265
  rw [← z22 Finset.univ (fun j=>p259 t ((x+s • dir i a) j)) (z21 i)]
  have hrest:∏ j∈Finset.univ.erase i,p259 t ((x+s • dir i a) j) =
    ∏ j∈Finset.univ.erase i,p259 t (x j):=by
   refine Finset.prod_congr rfl fun j hj=>?_
   congr 1; simp [dir,Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  unfold p259
  rw [← z22 Finset.univ (fun b=>p258 t (((x+s • dir i a) i).ofLp b))
   (z21 a)]
  have h0:((x+s • dir i a) i).ofLp a=(x i).ofLp a+s:=by
   change (x i).ofLp a+s*(Pi.single (M:=fun _=>E3) i (EuclideanSpace.single a (1:ℝ)) i).ofLp a=_
   rw [Pi.single_eq_same,p163]; simp
  have hrest_b:∏ b∈Finset.univ.erase a,p258 t (((x+s • dir i a) i).ofLp b) =
    ∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b):=by
   refine Finset.prod_congr rfl fun b hb=>?_
   congr 1
   change (x i).ofLp b+s*(Pi.single (M:=fun _=>E3) i (EuclideanSpace.single a (1:ℝ)) i).ofLp b=_
   rw [Pi.single_eq_same,p163,if_neg (Finset.ne_of_mem_erase hb)]; ring
  rw [h0,hrest_b]
  change |-(((x i).ofLp a+s) / t)*((p258 t ((x i).ofLp a+s) *
    ∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b)) *
    ∏ j∈Finset.univ.erase i,p259 t (x j))| = _
  rw [show -(((x i).ofLp a+s) / t)*((p258 t ((x i).ofLp a+s) *
    ∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b)) *
    ∏ j∈Finset.univ.erase i,p259 t (x j)) =
   p252 t ((x i).ofLp a+s) *
    (∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b)) *
    (∏ j∈Finset.univ.erase i,p259 t (x j)) by unfold p252; ring]
  rw [abs_mul,abs_mul,
    abs_of_pos (Finset.prod_pos fun _ _=>p231 ht _),
    abs_of_pos (Finset.prod_pos fun _ _=>p232 ht _)]
  rfl
 rw [hprod_d]
 have h1:=p83 ht ((x i).ofLp a) s hs
 have h2:∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b) ≤
   2^2*∏ b∈Finset.univ.erase a,p258 (4*t) ((x i).ofLp b):=by
  calc
   ∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b)
   _ ≤ ∏ b∈Finset.univ.erase a,(2*p258 (4*t) ((x i).ofLp b)) :=
    Finset.prod_le_prod (fun _ _=>p205 ht _) fun b _=>p191 ht _
   _=2^2*∏ b∈Finset.univ.erase a,p258 (4*t) ((x i).ofLp b):=by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (z21 a),
      Finset.card_fin]
 have h3:∏ j∈Finset.univ.erase i,p259 t (x j) ≤
   2^(3*(N - 1))*∏ j∈Finset.univ.erase i,p259 (4*t) (x j):=by
  have hk3 (z:E3):p259 t z ≤ 2^3*p259 (4*t) z:=by
   unfold p259
   calc
    ∏ b:Fin 3,p258 t (z.ofLp b)
    _ ≤ ∏ b:Fin 3,(2*p258 (4*t) (z.ofLp b)) :=
     Finset.prod_le_prod (fun _ _=>p205 ht _) fun b _=>p191 ht _
    _=2^3*∏ b:Fin 3,p258 (4*t) (z.ofLp b):=by
     rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
  calc
   ∏ j∈Finset.univ.erase i,p259 t (x j)
   _ ≤ ∏ j∈Finset.univ.erase i,(2^3*p259 (4*t) (x j)) :=
    Finset.prod_le_prod (fun _ _=>p206 ht _) fun j _=>hk3 _
   _=(2^3)^(N - 1)*∏ j∈Finset.univ.erase i,p259 (4*t) (x j):=by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (z21 i),
      Finset.card_fin]
   _=2^(3*(N - 1))*∏ j∈Finset.univ.erase i,p259 (4*t) (x j):=by
    rw [← pow_mul]
 have hpow:(2:ℝ)*2^2*2^(3*(N - 1))=2^(3*N):=by
  have hN:1 ≤ N:=by have:=i.isLt; omega
  rw [show (2:ℝ)*2^2=2^3 by norm_num,← pow_add]
  congr 1; omega
 have hrec:p265 (4*t) x=p258 (4*t) ((x i).ofLp a) *
   (∏ b∈Finset.univ.erase a,p258 (4*t) ((x i).ofLp b)) *
   (∏ j∈Finset.univ.erase i,p259 (4*t) (x j)):=by
  unfold p265
  rw [← z22 Finset.univ (fun j=>p259 (4*t) (x j)) (z21 i)]
  unfold p259
  rw [← z22 Finset.univ (fun b=>p258 (4*t) ((x i).ofLp b)) (z21 a)]
 calc
  |p252 t ((x i).ofLp a+s)| *
    (∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b)) *
    (∏ j∈Finset.univ.erase i,p259 t (x j))
  _ ≤ (2*Real.exp (1 / 4) / Real.sqrt t*p258 (4*t) ((x i).ofLp a)) *
    (2^2*∏ b∈Finset.univ.erase a,p258 (4*t) ((x i).ofLp b)) *
    (2^(3*(N - 1))*∏ j∈Finset.univ.erase i,p259 (4*t) (x j)) :=
   mul_le_mul (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _=>p205 ht _)
     (z65 (by positivity) (p205 ht4 _)))
    h3 (Finset.prod_nonneg fun _ _=>p206 ht _)
     (z65 (z65 (by positivity) (p205 ht4 _))
      (z65 (by positivity) (Finset.prod_nonneg fun _ _=>p205 ht4 _)))
  _=((2:ℝ)*2^2*2^(3*(N - 1)))*Real.exp (1 / 4) / Real.sqrt t *
    (p258 (4*t) ((x i).ofLp a) *
     (∏ b∈Finset.univ.erase a,p258 (4*t) ((x i).ofLp b)) *
     (∏ j∈Finset.univ.erase i,p259 (4*t) (x j))):=by ring
  _=2^(3*N)*Real.exp (1 / 4) / Real.sqrt t*p265 (4*t) x:=by
   rw [hpow,← hrec]
lemma p52 {N:ℕ} {t:ℝ} (ht:0 < t)
  {f:Conf N→ℂ} (hf:MemLp f 2) (x:Conf N) :
  Integrable (fun y:Conf N=>(p265 t (x - y):ℂ)*f y):=by
 have hcont:Continuous (fun y:Conf N=>p265 t (x - y)) :=
  (p146 (N:=N) t).comp (z40.sub continuous_id)
 have hsq:Integrable (fun z:Conf N=>p265 t z^2) :=
  (memLp_two_iff_integrable_sq (p146 (N:=N) t).aestronglyMeasurable).mp
   (p169 ht)
 have hsq_neg:Integrable (fun z:Conf N=>p265 t (-z)^2):=by
  have hcomp:=(p28 N).integrable_comp_emb
   (measurableEmbedding_neg (α:=Conf N)) (g:=fun z:Conf N=>p265 t z^2)
  exact hcomp.mpr hsq
 have hsq_shift:Integrable (fun y:Conf N=>p265 t (x - y)^2) :=
  (hsq_neg.comp_sub_right x).congr (z11 fun y=>by
   dsimp only; rw [show -(y - x)=x - y by abel])
 have hK:MemLp (fun y:Conf N=>(p265 t (x - y):ℂ)) 2:=by
  refine (memLp_two_iff_integrable_sq_norm
   (z13.comp hcont).aestronglyMeasurable).mpr ?_
  exact hsq_shift.congr (z11 fun y=>by
   dsimp only [Function.comp_apply]
   rw [z14,z16 (p216 ht _)])
 exact hK.integrable_mul hf
lemma p45 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3)
  {f:Conf N→ℂ} (hf:MemLp f 2) (x:Conf N) :
  Integrable (fun y:Conf N=>(p260 t i a (x - y):ℂ)*f y):=by
 have hdom:Integrable (fun y:Conf N =>
   (2^(3*N)*Real.exp (1 / 4) / Real.sqrt t)*(p265 (4*t) (x - y)*‖f y‖)):=by
  refine ((p52 (by positivity:0 < 4*t) hf x).norm.congr ?_).const_mul _
  exact z11 fun y=>by
   dsimp only
   rw [norm_mul,z14,z16 (p216 (by positivity) _)]
 refine hdom.mono'
  ((z13.comp
   ((p133 t i a).comp (z40.sub continuous_id))).aestronglyMeasurable.mul
   hf.aestronglyMeasurable) (z11 fun y=>?_)
 rw [norm_mul,z14,Real.norm_eq_abs]
 have hd:=p101 ht i a (x - y) 0 (by simp [Real.sqrt_nonneg])
 simp only [zero_smul,add_zero] at hd
 rw [← mul_assoc]
 exact z35 hd (z48 _)
lemma p65 {N:ℕ} {t:ℝ} (ht:0 < t)
  {f:Conf N→ℂ} (hf:MemLp f 2) (x:Conf N) (i:Fin N) (a:Fin 3) :
  HasDerivAt (fun s:ℝ=>p254 t f (x+s • dir i a)) (p247 t i a f x) (0:ℝ):=by
 let C:ℝ:=2^(3*N)*Real.exp (1 / 4) / Real.sqrt t
 let bound:Conf N→ℝ:=fun y=>C*(p265 (4*t) (x - y)*‖f y‖)
 have hbound_int:Integrable bound:=by
  refine ((p52 (by positivity:0 < 4*t) hf x).norm.congr ?_).const_mul C
  exact z11 fun y=>by
   dsimp only
   rw [norm_mul,z14,z16 (p216 (by positivity) _)]
 have hF_meas (s:ℝ):AEStronglyMeasurable
   (fun y:Conf N=>(p265 t (x+s • dir i a - y):ℂ)*f y) volume :=
  (z13.comp
   ((p146 t).comp ((z40.add z40).sub continuous_id))).aestronglyMeasurable.mul
   hf.aestronglyMeasurable
 have hF_int:Integrable (fun y:Conf N=>(p265 t (x+(0:ℝ) • dir i a - y):ℂ)*f y) volume:=by
  simpa only [zero_smul,add_zero] using p52 ht hf x
 have hF'_meas:AEStronglyMeasurable
   (fun y:Conf N=>(p260 t i a (x+(0:ℝ) • dir i a - y):ℂ)*f y) volume :=
  (z13.comp
   ((p133 t i a).comp (z40.sub continuous_id))).aestronglyMeasurable.mul
   hf.aestronglyMeasurable
 have hball:ball (0:ℝ) (Real.sqrt t)∈𝓝 (0:ℝ) :=
  Metric.ball_mem_nhds 0 (Real.sqrt_pos.mpr ht)
 have hderiv:∀ᵐ y:Conf N,∀ s∈ball (0:ℝ) (Real.sqrt t),
   HasDerivAt (fun r:ℝ=>(p265 t (x+r • dir i a - y):ℂ)*f y)
    ((p260 t i a (x+s • dir i a - y):ℂ)*f y) s:=by
  refine z11 fun y s _=>?_
  have hr:HasDerivAt (fun r:ℝ=>p265 t ((x+s • dir i a - y)+(r - s) • dir i a))
    (p260 t i a (x+s • dir i a - y)) s:=by
   have h0:=p147 ht (x+s • dir i a - y) i a
   have hsub:HasDerivAt (fun r:ℝ=>r - s) 1 s:=(hasDerivAt_id s).sub_const s
   have h0':HasDerivAt (fun u:ℝ=>p265 t ((x+s • dir i a - y)+u • dir i a))
     (p260 t i a (x+s • dir i a - y)) (s - s):=by simpa only [sub_self] using h0
   have hc:=HasDerivAt.comp (h:=fun r:ℝ=>r - s) s h0' hsub
   exact hc.congr_deriv (mul_one _)
  have heq:(fun r:ℝ=>p265 t (x+r • dir i a - y)) =
    fun r=>p265 t ((x+s • dir i a - y)+(r - s) • dir i a):=by
   funext r; congr 1; ext j; simp [sub_smul]; abel
  have hr':HasDerivAt (fun r:ℝ=>(p265 t (x+r • dir i a - y):ℂ))
    (p260 t i a (x+s • dir i a - y):ℂ) s :=
   (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (heq ▸ hr))
  exact hr'.mul_const (f y)
 have hdom:∀ᵐ y:Conf N,∀ s∈ball (0:ℝ) (Real.sqrt t),
   ‖(p260 t i a (x+s • dir i a - y):ℂ)*f y‖ ≤ bound y:=by
  refine z11 fun y s hs=>?_
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at hs
  rw [norm_mul,z14,Real.norm_eq_abs,
    show x+s • dir i a - y=(x - y)+s • dir i a by abel]
  dsimp [bound,C]
  rw [← mul_assoc]
  exact z35 (p101 ht i a (x - y) s hs.le) (z48 _)
 have hres:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
  hball (z11 hF_meas) hF_int hF'_meas hdom hbound_int hderiv
 simpa [p254,p247] using hres.2
noncomputable def p236 {N:ℕ} (R:ℝ) (x:Conf N):ℝ :=
 ∏ i:Fin N,p246 R (x i)
lemma p102 {N:ℕ} (R:ℝ):ContDiff ℝ 1 (p236 (N:=N) R) :=
 p82 _ _ fun i _=>(p132 R).comp (contDiff_apply ℝ E3 i)
lemma p10 {N:ℕ} {R:ℝ} (hR:0 < R) :
  HasCompactSupport (p236 (N:=N) R):=by
 refine z12
  (isCompact_univ_pi fun _:Fin N=>isCompact_closedBall (0:E3) (2*R)) fun x hx=>?_
 intro i _
 have hi:p246 R (x i)≠0:=fun h =>
  hx (Finset.prod_eq_zero (z21 i) h)
 have hmem:R⁻¹ • x i∈Function.support p262:=hi
 rw [p262.support_eq,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
  abs_of_pos (inv_pos.mpr hR)] at hmem
 rw [mem_closedBall,dist_zero_right]
 have h2:(p262.rOut:ℝ)=2:=rfl
 rw [h2,inv_mul_lt_iff₀ hR] at hmem
 linarith
lemma p134 {N:ℕ} (R:ℝ) (x:Conf N):0 ≤ p236 R x :=
 Finset.prod_nonneg fun _ _=>p166 R _
lemma p135 {N:ℕ} (R:ℝ) (x:Conf N):p236 R x ≤ 1 :=
 Finset.prod_le_one (fun _ _=>p166 R _) (fun _ _=>p167 R _)
lemma p66 {N:ℕ} (x:Conf N) :
  Tendsto (fun k:ℕ=>p236 ((k:ℝ)+1) x) atTop (𝓝 1):=by
 have hev:∀ᶠ k:ℕ in atTop,p236 ((k:ℝ)+1) x=1:=by
  obtain ⟨K,hK⟩:=exists_nat_gt (∑ i:Fin N,‖x i‖)
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  unfold p236
  refine Finset.prod_eq_one fun i _=>p168 (by positivity) ?_
  have hi:‖x i‖ ≤ ∑ j:Fin N,‖x j‖:=Finset.single_le_sum (fun _ _=>z48 _) (z21 i)
  have hkk:(K:ℝ) ≤ (k:ℝ):=by exact_mod_cast hk
  linarith
 exact z44.congr' (hev.mono fun _ h=>h.symm)
lemma p75 {N:ℕ} (R:ℝ) (x:Conf N) (i:Fin N) (a:Fin 3) :
  fderiv ℝ (p236 R) x (dir i a) =
   fderiv ℝ (p246 R) (x i) (EuclideanSpace.single a 1) *
    ∏ j∈Finset.univ.erase i,p246 R (x j):=by
 have h1:=p64 ((p102 R).differentiable z50 x) (dir i a)
 have hfun:(fun s:ℝ=>p236 R (x+s • dir i a)) =
   fun s=>p246 R (x i+s • EuclideanSpace.single a 1) *
    ∏ j∈Finset.univ.erase i,p246 R (x j):=by
  funext s
  unfold p236
  rw [← z22 Finset.univ (fun j=>p246 R ((x+s • dir i a) j)) (z21 i)]
  congr 1
  · congr 1; simp [dir]
  ·
   refine Finset.prod_congr rfl fun j hj=>?_
   congr 1; simp [dir,Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
 have h2:=(p64 ((p132 R).differentiable z50 (x i))
  (EuclideanSpace.single a (1:ℝ))).mul_const (∏ j∈Finset.univ.erase i,p246 R (x j))
 exact (hfun ▸ h1).unique h2
lemma p46 {N:ℕ} {t:ℝ} (ht:0 < t)
  {f g:Conf N→ℂ} {i:Fin N} {a:Fin 3}
  (hf:MemLp f 2) (hg:MemLp g 2) (hw:p214 f g i a) (x:Conf N) :
  p247 t i a f x=p254 t g x:=by
 obtain ⟨M,hMnn,hM⟩:=p27
 let φ : ℕ → Conf N→ℝ:=fun k y=>p265 t (x - y)*p236 ((k:ℝ)+1) y
 have hφ_cd (k:ℕ):ContDiff ℝ 1 (φ k) :=
  ((p190 t).comp (contDiff_const.sub contDiff_id)).mul (p102 _)
 have hφ_cs (k:ℕ):HasCompactSupport (φ k) :=
  (p10 (by positivity:(0:ℝ) < (k:ℝ)+1)).mul_left
 have hφ_fd (k:ℕ) (y:Conf N) :
   fderiv ℝ (φ k) y (dir i a) =
    -p260 t i a (x - y)*p236 ((k:ℝ)+1) y +
     p265 t (x - y)*fderiv ℝ (p236 ((k:ℝ)+1)) y (dir i a):=by
  have h1:=p64 ((hφ_cd k).differentiable z50 y) (dir i a)
  have hA:HasDerivAt (fun s:ℝ=>p265 t (x - (y+s • dir i a)))
    (-p260 t i a (x - y)) (0:ℝ):=by
   have h0:HasDerivAt (fun u:ℝ=>p265 t ((x - y)+u • dir i a))
     (p260 t i a (x - y)) (-(0:ℝ)):=by
    simpa only [neg_zero] using p147 ht (x - y) i a
   have hneg:=HasDerivAt.comp (h:=fun s:ℝ=>-s) (0:ℝ) h0 (hasDerivAt_id (0:ℝ)).neg
   have heq:(fun s:ℝ=>p265 t (x - (y+s • dir i a))) =
     fun s=>p265 t ((x - y)+(-s) • dir i a):=by
    funext s; congr 1; ext j; simp [neg_smul]; abel
   rw [heq]; exact hneg.congr_deriv (by ring)
  have hB:=p64 ((p102 ((k:ℝ)+1)).differentiable z50 y) (dir i a)
  exact h1.unique ((hA.mul hB).congr_deriv (by simp))
 have hweak_k (k:ℕ) :
   ∫ y:Conf N,f y*(fderiv ℝ (φ k) y (dir i a):ℂ) =
    -∫ y:Conf N,g y*(φ k y:ℂ) :=
  hw (φ k) (hφ_cd k) (hφ_cs k)
 have hL_lim:Tendsto (fun k:ℕ=>∫ y:Conf N,f y*(fderiv ℝ (φ k) y (dir i a):ℂ))
   atTop (𝓝 (-p247 t i a f x)):=by
  have hdom_int:Integrable (fun y:Conf N =>
    (|p260 t i a (x - y)| + M*p265 t (x - y))*‖f y‖):=by
   have h1:Integrable (fun y:Conf N => |p260 t i a (x - y)| * ‖f y‖) :=
    (p45 ht i a hf x).norm.congr
     (z11 fun y=>by
      dsimp only; rw [norm_mul,z14,Real.norm_eq_abs])
   have h2:Integrable (fun y:Conf N=>M*(p265 t (x - y)*‖f y‖)) :=
    ((p52 ht hf x).norm.congr
     (z11 fun y=>by
      dsimp only
      rw [norm_mul,z14,z16 (p216 ht _)])).const_mul M
   exact (h1.add h2).congr (z11 fun y=>by
    change |p260 t i a (x - y)| * ‖f y‖+M*(p265 t (x - y)*‖f y‖) =
     (|p260 t i a (x - y)| + M*p265 t (x - y))*‖f y‖; ring)
  have hlim_eq:-p247 t i a f x =
    ∫ y:Conf N,f y*(-p260 t i a (x - y):ℂ):=by
   unfold p247; rw [← integral_neg]
   exact z36 (z11 fun y=>by push_cast; ring)
  rw [hlim_eq]
  refine tendsto_integral_of_dominated_convergence _ (fun k=>?_) hdom_int (fun k=>?_) ?_
  ·
   exact hf.aestronglyMeasurable.mul
    (z13.comp (p128 (hφ_cd k) _)).aestronglyMeasurable
  ·
   refine z11 fun y=>?_
   rw [hφ_fd k y,norm_mul,z14,Real.norm_eq_abs,mul_comm]
   refine z35 ?_ (z48 _)
   calc
    |-p260 t i a (x - y)*p236 ((k:ℝ)+1) y +
       p265 t (x - y)*fderiv ℝ (p236 ((k:ℝ)+1)) y (dir i a)|
    _ ≤ |-p260 t i a (x - y)*p236 ((k:ℝ)+1) y| +
      |p265 t (x - y)*fderiv ℝ (p236 ((k:ℝ)+1)) y (dir i a)| := abs_add_le _ _
    _ ≤ |p260 t i a (x - y)| * 1+p265 t (x - y)*(M / ((k:ℝ)+1)*1):=by
     rw [abs_mul,abs_neg,z62 (p134 _ _),
       abs_mul,abs_of_pos (p238 ht _)]
     refine add_le_add
      (z34 (p135 _ _) (z63 _))
      (z34 ?_ (p216 ht _))
     rw [p75,abs_mul,
       z62 (Finset.prod_nonneg fun _ _=>p166 _ _)]
     exact mul_le_mul (hM _ (by positivity) _ _)
      (Finset.prod_le_one (fun _ _=>p166 _ _) (fun _ _=>p167 _ _))
      (Finset.prod_nonneg fun _ _=>p166 _ _) (by positivity)
    _ ≤ |p260 t i a (x - y)| + M*p265 t (x - y):=by
     have hk1:(1:ℝ) ≤ (k:ℝ)+1:=by linarith
     have hdiv:M / ((k:ℝ)+1) ≤ M:=div_le_self hMnn hk1
     nlinarith [p216 ht (x - y)]
  ·
   refine z11 fun y=>?_
   have hc:=p66 y
   have hfd_lim:Tendsto (fun k:ℕ=>fderiv ℝ (p236 ((k:ℝ)+1)) y (dir i a)) atTop (𝓝 0):=by
    refine squeeze_zero_norm (a:=fun k:ℕ=>M / ((k:ℝ)+1)) (fun k=>?_) ?_
    ·
     rw [Real.norm_eq_abs,p75,abs_mul,
       z62 (Finset.prod_nonneg fun _ _=>p166 _ _)]
     calc
      |fderiv ℝ (p246 ((k:ℝ)+1)) (y i) (EuclideanSpace.single a 1)| *
        ∏ j∈Finset.univ.erase i,p246 ((k:ℝ)+1) (y j)
      _ ≤ M / ((k:ℝ)+1)*1 :=
       mul_le_mul (hM _ (by positivity) _ _)
        (Finset.prod_le_one (fun _ _=>p166 _ _) (fun _ _=>p167 _ _))
        (Finset.prod_nonneg fun _ _=>p166 _ _) (by positivity)
      _=M / ((k:ℝ)+1):=mul_one _
    ·
     simpa [div_eq_mul_inv] using
      (z44 (x:=M)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
   have htot:Tendsto (fun k:ℕ=>fderiv ℝ (φ k) y (dir i a)) atTop
     (𝓝 (-p260 t i a (x - y))):=by
    have:=(z44 (x:=-p260 t i a (x - y))).mul hc |>.add
     ((z44 (x:=p265 t (x - y))).mul hfd_lim)
    simpa [hφ_fd] using this
   exact z44.mul (by
    simpa [Function.comp_def,Complex.ofReal_neg] using
     z13.continuousAt.tendsto.comp htot)
 have hR_lim:Tendsto (fun k:ℕ=>-∫ y:Conf N,g y*(φ k y:ℂ))
   atTop (𝓝 (-p254 t g x)):=by
  refine Tendsto.neg ?_
  have hdom_int:Integrable (fun y:Conf N=>p265 t (x - y)*‖g y‖) :=
   (p52 ht hg x).norm.congr
    (z11 fun y=>by
     dsimp only
     rw [norm_mul,z14,z16 (p216 ht _)])
  have hlim_eq:p254 t g x=∫ y:Conf N,g y*(p265 t (x - y):ℂ):=by
   unfold p254; exact z36 (z11 fun y=>mul_comm _ _)
  rw [hlim_eq]
  refine tendsto_integral_of_dominated_convergence _ (fun k=>?_) hdom_int (fun k=>?_) ?_
  ·
   exact hg.aestronglyMeasurable.mul
    (z13.comp (hφ_cd k).continuous).aestronglyMeasurable
  ·
   refine z11 fun y=>?_
   rw [norm_mul,z14,z16 (z65 (p216 ht _)
    (p134 _ _)),mul_comm]
   exact z35
    (mul_le_of_le_one_right (p216 ht _) (p135 _ _)) (z48 _)
  ·
   refine z11 fun y=>?_
   have hc:=(z44 (x:=p265 t (x - y))).mul (p66 y)
   exact z44.mul
    (z13.continuousAt.tendsto.comp (by simpa [φ] using hc))
 have hLR:-p247 t i a f x=-p254 t g x :=
  tendsto_nhds_unique (hL_lim.congr fun k=>hweak_k k) hR_lim
 exact neg_injective hLR
lemma p223 {N:ℕ} {t:ℝ} (ht:0 < t) (w:Conf N) :
  p265 t (Real.sqrt t • w)=(Real.sqrt t)^(-(3*(N:ℝ)))*p265 1 w:=by
 have hs:0 < Real.sqrt t:=Real.sqrt_pos.mpr ht
 unfold p265
 have h3 (z:E3):p259 t (Real.sqrt t • z)=(Real.sqrt t)^(-(3:ℝ))*p259 1 z:=by
  rw [p239 ht,p239 zero_lt_one,norm_smul,z16 hs.le,mul_pow,
    Real.sq_sqrt ht.le]
  have hexp:Real.exp (-(t*‖z‖^2 / (2*t)))=Real.exp (-(‖z‖^2 / (2*1))):=by
   congr 1; have:=ht.ne'; field_simp
  rw [hexp,← mul_assoc]
  congr 1
  rw [show 2*Real.pi*t=t*(2*Real.pi*1) by ring,
    Real.mul_rpow ht.le (by positivity),
    show (Real.sqrt t)^(-(3:ℝ))=t^(-(3 / 2:ℝ)) by
     rw [Real.sqrt_eq_rpow,← z53 ht.le]; congr 1; ring]
 simp_rw [Pi.smul_apply,h3,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
 congr 1
 rw [← Real.rpow_natCast,← z53 hs.le]; congr 1; ring
lemma p217 (N:ℕ):Module.finrank ℝ (Conf N)=3*N:=by
 rw [Module.finrank_pi_fintype,finrank_euclideanSpace_fin]
 simp [mul_comm]
lemma p67 {N:ℕ} {t δ : ℝ} (ht:0 < t) :
  ∫ z:Conf N,(if δ ≤ ‖z‖ then p265 t z else 0) =
   ∫ w:Conf N,(if δ ≤ ‖Real.sqrt t • w‖ then p265 1 w else 0):=by
 have hs:0 < Real.sqrt t:=Real.sqrt_pos.mpr ht
 have hcomp:=Measure.integral_comp_smul volume
  (fun z:Conf N=>if δ ≤ ‖z‖ then p265 t z else 0) (Real.sqrt t)
 rw [p217 N,abs_of_pos (inv_pos.mpr (pow_pos hs _)),smul_eq_mul] at hcomp
 have hsmul:∫ w:Conf N,(if δ ≤ ‖Real.sqrt t • w‖ then p265 t (Real.sqrt t • w) else 0) =
   (Real.sqrt t)^(-(3*(N:ℝ))) *
    ∫ w:Conf N,(if δ ≤ ‖Real.sqrt t • w‖ then p265 1 w else 0):=by
  rw [← z46]
  refine z36 (z11 fun w=>?_)
  dsimp only
  split_ifs <;> simp [p223 ht w]
 have hcancel:(Real.sqrt t)^(3*N)*(Real.sqrt t)^(-(3*(N:ℝ)))=1:=by
  rw [← Real.rpow_natCast (Real.sqrt t) (3*N),← z56 hs]; simp
 calc
  ∫ z:Conf N,(if δ ≤ ‖z‖ then p265 t z else 0)
  _=(Real.sqrt t)^(3*N)*(((Real.sqrt t)^(3*N))⁻¹ *
     ∫ z:Conf N,(if δ ≤ ‖z‖ then p265 t z else 0)):=by
   rw [← mul_assoc,mul_inv_cancel₀ (pow_pos hs _).ne',one_mul]
  _=(Real.sqrt t)^(3*N) *
     ∫ w:Conf N,(if δ ≤ ‖Real.sqrt t • w‖ then p265 t (Real.sqrt t • w) else 0):=by
   rw [hcomp]
  _=∫ w:Conf N,(if δ ≤ ‖Real.sqrt t • w‖ then p265 1 w else 0):=by
   rw [hsmul,← mul_assoc,hcancel,one_mul]
lemma p53 {N:ℕ} {δ : ℝ} (hδ : 0 < δ) :
  Tendsto (fun k:ℕ=>∫⁻ z:Conf N,
   if δ ≤ ‖z‖ then ENNReal.ofReal (p265 (1 / ((k:ℝ)+1)) z) else 0) atTop (𝓝 0):=by
 have hreal_lim:Tendsto
   (fun k:ℕ=>∫ w:Conf N,
    ({w':Conf N | δ ≤ ‖Real.sqrt (1 / ((k:ℝ)+1)) • w'‖}).indicator (p265 1) w)
   atTop (𝓝 0):=by
  rw [show (0:ℝ)=∫ _w:Conf N,(0:ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (p265 (N:=N) 1)
   (fun k=>((p146 (N:=N) 1).measurable.indicator
    (measurableSet_le z39
     (continuous_norm.comp (continuous_const_smul (Real.sqrt (1 / ((k:ℝ)+1))))).measurable)).aestronglyMeasurable)
   (p145 zero_lt_one)
   (fun k=>z11 fun w=>by
    let S:Set (Conf N):={w':Conf N | δ ≤ ‖Real.sqrt (1 / ((k:ℝ)+1)) • w'‖}
    by_cases hw : w∈S
    · rw [Set.indicator_of_mem hw,z16 (p216 zero_lt_one w)]
    · rw [Set.indicator_of_notMem hw,norm_zero]; exact p216 zero_lt_one w)
   (z11 fun w=>by
    have hlim:Tendsto (fun k:ℕ=>Real.sqrt (1 / ((k:ℝ)+1))*‖w‖) atTop (𝓝 0):=by
     have h1:Tendsto (fun k:ℕ=>Real.sqrt (1 / ((k:ℝ)+1))) atTop (𝓝 0) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp
       (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))).trans_eq (by simp)
     exact (h1.mul_const ‖w‖).trans_eq (by simp)
    have hev:∀ᶠ k:ℕ in atTop,
      ({w':Conf N | δ ≤ ‖Real.sqrt (1 / ((k:ℝ)+1)) • w'‖}).indicator (p265 1) w=0:=by
     filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with k hk
     apply Set.indicator_of_notMem
     change ¬ δ ≤ ‖Real.sqrt (1 / ((k:ℝ)+1)) • w‖
     rw [norm_smul,z16 (Real.sqrt_nonneg _)]
     exact not_le_of_gt hk
    exact z44.congr' (hev.mono fun _ h=>h.symm))
 have heq (k:ℕ) :
   (∫⁻ z:Conf N,if δ ≤ ‖z‖ then ENNReal.ofReal (p265 (1 / ((k:ℝ)+1)) z) else 0) =
    ENNReal.ofReal (∫ w:Conf N,
     ({w':Conf N | δ ≤ ‖Real.sqrt (1 / ((k:ℝ)+1)) • w'‖}).indicator (p265 1) w):=by
  let t:ℝ:=1 / ((k:ℝ)+1)
  have ht:0 < t:=by positivity
  have hnn:∀ z:Conf N,0 ≤ (if δ ≤ ‖z‖ then p265 t z else 0) :=
   fun z=>by by_cases hz:δ ≤ ‖z‖ <;> simp [hz,p216 ht z]
  have hms:MeasurableSet {z:Conf N | δ ≤ ‖z‖} :=
   measurableSet_le z39 continuous_norm.measurable
  have hint:Integrable (fun z:Conf N=>if δ ≤ ‖z‖ then p265 t z else 0) :=
   ((p145 (N:=N) ht).indicator hms).congr
    (z11 fun z=>by by_cases hz:δ ≤ ‖z‖ <;> simp [hz])
  have hind_eq:∫ w:Conf N,
    ({w':Conf N | δ ≤ ‖Real.sqrt t • w'‖}).indicator (p265 1) w =
    ∫ w:Conf N,if δ ≤ ‖Real.sqrt t • w‖ then p265 1 w else 0 :=
   z36 (z11 fun w=>by
    by_cases hw : δ ≤ ‖Real.sqrt t • w‖ <;> simp [hw])
  rw [hind_eq,← p67 ht,
    z37 hint (z11 hnn)]
  refine z47 fun z=>by by_cases hz:δ ≤ ‖z‖ <;> simp [hz,t,one_div]
 exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_lim).congr
  (fun k=>(heq k).symm)).trans_eq (by simp)
lemma p54 {N:ℕ} {t:ℝ} (ht:0 < t)
  {g:Conf N→ℂ} (hg:MemLp g 2) (hgc:Continuous g) (x:Conf N) :
  ‖p254 t g x - g x‖ₑ^2 ≤
   ∫⁻ z:Conf N,ENNReal.ofReal (p265 t z)*‖g (x - z) - g x‖ₑ^2:=by
 have h1:∫ z:Conf N,(p265 t z:ℂ)=1:=by
  have hR:=p187 (N:=N) ht
  calc
   ∫ z:Conf N,(p265 t z:ℂ)
   _=((∫ z:Conf N,p265 t z:ℝ):ℂ):=integral_ofReal
   _=1:=by rw [hR]; simp
 have hi:Integrable (fun z:Conf N=>(p265 t z:ℂ)*g (x - z)):=by
  have h0:=p52 ht hg x
  have h1':Integrable (fun z:Conf N=>(p265 t (-z):ℂ)*g (z+x)) :=
   (h0.comp_sub_right (-x)).congr (z11 fun z=>by
    dsimp only; congr 2 <;> abel)
  have hneg:Integrable (fun z:Conf N=>(p265 t (-(-z)):ℂ)*g ((-z)+x)) :=
   ((p28 N).integrable_comp_emb
    (measurableEmbedding_neg (α:=Conf N))
    (g:=fun z:Conf N=>(p265 t (-z):ℂ)*g (z+x))).mpr h1'
  exact hneg.congr (z11 fun z=>by
   dsimp only; rw [neg_neg,show -z+x=x - z by abel])
 have hc:Integrable (fun z:Conf N=>(p265 t z:ℂ)*g x) :=
  (Complex.ofRealCLM.integrable_comp (p145 ht)).mul_const (g x)
 have hsub:p254 t g x - g x=∫ z:Conf N,(p265 t z:ℂ)*(g (x - z) - g x):=by
  rw [p189,show (fun z:Conf N=>(p265 t z:ℂ)*(g (x - z) - g x)) =
   fun z=>(p265 t z:ℂ)*g (x - z) - (p265 t z:ℂ)*g x by funext z; ring,
   integral_sub hi hc,integral_mul_const,h1,one_mul]
 rw [hsub]
 have hKm:AEMeasurable (fun z:Conf N=>ENNReal.ofReal (p265 t z)) volume :=
  (ENNReal.continuous_ofReal.comp (p146 t)).measurable.aemeasurable
 have hgm:AEMeasurable (fun z:Conf N=>‖g (x - z) - g x‖ₑ) volume :=
  ((hgc.comp (z40.sub continuous_id)).sub z40).measurable.enorm.aemeasurable
 have hnorm1:∫⁻ z:Conf N,ENNReal.ofReal (p265 t z)=1:=by
  rw [← z37 (p145 ht)
   (z11 (p216 ht)),p187 ht,ENNReal.ofReal_one]
 calc
  ‖∫ z:Conf N,(p265 t z:ℂ)*(g (x - z) - g x)‖ₑ^2
  _ ≤ (∫⁻ z:Conf N,‖(p265 t z:ℂ)*(g (x - z) - g x)‖ₑ)^2:=by
   gcongr; exact enorm_integral_le_lintegral_enorm _
  _=(∫⁻ z:Conf N,ENNReal.ofReal (p265 t z)^(1 / 2:ℝ) *
     (ENNReal.ofReal (p265 t z)^(1 / 2:ℝ)*‖g (x - z) - g x‖ₑ))^2:=by
   congr 1; refine z47 fun z=>?_
   rw [enorm_mul,← mul_assoc,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
   have hce:‖(p265 t z:ℂ)‖ₑ=ENNReal.ofReal (p265 t z):=by
    rw [← ofReal_norm,z14,z16 (p216 ht z)]
   rw [hce]; norm_num
  _ ≤ ((∫⁻ z:Conf N,(ENNReal.ofReal (p265 t z)^(1 / 2:ℝ))^(2:ℝ))^(1 / 2:ℝ) *
     (∫⁻ z:Conf N,(ENNReal.ofReal (p265 t z)^(1 / 2:ℝ)*‖g (x - z) - g x‖ₑ)^(2:ℝ))^(1 / 2:ℝ))^2:=by
   gcongr
   exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (by constructor <;> norm_num:Real.HolderConjugate 2 2)
    (hKm.pow_const _) ((hKm.pow_const _).mul hgm)
  _=∫⁻ z:Conf N,ENNReal.ofReal (p265 t z)*‖g (x - z) - g x‖ₑ^2:=by
   have hsq (a:ENNReal):(a^(1 / 2:ℝ))^2=a:=by
    rw [← z29,← z31]; norm_num
   rw [mul_pow,hsq,hsq]
   have hL:∫⁻ z:Conf N,(ENNReal.ofReal (p265 t z)^(1 / 2:ℝ))^(2:ℝ)=1:=by
    rw [← hnorm1]; refine z47 fun z=>by rw [← z31]; norm_num
   rw [hL,one_mul]
   refine z47 fun z=>?_
   rw [z33 _ _ (by norm_num:(0:ℝ) ≤ 2),← z31]
   norm_num
lemma p116 (a b:ENNReal):(a+b)^2 ≤ 2*(a^2+b^2):=by
 by_cases ha : a=⊤
 · simp [ha]
 by_cases hb : b=⊤
 · simp [hb]
 lift a to NNReal using ha; lift b to NNReal using hb
 norm_cast
 exact_mod_cast (show ((a:ℝ)+b)^2 ≤ 2*((a:ℝ)^2+b^2) by
  nlinarith [z49 ((a:ℝ) - b)])
lemma p117 (a b c:ENNReal):(a+b+c)^2 ≤ 3*(a^2+b^2+c^2):=by
 by_cases ha : a=⊤
 · simp [ha]
 by_cases hb : b=⊤
 · simp [hb]
 by_cases hc : c=⊤
 · simp [hc]
 lift a to NNReal using ha; lift b to NNReal using hb; lift c to NNReal using hc
 norm_cast
 exact_mod_cast (show ((a:ℝ)+b+c)^2 ≤ 3*((a:ℝ)^2+b^2+c^2) by
  nlinarith [z49 ((a:ℝ) - b),z49 ((a:ℝ) - c),z49 ((b:ℝ) - c)])
lemma p118 {N:ℕ} {f:Conf N→ℂ} (hf:MemLp f 2) :
  Tendsto (fun k:ℕ=>∫⁻ x:Conf N,‖p254 (1 / ((k:ℝ)+1)) f x - f x‖ₑ^2)
   atTop (𝓝 0):=by
 have : (volume:Measure (Conf N)).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume
 rw [ENNReal.tendsto_atTop_zero]
 intro ε hε
 obtain ⟨r,hr_pos,hr_le⟩:∃ r:ℝ,0 < r ∧ ENNReal.ofReal (12*r^2) ≤ ε:=by
  by_cases htop : ε=⊤
  · exact ⟨1,zero_lt_one,by simp [htop]⟩
  ·
   have hpos:0 < ε.toReal:=ENNReal.toReal_pos hε.ne' htop
   refine ⟨Real.sqrt (ε.toReal / 12),Real.sqrt_pos.mpr (by positivity),?_⟩
   have hsq:12*Real.sqrt (ε.toReal / 12)^2=ε.toReal:=by
    rw [Real.sq_sqrt (by positivity)]; ring
   rw [hsq,ENNReal.ofReal_toReal htop]
 obtain ⟨g,hgs,hsub_le,hgc,hg_lp⟩ :=
  hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num:(2:ENNReal)≠⊤)
   (show ENNReal.ofReal r≠0 by positivity)
 have hfg_sq:∫⁻ x:Conf N,‖f x - g x‖ₑ^2 ≤ ENNReal.ofReal (r^2):=by
  have h1:eLpNorm (f - g) 2 volume ≤ ENNReal.ofReal r:=hsub_le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h1
  simp only [ENNReal.toReal_ofNat,one_div] at h1
  have h2:=ENNReal.rpow_le_rpow h1 (by norm_num:(0:ℝ) ≤ 2)
  rw [← z31,inv_mul_cancel₀ (by norm_num:(2:ℝ)≠0),z57] at h2
  have hr2:ENNReal.ofReal r^(2:ℕ)=ENNReal.ofReal (r^2) :=
   (z32 hr_pos.le 2).symm
  rw [show (∫⁻ x:Conf N,‖(f - g) x‖ₑ^(2:ℝ))=∫⁻ x:Conf N,‖f x - g x‖ₑ^2 by
   refine z47 fun x=>by simp [Pi.sub_apply]] at h2
  exact h2.trans_eq (by simpa only [ENNReal.rpow_two] using hr2)
 have hg_uc:UniformContinuous g:=hgs.uniformContinuous_of_continuous hgc
 obtain ⟨R,hR⟩:=hgs.isCompact.isBounded.subset_closedBall (0:Conf N)
 let V:ENNReal:=volume (closedBall (0:Conf N) (max R 0+1))
 have hV_lt:V < ⊤:=measure_closedBall_lt_top
 obtain ⟨η,hη_pos,hη_le⟩:∃ η : ℝ,0 < η ∧ ENNReal.ofReal (η^2)*V ≤ ENNReal.ofReal (r^2):=by
  refine ⟨r / Real.sqrt (V.toReal+1),div_pos hr_pos (Real.sqrt_pos.mpr (by positivity)),?_⟩
  calc
   ENNReal.ofReal ((r / Real.sqrt (V.toReal+1))^2)*V
   _=ENNReal.ofReal ((r / Real.sqrt (V.toReal+1))^2)*ENNReal.ofReal V.toReal:=by
    rw [ENNReal.ofReal_toReal hV_lt.ne]
   _=ENNReal.ofReal ((r / Real.sqrt (V.toReal+1))^2*V.toReal):=by
    rw [← z25 (z49 _)]
   _ ≤ ENNReal.ofReal (r^2):=by
    refine z28 ?_
    rw [div_pow,Real.sq_sqrt (by positivity)]
    have hden:V.toReal / (V.toReal+1) ≤ 1:=by rw [div_le_one (by positivity)]; linarith
    calc
     r^2 / (V.toReal+1)*V.toReal=r^2*(V.toReal / (V.toReal+1)):=by ring
     _ ≤ r^2*1:=z34 hden (z49 r)
     _=r^2:=mul_one _
 obtain ⟨δ₀,hδ₀_pos,hδ₀⟩:=Metric.uniformContinuous_iff.mp hg_uc η hη_pos
 let δ:=min δ₀ 1
 have hδ_pos:0 < δ:=lt_min hδ₀_pos zero_lt_one
 have hg_L2_lt:∫⁻ x:Conf N,‖g x‖ₑ^2 < ⊤:=by
  have h:=hg_lp.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
  simp only [ENNReal.toReal_ofNat,one_div] at h
  have hp:=z27 (by norm_num:(0:ℝ) ≤ 2) h.ne
  rw [← z31] at hp; simpa using hp
 have htail:=p53 (N:=N) hδ_pos
 rw [ENNReal.tendsto_atTop_zero] at htail
 set Cg:ENNReal:=(4*∫⁻ x:Conf N,‖g x‖ₑ^2)+1
 have hC_pos:Cg≠0:=by dsimp [Cg]; positivity
 have hC_lt:Cg < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨z30 (by norm_num) hg_L2_lt,by norm_num⟩
 obtain ⟨K,hK⟩:=htail (ENNReal.ofReal (r^2) / Cg)
  (ENNReal.div_pos (by positivity) hC_lt.ne)
 refine ⟨K,fun k hk=>?_⟩
 let t:ℝ:=1 / ((k:ℝ)+1)
 have ht:0 < t:=by positivity
 have hsplit (x:Conf N) :
   ‖p254 t f x - f x‖ₑ^2 ≤
    3*(‖p254 t (f - g) x‖ₑ^2+‖p254 t g x - g x‖ₑ^2+‖f x - g x‖ₑ^2):=by
  have heq:p254 t f x - f x =
    p254 t (f - g) x+(p254 t g x - g x)+(g x - f x):=by
   have hm:p254 t f x=p254 t (f - g) x+p254 t g x:=by
    unfold p254
    rw [← integral_add (p52 ht (hf.sub hg_lp) x)
     (p52 ht hg_lp x)]
    exact z36 (z11 fun y=>by simp [Pi.sub_apply]; ring)
   rw [hm]; ring
  have htri:‖p254 t f x - f x‖ₑ ≤
    ‖p254 t (f - g) x‖ₑ+‖p254 t g x - g x‖ₑ+‖f x - g x‖ₑ:=by
   rw [heq]
   calc
    ‖p254 t (f - g) x+(p254 t g x - g x)+(g x - f x)‖ₑ
    _ ≤ ‖p254 t (f - g) x+(p254 t g x - g x)‖ₑ+‖g x - f x‖ₑ:=enorm_add_le _ _
    _ ≤ (‖p254 t (f - g) x‖ₑ+‖p254 t g x - g x‖ₑ)+‖g x - f x‖ₑ:=by gcongr; exact enorm_add_le _ _
    _=_:=by rw [show g x - f x=-(f x - g x) by ring,enorm_neg]
  exact (pow_le_pow_left' htri 2).trans (p117 _ _ _)
 have hmid:∫⁻ x:Conf N,‖p254 t g x - g x‖ₑ^2 ≤ ENNReal.ofReal (2*r^2):=by
  have hmeas_p:AEMeasurable (fun p:Conf N × Conf N =>
    ENNReal.ofReal (p265 t p.2)*‖g (p.1 - p.2) - g p.1‖ₑ^2) (volume.prod volume):=by
   have hm1:Measurable (fun p:Conf N × Conf N=>ENNReal.ofReal (p265 t p.2)) :=
    (ENNReal.continuous_ofReal.comp ((p146 t).comp continuous_snd)).measurable
   have hm2:Measurable (fun p:Conf N × Conf N=>‖g (p.1 - p.2) - g p.1‖ₑ^2) :=
    (((hgc.comp continuous_sub).sub (hgc.comp continuous_fst)).measurable.enorm).pow_const 2
   exact (hm1.mul hm2).aemeasurable
  have hsmall (z:Conf N) (hz:‖z‖ < δ) :
    ∫⁻ x:Conf N,‖g (x - z) - g x‖ₑ^2 ≤ ENNReal.ofReal (r^2):=by
   have hz0:‖z‖ < δ₀:=hz.trans_le (min_le_left _ _)
   have hz1:‖z‖ ≤ 1:=hz.le.trans (min_le_right _ _)
   calc
    ∫⁻ x:Conf N,‖g (x - z) - g x‖ₑ^2
    _ ≤ ∫⁻ x:Conf N,(closedBall (0:Conf N) (max R 0+1)).indicator
       (fun _=>ENNReal.ofReal (η^2)) x:=by
     refine lintegral_mono fun x=>?_
     by_cases hx : x∈closedBall (0 : Conf N) (max R 0+1)
     ·
      rw [Set.indicator_of_mem hx]
      have hlt:‖g (x - z) - g x‖ < η:=by
       have:=hδ₀ (show dist (x - z) x < δ₀ by rwa [dist_eq_norm,sub_sub_cancel_left,norm_neg])
       rwa [dist_eq_norm] at this
      rw [← ofReal_norm,← z32 (z48 _)]
      exact z28 (pow_le_pow_left₀ (z48 _) hlt.le 2)
     ·
      rw [Set.indicator_of_notMem hx]
      have hx_gt:max R 0+1 < ‖x‖:=by
       simpa [mem_closedBall,dist_zero_right,not_le] using hx
      have hg1:g x=0:=by
       by_contra hne
       have:=hR (subset_tsupport _ hne)
       rw [mem_closedBall,dist_zero_right] at this
       linarith [le_max_left R 0]
      have hg2:g (x - z)=0:=by
       by_contra hne
       have:=hR (subset_tsupport _ hne)
       rw [mem_closedBall,dist_zero_right] at this
       have htri:‖x‖ ≤ ‖x - z‖+‖z‖:=by simpa using norm_add_le (x - z) z
       linarith [le_max_left R 0]
      simp [hg1,hg2]
    _=ENNReal.ofReal (η^2)*V:=lintegral_indicator_const measurableSet_closedBall _
    _ ≤ ENNReal.ofReal (r^2):=hη_le
  have hbig (z:Conf N) :
    ∫⁻ x:Conf N,‖g (x - z) - g x‖ₑ^2 ≤ 4*∫⁻ x:Conf N,‖g x‖ₑ^2:=by
   have hm1:Measurable (fun x:Conf N=>‖g (x - z)‖ₑ^2) :=
    ((hgc.comp (continuous_id.sub z40)).measurable.enorm).pow_const 2
   have hm2:Measurable (fun x:Conf N=>‖g x‖ₑ^2) :=
    (hgc.measurable.enorm).pow_const 2
   calc
    ∫⁻ x:Conf N,‖g (x - z) - g x‖ₑ^2
    _ ≤ ∫⁻ x:Conf N,2*(‖g (x - z)‖ₑ^2+‖g x‖ₑ^2):=by
     refine lintegral_mono fun x=>?_
     have htri:‖g (x - z) - g x‖ₑ ≤ ‖g (x - z)‖ₑ+‖g x‖ₑ:=by
      rw [sub_eq_add_neg]; exact (enorm_add_le _ _).trans (by rw [enorm_neg])
     exact (pow_le_pow_left' htri 2).trans (p116 _ _)
    _=2*((∫⁻ x:Conf N,‖g (x - z)‖ₑ^2)+∫⁻ x:Conf N,‖g x‖ₑ^2):=by
     rw [z41 (2:ENNReal) _ (by norm_num),
       lintegral_add_left hm1]
    _=4*∫⁻ x:Conf N,‖g x‖ₑ^2:=by
     rw [lintegral_sub_right_eq_self (fun y:Conf N=>‖g y‖ₑ^2) z]; ring
  have hnorm1:∫⁻ z:Conf N,ENNReal.ofReal (p265 t z)=1:=by
   rw [← z37 (p145 ht)
    (z11 (p216 ht)),p187 ht,ENNReal.ofReal_one]
  have hKm:AEMeasurable (fun z:Conf N=>ENNReal.ofReal (p265 t z)) volume :=
   (ENNReal.continuous_ofReal.comp (p146 t)).measurable.aemeasurable
  have hIm:AEMeasurable (fun z:Conf N=>if δ ≤ ‖z‖ then ENNReal.ofReal (p265 t z) else 0) volume :=
   (Measurable.ite (measurableSet_le z39 continuous_norm.measurable)
    (ENNReal.continuous_ofReal.comp (p146 t)).measurable z39).aemeasurable
  calc
   ∫⁻ x:Conf N,‖p254 t g x - g x‖ₑ^2
   _ ≤ ∫⁻ x:Conf N,∫⁻ z:Conf N,ENNReal.ofReal (p265 t z)*‖g (x - z) - g x‖ₑ^2 :=
    lintegral_mono fun x=>p54 ht hg_lp hgc x
   _=∫⁻ z:Conf N,ENNReal.ofReal (p265 t z) *
      ∫⁻ x:Conf N,‖g (x - z) - g x‖ₑ^2:=by
    rw [lintegral_lintegral_swap hmeas_p]
    refine z47 fun z=>z41 _ _ z26
   _ ≤ ∫⁻ z:Conf N,(ENNReal.ofReal (p265 t z)*ENNReal.ofReal (r^2) +
      (if δ ≤ ‖z‖ then ENNReal.ofReal (p265 t z) else 0)*Cg):=by
    refine lintegral_mono fun z=>?_
    by_cases hz : δ ≤ ‖z‖
    ·
     rw [if_pos hz]
     refine le_add_of_le_right ?_
     gcongr
     exact (hbig z).trans (by dsimp [Cg]; exact le_self_add)
    ·
     rw [if_neg hz,zero_mul,add_zero]
     gcongr
     exact hsmall z (lt_of_not_ge hz)
   _=(∫⁻ z:Conf N,ENNReal.ofReal (p265 t z))*ENNReal.ofReal (r^2) +
      (∫⁻ z:Conf N,if δ ≤ ‖z‖ then ENNReal.ofReal (p265 t z) else 0)*Cg:=by
    rw [lintegral_add_left' (hKm.mul_const _),
      lintegral_mul_const'' _ hKm,lintegral_mul_const'' _ hIm]
   _ ≤ ENNReal.ofReal (r^2)+ENNReal.ofReal (r^2):=by
    rw [hnorm1,one_mul]
    refine add_le_add le_rfl ?_
    have htk:=hK k hk
    calc
     (∫⁻ z:Conf N,if δ ≤ ‖z‖ then ENNReal.ofReal (p265 t z) else 0)*Cg
     _ ≤ (ENNReal.ofReal (r^2) / Cg)*Cg:=by gcongr
     _=ENNReal.ofReal (r^2):=ENNReal.div_mul_cancel hC_pos hC_lt.ne
   _=ENNReal.ofReal (2*r^2):=by
    rw [← ENNReal.ofReal_add (z49 r) (z49 r)]; ring_nf
 have hm_meas (h:Conf N→ℂ) (hh:MemLp h 2) :
   AEMeasurable (fun x:Conf N=>‖p254 t h x‖ₑ^2) volume:=by
  have hmp:AEStronglyMeasurable
    (fun p:Conf N × Conf N=>(p265 t (p.1 - p.2):ℂ)*h p.2) (volume.prod volume) :=
   (z13.comp ((p146 t).comp continuous_sub)).aestronglyMeasurable.mul
    hh.aestronglyMeasurable.comp_snd
  exact hmp.integral_prod_right'.aemeasurable.enorm.pow_const 2
 have h1m:AEMeasurable (fun x:Conf N=>‖p254 t (f - g) x‖ₑ^2) volume :=
  hm_meas (f - g) (hf.sub hg_lp)
 have h2m:AEMeasurable (fun x:Conf N=>‖p254 t g x - g x‖ₑ^2) volume:=by
  have hmp:AEStronglyMeasurable
    (fun p:Conf N × Conf N=>(p265 t (p.1 - p.2):ℂ)*g p.2) (volume.prod volume) :=
   (z13.comp ((p146 t).comp continuous_sub)).aestronglyMeasurable.mul
    hgc.aestronglyMeasurable.comp_snd
  exact (hmp.integral_prod_right'.sub hgc.aestronglyMeasurable).aemeasurable.enorm.pow_const 2
 have h3m:AEMeasurable (fun x:Conf N=>‖f x - g x‖ₑ^2) volume :=
  (hf.sub hg_lp).aestronglyMeasurable.aemeasurable.enorm.pow_const 2
 have h1_le:∫⁻ x:Conf N,‖p254 t (f - g) x‖ₑ^2 ≤ ENNReal.ofReal (r^2) :=
  (p51 ht (hf.sub hg_lp).aestronglyMeasurable.aemeasurable).trans hfg_sq
 have htot:∫⁻ x:Conf N,‖p254 t f x - f x‖ₑ^2 ≤ ENNReal.ofReal (12*r^2):=by
  calc
   ∫⁻ x:Conf N,‖p254 t f x - f x‖ₑ^2
   _ ≤ ∫⁻ x:Conf N,3*(‖p254 t (f - g) x‖ₑ^2+‖p254 t g x - g x‖ₑ^2+‖f x - g x‖ₑ^2) :=
    lintegral_mono hsplit
   _=3*((∫⁻ x:Conf N,‖p254 t (f - g) x‖ₑ^2) +
      (∫⁻ x:Conf N,‖p254 t g x - g x‖ₑ^2) +
      (∫⁻ x:Conf N,‖f x - g x‖ₑ^2)):=by
    rw [z41 (3:ENNReal) _ (by norm_num)]
    congr 1
    rw [lintegral_add_left' (f:=fun x=>‖p254 t (f - g) x‖ₑ^2+‖p254 t g x - g x‖ₑ^2) (h1m.add h2m),
      lintegral_add_left' (f:=fun x=>‖p254 t (f - g) x‖ₑ^2) h1m]
   _ ≤ 3*(ENNReal.ofReal (r^2)+ENNReal.ofReal (2*r^2)+ENNReal.ofReal (r^2)):=by
    gcongr
   _ ≤ ENNReal.ofReal (12*r^2):=by
    rw [← ENNReal.ofReal_add (z49 r) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (z49 r),
      show (3:ENNReal)=ENNReal.ofReal 3 by norm_num,
      ← z25 (by norm_num)]
    exact z28 (by nlinarith [z49 r])
 exact htot.trans hr_le
lemma p103 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3)
  {f:Conf N→ℂ} (hf:MemLp f 2) :
  Continuous (p247 t i a f):=by
 rw [continuous_iff_continuousAt]
 intro x₀
 let C:ℝ:=2^(3*N)*Real.exp (1 / 4) / Real.sqrt t
 have hbound_1d (u s:ℝ) (hs:|s| ≤ Real.sqrt t) :
   p258 t (u+s) ≤ 2*Real.exp (1 / 4)*p258 (4*t) u:=by
  have hsrt:0 < Real.sqrt t:=Real.sqrt_pos.mpr ht
  have hs2:s^2 ≤ t:=by
   have:=(sq_le_sq₀ (z63 s) hsrt.le).mpr hs
   rwa [sq_abs,Real.sq_sqrt ht.le] at this
  rw [p113 ht (u+s),p113 (by positivity:0 < 4*t) u]
  have hpref:(Real.sqrt (2*Real.pi*t))⁻¹=2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹:=by
   rw [show 2*Real.pi*(4*t)=4*(2*Real.pi*t) by ring,
     z55 (by norm_num:(0:ℝ) ≤ 4),show Real.sqrt 4=2 by norm_num]
   field_simp
  rw [hpref]
  have hexp:Real.exp (-((u+s)^2 / (2*t))) ≤
    Real.exp (1 / 4)*Real.exp (-(u^2 / (2*(4*t)))):=by
   rw [← z52]
   refine Real.exp_le_exp.mpr ?_
   have : u^2 / 2 - s^2 ≤ (u+s)^2:=by nlinarith [z49 (u+2*s)]
   have hdiv:u^2 / (8*t) - 1 / 4 ≤ (u+s)^2 / (2*t):=by
    rw [show u^2 / (8*t) - 1 / 4=(u^2 / 2 - t) / (4*t) by field_simp; ring]
    calc
     (u^2 / 2 - t) / (4*t)
     _ ≤ (u^2 / 2 - s^2) / (4*t):=div_le_div_of_nonneg_right (by linarith) (by positivity)
     _ ≤ (u+s)^2 / (4*t):=div_le_div_of_nonneg_right this (by positivity)
     _ ≤ (u+s)^2 / (2*t):=div_le_div_of_nonneg_left (z49 _) (by positivity) (by linarith)
   rw [show u^2 / (2*(4*t))=u^2 / (8*t) by ring]
   linarith
  calc
   2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹*Real.exp (-((u+s)^2 / (2*t)))
   _ ≤ 2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹ *
     (Real.exp (1 / 4)*Real.exp (-(u^2 / (2*(4*t))))) :=
    z34 hexp (by positivity)
   _=2*Real.exp (1 / 4) *
     ((Real.sqrt (2*Real.pi*(4*t)))⁻¹*Real.exp (-(u^2 / (2*(4*t))))):=by ring
 let B:ℝ:=(2*Real.exp (1 / 4))^(3*N) / Real.sqrt t
 let bound:Conf N→ℝ:=fun y=>B*(p265 (4*t) (x₀ - y)*‖f y‖)
 have hbound_int:Integrable bound:=by
  refine ((p52 (by positivity:0 < 4*t) hf x₀).norm.congr ?_).const_mul B
  exact z11 fun y=>by
   dsimp only
   rw [norm_mul,z14,z16 (p216 (by positivity) _)]
 refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hbound_int ?_
 ·
  refine z11 fun x=>?_
  exact (z13.comp
   ((p133 t i a).comp (z40.sub continuous_id))).aestronglyMeasurable.mul
   hf.aestronglyMeasurable
 ·
  filter_upwards [Metric.ball_mem_nhds x₀ (Real.sqrt_pos.mpr ht)] with x hx
  refine z11 fun y=>?_
  rw [mem_ball,dist_eq_norm] at hx
  rw [norm_mul,z14,Real.norm_eq_abs]
  have hcoord (j:Fin N) (b:Fin 3):|((x - x₀) j).ofLp b| ≤ Real.sqrt t:=by
   have h1:|((x - x₀) j).ofLp b| ≤ ‖(x - x₀) j‖:=by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((x - x₀) j) b
   have h2:‖(x - x₀) j‖ ≤ ‖x - x₀‖:=norm_le_pi_norm (x - x₀) j
   exact (h1.trans h2).trans hx.le
  have hle:|p260 t i a (x - y)| ≤ B*p265 (4*t) (x₀ - y):=by
   unfold p260 p265 p259
   rw [← z22 Finset.univ (fun j=>∏ b:Fin 3,p258 t (((x - y) j).ofLp b))
      (z21 i),
     ← z22 Finset.univ (fun b=>p258 t (((x - y) i).ofLp b))
      (z21 a),
     ← z22 Finset.univ (fun j=>∏ b:Fin 3,p258 (4*t) (((x₀ - y) j).ofLp b))
      (z21 i),
     ← z22 Finset.univ (fun b=>p258 (4*t) (((x₀ - y) i).ofLp b))
      (z21 a)]
   have h0_eq:((x - y) i).ofLp a=((x₀ - y) i).ofLp a+((x - x₀) i).ofLp a:=by
    change (x i).ofLp a - (y i).ofLp a=((x₀ i).ofLp a - (y i).ofLp a)+((x i).ofLp a - (x₀ i).ofLp a)
    ring
   have h0_le:|p252 t (((x - y) i).ofLp a)| ≤
     2*Real.exp (1 / 4) / Real.sqrt t*p258 (4*t) (((x₀ - y) i).ofLp a):=by
    rw [h0_eq]; exact p83 ht _ _ (hcoord i a)
   have hb_le:∏ b∈Finset.univ.erase a,p258 t (((x - y) i).ofLp b) ≤
     (2*Real.exp (1 / 4))^2 *
      ∏ b∈Finset.univ.erase a,p258 (4*t) (((x₀ - y) i).ofLp b):=by
    calc
     ∏ b∈Finset.univ.erase a,p258 t (((x - y) i).ofLp b)
     _ ≤ ∏ b∈Finset.univ.erase a,
        (2*Real.exp (1 / 4)*p258 (4*t) (((x₀ - y) i).ofLp b)):=by
      refine Finset.prod_le_prod (fun _ _=>p205 ht _) fun b _=>?_
      have heq:((x - y) i).ofLp b=((x₀ - y) i).ofLp b+((x - x₀) i).ofLp b:=by
       change (x i).ofLp b - (y i).ofLp b=((x₀ i).ofLp b - (y i).ofLp b)+((x i).ofLp b - (x₀ i).ofLp b)
       ring
      rw [heq]; exact hbound_1d _ _ (hcoord i b)
     _=(2*Real.exp (1 / 4))^2 *
        ∏ b∈Finset.univ.erase a,p258 (4*t) (((x₀ - y) i).ofLp b):=by
      rw [Finset.prod_mul_distrib,Finset.prod_const,
        Finset.card_erase_of_mem (z21 a),Finset.card_fin]
   have hj_le:∏ j∈Finset.univ.erase i,(∏ b:Fin 3,p258 t (((x - y) j).ofLp b)) ≤
     (2*Real.exp (1 / 4))^(3*(N - 1)) *
      ∏ j∈Finset.univ.erase i,(∏ b:Fin 3,p258 (4*t) (((x₀ - y) j).ofLp b)):=by
    calc
     ∏ j∈Finset.univ.erase i,(∏ b:Fin 3,p258 t (((x - y) j).ofLp b))
     _ ≤ ∏ j∈Finset.univ.erase i,
        ((2*Real.exp (1 / 4))^3 *
         ∏ b:Fin 3,p258 (4*t) (((x₀ - y) j).ofLp b)):=by
      refine Finset.prod_le_prod
       (fun _ _=>Finset.prod_nonneg fun _ _=>p205 ht _) fun j _=>?_
      calc
       ∏ b:Fin 3,p258 t (((x - y) j).ofLp b)
       _ ≤ ∏ b:Fin 3,(2*Real.exp (1 / 4)*p258 (4*t) (((x₀ - y) j).ofLp b)):=by
        refine Finset.prod_le_prod (fun _ _=>p205 ht _) fun b _=>?_
        have heq:((x - y) j).ofLp b=((x₀ - y) j).ofLp b+((x - x₀) j).ofLp b:=by
         change (x j).ofLp b - (y j).ofLp b=((x₀ j).ofLp b - (y j).ofLp b)+((x j).ofLp b - (x₀ j).ofLp b)
         ring
        rw [heq]; exact hbound_1d _ _ (hcoord j b)
       _=(2*Real.exp (1 / 4))^3 *
          ∏ b:Fin 3,p258 (4*t) (((x₀ - y) j).ofLp b):=by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
     _=(2*Real.exp (1 / 4))^(3*(N - 1)) *
        ∏ j∈Finset.univ.erase i,(∏ b:Fin 3,p258 (4*t) (((x₀ - y) j).ofLp b)):=by
      rw [Finset.prod_mul_distrib,Finset.prod_const,
        Finset.card_erase_of_mem (z21 i),Finset.card_fin,← pow_mul]
   have hpow:(2*Real.exp (1 / 4))*(2*Real.exp (1 / 4))^2 *
     (2*Real.exp (1 / 4))^(3*(N - 1))=(2*Real.exp (1 / 4))^(3*N):=by
    have hN:1 ≤ N:=by have:=i.isLt; omega
    rw [show (2*Real.exp (1 / 4))*(2*Real.exp (1 / 4))^2=(2*Real.exp (1 / 4))^3 by ring,
      ← pow_add]
    congr 1; omega
   rw [show -(((x - y) i).ofLp a / t) *
      ((p258 t (((x - y) i).ofLp a)*∏ b∈Finset.univ.erase a,p258 t (((x - y) i).ofLp b)) *
       ∏ j∈Finset.univ.erase i,∏ b:Fin 3,p258 t (((x - y) j).ofLp b)) =
     p252 t (((x - y) i).ofLp a) *
      (∏ b∈Finset.univ.erase a,p258 t (((x - y) i).ofLp b)) *
      (∏ j∈Finset.univ.erase i,∏ b:Fin 3,p258 t (((x - y) j).ofLp b)) by
     unfold p252; ring]
   rw [abs_mul,abs_mul,
     abs_of_pos (Finset.prod_pos fun _ _=>p231 ht _),
     abs_of_pos (Finset.prod_pos fun _ _=>Finset.prod_pos fun _ _=>p231 ht _)]
   calc
    |p252 t (((x - y) i).ofLp a)| *
      (∏ b∈Finset.univ.erase a,p258 t (((x - y) i).ofLp b)) *
      (∏ j∈Finset.univ.erase i,∏ b:Fin 3,p258 t (((x - y) j).ofLp b))
    _ ≤ (2*Real.exp (1 / 4) / Real.sqrt t*p258 (4*t) (((x₀ - y) i).ofLp a)) *
      ((2*Real.exp (1 / 4))^2 *
       ∏ b∈Finset.univ.erase a,p258 (4*t) (((x₀ - y) i).ofLp b)) *
      ((2*Real.exp (1 / 4))^(3*(N - 1)) *
       ∏ j∈Finset.univ.erase i,∏ b:Fin 3,p258 (4*t) (((x₀ - y) j).ofLp b)) :=
     mul_le_mul (mul_le_mul h0_le hb_le
      (Finset.prod_nonneg fun _ _=>p205 ht _)
      (z65 (by positivity) (p205 (by positivity) _)))
      hj_le (Finset.prod_nonneg fun _ _=>Finset.prod_nonneg fun _ _=>p205 ht _)
      (z65 (z65 (by positivity) (p205 (by positivity) _))
       (z65 (by positivity) (Finset.prod_nonneg fun _ _=>p205 (by positivity) _)))
    _=((2*Real.exp (1 / 4))*(2*Real.exp (1 / 4))^2 *
       (2*Real.exp (1 / 4))^(3*(N - 1))) / Real.sqrt t *
      ((p258 (4*t) (((x₀ - y) i).ofLp a) *
        ∏ b∈Finset.univ.erase a,p258 (4*t) (((x₀ - y) i).ofLp b)) *
       ∏ j∈Finset.univ.erase i,∏ b:Fin 3,p258 (4*t) (((x₀ - y) j).ofLp b)):=by ring
    _=_:=by rw [hpow]
  dsimp [bound]
  rw [← mul_assoc]
  exact z35 hle (z48 _)
 ·
  refine z11 fun y=>?_
  exact (z13.comp
   ((p133 t i a).comp (continuous_id.sub z40))).continuousAt.mul continuousAt_const
lemma p119 {N:ℕ} {t:ℝ} (ht:0 < t)
  {f:Conf N→ℂ} (hf:MemLp f 2):Continuous (p254 t f):=by
 rw [continuous_iff_continuousAt]
 intro x₀
 have hbound_1d (u s:ℝ) (hs:|s| ≤ Real.sqrt t) :
   p258 t (u+s) ≤ 2*Real.exp (1 / 4)*p258 (4*t) u:=by
  have hsrt:0 < Real.sqrt t:=Real.sqrt_pos.mpr ht
  have hs2:s^2 ≤ t:=by
   have:=(sq_le_sq₀ (z63 s) hsrt.le).mpr hs
   rwa [sq_abs,Real.sq_sqrt ht.le] at this
  rw [p113 ht (u+s),p113 (by positivity:0 < 4*t) u]
  have hpref:(Real.sqrt (2*Real.pi*t))⁻¹=2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹:=by
   rw [show 2*Real.pi*(4*t)=4*(2*Real.pi*t) by ring,
     z55 (by norm_num:(0:ℝ) ≤ 4),show Real.sqrt 4=2 by norm_num]
   field_simp
  rw [hpref]
  have hexp:Real.exp (-((u+s)^2 / (2*t))) ≤
    Real.exp (1 / 4)*Real.exp (-(u^2 / (2*(4*t)))):=by
   rw [← z52]
   refine Real.exp_le_exp.mpr ?_
   have : u^2 / 2 - s^2 ≤ (u+s)^2:=by nlinarith [z49 (u+2*s)]
   have hdiv:u^2 / (8*t) - 1 / 4 ≤ (u+s)^2 / (2*t):=by
    rw [show u^2 / (8*t) - 1 / 4=(u^2 / 2 - t) / (4*t) by field_simp; ring]
    calc
     (u^2 / 2 - t) / (4*t)
     _ ≤ (u^2 / 2 - s^2) / (4*t):=div_le_div_of_nonneg_right (by linarith) (by positivity)
     _ ≤ (u+s)^2 / (4*t):=div_le_div_of_nonneg_right this (by positivity)
     _ ≤ (u+s)^2 / (2*t):=div_le_div_of_nonneg_left (z49 _) (by positivity) (by linarith)
   rw [show u^2 / (2*(4*t))=u^2 / (8*t) by ring]; linarith
  calc
   2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹*Real.exp (-((u+s)^2 / (2*t)))
   _ ≤ 2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹ *
     (Real.exp (1 / 4)*Real.exp (-(u^2 / (2*(4*t))))) :=
    z34 hexp (by positivity)
   _=2*Real.exp (1 / 4) *
     ((Real.sqrt (2*Real.pi*(4*t)))⁻¹*Real.exp (-(u^2 / (2*(4*t))))):=by ring
 let B:ℝ:=(2*Real.exp (1 / 4))^(3*N)
 have hbound_int:Integrable (fun y:Conf N=>B*(p265 (4*t) (x₀ - y)*‖f y‖)):=by
  refine ((p52 (by positivity:0 < 4*t) hf x₀).norm.congr ?_).const_mul B
  exact z11 fun y=>by
   dsimp only
   rw [norm_mul,z14,z16 (p216 (by positivity) _)]
 refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hbound_int ?_
 ·
  refine z11 fun x=>?_
  exact (z13.comp
   ((p146 t).comp (z40.sub continuous_id))).aestronglyMeasurable.mul
   hf.aestronglyMeasurable
 ·
  filter_upwards [Metric.ball_mem_nhds x₀ (Real.sqrt_pos.mpr ht)] with x hx
  refine z11 fun y=>?_
  rw [mem_ball,dist_eq_norm] at hx
  rw [norm_mul,z14,z16 (p216 ht _),← mul_assoc]
  refine z35 ?_ (z48 _)
  unfold p265 p259
  calc
   ∏ j:Fin N,∏ b:Fin 3,p258 t (((x - y) j).ofLp b)
   _ ≤ ∏ j:Fin N,((2*Real.exp (1 / 4))^3 *
      ∏ b:Fin 3,p258 (4*t) (((x₀ - y) j).ofLp b)):=by
    refine Finset.prod_le_prod
     (fun _ _=>Finset.prod_nonneg fun _ _=>p205 ht _) fun j _=>?_
    calc
     ∏ b:Fin 3,p258 t (((x - y) j).ofLp b)
     _ ≤ ∏ b:Fin 3,(2*Real.exp (1 / 4)*p258 (4*t) (((x₀ - y) j).ofLp b)):=by
      refine Finset.prod_le_prod (fun _ _=>p205 ht _) fun b _=>?_
      have heq:((x - y) j).ofLp b=((x₀ - y) j).ofLp b+((x - x₀) j).ofLp b:=by
       change (x j).ofLp b - (y j).ofLp b=((x₀ j).ofLp b - (y j).ofLp b)+((x j).ofLp b - (x₀ j).ofLp b)
       ring
      have hcb:|((x - x₀) j).ofLp b| ≤ Real.sqrt t :=
       (by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((x - x₀) j) b :
        |((x - x₀) j).ofLp b| ≤ ‖(x - x₀) j‖).trans ((norm_le_pi_norm (x - x₀) j).trans hx.le)
      rw [heq]; exact hbound_1d _ _ hcb
     _=(2*Real.exp (1 / 4))^3*∏ b:Fin 3,p258 (4*t) (((x₀ - y) j).ofLp b):=by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
   _=B*∏ j:Fin N,∏ b:Fin 3,p258 (4*t) (((x₀ - y) j).ofLp b):=by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,← pow_mul]
 ·
  refine z11 fun y=>?_
  exact (z13.comp
   ((p146 t).comp (continuous_id.sub z40))).continuousAt.mul continuousAt_const
lemma p170 {t:ℝ} (ht:0 < t) (u s:ℝ) (hs:|s| ≤ Real.sqrt t) :
  p258 t (u+s) ≤ 2*Real.exp (1 / 2)*p258 (4*t) u:=by
 have ht4:0 < 4*t:=by positivity
 rw [p113 ht,p113 ht4]
 have hsqrt_eq:(Real.sqrt (2*Real.pi*t))⁻¹=2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹:=by
  rw [show 2*Real.pi*(4*t)=4*(2*Real.pi*t) by ring,
    z55 (by norm_num:(0:ℝ) ≤ 4),show Real.sqrt 4=2 by norm_num]; field_simp
 have hsq:s^2 ≤ t:=by
  simpa [sq_abs,Real.sq_sqrt ht.le] using (sq_le_sq₀ (z63 s) (Real.sqrt_nonneg t)).mpr hs
 have hexp_arg:-((u+s)^2 / (2*t)) ≤ 1 / 2 - u^2 / (2*(4*t)):=by
  have h1:u^2 - 2*s^2 ≤ 2*(u+s)^2:=by nlinarith [z49 (u+2*s)]
  have h2:-((u+s)^2 / (2*t))=-(4*(u+s)^2) / (8*t):=by field_simp; ring
  have h3:(1 / 2:ℝ) - u^2 / (2*(4*t))=(4*t - u^2) / (8*t):=by field_simp; ring
  rw [h2,h3]
  exact div_le_div_of_nonneg_right (by nlinarith [z49 u]) (by positivity)
 have hexp:Real.exp (-((u+s)^2 / (2*t))) ≤
   Real.exp (1 / 2)*Real.exp (-(u^2 / (2*(4*t)))):=by
  rw [← z52]; exact Real.exp_le_exp.mpr (by linarith)
 rw [hsqrt_eq]
 calc
  2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹*Real.exp (-((u+s)^2 / (2*t)))
  _ ≤ 2*(Real.sqrt (2*Real.pi*(4*t)))⁻¹ *
     (Real.exp (1 / 2)*Real.exp (-(u^2 / (2*(4*t))))) :=
   z34 hexp (by positivity)
  _=2*Real.exp (1 / 2)*((Real.sqrt (2*Real.pi*(4*t)))⁻¹ *
     Real.exp (-(u^2 / (2*(4*t))))):=by ring
lemma p55 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3)
  (x v:Conf N) (hv:‖v‖ ≤ Real.sqrt t) :
  |p260 t i a (x+v)| ≤
   (4*Real.exp (1 / 2))^(3*N) / Real.sqrt t*p265 (4*t) x:=by
 have ht4:0 < 4*t:=by positivity
 have hcoord (j:Fin N) (b:Fin 3):|(v j).ofLp b| ≤ Real.sqrt t :=
  ((PiLp.norm_apply_le (v j) b).trans (norm_le_pi_norm v j)).trans hv
 have h2_exp:(2:ℝ)*Real.exp (1 / 4) ≤ 4*Real.exp (1 / 2):=by
  have:=Real.exp_le_exp.mpr (by norm_num:(1 / 4:ℝ) ≤ 1 / 2)
  linarith [z17 (1 / 2:ℝ)]
 have hd_le:|p252 t ((x i).ofLp a+(v i).ofLp a)| ≤
   (4*Real.exp (1 / 2) / Real.sqrt t)*p258 (4*t) ((x i).ofLp a) :=
  (p83 ht ((x i).ofLp a) ((v i).ofLp a) (hcoord i a)).trans
   (z35 (div_le_div_of_nonneg_right h2_exp (Real.sqrt_nonneg _)) (p205 ht4 _))
 have hg_le (j:Fin N) (b:Fin 3) :
   p258 t ((x j).ofLp b+(v j).ofLp b) ≤ 4*Real.exp (1 / 2)*p258 (4*t) ((x j).ofLp b) :=
  (p170 ht _ _ (hcoord j b)).trans
   (z35 (by linarith [z17 (1 / 2:ℝ)]) (p205 ht4 _))
 have h3_le (j:Fin N):p259 t (x j+v j) ≤ (4*Real.exp (1 / 2))^3*p259 (4*t) (x j):=by
  unfold p259
  calc
   ∏ b:Fin 3,p258 t ((x j+v j).ofLp b)
   _ ≤ ∏ b:Fin 3,(4*Real.exp (1 / 2)*p258 (4*t) ((x j).ofLp b)) :=
    Finset.prod_le_prod (fun _ _=>p205 ht _) (fun b _=>hg_le j b)
   _=_:=by rw [Finset.prod_mul_distrib]; simp
 have h3_i:|p252 t ((x i).ofLp a+(v i).ofLp a)| *
   ∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b+(v i).ofLp b) ≤
   ((4*Real.exp (1 / 2))^3 / Real.sqrt t)*p259 (4*t) (x i):=by
  have hrest:∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b+(v i).ofLp b) ≤
    (4*Real.exp (1 / 2))^2*∏ b∈Finset.univ.erase a,p258 (4*t) ((x i).ofLp b):=by
   calc
    _ ≤ ∏ b∈Finset.univ.erase a,(4*Real.exp (1 / 2)*p258 (4*t) ((x i).ofLp b)) :=
      Finset.prod_le_prod (fun _ _=>p205 ht _) (fun b _=>hg_le i b)
    _=_:=by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (z21 a)]; simp
  calc
   _ ≤ ((4*Real.exp (1 / 2) / Real.sqrt t)*p258 (4*t) ((x i).ofLp a)) *
       ((4*Real.exp (1 / 2))^2*∏ b∈Finset.univ.erase a,p258 (4*t) ((x i).ofLp b)) :=
     mul_le_mul hd_le hrest (Finset.prod_nonneg fun _ _=>p205 ht _)
      (z65 (by positivity) (p205 ht4 _))
   _=((4*Real.exp (1 / 2))^3 / Real.sqrt t) *
      (p258 (4*t) ((x i).ofLp a)*∏ b∈Finset.univ.erase a,p258 (4*t) ((x i).ofLp b)):=by ring
   _=_:=by
    unfold p259
    rw [z22 Finset.univ (fun b=>p258 (4*t) ((x i).ofLp b)) (z21 a)]
 have hprod_rest:∏ j∈Finset.univ.erase i,p259 t (x j+v j) ≤
   (4*Real.exp (1 / 2))^(3*(N - 1))*∏ j∈Finset.univ.erase i,p259 (4*t) (x j):=by
  calc
   _ ≤ ∏ j∈Finset.univ.erase i,((4*Real.exp (1 / 2))^3*p259 (4*t) (x j)) :=
     Finset.prod_le_prod (fun _ _=>p206 ht _) (fun j _=>h3_le j)
   _=_:=by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (z21 i),
      Finset.card_fin,← pow_mul]
 have hpow:(4*Real.exp (1 / 2))^3*(4*Real.exp (1 / 2))^(3*(N - 1)) =
   (4*Real.exp (1 / 2))^(3*N):=by
  rw [← pow_add]; congr 1; have : 1 ≤ N:=Fin.pos i; omega
 rw [p115 ht i a (x+v),← z22 Finset.univ _ (z21 i),if_pos rfl]
 have hprod_eq:∏ j∈Finset.univ.erase i,
   (if j=i then |p253 t a ((x+v) j)| else p259 t ((x+v) j)) =
   ∏ j∈Finset.univ.erase i,p259 t (x j+v j) :=
  Finset.prod_congr rfl fun j hj=>by rw [if_neg (Finset.ne_of_mem_erase hj)]; rfl
 rw [hprod_eq]
 have h3_i':|p253 t a ((x+v) i)| ≤ ((4*Real.exp (1 / 2))^3 / Real.sqrt t)*p259 (4*t) (x i):=by
  have : |p253 t a ((x+v) i)| = |p252 t ((x i).ofLp a+(v i).ofLp a)| *
    ∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b+(v i).ofLp b):=by
   rw [p98 ht a ((x+v) i),← z22 Finset.univ _ (z21 a),if_pos rfl]
   congr 1; exact Finset.prod_congr rfl fun b hb=>by rw [if_neg (Finset.ne_of_mem_erase hb)]; rfl
  rw [this]; exact h3_i
 calc
  |p253 t a ((x+v) i)| * ∏ j∈Finset.univ.erase i,p259 t (x j+v j)
  _ ≤ (((4*Real.exp (1 / 2))^3 / Real.sqrt t)*p259 (4*t) (x i)) *
     ((4*Real.exp (1 / 2))^(3*(N - 1))*∏ j∈Finset.univ.erase i,p259 (4*t) (x j)) :=
   mul_le_mul h3_i' hprod_rest (Finset.prod_nonneg fun _ _=>p206 ht _)
    (z65 (by positivity) (p206 ht4 _))
  _=((4*Real.exp (1 / 2))^3*(4*Real.exp (1 / 2))^(3*(N - 1)) / Real.sqrt t) *
     (p259 (4*t) (x i)*∏ j∈Finset.univ.erase i,p259 (4*t) (x j)):=by ring
  _=_:=by
   rw [hpow]; unfold p265
   rw [z22 Finset.univ (fun j=>p259 (4*t) (x j)) (z21 i)]
noncomputable def p218 {N:ℕ} (i:Fin N) (a:Fin 3):Conf N →L[ℝ] ℝ :=
 (EuclideanSpace.proj (𝕜:=ℝ) a).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin N=>E3) i)
lemma p84 {N:ℕ} (i:Fin N) (a:Fin 3) :
  ‖p218 (N:=N) i a‖ ≤ 1 :=
 ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v=>by
  rw [one_mul]; exact (PiLp.norm_apply_le (v i) a).trans (norm_le_pi_norm v i)
lemma p68 {E ι : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s:Finset ι) {f:ι → E→ℝ} {f':ι → E →L[ℝ] ℝ} {x:E}
  (hf:∀ i∈s,HasFDerivAt (f i) (f' i) x) :
  HasFDerivAt (fun z=>∏ i∈s,f i z)
   (∑ i∈s,(∏ j∈s.erase i,f j x) • f' i) x:=by
 induction s using Finset.induction_on with
 | empty=>simpa using hasFDerivAt_const (1:ℝ) x
 | @insert a s ha ih =>
  have h1:=hf a (Finset.mem_insert_self a s)
  have h2:=ih fun i hi=>hf i (Finset.mem_insert_of_mem hi)
  have hp:HasFDerivAt (fun z=>f a z*∏ i∈s,f i z)
    (f a x • ∑ i∈s,(∏ j∈s.erase i,f j x) • f' i+(∏ i∈s,f i x) • f' a) x:=h1.mul h2
  refine (hp.congr_fderiv ?_).congr_of_eventuallyEq (z11 fun z=>Finset.prod_insert ha)
  apply ContinuousLinearMap.ext; intro v
  simp only [Finset.sum_insert ha,Finset.erase_insert ha,add_apply,smul_apply,sum_apply,
   smul_eq_mul,z24]
  have hterm:∑ i∈s,f a x*((∏ j∈s.erase i,f j x)*f' i v) =
    ∑ i∈s,(∏ j∈(insert a s).erase i,f j x)*f' i v :=
   z18 rfl fun i hi=>by
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      Finset.prod_insert (fun hmem=>ha (Finset.mem_of_mem_erase hmem))]; ring
  rw [hterm,add_comm]
lemma p136 {N:ℕ} {t:ℝ} (ht:0 < t) (x:Conf N) :
  HasFDerivAt (p265 t) (∑ i:Fin N,∑ a:Fin 3,p260 t i a x • p218 i a) x:=by
 have hg (i:Fin N) (a:Fin 3):HasFDerivAt (fun z:Conf N=>p258 t ((z i).ofLp a))
   (p252 t ((x i).ofLp a) • p218 i a) x:=by
  have h1:HasFDerivAt (p258 t)
    (ContinuousLinearMap.smulRight (1:ℝ →L[ℝ] ℝ) (p252 t ((x i).ofLp a)))
    (p218 i a x):=(p130 ht ((x i).ofLp a)).hasFDerivAt
  exact (h1.comp x (p218 i a).hasFDerivAt).congr_fderiv
   (ContinuousLinearMap.ext fun v=>by simp [smul_eq_mul,mul_comm])
 have h3 (i:Fin N):HasFDerivAt (fun z:Conf N=>p259 t (z i))
   ((p252 t ((x i).ofLp 0)*p258 t ((x i).ofLp 1)*p258 t ((x i).ofLp 2)) • p218 i 0 +
   (p258 t ((x i).ofLp 0)*p252 t ((x i).ofLp 1)*p258 t ((x i).ofLp 2)) • p218 i 1 +
   (p258 t ((x i).ofLp 0)*p258 t ((x i).ofLp 1)*p252 t ((x i).ofLp 2)) • p218 i 2) x:=by
  have hprod_eq:(fun z:Conf N=>p259 t (z i)) =
    fun z=>p258 t ((z i).ofLp 0)*(p258 t ((z i).ofLp 1)*p258 t ((z i).ofLp 2)):=by
   funext z; unfold p259; rw [Fin.prod_univ_three]; ring
  rw [hprod_eq]
  refine ((hg i 0).mul ((hg i 1).mul (hg i 2))).congr_fderiv ?_
  ext v; simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply]; ring
 have hprod_s (s:Finset (Fin N)) :
   HasFDerivAt (fun z:Conf N=>∏ i∈s,p259 t (z i))
    (∑ i∈s,(∏ j∈s.erase i,p259 t (x j)) •
     ((p252 t ((x i).ofLp 0)*p258 t ((x i).ofLp 1)*p258 t ((x i).ofLp 2)) • p218 i 0 +
     (p258 t ((x i).ofLp 0)*p252 t ((x i).ofLp 1)*p258 t ((x i).ofLp 2)) • p218 i 1 +
     (p258 t ((x i).ofLp 0)*p258 t ((x i).ofLp 1)*p252 t ((x i).ofLp 2)) • p218 i 2)) x:=by
  induction s using Finset.induction_on with
  | empty =>
   simpa using (hasFDerivAt_const (1:ℝ) x)
  | @insert k s hk ih =>
   have hmul:=(h3 k).mul ih
   have hfeq:(fun z:Conf N=>∏ i∈insert k s,p259 t (z i)) =
     (fun z:Conf N=>p259 t (z k))*(fun z:Conf N=>∏ i∈s,p259 t (z i)):=by
    funext z; exact Finset.prod_insert hk
   rw [hfeq]
   refine hmul.congr_fderiv ?_
   ext v
   simp only [add_apply,smul_apply,sum_apply,smul_eq_mul,Finset.sum_insert hk,
    Finset.erase_insert hk]
   have hterm:∑ i∈s,
     (∏ j∈(insert k s).erase i,p259 t (x j)) *
      (p252 t ((x i).ofLp 0)*p258 t ((x i).ofLp 1)*p258 t ((x i).ofLp 2)*p218 i 0 v +
      p258 t ((x i).ofLp 0)*p252 t ((x i).ofLp 1)*p258 t ((x i).ofLp 2)*p218 i 1 v +
      p258 t ((x i).ofLp 0)*p258 t ((x i).ofLp 1)*p252 t ((x i).ofLp 2)*p218 i 2 v) =
     p259 t (x k)*∑ i∈s,
      (∏ j∈s.erase i,p259 t (x j)) *
       (p252 t ((x i).ofLp 0)*p258 t ((x i).ofLp 1)*p258 t ((x i).ofLp 2)*p218 i 0 v +
       p258 t ((x i).ofLp 0)*p252 t ((x i).ofLp 1)*p258 t ((x i).ofLp 2)*p218 i 1 v +
       p258 t ((x i).ofLp 0)*p258 t ((x i).ofLp 1)*p252 t ((x i).ofLp 2)*p218 i 2 v):=by
    rw [z24]
    refine z18 rfl fun i hi=>?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi hk).symm,
      Finset.prod_insert (fun hmem=>hk (Finset.mem_of_mem_erase hmem))]
    ring
   rw [hterm]; ring
 unfold p265
 refine (hprod_s Finset.univ).congr_fderiv ?_
 ext v
 simp only [sum_apply,add_apply,smul_apply,smul_eq_mul,Fin.sum_univ_three]
 refine z18 rfl fun i _=>?_
 have hd (a:Fin 3):p260 t i a x =
   p252 t ((x i).ofLp a)*(∏ b∈Finset.univ.erase a,p258 t ((x i).ofLp b)) *
    (∏ j∈Finset.univ.erase i,p259 t (x j)):=by
  unfold p260 p265
  rw [← z22 Finset.univ (fun j=>p259 t (x j)) (z21 i)]
  unfold p259
  rw [← z22 Finset.univ (fun b=>p258 t ((x i).ofLp b)) (z21 a)]
  unfold p252; ring
 rw [hd 0,hd 1,hd 2,
   show (Finset.univ:Finset (Fin 3)).erase 0={1,2} by decide,Finset.prod_pair (by decide),
   show (Finset.univ:Finset (Fin 3)).erase 1={0,2} by decide,Finset.prod_pair (by decide),
   show (Finset.univ:Finset (Fin 3)).erase 2={0,1} by decide,Finset.prod_pair (by decide)]
 ring
lemma p104 {N:ℕ} {t:ℝ} (ht:0 < t) {F:Conf N→ℂ} (hF:MemLp F 2)
  (x:Conf N) :
  HasFDerivAt (p254 t F)
   (∑ i:Fin N,∑ a:Fin 3,(p218 i a).smulRight (p247 t i a F x)) x:=by
 let L_y (x' y:Conf N):Conf N →L[ℝ] ℂ :=
  ∑ i:Fin N,∑ a:Fin 3,(p218 i a).smulRight ((p260 t i a (x' - y):ℂ)*F y)
 let C:ℝ:=3*(N:ℝ)*((4*Real.exp (1 / 2))^(3*N) / Real.sqrt t)
 let bound:Conf N→ℝ:=fun y=>C*(p265 (4*t) (x - y)*‖F y‖)
 have hbound_int:Integrable bound :=
  ((p52 (by positivity:0 < 4*t) hF x).norm.congr
   (z11 fun y=>by
    dsimp only; rw [norm_mul,z14,z16 (p216 (by positivity) _)])).const_mul C
 have hL_meas:AEStronglyMeasurable (fun y:Conf N=>L_y x y) volume :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
   Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
    (ContinuousLinearMap.smulRightL ℝ (Conf N) ℂ (p218 i a)).continuous.comp_aestronglyMeasurable
     ((z13.comp ((p133 t i a).comp (z40.sub continuous_id))).aestronglyMeasurable.mul
      hF.aestronglyMeasurable)
 have hderiv:∀ᵐ y:Conf N,∀ x'∈Metric.ball x (Real.sqrt t),
   HasFDerivAt (fun z=>(p265 t (z - y):ℂ)*F y) (L_y x' y) x':=by
  refine z11 fun y x' _=>?_
  have hk:=(p136 ht (x' - y)).comp x' ((hasFDerivAt_id x').sub_const y)
  refine ((Complex.ofRealCLM.hasFDerivAt.comp x' hk).mul_const (F y)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [L_y,sum_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
   ContinuousLinearMap.id_apply,smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofRealCLM_apply]
  push_cast; simp_rw [z24]
  exact z18 rfl fun i _=>z18 rfl fun a _=>by ring
 have hdom:∀ᵐ y:Conf N,∀ x'∈Metric.ball x (Real.sqrt t),‖L_y x' y‖ ≤ bound y:=by
  refine z11 fun y x' hx'=>?_
  rw [Metric.mem_ball,dist_eq_norm] at hx'
  refine ContinuousLinearMap.opNorm_le_bound _
   (z65 (by positivity) (z65 (p216 (by positivity) _) (z48 _))) fun v=>?_
  calc
   ‖L_y x' y v‖
   _=‖∑ i:Fin N,∑ a:Fin 3,((p218 i a v:ℝ):ℂ) *
      ((p260 t i a (x' - y):ℂ)*F y)‖:=by
    simp [L_y,sum_apply,ContinuousLinearMap.smulRight_apply,Complex.real_smul]
   _ ≤ ∑ i:Fin N,∑ a:Fin 3,|p218 i a v| * |p260 t i a (x' - y)| * ‖F y‖ :=
    (norm_sum_le _ _).trans (z19 fun i _ =>
     (norm_sum_le _ _).trans (z19 fun a _=>by
      rw [norm_mul,norm_mul,z14,z14,Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc]))
   _ ≤ ∑ _i:Fin N,∑ _a:Fin 3,‖v‖ *
      ((4*Real.exp (1 / 2))^(3*N) / Real.sqrt t*p265 (4*t) (x - y))*‖F y‖ :=
    z19 fun i _=>z19 fun a _=>by
     have hcv:|p218 i a v| ≤ ‖v‖ :=
      ((p218 i a).le_opNorm v).trans
       (by simpa using z35 (p84 i a) (z48 v))
     have hd:=p55 ht i a (x - y) (x' - x) hx'.le
     rw [show (x - y)+(x' - x)=x' - y by abel] at hd
     exact z35 (mul_le_mul hcv hd (z63 _) (z48 _)) (z48 _)
   _=bound y*‖v‖:=by simp [bound,C]; ring
 have hres:=hasFDerivAt_integral_of_dominated_of_fderiv_le
  (F:=fun x' y=>(p265 t (x' - y):ℂ)*F y) (F':=L_y)
  (Metric.ball_mem_nhds x (Real.sqrt_pos.mpr ht))
  (z11 fun x' =>
   (z13.comp
    ((p146 t).comp (z40.sub continuous_id))).aestronglyMeasurable.mul
    hF.aestronglyMeasurable)
  (p52 ht hF x) hL_meas hdom hbound_int hderiv
 have hsum_eq:(∫ y:Conf N,L_y x y) =
   ∑ i:Fin N,∑ a:Fin 3,(p218 i a).smulRight (p247 t i a F x):=by
  have hint_t (i:Fin N) (a:Fin 3) :=
   (ContinuousLinearMap.smulRightL ℝ (Conf N) ℂ (p218 i a)).integrable_comp
    (p45 ht i a hF x)
  calc
   ∫ y:Conf N,L_y x y
   _=∑ i:Fin N,∫ y:Conf N,∑ a:Fin 3,(p218 i a).smulRight ((p260 t i a (x - y):ℂ)*F y) :=
    integral_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>hint_t i a
   _=_:=z18 rfl fun i _ =>
    (integral_finsetSum _ fun a _=>hint_t i a).trans (z18 rfl fun a _ =>
     (ContinuousLinearMap.smulRightL ℝ (Conf N) ℂ (p218 i a)).integral_comp_comm
      (p45 ht i a hF x))
 exact hsum_eq ▸ hres
lemma p149 {N:ℕ} {t:ℝ} (ht:0 < t) {F:Conf N→ℂ} (hF:MemLp F 2) :
  ContDiff ℝ 1 (p254 t F):=by
 rw [contDiff_one_iff_fderiv]
 refine ⟨fun x=>(p104 ht hF x).differentiableAt,?_⟩
 rw [show fderiv ℝ (p254 t F)=fun x =>
   ∑ i:Fin N,∑ a:Fin 3,(p218 i a).smulRight (p247 t i a F x)
  from funext fun x=>(p104 ht hF x).fderiv]
 exact continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun a _ =>
  (ContinuousLinearMap.smulRightL ℝ (Conf N) ℂ (p218 i a)).continuous.comp
   (p103 ht i a hF)
lemma p69 {N:ℕ} {t:ℝ} (ht:0 < t) {f:Conf N→ℂ} (hf:MemLp f 2)
  (x:Conf N) (i:Fin N):ContDiff ℝ 1 (fun z:E3=>p254 t f (Function.update x i z)) :=
 (p149 ht hf).comp (contDiff_pi.mpr fun j=>by
  by_cases hj : j=i
  ·
   subst hj
   rw [show (fun w:E3=>Function.update x j w j)=id by funext w; exact Function.update_self j w x]
   exact contDiff_id
  · simpa only [Function.update_of_ne hj] using contDiff_const)
lemma p85 {N:ℕ} {t:ℝ} (ht:0 < t)
  {f:Conf N→ℂ} (hf:MemLp f 2) (x:Conf N) (i:Fin N) (a:Fin 3) (z:E3) :
  fderiv ℝ (fun w:E3=>p254 t f (Function.update x i w)) z (EuclideanSpace.single a 1) =
   p247 t i a f (Function.update x i z):=by
 have hcd:=p69 ht hf x i
 have hline:HasDerivAt (fun s:ℝ=>z+s • EuclideanSpace.single a (1:ℝ))
   (EuclideanSpace.single a (1:ℝ)) (0:ℝ) :=
  (((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single a (1:ℝ))).const_add z).congr_deriv
   (one_smul ℝ _)
 have h1:HasDerivAt (fun s:ℝ=>p254 t f (Function.update x i (z+s • EuclideanSpace.single a (1:ℝ))))
   (fderiv ℝ (fun w:E3=>p254 t f (Function.update x i w)) z (EuclideanSpace.single a (1:ℝ))) (0:ℝ):=by
  have hfd:=(hcd.differentiable z50 z).hasFDerivAt
  have hfd':HasFDerivAt (fun w:E3=>p254 t f (Function.update x i w))
    (fderiv ℝ (fun w:E3=>p254 t f (Function.update x i w)) z)
    (z+(0:ℝ) • EuclideanSpace.single a (1:ℝ)):=by simpa only [zero_smul,add_zero] using hfd
  exact hfd'.comp_hasDerivAt (0:ℝ) hline
 have h2:=p65 ht hf (Function.update x i z) i a
 have heq:(fun s:ℝ=>Function.update x i (z+s • EuclideanSpace.single a (1:ℝ))) =
   fun s=>Function.update x i z+s • dir i a:=by
  funext s; ext j
  by_cases hj : j=i
  · subst hj; simp [dir]
  · simp [dir,hj]
 have h1':HasDerivAt (fun s:ℝ=>p254 t f (Function.update x i z+s • dir i a))
   (fderiv ℝ (fun w:E3=>p254 t f (Function.update x i w)) z (EuclideanSpace.single a (1:ℝ))) (0:ℝ) :=
  (show (fun s:ℝ=>p254 t f (Function.update x i (z+s • EuclideanSpace.single a (1:ℝ)))) =
   fun s=>p254 t f (Function.update x i z+s • dir i a) from
    funext fun s=>congrArg (p254 t f) (congrFun heq s)) ▸ h1
 exact h1'.unique h2
lemma p137 {n:ℕ} (i:Fin (n+1)) (c:Conf (n+1) → E3)
  (hc_meas:Measurable c)
  (hc_indep:∀ (x:Conf (n+1)) (z:E3),c (Function.update x i z)=c x) :
  ∀ᵐ x:Conf (n+1),x i≠c x:=by
 let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>E3) i
 have hm:=(volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>E3) i).symm
 have hupd_e (z:E3) (w:Fin n → E3) (z':E3) :
   Function.update (e.symm (z,w)) i z'=e.symm (z',w):=by
  ext j
  by_cases hj : j=i
  · subst hj; simp [e]
  ·
   obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
   simp [e,Fin.succAbove_ne]
 have hc_e (z:E3) (w:Fin n → E3):c (e.symm (z,w))=c (e.symm (0,w)):=by
  rw [← hupd_e 0 w z,hc_indep]
 rw [ae_iff]
 have hset:MeasurableSet {x:Conf (n+1) | ¬ x i≠c x}:=by
  simpa [not_not] using measurableSet_eq_fun (measurable_pi_apply i) hc_meas
 rw [← lintegral_indicator_one hset]
 rw [← hm.lintegral_comp_emb e.symm.measurableEmbedding]
 have hcomp_m:Measurable (fun p:E3 × (Fin n → E3) =>
   ({x:Conf (n+1) | ¬ x i≠c x}).indicator (1:Conf (n+1) → ENNReal) (e.symm p)) :=
  (z39.indicator hset).comp e.symm.measurable
 rw [show (∫⁻ p:E3 × (Fin n → E3),
    ({x:Conf (n+1) | ¬ x i≠c x}).indicator (1:Conf (n+1) → ENNReal) (e.symm p)) =
   ∫⁻ w:Fin n → E3,∫⁻ z:E3,
    ({x:Conf (n+1) | ¬ x i≠c x}).indicator (1:Conf (n+1) → ENNReal) (e.symm (z,w))
   from lintegral_prod_symm _ hcomp_m.aemeasurable]
 refine (z47 (g:=fun _=>(0:ENNReal)) fun w=>?_).trans lintegral_zero
 have heq_s:(fun z:E3 =>
   ({x:Conf (n+1) | ¬ x i≠c x}).indicator (1:Conf (n+1) → ENNReal) (e.symm (z,w))) =
   ({c (e.symm (0,w))}:Set E3).indicator 1:=by
  funext z
  have h1:e.symm (z,w) i=z:=Fin.insertNth_apply_same (α:=fun _=>E3) i z w
  have h2:c (e.symm (z,w))=c (e.symm (0,w)):=hc_e z w
  by_cases hz : z=c (e.symm (0,w))
  ·
   subst hz
   have hmem:e.symm (c (e.symm (0,w)),w)∈{x:Conf (n+1) | ¬ x i≠c x}:=by
    change ¬ e.symm (c (e.symm (0,w)),w) i≠c (e.symm (c (e.symm (0,w)),w))
    rw [h1,h2]; exact not_not.mpr rfl
   rw [Set.indicator_of_mem hmem,Set.indicator_of_mem (Set.mem_singleton _)]; rfl
  ·
   have hnm:e.symm (z,w) ∉ {x:Conf (n+1) | ¬ x i≠c x}:=by
    change ¬¬ e.symm (z,w) i≠c (e.symm (z,w))
    rw [h1,h2]; exact not_not.mpr hz
   rw [Set.indicator_of_notMem hnm,Set.indicator_of_notMem (by simp [hz])]
 rw [heq_s,lintegral_indicator_one (measurableSet_singleton _),measure_singleton]
lemma p171 {N:ℕ} {f:Conf N→ℂ} {g:Fin 3 → Conf N→ℂ} {i:Fin N}
  (hf:MemLp f 2) (hg:∀ a,MemLp (g a) 2) (hw:∀ a,p214 f (g a) i a)
  (c:Conf N → E3) (hc_meas:Measurable c)
  (hc_indep:∀ (x:Conf N) (z:E3),c (Function.update x i z)=c x)
  {t:ℝ} (ht:0 < t) :
  ∫⁻ x:Conf N,‖p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2 ≤
   8*∑ a:Fin 3,∫⁻ x:Conf N,‖p254 t (g a) x‖ₑ^2:=by
 obtain ⟨M,hMnn,hM⟩:=p27
 have hN_pos:1 ≤ N:=by have:=i.isLt; omega
 obtain ⟨n,rfl⟩:∃ n,N=n+1:=⟨N - 1,by omega⟩
 let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>E3) i
 have hm:=(volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>E3) i).symm
 have hupd_e (z:E3) (w:Fin n → E3) (z':E3) :
   Function.update (e.symm (z,w)) i z'=e.symm (z',w):=by
  ext j
  by_cases hj : j=i
  · subst hj; simp [e]
  ·
   obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
   simp [e,Fin.succAbove_ne]
 have hc_e (z:E3) (w:Fin n → E3):c (e.symm (z,w))=c (e.symm (0,w)):=by
  rw [← hupd_e 0 w z,hc_indep]
 have hm_moll (h:Conf (n+1)→ℂ) (hh:MemLp h 2) :
   Measurable (fun x:Conf (n+1)=>‖p254 t h x‖ₑ^2) :=
  ((p119 ht hh).measurable.enorm).pow_const 2
 have hR_bound (R:ℝ) (hR:0 < R) :
   ∫⁻ x:Conf (n+1),‖(p246 R (x i - c x):ℂ)*p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2 ≤
    8*(∑ a:Fin 3,∫⁻ x:Conf (n+1),‖p254 t (g a) x‖ₑ^2) +
     ENNReal.ofReal (24*M^2 / R^2)*∫⁻ x:Conf (n+1),‖p254 t f x‖ₑ^2:=by
  have hpoint (w:Fin n → E3) :
    ∫⁻ z:E3,‖(p246 R (z - c (e.symm (0,w))):ℂ)*p254 t f (e.symm (z,w))‖ₑ^2 /
      ‖z - c (e.symm (0,w))‖ₑ^2 ≤
     8*(∑ a:Fin 3,∫⁻ z:E3,‖p254 t (g a) (e.symm (z,w))‖ₑ^2) +
      ENNReal.ofReal (24*M^2 / R^2)*∫⁻ z:E3,‖p254 t f (e.symm (z,w))‖ₑ^2:=by
   let cw:E3:=c (e.symm (0,w))
   let u:E3→ℂ:=fun z=>p254 t f (e.symm (z,w))
   let φ : E3→ℂ:=fun z=>(p246 R (z - cw):ℂ)*u z
   have hu_eq:u=fun z=>p254 t f (Function.update (e.symm (0,w)) i z):=by
    funext z; dsimp [u]; rw [hupd_e]
   have hu_cd:ContDiff ℝ 1 u:=by
    rw [hu_eq]; exact p69 ht hf (e.symm (0,w)) i
   have hu_fd (z:E3) (a:Fin 3) :
     fderiv ℝ u z (EuclideanSpace.single a 1)=p254 t (g a) (e.symm (z,w)):=by
    rw [hu_eq,p85 ht hf (e.symm (0,w)) i a z,hupd_e,
      p46 ht hf (hg a) (hw a)]
   have hχ_cd:ContDiff ℝ 1 (fun z:E3=>(p246 R (z - cw):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((p132 R).comp (contDiff_id.sub contDiff_const))
   have hφ_cd:ContDiff ℝ 1 φ:=hχ_cd.mul hu_cd
   have hφ_cs:HasCompactSupport φ:=by
    have hsc:HasCompactSupport (fun z:E3=>p246 R (z - cw)) :=
     (p26 hR).comp_homeomorph (Homeomorph.subRight cw)
    exact z12 hsc.isCompact fun z hz =>
     subset_tsupport _ fun hc0=>hz (by dsimp [φ]; rw [hc0]; simp)
   have hφ_fd (z:E3) (a:Fin 3) :
     fderiv ℝ φ z (EuclideanSpace.single a 1) =
      (fderiv ℝ (p246 R) (z - cw) (EuclideanSpace.single a 1):ℂ)*u z +
       (p246 R (z - cw):ℂ)*p254 t (g a) (e.symm (z,w)):=by
    have hline:HasDerivAt (fun s:ℝ=>z+s • EuclideanSpace.single a (1:ℝ))
      (EuclideanSpace.single a (1:ℝ)) (0:ℝ) :=
     (((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single a (1:ℝ))).const_add z).congr_deriv
      (one_smul ℝ _)
    have hd_φ : HasDerivAt (fun s:ℝ=>φ (z+s • EuclideanSpace.single a (1:ℝ)))
      (fderiv ℝ φ z (EuclideanSpace.single a (1:ℝ))) (0:ℝ):=by
     have hfd:HasFDerivAt φ (fderiv ℝ φ z) (z+(0:ℝ) • EuclideanSpace.single a (1:ℝ)):=by
      simpa only [zero_smul,add_zero] using (hφ_cd.differentiable z50 z).hasFDerivAt
     exact hfd.comp_hasDerivAt (0:ℝ) hline
    have hd_χ : HasDerivAt (fun s:ℝ=>(p246 R (z+s • EuclideanSpace.single a (1:ℝ) - cw):ℂ))
      (fderiv ℝ (p246 R) (z - cw) (EuclideanSpace.single a (1:ℝ)):ℂ) (0:ℝ):=by
     have hreal:HasDerivAt (fun s:ℝ=>p246 R ((z - cw)+s • EuclideanSpace.single a (1:ℝ)))
       (fderiv ℝ (p246 R) (z - cw) (EuclideanSpace.single a (1:ℝ))) (0:ℝ) :=
      p64 ((p132 R).differentiable z50 (z - cw)) _
     have hheq:(fun s:ℝ=>p246 R (z+s • EuclideanSpace.single a (1:ℝ) - cw)) =
       fun s=>p246 R ((z - cw)+s • EuclideanSpace.single a (1:ℝ)):=by
      funext s; congr 1; abel
     exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hheq ▸ hreal)
    have hd_u:HasDerivAt (fun s:ℝ=>u (z+s • EuclideanSpace.single a (1:ℝ)))
      (p254 t (g a) (e.symm (z,w))) (0:ℝ):=by
     have hfd:HasFDerivAt u (fderiv ℝ u z) (z+(0:ℝ) • EuclideanSpace.single a (1:ℝ)):=by
      simpa only [zero_smul,add_zero] using (hu_cd.differentiable z50 z).hasFDerivAt
     rw [← hu_fd z a]
     exact hfd.comp_hasDerivAt (0:ℝ) hline
    have hprod:HasDerivAt (fun s:ℝ=>φ (z+s • EuclideanSpace.single a (1:ℝ)))
      ((fderiv ℝ (p246 R) (z - cw) (EuclideanSpace.single a (1:ℝ)):ℂ)*u z +
       (p246 R (z - cw):ℂ)*p254 t (g a) (e.symm (z,w))) (0:ℝ) :=
     (hd_χ.mul hd_u).congr_deriv (by simp [mul_comm])
    exact hd_φ.unique hprod
   have hh:=p188 hφ_cd hφ_cs cw
   have hre_cd:ContDiff ℝ 1 (fun z:E3=>(φ z).re):=Complex.reCLM.contDiff.comp hφ_cd
   have him_cd:ContDiff ℝ 1 (fun z:E3=>(φ z).im):=Complex.imCLM.contDiff.comp hφ_cd
   have hre_cs:HasCompactSupport (fun z:E3=>(φ z).re) :=
    z12 hφ_cs.isCompact fun z hz =>
     subset_tsupport _ (fun h=>hz (by simp [h]))
   have him_cs:HasCompactSupport (fun z:E3=>(φ z).im) :=
    z12 hφ_cs.isCompact fun z hz =>
     subset_tsupport _ (fun h=>hz (by simp [h]))
   have hφ_int:Integrable (fun z:E3=>‖φ z‖^2 / ‖z - cw‖^2) :=
    ((p100 hre_cd hre_cs cw).1.add (p100 him_cd him_cs cw).1).congr
     (z11 fun z=>by
      change (φ z).re^2 / ‖z - cw‖^2+(φ z).im^2 / ‖z - cw‖^2 =
       ‖φ z‖^2 / ‖z - cw‖^2
      rw [← add_div,show (φ z).re^2+(φ z).im^2=‖φ z‖^2 by
       rw [Complex.sq_norm,Complex.normSq_apply]; ring])
   have hlin_ae:∫⁻ z:E3,‖φ z‖ₑ^2 / ‖z - cw‖ₑ^2 =
     ENNReal.ofReal (∫ z:E3,‖φ z‖^2 / ‖z - cw‖^2):=by
    rw [z37 hφ_int
     (z11 fun z=>z66 (z49 _) (z49 _))]
    refine lintegral_congr_ae ?_
    have hne:∀ᵐ z:E3,z≠cw:=by simp [ae_iff,measure_singleton]
    filter_upwards [hne] with z hz
    rw [ENNReal.ofReal_div_of_pos (pow_pos (norm_sub_pos_iff.mpr hz) 2),
      z32 (z48 _),z32 (z48 _),
      ofReal_norm,ofReal_norm]
   have hD_le (a:Fin 3) :
     ENNReal.ofReal (∫ z:E3,‖fderiv ℝ φ z (EuclideanSpace.single a 1)‖^2) ≤
      2*(∫⁻ z:E3,‖p254 t (g a) (e.symm (z,w))‖ₑ^2) +
       ENNReal.ofReal (2*M^2 / R^2)*∫⁻ z:E3,‖u z‖ₑ^2:=by
    have hpw (z:E3) :
      ‖fderiv ℝ φ z (EuclideanSpace.single a 1)‖ₑ^2 ≤
       2*‖p254 t (g a) (e.symm (z,w))‖ₑ^2 +
        ENNReal.ofReal (2*M^2 / R^2)*‖u z‖ₑ^2:=by
     rw [hφ_fd z a]
     have htri:‖(fderiv ℝ (p246 R) (z - cw) (EuclideanSpace.single a 1):ℂ)*u z +
       (p246 R (z - cw):ℂ)*p254 t (g a) (e.symm (z,w))‖ₑ ≤
       ‖p254 t (g a) (e.symm (z,w))‖ₑ +
        ENNReal.ofReal (M / R)*‖u z‖ₑ:=by
      calc
       _ ≤ ‖(fderiv ℝ (p246 R) (z - cw) (EuclideanSpace.single a 1):ℂ)*u z‖ₑ +
          ‖(p246 R (z - cw):ℂ)*p254 t (g a) (e.symm (z,w))‖ₑ:=enorm_add_le _ _
       _=‖(p246 R (z - cw):ℂ)*p254 t (g a) (e.symm (z,w))‖ₑ +
          ‖(fderiv ℝ (p246 R) (z - cw) (EuclideanSpace.single a 1):ℂ)*u z‖ₑ:=add_comm _ _
       _ ≤ ‖p254 t (g a) (e.symm (z,w))‖ₑ+ENNReal.ofReal (M / R)*‖u z‖ₑ:=by
        rw [enorm_mul,enorm_mul,← ofReal_norm,← ofReal_norm,
          ← ofReal_norm (Complex.ofReal _),
          z14,z14,
          z16 (p166 _ _),Real.norm_eq_abs]
        refine add_le_add ?_ ?_
        ·
         exact (z35
          (ENNReal.ofReal_le_one.mpr (p167 _ _)) (z64 (a:=_))).trans_eq (one_mul _)
        · exact z35 (z28 (hM R hR _ _)) (z64 (a:=_))
     have hsq_M:(ENNReal.ofReal (M / R))^2=ENNReal.ofReal (M^2 / R^2):=by
      rw [← z32 (z66 hMnn hR.le) 2,div_pow]
     calc
      _ ≤ (‖p254 t (g a) (e.symm (z,w))‖ₑ+ENNReal.ofReal (M / R)*‖u z‖ₑ)^2 :=
        pow_le_pow_left' htri 2
      _ ≤ 2*(‖p254 t (g a) (e.symm (z,w))‖ₑ^2 +
         (ENNReal.ofReal (M / R)*‖u z‖ₑ)^2):=p116 _ _
      _=2*‖p254 t (g a) (e.symm (z,w))‖ₑ^2 +
         ENNReal.ofReal (2*M^2 / R^2)*‖u z‖ₑ^2:=by
       rw [mul_pow,hsq_M,mul_add,← mul_assoc,
         show (2:ENNReal)*ENNReal.ofReal (M^2 / R^2) =
          ENNReal.ofReal (2*M^2 / R^2) by
          rw [show (2:ENNReal)=ENNReal.ofReal 2 by norm_num,
            ← z25 (by norm_num)]; congr 1; ring]
    have hslice_m:Measurable (fun z:E3=>‖p254 t (g a) (e.symm (z,w))‖ₑ^2) :=
     ((p119 ht (hg a)).measurable.comp
      (e.symm.measurable.comp (measurable_id.prodMk z39))).enorm.pow_const 2
    calc
     ENNReal.ofReal (∫ z:E3,‖fderiv ℝ φ z (EuclideanSpace.single a 1)‖^2)
     _ ≤ ∫⁻ z:E3,‖fderiv ℝ φ z (EuclideanSpace.single a 1)‖ₑ^2:=by
      rw [show (fun z:E3=>‖fderiv ℝ φ z (EuclideanSpace.single a 1)‖ₑ^2) =
        fun z=>ENNReal.ofReal (‖fderiv ℝ φ z (EuclideanSpace.single a 1)‖^2) by
        funext z; rw [z32 (z48 _),ofReal_norm]]
      exact (z37
       (by
        have hcd_p:Continuous (fun z:E3=>‖fderiv ℝ φ z (EuclideanSpace.single a 1)‖^2) :=
         (((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single a (1:ℝ))).continuous.comp
          (hφ_cd.continuous_fderiv z50)).norm).pow 2
        exact hcd_p.integrable_of_hasCompactSupport
         (z12 (hφ_cs.fderiv ℝ).isCompact
          fun z hz=>subset_tsupport _ (fun h=>hz (by simp [h]))))
       (z11 fun _=>z49 _)).le
     _ ≤ ∫⁻ z:E3,(2*‖p254 t (g a) (e.symm (z,w))‖ₑ^2 +
        ENNReal.ofReal (2*M^2 / R^2)*‖u z‖ₑ^2):=lintegral_mono hpw
     _=2*(∫⁻ z:E3,‖p254 t (g a) (e.symm (z,w))‖ₑ^2) +
        ENNReal.ofReal (2*M^2 / R^2)*∫⁻ z:E3,‖u z‖ₑ^2:=by
      rw [lintegral_add_left (hslice_m.const_mul 2),
        z41 (2:ENNReal) _ (by norm_num),
        z41 _ _ z26]
   calc
    ∫⁻ z:E3,‖φ z‖ₑ^2 / ‖z - cw‖ₑ^2
    _=ENNReal.ofReal (∫ z:E3,‖φ z‖^2 / ‖z - cw‖^2):=hlin_ae
    _ ≤ ENNReal.ofReal (4*∑ a:Fin 3,∫ z:E3,‖fderiv ℝ φ z (EuclideanSpace.single a 1)‖^2) :=
     z28 hh
    _=4*∑ a:Fin 3,ENNReal.ofReal (∫ z:E3,‖fderiv ℝ φ z (EuclideanSpace.single a 1)‖^2):=by
     rw [z25 (by norm_num),show ENNReal.ofReal 4=4 by norm_num,
       ENNReal.ofReal_sum_of_nonneg fun _ _=>integral_nonneg fun _=>z49 _]
    _ ≤ 4*∑ a:Fin 3,(2*(∫⁻ z:E3,‖p254 t (g a) (e.symm (z,w))‖ₑ^2) +
       ENNReal.ofReal (2*M^2 / R^2)*∫⁻ z:E3,‖u z‖ₑ^2):=by
     gcongr with a _; exact hD_le a
    _=8*(∑ a:Fin 3,∫⁻ z:E3,‖p254 t (g a) (e.symm (z,w))‖ₑ^2) +
       ENNReal.ofReal (24*M^2 / R^2)*∫⁻ z:E3,‖u z‖ₑ^2:=by
     rw [Finset.sum_add_distrib,← z24,z60,Finset.card_fin,
       nsmul_eq_mul,mul_add,← mul_assoc,← mul_assoc,
       show (4:ENNReal)*2=8 by norm_num]
     congr 1
     rw [← mul_assoc]
     rw [show (4:ENNReal)*(3:ℕ)*ENNReal.ofReal (2*M^2 / R^2) =
        ENNReal.ofReal (24*M^2 / R^2) by
        rw [z58,
          show (4:ENNReal)=ENNReal.ofReal 4 by norm_num,
          show (3:ENNReal)=ENNReal.ofReal 3 by norm_num,
          ← z25 (by norm_num),
          ← z25 (by norm_num)]
        congr 1; ring]
  have hlhs_eq:∫⁻ x:Conf (n+1),
    ‖(p246 R (x i - c x):ℂ)*p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2 =
    ∫⁻ w:Fin n → E3,∫⁻ z:E3,
     ‖(p246 R (z - c (e.symm (0,w))):ℂ)*p254 t f (e.symm (z,w))‖ₑ^2 /
      ‖z - c (e.symm (0,w))‖ₑ^2:=by
   rw [← hm.lintegral_comp_emb e.symm.measurableEmbedding]
   have hcomp_eq (p:E3 × (Fin n → E3)) :
     ‖(p246 R (e.symm p i - c (e.symm p)):ℂ)*p254 t f (e.symm p)‖ₑ^2 /
      ‖e.symm p i - c (e.symm p)‖ₑ^2 =
     ‖(p246 R (p.1 - c (e.symm (0,p.2))):ℂ)*p254 t f (e.symm p)‖ₑ^2 /
      ‖p.1 - c (e.symm (0,p.2))‖ₑ^2:=by
    have h1:e.symm p i=p.1 :=
     Fin.insertNth_apply_same (α:=fun _=>E3) i p.1 p.2
    have h2:c (e.symm p)=c (e.symm (0,p.2)):=hc_e p.1 p.2
    rw [h1,h2]
   rw [z47 hcomp_eq]
   have hmeas_l:Measurable (fun p:E3 × (Fin n → E3) =>
     ‖(p246 R (p.1 - c (e.symm (0,p.2))):ℂ)*p254 t f (e.symm p)‖ₑ^2 /
      ‖p.1 - c (e.symm (0,p.2))‖ₑ^2):=by
    have hdiff:Measurable (fun p:E3 × (Fin n → E3)=>p.1 - c (e.symm (0,p.2))) :=
     z42.sub (hc_meas.comp (e.symm.measurable.comp (z39.prodMk z43)))
    have hnum:Measurable (fun p:E3 × (Fin n → E3) =>
      ‖(p246 R (p.1 - c (e.symm (0,p.2))):ℂ)*p254 t f (e.symm p)‖ₑ^2) :=
     ((z13.measurable.comp ((p132 R).continuous.measurable.comp hdiff)).mul
      ((p119 ht hf).measurable.comp e.symm.measurable)).enorm.pow_const 2
    exact hnum.div (hdiff.enorm.pow_const 2)
   exact lintegral_prod_symm _ hmeas_l.aemeasurable
  have hterm_eq (h:Conf (n+1)→ℂ) (hh:MemLp h 2) :
    ∫⁻ w:Fin n → E3,∫⁻ z:E3,‖p254 t h (e.symm (z,w))‖ₑ^2 =
     ∫⁻ x:Conf (n+1),‖p254 t h x‖ₑ^2:=by
   rw [← hm.lintegral_comp_emb e.symm.measurableEmbedding]
   exact (lintegral_prod_symm _ ((hm_moll h hh).comp e.symm.measurable).aemeasurable).symm
  rw [hlhs_eq]
  calc
   ∫⁻ w:Fin n → E3,∫⁻ z:E3,
     ‖(p246 R (z - c (e.symm (0,w))):ℂ)*p254 t f (e.symm (z,w))‖ₑ^2 /
      ‖z - c (e.symm (0,w))‖ₑ^2
   _ ≤ ∫⁻ w:Fin n → E3,
      (8*(∑ a:Fin 3,∫⁻ z:E3,‖p254 t (g a) (e.symm (z,w))‖ₑ^2) +
       ENNReal.ofReal (24*M^2 / R^2)*∫⁻ z:E3,‖p254 t f (e.symm (z,w))‖ₑ^2) :=
    lintegral_mono hpoint
   _=8*(∑ a:Fin 3,∫⁻ x:Conf (n+1),‖p254 t (g a) x‖ₑ^2) +
      ENNReal.ofReal (24*M^2 / R^2)*∫⁻ x:Conf (n+1),‖p254 t f x‖ₑ^2:=by
    have hm_ga (a:Fin 3):Measurable (fun w:Fin n → E3 =>
      ∫⁻ z:E3,‖p254 t (g a) (e.symm (z,w))‖ₑ^2) :=
     ((hm_moll (g a) (hg a)).comp e.symm.measurable).lintegral_prod_left'
    have hm_f:Measurable (fun w:Fin n → E3 =>
      ∫⁻ z:E3,‖p254 t f (e.symm (z,w))‖ₑ^2) :=
     ((hm_moll f hf).comp e.symm.measurable).lintegral_prod_left'
    rw [lintegral_add_left ((z23 Finset.univ fun a _=>hm_ga a).const_mul 8),
      z41 (8:ENNReal) _ (by norm_num),
      lintegral_finsetSum Finset.univ fun a _=>hm_ga a,
      z41 _ _ z26,hterm_eq f hf]
    simp_rw [hterm_eq _ (hg _)]
 have hR_lim:∀ᵐ x:Conf (n+1),
   ‖p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2 ≤
    liminf (fun k:ℕ =>
     ‖(p246 ((k:ℝ)+1) (x i - c x):ℂ)*p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2) atTop:=by
  refine z11 fun x=>?_
  have hev:∀ᶠ k:ℕ in atTop,
    ‖(p246 ((k:ℝ)+1) (x i - c x):ℂ)*p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2 =
     ‖p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2:=by
   obtain ⟨K,hK⟩:=exists_nat_gt ‖x i - c x‖
   filter_upwards [Filter.eventually_ge_atTop K] with k hk
   have hkk:(K:ℝ) ≤ (k:ℝ):=by exact_mod_cast hk
   rw [p168 (by positivity) (by linarith)]; simp
  exact (z44.congr' (hev.mono fun _ h=>h.symm)).liminf_eq.symm.le
 have hR_meas (k:ℕ):Measurable (fun x:Conf (n+1) =>
   ‖(p246 ((k:ℝ)+1) (x i - c x):ℂ)*p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2):=by
  have hdiff:Measurable (fun x:Conf (n+1)=>x i - c x) :=
   (measurable_pi_apply i).sub hc_meas
  exact (((z13.measurable.comp
   ((p132 _).continuous.measurable.comp hdiff)).mul
   (p119 ht hf).measurable).enorm.pow_const 2).div (hdiff.enorm.pow_const 2)
 have hf_L2_lt:∫⁻ x:Conf (n+1),‖p254 t f x‖ₑ^2 < ⊤:=by
  have h:=hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
  simp only [ENNReal.toReal_ofNat,one_div] at h
  have hp:=z27 (by norm_num:(0:ℝ) ≤ 2) h.ne
  rw [← z31] at hp
  exact (p51 ht hf.aestronglyMeasurable.aemeasurable).trans_lt (by simpa using hp)
 have htail_lim:Tendsto (fun k:ℕ =>
   8*(∑ a:Fin 3,∫⁻ x:Conf (n+1),‖p254 t (g a) x‖ₑ^2) +
    ENNReal.ofReal (24*M^2 / ((k:ℝ)+1)^2)*∫⁻ x:Conf (n+1),‖p254 t f x‖ₑ^2)
   atTop (𝓝 (8*∑ a:Fin 3,∫⁻ x:Conf (n+1),‖p254 t (g a) x‖ₑ^2)):=by
  have h0:Tendsto (fun k:ℕ=>ENNReal.ofReal (24*M^2 / ((k:ℝ)+1)^2)) atTop (𝓝 0):=by
   have h1:Tendsto (fun k:ℕ=>24*M^2*(1 / ((k:ℝ)+1))^2) atTop (𝓝 0):=by
    simpa using (z44 (x:=24*M^2)).mul
     ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2)
   exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1).congr
    (fun k=>by
     dsimp only [Function.comp_apply]
     congr 1; simp [div_eq_mul_inv]) |>.trans_eq (by simp)
  have hmul:Tendsto (fun k:ℕ =>
    ENNReal.ofReal (24*M^2 / ((k:ℝ)+1)^2)*∫⁻ x:Conf (n+1),‖p254 t f x‖ₑ^2)
    atTop (𝓝 0):=by
   simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hf_L2_lt.ne)
  simpa using z44.add hmul
 calc
  ∫⁻ x:Conf (n+1),‖p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2
  _ ≤ ∫⁻ x:Conf (n+1),liminf (fun k:ℕ =>
     ‖(p246 ((k:ℝ)+1) (x i - c x):ℂ)*p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2) atTop :=
   lintegral_mono_ae hR_lim
  _ ≤ liminf (fun k:ℕ=>∫⁻ x:Conf (n+1),
     ‖(p246 ((k:ℝ)+1) (x i - c x):ℂ)*p254 t f x‖ₑ^2 / ‖x i - c x‖ₑ^2) atTop :=
   lintegral_liminf_le hR_meas
  _ ≤ liminf (fun k:ℕ =>
     8*(∑ a:Fin 3,∫⁻ x:Conf (n+1),‖p254 t (g a) x‖ₑ^2) +
      ENNReal.ofReal (24*M^2 / ((k:ℝ)+1)^2)*∫⁻ x:Conf (n+1),‖p254 t f x‖ₑ^2) atTop :=
   liminf_le_liminf (z11 fun k=>hR_bound _ (by positivity))
  _=8*∑ a:Fin 3,∫⁻ x:Conf (n+1),‖p254 t (g a) x‖ₑ^2:=htail_lim.liminf_eq
lemma p172 {N:ℕ} {f:Conf N→ℂ} {g:Fin 3 → Conf N→ℂ} {i:Fin N}
 (hf:MemLp f 2) (hg:∀ a,MemLp (g a) 2) (hw:∀ a,p214 f (g a) i a)
  (c:Conf N → E3) (hc_meas:Measurable c)
  (hc_indep:∀ (x:Conf N) (z:E3),c (Function.update x i z)=c x) :
  ∫⁻ x:Conf N,‖f x‖ₑ^2 / ‖x i - c x‖ₑ^2 ≤
   8*∑ a:Fin 3,∫⁻ x:Conf N,‖g a x‖ₑ^2:=by
 have hN_pos:1 ≤ N:=by have:=i.isLt; omega
 obtain ⟨n,rfl⟩:∃ n,N=n+1:=⟨N - 1,by omega⟩
 have hL2:=p118 hf
 have hmeas_seq:TendstoInMeasure volume
   (fun k:ℕ=>p254 (1 / ((k:ℝ)+1)) f) atTop f:=by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hε2:ENNReal.ofReal (ε^2)≠0:=by positivity
  rw [ENNReal.tendsto_atTop_zero] at hL2
  obtain ⟨K,hK⟩:=hL2 (ENNReal.ofReal (ε^2)*δ) (ENNReal.mul_pos hε2 hδ.ne')
  refine ⟨K,fun k hk=>?_⟩
  have hsub:{x:Conf (n+1) | ε ≤ ‖p254 (1 / ((k:ℝ)+1)) f x - f x‖} ⊆
    {x:Conf (n+1) | ENNReal.ofReal (ε^2) ≤ ‖p254 (1 / ((k:ℝ)+1)) f x - f x‖ₑ^2}:=by
   intro x hx
   change ENNReal.ofReal (ε^2) ≤ ‖p254 (1 / ((k:ℝ)+1)) f x - f x‖ₑ^2
   rw [← ofReal_norm,← z32 (z48 _)]
   exact z28 (pow_le_pow_left₀ hε.le hx 2)
  have hmarkov:=mul_meas_ge_le_lintegral₀
   (((p119 (by positivity:(0:ℝ) < 1 / ((k:ℝ)+1)) hf).aestronglyMeasurable.sub
    hf.aestronglyMeasurable).aemeasurable.enorm.pow_const 2) (ENNReal.ofReal (ε^2))
  have hle:ENNReal.ofReal (ε^2)*volume {x | ε ≤ ‖p254 (1 / ((k:ℝ)+1)) f x - f x‖} ≤
    ENNReal.ofReal (ε^2)*δ :=
   (z34 (measure_mono hsub) (z64 (a:=_))).trans (hmarkov.trans (hK k hk))
  exact (ENNReal.mul_le_mul_iff_right hε2 z26).mp hle
 obtain ⟨ns,hns_mono,hns_ae⟩:=hmeas_seq.exists_seq_tendsto_ae
 have hne_ae:∀ᵐ x:Conf (n+1),x i≠c x:=p137 i c hc_meas hc_indep
 calc
  ∫⁻ x:Conf (n+1),‖f x‖ₑ^2 / ‖x i - c x‖ₑ^2
  _ ≤ ∫⁻ x:Conf (n+1),liminf (fun j:ℕ =>
     ‖p254 (1 / ((ns j:ℝ)+1)) f x‖ₑ^2 / ‖x i - c x‖ₑ^2) atTop:=by
   refine lintegral_mono_ae ?_
   filter_upwards [hns_ae,hne_ae] with x hx _hne
   have hreal:Tendsto (fun j:ℕ=>‖p254 (1 / ((ns j:ℝ)+1)) f x‖^2)
     atTop (𝓝 (‖f x‖^2)) :=
    ((continuous_norm.tendsto (f x)).comp hx).pow 2
   have hof:Tendsto (fun j:ℕ=>ENNReal.ofReal (‖p254 (1 / ((ns j:ℝ)+1)) f x‖^2))
     atTop (𝓝 (ENNReal.ofReal (‖f x‖^2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
   have ht_num:Tendsto (fun j:ℕ=>‖p254 (1 / ((ns j:ℝ)+1)) f x‖ₑ^2)
     atTop (𝓝 (‖f x‖ₑ^2)) :=
    (hof.congr fun j=>by
     rw [z32 (z48 _),ofReal_norm]).trans_eq
     (by rw [z32 (z48 _),ofReal_norm])
   have hden_ne:‖x i - c x‖ₑ^2≠0 :=
    pow_ne_zero 2 (enorm_ne_zero.mpr (sub_ne_zero.mpr _hne))
   have ht_div:Tendsto (fun j:ℕ=>‖p254 (1 / ((ns j:ℝ)+1)) f x‖ₑ^2 / ‖x i - c x‖ₑ^2)
     atTop (𝓝 (‖f x‖ₑ^2 / ‖x i - c x‖ₑ^2)):=by
    simp_rw [div_eq_mul_inv]
    exact ENNReal.Tendsto.mul_const ht_num (Or.inr (ENNReal.inv_ne_top.mpr hden_ne))
   exact ht_div.liminf_eq.symm.le
  _ ≤ liminf (fun j:ℕ=>∫⁻ x:Conf (n+1),
     ‖p254 (1 / ((ns j:ℝ)+1)) f x‖ₑ^2 / ‖x i - c x‖ₑ^2) atTop :=
   lintegral_liminf_le fun j =>
    (((p119 (by positivity:(0:ℝ) < 1 / ((ns j:ℝ)+1)) hf).measurable.enorm).pow_const 2).div
     (((measurable_pi_apply i).sub hc_meas).enorm.pow_const 2)
  _ ≤ 8*∑ a:Fin 3,∫⁻ x:Conf (n+1),‖g a x‖ₑ^2:=by
   refine liminf_le_of_frequently_le' (z11 fun j=>?_).frequently
   refine (p171 hf hg hw c hc_meas hc_indep (by positivity:(0:ℝ) < 1 / ((ns j:ℝ)+1))).trans ?_
   refine z34 (z19 fun a _=>?_) (z64 (a:=_))
   exact p51 (by positivity:(0:ℝ) < 1 / ((ns j:ℝ)+1))
    (hg a).aestronglyMeasurable.aemeasurable
lemma p224 {N:ℕ} {f:Conf N→ℂ} {g:Fin 3 → Conf N→ℂ} {i:Fin N}
  (hf:MemLp f 2) (hg:∀ a,MemLp (g a) 2) (hw:∀ a,p214 f (g a) i a) (c:E3) :
  ∫⁻ x:Conf N,‖f x‖ₑ^2 / ‖x i - c‖ₑ^2 ≤
   8*∑ a:Fin 3,∫⁻ x:Conf N,‖g a x‖ₑ^2 :=
 p172 hf hg hw (fun _=>c) z39 (fun _ _=>rfl)
lemma p150 {N:ℕ} {f:Conf N→ℂ} {g:Fin 3 → Conf N→ℂ} {i j:Fin N}
  (hij:i≠j) (hf:MemLp f 2) (hg:∀ a,MemLp (g a) 2) (hw:∀ a,p214 f (g a) i a) :
  ∫⁻ x:Conf N,‖f x‖ₑ^2 / ‖x i - x j‖ₑ^2 ≤
   8*∑ a:Fin 3,∫⁻ x:Conf N,‖g a x‖ₑ^2 :=
 p172 hf hg hw (fun x=>x j) (measurable_pi_apply j)
  (fun x z=>Function.update_of_ne hij.symm z x)
lemma p14 {N:ℕ} (σ : Equiv.Perm (Fin N)) :
  MeasurePreserving (fun x:Conf N=>x ∘ σ) volume volume:=by
 have h:=MeasureTheory.volume_measurePreserving_piCongrLeft (fun _:Fin N=>E3) σ.symm
 have heq:⇑(MeasurableEquiv.piCongrLeft (fun _:Fin N=>E3) σ.symm)=fun x:Conf N=>x ∘ σ:=by
  funext x i
  simp [MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft']
 rwa [heq] at h
lemma p120 {N:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (σ : Equiv.Perm (Fin N)) (f:Conf N → E) :
  ∫ x:Conf N,f (x ∘ σ)=∫ x:Conf N,f x:=by
 have h:=MeasureTheory.volume_measurePreserving_piCongrLeft (fun _:Fin N=>E3) σ.symm
 have heq:⇑(MeasurableEquiv.piCongrLeft (fun _:Fin N=>E3) σ.symm)=fun x:Conf N=>x ∘ σ:=by
  funext x i
  simp [MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft']
 have:=h.integral_comp' (g:=f)
 simpa only [heq] using this
def p86 {N:ℕ} (σ : Equiv.Perm (Fin N)):Conf N ≃ₜ Conf N where
 toFun x:=x ∘ σ
 invFun x:=x ∘ σ.symm
 left_inv x:=by funext i; simp
 right_inv x:=by funext i; simp
 continuous_toFun:=continuous_pi fun i=>continuous_apply (σ i)
 continuous_invFun:=continuous_pi fun i=>continuous_apply (σ.symm i)
noncomputable def p207 {N:ℕ} (σ : Equiv.Perm (Fin N)):Conf N →L[ℝ] Conf N :=
 LinearMap.toContinuousLinearMap
  {toFun:=fun x=>x ∘ σ
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl }
lemma p208 {N:ℕ} (σ : Equiv.Perm (Fin N)) (i:Fin N) (a:Fin 3) :
  (dir i a) ∘ σ=dir (σ.symm i) a:=by
 funext j
 by_cases hj : j=σ.symm i
 · subst hj; simp [dir]
 ·
  have hj':σ j≠i:=fun h=>hj (by simpa using congrArg σ.symm h)
  simp [dir,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj']
lemma p151 {N:ℕ} {φ : Conf N→ℝ} (hφ : ContDiff ℝ 1 φ)
  (σ : Equiv.Perm (Fin N)) (x:Conf N) (i:Fin N) (a:Fin 3) :
  fderiv ℝ (fun y:Conf N=>φ (y ∘ σ)) x (dir i a) =
   fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):=by
 have hd_φ : HasFDerivAt φ (fderiv ℝ φ (x ∘ σ)) (p207 σ x) :=
  (hφ.differentiable z50 (x ∘ σ)).hasFDerivAt
 have hd:=hd_φ.comp x (p207 σ).hasFDerivAt
 have hfeq:fderiv ℝ (fun y:Conf N=>φ (y ∘ σ)) x =
   (fderiv ℝ φ (x ∘ σ)).comp (p207 σ):=hd.fderiv
 rw [hfeq]
 change fderiv ℝ φ (x ∘ σ) ((dir i a) ∘ σ)=_
 rw [p208]
lemma p192 {N:ℕ} {f:Conf N→ℂ} {g:Fin 3 → Conf N→ℂ} {i:Fin N}
  (hf:MemLp f 2) (hg:∀ a,MemLp (g a) 2) (hw:∀ a,p214 f (g a) i a) (c:E3) :
  MemLp (fun x:Conf N=>((1 / dist (x i) c:ℝ):ℂ)*f x) 2:=by
 have hm_f:=hf.aestronglyMeasurable
 have hm_d:Measurable (fun x:Conf N=>((1 / dist (x i) c:ℝ):ℂ)) :=
  z13.measurable.comp
   (z39.div ((measurable_pi_apply i).dist z39))
 have hm:AEStronglyMeasurable (fun x:Conf N=>((1 / dist (x i) c:ℝ):ℂ)*f x) volume :=
  hm_d.aestronglyMeasurable.mul hm_f
 rw [memLp_two_iff_integrable_sq_norm hm]
 have hle:∫⁻ x:Conf N,‖((1 / dist (x i) c:ℝ):ℂ)*f x‖ₑ^2 ≤
   8*∑ a:Fin 3,∫⁻ x:Conf N,‖g a x‖ₑ^2:=by
  calc
   ∫⁻ x:Conf N,‖((1 / dist (x i) c:ℝ):ℂ)*f x‖ₑ^2
   _ ≤ ∫⁻ x:Conf N,‖f x‖ₑ^2 / ‖x i - c‖ₑ^2:=by
    refine lintegral_mono fun x=>?_
    rw [enorm_mul,mul_pow,← ofReal_norm (Complex.ofReal _),z14,
      z16 (by positivity:(0:ℝ) ≤ 1 / dist (x i) c),
      one_div,dist_eq_norm,div_eq_mul_inv,mul_comm]
    by_cases hz : x i - c=0
    · simp [hz]
    ·
     have hp:0 < ‖x i - c‖:=norm_pos_iff.mpr hz
     rw [ENNReal.ofReal_inv_of_pos hp,ENNReal.inv_pow,ofReal_norm]
   _ ≤ _:=p224 hf hg hw c
 have hrhs_lt:8*∑ a:Fin 3,∫⁻ x:Conf N,‖g a x‖ₑ^2 < ⊤:=by
  refine z30 (by norm_num) ?_
  refine ENNReal.sum_lt_top.mpr fun a _=>?_
  have h:=(hg a).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
  simp only [ENNReal.toReal_ofNat,one_div] at h
  have hp:=z27 (by norm_num:(0:ℝ) ≤ 2) h.ne
  rw [← z31] at hp
  simpa using hp
 refine ⟨hm.norm.pow 2,?_⟩
 rw [hasFiniteIntegral_iff_enorm]
 refine (lintegral_mono fun x=>?_).trans_lt (hle.trans_lt hrhs_lt)
 rw [← ofReal_norm,z16 (z49 _),z32 (z48 _),
   ofReal_norm]
lemma p105 {N:ℕ} {f:Conf N→ℂ} {g:Fin 3 → Conf N→ℂ} {i j:Fin N}
  (hij:i≠j) (hf:MemLp f 2) (hg:∀ a,MemLp (g a) 2) (hw:∀ a,p214 f (g a) i a) :
  MemLp (fun x:Conf N=>((1 / dist (x i) (x j):ℝ):ℂ)*f x) 2:=by
 have hm_f:=hf.aestronglyMeasurable
 have hm_d:Measurable (fun x:Conf N=>((1 / dist (x i) (x j):ℝ):ℂ)) :=
  z13.measurable.comp
   (z39.div ((measurable_pi_apply i).dist (measurable_pi_apply j)))
 have hm:AEStronglyMeasurable (fun x:Conf N=>((1 / dist (x i) (x j):ℝ):ℂ)*f x) volume :=
  hm_d.aestronglyMeasurable.mul hm_f
 rw [memLp_two_iff_integrable_sq_norm hm]
 have hle:∫⁻ x:Conf N,‖((1 / dist (x i) (x j):ℝ):ℂ)*f x‖ₑ^2 ≤
   8*∑ a:Fin 3,∫⁻ x:Conf N,‖g a x‖ₑ^2:=by
  calc
   ∫⁻ x:Conf N,‖((1 / dist (x i) (x j):ℝ):ℂ)*f x‖ₑ^2
   _ ≤ ∫⁻ x:Conf N,‖f x‖ₑ^2 / ‖x i - x j‖ₑ^2:=by
    refine lintegral_mono fun x=>?_
    rw [enorm_mul,mul_pow,← ofReal_norm (Complex.ofReal _),z14,
      z16 (by positivity:(0:ℝ) ≤ 1 / dist (x i) (x j)),
      one_div,dist_eq_norm,div_eq_mul_inv,mul_comm]
    by_cases hz : x i - x j=0
    · simp [hz]
    ·
     have hp:0 < ‖x i - x j‖:=norm_pos_iff.mpr hz
     rw [ENNReal.ofReal_inv_of_pos hp,ENNReal.inv_pow,ofReal_norm]
   _ ≤ _:=p150 hij hf hg hw
 have hrhs_lt:8*∑ a:Fin 3,∫⁻ x:Conf N,‖g a x‖ₑ^2 < ⊤:=by
  refine z30 (by norm_num) ?_
  refine ENNReal.sum_lt_top.mpr fun a _=>?_
  have h:=(hg a).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
  simp only [ENNReal.toReal_ofNat,one_div] at h
  have hp:=z27 (by norm_num:(0:ℝ) ≤ 2) h.ne
  rw [← z31] at hp
  simpa using hp
 refine ⟨hm.norm.pow 2,?_⟩
 rw [hasFiniteIntegral_iff_enorm]
 refine (lintegral_mono fun x=>?_).trans_lt (hle.trans_lt hrhs_lt)
 rw [← ofReal_norm,z16 (z49 _),z32 (z48 _),
   ofReal_norm]
noncomputable def p263 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (x:Conf N):ℝ :=
 (∑ i:Fin N,-∑ k:Fin M,(Z k:ℝ) / dist (x i) (R k)) +
  ∑ i:Fin N,∑ j:Fin N,if i < j then 1 / dist (x i) (x j) else 0
lemma p225 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  (σ : Equiv.Perm (Fin N)) (x:Conf N) :
  p263 Z R (x ∘ σ)=p263 Z R x:=by
 unfold p263
 congr 1
 · exact Equiv.sum_comp σ (fun i=>-∑ k:Fin M,(Z k:ℝ) / dist (x i) (R k))
 ·
  have hsymm:(∑ i:Fin N,∑ j:Fin N,if i < j then 1 / dist (x i) (x j) else (0:ℝ)) =
    (1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,if i≠j then 1 / dist (x i) (x j) else 0:=by
   have hsplit (i j:Fin N) :
     (if i≠j then 1 / dist (x i) (x j) else (0:ℝ)) =
      (if i < j then 1 / dist (x i) (x j) else 0) +
       (if j < i then 1 / dist (x i) (x j) else 0):=by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h,ne_of_lt h,not_lt.mpr h.le]
    · simp
    · simp [h,ne_of_gt h,not_lt.mpr h.le]
   simp_rw [hsplit,Finset.sum_add_distrib]
   have hswap:(∑ i:Fin N,∑ j:Fin N,if j < i then 1 / dist (x i) (x j) else (0:ℝ)) =
     ∑ i:Fin N,∑ j:Fin N,if i < j then 1 / dist (x i) (x j) else 0:=by
    rw [Finset.sum_comm]
    refine z18 rfl fun i _=>z18 rfl fun j _=>?_
    rw [dist_comm]
   rw [hswap]; ring
  have hsymm':(∑ i:Fin N,∑ j:Fin N,if i < j then 1 / dist (x (σ i)) (x (σ j)) else (0:ℝ)) =
    (1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,if i≠j then 1 / dist (x (σ i)) (x (σ j)) else 0:=by
   have hsplit (i j:Fin N) :
     (if i≠j then 1 / dist (x (σ i)) (x (σ j)) else (0:ℝ)) =
      (if i < j then 1 / dist (x (σ i)) (x (σ j)) else 0) +
       (if j < i then 1 / dist (x (σ i)) (x (σ j)) else 0):=by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h,ne_of_lt h,not_lt.mpr h.le]
    · simp
    · simp [h,ne_of_gt h,not_lt.mpr h.le]
   simp_rw [hsplit,Finset.sum_add_distrib]
   have hswap:(∑ i:Fin N,∑ j:Fin N,if j < i then 1 / dist (x (σ i)) (x (σ j)) else (0:ℝ)) =
     ∑ i:Fin N,∑ j:Fin N,if i < j then 1 / dist (x (σ i)) (x (σ j)) else 0:=by
    rw [Finset.sum_comm]
    refine z18 rfl fun i _=>z18 rfl fun j _=>?_
    rw [dist_comm]
   rw [hswap]; ring
  change (∑ i:Fin N,∑ j:Fin N,if i < j then 1 / dist (x (σ i)) (x (σ j)) else 0)=_
  rw [hsymm',hsymm]
  congr 1
  calc
   ∑ i:Fin N,∑ j:Fin N,(if i≠j then 1 / dist (x (σ i)) (x (σ j)) else (0:ℝ))
   _=∑ i:Fin N,∑ j:Fin N,(if σ i≠σ j then 1 / dist (x (σ i)) (x (σ j)) else 0):=by
    refine z18 rfl fun i _=>z18 rfl fun j _=>?_
    simp [σ.injective.ne_iff]
   _=∑ i:Fin N,∑ j:Fin N,(if i≠j then 1 / dist (x i) (x j) else 0):=by
    trans (∑ i:Fin N,∑ j:Fin N,(if σ i≠j then 1 / dist (x (σ i)) (x j) else 0))
    · exact z18 rfl fun i _=>Equiv.sum_comp σ (fun j=>if σ i≠j then 1 / dist (x (σ i)) (x j) else 0)
    · exact Equiv.sum_comp σ (fun i=>∑ j:Fin N,if i≠j then 1 / dist (x i) (x j) else 0)
lemma p152 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  {f:Conf N→ℂ} {g:Fin N → Fin 3 → Conf N→ℂ}
  (hf:MemLp f 2) (hg:∀ i a,MemLp (g i a) 2) (hw:∀ i a,p214 f (g i a) i a) :
  MemLp (fun x:Conf N=>(p263 Z R x:ℂ)*f x) 2:=by
 have h1:MemLp (fun x:Conf N=>∑ i:Fin N,-∑ k:Fin M,
   ((Z k:ℝ):ℂ)*(((1 / dist (x i) (R k):ℝ):ℂ)*f x)) 2:=by
  refine memLp_finsetSum Finset.univ fun i _=>MemLp.neg ?_
  refine memLp_finsetSum Finset.univ fun k _=>?_
  exact (p192 hf (hg i) (hw i) (R k)).const_mul _
 have h2:MemLp (fun x:Conf N=>∑ i:Fin N,∑ j:Fin N,
   if i < j then ((1 / dist (x i) (x j):ℝ):ℂ)*f x else 0) 2:=by
  refine memLp_finsetSum Finset.univ fun i _=>memLp_finsetSum Finset.univ fun j _=>?_
  by_cases h : i < j
  · simp only [h,↓reduceIte]; exact p105 (ne_of_lt h) hf (hg i) (hw i)
  · simp only [h,↓reduceIte]; exact MemLp.zero
 refine (h1.add h2).ae_eq (z11 fun x=>?_)
 change (∑ i:Fin N,-∑ k:Fin M,((Z k:ℝ):ℂ)*(((1 / dist (x i) (R k):ℝ):ℂ)*f x)) +
   (∑ i:Fin N,∑ j:Fin N,if i < j then ((1 / dist (x i) (x j):ℝ):ℂ)*f x else 0) =
  (p263 Z R x:ℂ)*f x
 unfold p263
 push_cast
 rw [add_mul,Finset.sum_mul,Finset.sum_mul]
 congr 1
 ·
  refine z18 rfl fun i _=>?_
  rw [neg_mul,Finset.sum_mul]
  congr 1
  refine z18 rfl fun k _=>?_
  simp [div_eq_mul_inv,mul_assoc]
 ·
  refine z18 rfl fun i _=>?_
  rw [Finset.sum_mul]
  refine z18 rfl fun j _=>?_
  split_ifs <;> simp
lemma p39 {N:ℕ} {f g:Conf N→ℂ}
  (hf:MemLp f 2) (hg:MemLp g 2) :
  Integrable (fun x:Conf N=>star (f x)*g x) volume :=
 (hf.star).integrable_mul hg
lemma p138 {N:ℕ}
  {ψ : (Fin N → Fin 2) → Conf N→ℂ}
  {g:(Fin N → Fin 2) → Fin N → Fin 3 → Conf N→ℂ}
  (hg_mem:∀ s i a,MemLp (g s i a) 2) (hg:IsWeakGrad ψ g)
  (hanti:∀ (σ : Equiv.Perm (Fin N)) (s:Fin N → Fin 2),
   ∀ᵐ x,ψ (s ∘ σ) (x ∘ σ)=(Equiv.Perm.sign σ : ℤ)*ψ s x)
  (σ : Equiv.Perm (Fin N)) (s:Fin N → Fin 2) (i:Fin N) (a:Fin 3) :
  ∀ᵐ x:Conf N,g (s ∘ σ) (σ.symm i) a (x ∘ σ)=(Equiv.Perm.sign σ : ℤ)*g s i a x:=by
 have hgw:=(p186 ψ g).mp hg
 have hm:=p14 σ
 have h1:p214 (fun x=>((Equiv.Perm.sign σ : ℤ):ℂ)*ψ s x)
   (fun x=>((Equiv.Perm.sign σ : ℤ):ℂ)*g s i a x) i a:=by
  intro φ hφ hs
  have h:=hgw s i a φ hφ hs
  simpa [mul_assoc,z46] using congrArg (fun z=>((Equiv.Perm.sign σ : ℤ):ℂ)*z) h
 have h2:p214 (fun x=>ψ (s ∘ σ) (x ∘ σ))
   (fun x=>g (s ∘ σ) (σ.symm i) a (x ∘ σ)) i a:=by
  intro φ hφ hs
  let φ':Conf N→ℝ:=fun y=>φ (y ∘ σ.symm)
  have hφ'_cd:ContDiff ℝ 1 φ':=hφ.comp (p207 σ.symm).contDiff
  have hφ'_cs:HasCompactSupport φ':=hs.comp_homeomorph (p86 σ.symm)
  have hstep:=hgw (s ∘ σ) (σ.symm i) a φ' hφ'_cd hφ'_cs
  have hlhs:∫ x,ψ (s ∘ σ) (x ∘ σ)*(fderiv ℝ φ x (dir i a):ℂ) =
    ∫ y,ψ (s ∘ σ) y*(fderiv ℝ φ' y (dir (σ.symm i) a):ℂ):=by
   have hfd (x:Conf N):fderiv ℝ φ' (x ∘ σ) (dir (σ.symm i) a)=fderiv ℝ φ x (dir i a):=by
    have h:=p151 hφ σ.symm (x ∘ σ) (σ.symm i) a
    have hx:(x ∘ σ) ∘ σ.symm=x:=by funext k; simp
    have hi:σ.symm.symm (σ.symm i)=i:=by simp
    rw [hx,hi] at h
    exact h
   have heq_fn (x:Conf N) :
     ψ (s ∘ σ) (x ∘ σ)*(fderiv ℝ φ x (dir i a):ℂ) =
      (fun y=>ψ (s ∘ σ) y*(fderiv ℝ φ' y (dir (σ.symm i) a):ℂ)) (x ∘ σ):=by
    dsimp only; rw [hfd]
   simp_rw [heq_fn]
   exact p120 σ (fun y=>ψ (s ∘ σ) y*(fderiv ℝ φ' y (dir (σ.symm i) a):ℂ))
  have hrhs:∫ x,g (s ∘ σ) (σ.symm i) a (x ∘ σ)*(φ x:ℂ) =
    ∫ y,g (s ∘ σ) (σ.symm i) a y*(φ' y:ℂ):=by
   have heq_fn (x:Conf N) :
     g (s ∘ σ) (σ.symm i) a (x ∘ σ)*(φ x:ℂ) =
      (fun y=>g (s ∘ σ) (σ.symm i) a y*(φ' y:ℂ)) (x ∘ σ):=by
    change _=g (s ∘ σ) (σ.symm i) a (x ∘ σ)*(φ ((x ∘ σ) ∘ σ.symm):ℂ)
    have hx:(x ∘ σ) ∘ σ.symm=x:=by funext k; simp
    rw [hx]
   simp_rw [heq_fn]
   exact p120 σ (fun y=>g (s ∘ σ) (σ.symm i) a y*(φ' y:ℂ))
  rw [hlhs,hrhs,hstep]
 have h2':p214 (fun x=>((Equiv.Perm.sign σ : ℤ):ℂ)*ψ s x)
   (fun x=>g (s ∘ σ) (σ.symm i) a (x ∘ σ)) i a:=by
  intro φ hφ hs
  have heq:∫ x,((Equiv.Perm.sign σ : ℤ):ℂ)*ψ s x*(fderiv ℝ φ x (dir i a):ℂ) =
    ∫ x,ψ (s ∘ σ) (x ∘ σ)*(fderiv ℝ φ x (dir i a):ℂ):=by
   refine z36 ?_
   filter_upwards [hanti σ s] with x hx
   rw [hx]
  rw [heq,h2 φ hφ hs]
 have hm_g1:MemLp (fun x=>((Equiv.Perm.sign σ : ℤ):ℂ)*g s i a x) 2 :=
  (hg_mem s i a).const_mul _
 have hm_g2:MemLp (fun x=>g (s ∘ σ) (σ.symm i) a (x ∘ σ)) 2 :=
  (hg_mem (s ∘ σ) (σ.symm i) a).comp_measurePreserving hm
 exact p97 h2' h1 hm_g2 hm_g1
lemma p15 {N:ℕ} {u:Conf N→ℝ}
  (hu:ContDiff ℝ 1 u) (hu_cs:HasCompactSupport u) (i:Fin N) (a:Fin 3) :
  p214 (fun x=>(u x:ℂ)) (fun x=>(fderiv ℝ u x (dir i a):ℂ)) i a:=by
 intro χ hχ hχ_cs
 have hprod_cd:ContDiff ℝ 1 (fun x:Conf N=>u x*χ x):=hu.mul hχ
 have hprod_cs:HasCompactSupport (fun x:Conf N=>u x*χ x) :=
  z12 hu_cs.isCompact fun x hx =>
   subset_tsupport _ (fun h=>hx (by simp [h]))
 have hzero:∫ x:Conf N,fderiv ℝ (fun y:Conf N=>u y*χ y) x (dir i a)=0:=by
  by_cases hN0 : N=0
  · subst hN0; exact i.elim0
  obtain ⟨n,rfl⟩:∃ n,N=n+1:=⟨N - 1,by omega⟩
  let e':=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>E3) i
  have hm':=(volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>E3) i).symm
  have hcd_int:Integrable (fun x:Conf (n+1) =>
    fderiv ℝ (fun y=>u y*χ y) x (dir i a)) :=
   (p128 hprod_cd (dir i a)).integrable_of_hasCompactSupport
    (p6 hprod_cs (dir i a))
  rw [← hm'.integral_comp e'.symm.measurableEmbedding]
  rw [show (∫ p:E3 × (Fin n → E3),fderiv ℝ (fun y=>u y*χ y) (e'.symm p) (dir i a)) =
    ∫ w:Fin n → E3,∫ z:E3,fderiv ℝ (fun y=>u y*χ y) (e'.symm (z,w)) (dir i a)
    from integral_prod_symm _ ((hm'.integrable_comp hcd_int.aestronglyMeasurable).mpr hcd_int)]
  refine integral_eq_zero_of_ae (z11 fun w=>?_)
  let f1:E3→ℝ:=fun z=>(fun y:Conf (n+1)=>u y*χ y) (e'.symm (z,w))
  have hf1_eq:f1=fun z=>(fun y:Conf (n+1)=>u y*χ y)
    (Function.update (e'.symm (0,w)) i z):=by
   funext z
   have harg:e'.symm (z,w)=Function.update (e'.symm (0,w)) i z:=by
    funext j
    by_cases hj : j=i
    · subst hj; simp [e']
    · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj; simp [e',Fin.succAbove_ne]
   dsimp only [f1]; rw [harg]
  have hf1_cd:ContDiff ℝ 1 f1:=by
   have hupd_cd:ContDiff ℝ 1 (fun z:E3=>Function.update (e'.symm (0,w)) i z):=by
    rw [contDiff_pi]; intro j
    by_cases hj : j=i
    ·
     subst hj
     have : (fun z:E3=>Function.update (e'.symm (0,w)) j z j)=id:=by
      funext z; simp
     rw [this]; exact contDiff_id
    · simpa [Function.update_of_ne hj] using contDiff_const
   rw [hf1_eq]; exact hprod_cd.comp hupd_cd
  have hf1_cs:HasCompactSupport f1:=by
   obtain ⟨B,hB⟩:=isBounded_iff_forall_norm_le.mp hprod_cs.isCompact.isBounded
   refine z12 (isCompact_closedBall (0:E3) (max B 0)) ?_
   intro z hz
   have hmem:e'.symm (z,w)∈tsupport (fun y=>u y*χ y):=by
    by_contra hn; exact hz (z38 (f:=fun y=>u y*χ y) hn)
   have h1:‖z‖ ≤ ‖e'.symm (z,w)‖:=by
    have hi:=norm_le_pi_norm (e'.symm (z,w)) i
    simpa [e'] using hi
   exact mem_closedBall_zero_iff.mpr ((h1.trans (hB _ hmem)).trans (le_max_left _ _))
  have hfd1 (z:E3):fderiv ℝ f1 z (EuclideanSpace.single a 1) =
    fderiv ℝ (fun y=>u y*χ y) (e'.symm (z,w)) (dir i a):=by
   have hl:=p64 (hf1_cd.differentiable z50 z) (EuclideanSpace.single a 1)
   have hr:=p64 (hprod_cd.differentiable z50 (e'.symm (z,w))) (dir i a)
   have hfeq:(fun s:ℝ=>f1 (z+s • EuclideanSpace.single a 1)) =
     fun s:ℝ=>u (e'.symm (z,w)+s • dir i a)*χ (e'.symm (z,w)+s • dir i a):=by
    funext s
    have harg:e'.symm (z+s • EuclideanSpace.single a 1,w)=e'.symm (z,w)+s • dir i a:=by
     funext j
     by_cases hj : j=i
     · subst hj; simp [e',dir]
     ·
      obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
      simp [e',dir,Fin.succAbove_ne,Pi.single_eq_of_ne]
    dsimp only [f1]; rw [harg]
   exact hl.unique (hfeq ▸ hr)
  have h0:=p261 a (fun _=>(1:ℝ)) f1 (contDiff_const (c:=(1:ℝ))) hf1_cd hf1_cs
  simpa [hfd1] using h0
 have hleib (x:Conf N) :
   fderiv ℝ (fun y=>u y*χ y) x (dir i a) =
    fderiv ℝ u x (dir i a)*χ x+u x*fderiv ℝ χ x (dir i a):=by
  have h1:=p64 (hu.differentiable z50 x) (dir i a)
  have h2:=p64 (hχ.differentiable z50 x) (dir i a)
  have h3:=p64 (hprod_cd.differentiable z50 x) (dir i a)
  have hm:HasDerivAt (fun s:ℝ=>u (x+s • dir i a)*χ (x+s • dir i a))
    (fderiv ℝ u x (dir i a)*χ x+u x*fderiv ℝ χ x (dir i a)) 0:=by
   have h:=HasDerivAt.mul h1 h2
   simpa only [Pi.mul_def,zero_smul,add_zero] using h
  exact h3.unique hm
 have hi1:Integrable (fun x:Conf N=>fderiv ℝ u x (dir i a)*χ x) :=
  ((p128 hu (dir i a)).mul hχ.continuous).integrable_of_hasCompactSupport
   (z12 hχ_cs.isCompact fun x hx =>
    subset_tsupport _ (fun h=>hx (by simp [h])))
 have hi2:Integrable (fun x:Conf N=>u x*fderiv ℝ χ x (dir i a)) :=
  (hu.continuous.mul (p128 hχ (dir i a))).integrable_of_hasCompactSupport
   (z12 hu_cs.isCompact fun x hx =>
    subset_tsupport _ (fun h=>hx (by simp [h])))
 have hsum0:(∫ x,fderiv ℝ u x (dir i a)*χ x)+(∫ x,u x*fderiv ℝ χ x (dir i a))=0:=by
  rw [← integral_add hi1 hi2]
  simpa [hleib] using hzero
 have hreal:(∫ x,u x*fderiv ℝ χ x (dir i a))=-(∫ x,fderiv ℝ u x (dir i a)*χ x) :=
  eq_neg_of_add_eq_zero_right hsum0
 have hcplx:(∫ x,((u x*fderiv ℝ χ x (dir i a):ℝ):ℂ)) =
   -(∫ x,((fderiv ℝ u x (dir i a)*χ x:ℝ):ℂ)):=by
  have h1:=Complex.ofRealCLM.integral_comp_comm hi2
  have h2:=Complex.ofRealCLM.integral_comp_comm hi1
  change (∫ x,((u x*fderiv ℝ χ x (dir i a):ℝ):ℂ))=((∫ x,u x*fderiv ℝ χ x (dir i a):ℝ):ℂ) at h1
  change (∫ x,((fderiv ℝ u x (dir i a)*χ x:ℝ):ℂ))=((∫ x,fderiv ℝ u x (dir i a)*χ x:ℝ):ℂ) at h2
  rw [h1,h2,← Complex.ofReal_neg,hreal]
 simpa only [Complex.ofReal_mul] using hcplx
lemma p193 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  {ψ : (Fin N → Fin 2) → Conf N→ℂ}
  {g:(Fin N → Fin 2) → Fin N → Fin 3 → Conf N→ℂ}
  (hgs:IsGroundState (fun x=>-∑ k:Fin M,(Z k:ℝ) / dist x (R k)) ψ)
  (hg_mem:∀ s i a,MemLp (g s i a) 2) (hg:IsWeakGrad ψ g)
  (s₀ : Fin N → Fin 2) (φ : Conf N→ℝ) (hφ : ContDiff ℝ 1 φ) (hφ_cs:HasCompactSupport φ) :
  ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,∫ x,g s₀ i a x*(fderiv ℝ φ x (dir i a):ℂ)) +
   ∫ x,((p263 Z R x - energy (fun x=>-∑ k:Fin M,(Z k:ℝ) / dist x (R k)) ψ : ℝ):ℂ) *
    ψ s₀ x*(φ x:ℂ)=0:=by
 let v:E3→ℝ:=fun x=>-∑ k:Fin M,(Z k:ℝ) / dist x (R k)
 let V:Conf N→ℝ:=p263 Z R
 let E:ℝ:=energy v ψ
 obtain ⟨⟨⟨hψ_mem,_⟩,hψ_norm,hψ_anti⟩,hmin⟩:=hgs
 have hgw:=(p186 ψ g).mp hg
 have hVψ_mem (s:Fin N → Fin 2):MemLp (fun x=>(V x:ℂ)*ψ s x) 2 :=
  p152 Z R (hψ_mem s) (hg_mem s) (hgw s)
 have hφ_mem:MemLp (fun x=>(φ x:ℂ)) 2 :=
  (z13.comp hφ.continuous).memLp_of_hasCompactSupport
   (z12 hφ_cs.isCompact fun x hx =>
    subset_tsupport _ (fun h=>hx (by simp [h])))
 have hdφ_mem (i:Fin N) (a:Fin 3):MemLp (fun x=>(fderiv ℝ φ x (dir i a):ℂ)) 2 :=
  (z13.comp (p128 hφ (dir i a))).memLp_of_hasCompactSupport
   (z12 (hφ_cs.fderiv ℝ).isCompact fun x hx =>
    subset_tsupport _ (fun h=>hx (by simp [h])))
 have hquad (a b:ℝ) (h:∀ τ : ℝ,0 ≤ a*τ^2+2*b*τ):b=0:=by
  by_contra hb
  have hpos:0 < max a 1:=lt_of_lt_of_le one_pos (le_max_right a 1)
  have h1:=h (-(b / max a 1))
  have hle:a ≤ max a 1:=le_max_left a 1
  have h2:a*(-(b / max a 1))^2+2*b*(-(b / max a 1)) ≤ -(b^2 / max a 1):=by
   have hs:0 ≤ (b / max a 1)^2:=z49 _
   calc
    a*(-(b / max a 1))^2+2*b*(-(b / max a 1))
    _=a*(b / max a 1)^2 - 2*b^2 / max a 1:=by ring
    _ ≤ max a 1*(b / max a 1)^2 - 2*b^2 / max a 1:=by
     gcongr
    _=-(b^2 / max a 1):=by field_simp; ring
  have hneg:-(b^2 / max a 1) < 0:=by
   have : 0 < b^2 / max a 1:=div_pos (sq_pos_of_ne_zero hb) hpos
   linarith
  linarith
 have htest (c:ℂ) :
   ((N.factorial:ℂ)*c *
    (((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
     ∫ x,star (g s₀ i a x)*(fderiv ℝ φ x (dir i a):ℂ)) +
    ∫ x,((V x - E:ℝ):ℂ)*star (ψ s₀ x)*(φ x:ℂ))).re=0:=by
  let η : (Fin N → Fin 2) → Conf N→ℂ:=fun s x =>
   ∑ σ : Equiv.Perm (Fin N),
    if s ∘ σ=s₀ then c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ) else 0
  let gη : (Fin N → Fin 2) → Fin N → Fin 3 → Conf N→ℂ:=fun s i a x =>
   ∑ σ : Equiv.Perm (Fin N),
    if s ∘ σ=s₀ then c*((Equiv.Perm.sign σ : ℤ):ℂ)*(fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ) else 0
  have hη_mem (s:Fin N → Fin 2):MemLp (η s) 2:=by
   refine memLp_finsetSum Finset.univ fun σ _=>?_
   by_cases hs : s ∘ σ=s₀
   ·
    simp only [hs,↓reduceIte]
    exact (hφ_mem.comp_measurePreserving (p14 σ)).const_mul _
   · simp [hs]
  have hgη_mem (s:Fin N → Fin 2) (i:Fin N) (a:Fin 3):MemLp (gη s i a) 2:=by
   refine memLp_finsetSum Finset.univ fun σ _=>?_
   by_cases hs : s ∘ σ=s₀
   ·
    simp only [hs,↓reduceIte]
    exact ((hdφ_mem (σ.symm i) a).comp_measurePreserving (p14 σ)).const_mul _
   · simp [hs]
  have hη_wg:IsWeakGrad η gη:=by
   intro χ hχ hχ_cs s i a
   have hterm (σ : Equiv.Perm (Fin N)) :
     ∫ x,(if s ∘ σ=s₀ then c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ) else 0) *
       (fderiv ℝ χ x (dir i a):ℂ) =
      -∫ x,(if s ∘ σ=s₀ then c*((Equiv.Perm.sign σ : ℤ):ℂ) *
       (fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ) else 0)*(χ x:ℂ):=by
    by_cases hs : s ∘ σ=s₀
    ·
     simp only [hs,↓reduceIte]
     have hφσ_cd:ContDiff ℝ 1 (fun x:Conf N=>φ (x ∘ σ)) :=
      hφ.comp (p207 σ).contDiff
     have hφσ_cs:HasCompactSupport (fun x:Conf N=>φ (x ∘ σ)) :=
      hφ_cs.comp_homeomorph (p86 σ)
     have hwd:=p15 hφσ_cd hφσ_cs i a χ hχ hχ_cs
     simp_rw [p151 hφ σ _ i a] at hwd
     calc
      ∫ x,c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ)*(fderiv ℝ χ x (dir i a):ℂ)
      _=(c*((Equiv.Perm.sign σ : ℤ):ℂ))*∫ x,(φ (x ∘ σ):ℂ)*(fderiv ℝ χ x (dir i a):ℂ):=by
       rw [← z46]; exact z36 (z11 fun x=>by ring)
      _=-((c*((Equiv.Perm.sign σ : ℤ):ℂ))*∫ x,(fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ)*(χ x:ℂ)):=by
       rw [hwd]; ring
      _=-∫ x,c*((Equiv.Perm.sign σ : ℤ):ℂ) *
        (fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ)*(χ x:ℂ):=by
       congr 1; rw [← z46]; exact z36 (z11 fun x=>by ring)
    · simp [hs]
   have hli (σ : Equiv.Perm (Fin N)):Integrable (fun x:Conf N =>
     (if s ∘ σ=s₀ then c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ) else 0) *
      (fderiv ℝ χ x (dir i a):ℂ)):=by
    by_cases hs : s ∘ σ=s₀
    ·
     simp only [hs,↓reduceIte]
     exact ((z40.mul (z13.comp (hφ.continuous.comp (p86 σ).continuous))).mul
      (z13.comp (p128 hχ (dir i a)))).integrable_of_hasCompactSupport
       (z12 (hχ_cs.fderiv ℝ).isCompact fun x hx=>by
        by_contra hn
        exact hx (by simp [Pi.mul_apply,z38 hn]))
    · simp [hs]
   have hri (σ : Equiv.Perm (Fin N)):Integrable (fun x:Conf N =>
     (if s ∘ σ=s₀ then c*((Equiv.Perm.sign σ : ℤ):ℂ) *
      (fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ) else 0)*(χ x:ℂ)):=by
    by_cases hs : s ∘ σ=s₀
    ·
     simp only [hs,↓reduceIte]
     exact ((z40.mul (z13.comp ((p128 hφ (dir (σ.symm i) a)).comp (p86 σ).continuous))).mul
      (z13.comp hχ.continuous)).integrable_of_hasCompactSupport
       (z12 hχ_cs.isCompact fun x hx=>by
        by_contra hn
        exact hx (by simp [Pi.mul_apply,z38 hn]))
    · simp [hs]
   dsimp only [η,gη]
   simp_rw [Finset.sum_mul]
   rw [integral_finsetSum Finset.univ fun σ _=>hli σ,
     integral_finsetSum Finset.univ fun σ _=>hri σ,← Finset.sum_neg_distrib]
   exact z18 rfl fun σ _=>hterm σ
  have hη_anti (τ : Equiv.Perm (Fin N)) (s:Fin N → Fin 2) (x:Conf N) :
    η (s ∘ τ) (x ∘ τ)=((Equiv.Perm.sign τ : ℤ):ℂ)*η s x:=by
   dsimp only [η]
   rw [z24]
   refine (Equiv.sum_comp (Equiv.mulLeft τ.symm) fun σ =>
    if (s ∘ τ) ∘ σ=s₀ then c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ ((x ∘ τ) ∘ σ):ℂ) else 0).symm.trans ?_
   refine z18 rfl fun ρ _=>?_
   have hs_eq:(s ∘ τ) ∘ (τ.symm*ρ)=s ∘ ρ:=by funext j; simp
   have hx_eq:(x ∘ τ) ∘ (τ.symm*ρ)=x ∘ ρ:=by funext j; simp
   have hsg:((Equiv.Perm.sign (τ.symm*ρ):ℤ):ℂ) =
     ((Equiv.Perm.sign τ : ℤ):ℂ)*((Equiv.Perm.sign ρ : ℤ):ℂ):=by
    have hinv:Equiv.Perm.sign τ.symm=Equiv.Perm.sign τ:=by
     rw [show τ.symm=τ⁻¹ from rfl,Equiv.Perm.sign_inv]
    rw [map_mul,hinv,Units.val_mul]; push_cast; rfl
   have hml:(Equiv.mulLeft τ.symm) ρ=τ.symm*ρ:=rfl
   rw [hml,hs_eq,hx_eq,hsg]
   split_ifs <;> ring
  have hVη_mem (s:Fin N → Fin 2):MemLp (fun x=>(V x:ℂ)*η s x) 2 :=
   p152 Z R (hη_mem s) (hgη_mem s) ((p186 η gη).mp hη_wg s)
  let Q_a:ℝ :=
   (1 / 2:ℝ)*(∑ s,∑ i,∑ a,∫ x,‖gη s i a x‖^2) +
    (∑ s,∫ x,(V x - E)*‖η s x‖^2)
  let cross_kin:ℂ :=
   (1 / 2:ℂ)*∑ s,∑ i,∑ a,∫ x,star (g s i a x)*gη s i a x
  let cross_pot:ℂ :=
   ∑ s,∫ x,((V x - E:ℝ):ℂ)*star (ψ s x)*η s x
  have hnorm_sq_add (a b:ℂ) (τ : ℝ) :
    ‖a+(τ : ℂ)*b‖^2=‖a‖^2+2*τ*(star a*b).re+τ^2*‖b‖^2:=by
   simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
   ring
  have hQ_nn (τ : ℝ):0 ≤ Q_a*τ^2+2*(cross_kin+cross_pot).re*τ:=by
   let ψτ : (Fin N → Fin 2) → Conf N→ℂ:=fun s x=>ψ s x+(τ : ℂ)*η s x
   let gτ : (Fin N → Fin 2) → Fin N → Fin 3 → Conf N→ℂ :=
    fun s i a x=>g s i a x+(τ : ℂ)*gη s i a x
   have hψτ_mem (s:Fin N → Fin 2):MemLp (ψτ s) 2:=(hψ_mem s).add ((hη_mem s).const_mul _)
   have hgτ_mem (s:Fin N → Fin 2) (i:Fin N) (a:Fin 3):MemLp (gτ s i a) 2 :=
    (hg_mem s i a).add ((hgη_mem s i a).const_mul _)
   have hψτ_wg:IsWeakGrad ψτ gτ:=by
    intro χ hχ hχ_cs s i a
    have hχd_mem:MemLp (fun x=>(fderiv ℝ χ x (dir i a):ℂ)) 2 volume :=
     (z13.comp (p128 hχ (dir i a))).memLp_of_hasCompactSupport
      (z12 (hχ_cs.fderiv ℝ).isCompact fun x hx=>by
       by_contra hn; exact hx (by simp [z38 hn]))
    have hχ_mem:MemLp (fun x=>(χ x:ℂ)) 2 volume :=
     (z13.comp hχ.continuous).memLp_of_hasCompactSupport
      (z12 hχ_cs.isCompact fun x hx=>by
       by_contra hn; exact hx (by simp [z38 hn]))
    have hi1:Integrable (fun x=>ψ s x*(fderiv ℝ χ x (dir i a):ℂ)) :=
     (hψ_mem s).integrable_mul hχd_mem
    have hi2:Integrable (fun x=>(τ : ℂ)*η s x*(fderiv ℝ χ x (dir i a):ℂ)) :=
     ((hη_mem s).const_mul _).integrable_mul hχd_mem
    have hi3:Integrable (fun x=>g s i a x*(χ x:ℂ)) :=
     (hg_mem s i a).integrable_mul hχ_mem
    have hi4:Integrable (fun x=>(τ : ℂ)*gη s i a x*(χ x:ℂ)) :=
     ((hgη_mem s i a).const_mul _).integrable_mul hχ_mem
    dsimp only [ψτ,gτ]
    simp_rw [add_mul]
    rw [integral_add hi1 hi2,integral_add hi3 hi4]
    have h1:=hgw s i a χ hχ hχ_cs
    have h2:=hη_wg χ hχ hχ_cs s i a
    have h2':∫ x,(τ : ℂ)*η s x*(fderiv ℝ χ x (dir i a):ℂ) =
      -∫ x,(τ : ℂ)*gη s i a x*(χ x:ℂ):=by
     simpa [mul_assoc,z46] using congrArg (fun z=>(τ : ℂ)*z) h2
    rw [h1,h2']; ring
   have hψτ_anti (σ : Equiv.Perm (Fin N)) (s:Fin N → Fin 2) :
     ∀ᵐ x,ψτ (s ∘ σ) (x ∘ σ)=(Equiv.Perm.sign σ : ℤ)*ψτ s x:=by
    filter_upwards [hψ_anti σ s] with x hx
    dsimp only [ψτ]; rw [hx,hη_anti σ s x]; ring
   let Nτ : ℝ:=∑ s,∫ x,‖ψτ s x‖^2
   have hNτ_nn:0 ≤ Nτ:=Finset.sum_nonneg fun s _=>integral_nonneg fun _=>z49 _
   have henergy_diff:energy v ψτ - E*Nτ =
     Q_a*τ^2+2*(cross_kin+cross_pot).re*τ:=by
    have hkin_exp:kinetic ψτ=kinetic ψ+2*τ*cross_kin.re +
      τ^2*((1 / 2:ℝ)*∑ s,∑ i,∑ a,∫ x,‖gη s i a x‖^2):=by
     rw [p229 hgτ_mem hψτ_wg,p229 hg_mem hg]
     have hterm_eq (s:Fin N → Fin 2) (i:Fin N) (a:Fin 3) :
       ∫ x,‖gτ s i a x‖^2 =
        (∫ x,‖g s i a x‖^2) +
        2*τ*(∫ x,star (g s i a x)*gη s i a x).re +
        τ^2*(∫ x,‖gη s i a x‖^2):=by
      have h1:=(memLp_two_iff_integrable_sq_norm (hg_mem s i a).aestronglyMeasurable).mp (hg_mem s i a)
      have h2:=p39 (hg_mem s i a) (hgη_mem s i a)
      have h3:=(memLp_two_iff_integrable_sq_norm (hgη_mem s i a).aestronglyMeasurable).mp (hgη_mem s i a)
      have h2r:Integrable (fun x=>2*τ*(star (g s i a x)*gη s i a x).re) :=
       (Complex.reCLM.integrable_comp h2).const_mul _
      have h3r:Integrable (fun x=>τ^2*‖gη s i a x‖^2):=h3.const_mul _
      have hre_int:(∫ x,star (g s i a x)*gη s i a x).re =
        ∫ x,(star (g s i a x)*gη s i a x).re :=
       (Complex.reCLM.integral_comp_comm h2).symm
      dsimp only [gτ]
      simp_rw [hnorm_sq_add]
      have hadd1:=integral_add (h1.add h2r) h3r
      have hadd2:=integral_add h1 h2r
      dsimp only [Pi.add_apply] at hadd1 hadd2
      rw [hadd1,hadd2,z46,z46,hre_int]
     simp_rw [hterm_eq,Finset.sum_add_distrib,← z24]
     have hre_sum:cross_kin.re=(1 / 2:ℝ)*∑ s,∑ i,∑ a,
       (∫ x,star (g s i a x)*gη s i a x).re:=by
      dsimp only [cross_kin]
      rw [show (1 / 2:ℂ)=((1 / 2:ℝ):ℂ) by norm_num,Complex.mul_re]
      simp [Complex.re_sum]
     rw [hre_sum]; ring
    have hpot_exp:(∑ s,∫ x,V x*‖ψτ s x‖^2) - E*Nτ =
      (∑ s,∫ x,(V x - E)*‖ψ s x‖^2)+2*τ*cross_pot.re +
       τ^2*(∑ s,∫ x,(V x - E)*‖η s x‖^2):=by
     have hsub (s:Fin N → Fin 2) :
       (∫ x,V x*‖ψτ s x‖^2) - E*(∫ x,‖ψτ s x‖^2) =
        ∫ x,(V x - E)*‖ψτ s x‖^2:=by
      have hV_int:Integrable (fun x=>V x*‖ψτ s x‖^2):=by
       have hVτ:=p152 Z R (hψτ_mem s) (hgτ_mem s) ((p186 ψτ gτ).mp hψτ_wg s)
       have hi:=Complex.reCLM.integrable_comp (p39 (hψτ_mem s) hVτ)
       exact hi.congr (z11 fun x=>by
        change ((star (ψτ s x)*((V x:ℂ)*ψτ s x)).re)=V x*‖ψτ s x‖^2
        rw [show star (ψτ s x)*((V x:ℂ)*ψτ s x)=(V x:ℂ)*(star (ψτ s x)*ψτ s x) by ring,
          Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
        simp [Complex.sq_norm,Complex.normSq_apply])
      have hN_int:=(memLp_two_iff_integrable_sq_norm (hψτ_mem s).aestronglyMeasurable).mp (hψτ_mem s)
      rw [← z46,← integral_sub hV_int (hN_int.const_mul E)]
      exact z36 (z11 fun x=>by ring)
     have hterm_eq (s:Fin N → Fin 2) :
       ∫ x,(V x - E)*‖ψτ s x‖^2 =
        (∫ x,(V x - E)*‖ψ s x‖^2) +
        2*τ*(∫ x,((V x - E:ℝ):ℂ)*star (ψ s x)*η s x).re +
        τ^2*(∫ x,(V x - E)*‖η s x‖^2):=by
      have hVψE:MemLp (fun x=>((V x - E:ℝ):ℂ)*ψ s x) 2:=by
       refine ((hVψ_mem s).sub ((hψ_mem s).const_mul (E:ℂ))).ae_eq
        (z11 fun x=>by change (V x:ℂ)*ψ s x - (E:ℂ)*ψ s x=_; push_cast; ring)
      have hVηE:MemLp (fun x=>((V x - E:ℝ):ℂ)*η s x) 2:=by
       refine ((hVη_mem s).sub ((hη_mem s).const_mul (E:ℂ))).ae_eq
        (z11 fun x=>by change (V x:ℂ)*η s x - (E:ℂ)*η s x=_; push_cast; ring)
      have h1:Integrable (fun x=>(V x - E)*‖ψ s x‖^2) :=
       (Complex.reCLM.integrable_comp (p39 (hψ_mem s) hVψE)).congr
        (z11 fun x=>by
         change (star (ψ s x)*(((V x - E:ℝ):ℂ)*ψ s x)).re=(V x - E)*‖ψ s x‖^2
         simp [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]; ring)
      have h2:Integrable (fun x=>((V x - E:ℝ):ℂ)*star (ψ s x)*η s x) :=
       (p39 hVψE (hη_mem s)).congr
        (z11 fun x=>by
         change star (((V x - E:ℝ):ℂ)*ψ s x)*η s x=_
         rw [star_mul,Complex.star_def,Complex.conj_ofReal]; ring)
      have h3:Integrable (fun x=>(V x - E)*‖η s x‖^2) :=
       (Complex.reCLM.integrable_comp (p39 (hη_mem s) hVηE)).congr
        (z11 fun x=>by
         change (star (η s x)*(((V x - E:ℝ):ℂ)*η s x)).re=(V x - E)*‖η s x‖^2
         simp [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]; ring)
      have hre_int:(∫ x,((V x - E:ℝ):ℂ)*star (ψ s x)*η s x).re =
        ∫ x,(((V x - E:ℝ):ℂ)*star (ψ s x)*η s x).re :=
       (Complex.reCLM.integral_comp_comm h2).symm
      have hpw (x:Conf N):(V x - E)*‖ψτ s x‖^2 =
        (V x - E)*‖ψ s x‖^2 +
        2*τ*(((V x - E:ℝ):ℂ)*star (ψ s x)*η s x).re +
        τ^2*((V x - E)*‖η s x‖^2):=by
       dsimp only [ψτ]
       rw [hnorm_sq_add]
       have hre_m:(((V x - E:ℝ):ℂ)*star (ψ s x)*η s x).re =
         (V x - E)*(star (ψ s x)*η s x).re:=by
        rw [mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]; ring
       rw [hre_m]; ring
      have h2r:Integrable (fun x=>2*τ*(((V x - E:ℝ):ℂ)*star (ψ s x)*η s x).re) :=
       (Complex.reCLM.integrable_comp h2).const_mul _
      simp_rw [hpw]
      have hadd1:=integral_add (h1.add h2r) (h3.const_mul (τ^2))
      have hadd2:=integral_add h1 h2r
      dsimp only [Pi.add_apply] at hadd1 hadd2
      rw [hadd1,hadd2,z46,z46,hre_int]
     have hNτ_sum:E*Nτ=∑ s,E*∫ x,‖ψτ s x‖^2:=by
      dsimp only [Nτ]; rw [z24]
     rw [hNτ_sum,← Finset.sum_sub_distrib]
     simp_rw [hsub,hterm_eq,Finset.sum_add_distrib,← z24]
     have hre_sum:cross_pot.re=∑ s,(∫ x,((V x - E:ℝ):ℂ)*star (ψ s x)*η s x).re:=by
      dsimp only [cross_pot]; simp [Complex.re_sum]
     rw [hre_sum]
    have hE_zero:kinetic ψ+∑ s,∫ x,(V x - E)*‖ψ s x‖^2=0:=by
     have hsub (s:Fin N → Fin 2) :
       ∫ x,(V x - E)*‖ψ s x‖^2=(∫ x,V x*‖ψ s x‖^2) - E*∫ x,‖ψ s x‖^2:=by
      have hV_int:Integrable (fun x=>V x*‖ψ s x‖^2) :=
       (Complex.reCLM.integrable_comp (p39 (hψ_mem s) (hVψ_mem s))).congr
        (z11 fun x=>by
         change (star (ψ s x)*((V x:ℂ)*ψ s x)).re=V x*‖ψ s x‖^2
         simp [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]; ring)
      have hN_int:=(memLp_two_iff_integrable_sq_norm (hψ_mem s).aestronglyMeasurable).mp (hψ_mem s)
      rw [← z46,← integral_sub hV_int (hN_int.const_mul E)]
      exact z36 (z11 fun x=>by ring)
     simp_rw [hsub,Finset.sum_sub_distrib,← z24,hψ_norm,mul_one]
     change kinetic ψ+((∑ s,∫ x,V x*‖ψ s x‖^2) - E)=0
     dsimp only [E,energy,V,p263,v]; ring
    have hgoal_eq:energy v ψτ - E*Nτ =
      (kinetic ψτ+((∑ s,∫ x,V x*‖ψτ s x‖^2) - E*Nτ)):=by
     change (kinetic ψτ+∑ s,∫ x,V x*‖ψτ s x‖^2) - E*Nτ=_; ring
    rw [hgoal_eq,hkin_exp,hpot_exp]
    dsimp only [Q_a]; rw [Complex.add_re]; linarith
   rw [← henergy_diff]
   by_cases hN0 : Nτ=0
   ·
    have hzero (s:Fin N → Fin 2):∀ᵐ x,ψτ s x=0:=by
     have hs:=(Finset.sum_eq_zero_iff_of_nonneg (fun s' _=>integral_nonneg fun _=>z49 _)).mp
      hN0 s (z21 s)
     have h:=(integral_eq_zero_iff_of_nonneg (fun _=>z49 _)
      ((memLp_two_iff_integrable_sq_norm (hψτ_mem s).aestronglyMeasurable).mp (hψτ_mem s))).mp hs
     filter_upwards [h] with x hx; simpa using hx
    have hgzero (s:Fin N → Fin 2) (i:Fin N) (a:Fin 3):∀ᵐ x,gτ s i a x=0:=by
     have h0:p214 (ψτ s) (fun _=>(0:ℂ)) i a:=by
      intro χ hχ hχ_cs
      have : ∫ x,ψτ s x*(fderiv ℝ χ x (dir i a):ℂ)=0:=by
       refine integral_eq_zero_of_ae ?_
       filter_upwards [hzero s] with x hx; simp [hx]
      simp [this]
     exact p97 ((p186 ψτ gτ).mp hψτ_wg s i a) h0 (hgτ_mem s i a) MemLp.zero
    have hk0:kinetic ψτ=0:=by
     rw [p229 hgτ_mem hψτ_wg]
     have : ∀ s i a,∫ x,‖gτ s i a x‖^2=0:=fun s i a =>
      integral_eq_zero_of_ae ((hgzero s i a).mono fun x hx=>by simp [hx])
     simp [this]
    have hp0:∑ s,∫ x,V x*‖ψτ s x‖^2=0 :=
     Finset.sum_eq_zero fun s _=>integral_eq_zero_of_ae ((hzero s).mono fun x hx=>by simp [hx])
    rw [hN0]; change (kinetic ψτ+∑ s,∫ x,V x*‖ψτ s x‖^2) - E*0 ≥ 0
    rw [hk0,hp0]; simp
   ·
    have hNpos:0 < Nτ:=lt_of_le_of_ne hNτ_nn (Ne.symm hN0)
    let α : ℝ:=(Real.sqrt Nτ)⁻¹
    have hα_pos:0 < α:=by positivity
    let ψn:(Fin N → Fin 2) → Conf N→ℂ:=fun s x=>(α : ℂ)*ψτ s x
    let gn:(Fin N → Fin 2) → Fin N → Fin 3 → Conf N→ℂ :=
     fun s i a x=>(α : ℂ)*gτ s i a x
    have hψn_mem (s:Fin N → Fin 2):MemLp (ψn s) 2:=(hψτ_mem s).const_mul _
    have hgn_mem (s:Fin N → Fin 2) (i:Fin N) (a:Fin 3):MemLp (gn s i a) 2 :=
     (hgτ_mem s i a).const_mul _
    have hψn_wg:IsWeakGrad ψn gn:=by
     intro χ hχ hχ_cs s i a
     simpa [ψn,gn,mul_assoc,z46] using
      congrArg (fun z=>(α : ℂ)*z) (hψτ_wg χ hχ hχ_cs s i a)
    have hψn_norm:∑ s,∫ x,‖ψn s x‖^2=1:=by
     have hterm (s:Fin N → Fin 2):∫ x,‖ψn s x‖^2=α^2*∫ x,‖ψτ s x‖^2:=by
      simp_rw [ψn,norm_mul,z14,z16 hα_pos.le,mul_pow]
      exact z46 _ _
     simp_rw [hterm,← z24]
     change α^2*Nτ=1
     dsimp only [α]; rw [inv_pow,Real.sq_sqrt hNτ_nn,inv_mul_cancel₀ hNpos.ne']
    have hψn_anti (σ : Equiv.Perm (Fin N)) (s:Fin N → Fin 2) :
      ∀ᵐ x,ψn (s ∘ σ) (x ∘ σ)=(Equiv.Perm.sign σ : ℤ)*ψn s x:=by
     filter_upwards [hψτ_anti σ s] with x hx
     dsimp only [ψn]; rw [hx]; ring
    have hle:=hmin ψn ⟨⟨hψn_mem,gn,hgn_mem,hψn_wg⟩,hψn_norm,hψn_anti⟩
    have hscale:energy v ψn=α^2*energy v ψτ:=by
     have hk:kinetic ψn=α^2*kinetic ψτ:=by
      rw [p229 hgn_mem hψn_wg,p229 hgτ_mem hψτ_wg]
      have hterm (s:Fin N → Fin 2) (i:Fin N) (a:Fin 3) :
        ∫ x,‖gn s i a x‖^2=α^2*∫ x,‖gτ s i a x‖^2:=by
       simp_rw [gn,norm_mul,z14,z16 hα_pos.le,mul_pow]
       exact z46 _ _
      simp_rw [hterm,← z24]; ring
     have hp:∑ s,∫ x,V x*‖ψn s x‖^2=α^2*∑ s,∫ x,V x*‖ψτ s x‖^2:=by
      have hterm (s:Fin N → Fin 2) :
        ∫ x,V x*‖ψn s x‖^2=α^2*∫ x,V x*‖ψτ s x‖^2:=by
       have : (fun x=>V x*‖ψn s x‖^2)=fun x=>α^2*(V x*‖ψτ s x‖^2):=by
        funext x; dsimp only [ψn]
        rw [norm_mul,z14,z16 hα_pos.le,mul_pow]; ring
       rw [this,z46]
      simp_rw [hterm,← z24]
     change kinetic ψn+∑ s,∫ x,V x*‖ψn s x‖^2 =
      α^2*(kinetic ψτ+∑ s,∫ x,V x*‖ψτ s x‖^2)
     rw [hk,hp]; ring
    have hα2:α^2=Nτ⁻¹:=by dsimp only [α]; rw [inv_pow,Real.sq_sqrt hNτ_nn]
    have hdiv:E ≤ energy v ψτ / Nτ:=by
     rw [hscale,hα2,inv_mul_eq_div] at hle; exact hle
    have hmul:=(le_div_iff₀ hNpos).mp hdiv
    linarith
  have hb0:(cross_kin+cross_pot).re=0:=hquad Q_a _ hQ_nn
  have hck_eq:cross_kin=(N.factorial:ℂ)*c *
    ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
     ∫ x,star (g s₀ i a x)*(fderiv ℝ φ x (dir i a):ℂ)):=by
   have hspin (σ : Equiv.Perm (Fin N)) (i:Fin N) (a:Fin 3) :
     ∑ s:Fin N → Fin 2,(if s ∘ σ=s₀ then
      ∫ x,star (g s i a x)*(c*((Equiv.Perm.sign σ : ℤ):ℂ) *
       (fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ)) else 0) =
      c*∫ y,star (g s₀ (σ.symm i) a y)*(fderiv ℝ φ y (dir (σ.symm i) a):ℂ):=by
    have huniq:∑ s:Fin N → Fin 2,(if s ∘ σ=s₀ then
      ∫ x,star (g s i a x)*(c*((Equiv.Perm.sign σ : ℤ):ℂ) *
       (fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ)) else 0) =
      ∫ x,star (g (s₀ ∘ σ.symm) i a x)*(c*((Equiv.Perm.sign σ : ℤ):ℂ) *
       (fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ)):=by
     rw [Finset.sum_eq_single (s₀ ∘ σ.symm)]
     ·
      have : (s₀ ∘ σ.symm) ∘ σ=s₀:=by funext k; simp
      simp [this]
     ·
      intro s _ hs
      have hne:s ∘ σ≠s₀:=fun h=>hs (by funext k; simpa using congrFun h (σ.symm k))
      simp [hne]
     · intro h; exact absurd (z21 _) h
    rw [huniq]
    have hchg:=p120 σ.symm (fun x =>
     star (g (s₀ ∘ σ.symm) i a x)*(c*((Equiv.Perm.sign σ : ℤ):ℂ) *
      (fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ)))
    rw [← hchg]
    have hsg_sq:((Equiv.Perm.sign σ.symm:ℤ):ℂ)*((Equiv.Perm.sign σ : ℤ):ℂ)=1:=by
     rw [show σ.symm=σ⁻¹ from rfl,Equiv.Perm.sign_inv]
     rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hae:=p138 hg_mem hg hψ_anti σ.symm s₀ (σ.symm i) a
    have hae':∀ᵐ y:Conf N,
      star (g (s₀ ∘ σ.symm) i a (y ∘ σ.symm)) *
       (c*((Equiv.Perm.sign σ : ℤ):ℂ) *
        (fderiv ℝ φ ((y ∘ σ.symm) ∘ σ) (dir (σ.symm i) a):ℂ)) =
      c*(star (g s₀ (σ.symm i) a y)*(fderiv ℝ φ y (dir (σ.symm i) a):ℂ)):=by
     filter_upwards [hae] with y hy
     have hcomp:(y ∘ σ.symm) ∘ σ=y:=by funext k; simp
     have hidx:(σ.symm).symm (σ.symm i)=i:=by simp
     rw [hidx] at hy
     rw [hy,hcomp,star_mul,show star ((Equiv.Perm.sign σ.symm:ℤ):ℂ) =
       ((Equiv.Perm.sign σ.symm:ℤ):ℂ) by simp]
     linear_combination c*star (g s₀ (σ.symm i) a y) *
      (fderiv ℝ φ y (dir (σ.symm i) a):ℂ)*hsg_sq
    have hcongr:∫ y,star (g (s₀ ∘ σ.symm) i a (y ∘ σ.symm)) *
      (c*((Equiv.Perm.sign σ : ℤ):ℂ) *
       (fderiv ℝ φ ((y ∘ σ.symm) ∘ σ) (dir (σ.symm i) a):ℂ)) =
      ∫ y,c*(star (g s₀ (σ.symm i) a y)*(fderiv ℝ φ y (dir (σ.symm i) a):ℂ)) :=
     z36 hae'
    calc
     ∫ y,_=∫ y,c*(star (g s₀ (σ.symm i) a y)*(fderiv ℝ φ y (dir (σ.symm i) a):ℂ)):=hcongr
     _=c*∫ y,star (g s₀ (σ.symm i) a y)*(fderiv ℝ φ y (dir (σ.symm i) a):ℂ):=z46 _ _
   have hint_t (s:Fin N → Fin 2) (i:Fin N) (a:Fin 3) (σ : Equiv.Perm (Fin N)) :
     Integrable (fun x=>star (g s i a x) *
      (if s ∘ σ=s₀ then c*((Equiv.Perm.sign σ : ℤ):ℂ) *
       (fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ) else 0)):=by
    by_cases hs : s ∘ σ=s₀
    ·
     simp only [hs,↓reduceIte]
     exact p39 (hg_mem s i a)
      (((hdφ_mem (σ.symm i) a).comp_measurePreserving (p14 σ)).const_mul _)
    · simp [hs]
   dsimp only [cross_kin]
   have hstep (s:Fin N → Fin 2) (i:Fin N) (a:Fin 3) :
     ∫ x,star (g s i a x)*gη s i a x =
      ∑ σ : Equiv.Perm (Fin N),(if s ∘ σ=s₀ then
       ∫ x,star (g s i a x)*(c*((Equiv.Perm.sign σ : ℤ):ℂ) *
        (fderiv ℝ φ (x ∘ σ) (dir (σ.symm i) a):ℂ)) else 0):=by
    dsimp only [gη]; simp_rw [z24]
    rw [integral_finsetSum Finset.univ fun σ _=>hint_t s i a σ]
    refine z18 rfl fun σ _=>?_
    split_ifs <;> simp
   simp_rw [hstep]
   calc
    (1 / 2:ℂ)*∑ s,∑ i,∑ a,∑ σ : Equiv.Perm (Fin N),_
    _=(1 / 2:ℂ)*∑ σ : Equiv.Perm (Fin N),∑ i,∑ a,∑ s,_:=by
     congr 1
     rw [Finset.sum_comm]
     refine (z18 rfl fun i _=>?_).trans Finset.sum_comm
     rw [Finset.sum_comm]
     refine (z18 rfl fun a _=>Finset.sum_comm).trans Finset.sum_comm
    _=(1 / 2:ℂ)*∑ σ : Equiv.Perm (Fin N),∑ i,∑ a,
       c*∫ y,star (g s₀ (σ.symm i) a y)*(fderiv ℝ φ y (dir (σ.symm i) a):ℂ):=by
     congr 1; refine z18 rfl fun σ _ =>
      z18 rfl fun i _=>z18 rfl fun a _=>hspin σ i a
    _=(1 / 2:ℂ)*∑ σ : Equiv.Perm (Fin N),
       c*∑ j,∑ a,∫ y,star (g s₀ j a y)*(fderiv ℝ φ y (dir j a):ℂ):=by
     congr 1; refine z18 rfl fun σ _=>?_
     rw [z24]
     have:=Equiv.sum_comp σ.symm (fun j=>∑ a:Fin 3,
      c*∫ y,star (g s₀ j a y)*(fderiv ℝ φ y (dir j a):ℂ))
     simpa [z24] using this
    _=(N.factorial:ℂ)*c *
       ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
        ∫ x,star (g s₀ i a x)*(fderiv ℝ φ x (dir i a):ℂ)):=by
     rw [z60,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
     ring
  have hcp_eq:cross_pot=(N.factorial:ℂ)*c *
    ∫ x,((V x - E:ℝ):ℂ)*star (ψ s₀ x)*(φ x:ℂ):=by
   have hspin (σ : Equiv.Perm (Fin N)) :
     ∑ s:Fin N → Fin 2,(if s ∘ σ=s₀ then
      ∫ x,((V x - E:ℝ):ℂ)*star (ψ s x)*(c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ)) else 0) =
      c*∫ y,((V y - E:ℝ):ℂ)*star (ψ s₀ y)*(φ y:ℂ):=by
    have huniq:∑ s:Fin N → Fin 2,(if s ∘ σ=s₀ then
      ∫ x,((V x - E:ℝ):ℂ)*star (ψ s x)*(c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ)) else 0) =
      ∫ x,((V x - E:ℝ):ℂ)*star (ψ (s₀ ∘ σ.symm) x) *
       (c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ)):=by
     rw [Finset.sum_eq_single (s₀ ∘ σ.symm)]
     ·
      have : (s₀ ∘ σ.symm) ∘ σ=s₀:=by funext k; simp
      simp [this]
     ·
      intro s _ hs
      have hne:s ∘ σ≠s₀:=fun h=>hs (by funext k; simpa using congrFun h (σ.symm k))
      simp [hne]
     · intro h; exact absurd (z21 _) h
    rw [huniq]
    rw [← p120 σ.symm (fun x=>((V x - E:ℝ):ℂ)*star (ψ (s₀ ∘ σ.symm) x) *
      (c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ)))]
    have hsg_sq:((Equiv.Perm.sign σ.symm:ℤ):ℂ)*((Equiv.Perm.sign σ : ℤ):ℂ)=1:=by
     rw [show σ.symm=σ⁻¹ from rfl,Equiv.Perm.sign_inv]
     rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hcongr:∫ y,((V (y ∘ σ.symm) - E:ℝ):ℂ)*star (ψ (s₀ ∘ σ.symm) (y ∘ σ.symm)) *
      (c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ ((y ∘ σ.symm) ∘ σ):ℂ)) =
      ∫ y,c*(((V y - E:ℝ):ℂ)*star (ψ s₀ y)*(φ y:ℂ)):=by
     refine z36 ?_
     filter_upwards [hψ_anti σ.symm s₀] with y hy
     have hcomp:(y ∘ σ.symm) ∘ σ=y:=by funext k; simp
     rw [show V (y ∘ σ.symm)=V y from p225 Z R σ.symm y,hy,hcomp,star_mul,
       show star ((Equiv.Perm.sign σ.symm:ℤ):ℂ) =
        ((Equiv.Perm.sign σ.symm:ℤ):ℂ) by simp]
     linear_combination c*((V y - E:ℝ):ℂ)*star (ψ s₀ y)*(φ y:ℂ)*hsg_sq
    rw [hcongr,z46]
   have hint_t (s:Fin N → Fin 2) (σ : Equiv.Perm (Fin N)) :
     Integrable (fun x=>((V x - E:ℝ):ℂ)*star (ψ s x) *
      (if s ∘ σ=s₀ then c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ) else 0)):=by
    by_cases hs : s ∘ σ=s₀
    ·
     simp only [hs,↓reduceIte]
     have hVψE:MemLp (fun x=>((V x - E:ℝ):ℂ)*ψ s x) 2 :=
      ((hVψ_mem s).sub ((hψ_mem s).const_mul (E:ℂ))).ae_eq
       (z11 fun x=>by change (V x:ℂ)*ψ s x - (E:ℂ)*ψ s x=_; push_cast; ring)
     exact (p39 hVψE
      ((hφ_mem.comp_measurePreserving (p14 σ)).const_mul (c*((Equiv.Perm.sign σ : ℤ):ℂ)))).congr
       (z11 fun x=>by
        change star (((V x - E:ℝ):ℂ)*ψ s x)*(c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ))=_
        rw [star_mul,Complex.star_def,Complex.conj_ofReal]; ring)
    · simp [hs]
   dsimp only [cross_pot]
   have hstep (s:Fin N → Fin 2) :
     ∫ x,((V x - E:ℝ):ℂ)*star (ψ s x)*η s x =
      ∑ σ : Equiv.Perm (Fin N),(if s ∘ σ=s₀ then
       ∫ x,((V x - E:ℝ):ℂ)*star (ψ s x) *
        (c*((Equiv.Perm.sign σ : ℤ):ℂ)*(φ (x ∘ σ):ℂ)) else 0):=by
    dsimp only [η]; simp_rw [z24]
    rw [integral_finsetSum Finset.univ fun σ _=>hint_t s σ]
    refine z18 rfl fun σ _=>?_
    split_ifs <;> simp
   simp_rw [hstep]
   rw [Finset.sum_comm]
   simp_rw [hspin]
   rw [z60,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
   ring
  rw [hck_eq,hcp_eq,← mul_add] at hb0
  exact hb0
 let L:ℂ:=((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
   ∫ x,star (g s₀ i a x)*(fderiv ℝ φ x (dir i a):ℂ)) +
  ∫ x,((V x - E:ℝ):ℂ)*star (ψ s₀ x)*(φ x:ℂ)
 have hfac:(N.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero N
 have hL_re:L.re=0:=by
  have h1:=htest 1
  change ((N.factorial:ℂ)*1*L).re=0 at h1
  rw [mul_one,show (N.factorial:ℂ)=((N.factorial:ℝ):ℂ) by norm_cast,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left hfac
 have hL_im:L.im=0:=by
  have h2:=htest Complex.I
  change ((N.factorial:ℂ)*Complex.I*L).re=0 at h2
  rw [show (N.factorial:ℂ)=((N.factorial:ℝ):ℂ) by norm_cast,
    mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_re,Complex.I_re,Complex.I_im] at h2
  have h3:L.im=0:=by
   have:=(mul_eq_zero.mp h2).resolve_left hfac
   linarith
  exact h3
 have hL_zero:L=0:=Complex.ext hL_re hL_im
 have hstar:=congrArg star hL_zero
 rw [star_zero] at hstar
 have hstar_eq:star L =
   ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
    ∫ x,g s₀ i a x*(fderiv ℝ φ x (dir i a):ℂ)) +
   ∫ x,((V x - E:ℝ):ℂ)*ψ s₀ x*(φ x:ℂ):=by
  dsimp only [L]
  rw [star_add,star_mul,show star (1 / 2:ℂ)=(1 / 2:ℂ) by norm_num,
    star_sum]
  congr 1
  ·
   rw [mul_comm]; congr 1
   refine z18 rfl fun i _=>?_
   rw [star_sum]
   refine z18 rfl fun a _=>?_
   rw [Complex.star_def,← integral_conj]
   refine z36 (z11 fun x=>?_)
   simp
  ·
   rw [Complex.star_def,← integral_conj]
   refine z36 (z11 fun x=>?_)
   simp
 rw [← hstar_eq,hstar]
noncomputable def p255 (ε : ℝ) (y:E3):ℝ:=Real.sqrt (‖y‖^2+ε^2)
noncomputable def p256 (ε : ℝ) (y:E3):ℝ:=1 - Real.exp (-p255 ε y)
noncomputable def p248 (ε : ℝ) (a:Fin 3) (y:E3):ℝ :=
 Real.exp (-p255 ε y)*(y.ofLp a / p255 ε y)
noncomputable def p240 (ε : ℝ) (a:Fin 3) (y:E3):ℝ :=
 Real.exp (-p255 ε y) *
  (1 / p255 ε y - y.ofLp a^2 / p255 ε y^3 - y.ofLp a^2 / p255 ε y^2)
noncomputable def p264 (ε : ℝ) (y:E3):ℝ:=∑ a:Fin 3,p240 ε a y
noncomputable def p249 (y:E3):ℝ:=1 - Real.exp (-‖y‖)
noncomputable def p241 (a:Fin 3) (y:E3):ℝ :=
 if y=0 then 0 else Real.exp (-‖y‖)*(y.ofLp a / ‖y‖)
noncomputable def Wrad (r:ℝ):ℝ :=
 if r=0 then 3 else 2*(1 - Real.exp (-r)) / r+Real.exp (-r)
lemma p226 {ε : ℝ} (hε : 0 < ε) (y:E3):0 < p255 ε y :=
 Real.sqrt_pos.mpr (by positivity)
lemma p173 (ε : ℝ) (y:E3):‖y‖ ≤ p255 ε y:=by
 unfold p255
 calc
  ‖y‖=Real.sqrt (‖y‖^2):=(Real.sqrt_sq (z48 y)).symm
  _ ≤ Real.sqrt (‖y‖^2+ε^2):=Real.sqrt_le_sqrt (by linarith [z49 ε])
lemma p139 (y:E3) (a:Fin 3):|y.ofLp a| ≤ ‖y‖:=by
 have h:(y.ofLp a)^2 ≤ ‖y‖^2:=by
  rw [p230]
  exact Finset.single_le_sum (fun b _=>z49 (y.ofLp b)) (z21 a)
 nlinarith [sq_abs (y.ofLp a),z63 (y.ofLp a),z48 y]
lemma p194 (ε : ℝ) (y:E3):0 ≤ p256 ε y:=by
 unfold p256 p255
 have:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg (‖y‖^2+ε^2))); linarith
lemma p195 (ε : ℝ) (y:E3):p256 ε y ≤ 1:=by
 unfold p256; linarith [z17 (-p255 ε y)]
lemma p174 (y:E3):0 ≤ p249 y:=by
 unfold p249; have:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (z48 y)); linarith
lemma p175 (y:E3):p249 y ≤ 1:=by
 unfold p249; linarith [z17 (-‖y‖)]
lemma p121 {a b:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) :
  |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
 wlog hab:a ≤ b generalizing a b
 · rw [abs_sub_comm,abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
 have he:Real.exp (-b) ≤ Real.exp (-a):=Real.exp_le_exp.mpr (by linarith)
 rw [z62 (sub_nonneg.mpr he),abs_of_nonpos (sub_nonpos.mpr hab),neg_sub]
 have h1:1 - (b - a) ≤ Real.exp (-(b - a)):=by linarith [Real.add_one_le_exp (-(b - a))]
 have h2:Real.exp (-b)=Real.exp (-a)*Real.exp (-(b - a)):=by
  rw [← z52]; congr 1; ring
 have h3:Real.exp (-a) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
 nlinarith [z17 (-a)]
lemma p106 (y z:E3):|p249 y - p249 z| ≤ ‖y - z‖:=by
 unfold p249
 calc
  |(1 - Real.exp (-‖y‖)) - (1 - Real.exp (-‖z‖))|
  _ = |Real.exp (-‖y‖) - Real.exp (-‖z‖)| := by rw [← abs_neg]; congr 1; ring
  _ ≤ |‖y‖ - ‖z‖| := p121 (z48 y) (z48 z)
  _ ≤ ‖y - z‖:=abs_norm_sub_norm_le y z
lemma p107 {ε : ℝ} (hε : 0 < ε) (a:Fin 3) (y:E3) :
  |p248 ε a y| ≤ 1:=by
 unfold p248
 have hp:=p226 hε y
 rw [abs_mul,abs_of_pos (z17 _),abs_div,abs_of_pos hp]
 have h1:Real.exp (-p255 ε y) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
 have h2:|y.ofLp a| / p255 ε y ≤ 1 :=
  (div_le_one hp).mpr ((p139 y a).trans (p173 ε y))
 nlinarith [z17 (-p255 ε y),z66 (z63 (y.ofLp a)) hp.le]
lemma p87 (a:Fin 3) (y:E3):|p241 a y| ≤ 1:=by
 unfold p241
 split_ifs with h
 · norm_num
 ·
  have hp:0 < ‖y‖:=norm_pos_iff.mpr h
  rw [abs_mul,abs_of_pos (z17 _),abs_div,abs_of_pos hp]
  have h1:Real.exp (-‖y‖) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
  have h2:|y.ofLp a| / ‖y‖ ≤ 1:=(div_le_one hp).mpr (p139 y a)
  nlinarith [z17 (-‖y‖),z66 (z63 (y.ofLp a)) hp.le]
lemma p227 {r:ℝ} (hr:0 ≤ r):0 ≤ Wrad r:=by
 unfold Wrad
 split_ifs with h
 · norm_num
 ·
  have hp:0 < r:=lt_of_le_of_ne hr (Ne.symm h)
  have h1:Real.exp (-r) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
  positivity
lemma p209 {r:ℝ} (hr:0 ≤ r):Wrad r ≤ 3:=by
 unfold Wrad
 split_ifs with h
 · norm_num
 ·
  have hp:0 < r:=lt_of_le_of_ne hr (Ne.symm h)
  have h1:1 - r ≤ Real.exp (-r):=by linarith [Real.add_one_le_exp (-r)]
  have h2:(1 - Real.exp (-r)) / r ≤ 1:=(div_le_one hp).mpr (by linarith)
  have h3:Real.exp (-r) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
  rw [mul_div_assoc]; linarith
lemma p242 {ε : ℝ} (hε : 0 < ε) (y:E3) :
  p264 ε y=Real.exp (-p255 ε y) *
   (2 / p255 ε y+ε^2 / p255 ε y^3 - (1 - ε^2 / p255 ε y^2)):=by
 unfold p264 p240
 rw [← z24]
 congr 1
 rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,z60,Finset.card_fin,
   nsmul_eq_mul,← Finset.sum_div,← Finset.sum_div,← p230]
 have hp:=p226 hε y
 have hr2:p255 ε y^2=‖y‖^2+ε^2:=Real.sq_sqrt (by positivity)
 have hnorm2:‖y‖^2=p255 ε y^2 - ε^2:=by linarith
 rw [hnorm2]
 field_simp [hp.ne']
 ring
lemma p210 {ε : ℝ} (hε : 0 < ε) {y:E3} (hy:y≠0) :
  |p264 ε y| ≤ 3 / ‖y‖+1:=by
 rw [p242 hε y,abs_mul,abs_of_pos (z17 _)]
 have hp:=p226 hε y
 have hn:0 < ‖y‖:=norm_pos_iff.mpr hy
 have hle:‖y‖ ≤ p255 ε y:=p173 ε y
 have hr2:ε^2 ≤ p255 ε y^2:=by
  rw [p255,Real.sq_sqrt (by positivity)]; linarith [z49 ‖y‖]
 have ht1:0 ≤ 2 / p255 ε y:=by positivity
 have ht2:0 ≤ ε^2 / p255 ε y^3:=by positivity
 have ht3:0 ≤ 1 - ε^2 / p255 ε y^2:=by
  have : ε^2 / p255 ε y^2 ≤ 1:=(div_le_one (pow_pos hp 2)).mpr hr2
  linarith
 have hsum_le:2 / p255 ε y+ε^2 / p255 ε y^3 ≤ 3 / ‖y‖:=by
  have h1:2 / p255 ε y ≤ 2 / ‖y‖:=by gcongr
  have h2:ε^2 / p255 ε y^3 ≤ 1 / p255 ε y:=by
   rw [div_le_div_iff₀ (pow_pos hp 3) hp]
   nlinarith
  have h3:1 / p255 ε y ≤ 1 / ‖y‖:=by gcongr
  have hsum:2 / ‖y‖+1 / ‖y‖=3 / ‖y‖:=by ring
  linarith
 have habs:|2 / p255 ε y+ε^2 / p255 ε y^3 - (1 - ε^2 / p255 ε y^2)| ≤
   3 / ‖y‖+1:=by
  rw [abs_le]; constructor <;> linarith [show ε^2 / p255 ε y^2 ≥ 0 by positivity]
 have hexp:Real.exp (-p255 ε y) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
 nlinarith [z17 (-p255 ε y),z63 (2 / p255 ε y+ε^2 / p255 ε y^3 - (1 - ε^2 / p255 ε y^2))]
lemma p153 {ε : ℝ} (hε : 0 < ε):ContDiff ℝ 1 (p255 ε):=by
 have hsq:ContDiff ℝ 1 (fun y:E3=>‖y‖^2+ε^2):=by
  have heq:(fun y:E3=>‖y‖^2+ε^2)=fun y:E3=>(∑ a:Fin 3,(y.ofLp a)^2)+ε^2:=by
   funext y; rw [p230]
  rw [heq]
  exact (z61 fun a _=>(p144 a).pow 2).add (contDiff_const (c:=ε^2))
 exact hsq.sqrt fun y=>by positivity
lemma p56 {ε : ℝ} (hε : 0 < ε) (y:E3) (a:Fin 3) :
  HasDerivAt (fun s:ℝ=>p255 ε (y+s • EuclideanSpace.single a (1:ℝ)))
   (y.ofLp a / p255 ε y) 0:=by
 have hsq:HasDerivAt (fun s:ℝ=>‖y+s • EuclideanSpace.single a (1:ℝ)‖^2+ε^2)
   (2*y.ofLp a) 0:=by
  have heq:(fun s:ℝ=>‖y+s • EuclideanSpace.single a (1:ℝ)‖^2+ε^2) =
    fun s:ℝ=>(∑ b:Fin 3,(y.ofLp b+s*(if b=a then 1 else 0))^2)+ε^2:=by
   funext s; rw [p230]; congr 1
   refine z18 rfl fun b _=>?_
   congr 1; simp
  rw [heq]
  have hsum:HasDerivAt (fun s:ℝ=>∑ b:Fin 3,(y.ofLp b+s*(if b=a then 1 else 0))^2)
    (∑ b:Fin 3,2*(y.ofLp b+0*(if b=a then 1 else 0))*(if b=a then 1 else 0)) 0:=by
   refine z59 fun b _=>?_
   have hl:HasDerivAt (fun s:ℝ=>y.ofLp b+s*(if b=a then 1 else 0))
     (if b=a then 1 else 0) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (if b=a then (1:ℝ) else 0)).const_add (y.ofLp b)
   exact (hl.pow 2).congr_deriv (by ring)
  exact (hsum.add_const (ε^2)).congr_deriv (by simp)
 have hne:‖y+(0:ℝ) • EuclideanSpace.single a (1:ℝ)‖^2+ε^2≠0:=by
  simp only [zero_smul,add_zero]; positivity
 exact (hsq.sqrt hne).congr_deriv (by
  simp only [zero_smul,add_zero]
  change 2*y.ofLp a / (2*p255 ε y)=y.ofLp a / p255 ε y
  field_simp [(p226 hε y).ne'])
lemma p154 {ε : ℝ} (hε : 0 < ε):ContDiff ℝ 1 (p256 ε) :=
 contDiff_const.sub (Real.contDiff_exp.comp (p153 hε).neg)
lemma p140 {ε : ℝ} (hε : 0 < ε) (a:Fin 3):ContDiff ℝ 1 (p248 ε a) :=
 (Real.contDiff_exp.comp (p153 hε).neg).mul
  ((p144 a).div (p153 hε) fun y=>(p226 hε y).ne')
lemma p122 {ε : ℝ} (hε : 0 < ε) (y:E3) (a:Fin 3) :
  fderiv ℝ (p256 ε) y (EuclideanSpace.single a 1)=p248 ε a y:=by
 have hl:=p64 ((p154 hε).differentiable z50 y)
  (EuclideanSpace.single a 1)
 have hr:HasDerivAt (fun s:ℝ=>p256 ε (y+s • EuclideanSpace.single a 1))
   (p248 ε a y) 0:=by
  have h1:=((p56 hε y a).neg.exp).const_sub 1
  exact h1.congr_deriv (by
   change -(Real.exp (-p255 ε (y+(0:ℝ) • EuclideanSpace.single a 1))*-(y.ofLp a / p255 ε y))=p248 ε a y
   simp only [zero_smul,add_zero]; unfold p248; ring)
 exact hl.unique hr
lemma p108 {ε : ℝ} (hε : 0 < ε) (y:E3) (a:Fin 3) :
  fderiv ℝ (p248 ε a) y (EuclideanSpace.single a 1)=p240 ε a y:=by
 have hl:=p64 ((p140 hε a).differentiable z50 y)
  (EuclideanSpace.single a 1)
 have hr_n:=p56 hε y a
 have hr_e:HasDerivAt (fun s:ℝ=>Real.exp (-p255 ε (y+s • EuclideanSpace.single a 1)))
   (-(Real.exp (-p255 ε y)*(y.ofLp a / p255 ε y))) 0 :=
  (hr_n.neg.exp).congr_deriv (by
   change Real.exp (-p255 ε (y+(0:ℝ) • EuclideanSpace.single a 1))*-(y.ofLp a / p255 ε y)=_
   simp only [zero_smul,add_zero]; ring)
 have hr_c:HasDerivAt (fun s:ℝ=>(y+s • EuclideanSpace.single a (1:ℝ)).ofLp a) 1 0:=by
  have heq:(fun s:ℝ=>(y+s • EuclideanSpace.single a (1:ℝ)).ofLp a)=fun s=>y.ofLp a+s:=by
   funext s; simp
  rw [heq]; exact (hasDerivAt_id (0:ℝ)).const_add (y.ofLp a)
 have hr_q:=hr_c.div hr_n (by simpa using (p226 hε y).ne')
 have hr:=hr_e.mul hr_q
 have hd_eq:(-(Real.exp (-p255 ε y)*(y.ofLp a / p255 ε y))) *
    ((y+(0:ℝ) • EuclideanSpace.single a 1).ofLp a / p255 ε (y+(0:ℝ) • EuclideanSpace.single a 1)) +
   Real.exp (-p255 ε (y+(0:ℝ) • EuclideanSpace.single a 1)) *
    ((1*p255 ε (y+(0:ℝ) • EuclideanSpace.single a 1) -
     (y+(0:ℝ) • EuclideanSpace.single a 1).ofLp a*(y.ofLp a / p255 ε y)) /
     p255 ε (y+(0:ℝ) • EuclideanSpace.single a 1)^2) =
   p240 ε a y:=by
  simp only [zero_smul,add_zero]; unfold p240
  field_simp [(p226 hε y).ne']; ring
 exact hl.unique (hr.congr_deriv hd_eq)
lemma p176 (y:E3) :
  Tendsto (fun k:ℕ=>p255 (1 / ((k:ℝ)+1)) y) atTop (𝓝 ‖y‖):=by
 have h0:Tendsto (fun k:ℕ=>‖y‖^2+(1 / ((k:ℝ)+1))^2) atTop (𝓝 (‖y‖^2)):=by
  simpa using z44.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2)
 have h1:=Real.continuous_sqrt.continuousAt.tendsto.comp h0
 change Tendsto (fun k:ℕ=>p255 (1 / ((k:ℝ)+1)) y) atTop (𝓝 (Real.sqrt (‖y‖^2))) at h1
 rwa [Real.sqrt_sq (z48 y)] at h1
lemma p177 (y:E3) :
  Tendsto (fun k:ℕ=>p256 (1 / ((k:ℝ)+1)) y) atTop (𝓝 (p249 y)) :=
 z44.sub (z15.continuousAt.tendsto.comp (p176 y).neg)
lemma p155 {y:E3} (hy:y≠0) (a:Fin 3) :
  Tendsto (fun k:ℕ=>p248 (1 / ((k:ℝ)+1)) a y) atTop (𝓝 (p241 a y)):=by
 unfold p248 p241
 simp only [hy,↓reduceIte]
 exact (z15.continuousAt.tendsto.comp (p176 y).neg).mul
  (z44.div (p176 y) (norm_ne_zero_iff.mpr hy))
lemma p196 {y:E3} (hy:y≠0) :
  Tendsto (fun k:ℕ=>p264 (1 / ((k:ℝ)+1)) y) atTop (𝓝 (2 / ‖y‖ - Wrad ‖y‖)):=by
 have hn:‖y‖≠0:=norm_ne_zero_iff.mpr hy
 have hε0:Tendsto (fun k:ℕ=>(1 / ((k:ℝ)+1))^2) atTop (𝓝 0):=by
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2
 have ht1:Tendsto (fun k:ℕ=>2 / p255 (1 / ((k:ℝ)+1)) y) atTop (𝓝 (2 / ‖y‖)) :=
  (z44 (x:=(2:ℝ))).div (p176 y) hn
 have ht2:Tendsto (fun k:ℕ=>(1 / ((k:ℝ)+1))^2 / p255 (1 / ((k:ℝ)+1)) y^3) atTop (𝓝 0):=by
  have h:=Filter.Tendsto.div hε0 ((p176 y).pow 3) (pow_ne_zero 3 hn)
  have h':Tendsto (fun k:ℕ=>(1 / ((k:ℝ)+1))^2 / p255 (1 / ((k:ℝ)+1)) y^3) atTop (𝓝 (0 / ‖y‖^3)):=h
  rwa [zero_div] at h'
 have ht3:Tendsto (fun k:ℕ=>1 - (1 / ((k:ℝ)+1))^2 / p255 (1 / ((k:ℝ)+1)) y^2) atTop (𝓝 1):=by
  have h:=Filter.Tendsto.div hε0 ((p176 y).pow 2) (pow_ne_zero 2 hn)
  have h':Tendsto (fun k:ℕ=>(1 / ((k:ℝ)+1))^2 / p255 (1 / ((k:ℝ)+1)) y^2) atTop (𝓝 (0 / ‖y‖^2)):=h
  rw [zero_div] at h'
  simpa only [sub_zero] using (z44 (x:=(1:ℝ))).sub h'
 have hlim:=(z15.continuousAt.tendsto.comp (p176 y).neg).mul
  ((ht1.add ht2).sub ht3)
 have heq:Real.exp (-‖y‖)*(2 / ‖y‖+0 - 1)=2 / ‖y‖ - Wrad ‖y‖:=by
  unfold Wrad; simp only [hn,↓reduceIte]; field_simp [hn]; ring
 exact (hlim.congr fun k=>(p242 (by positivity) y).symm).trans (by rw [heq])
noncomputable def p257 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (ε : ℝ) (x:Conf N):ℝ :=
 -∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*p256 ε (x i - R k) +
  (1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,if i < j then p256 ε (x i - x j) else 0
noncomputable def p250 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (ε : ℝ)
  (i:Fin N) (a:Fin 3) (x:Conf N):ℝ :=
 -∑ k:Fin M,(Z k:ℝ)*p248 ε a (x i - R k) +
  (1 / 2:ℝ)*∑ j:Fin N,(if i < j then p248 ε a (x i - x j) else 0) -
  (1 / 2:ℝ)*∑ j:Fin N,(if j < i then p248 ε a (x j - x i) else 0)
noncomputable def p243 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (ε : ℝ)
  (i:Fin N) (a:Fin 3) (x:Conf N):ℝ :=
 -∑ k:Fin M,(Z k:ℝ)*p240 ε a (x i - R k) +
  (1 / 2:ℝ)*∑ j:Fin N,(if i≠j then p240 ε a (x i - x j) else 0)
noncomputable def p251 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (x:Conf N):ℝ :=
 -∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*p249 (x i - R k) +
  (1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,if i < j then p249 (x i - x j) else 0
noncomputable def p244 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  (i:Fin N) (a:Fin 3) (x:Conf N):ℝ :=
 -∑ k:Fin M,(Z k:ℝ)*p241 a (x i - R k) +
  (1 / 2:ℝ)*∑ j:Fin N,(if i < j then p241 a (x i - x j) else 0) -
  (1 / 2:ℝ)*∑ j:Fin N,(if j < i then p241 a (x j - x i) else 0)
noncomputable def Wbdd {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (x:Conf N):ℝ :=
 -(1 / 2:ℝ)*∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*Wrad ‖x i - R k‖ +
  (1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,if i < j then Wrad ‖x i - x j‖ else 0
noncomputable def p219 {M:ℕ} (Z:Fin M→ℕ) (N:ℕ):ℝ :=
 (N:ℝ)*(∑ k:Fin M,(Z k:ℝ))+(1 / 2:ℝ)*(N:ℝ)^2
noncomputable def p211 {M:ℕ} (Z:Fin M→ℕ) (N:ℕ):ℝ :=
 (∑ k:Fin M,(Z k:ℝ))+(N:ℝ)
lemma p197 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (ε : ℝ) (x:Conf N) :
  |p257 Z R ε x| ≤ p219 Z N:=by
 unfold p257 p219
 have h1:|∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*p256 ε (x i - R k)| ≤
   (N:ℝ)*∑ k:Fin M,(Z k:ℝ):=by
  calc
   _ ≤ ∑ i:Fin N,∑ k:Fin M,|(Z k:ℝ)*p256 ε (x i - R k)| :=
     (z20 _ _).trans
      (z19 fun _ _=>z20 _ _)
   _ ≤ ∑ _i:Fin N,∑ k:Fin M,(Z k:ℝ):=by
    refine z19 fun i _=>z19 fun k _=>?_
    rw [abs_mul,z62 (Nat.cast_nonneg _),z62 (p194 _ _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (p195 _ _)
   _=_:=by simp
 have h2:|∑ i:Fin N,∑ j:Fin N,if i < j then p256 ε (x i - x j) else 0| ≤ (N:ℝ)^2:=by
  calc
   _ ≤ ∑ i:Fin N,∑ j:Fin N,|if i < j then p256 ε (x i - x j) else 0| :=
     (z20 _ _).trans
      (z19 fun _ _=>z20 _ _)
   _ ≤ ∑ _i:Fin N,∑ _j:Fin N,(1:ℝ):=by
    refine z19 fun i _=>z19 fun j _=>?_
    split_ifs
    · rw [z62 (p194 _ _)]; exact p195 _ _
    · norm_num
   _=_:=by simp [sq]
 rw [show -∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*p256 ε (x i - R k) +
    (1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,(if i < j then p256 ε (x i - x j) else 0) =
   (1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,(if i < j then p256 ε (x i - x j) else 0) +
    (-∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*p256 ε (x i - R k)) by ring]
 calc
  _ ≤ |(1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,(if i < j then p256 ε (x i - x j) else 0)| +
     |-∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*p256 ε (x i - R k)| := abs_add_le _ _
  _ ≤ (1 / 2:ℝ)*(N:ℝ)^2+(N:ℝ)*∑ k:Fin M,(Z k:ℝ):=by
   rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2),abs_neg]; linarith
  _=_:=by ring
lemma p178 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (x:Conf N) :
  |p251 Z R x| ≤ p219 Z N:=by
 unfold p251 p219
 have h1:|∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*p249 (x i - R k)| ≤
   (N:ℝ)*∑ k:Fin M,(Z k:ℝ):=by
  calc
   _ ≤ ∑ i:Fin N,∑ k:Fin M,|(Z k:ℝ)*p249 (x i - R k)| :=
     (z20 _ _).trans
      (z19 fun _ _=>z20 _ _)
   _ ≤ ∑ _i:Fin N,∑ k:Fin M,(Z k:ℝ):=by
    refine z19 fun i _=>z19 fun k _=>?_
    rw [abs_mul,z62 (Nat.cast_nonneg _),z62 (p174 _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (p175 _)
   _=_:=by simp
 have h2:|∑ i:Fin N,∑ j:Fin N,if i < j then p249 (x i - x j) else 0| ≤ (N:ℝ)^2:=by
  calc
   _ ≤ ∑ i:Fin N,∑ j:Fin N,|if i < j then p249 (x i - x j) else 0| :=
     (z20 _ _).trans
      (z19 fun _ _=>z20 _ _)
   _ ≤ ∑ _i:Fin N,∑ _j:Fin N,(1:ℝ):=by
    refine z19 fun i _=>z19 fun j _=>?_
    split_ifs
    · rw [z62 (p174 _)]; exact p175 _
    · norm_num
   _=_:=by simp [sq]
 calc
  _ ≤ |-∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*p249 (x i - R k)| +
     |(1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,(if i < j then p249 (x i - x j) else 0)| := abs_add_le _ _
  _ ≤ _:=by rw [abs_neg,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]; linarith
lemma p29 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  (i:Fin N) (x:Conf N) (z:E3) :
  |p251 Z R (Function.update x i z) - p251 Z R x| ≤
   p211 Z N*‖z - x i‖:=by
 unfold p251 p211
 have h1:|(-∑ j:Fin N,∑ k:Fin M,(Z k:ℝ)*p249 (Function.update x i z j - R k)) -
   (-∑ j:Fin N,∑ k:Fin M,(Z k:ℝ)*p249 (x j - R k))| ≤
   (∑ k:Fin M,(Z k:ℝ))*‖z - x i‖:=by
  rw [neg_sub_neg,← Finset.sum_sub_distrib]
  have hzero (j:Fin N) (hj:j≠i) :
    (∑ k:Fin M,(Z k:ℝ)*p249 (x j - R k)) -
     (∑ k:Fin M,(Z k:ℝ)*p249 (Function.update x i z j - R k))=0:=by
   simp [Function.update_of_ne hj]
  rw [Finset.sum_eq_single i (fun j _ hj=>hzero j hj) (fun h=>absurd (z21 i) h)]
  simp only [Function.update_self,← Finset.sum_sub_distrib,← mul_sub]
  calc
   _ ≤ ∑ k:Fin M,|(Z k:ℝ)*(p249 (x i - R k) - p249 (z - R k))| :=
     z20 _ _
   _ ≤ ∑ k:Fin M,(Z k:ℝ)*‖z - x i‖:=by
    refine z19 fun k _=>?_
    rw [abs_mul,z62 (Nat.cast_nonneg _)]
    refine z34 ?_ (Nat.cast_nonneg _)
    simpa [sub_sub_sub_cancel_right,norm_sub_rev] using p106 (x i - R k) (z - R k)
   _=_:=(Finset.sum_mul _ _ _).symm
 have h2:|(1 / 2:ℝ)*(∑ p:Fin N,∑ q:Fin N,
    if p < q then p249 (Function.update x i z p - Function.update x i z q) else 0) -
   (1 / 2:ℝ)*(∑ p:Fin N,∑ q:Fin N,
    if p < q then p249 (x p - x q) else 0)| ≤ (N:ℝ)*‖z - x i‖:=by
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
  have hsum_le:|∑ p:Fin N,((∑ q:Fin N,if p < q then p249 (Function.update x i z p - Function.update x i z q) else 0) -
    (∑ q:Fin N,if p < q then p249 (x p - x q) else 0))| ≤ 2*(N:ℝ)*‖z - x i‖:=by
   simp_rw [← Finset.sum_sub_distrib]
   calc
    _ ≤ ∑ p:Fin N,∑ q:Fin N,
      |(if p < q then p249 (Function.update x i z p - Function.update x i z q) else 0) -
       (if p < q then p249 (x p - x q) else 0)| :=
      (z20 _ _).trans
       (z19 fun _ _=>z20 _ _)
    _ ≤ ∑ p:Fin N,∑ q:Fin N,
      ((if p=i then ‖z - x i‖ else 0)+(if q=i then ‖z - x i‖ else 0)):=by
     refine z19 fun p _=>z19 fun q _=>?_
     by_cases hpq : p < q
     ·
      simp only [hpq,↓reduceIte]
      by_cases hp : p=i
      ·
       subst hp
       have hq:q≠p:=ne_of_gt hpq
       simp only [↓reduceIte,hq,add_zero,Function.update_self,Function.update_of_ne hq]
       simpa [sub_sub_sub_cancel_right] using p106 (z - x q) (x p - x q)
      ·
       by_cases hq:q=i
       ·
        subst hq
        simp only [hp,↓reduceIte,zero_add,Function.update_self,Function.update_of_ne hp]
        simpa [sub_sub_sub_cancel_left,norm_sub_rev] using p106 (x p - z) (x p - x q)
       · simp [hp,hq]
     ·
      simp only [hpq,↓reduceIte,sub_self,abs_zero]
      split_ifs <;> linarith [z48 (z - x i)]
    _=2*(N:ℝ)*‖z - x i‖:=by
     simp_rw [Finset.sum_add_distrib,Finset.sum_ite_eq',z21,ite_true,
      z60,Finset.card_fin,nsmul_eq_mul]
     have hite:(∑ p:Fin N,(N:ℝ)*(if p=i then ‖z - x i‖ else 0))=(N:ℝ)*‖z - x i‖:=by
      rw [← z24,Finset.sum_ite_eq',if_pos (z21 i)]
     rw [hite]; ring
  linarith
 have hsplit:(-∑ j:Fin N,∑ k:Fin M,(Z k:ℝ)*p249 (Function.update x i z j - R k) +
    (1 / 2:ℝ)*∑ p:Fin N,∑ q:Fin N,if p < q then p249 (Function.update x i z p - Function.update x i z q) else 0) -
   (-∑ j:Fin N,∑ k:Fin M,(Z k:ℝ)*p249 (x j - R k) +
    (1 / 2:ℝ)*∑ p:Fin N,∑ q:Fin N,if p < q then p249 (x p - x q) else 0) =
   ((-∑ j:Fin N,∑ k:Fin M,(Z k:ℝ)*p249 (Function.update x i z j - R k)) -
    (-∑ j:Fin N,∑ k:Fin M,(Z k:ℝ)*p249 (x j - R k))) +
   ((1 / 2:ℝ)*(∑ p:Fin N,∑ q:Fin N,if p < q then p249 (Function.update x i z p - Function.update x i z q) else 0) -
    (1 / 2:ℝ)*(∑ p:Fin N,∑ q:Fin N,if p < q then p249 (x p - x q) else 0)):=by ring
 rw [hsplit]
 exact (abs_add_le _ _).trans (by linarith)
lemma p179 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) {ε : ℝ} (hε : 0 < ε)
  (i:Fin N) (a:Fin 3) (x:Conf N) :
  |p250 Z R ε i a x| ≤ p211 Z N:=by
 unfold p250 p211
 have h1:|-∑ k:Fin M,(Z k:ℝ)*p248 ε a (x i - R k)| ≤ ∑ k:Fin M,(Z k:ℝ):=by
  rw [abs_neg]
  refine (z20 _ _).trans (z19 fun k _=>?_)
  rw [abs_mul,z62 (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (p107 hε a _)
 have h2:|(1 / 2:ℝ)*∑ j:Fin N,(if i < j then p248 ε a (x i - x j) else 0)| ≤ (1 / 2:ℝ)*N:=by
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
  refine z34 ?_ (by norm_num)
  refine (z20 _ _).trans ?_
  calc
   _ ≤ ∑ _j:Fin N,(1:ℝ):=z19 fun j _=>by
     by_cases h : i < j
     · simp only [h,↓reduceIte]; exact p107 hε a _
     · simp only [h,↓reduceIte]; norm_num
   _=_:=by simp
 have h3:|(1 / 2:ℝ)*∑ j:Fin N,(if j < i then p248 ε a (x j - x i) else 0)| ≤ (1 / 2:ℝ)*N:=by
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
  refine z34 ?_ (by norm_num)
  refine (z20 _ _).trans ?_
  calc
   _ ≤ ∑ _j:Fin N,(1:ℝ):=z19 fun j _=>by
     by_cases h : j < i
     · simp only [h,↓reduceIte]; exact p107 hε a _
     · simp only [h,↓reduceIte]; norm_num
   _=_:=by simp
 calc
  _ ≤ |-∑ k:Fin M,(Z k:ℝ)*p248 ε a (x i - R k) +
      (1 / 2:ℝ)*∑ j:Fin N,(if i < j then p248 ε a (x i - x j) else 0)| +
     |(1 / 2:ℝ)*∑ j:Fin N,(if j < i then p248 ε a (x j - x i) else 0)| := abs_sub _ _
  _ ≤ _:=by
   have ha:=abs_add_le (-∑ k:Fin M,(Z k:ℝ)*p248 ε a (x i - R k))
    ((1 / 2:ℝ)*∑ j:Fin N,(if i < j then p248 ε a (x i - x j) else 0))
   linarith
lemma p156 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  (i:Fin N) (a:Fin 3) (x:Conf N) :
  |p244 Z R i a x| ≤ p211 Z N:=by
 unfold p244 p211
 have h1:|-∑ k:Fin M,(Z k:ℝ)*p241 a (x i - R k)| ≤ ∑ k:Fin M,(Z k:ℝ):=by
  rw [abs_neg]
  refine (z20 _ _).trans (z19 fun k _=>?_)
  rw [abs_mul,z62 (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (p87 a _)
 have h2:|(1 / 2:ℝ)*∑ j:Fin N,(if i < j then p241 a (x i - x j) else 0)| ≤ (1 / 2:ℝ)*N:=by
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
  refine z34 ?_ (by norm_num)
  refine (z20 _ _).trans ?_
  calc
   _ ≤ ∑ _j:Fin N,(1:ℝ):=z19 fun j _=>by
     by_cases h : i < j
     · simp only [h,↓reduceIte]; exact p87 a _
     · simp only [h,↓reduceIte]; norm_num
   _=_:=by simp
 have h3:|(1 / 2:ℝ)*∑ j:Fin N,(if j < i then p241 a (x j - x i) else 0)| ≤ (1 / 2:ℝ)*N:=by
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
  refine z34 ?_ (by norm_num)
  refine (z20 _ _).trans ?_
  calc
   _ ≤ ∑ _j:Fin N,(1:ℝ):=z19 fun j _=>by
     by_cases h : j < i
     · simp only [h,↓reduceIte]; exact p87 a _
     · simp only [h,↓reduceIte]; norm_num
   _=_:=by simp
 calc
  _ ≤ |-∑ k:Fin M,(Z k:ℝ)*p241 a (x i - R k) +
      (1 / 2:ℝ)*∑ j:Fin N,(if i < j then p241 a (x i - x j) else 0)| +
     |(1 / 2:ℝ)*∑ j:Fin N,(if j < i then p241 a (x j - x i) else 0)| := abs_sub _ _
  _ ≤ _:=by
   have ha:=abs_add_le (-∑ k:Fin M,(Z k:ℝ)*p241 a (x i - R k))
    ((1 / 2:ℝ)*∑ j:Fin N,(if i < j then p241 a (x i - x j) else 0))
   linarith
lemma p228 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (x:Conf N) :
  |Wbdd Z R x| ≤ 3*p219 Z N:=by
 unfold Wbdd p219
 have h1:|-(1 / 2:ℝ)*∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*Wrad ‖x i - R k‖| ≤
   (3 / 2:ℝ)*(N:ℝ)*∑ k:Fin M,(Z k:ℝ):=by
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
  have hs:|∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*Wrad ‖x i - R k‖| ≤
    3*(N:ℝ)*∑ k:Fin M,(Z k:ℝ):=by
   calc
    _ ≤ ∑ i:Fin N,∑ k:Fin M,|(Z k:ℝ)*Wrad ‖x i - R k‖| :=
      (z20 _ _).trans
       (z19 fun _ _=>z20 _ _)
    _ ≤ ∑ _i:Fin N,∑ k:Fin M,(Z k:ℝ)*3:=by
     refine z19 fun i _=>z19 fun k _=>?_
     rw [abs_mul,z62 (Nat.cast_nonneg _),z62 (p227 (z48 _))]
     exact z34 (p209 (z48 _)) (Nat.cast_nonneg _)
    _=_:=by simp [← Finset.sum_mul]; ring
  linarith
 have h2:|(1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,if i < j then Wrad ‖x i - x j‖ else 0| ≤
   (3 / 2:ℝ)*(N:ℝ)^2:=by
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
  have hs:|∑ i:Fin N,∑ j:Fin N,if i < j then Wrad ‖x i - x j‖ else 0| ≤
    3*(N:ℝ)^2:=by
   calc
    _ ≤ ∑ i:Fin N,∑ j:Fin N,|if i < j then Wrad ‖x i - x j‖ else 0| :=
      (z20 _ _).trans
       (z19 fun _ _=>z20 _ _)
    _ ≤ ∑ _i:Fin N,∑ _j:Fin N,(3:ℝ):=by
     refine z19 fun i _=>z19 fun j _=>?_
     split_ifs
     · rw [z62 (p227 (z48 _))]; exact p209 (z48 _)
     · norm_num
    _=_:=by simp [sq]; ring
  linarith
 exact (abs_add_le _ _).trans (by
  have hnn:0 ≤ (N:ℝ)*∑ k:Fin M,(Z k:ℝ):=by
   exact z65 (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _)
  linarith)
lemma p157 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) {ε : ℝ} (hε : 0 < ε) :
  ContDiff ℝ 1 (p257 (N:=N) Z R ε):=by
 unfold p257
 refine (ContDiff.neg (z61 fun i _=>z61 fun k _ =>
  contDiff_const.mul ((p154 hε).comp ((contDiff_apply ℝ E3 i).sub contDiff_const)))).add
  (contDiff_const.mul (z61 fun i _=>z61 fun j _=>?_))
 split_ifs
 · exact (p154 hε).comp ((contDiff_apply ℝ E3 i).sub (contDiff_apply ℝ E3 j))
 · exact contDiff_const
lemma p141 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) {ε : ℝ} (hε : 0 < ε)
  (i:Fin N) (a:Fin 3) :
  ContDiff ℝ 1 (p250 (N:=N) Z R ε i a):=by
 unfold p250
 refine ((ContDiff.neg (z61 fun k _ =>
  contDiff_const.mul ((p140 hε a).comp ((contDiff_apply ℝ E3 i).sub contDiff_const)))).add
  (contDiff_const.mul (z61 fun j _=>?_))).sub
  (contDiff_const.mul (z61 fun j _=>?_))
 ·
  split_ifs
  · exact (p140 hε a).comp ((contDiff_apply ℝ E3 i).sub (contDiff_apply ℝ E3 j))
  · exact contDiff_const
 ·
  split_ifs
  · exact (p140 hε a).comp ((contDiff_apply ℝ E3 j).sub (contDiff_apply ℝ E3 i))
  · exact contDiff_const
lemma p123 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) {ε : ℝ} (hε : 0 < ε)
  (x:Conf N) (i:Fin N) (a:Fin 3) :
  fderiv ℝ (p257 Z R ε) x (dir i a)=p250 Z R ε i a x:=by
 have hl:=p64 ((p157 Z R hε).differentiable z50 x) (dir i a)
 have hterm_n (p:Fin N) (k:Fin M) :
   HasDerivAt (fun s:ℝ=>(Z k:ℝ)*p256 ε ((x+s • dir i a) p - R k))
    (if p=i then (Z k:ℝ)*p248 ε a (x i - R k) else 0) 0:=by
  by_cases hp : p=i
  ·
   subst hp
   simp only [↓reduceIte]
   have harg:(fun s:ℝ=>(Z k:ℝ)*p256 ε ((x+s • dir p a) p - R k)) =
     fun s:ℝ=>(Z k:ℝ)*p256 ε ((x p - R k)+s • EuclideanSpace.single a (1:ℝ)):=by
    funext s; congr 2; simp [dir]; abel
   rw [harg]
   have hd:=(p64
    ((p154 hε).differentiable z50 (x p - R k))
    (EuclideanSpace.single a 1)).const_mul (Z k:ℝ)
   rwa [p122 hε] at hd
  ·
   simp only [hp,↓reduceIte]
   have harg:(fun s:ℝ=>(Z k:ℝ)*p256 ε ((x+s • dir i a) p - R k)) =
     fun _=>(Z k:ℝ)*p256 ε (x p - R k):=by
    funext s; simp [dir,Pi.single_eq_of_ne hp]
   rw [harg]; exact hasDerivAt_const (0:ℝ) _
 have hterm_p (p q:Fin N) :
   HasDerivAt (fun s:ℝ=>if p < q then p256 ε ((x+s • dir i a) p - (x+s • dir i a) q) else 0)
    ((if i < q then (if p=i then p248 ε a (x i - x q) else 0) else 0) -
     (if p < i then (if q=i then p248 ε a (x p - x i) else 0) else 0)) 0:=by
  by_cases hpq : p < q
  ·
   simp only [hpq,↓reduceIte]
   by_cases hp : p=i
   ·
    subst hp
    have hq:q≠p:=ne_of_gt hpq
    simp only [hpq,↓reduceIte,hq]
    have harg:(fun s:ℝ=>p256 ε ((x+s • dir p a) p - (x+s • dir p a) q)) =
      fun s:ℝ=>p256 ε ((x p - x q)+s • EuclideanSpace.single a (1:ℝ)):=by
     funext s; congr 1; simp [dir,Pi.single_eq_of_ne hq]; abel
    rw [harg]
    have hd:=p64
     ((p154 hε).differentiable z50 (x p - x q))
     (EuclideanSpace.single a 1)
    rw [p122 hε] at hd
    exact hd.congr_deriv (by simp)
   ·
    by_cases hq:q=i
    ·
     subst hq
     simp only [hpq,↓reduceIte,hp]
     have harg:(fun s:ℝ=>p256 ε ((x+s • dir q a) p - (x+s • dir q a) q)) =
       fun s:ℝ=>p256 ε ((x p - x q)+(-s) • EuclideanSpace.single a (1:ℝ)):=by
      funext s; congr 1; simp [dir,Pi.single_eq_of_ne hp]; abel
     rw [harg]
     have hcomp:HasDerivAt (fun s:ℝ=>-s) (-1) 0:=(hasDerivAt_id (0:ℝ)).neg
     have hd0:=p64
      ((p154 hε).differentiable z50 (x p - x q))
      (EuclideanSpace.single a 1)
     rw [p122 hε] at hd0
     have hcomp':=HasDerivAt.comp (0:ℝ) (by simpa only [neg_zero] using hd0) hcomp
     exact hcomp'.congr_deriv (by simp)
    ·
     simp only [hp,hq,↓reduceIte]
     have harg:(fun s:ℝ=>p256 ε ((x+s • dir i a) p - (x+s • dir i a) q)) =
       fun _=>p256 ε (x p - x q):=by
      funext s; simp [dir,Pi.single_eq_of_ne hp,Pi.single_eq_of_ne hq]
     rw [harg]; exact (hasDerivAt_const (0:ℝ) _).congr_deriv (by simp)
  ·
   simp only [hpq,↓reduceIte]
   have h0:(if i < q then if p=i then p248 ε a (x i - x q) else 0 else 0) -
     (if p < i then if q=i then p248 ε a (x p - x i) else 0 else 0)=0:=by
    by_cases hp : p=i
    · subst hp; simp [hpq]
    ·
     by_cases hq:q=i
     · subst hq; simp [hpq]
     · simp [hp,hq]
   rw [h0]; exact hasDerivAt_const (0:ℝ) _
 have h1:=(z59 (u:=Finset.univ) fun p _ =>
  z59 (u:=Finset.univ) fun k _=>hterm_n p k).neg
 have h2:=(z59 (u:=Finset.univ) fun p _ =>
  z59 (u:=Finset.univ) fun q _=>hterm_p p q).const_mul (1 / 2:ℝ)
 have hsum:=h1.add h2
 have hr_eq:(-(∑ p:Fin N,∑ k:Fin M,if p=i then (Z k:ℝ)*p248 ε a (x i - R k) else 0)) +
   (1 / 2:ℝ)*∑ p:Fin N,∑ q:Fin N,
    ((if i < q then if p=i then p248 ε a (x i - x q) else 0 else 0) -
     (if p < i then if q=i then p248 ε a (x p - x i) else 0 else 0)) =
   p250 Z R ε i a x:=by
  unfold p250
  have hs1:(∑ p:Fin N,∑ k:Fin M,if p=i then (Z k:ℝ)*p248 ε a (x i - R k) else 0) =
    ∑ k:Fin M,(Z k:ℝ)*p248 ε a (x i - R k):=by
   rw [Finset.sum_eq_single i]
   · simp
   · intro p _ hp; simp [hp]
   · intro h; exact absurd (z21 i) h
  simp_rw [Finset.sum_sub_distrib]
  have hs2:(∑ p:Fin N,∑ q:Fin N,if i < q then if p=i then p248 ε a (x i - x q) else 0 else 0) =
    ∑ q:Fin N,if i < q then p248 ε a (x i - x q) else 0:=by
   rw [Finset.sum_eq_single i]
   · simp
   · intro p _ hp; simp [hp]
   · intro h; exact absurd (z21 i) h
  have hs3:(∑ p:Fin N,∑ q:Fin N,if p < i then if q=i then p248 ε a (x p - x i) else 0 else 0) =
    ∑ p:Fin N,if p < i then p248 ε a (x p - x i) else 0:=by
   refine z18 rfl fun p _=>?_
   rw [Finset.sum_eq_single i]
   · simp
   · intro q _ hq; simp [hq]
   · intro h; exact absurd (z21 i) h
  rw [hs1,hs2,hs3]; ring
 exact hl.unique (hsum.congr_deriv hr_eq)
lemma p109 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) {ε : ℝ} (hε : 0 < ε)
  (x:Conf N) (i:Fin N) (a:Fin 3) :
  fderiv ℝ (p250 Z R ε i a) x (dir i a)=p243 Z R ε i a x:=by
 have hl:=p64 ((p141 Z R hε i a).differentiable z50 x) (dir i a)
 have h1:HasDerivAt (fun s:ℝ=>-∑ k:Fin M,(Z k:ℝ)*p248 ε a ((x+s • dir i a) i - R k))
   (-∑ k:Fin M,(Z k:ℝ)*p240 ε a (x i - R k)) 0:=by
  refine (z59 fun k _=>?_).neg
  have harg:(fun s:ℝ=>(Z k:ℝ)*p248 ε a ((x+s • dir i a) i - R k)) =
    fun s:ℝ=>(Z k:ℝ)*p248 ε a ((x i - R k)+s • EuclideanSpace.single a (1:ℝ)):=by
   funext s; congr 2; simp [dir]; abel
  rw [harg]
  have hd:=(p64
   ((p140 hε a).differentiable z50 (x i - R k))
   (EuclideanSpace.single a 1)).const_mul (Z k:ℝ)
  rwa [p108 hε] at hd
 have h2:HasDerivAt (fun s:ℝ=>(1 / 2:ℝ)*∑ j:Fin N,
    if i < j then p248 ε a ((x+s • dir i a) i - (x+s • dir i a) j) else 0)
   ((1 / 2:ℝ)*∑ j:Fin N,if i < j then p240 ε a (x i - x j) else 0) 0:=by
  refine (z59 fun j _=>?_).const_mul (1 / 2:ℝ)
  by_cases hij : i < j
  ·
   simp only [hij,↓reduceIte]
   have hne:j≠i:=ne_of_gt hij
   have harg:(fun s:ℝ=>p248 ε a ((x+s • dir i a) i - (x+s • dir i a) j)) =
     fun s:ℝ=>p248 ε a ((x i - x j)+s • EuclideanSpace.single a (1:ℝ)):=by
    funext s; congr 1; simp [dir,Pi.single_eq_of_ne hne]; abel
   rw [harg]
   have hd:=p64
    ((p140 hε a).differentiable z50 (x i - x j))
    (EuclideanSpace.single a 1)
   rwa [p108 hε] at hd
  · simp only [hij,↓reduceIte]; exact hasDerivAt_const (0:ℝ) _
 have h3:HasDerivAt (fun s:ℝ=>(1 / 2:ℝ)*∑ j:Fin N,
    if j < i then p248 ε a ((x+s • dir i a) j - (x+s • dir i a) i) else 0)
   (-(1 / 2:ℝ)*∑ j:Fin N,if j < i then p240 ε a (x i - x j) else 0) 0:=by
  have hs:HasDerivAt (fun s:ℝ=>∑ j:Fin N,
     if j < i then p248 ε a ((x+s • dir i a) j - (x+s • dir i a) i) else 0)
    (∑ j:Fin N,if j < i then -p240 ε a (x i - x j) else 0) 0:=by
   refine z59 fun j _=>?_
   by_cases hji : j < i
   ·
    simp only [hji,↓reduceIte]
    have hne:j≠i:=ne_of_lt hji
    have harg:(fun s:ℝ=>p248 ε a ((x+s • dir i a) j - (x+s • dir i a) i)) =
      fun s:ℝ=>p248 ε a ((x j - x i)+(-s) • EuclideanSpace.single a (1:ℝ)):=by
     funext s; congr 1; simp [dir,Pi.single_eq_of_ne hne]; abel
    rw [harg]
    have hcomp:HasDerivAt (fun s:ℝ=>-s) (-1) 0:=(hasDerivAt_id (0:ℝ)).neg
    have hd0:=p64
     ((p140 hε a).differentiable z50 (x j - x i))
     (EuclideanSpace.single a 1)
    rw [p108 hε] at hd0
    have heven:p240 ε a (x j - x i)=p240 ε a (x i - x j):=by
     unfold p240 p255
     rw [norm_sub_rev (x j) (x i)]
     have : ((x j - x i).ofLp a)^2=((x i - x j).ofLp a)^2:=by
      have hs:(x j - x i).ofLp a=-((x i - x j).ofLp a):=by
       change (x j).ofLp a - (x i).ofLp a=-((x i).ofLp a - (x j).ofLp a); ring
      rw [hs]; ring
     rw [this]
    have hcomp':=HasDerivAt.comp (0:ℝ) (by simpa only [neg_zero] using hd0) hcomp
    exact hcomp'.congr_deriv (by rw [heven]; ring)
   · simp only [hji,↓reduceIte]; exact hasDerivAt_const (0:ℝ) _
  exact (hs.const_mul (1 / 2:ℝ)).congr_deriv (by
   have : (∑ j:Fin N,if j < i then -p240 ε a (x i - x j) else 0) =
     -(∑ j:Fin N,if j < i then p240 ε a (x i - x j) else 0):=by
    rw [← Finset.sum_neg_distrib]
    exact z18 rfl fun j _=>by split_ifs <;> ring
   rw [this]; ring)
 have hsum:=(h1.add h2).sub h3
 have hr_eq:(-∑ k:Fin M,(Z k:ℝ)*p240 ε a (x i - R k)) +
   (1 / 2:ℝ)*(∑ j:Fin N,if i < j then p240 ε a (x i - x j) else 0) -
   (-(1 / 2:ℝ)*(∑ j:Fin N,if j < i then p240 ε a (x i - x j) else 0)) =
   p243 Z R ε i a x:=by
  unfold p243
  have hsplit:(∑ j:Fin N,if i≠j then p240 ε a (x i - x j) else 0) =
    (∑ j:Fin N,if i < j then p240 ε a (x i - x j) else 0) +
    (∑ j:Fin N,if j < i then p240 ε a (x i - x j) else 0):=by
   rw [← Finset.sum_add_distrib]
   refine z18 rfl fun j _=>?_
   rcases lt_trichotomy i j with h | rfl | h
   · simp [h,ne_of_lt h,not_lt.mpr h.le]
   · simp
   · simp [h,ne_of_gt h,not_lt.mpr h.le]
  rw [hsplit]; ring
 exact hl.unique (hsum.congr_deriv hr_eq)
lemma p158 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (ε : ℝ) (x:Conf N) :
  (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R ε i a x =
   -∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*((1 / 2:ℝ)*p264 ε (x i - R k)) +
    (1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,if i < j then p264 ε (x i - x j) else 0:=by
 unfold p243
 simp_rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,← z24]
 have h1:(∑ i:Fin N,∑ a:Fin 3,∑ k:Fin M,(Z k:ℝ)*p240 ε a (x i - R k)) =
   ∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*p264 ε (x i - R k):=by
  refine z18 rfl fun i _=>?_
  rw [Finset.sum_comm]
  refine z18 rfl fun k _=>?_
  rw [← z24]; rfl
 have h2:(∑ i:Fin N,∑ a:Fin 3,∑ j:Fin N,if i≠j then p240 ε a (x i - x j) else 0) =
   2*∑ i:Fin N,∑ j:Fin N,if i < j then p264 ε (x i - x j) else 0:=by
  have ha:∀ i:Fin N,(∑ a:Fin 3,∑ j:Fin N,if i≠j then p240 ε a (x i - x j) else 0) =
    ∑ j:Fin N,if i≠j then p264 ε (x i - x j) else 0:=fun i=>by
   rw [Finset.sum_comm]
   refine z18 rfl fun j _=>?_
   split_ifs <;> simp [p264]
  simp_rw [ha]
  have hsplit (i j:Fin N) :
    (if i≠j then p264 ε (x i - x j) else (0:ℝ)) =
     (if i < j then p264 ε (x i - x j) else 0) +
     (if j < i then p264 ε (x i - x j) else 0):=by
   rcases lt_trichotomy i j with h | rfl | h
   · simp [h,ne_of_lt h,not_lt.mpr h.le]
   · simp
   · simp [h,ne_of_gt h,not_lt.mpr h.le]
  simp_rw [hsplit,Finset.sum_add_distrib]
  have hswap:(∑ i:Fin N,∑ j:Fin N,if j < i then p264 ε (x i - x j) else 0) =
    ∑ i:Fin N,∑ j:Fin N,if i < j then p264 ε (x i - x j) else 0:=by
   rw [Finset.sum_comm]
   refine z18 rfl fun i _=>z18 rfl fun j _=>?_
   have heven:p264 ε (x j - x i)=p264 ε (x i - x j):=by
    unfold p264 p240 p255
    rw [norm_sub_rev (x j) (x i)]
    refine z18 rfl fun a _=>?_
    have : ((x j - x i).ofLp a)^2=((x i - x j).ofLp a)^2:=by
     have hs:(x j - x i).ofLp a=-((x i - x j).ofLp a):=by
      change (x j).ofLp a - (x i).ofLp a=-((x i).ofLp a - (x j).ofLp a); ring
     rw [hs]; ring
    rw [this]
   rw [heven]
  rw [hswap]; ring
 rw [h1,h2]
 have h1':(∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*((1 / 2:ℝ)*p264 ε (x i - R k))) =
   (1 / 2:ℝ)*∑ i:Fin N,∑ k:Fin M,(Z k:ℝ)*p264 ε (x i - R k):=by
  simp_rw [z24]
  exact z18 rfl fun i _=>z18 rfl fun k _=>by ring
 rw [h1']; ring
lemma p180 {M N:ℕ} (R:Fin M → E3) :
  ∀ᵐ x:Conf N,(∀ i k,x i≠R k) ∧ (∀ i j,i≠j→x i≠x j):=by
 by_cases hN0 : N=0
 · subst hN0; exact z11 fun _=>⟨fun i=>i.elim0,fun i=>i.elim0⟩
 obtain ⟨n,rfl⟩:∃ n,N=n+1:=⟨N - 1,by omega⟩
 have h1:∀ᵐ x:Conf (n+1),∀ i:Fin (n+1),∀ k:Fin M,x i≠R k:=by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
  exact p137 i (fun _=>R k) z39 (fun _ _=>rfl)
 have h2:∀ᵐ x:Conf (n+1),∀ i j:Fin (n+1),i≠j→x i≠x j:=by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i=j
  · subst hij; exact z11 fun _ h=>absurd rfl h
  ·
   filter_upwards [p137 i (fun x=>x j) (measurable_pi_apply j)
    (fun x z=>Function.update_of_ne (Ne.symm hij) z x)] with x hx _
   exact hx
 exact h1.and h2
lemma p110 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) :
  Measurable (p251 (N:=N) Z R):=by
 have hc:Continuous (p251 (N:=N) Z R):=by
  unfold p251 p249
  refine (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun k _ =>
   z40.mul (z40.sub
    (z15.comp (((continuous_apply i).sub z40).norm.neg)))).neg.add
   (z40.mul (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>?_))
  split_ifs
  ·
   exact z40.sub
    (z15.comp (((continuous_apply i).sub (continuous_apply j)).norm.neg))
  · exact z40
 exact hc.measurable
lemma p88 (a:Fin 3):Measurable (p241 a):=by
 unfold p241
 exact Measurable.ite (measurableSet_singleton 0) z39
  ((z15.comp continuous_norm.neg).measurable.mul
   ((p215 a).measurable.div continuous_norm.measurable))
lemma p89 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  (i:Fin N) (a:Fin 3) :
  Measurable (p244 (N:=N) Z R i a):=by
 unfold p244
 refine ((z23 _ fun k _ =>
  z39.mul ((p88 a).comp ((measurable_pi_apply i).sub z39))).neg.add
  (z39.mul (z23 _ fun j _=>?_))).sub
  (z39.mul (z23 _ fun j _=>?_))
 ·
  split_ifs
  · exact (p88 a).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  · exact z39
 ·
  split_ifs
  · exact (p88 a).comp ((measurable_pi_apply j).sub (measurable_pi_apply i))
  · exact z39
lemma p181:Measurable Wrad:=by
 unfold Wrad
 have hexp:Measurable (fun r:ℝ=>Real.exp (-r)) :=
  (z15.comp continuous_neg).measurable
 exact Measurable.ite (measurableSet_singleton 0) z39
  (((z39.mul (z39.sub hexp)).div measurable_id).add hexp)
lemma p182 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) :
  Measurable (Wbdd (N:=N) Z R):=by
 unfold Wbdd
 refine (z39.mul (z23 _ fun i _=>z23 _ fun k _ =>
  z39.mul (p181.comp ((measurable_pi_apply i).sub z39).norm))).add
  (z39.mul (z23 _ fun i _=>z23 _ fun j _=>?_))
 split_ifs
 · exact p181.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)).norm
 · exact z39
lemma p183 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) (x:Conf N) :
  Tendsto (fun k:ℕ=>p257 Z R (1 / ((k:ℝ)+1)) x) atTop (𝓝 (p251 Z R x)):=by
 unfold p257 p251
 refine (tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun m _ =>
  z44.mul (p177 _)).neg.add
  (z44.mul (tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun j _=>?_))
 split_ifs
 · exact p177 _
 · exact z44
lemma p159 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) {x:Conf N}
  (h1:∀ i k,x i≠R k) (h2:∀ i j,i≠j→x i≠x j) (i:Fin N) (a:Fin 3) :
  Tendsto (fun k:ℕ=>p250 Z R (1 / ((k:ℝ)+1)) i a x) atTop (𝓝 (p244 Z R i a x)):=by
 unfold p250 p244
 refine ((tendsto_finsetSum _ fun m _ =>
  z44.mul (p155 (sub_ne_zero.mpr (h1 i m)) a)).neg.add
  (z44.mul (tendsto_finsetSum _ fun j _=>?_))).sub
  (z44.mul (tendsto_finsetSum _ fun j _=>?_))
 ·
  split_ifs with hij
  · exact p155 (sub_ne_zero.mpr (h2 i j (ne_of_lt hij))) a
  · exact z44
 ·
  split_ifs with hji
  · exact p155 (sub_ne_zero.mpr (h2 j i (ne_of_lt hji))) a
  · exact z44
lemma p16 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3) {x:Conf N}
  (h1:∀ i k,x i≠R k) (h2:∀ i j,i≠j→x i≠x j) :
  Tendsto (fun k:ℕ=>p263 Z R x -
    (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x)
   atTop (𝓝 (Wbdd Z R x)):=by
 have heq (k:ℕ):p263 Z R x -
   (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x =
   (-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ) *
    (1 / ‖x i - R m‖ - (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - R m))) +
   (∑ i:Fin N,∑ j:Fin N,if i < j then
    (1 / ‖x i - x j‖ - (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - x j)) else 0):=by
  rw [p158]; unfold p263
  simp_rw [dist_eq_norm,div_eq_mul_inv,one_mul]
  have hs1:(-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*(‖x i - R m‖⁻¹ - (2:ℝ)⁻¹*p264 ((k:ℝ)+1)⁻¹ (x i - R m))) =
    (∑ i:Fin N,-∑ m:Fin M,(Z m:ℝ)*‖x i - R m‖⁻¹) -
    (-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*((2:ℝ)⁻¹*p264 ((k:ℝ)+1)⁻¹ (x i - R m))):=by
   simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.sum_neg_distrib]; ring
  have hs2:(∑ i:Fin N,∑ j:Fin N,if i < j then ‖x i - x j‖⁻¹ - (2:ℝ)⁻¹*p264 ((k:ℝ)+1)⁻¹ (x i - x j) else 0) =
    (∑ i:Fin N,∑ j:Fin N,if i < j then ‖x i - x j‖⁻¹ else 0) -
    (2:ℝ)⁻¹*∑ i:Fin N,∑ j:Fin N,if i < j then p264 ((k:ℝ)+1)⁻¹ (x i - x j) else 0:=by
   simp_rw [z24,← Finset.sum_sub_distrib]
   refine z18 rfl fun i _=>z18 rfl fun j _=>?_
   split_ifs <;> ring
  rw [hs1,hs2]; ring
 simp_rw [heq]
 have ht1:Tendsto (fun k:ℕ=>-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ) *
   (1 / ‖x i - R m‖ - (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - R m)))
   atTop (𝓝 (-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*((1 / 2:ℝ)*Wrad ‖x i - R m‖))):=by
  refine (tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun m _=>?_).neg
  refine z44.mul ?_
  have hl:=p196 (sub_ne_zero.mpr (h1 i m))
  exact (z44.sub (z44.mul hl)).trans_eq (by ring)
 have ht2:Tendsto (fun k:ℕ=>∑ i:Fin N,∑ j:Fin N,if i < j then
   (1 / ‖x i - x j‖ - (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - x j)) else 0)
   atTop (𝓝 (∑ i:Fin N,∑ j:Fin N,if i < j then (1 / 2:ℝ)*Wrad ‖x i - x j‖ else 0)):=by
  refine tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun j _=>?_
  split_ifs with hij
  ·
   have hl:=p196 (sub_ne_zero.mpr (h2 i j (ne_of_lt hij)))
   exact (z44.sub (z44.mul hl)).trans_eq (by ring)
  · exact z44
 have heq_lim:(-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*((1 / 2:ℝ)*Wrad ‖x i - R m‖)) +
   (∑ i:Fin N,∑ j:Fin N,if i < j then (1 / 2:ℝ)*Wrad ‖x i - x j‖ else 0)=Wbdd Z R x:=by
  unfold Wbdd
  simp_rw [z24]; congr 1
  ·
   rw [← Finset.sum_neg_distrib]
   refine z18 rfl fun i _=>?_
   rw [← Finset.sum_neg_distrib]
   refine z18 rfl fun m _=>by ring
  · refine z18 rfl fun i _=>z18 rfl fun j _=>by split_ifs <;> ring
 rw [← heq_lim]
 exact ht1.add ht2
lemma p212 {N:ℕ} {b:Conf N→ℝ} {f:Conf N→ℂ} {B:ℝ}
  (hb_meas:Measurable b) (hb:∀ x,|b x| ≤ B) (hf:MemLp f 2) :
  MemLp (fun x=>(b x:ℂ)*f x) 2:=by
 have hm:AEStronglyMeasurable (fun x=>(b x:ℂ)*f x) volume :=
  (z13.measurable.comp hb_meas).aestronglyMeasurable.mul hf.aestronglyMeasurable
 refine MemLp.mono' (hf.norm.const_mul (max B 0)) hm (z11 fun x=>?_)
 rw [norm_mul,z14,Real.norm_eq_abs]
 exact z35 ((hb x).trans (le_max_left B 0)) (z48 _)
lemma p90 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  {ψ : (Fin N → Fin 2) → Conf N→ℂ}
  {g:(Fin N → Fin 2) → Fin N → Fin 3 → Conf N→ℂ}
  (hgs:IsGroundState (fun x=>-∑ k:Fin M,(Z k:ℝ) / dist x (R k)) ψ)
  (hg_mem:∀ s i a,MemLp (g s i a) 2) (hg:IsWeakGrad ψ g)
  (s₀ : Fin N → Fin 2) {ε : ℝ} (hε : 0 < ε)
  (η : Conf N→ℝ) (hη : ContDiff ℝ 1 η) (hη_cs:HasCompactSupport η) :
  let E:=energy (fun x=>-∑ k:Fin M,(Z k:ℝ) / dist x (R k)) ψ
  let fε:=p257 Z R ε
  let dfε:=p250 Z R ε
  let uε:=fun x=>(Real.exp (-fε x):ℂ)*ψ s₀ x
  let duε:=fun i a x=>(Real.exp (-fε x):ℂ)*(g s₀ i a x - (dfε i a x:ℂ)*ψ s₀ x)
  ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,∫ x,duε i a x*(fderiv ℝ η x (dir i a):ℂ)) +
   ∫ x,uε x*(η x:ℂ) =
   (∑ i:Fin N,∑ a:Fin 3,∫ x,(dfε i a x:ℂ)*duε i a x*(η x:ℂ)) +
   ∫ x,((1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,dfε i a x^2 -
    (p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R ε i a x):ℝ):ℂ) *
    uε x*(η x:ℂ):=by
 intro E fε dfε uε duε
 have hfε_cd:ContDiff ℝ 1 fε:=p157 Z R hε
 have hdfε_cd (i:Fin N) (a:Fin 3):ContDiff ℝ 1 (dfε i a):=p141 Z R hε i a
 have hexp_cd:ContDiff ℝ 1 (fun x:Conf N=>Real.exp (-fε x)) :=
  Real.contDiff_exp.comp hfε_cd.neg
 have hexp_fd (x:Conf N) (i:Fin N) (a:Fin 3) :
   fderiv ℝ (fun y:Conf N=>Real.exp (-fε y)) x (dir i a)=-Real.exp (-fε x)*dfε i a x:=by
  have hl:=p64 (hexp_cd.differentiable z50 x) (dir i a)
  have hr:=(p64 (hfε_cd.differentiable z50 x) (dir i a)).neg.exp
  rw [p123 Z R hε x i a] at hr
  exact hl.unique (hr.congr_deriv (by
   change Real.exp (-fε (x+(0:ℝ) • dir i a))*-dfε i a x=_
   simp only [zero_smul,add_zero]; ring))
 let φ₁ : Conf N→ℝ:=fun x=>Real.exp (-fε x)*η x
 have hφ₁_cd:ContDiff ℝ 1 φ₁:=hexp_cd.mul hη
 have hφ₁_cs:HasCompactSupport φ₁ :=
  z12 hη_cs.isCompact fun x hx=>by
   by_contra hn; exact hx (by simp [φ₁,z38 hn])
 have hφ₁_fd (x:Conf N) (i:Fin N) (a:Fin 3) :
   fderiv ℝ φ₁ x (dir i a)=Real.exp (-fε x)*(fderiv ℝ η x (dir i a) - dfε i a x*η x):=by
  have hl:=p64 (hφ₁_cd.differentiable z50 x) (dir i a)
  have h1:=p64 (hexp_cd.differentiable z50 x) (dir i a)
  have h2:=p64 (hη.differentiable z50 x) (dir i a)
  have hm:HasDerivAt (fun s:ℝ=>Real.exp (-fε (x+s • dir i a))*η (x+s • dir i a))
    (fderiv ℝ (fun y=>Real.exp (-fε y)) x (dir i a)*η x +
     Real.exp (-fε x)*fderiv ℝ η x (dir i a)) 0:=by
   simpa only [Pi.mul_def,zero_smul,add_zero] using HasDerivAt.mul h1 h2
  rw [hl.unique hm,hexp_fd x i a]; ring
 have hel:=p193 Z R hgs hg_mem hg s₀ φ₁ hφ₁_cd hφ₁_cs
 have hψ_mem:=hgs.1.1.1 s₀
 have hgw:=(p186 ψ g).mp hg s₀
 have hexp_bdd (x:Conf N):|Real.exp (-fε x)| ≤ Real.exp (p219 Z N):=by
  rw [abs_of_pos (z17 _)]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (p197 Z R ε x)).1])
 have huε_mem:MemLp uε 2:=p212 hexp_cd.continuous.measurable hexp_bdd hψ_mem
 have hduε_mem (i:Fin N) (a:Fin 3):MemLp (duε i a) 2 :=
  p212 hexp_cd.continuous.measurable hexp_bdd
   ((hg_mem s₀ i a).sub (p212 (hdfε_cd i a).continuous.measurable (p179 Z R hε i a) hψ_mem))
 have hη_mem:MemLp (fun x=>(η x:ℂ)) 2 :=
  (z13.comp hη.continuous).memLp_of_hasCompactSupport
   (z12 hη_cs.isCompact fun x hx =>
    subset_tsupport _ (fun h=>hx (by simp [h])))
 have hdη_mem (i:Fin N) (a:Fin 3):MemLp (fun x=>(fderiv ℝ η x (dir i a):ℂ)) 2 :=
  (z13.comp (p128 hη (dir i a))).memLp_of_hasCompactSupport
   (z12 (hη_cs.fderiv ℝ).isCompact fun x hx =>
    subset_tsupport _ (fun h=>hx (by simp [h])))
 have hibp_df (i:Fin N) (a:Fin 3) :
   ∫ x,(dfε i a x:ℂ)*uε x*(fderiv ℝ η x (dir i a):ℂ) =
    -(∫ x,(p243 Z R ε i a x:ℂ)*uε x*(η x:ℂ)) -
    (∫ x,(dfε i a x:ℂ)*duε i a x*(η x:ℂ)):=by
  let φ₂ : Conf N→ℝ:=fun x=>Real.exp (-fε x)*(dfε i a x*η x)
  have hφ₂_cd:ContDiff ℝ 1 φ₂:=hexp_cd.mul ((hdfε_cd i a).mul hη)
  have hφ₂_cs:HasCompactSupport φ₂ :=
   z12 hη_cs.isCompact fun x hx=>by
    by_contra hn; exact hx (by simp [φ₂,z38 hn])
  have hφ₂_fd (x:Conf N) :
    fderiv ℝ φ₂ x (dir i a)=Real.exp (-fε x) *
     (dfε i a x*fderiv ℝ η x (dir i a)+p243 Z R ε i a x*η x - dfε i a x^2*η x):=by
   have hl:=p64 (hφ₂_cd.differentiable z50 x) (dir i a)
   have h1:=p64 (hexp_cd.differentiable z50 x) (dir i a)
   have h2:=p64 ((hdfε_cd i a).differentiable z50 x) (dir i a)
   have h3:=p64 (hη.differentiable z50 x) (dir i a)
   have h23:HasDerivAt (fun s:ℝ=>dfε i a (x+s • dir i a)*η (x+s • dir i a))
     (p243 Z R ε i a x*η x+dfε i a x*fderiv ℝ η x (dir i a)) 0:=by
    have:=HasDerivAt.mul h2 h3
    rw [p109 Z R hε x i a] at this
    simpa only [Pi.mul_def,zero_smul,add_zero] using this
   have h123:HasDerivAt (fun s:ℝ=>Real.exp (-fε (x+s • dir i a))*(dfε i a (x+s • dir i a)*η (x+s • dir i a)))
     (fderiv ℝ (fun y=>Real.exp (-fε y)) x (dir i a)*(dfε i a x*η x) +
      Real.exp (-fε x)*(p243 Z R ε i a x*η x+dfε i a x*fderiv ℝ η x (dir i a))) 0:=by
    simpa only [Pi.mul_def,zero_smul,add_zero] using HasDerivAt.mul h1 h23
   rw [hl.unique h123,hexp_fd x i a]; ring
  have hw2:=hgw i a φ₂ hφ₂_cd hφ₂_cs
  have hdf_du_int:Integrable (fun x=>(dfε i a x:ℂ)*duε i a x*(η x:ℂ)) :=
   (p212 (hdfε_cd i a).continuous.measurable (p179 Z R hε i a) (hduε_mem i a)).integrable_mul hη_mem
  have hdf2_u_int:Integrable (fun x=>(dfε i a x^2:ℂ)*uε x*(η x:ℂ)):=by
   have hm:=p212 ((hdfε_cd i a).continuous.pow 2).measurable
    (fun x=>by
     rw [z62 (z49 _)]
     exact by simpa [sq_abs] using pow_le_pow_left₀ (z63 _) (p179 Z R hε i a x) 2) huε_mem
   exact (hm.integrable_mul hη_mem).congr (z11 fun x=>by dsimp only [Pi.mul_apply,Pi.pow_apply]; push_cast; ring)
  have hd2_u_int:Integrable (fun x=>(p243 Z R ε i a x:ℂ)*uε x*(η x:ℂ)):=by
   have hcd2:Continuous (p243 Z R ε i a):=by
    have h:=p128 (hdfε_cd i a) (dir i a)
    exact h.congr fun x=>p109 Z R hε x i a
   have hcs_m:MemLp (fun x=>(p243 Z R ε i a x:ℂ)*(η x:ℂ)) 2 :=
    ((z13.comp hcd2).mul (z13.comp hη.continuous)).memLp_of_hasCompactSupport
     (z12 hη_cs.isCompact fun x hx=>by
      by_contra hn; exact hx (by simp [Pi.mul_apply,z38 hn]))
   exact (huε_mem.integrable_mul hcs_m).congr (z11 fun x=>by dsimp only [Pi.mul_apply]; ring)
  have hdf_u_dη_int:Integrable (fun x=>(dfε i a x:ℂ)*uε x*(fderiv ℝ η x (dir i a):ℂ)) :=
   (p212 (hdfε_cd i a).continuous.measurable (p179 Z R hε i a) huε_mem).integrable_mul (hdη_mem i a)
  have hlhs_eq:∫ x,ψ s₀ x*(fderiv ℝ φ₂ x (dir i a):ℂ) =
    (∫ x,(dfε i a x:ℂ)*uε x*(fderiv ℝ η x (dir i a):ℂ)) +
    (∫ x,(p243 Z R ε i a x:ℂ)*uε x*(η x:ℂ)) -
    (∫ x,(dfε i a x^2:ℂ)*uε x*(η x:ℂ)):=by
   have hpw (x:Conf N):ψ s₀ x*(fderiv ℝ φ₂ x (dir i a):ℂ) =
     ((dfε i a x:ℂ)*uε x*(fderiv ℝ η x (dir i a):ℂ) +
      (p243 Z R ε i a x:ℂ)*uε x*(η x:ℂ)) -
     (dfε i a x^2:ℂ)*uε x*(η x:ℂ):=by
    rw [hφ₂_fd x]; dsimp only [uε]; push_cast; ring
   simp_rw [hpw]
   have hs:=integral_sub (hdf_u_dη_int.add hd2_u_int) hdf2_u_int
   have ha:=integral_add hdf_u_dη_int hd2_u_int
   dsimp only [Pi.sub_apply,Pi.add_apply] at hs ha
   rw [hs,ha]
  have hrhs_eq:∫ x,g s₀ i a x*(φ₂ x:ℂ) =
    (∫ x,(dfε i a x:ℂ)*duε i a x*(η x:ℂ)) +
    (∫ x,(dfε i a x^2:ℂ)*uε x*(η x:ℂ)):=by
   have hpw (x:Conf N):g s₀ i a x*(φ₂ x:ℂ) =
     (dfε i a x:ℂ)*duε i a x*(η x:ℂ)+(dfε i a x^2:ℂ)*uε x*(η x:ℂ):=by
    dsimp only [φ₂,uε,duε]; push_cast; ring
   simp_rw [hpw]
   exact integral_add hdf_du_int hdf2_u_int
  rw [hlhs_eq,hrhs_eq] at hw2
  linear_combination hw2
 have hkin_term (i:Fin N) (a:Fin 3) :
   ∫ x,g s₀ i a x*(fderiv ℝ φ₁ x (dir i a):ℂ) =
    (∫ x,duε i a x*(fderiv ℝ η x (dir i a):ℂ)) -
    (∫ x,(p243 Z R ε i a x:ℂ)*uε x*(η x:ℂ)) -
    2*(∫ x,(dfε i a x:ℂ)*duε i a x*(η x:ℂ)) -
    (∫ x,(dfε i a x^2:ℂ)*uε x*(η x:ℂ)):=by
  have hdu_dη : Integrable (fun x=>duε i a x*(fderiv ℝ η x (dir i a):ℂ)) :=
   (hduε_mem i a).integrable_mul (hdη_mem i a)
  have hdf_u_dη : Integrable (fun x=>(dfε i a x:ℂ)*uε x*(fderiv ℝ η x (dir i a):ℂ)) :=
   (p212 (hdfε_cd i a).continuous.measurable (p179 Z R hε i a) huε_mem).integrable_mul (hdη_mem i a)
  have hdf_du:Integrable (fun x=>(dfε i a x:ℂ)*duε i a x*(η x:ℂ)) :=
   (p212 (hdfε_cd i a).continuous.measurable (p179 Z R hε i a) (hduε_mem i a)).integrable_mul hη_mem
  have hdf2_u:Integrable (fun x=>(dfε i a x^2:ℂ)*uε x*(η x:ℂ)):=by
   have hm:=p212 ((hdfε_cd i a).continuous.pow 2).measurable
    (fun x=>by
     rw [z62 (z49 _)]
     exact by simpa [sq_abs] using pow_le_pow_left₀ (z63 _) (p179 Z R hε i a x) 2) huε_mem
   exact (hm.integrable_mul hη_mem).congr (z11 fun x=>by dsimp only [Pi.mul_apply,Pi.pow_apply]; push_cast; ring)
  have hpw (x:Conf N):g s₀ i a x*(fderiv ℝ φ₁ x (dir i a):ℂ) =
    ((duε i a x*(fderiv ℝ η x (dir i a):ℂ) +
     (dfε i a x:ℂ)*uε x*(fderiv ℝ η x (dir i a):ℂ)) -
     (dfε i a x:ℂ)*duε i a x*(η x:ℂ)) -
    (dfε i a x^2:ℂ)*uε x*(η x:ℂ):=by
   rw [hφ₁_fd x i a]; dsimp only [uε,duε]; push_cast; ring
  simp_rw [hpw]
  have hs1:=integral_sub ((hdu_dη.add hdf_u_dη).sub hdf_du) hdf2_u
  have hs2:=integral_sub (hdu_dη.add hdf_u_dη) hdf_du
  have ha1:=integral_add hdu_dη hdf_u_dη
  dsimp only [Pi.sub_apply,Pi.add_apply] at hs1 hs2 ha1
  rw [hs1,hs2,ha1,hibp_df i a]; ring
 have hd2_int (i:Fin N) (a:Fin 3):Integrable (fun x=>(p243 Z R ε i a x:ℂ)*uε x*(η x:ℂ)):=by
  have hcd2:Continuous (p243 Z R ε i a) :=
   (p128 (hdfε_cd i a) (dir i a)).congr fun x=>p109 Z R hε x i a
  have hcs_m:MemLp (fun x=>(p243 Z R ε i a x:ℂ)*(η x:ℂ)) 2 :=
   ((z13.comp hcd2).mul (z13.comp hη.continuous)).memLp_of_hasCompactSupport
    (z12 hη_cs.isCompact fun x hx=>by
     by_contra hn; exact hx (by simp [Pi.mul_apply,z38 hn]))
  exact (huε_mem.integrable_mul hcs_m).congr (z11 fun x=>by dsimp only [Pi.mul_apply]; ring)
 have hdf2_int (i:Fin N) (a:Fin 3):Integrable (fun x=>(dfε i a x^2:ℂ)*uε x*(η x:ℂ)):=by
  have hm:=p212 ((hdfε_cd i a).continuous.pow 2).measurable
   (fun x=>by
    rw [z62 (z49 _)]
    exact by simpa [sq_abs] using pow_le_pow_left₀ (z63 _) (p179 Z R hε i a x) 2) huε_mem
  exact (hm.integrable_mul hη_mem).congr (z11 fun x=>by dsimp only [Pi.mul_apply,Pi.pow_apply]; push_cast; ring)
 have hu_η_int:Integrable (fun x=>uε x*(η x:ℂ)):=huε_mem.integrable_mul hη_mem
 have hV_u_η_int:Integrable (fun x=>((p263 Z R x - E:ℝ):ℂ)*uε x*(η x:ℂ)):=by
  have hVψ:=p152 Z R hψ_mem (hg_mem s₀) hgw
  have hVEψ : MemLp (fun x=>((p263 Z R x - E:ℝ):ℂ)*ψ s₀ x) 2 :=
   (hVψ.sub (hψ_mem.const_mul (E:ℂ))).ae_eq
    (z11 fun x=>by change (p263 Z R x:ℂ)*ψ s₀ x - (E:ℂ)*ψ s₀ x=_; push_cast; ring)
  exact ((p212 hexp_cd.continuous.measurable hexp_bdd hVEψ).integrable_mul hη_mem).congr
   (z11 fun x=>by dsimp only [uε,Pi.mul_apply]; ring)
 have hpot_eq:∫ x,((p263 Z R x - E:ℝ):ℂ)*ψ s₀ x*(φ₁ x:ℂ) =
   ∫ x,((p263 Z R x - E:ℝ):ℂ)*uε x*(η x:ℂ) :=
  z36 (z11 fun x=>by dsimp only [φ₁,uε]; push_cast; ring)
 have hsum_d2:(∑ i:Fin N,∑ a:Fin 3,∫ x,(p243 Z R ε i a x:ℂ)*uε x*(η x:ℂ)) =
   ∫ x,((∑ i:Fin N,∑ a:Fin 3,p243 Z R ε i a x:ℝ):ℂ)*uε x*(η x:ℂ):=by
  simp_rw [Complex.ofReal_sum,Finset.sum_mul]
  rw [integral_finsetSum Finset.univ fun i _ =>
   integrable_finsetSum Finset.univ fun a _=>hd2_int i a]
  refine z18 rfl fun i _=>?_
  exact (integral_finsetSum Finset.univ fun a _=>hd2_int i a).symm
 have hsum_df2:(∑ i:Fin N,∑ a:Fin 3,∫ x,(dfε i a x^2:ℂ)*uε x*(η x:ℂ)) =
   ∫ x,((∑ i:Fin N,∑ a:Fin 3,dfε i a x^2:ℝ):ℂ)*uε x*(η x:ℂ):=by
  have hrw:(fun x:Conf N=>((∑ i:Fin N,∑ a:Fin 3,dfε i a x^2:ℝ):ℂ)*uε x*(η x:ℂ)) =
    fun x=>∑ i:Fin N,∑ a:Fin 3,(dfε i a x^2:ℂ)*uε x*(η x:ℂ):=by
   funext x; push_cast; simp_rw [Finset.sum_mul]
  rw [hrw,integral_finsetSum Finset.univ fun i _ =>
   integrable_finsetSum Finset.univ fun a _=>hdf2_int i a]
  exact z18 rfl fun i _=>(integral_finsetSum Finset.univ fun a _=>hdf2_int i a).symm
 simp_rw [hkin_term] at hel
 rw [hpot_eq] at hel
 simp_rw [Finset.sum_sub_distrib,← z24] at hel
 rw [hsum_d2,hsum_df2] at hel
 have hrhs_comb:∫ x,((1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,dfε i a x^2 -
    (p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R ε i a x):ℝ):ℂ) *
    uε x*(η x:ℂ) =
   (∫ x,uε x*(η x:ℂ)) -
   (∫ x,((p263 Z R x - E:ℝ):ℂ)*uε x*(η x:ℂ)) +
   (1 / 2:ℂ)*(∫ x,((∑ i:Fin N,∑ a:Fin 3,dfε i a x^2:ℝ):ℂ)*uε x*(η x:ℂ)) +
   (1 / 2:ℂ)*(∫ x,((∑ i:Fin N,∑ a:Fin 3,p243 Z R ε i a x:ℝ):ℂ)*uε x*(η x:ℂ)):=by
  have hi_df2:Integrable (fun x=>((∑ i:Fin N,∑ a:Fin 3,dfε i a x^2:ℝ):ℂ)*uε x*(η x:ℂ)):=by
   simp_rw [Complex.ofReal_sum,Finset.sum_mul]
   refine integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>?_
   exact (hdf2_int i a).congr (z11 fun x=>by push_cast; rfl)
  have hi_d2:Integrable (fun x=>((∑ i:Fin N,∑ a:Fin 3,p243 Z R ε i a x:ℝ):ℂ)*uε x*(η x:ℂ)):=by
   simp_rw [Complex.ofReal_sum,Finset.sum_mul]
   exact integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>hd2_int i a
  have hpw (x:Conf N) :
    ((1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,dfε i a x^2 -
     (p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R ε i a x):ℝ):ℂ) *
     uε x*(η x:ℂ) =
    ((uε x*(η x:ℂ) - ((p263 Z R x - E:ℝ):ℂ)*uε x*(η x:ℂ)) +
     (1 / 2:ℂ)*(((∑ i:Fin N,∑ a:Fin 3,dfε i a x^2:ℝ):ℂ)*uε x*(η x:ℂ))) +
    (1 / 2:ℂ)*(((∑ i:Fin N,∑ a:Fin 3,p243 Z R ε i a x:ℝ):ℂ)*uε x*(η x:ℂ)):=by
   push_cast; ring
  simp_rw [hpw]
  have h1:=integral_add ((hu_η_int.sub hV_u_η_int).add (hi_df2.const_mul (1 / 2:ℂ)))
   (hi_d2.const_mul (1 / 2:ℂ))
  have h2:=integral_add (hu_η_int.sub hV_u_η_int) (hi_df2.const_mul (1 / 2:ℂ))
  have h3:=integral_sub hu_η_int hV_u_η_int
  dsimp only [Pi.add_apply,Pi.sub_apply] at h1 h2 h3
  rw [h1,h2,h3,z46,z46]
 rw [hrhs_comb]
 linear_combination hel
lemma p160 {M N:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  {ψ : (Fin N → Fin 2) → Conf N→ℂ}
  {g:(Fin N → Fin 2) → Fin N → Fin 3 → Conf N→ℂ}
  (hgs:IsGroundState (fun x=>-∑ k:Fin M,(Z k:ℝ) / dist x (R k)) ψ)
  (hg_mem:∀ s i a,MemLp (g s i a) 2) (hg:IsWeakGrad ψ g)
  (s₀ : Fin N → Fin 2) :
  let E:=energy (fun x=>-∑ k:Fin M,(Z k:ℝ) / dist x (R k)) ψ
  let f₀:=p251 Z R
  let df₀:=p244 Z R
  let u:=fun x=>(Real.exp (-f₀ x):ℂ)*ψ s₀ x
  let du:=fun i a x=>(Real.exp (-f₀ x):ℂ)*(g s₀ i a x - (df₀ i a x:ℂ)*ψ s₀ x)
  let c₀:=fun x=>1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,df₀ i a x^2 - Wbdd Z R x
  let F:=fun x=>(∑ i:Fin N,∑ a:Fin 3,(df₀ i a x:ℂ)*du i a x)+(c₀ x:ℂ)*u x
  MemLp u 2 ∧ (∀ i a,MemLp (du i a) 2) ∧ (∀ i a,p214 u (du i a) i a) ∧ MemLp F 2 ∧
   ∀ η : Conf N→ℝ,ContDiff ℝ 1 η → HasCompactSupport η →
    ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,∫ x,du i a x*(fderiv ℝ η x (dir i a):ℂ)) +
     ∫ x,u x*(η x:ℂ)=∫ x,F x*(η x:ℂ):=by
 intro E f₀ df₀ u du c₀ F
 have hψ_mem:=hgs.1.1.1 s₀
 have hgw:=(p186 ψ g).mp hg s₀
 have hM:=p219 Z N
 have hexp0_bdd (x:Conf N):|Real.exp (-f₀ x)| ≤ Real.exp (p219 Z N):=by
  rw [abs_of_pos (z17 _)]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (p178 Z R x)).1])
 have hexp_bdd (ε : ℝ) (x:Conf N):|Real.exp (-p257 Z R ε x)| ≤ Real.exp (p219 Z N):=by
  rw [abs_of_pos (z17 _)]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (p197 Z R ε x)).1])
 have hu_mem:MemLp u 2:=p212 (p110 Z R).neg.exp hexp0_bdd hψ_mem
 have hdu_mem (i:Fin N) (a:Fin 3):MemLp (du i a) 2 :=
  p212 (p110 Z R).neg.exp hexp0_bdd
   ((hg_mem s₀ i a).sub (p212 (p89 Z R i a) (p156 Z R i a) hψ_mem))
 have hc0_bdd (x:Conf N):|c₀ x| ≤ |1+E| + (3 / 2:ℝ)*(N:ℝ)*p211 Z N^2 +
   3*p219 Z N:=by
  unfold c₀
  have h1:|(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,df₀ i a x^2| ≤
    (3 / 2:ℝ)*(N:ℝ)*p211 Z N^2:=by
   rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
   have hs:|∑ i:Fin N,∑ a:Fin 3,df₀ i a x^2| ≤ 3*(N:ℝ)*p211 Z N^2:=by
    calc
     _ ≤ ∑ i:Fin N,∑ a:Fin 3,|df₀ i a x^2| :=
       (z20 _ _).trans
        (z19 fun _ _=>z20 _ _)
     _ ≤ ∑ _i:Fin N,∑ _a:Fin 3,p211 Z N^2:=by
      refine z19 fun i _=>z19 fun a _=>?_
      rw [z62 (z49 _)]
      exact by simpa [sq_abs] using pow_le_pow_left₀ (z63 _) (p156 Z R i a x) 2
     _=_:=by simp; ring
   linarith
  have h2:=p228 Z R x
  calc
   |(1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,df₀ i a x^2) - Wbdd Z R x|
   _ ≤ |1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,df₀ i a x^2| + |Wbdd Z R x| := abs_sub _ _
   _ ≤ |1+E| + |(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,df₀ i a x^2| + |Wbdd Z R x| :=
    add_le_add_left (abs_add_le _ _) _
   _ ≤ _:=by linarith
 have hc0_meas:Measurable c₀ :=
  (z39.add (z39.mul (z23 _ fun i _ =>
   z23 _ fun a _=>(p89 Z R i a).pow_const 2))).sub
   (p182 Z R)
 have hF_mem:MemLp F 2 :=
  (memLp_finsetSum _ fun i _=>memLp_finsetSum _ fun a _ =>
   p212 (p89 Z R i a) (p156 Z R i a) (hdu_mem i a)).add
   (p212 hc0_meas hc0_bdd hu_mem)
 have hnc:=p180 (N:=N) R
 have hwd_u (i:Fin N) (a:Fin 3):p214 u (du i a) i a:=by
  intro η hη hη_cs
  have hη_mem:MemLp (fun x=>(η x:ℂ)) 2 :=
   (z13.comp hη.continuous).memLp_of_hasCompactSupport
    (z12 hη_cs.isCompact fun x hx =>
     subset_tsupport _ (fun h=>hx (by simp [h])))
  have hdη_mem:MemLp (fun x=>(fderiv ℝ η x (dir i a):ℂ)) 2 :=
   (z13.comp (p128 hη (dir i a))).memLp_of_hasCompactSupport
    (z12 (hη_cs.fderiv ℝ).isCompact fun x hx =>
     subset_tsupport _ (fun h=>hx (by simp [h])))
  have hstep (k:ℕ) :
    ∫ x,(Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ)*ψ s₀ x*(fderiv ℝ η x (dir i a):ℂ) =
     -∫ x,(Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ) *
      (g s₀ i a x - (p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x)*(η x:ℂ):=by
   let ε:=1 / ((k:ℝ)+1)
   have hε : 0 < ε:=by positivity
   let φ : Conf N→ℝ:=fun x=>Real.exp (-p257 Z R ε x)*η x
   have hexp_cd:ContDiff ℝ 1 (fun x:Conf N=>Real.exp (-p257 Z R ε x)) :=
    Real.contDiff_exp.comp (p157 Z R hε).neg
   have hφ_cd:ContDiff ℝ 1 φ:=hexp_cd.mul hη
   have hφ_cs:HasCompactSupport φ :=
    z12 hη_cs.isCompact fun x hx=>by
     by_contra hn; exact hx (by simp [φ,z38 hn])
   have hφ_fd (x:Conf N):fderiv ℝ φ x (dir i a) =
     Real.exp (-p257 Z R ε x)*(fderiv ℝ η x (dir i a) - p250 Z R ε i a x*η x):=by
    have hl:=p64 (hφ_cd.differentiable z50 x) (dir i a)
    have h1:=p64 (hexp_cd.differentiable z50 x) (dir i a)
    have h2:=p64 (hη.differentiable z50 x) (dir i a)
    have he1:fderiv ℝ (fun y:Conf N=>Real.exp (-p257 Z R ε y)) x (dir i a) =
      -Real.exp (-p257 Z R ε x)*p250 Z R ε i a x:=by
     have hl1:=p64 (hexp_cd.differentiable z50 x) (dir i a)
     have hr1:=(p64 ((p157 Z R hε).differentiable z50 x) (dir i a)).neg.exp
     rw [p123 Z R hε x i a] at hr1
     exact hl1.unique (hr1.congr_deriv (by
      change Real.exp (-p257 Z R ε (x+(0:ℝ) • dir i a))*-p250 Z R ε i a x=_
      simp only [zero_smul,add_zero]; ring))
    have hm:HasDerivAt (fun s:ℝ=>Real.exp (-p257 Z R ε (x+s • dir i a))*η (x+s • dir i a))
      (fderiv ℝ (fun y=>Real.exp (-p257 Z R ε y)) x (dir i a)*η x +
       Real.exp (-p257 Z R ε x)*fderiv ℝ η x (dir i a)) 0:=by
     simpa only [Pi.mul_def,zero_smul,add_zero] using HasDerivAt.mul h1 h2
    rw [hl.unique hm,he1]; ring
   have hw:=hgw i a φ hφ_cd hφ_cs
   have hi_l:Integrable (fun x=>(Real.exp (-p257 Z R ε x):ℂ)*ψ s₀ x*(fderiv ℝ η x (dir i a):ℂ)) :=
    (p212 hexp_cd.continuous.measurable (hexp_bdd ε) hψ_mem).integrable_mul hdη_mem
   have hi_m:Integrable (fun x=>(Real.exp (-p257 Z R ε x):ℂ)*(p250 Z R ε i a x:ℂ)*ψ s₀ x*(η x:ℂ)) :=
    (p212 hexp_cd.continuous.measurable (hexp_bdd ε)
     (p212 (p141 Z R hε i a).continuous.measurable (p179 Z R hε i a) hψ_mem)).integrable_mul hη_mem
     |>.congr (z11 fun x=>by dsimp only [Pi.mul_apply]; ring)
   have hi_g:Integrable (fun x=>(Real.exp (-p257 Z R ε x):ℂ)*g s₀ i a x*(η x:ℂ)) :=
    (p212 hexp_cd.continuous.measurable (hexp_bdd ε) (hg_mem s₀ i a)).integrable_mul hη_mem
   have hl_rw:∫ x,ψ s₀ x*(fderiv ℝ φ x (dir i a):ℂ) =
     (∫ x,(Real.exp (-p257 Z R ε x):ℂ)*ψ s₀ x*(fderiv ℝ η x (dir i a):ℂ)) -
     (∫ x,(Real.exp (-p257 Z R ε x):ℂ)*(p250 Z R ε i a x:ℂ)*ψ s₀ x*(η x:ℂ)):=by
    simp_rw [show ∀ x,ψ s₀ x*(fderiv ℝ φ x (dir i a):ℂ) =
     (Real.exp (-p257 Z R ε x):ℂ)*ψ s₀ x*(fderiv ℝ η x (dir i a):ℂ) -
     (Real.exp (-p257 Z R ε x):ℂ)*(p250 Z R ε i a x:ℂ)*ψ s₀ x*(η x:ℂ) from
     fun x=>by rw [hφ_fd x]; push_cast; ring]
    exact integral_sub hi_l hi_m
   have hr_rw:∫ x,(Real.exp (-p257 Z R ε x):ℂ)*(g s₀ i a x - (p250 Z R ε i a x:ℂ)*ψ s₀ x)*(η x:ℂ) =
     (∫ x,(Real.exp (-p257 Z R ε x):ℂ)*g s₀ i a x*(η x:ℂ)) -
     (∫ x,(Real.exp (-p257 Z R ε x):ℂ)*(p250 Z R ε i a x:ℂ)*ψ s₀ x*(η x:ℂ)):=by
    simp_rw [show ∀ x,(Real.exp (-p257 Z R ε x):ℂ)*(g s₀ i a x - (p250 Z R ε i a x:ℂ)*ψ s₀ x)*(η x:ℂ) =
     (Real.exp (-p257 Z R ε x):ℂ)*g s₀ i a x*(η x:ℂ) -
     (Real.exp (-p257 Z R ε x):ℂ)*(p250 Z R ε i a x:ℂ)*ψ s₀ x*(η x:ℂ) from
     fun x=>by ring]
    exact integral_sub hi_g hi_m
   have hg_rw:∫ x,g s₀ i a x*(φ x:ℂ) =
     ∫ x,(Real.exp (-p257 Z R ε x):ℂ)*g s₀ i a x*(η x:ℂ) :=
    z36 (z11 fun x=>by dsimp only [φ]; push_cast; ring)
   rw [hl_rw,hg_rw] at hw; rw [hr_rw]; linear_combination hw
  have hlim_l:Tendsto (fun k:ℕ =>
    ∫ x,(Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ)*ψ s₀ x*(fderiv ℝ η x (dir i a):ℂ))
    atTop (𝓝 (∫ x,u x*(fderiv ℝ η x (dir i a):ℂ))):=by
   refine tendsto_integral_of_dominated_convergence
    (fun x=>Real.exp (p219 Z N)*‖ψ s₀ x*(fderiv ℝ η x (dir i a):ℂ)‖) ?_ ?_ ?_ ?_
   ·
    intro k
    have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
    exact ((z13.comp (z15.comp
     (p157 Z R hε).continuous.neg)).aestronglyMeasurable.mul hψ_mem.aestronglyMeasurable).mul
     hdη_mem.aestronglyMeasurable
   · exact ((hψ_mem.integrable_mul hdη_mem).norm).const_mul _
   ·
    intro k
    refine z11 fun x=>?_
    rw [mul_assoc,norm_mul,z14,Real.norm_eq_abs]
    exact z35 (hexp_bdd _ x) (z48 _)
   ·
    refine z11 fun x=>?_
    exact ((z13.continuousAt.tendsto.comp
     (z15.continuousAt.tendsto.comp (p183 Z R x).neg)).mul
     z44).mul z44
  have hlim_r:Tendsto (fun k:ℕ =>
    -∫ x,(Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ) *
     (g s₀ i a x - (p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x)*(η x:ℂ))
    atTop (𝓝 (-∫ x,du i a x*(η x:ℂ))):=by
   refine Tendsto.neg ?_
   refine tendsto_integral_of_dominated_convergence
    (fun x=>Real.exp (p219 Z N)*(‖g s₀ i a x‖+p211 Z N*‖ψ s₀ x‖)*‖(η x:ℂ)‖)
    ?_ ?_ ?_ ?_
   ·
    intro k
    have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
    exact ((z13.comp (z15.comp
     (p157 Z R hε).continuous.neg)).aestronglyMeasurable.mul
     ((hg_mem s₀ i a).aestronglyMeasurable.sub
      ((z13.comp (p141 Z R hε i a).continuous).aestronglyMeasurable.mul
       hψ_mem.aestronglyMeasurable))).mul hη_mem.aestronglyMeasurable
   ·
    have hgi:=(hg_mem s₀ i a).norm.integrable_mul hη_mem.norm
    have hψi:=(hψ_mem.norm.integrable_mul hη_mem.norm).const_mul (p211 Z N)
    exact ((hgi.add hψi).const_mul (Real.exp (p219 Z N))).congr
     (z11 fun x=>by dsimp only [Pi.add_apply,Pi.mul_apply]; ring)
   ·
    intro k
    have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
    refine z11 fun x=>?_
    rw [norm_mul,norm_mul,z14,Real.norm_eq_abs]
    refine z35 ?_ (z48 _)
    refine mul_le_mul (hexp_bdd _ x) ?_ (z48 _) (z17 _).le
    calc
     ‖g s₀ i a x - (p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x‖
     _ ≤ ‖g s₀ i a x‖+‖(p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x‖:=norm_sub_le _ _
     _ ≤ ‖g s₀ i a x‖+p211 Z N*‖ψ s₀ x‖:=by
      rw [norm_mul,z14,Real.norm_eq_abs]
      gcongr; exact p179 Z R hε i a x
   ·
    filter_upwards [hnc] with x ⟨h1,h2⟩
    exact ((z13.continuousAt.tendsto.comp
     (z15.continuousAt.tendsto.comp (p183 Z R x).neg)).mul
     (z44.sub
      ((z13.continuousAt.tendsto.comp
       (p159 Z R h1 h2 i a)).mul z44))).mul z44
  exact tendsto_nhds_unique (hlim_l.congr hstep) hlim_r
 refine ⟨hu_mem,hdu_mem,hwd_u,hF_mem,fun η hη hη_cs=>?_⟩
 have hη_mem:MemLp (fun x=>(η x:ℂ)) 2 :=
  (z13.comp hη.continuous).memLp_of_hasCompactSupport
   (z12 hη_cs.isCompact fun x hx =>
    subset_tsupport _ (fun h=>hx (by simp [h])))
 have hdη_mem (i:Fin N) (a:Fin 3):MemLp (fun x=>(fderiv ℝ η x (dir i a):ℂ)) 2 :=
  (z13.comp (p128 hη (dir i a))).memLp_of_hasCompactSupport
   (z12 (hη_cs.fderiv ℝ).isCompact fun x hx =>
    subset_tsupport _ (fun h=>hx (by simp [h])))
 have h_eq (k:ℕ):=p90 Z R hgs hg_mem hg s₀ (by positivity:(0:ℝ) < 1 / ((k:ℝ)+1)) η hη hη_cs
 have hdom_du (i:Fin N) (a:Fin 3) (x:Conf N) :
   Real.exp (p219 Z N)*(‖g s₀ i a x‖+p211 Z N*‖ψ s₀ x‖) ≥ 0:=by
  have hnn:0 ≤ p211 Z N:=by
   unfold p211; positivity
  positivity
 have hlim_du (i:Fin N) (a:Fin 3):Tendsto (fun k:ℕ =>
   ∫ x,(Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ) *
    (g s₀ i a x - (p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x) *
    (fderiv ℝ η x (dir i a):ℂ))
   atTop (𝓝 (∫ x,du i a x*(fderiv ℝ η x (dir i a):ℂ))):=by
  refine tendsto_integral_of_dominated_convergence
   (fun x=>Real.exp (p219 Z N)*(‖g s₀ i a x‖+p211 Z N*‖ψ s₀ x‖) *
    ‖(fderiv ℝ η x (dir i a):ℂ)‖) ?_ ?_ ?_ ?_
  ·
   intro k
   have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
   exact ((z13.comp (z15.comp
    (p157 Z R hε).continuous.neg)).aestronglyMeasurable.mul
    ((hg_mem s₀ i a).aestronglyMeasurable.sub
     ((z13.comp (p141 Z R hε i a).continuous).aestronglyMeasurable.mul
      hψ_mem.aestronglyMeasurable))).mul (hdη_mem i a).aestronglyMeasurable
  ·
   exact ((((hg_mem s₀ i a).norm.integrable_mul (hdη_mem i a).norm).add
    ((hψ_mem.norm.integrable_mul (hdη_mem i a).norm).const_mul (p211 Z N))).const_mul
    (Real.exp (p219 Z N))).congr (z11 fun x=>by dsimp only [Pi.add_apply,Pi.mul_apply]; ring)
  ·
   intro k
   have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
   refine z11 fun x=>?_
   rw [norm_mul,norm_mul,z14,Real.norm_eq_abs]
   refine z35 (mul_le_mul (hexp_bdd _ x) ?_ (z48 _) (z17 _).le) (z48 _)
   calc
    ‖g s₀ i a x - (p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x‖
    _ ≤ ‖g s₀ i a x‖+‖(p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x‖:=norm_sub_le _ _
    _ ≤ ‖g s₀ i a x‖+p211 Z N*‖ψ s₀ x‖:=by
     rw [norm_mul,z14,Real.norm_eq_abs]; gcongr; exact p179 Z R hε i a x
  ·
   filter_upwards [hnc] with x ⟨h1,h2⟩
   exact ((z13.continuousAt.tendsto.comp
    (z15.continuousAt.tendsto.comp (p183 Z R x).neg)).mul
    (z44.sub
     ((z13.continuousAt.tendsto.comp
      (p159 Z R h1 h2 i a)).mul z44))).mul z44
 have hlim_u:Tendsto (fun k:ℕ =>
   ∫ x,(Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ)*ψ s₀ x*(η x:ℂ))
   atTop (𝓝 (∫ x,u x*(η x:ℂ))):=by
  refine tendsto_integral_of_dominated_convergence
   (fun x=>Real.exp (p219 Z N)*‖ψ s₀ x*(η x:ℂ)‖) ?_ ?_ ?_ ?_
  ·
   intro k
   have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
   exact ((z13.comp (z15.comp
    (p157 Z R hε).continuous.neg)).aestronglyMeasurable.mul hψ_mem.aestronglyMeasurable).mul
    hη_mem.aestronglyMeasurable
  · exact (hψ_mem.integrable_mul hη_mem).norm.const_mul _
  ·
   intro k; refine z11 fun x=>?_
   rw [mul_assoc,norm_mul,z14,Real.norm_eq_abs]
   exact z35 (hexp_bdd _ x) (z48 _)
  ·
   refine z11 fun x =>
    ((z13.continuousAt.tendsto.comp
     (z15.continuousAt.tendsto.comp (p183 Z R x).neg)).mul
     z44).mul z44
 have hlim_dfdu (i:Fin N) (a:Fin 3):Tendsto (fun k:ℕ =>
   ∫ x,(p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ) *
    ((Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ) *
     (g s₀ i a x - (p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x))*(η x:ℂ))
   atTop (𝓝 (∫ x,(df₀ i a x:ℂ)*du i a x*(η x:ℂ))):=by
  refine tendsto_integral_of_dominated_convergence
   (fun x=>p211 Z N*Real.exp (p219 Z N) *
    (‖g s₀ i a x‖+p211 Z N*‖ψ s₀ x‖)*‖(η x:ℂ)‖) ?_ ?_ ?_ ?_
  ·
   intro k
   have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
   exact ((z13.comp (p141 Z R hε i a).continuous).aestronglyMeasurable.mul
    ((z13.comp (z15.comp
     (p157 Z R hε).continuous.neg)).aestronglyMeasurable.mul
     ((hg_mem s₀ i a).aestronglyMeasurable.sub
      ((z13.comp (p141 Z R hε i a).continuous).aestronglyMeasurable.mul
       hψ_mem.aestronglyMeasurable)))).mul hη_mem.aestronglyMeasurable
  ·
   exact ((((hg_mem s₀ i a).norm.integrable_mul hη_mem.norm).add
    ((hψ_mem.norm.integrable_mul hη_mem.norm).const_mul (p211 Z N))).const_mul
    (p211 Z N*Real.exp (p219 Z N))).congr
    (z11 fun x=>by dsimp only [Pi.add_apply,Pi.mul_apply]; ring)
  ·
   intro k
   have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
   refine z11 fun x=>?_
   rw [norm_mul,norm_mul,norm_mul,z14,z14,Real.norm_eq_abs,Real.norm_eq_abs]
   refine z35 ?_ (z48 _)
   rw [mul_assoc]
   refine mul_le_mul (p179 Z R hε i a x) ?_ (by positivity) (by unfold p211; positivity)
   refine mul_le_mul (hexp_bdd _ x) ?_ (z48 _) (z17 _).le
   calc
    ‖g s₀ i a x - (p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x‖
    _ ≤ ‖g s₀ i a x‖+‖(p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x‖:=norm_sub_le _ _
    _ ≤ ‖g s₀ i a x‖+p211 Z N*‖ψ s₀ x‖:=by
     rw [norm_mul,z14,Real.norm_eq_abs]; gcongr; exact p179 Z R hε i a x
  ·
   filter_upwards [hnc] with x ⟨h1,h2⟩
   exact ((z13.continuousAt.tendsto.comp
    (p159 Z R h1 h2 i a)).mul
    ((z13.continuousAt.tendsto.comp
     (z15.continuousAt.tendsto.comp (p183 Z R x).neg)).mul
     (z44.sub
      ((z13.continuousAt.tendsto.comp
       (p159 Z R h1 h2 i a)).mul z44)))).mul z44
 let Bpot:Conf N→ℝ:=fun x =>
  |1+E| + (3 / 2:ℝ)*(N:ℝ)*p211 Z N^2 +
   (∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*((5 / 2:ℝ)*(1 / dist (x i) (R m))+1 / 2)) +
   (∑ i:Fin N,∑ j:Fin N,if i < j then (5 / 2:ℝ)*(1 / dist (x i) (x j))+1 / 2 else 0)
 have hBpot_mem:MemLp (fun x=>(Bpot x:ℂ)*ψ s₀ x) 2:=by
  have hconst:MemLp (fun x:Conf N=>((|1+E| + (3 / 2:ℝ)*(N:ℝ)*p211 Z N^2:ℝ):ℂ)*ψ s₀ x) 2 :=
   hψ_mem.const_mul _
  have h1:MemLp (fun x:Conf N=>∑ i:Fin N,∑ m:Fin M,
    ((Z m:ℝ):ℂ)*((5 / 2:ℂ)*(((1 / dist (x i) (R m):ℝ):ℂ)*ψ s₀ x)+(1 / 2:ℂ)*ψ s₀ x)) 2 :=
   memLp_finsetSum _ fun i _=>memLp_finsetSum _ fun m _ =>
    (((p192 hψ_mem (hg_mem s₀ i) (hgw i) (R m)).const_mul _).add (hψ_mem.const_mul _)).const_mul _
  have h2:MemLp (fun x:Conf N=>∑ i:Fin N,∑ j:Fin N,
    if i < j then (5 / 2:ℂ)*(((1 / dist (x i) (x j):ℝ):ℂ)*ψ s₀ x)+(1 / 2:ℂ)*ψ s₀ x else 0) 2 :=
   memLp_finsetSum _ fun i _=>memLp_finsetSum _ fun j _=>by
    by_cases hij : i < j
    ·
     simp only [hij,↓reduceIte]
     exact ((p105 (ne_of_lt hij) hψ_mem (hg_mem s₀ i) (hgw i)).const_mul _).add (hψ_mem.const_mul _)
    · simp only [hij,↓reduceIte]; exact MemLp.zero
  refine ((hconst.add h1).add h2).ae_eq (z11 fun x=>?_)
  dsimp only [Pi.add_apply,Bpot]; push_cast
  simp_rw [add_mul,Finset.sum_mul]
  congr 1; congr 1
  · refine z18 rfl fun i _=>z18 rfl fun m _=>by ring
  ·
   refine z18 rfl fun i _=>z18 rfl fun j _=>by
    by_cases hij : i < j <;> simp [hij]; ring
 have hBpot_nn (x:Conf N):0 ≤ Bpot x:=by
  unfold Bpot
  have h1:0 ≤ ∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*((5 / 2:ℝ)*(1 / dist (x i) (R m))+1 / 2) :=
   Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _ =>
    z65 (Nat.cast_nonneg _) (by positivity)
  have h2:0 ≤ ∑ i:Fin N,∑ j:Fin N,if i < j then (5 / 2:ℝ)*(1 / dist (x i) (x j))+1 / 2 else 0 :=
   Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>by split_ifs <;> positivity
  positivity
 have hlim_c:Tendsto (fun k:ℕ =>
   ∫ x,((1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p250 Z R (1 / ((k:ℝ)+1)) i a x^2 -
    (p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x):ℝ):ℂ) *
    ((Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ)*ψ s₀ x)*(η x:ℂ))
   atTop (𝓝 (∫ x,(c₀ x:ℂ)*u x*(η x:ℂ))):=by
  refine tendsto_integral_of_dominated_convergence
   (fun x=>Real.exp (p219 Z N)*‖(Bpot x:ℂ)*ψ s₀ x*(η x:ℂ)‖) ?_ ?_ ?_ ?_
  ·
   intro k
   have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
   have hm_d2 (i:Fin N) (a:Fin 3):Continuous (p243 Z R (1 / ((k:ℝ)+1)) i a) :=
    (p128 (p141 Z R hε i a) (dir i a)).congr
     fun x=>p109 Z R hε x i a
   have hm_V:Measurable (p263 (N:=N) Z R):=by
    unfold p263
    exact (z23 _ fun i _=>(z23 _ fun m _ =>
     z39.div ((measurable_pi_apply i).dist z39)).neg).add
     (z23 _ fun i _=>z23 _ fun j _=>by
      split_ifs
      · exact z39.div ((measurable_pi_apply i).dist (measurable_pi_apply j))
      · exact z39)
   have hm_c:Measurable (fun x:Conf N =>
     1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p250 Z R (1 / ((k:ℝ)+1)) i a x^2 -
      (p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x)) :=
    (z39.add (z39.mul (z23 _ fun i _ =>
     z23 _ fun a _ =>
      ((p141 Z R hε i a).continuous.pow 2).measurable))).sub
     (hm_V.sub (z39.mul (z23 _ fun i _ =>
      z23 _ fun a _=>(hm_d2 i a).measurable)))
   exact ((z13.measurable.comp hm_c).aestronglyMeasurable.mul
    ((z13.comp (z15.comp
     (p157 Z R hε).continuous.neg)).aestronglyMeasurable.mul hψ_mem.aestronglyMeasurable)).mul
    hη_mem.aestronglyMeasurable
  · exact (hBpot_mem.integrable_mul hη_mem).norm.const_mul _
  ·
   intro k
   have hε : (0:ℝ) < 1 / ((k:ℝ)+1):=by positivity
   filter_upwards [hnc] with x ⟨h1,h2⟩
   have hV_bd:|p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x| ≤
     (∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*((5 / 2:ℝ)*(1 / dist (x i) (R m))+1 / 2)) +
     (∑ i:Fin N,∑ j:Fin N,if i < j then (5 / 2:ℝ)*(1 / dist (x i) (x j))+1 / 2 else 0):=by
    rw [p158]; unfold p263
    simp_rw [dist_eq_norm]
    have hs1:|(-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*(1 / ‖x i - R m‖ -
      (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - R m)))| ≤
      ∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*((5 / 2:ℝ)*(1 / ‖x i - R m‖)+1 / 2):=by
     rw [abs_neg]
     refine (z20 _ _).trans (z19 fun i _ =>
      (z20 _ _).trans (z19 fun m _=>?_))
     rw [abs_mul,z62 (Nat.cast_nonneg _)]
     refine z34 ?_ (Nat.cast_nonneg _)
     have hl:=p210 hε (sub_ne_zero.mpr (h1 i m))
     calc
      |1 / ‖x i - R m‖ - (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - R m)|
      _ ≤ |1 / ‖x i - R m‖| + |(1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - R m)| := abs_sub _ _
      _=1 / ‖x i - R m‖+(1 / 2:ℝ) * |p264 (1 / ((k:ℝ)+1)) (x i - R m)| := by
       rw [z62 (by positivity),abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
      _ ≤ 1 / ‖x i - R m‖+(1 / 2:ℝ)*(3 / ‖x i - R m‖+1):=by linarith
      _=(5 / 2:ℝ)*(1 / ‖x i - R m‖)+1 / 2:=by ring
    have hs2:|∑ i:Fin N,∑ j:Fin N,if i < j then
      (1 / ‖x i - x j‖ - (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - x j)) else 0| ≤
      ∑ i:Fin N,∑ j:Fin N,if i < j then (5 / 2:ℝ)*(1 / ‖x i - x j‖)+1 / 2 else 0:=by
     refine (z20 _ _).trans (z19 fun i _ =>
      (z20 _ _).trans (z19 fun j _=>?_))
     split_ifs with hij
     ·
      have hl:=p210 hε (sub_ne_zero.mpr (h2 i j (ne_of_lt hij)))
      calc
       |1 / ‖x i - x j‖ - (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - x j)|
       _ ≤ |1 / ‖x i - x j‖| + |(1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - x j)| := abs_sub _ _
       _=1 / ‖x i - x j‖+(1 / 2:ℝ) * |p264 (1 / ((k:ℝ)+1)) (x i - x j)| := by
        rw [z62 (by positivity),abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
       _ ≤ 1 / ‖x i - x j‖+(1 / 2:ℝ)*(3 / ‖x i - x j‖+1):=by linarith
       _=(5 / 2:ℝ)*(1 / ‖x i - x j‖)+1 / 2:=by ring
     · norm_num
    have hrew:(∑ i:Fin N,-∑ m:Fin M,(Z m:ℝ) / ‖x i - R m‖) +
      (∑ i:Fin N,∑ j:Fin N,if i < j then 1 / ‖x i - x j‖ else 0) -
      (-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*((1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - R m)) +
       (1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,if i < j then p264 (1 / ((k:ℝ)+1)) (x i - x j) else 0) =
      (-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*(1 / ‖x i - R m‖ -
       (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - R m))) +
      (∑ i:Fin N,∑ j:Fin N,if i < j then
       (1 / ‖x i - x j‖ - (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - x j)) else 0):=by
     have ha1:(-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*(1 / ‖x i - R m‖ -
       (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - R m))) =
       (∑ i:Fin N,-∑ m:Fin M,(Z m:ℝ) / ‖x i - R m‖) -
       (-∑ i:Fin N,∑ m:Fin M,(Z m:ℝ)*((1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - R m))):=by
      simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.sum_neg_distrib,div_eq_mul_inv,one_mul]
      ring
     have ha2:(∑ i:Fin N,∑ j:Fin N,if i < j then
       (1 / ‖x i - x j‖ - (1 / 2:ℝ)*p264 (1 / ((k:ℝ)+1)) (x i - x j)) else 0) =
       (∑ i:Fin N,∑ j:Fin N,if i < j then 1 / ‖x i - x j‖ else 0) -
       (1 / 2:ℝ)*∑ i:Fin N,∑ j:Fin N,if i < j then p264 (1 / ((k:ℝ)+1)) (x i - x j) else 0:=by
      simp_rw [z24,← Finset.sum_sub_distrib]
      refine z18 rfl fun i _=>z18 rfl fun j _=>by split_ifs <;> ring
     rw [ha1,ha2]; ring
    rw [hrew]; exact (abs_add_le _ _).trans (add_le_add hs1 hs2)
   have hcoeff_bd:|1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p250 Z R (1 / ((k:ℝ)+1)) i a x^2 -
     (p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x)| ≤
     Bpot x:=by
    have hdf_bd:|(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p250 Z R (1 / ((k:ℝ)+1)) i a x^2| ≤
      (3 / 2:ℝ)*(N:ℝ)*p211 Z N^2:=by
     rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
     have hs:|∑ i:Fin N,∑ a:Fin 3,p250 Z R (1 / ((k:ℝ)+1)) i a x^2| ≤
       3*(N:ℝ)*p211 Z N^2:=by
      calc
       _ ≤ ∑ i:Fin N,∑ a:Fin 3,|p250 Z R (1 / ((k:ℝ)+1)) i a x^2| :=
         (z20 _ _).trans
          (z19 fun _ _=>z20 _ _)
       _ ≤ ∑ _i:Fin N,∑ _a:Fin 3,p211 Z N^2:=by
        refine z19 fun i _=>z19 fun a _=>?_
        rw [z62 (z49 _)]
        exact by simpa [sq_abs] using pow_le_pow_left₀ (z63 _) (p179 Z R hε i a x) 2
       _=_:=by simp; ring
     linarith
    dsimp only [Bpot]
    calc
     _ ≤ |1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p250 Z R (1 / ((k:ℝ)+1)) i a x^2| +
        |p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x| :=
       abs_sub _ _
     _ ≤ |1+E| + |(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p250 Z R (1 / ((k:ℝ)+1)) i a x^2| +
        |p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x| :=
       add_le_add_left (abs_add_le _ _) _
     _ ≤ _:=by linarith
   rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,
     z14,z14,z14,z14,
     Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,z16 (hBpot_nn x)]
   have hl:|1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p250 Z R (1 / ((k:ℝ)+1)) i a x^2 -
      (p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x)| *
      (|Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x)| * ‖ψ s₀ x‖) * |η x| ≤
     Bpot x*(Real.exp (p219 Z N)*‖ψ s₀ x‖) * |η x| := by
    refine z35 (mul_le_mul hcoeff_bd ?_ (by positivity) (hBpot_nn x)) (z63 _)
    exact z35 (hexp_bdd _ x) (z48 _)
   linarith
  ·
   filter_upwards [hnc] with x ⟨h1,h2⟩
   have ht_c:Tendsto (fun k:ℕ =>
     1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p250 Z R (1 / ((k:ℝ)+1)) i a x^2 -
      (p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x))
     atTop (𝓝 (c₀ x)) :=
    (z44.add (z44.mul
     (tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun a _ =>
      (p159 Z R h1 h2 i a).pow 2))).sub
     (p16 Z R h1 h2)
   exact ((z13.continuousAt.tendsto.comp ht_c).mul
    ((z13.continuousAt.tendsto.comp
     (z15.continuousAt.tendsto.comp (p183 Z R x).neg)).mul
     z44)).mul z44
 have hlhs_lim:Tendsto (fun k:ℕ =>
   ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
    ∫ x,(Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ) *
     (g s₀ i a x - (p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x) *
     (fderiv ℝ η x (dir i a):ℂ)) +
   ∫ x,(Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ)*ψ s₀ x*(η x:ℂ))
   atTop (𝓝 (((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,∫ x,du i a x*(fderiv ℝ η x (dir i a):ℂ)) +
    ∫ x,u x*(η x:ℂ))) :=
  (z44.mul (tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun a _ =>
   hlim_du i a)).add hlim_u
 have hrhs_lim:Tendsto (fun k:ℕ =>
   (∑ i:Fin N,∑ a:Fin 3,
    ∫ x,(p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ) *
     ((Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ) *
      (g s₀ i a x - (p250 Z R (1 / ((k:ℝ)+1)) i a x:ℂ)*ψ s₀ x))*(η x:ℂ)) +
   ∫ x,((1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p250 Z R (1 / ((k:ℝ)+1)) i a x^2 -
    (p263 Z R x - (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,p243 Z R (1 / ((k:ℝ)+1)) i a x):ℝ):ℂ) *
    ((Real.exp (-p257 Z R (1 / ((k:ℝ)+1)) x):ℂ)*ψ s₀ x)*(η x:ℂ))
   atTop (𝓝 ((∑ i:Fin N,∑ a:Fin 3,∫ x,(df₀ i a x:ℂ)*du i a x*(η x:ℂ)) +
    ∫ x,(c₀ x:ℂ)*u x*(η x:ℂ))) :=
  (tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun a _=>hlim_dfdu i a).add hlim_c
 have hF_split:(∑ i:Fin N,∑ a:Fin 3,∫ x,(df₀ i a x:ℂ)*du i a x*(η x:ℂ)) +
   ∫ x,(c₀ x:ℂ)*u x*(η x:ℂ)=∫ x,F x*(η x:ℂ):=by
  have h1:∀ i a,Integrable (fun x=>(df₀ i a x:ℂ)*du i a x*(η x:ℂ)):=fun i a =>
   (p212 (p89 Z R i a) (p156 Z R i a) (hdu_mem i a)).integrable_mul hη_mem
  have h2:Integrable (fun x=>(c₀ x:ℂ)*u x*(η x:ℂ)) :=
   (p212 hc0_meas hc0_bdd hu_mem).integrable_mul hη_mem
  dsimp only [F]; simp_rw [add_mul,Finset.sum_mul]
  rw [integral_add (integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>h1 i a) h2]
  congr 1
  rw [integral_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>h1 i a]
  exact z18 rfl fun i _=>(integral_finsetSum _ fun a _=>h1 i a).symm
 rw [← hF_split]
 exact tendsto_nhds_unique (hlhs_lim.congr h_eq) hrhs_lim
lemma p47:IntegrableOn (fun τ : ℝ=>Real.exp (-τ)) (Set.Ioi 0) volume:=by
 simpa using integrableOn_exp_mul_Ioi (by norm_num:(-1:ℝ) < 0) (0:ℝ)
lemma p91:∫ τ in Set.Ioi (0:ℝ),Real.exp (-τ)=1:=by
 have h:=integral_exp_mul_Ioi (by norm_num:(-1:ℝ) < 0) (0:ℝ)
 simpa using h
lemma p0 :
  IntegrableOn (fun τ : ℝ=>Real.exp (-τ)*τ^(-(1 / 2:ℝ))) (Set.Ioi 0) volume:=by
 have hsplit:Set.Ioi (0:ℝ)=Set.Ioc 0 1 ∪ Set.Ioi 1:=by
  ext x; simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioc]
  constructor
  ·
   intro hx; by_cases h:x ≤ 1
   · exact Or.inl ⟨hx,h⟩
   · exact Or.inr (lt_of_not_ge h)
  · rintro (⟨hx,_⟩ | hx) <;> linarith
 rw [hsplit]
 refine IntegrableOn.union ?_ ?_
 ·
  have hrpow:IntegrableOn (fun τ : ℝ=>τ^(-(1 / 2:ℝ))) (Set.Ioc 0 1) volume :=
   (intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:ℝ) < -(1 / 2))).1
  refine hrpow.mono' ?_ ?_
  ·
   exact (z15.comp continuous_neg).aestronglyMeasurable.mul
    ((measurable_id.pow_const _).aestronglyMeasurable)
  ·
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
   have hpos:0 < τ:=hτ.1
   rw [z16 (z65 (z17 _).le (z51 hpos _).le)]
   exact mul_le_of_le_one_left (z51 hpos _).le
    (Real.exp_le_one_iff.mpr (by linarith))
 ·
  have hexp:IntegrableOn (fun τ : ℝ=>Real.exp (-τ)) (Set.Ioi 1) volume:=by
   simpa using integrableOn_exp_mul_Ioi (by norm_num:(-1:ℝ) < 0) (1:ℝ)
  refine hexp.mono' ?_ ?_
  ·
   exact (z15.comp continuous_neg).aestronglyMeasurable.mul
    ((measurable_id.pow_const _).aestronglyMeasurable)
  ·
   filter_upwards [ae_restrict_mem z45] with τ hτ
   have hge:1 ≤ τ:=le_of_lt hτ
   rw [z16 (z65 (z17 _).le (z51 (by linarith) _).le)]
   have hpow:τ^(-(1 / 2:ℝ)) ≤ 1:=by
    rw [z54 (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hge (by norm_num))
   exact mul_le_of_le_one_right (z17 _).le hpow
lemma p48 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3)
  {f:Conf N→ℂ} (hf:MemLp f 2) :
  ∫⁻ x:Conf N,‖p247 t i a f x‖ₑ^2 ≤
   ENNReal.ofReal (2 / (Real.pi*t))*∫⁻ y:Conf N,‖f y‖ₑ^2:=by
 let g:Conf N→ℂ:=fun y=>(‖f y‖ : ℂ)
 have hg_meas:AEMeasurable g volume :=
  (z13.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable.norm)
 have hle:=p81 (p74 ht i a)
  (p133 t i a).abs hg_meas
 have hpw (x:Conf N):‖p247 t i a f x‖ₑ ≤ ‖∫ y:Conf N,((|p260 t i a (x - y)| : ℝ):ℂ)*g y‖ₑ:=by
  have hint_real:Integrable (fun y:Conf N => |p260 t i a (x - y)| * ‖f y‖) volume:=by
   refine (p45 ht i a hf x).norm.congr (z11 fun y=>?_)
   simp [Real.norm_eq_abs]
  have h1:‖p247 t i a f x‖ₑ ≤ ∫⁻ y:Conf N,ENNReal.ofReal (|p260 t i a (x - y)| * ‖f y‖):=by
   refine (enorm_integral_le_lintegral_enorm _).trans_eq (z47 fun y=>?_)
   rw [← ofReal_norm,norm_mul,z14,Real.norm_eq_abs]
  have h2:∫⁻ y:Conf N,ENNReal.ofReal (|p260 t i a (x - y)| * ‖f y‖) =
    ENNReal.ofReal (∫ y:Conf N,|p260 t i a (x - y)| * ‖f y‖) :=
   (z37 hint_real
    (z11 fun _=>z65 (z63 _) (z48 _))).symm
  have h3:∫ y:Conf N,((|p260 t i a (x - y)| : ℝ):ℂ)*g y =
    ((∫ y:Conf N,|p260 t i a (x - y)| * ‖f y‖ : ℝ):ℂ):=by
   have hc:=Complex.ofRealCLM.integral_comp_comm hint_real
   simpa [g,Complex.ofReal_mul] using hc
  have hnn:0 ≤ ∫ y:Conf N,|p260 t i a (x - y)| * ‖f y‖ :=
   integral_nonneg fun _=>z65 (z63 _) (z48 _)
  rw [h3,← ofReal_norm (Complex.ofReal _),z14,z16 hnn]
  exact h1.trans_eq h2
 have hle':∫⁻ x:Conf N,‖p247 t i a f x‖ₑ^2 ≤
   (∫⁻ z:Conf N,‖|p260 t i a z|‖ₑ)^2*∫⁻ y:Conf N,‖g y‖ₑ^2 :=
  (lintegral_mono fun x=>pow_le_pow_left' (hpw x) 2).trans hle
 have hg_norm:∫⁻ y:Conf N,‖g y‖ₑ^2=∫⁻ y:Conf N,‖f y‖ₑ^2 :=
  z47 fun y=>by
   dsimp only [g]; rw [← ofReal_norm,z14,z16 (z48 _),ofReal_norm]
 have hnorm1:∫⁻ z:Conf N,‖|p260 t i a z|‖ₑ=ENNReal.ofReal (Real.sqrt (2 / (Real.pi*t))):=by
  calc
   ∫⁻ z:Conf N,‖|p260 t i a z|‖ₑ
   _=∫⁻ z:Conf N,ENNReal.ofReal |p260 t i a z| :=
    z47 fun z=>by rw [← ofReal_norm,z16 (z63 _)]
   _=ENNReal.ofReal (∫ z:Conf N,|p260 t i a z|) :=
    (z37 (p74 ht i a)
     (z11 fun _=>z63 _)).symm
   _=_:=by rw [p99 ht i a]
 rw [hg_norm,hnorm1,← z32 (Real.sqrt_nonneg _) 2,
   Real.sq_sqrt (by positivity:(0:ℝ) ≤ 2 / (Real.pi*t))] at hle'
 exact hle'
noncomputable def p245 {N:ℕ} (F:Conf N→ℂ) (x:Conf N):ℂ :=
 ∫ τ in Set.Ioi (0:ℝ),(Real.exp (-τ):ℂ)*p254 τ F x
noncomputable def p237 {N:ℕ} (i:Fin N) (a:Fin 3) (F:Conf N→ℂ) (x:Conf N):ℂ :=
 ∫ τ in Set.Ioi (0:ℝ),(Real.exp (-τ):ℂ)*p247 τ i a F x
lemma p40 {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {f g:α → ENNReal} (hf:AEMeasurable f μ) (hg:AEMeasurable g μ) :
  (∫⁻ x,f x*g x ∂μ)^2 ≤ (∫⁻ x,f x^2 ∂μ)*(∫⁻ x,g x^2 ∂μ):=by
 have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
 have hsq:=pow_le_pow_left' h 2
 have h1:(∫⁻ a,f a^(2:ℝ) ∂μ)^(1 / (2:ℝ))*(∫⁻ a,g a^(2:ℝ) ∂μ)^(1 / (2:ℝ)) =
   ((∫⁻ a,f a^2 ∂μ)^(1 / (2:ℝ)))*((∫⁻ a,g a^2 ∂μ)^(1 / (2:ℝ))):=by
  simp only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,z29]
 rw [h1,mul_pow,← z29 (_^_),← z29 (_^_),
   ← z31,← z31] at hsq
 simpa [Pi.mul_apply] using hsq
lemma p8 {N:ℕ} :
  StronglyMeasurable (fun q:(ℝ × Conf N) × Conf N=>p265 q.1.1 (q.1.2 - q.2)):=by
 refine Measurable.stronglyMeasurable ?_
 unfold p265 p259 p258
 refine Finset.measurable_prod _ fun i _=>Finset.measurable_prod _ fun a _=>?_
 have ht:Measurable (fun q:(ℝ × Conf N) × Conf N=>q.1.1) :=
  z42.comp z42
 have hcoord:Measurable (fun q:(ℝ × Conf N) × Conf N=>((q.1.2 - q.2) i).ofLp a) :=
  (p215 a).measurable.comp ((measurable_pi_apply i).comp
   ((z43.comp z42).sub z43))
 exact ((z39.mul ht).pow_const _).mul
  (z15.measurable.comp (((hcoord.pow_const 2).div (z39.mul ht)).neg))
lemma p7 {N:ℕ} (i:Fin N) (a:Fin 3) :
  StronglyMeasurable (fun q:(ℝ × Conf N) × Conf N=>p260 q.1.1 i a (q.1.2 - q.2)):=by
 refine Measurable.stronglyMeasurable ?_
 unfold p260
 have ht:Measurable (fun q:(ℝ × Conf N) × Conf N=>q.1.1) :=
  z42.comp z42
 have hcoord:Measurable (fun q:(ℝ × Conf N) × Conf N=>((q.1.2 - q.2) i).ofLp a) :=
  (p215 a).measurable.comp ((measurable_pi_apply i).comp
   ((z43.comp z42).sub z43))
 exact (hcoord.div ht).neg.mul (p8.measurable)
lemma p4 {N:ℕ} {F:Conf N→ℂ} (hF:MemLp F 2) :
  StronglyMeasurable (fun p:ℝ × Conf N=>p254 p.1 F p.2):=by
 let F₀ : Conf N→ℂ:=hF.aestronglyMeasurable.mk F
 have hF₀_sm:StronglyMeasurable F₀:=hF.aestronglyMeasurable.stronglyMeasurable_mk
 have hF₀_ae:F =ᵐ[volume] F₀:=hF.aestronglyMeasurable.ae_eq_mk
 have heq:(fun p:ℝ × Conf N=>p254 p.1 F p.2) =
   fun p:ℝ × Conf N=>∫ y:Conf N,(p265 p.1 (p.2 - y):ℂ)*F₀ y:=by
  funext p; unfold p254
  refine z36 ?_
  filter_upwards [hF₀_ae] with y hy; rw [hy]
 rw [heq]
 exact ((z13.comp_stronglyMeasurable p8).mul
  (hF₀_sm.comp_measurable z43)).integral_prod_right'
lemma p3 {N:ℕ} (i:Fin N) (a:Fin 3)
  {F:Conf N→ℂ} (hF:MemLp F 2) :
  StronglyMeasurable (fun p:ℝ × Conf N=>p247 p.1 i a F p.2):=by
 let F₀ : Conf N→ℂ:=hF.aestronglyMeasurable.mk F
 have hF₀_sm:StronglyMeasurable F₀:=hF.aestronglyMeasurable.stronglyMeasurable_mk
 have hF₀_ae:F =ᵐ[volume] F₀:=hF.aestronglyMeasurable.ae_eq_mk
 have heq:(fun p:ℝ × Conf N=>p247 p.1 i a F p.2) =
   fun p:ℝ × Conf N=>∫ y:Conf N,(p260 p.1 i a (p.2 - y):ℂ)*F₀ y:=by
  funext p; unfold p247
  refine z36 ?_
  filter_upwards [hF₀_ae] with y hy; rw [hy]
 rw [heq]
 exact ((z13.comp_stronglyMeasurable (p7 i a)).mul
  (hF₀_sm.comp_measurable z43)).integral_prod_right'
lemma p9 {N:ℕ} {f:Conf N→ℂ}
  (hm:AEStronglyMeasurable f volume) (hlt:∫⁻ x:Conf N,‖f x‖ₑ^2 < ⊤) :
  MemLp f 2:=by
 rw [memLp_two_iff_integrable_sq_norm hm]
 refine ⟨hm.norm.pow 2,?_⟩
 rw [hasFiniteIntegral_iff_enorm]
 refine (lintegral_mono fun x=>?_).trans_lt hlt
 rw [← ofReal_norm,z16 (z49 _),z32 (z48 _),ofReal_norm]
lemma p57 {N:ℕ} {f:Conf N→ℂ} (hf:MemLp f 2) :
  ∫⁻ x:Conf N,‖f x‖ₑ^2 < ⊤:=by
 have h:=hf.eLpNorm_lt_top
 rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
 simp only [ENNReal.toReal_ofNat,one_div] at h
 have hp:=z27 (by norm_num:(0:ℝ) ≤ 2) h.ne
 rw [← z31] at hp
 simpa using hp
lemma p184 {N:ℕ} {F:Conf N→ℂ} (hF:MemLp F 2) :
  MemLp (p245 F) 2:=by
 have hsm_prod:=p4 hF
 have hsm_res:StronglyMeasurable (p245 F):=by
  unfold p245
  exact (((z13.comp (z15.comp continuous_neg)).stronglyMeasurable.comp_measurable
   z42).mul hsm_prod).integral_prod_left'
 have hpw (x:Conf N):‖p245 F x‖ₑ^2 ≤
   ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F x‖ₑ^2:=by
  have h1:‖p245 F x‖ₑ ≤
    ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ / 2)) *
     (ENNReal.ofReal (Real.exp (-τ / 2))*‖p254 τ F x‖ₑ):=by
   refine (enorm_integral_le_lintegral_enorm _).trans_eq (z47 fun τ=>?_)
   rw [enorm_mul,← ofReal_norm,z14,z16 (z17 _).le,
     ← mul_assoc,← z25 (z17 _).le,← z52]
   congr 2; ring
  have hm_x:Measurable (fun τ : ℝ=>p254 τ F x) :=
   (hsm_prod.comp_measurable (measurable_id.prodMk z39)).measurable
  have hm_w:Measurable (fun τ : ℝ=>ENNReal.ofReal (Real.exp (-τ / 2))) :=
   (z15.measurable.comp ((measurable_id (α:=ℝ)).neg.div_const 2)).ennreal_ofReal
  have hcs:(∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ / 2)) *
     (ENNReal.ofReal (Real.exp (-τ / 2))*‖p254 τ F x‖ₑ))^2 ≤
    (∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ / 2))^2) *
     ∫⁻ τ in Set.Ioi (0:ℝ),(ENNReal.ofReal (Real.exp (-τ / 2))*‖p254 τ F x‖ₑ)^2 :=
   p40 (μ:=volume.restrict (Set.Ioi (0:ℝ)))
    hm_w.aemeasurable (hm_w.mul hm_x.enorm).aemeasurable
  have hsq_e (τ : ℝ):(ENNReal.ofReal (Real.exp (-τ / 2)))^2=ENNReal.ofReal (Real.exp (-τ)):=by
   rw [← z32 (z17 _).le 2,← Real.exp_nat_mul]; congr 2; ring
  have h1e:∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ / 2))^2=1:=by
   simp_rw [hsq_e]
   rw [← z37 p47
    (z11 fun _=>(z17 _).le),p91,ENNReal.ofReal_one]
  calc
   ‖p245 F x‖ₑ^2
   _ ≤ _:=pow_le_pow_left' h1 2
   _ ≤ (∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ / 2))^2) *
      ∫⁻ τ in Set.Ioi (0:ℝ),(ENNReal.ofReal (Real.exp (-τ / 2))*‖p254 τ F x‖ₑ)^2:=hcs
   _=∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F x‖ₑ^2:=by
    rw [h1e,one_mul]; exact z47 fun τ=>by rw [mul_pow,hsq_e]
 have hmeas_swap:Measurable (Function.uncurry fun x τ =>
   ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F x‖ₑ^2) :=
  ((z15.comp continuous_neg).measurable.ennreal_ofReal.comp z43).mul
   ((hsm_prod.measurable.comp (z43.prodMk z42)).enorm.pow_const 2)
 have hle:∫⁻ x:Conf N,‖p245 F x‖ₑ^2 ≤ ∫⁻ y:Conf N,‖F y‖ₑ^2 :=
  calc
   ∫⁻ x:Conf N,‖p245 F x‖ₑ^2
   _ ≤ ∫⁻ x:Conf N,∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F x‖ₑ^2 :=
    lintegral_mono hpw
   _=∫⁻ τ in Set.Ioi (0:ℝ),∫⁻ x:Conf N,ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F x‖ₑ^2 :=
    lintegral_lintegral_swap hmeas_swap.aemeasurable
   _ ≤ ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*∫⁻ y:Conf N,‖F y‖ₑ^2:=by
    refine setLIntegral_mono' z45 fun τ hτ=>?_
    rw [z41 _ _ z26]
    exact z34 (p51 hτ hF.aestronglyMeasurable.aemeasurable)
     (z64 (a:=_))
   _=∫⁻ y:Conf N,‖F y‖ₑ^2:=by
    have hm_e:Measurable (fun τ : ℝ=>ENNReal.ofReal (Real.exp (-τ))) :=
     (z15.measurable.comp (measurable_id (α:=ℝ)).neg).ennreal_ofReal
    rw [lintegral_mul_const _ hm_e,
      ← z37 p47
       (z11 fun _=>(z17 _).le),
      p91,ENNReal.ofReal_one,one_mul]
 exact p9 hsm_res.aestronglyMeasurable (hle.trans_lt (p57 hF))
lemma p161 {N:ℕ} (i:Fin N) (a:Fin 3) {F:Conf N→ℂ} (hF:MemLp F 2) :
  MemLp (p237 i a F) 2:=by
 have hsm_prod:=p3 i a hF
 have hsm_res:StronglyMeasurable (p237 i a F):=by
  unfold p237
  exact (((z13.comp (z15.comp continuous_neg)).stronglyMeasurable.comp_measurable
   z42).mul hsm_prod).integral_prod_left'
 let Cw:ENNReal:=ENNReal.ofReal (∫ τ in Set.Ioi (0:ℝ),Real.exp (-τ)*τ^(-(1 / 2:ℝ)))
 have hCw_eq:∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ)))=Cw :=
  (z37 p0
   (by
     filter_upwards [ae_restrict_mem z45] with τ hτ
     exact z65 (z17 _).le (z51 hτ _).le)).symm
 have hpw (x:Conf N):‖p237 i a F x‖ₑ^2 ≤
   Cw*∫⁻ τ in Set.Ioi (0:ℝ),
    ENNReal.ofReal (Real.exp (-τ)*τ^(1 / 2:ℝ))*‖p247 τ i a F x‖ₑ^2:=by
  have h1:‖p237 i a F x‖ₑ ≤
    ∫⁻ τ in Set.Ioi (0:ℝ),
     ENNReal.ofReal (Real.exp (-τ / 2)*τ^(-(1 / 4:ℝ))) *
      (ENNReal.ofReal (Real.exp (-τ / 2)*τ^(1 / 4:ℝ))*‖p247 τ i a F x‖ₑ):=by
   refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
   filter_upwards [ae_restrict_mem z45] with τ hτ
   have hp:0 < τ:=hτ
   rw [enorm_mul,← ofReal_norm,z14,z16 (z17 _).le,
     ← mul_assoc,← z25 (z65 (z17 _).le (z51 hp _).le)]
   have heq_w:Real.exp (-τ / 2)*τ^(-(1 / 4:ℝ))*(Real.exp (-τ / 2)*τ^(1 / 4:ℝ)) =
     Real.exp (-τ):=by
    calc
     _=(Real.exp (-τ / 2)*Real.exp (-τ / 2))*(τ^(-(1 / 4:ℝ))*τ^(1 / 4:ℝ)):=by ring
     _=Real.exp (-τ)*τ^(-(1 / 4:ℝ)+(1 / 4:ℝ)):=by
      rw [← z52,← z56 hp]; congr 2; ring
     _=Real.exp (-τ):=by simp
   rw [heq_w]
  have hm_x:Measurable (fun τ : ℝ=>p247 τ i a F x) :=
   (hsm_prod.comp_measurable (measurable_id.prodMk z39)).measurable
  have hm_w1:Measurable (fun τ : ℝ=>ENNReal.ofReal (Real.exp (-τ / 2)*τ^(-(1 / 4:ℝ)))) :=
   ((z15.measurable.comp ((measurable_id (α:=ℝ)).neg.div_const 2)).mul
    ((measurable_id (α:=ℝ)).pow_const _)).ennreal_ofReal
  have hm_w2:Measurable (fun τ : ℝ=>ENNReal.ofReal (Real.exp (-τ / 2)*τ^(1 / 4:ℝ))) :=
   ((z15.measurable.comp ((measurable_id (α:=ℝ)).neg.div_const 2)).mul
    ((measurable_id (α:=ℝ)).pow_const _)).ennreal_ofReal
  have hcs:(∫⁻ τ in Set.Ioi (0:ℝ),
     ENNReal.ofReal (Real.exp (-τ / 2)*τ^(-(1 / 4:ℝ))) *
      (ENNReal.ofReal (Real.exp (-τ / 2)*τ^(1 / 4:ℝ))*‖p247 τ i a F x‖ₑ))^2 ≤
    (∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ / 2)*τ^(-(1 / 4:ℝ)))^2) *
     ∫⁻ τ in Set.Ioi (0:ℝ),(ENNReal.ofReal (Real.exp (-τ / 2)*τ^(1 / 4:ℝ))*‖p247 τ i a F x‖ₑ)^2 :=
   p40 (μ:=volume.restrict (Set.Ioi (0:ℝ)))
    hm_w1.aemeasurable (hm_w2.mul hm_x.enorm).aemeasurable
  have hsq1:∫⁻ τ in Set.Ioi (0:ℝ),
    ENNReal.ofReal (Real.exp (-τ / 2)*τ^(-(1 / 4:ℝ)))^2=Cw:=by
   rw [← hCw_eq]
   refine setLIntegral_congr_fun z45 fun τ hτ=>?_
   rw [← z32 (z65 (z17 _).le (z51 hτ _).le) 2,
     mul_pow,← Real.exp_nat_mul,← Real.rpow_natCast,← z53 hτ.le]
   congr 2 <;> norm_num
   ring
  have hsq2:∫⁻ τ in Set.Ioi (0:ℝ),
    (ENNReal.ofReal (Real.exp (-τ / 2)*τ^(1 / 4:ℝ))*‖p247 τ i a F x‖ₑ)^2 =
    ∫⁻ τ in Set.Ioi (0:ℝ),
     ENNReal.ofReal (Real.exp (-τ)*τ^(1 / 2:ℝ))*‖p247 τ i a F x‖ₑ^2:=by
   refine setLIntegral_congr_fun z45 fun τ hτ=>?_
   rw [mul_pow,← z32 (z65 (z17 _).le (z51 hτ _).le) 2,
     mul_pow,← Real.exp_nat_mul,← Real.rpow_natCast,← z53 hτ.le]
   congr 1; congr 1
   rw [show (2:ℕ)*(-τ / 2)=-τ by push_cast; ring,
     show (1 / 4:ℝ)*((2:ℕ):ℝ)=1 / 2 by norm_num]
  calc
   ‖p237 i a F x‖ₑ^2
   _ ≤ _:=pow_le_pow_left' h1 2
   _ ≤ _:=hcs
   _=_:=by rw [hsq1,hsq2]
 have hmeas_swap:Measurable (Function.uncurry fun x τ =>
   ENNReal.ofReal (Real.exp (-τ)*τ^(1 / 2:ℝ))*‖p247 τ i a F x‖ₑ^2) :=
  (((z15.comp continuous_neg).measurable.mul
   (measurable_id.pow_const _)).ennreal_ofReal.comp z43).mul
   ((hsm_prod.measurable.comp (z43.prodMk z42)).enorm.pow_const 2)
 have hle:∫⁻ x:Conf N,‖p237 i a F x‖ₑ^2 ≤
   Cw*ENNReal.ofReal (2 / Real.pi)*Cw*∫⁻ y:Conf N,‖F y‖ₑ^2:=by
  calc
   ∫⁻ x:Conf N,‖p237 i a F x‖ₑ^2
   _ ≤ ∫⁻ x:Conf N,Cw*∫⁻ τ in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.exp (-τ)*τ^(1 / 2:ℝ))*‖p247 τ i a F x‖ₑ^2 :=
    lintegral_mono hpw
   _=Cw*∫⁻ x:Conf N,∫⁻ τ in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.exp (-τ)*τ^(1 / 2:ℝ))*‖p247 τ i a F x‖ₑ^2 :=
    z41 _ _ z26
   _=Cw*∫⁻ τ in Set.Ioi (0:ℝ),∫⁻ x:Conf N,
      ENNReal.ofReal (Real.exp (-τ)*τ^(1 / 2:ℝ))*‖p247 τ i a F x‖ₑ^2:=by
    rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
   _ ≤ Cw*∫⁻ τ in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.exp (-τ)*τ^(1 / 2:ℝ)) *
       (ENNReal.ofReal (2 / (Real.pi*τ))*∫⁻ y:Conf N,‖F y‖ₑ^2):=by
    refine z34 (setLIntegral_mono' z45 fun τ hτ=>?_) (z64 (a:=_))
    rw [z41 _ _ z26]
    exact z34 (p48 hτ i a hF) (z64 (a:=_))
   _=Cw*ENNReal.ofReal (2 / Real.pi)*Cw*∫⁻ y:Conf N,‖F y‖ₑ^2:=by
    have hrw:∫⁻ τ in Set.Ioi (0:ℝ),
       ENNReal.ofReal (Real.exp (-τ)*τ^(1 / 2:ℝ)) *
        (ENNReal.ofReal (2 / (Real.pi*τ))*∫⁻ y:Conf N,‖F y‖ₑ^2) =
      (ENNReal.ofReal (2 / Real.pi)*∫⁻ y:Conf N,‖F y‖ₑ^2) *
       ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ))):=by
     rw [← z41 _ _ (ENNReal.mul_ne_top z26 (p57 hF).ne)]
     refine setLIntegral_congr_fun z45 fun τ hτ=>?_
     have hp:0 < τ:=hτ
     rw [← mul_assoc,← z25 (z65 (z17 _).le (z51 hp _).le)]
     rw [show (ENNReal.ofReal (2 / Real.pi)*∫⁻ y:Conf N,‖F y‖ₑ^2) *
        ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ))) =
       ENNReal.ofReal (2 / Real.pi*(Real.exp (-τ)*τ^(-(1 / 2:ℝ)))) *
        ∫⁻ y:Conf N,‖F y‖ₑ^2 by
      rw [z25 (by positivity:(0:ℝ) ≤ 2 / Real.pi)]; ring]
     congr 2
     rw [show τ^(-(1 / 2:ℝ))=τ^(1 / 2:ℝ) / τ by
      rw [show -(1 / 2:ℝ)=(1 / 2:ℝ) - 1 by norm_num,Real.rpow_sub hp,Real.rpow_one]]
     field_simp [hp.ne',Real.pi_pos.ne']
    rw [hrw,hCw_eq]; ring
 exact p9 hsm_res.aestronglyMeasurable
  (hle.trans_lt (z30
   (z30 (z30 ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
   (p57 hF)))
lemma p30 {N:ℕ} {F g:Conf N→ℂ}
  (hF:MemLp F 2) (hg:MemLp g 2) :
  Integrable (fun p:ℝ × Conf N=>(Real.exp (-p.1):ℂ)*p254 p.1 F p.2*g p.2)
   ((volume.restrict (Set.Ioi (0:ℝ))).prod volume):=by
 have hg_sm:=hg.aestronglyMeasurable.stronglyMeasurable_mk
 have hsm_prod:=p4 hF
 have haesm:AEStronglyMeasurable
   (fun p:ℝ × Conf N=>(Real.exp (-p.1):ℂ)*p254 p.1 F p.2*g p.2)
   ((volume.restrict (Set.Ioi (0:ℝ))).prod volume):=by
  refine (((z13.comp (z15.comp continuous_neg)).stronglyMeasurable.comp_measurable
   z42).mul hsm_prod).aestronglyMeasurable.mul ?_
  exact (hg_sm.comp_measurable z43).aestronglyMeasurable.congr
   ((Measure.quasiMeasurePreserving_snd (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)).ae_eq_comp
    hg.aestronglyMeasurable.ae_eq_mk.symm)
 refine ⟨haesm,?_⟩
 rw [hasFiniteIntegral_iff_enorm]
 have heq:(fun p:ℝ × Conf N=>‖(Real.exp (-p.1):ℂ)*p254 p.1 F p.2*g p.2‖ₑ) =
   fun p=>ENNReal.ofReal (Real.exp (-p.1))*(‖p254 p.1 F p.2‖ₑ*‖g p.2‖ₑ):=by
  funext p; rw [enorm_mul,enorm_mul,← ofReal_norm (Complex.ofReal _),z14,
   z16 (z17 _).le,mul_assoc]
 rw [heq]
 have hae_m:AEMeasurable (fun p:ℝ × Conf N =>
   ENNReal.ofReal (Real.exp (-p.1))*(‖p254 p.1 F p.2‖ₑ*‖g p.2‖ₑ))
   ((volume.restrict (Set.Ioi (0:ℝ))).prod volume) :=
  ((z15.comp continuous_neg).measurable.ennreal_ofReal.comp z42).aemeasurable.mul
   (hsm_prod.measurable.enorm.aemeasurable.mul
    ((hg_sm.comp_measurable z43).measurable.enorm.aemeasurable.congr
     (((Measure.quasiMeasurePreserving_snd (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)).ae_eq_comp
      hg.aestronglyMeasurable.ae_eq_mk.symm).mono fun _ h=>congrArg enorm h)))
 rw [lintegral_prod _ hae_m]
 have hbound:∫⁻ τ in Set.Ioi (0:ℝ),∫⁻ x:Conf N,
   ENNReal.ofReal (Real.exp (-τ))*(‖p254 τ F x‖ₑ*‖g x‖ₑ) ≤
   (∫⁻ y:Conf N,‖F y‖ₑ^2)^(1 / (2:ℝ))*(∫⁻ x:Conf N,‖g x‖ₑ^2)^(1 / (2:ℝ)):=by
  calc
   _ ≤ ∫⁻ τ in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.exp (-τ)) *
       ((∫⁻ y:Conf N,‖F y‖ₑ^2)^(1 / (2:ℝ))*(∫⁻ x:Conf N,‖g x‖ₑ^2)^(1 / (2:ℝ))):=by
     refine setLIntegral_mono' z45 fun τ hτ=>?_
     rw [z41 _ _ z26]
     refine z34 ?_ (z64 (a:=_))
     have hm_m:Measurable (fun x:Conf N=>‖p254 τ F x‖ₑ) :=
      (hsm_prod.comp_measurable (z39.prodMk measurable_id)).measurable.enorm
     have hcs:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hm_m.aemeasurable hg.aestronglyMeasurable.aemeasurable.enorm
     simp only [Pi.mul_apply,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,z29] at hcs
     refine hcs.trans (z35 ?_ (z64 (a:=_)))
     exact ENNReal.rpow_le_rpow (p51 hτ hF.aestronglyMeasurable.aemeasurable) (by norm_num)
   _=_:=by
     have hm_e:Measurable (fun τ : ℝ=>ENNReal.ofReal (Real.exp (-τ))) :=
      (z15.measurable.comp (measurable_id (α:=ℝ)).neg).ennreal_ofReal
     rw [lintegral_mul_const _ hm_e,
       ← z37 p47
        (z11 fun _=>(z17 _).le),
       p91,ENNReal.ofReal_one,one_mul]
 exact hbound.trans_lt (z30
  (z27 (by norm_num) (p57 hF).ne)
  (z27 (by norm_num) (p57 hg).ne))
lemma p17 {N:ℕ} (i:Fin N) (a:Fin 3) {F g:Conf N→ℂ}
  (hF:MemLp F 2) (hg:MemLp g 2) :
  Integrable (fun p:ℝ × Conf N=>(Real.exp (-p.1):ℂ)*p247 p.1 i a F p.2*g p.2)
   ((volume.restrict (Set.Ioi (0:ℝ))).prod volume):=by
 have hg_sm:=hg.aestronglyMeasurable.stronglyMeasurable_mk
 have hsm_prod:=p3 i a hF
 have haesm:AEStronglyMeasurable
   (fun p:ℝ × Conf N=>(Real.exp (-p.1):ℂ)*p247 p.1 i a F p.2*g p.2)
   ((volume.restrict (Set.Ioi (0:ℝ))).prod volume):=by
  refine (((z13.comp (z15.comp continuous_neg)).stronglyMeasurable.comp_measurable
   z42).mul hsm_prod).aestronglyMeasurable.mul ?_
  exact (hg_sm.comp_measurable z43).aestronglyMeasurable.congr
   ((Measure.quasiMeasurePreserving_snd (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)).ae_eq_comp
    hg.aestronglyMeasurable.ae_eq_mk.symm)
 refine ⟨haesm,?_⟩
 rw [hasFiniteIntegral_iff_enorm]
 have heq:(fun p:ℝ × Conf N=>‖(Real.exp (-p.1):ℂ)*p247 p.1 i a F p.2*g p.2‖ₑ) =
   fun p=>ENNReal.ofReal (Real.exp (-p.1))*(‖p247 p.1 i a F p.2‖ₑ*‖g p.2‖ₑ):=by
  funext p; rw [enorm_mul,enorm_mul,← ofReal_norm (Complex.ofReal _),z14,
   z16 (z17 _).le,mul_assoc]
 rw [heq]
 have hae_m:AEMeasurable (fun p:ℝ × Conf N =>
   ENNReal.ofReal (Real.exp (-p.1))*(‖p247 p.1 i a F p.2‖ₑ*‖g p.2‖ₑ))
   ((volume.restrict (Set.Ioi (0:ℝ))).prod volume) :=
  ((z15.comp continuous_neg).measurable.ennreal_ofReal.comp z42).aemeasurable.mul
   (hsm_prod.measurable.enorm.aemeasurable.mul
    ((hg_sm.comp_measurable z43).measurable.enorm.aemeasurable.congr
     (((Measure.quasiMeasurePreserving_snd (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)).ae_eq_comp
      hg.aestronglyMeasurable.ae_eq_mk.symm).mono fun _ h=>congrArg enorm h)))
 rw [lintegral_prod _ hae_m]
 let K:ENNReal:=ENNReal.ofReal (Real.sqrt (2 / Real.pi)) *
  (∫⁻ y:Conf N,‖F y‖ₑ^2)^(1 / (2:ℝ))*(∫⁻ x:Conf N,‖g x‖ₑ^2)^(1 / (2:ℝ))
 have hm_w:Measurable (fun τ : ℝ=>ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ)))) :=
  ((z15.measurable.comp (measurable_id (α:=ℝ)).neg).mul
   ((measurable_id (α:=ℝ)).pow_const _)).ennreal_ofReal
 have hbound:∫⁻ τ in Set.Ioi (0:ℝ),∫⁻ x:Conf N,
   ENNReal.ofReal (Real.exp (-τ))*(‖p247 τ i a F x‖ₑ*‖g x‖ₑ) ≤
   (∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ))))*K:=by
  rw [← lintegral_mul_const _ hm_w]
  refine setLIntegral_mono' z45 fun τ hτ=>?_
  have hp:0 < τ:=hτ
  rw [z41 _ _ z26]
  have hm_dm:Measurable (fun x:Conf N=>‖p247 τ i a F x‖ₑ) :=
   (hsm_prod.comp_measurable (z39.prodMk measurable_id)).measurable.enorm
  have hcs:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
   hm_dm.aemeasurable hg.aestronglyMeasurable.aemeasurable.enorm
  simp only [Pi.mul_apply,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,z29] at hcs
  have hdm:=ENNReal.rpow_le_rpow (p48 hp i a hF) (by norm_num:(0:ℝ) ≤ 1 / 2)
  rw [z33 _ _ (by norm_num)] at hdm
  have hsqrt:(ENNReal.ofReal (2 / (Real.pi*τ)))^(1 / (2:ℝ)) =
    ENNReal.ofReal (Real.sqrt (2 / Real.pi))*ENNReal.ofReal (τ^(-(1 / 2:ℝ))):=by
   rw [ENNReal.ofReal_rpow_of_pos (by positivity:(0:ℝ) < 2 / (Real.pi*τ)),
     ← z25 (Real.sqrt_nonneg _)]
   congr 1
   rw [← Real.sqrt_eq_rpow,show 2 / (Real.pi*τ)=(2 / Real.pi)*τ⁻¹ by field_simp,
     z55 (by positivity),Real.sqrt_eq_rpow τ⁻¹,Real.inv_rpow hp.le,← z54 hp.le]
  rw [hsqrt] at hdm
  calc
   ENNReal.ofReal (Real.exp (-τ))*∫⁻ x,‖p247 τ i a F x‖ₑ*‖g x‖ₑ
   _ ≤ ENNReal.ofReal (Real.exp (-τ)) *
      ((ENNReal.ofReal (Real.sqrt (2 / Real.pi))*ENNReal.ofReal (τ^(-(1 / 2:ℝ)))) *
       (∫⁻ y,‖F y‖ₑ^2)^(1 / (2:ℝ))*(∫⁻ x,‖g x‖ₑ^2)^(1 / (2:ℝ))) :=
    z34 (hcs.trans (z35 hdm (z64 (a:=_))))
     (z64 (a:=_))
   _=ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ)))*K:=by
    dsimp only [K]; rw [z25 (z17 _).le]; ring
 have hCw_lt:∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ))) < ⊤:=by
  rw [← z37 p0
   (by
     filter_upwards [ae_restrict_mem z45] with τ hτ
     exact z65 (z17 _).le (z51 hτ _).le)]
  exact ENNReal.ofReal_lt_top
 exact hbound.trans_lt (z30 hCw_lt (z30
  (z30 ENNReal.ofReal_lt_top
   (z27 (by norm_num) (p57 hF).ne))
  (z27 (by norm_num) (p57 hg).ne)))
lemma p58 {N:ℕ} {t:ℝ} (ht:0 < t)
  {φ : Conf N→ℝ} (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) (y:Conf N) :
  Integrable (fun z:Conf N=>p265 t z*φ (y+z)) volume:=by
 obtain ⟨B,hB⟩:=hφ_cs.exists_bound_of_continuous hφ_c
 refine ((p145 ht).const_mul (max B 0)).mono'
  ((p146 t).mul (hφ_c.comp (z40.add continuous_id))).aestronglyMeasurable
  (z11 fun z=>?_)
 rw [norm_mul,z16 (p216 ht z),mul_comm]
 exact z35 ((hB (y+z)).trans (le_max_left B 0)) (p216 ht z)
lemma p49 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3)
  {φ : Conf N→ℝ} (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) (y:Conf N) :
  Integrable (fun z:Conf N=>p260 t i a z*φ (y+z)) volume:=by
 obtain ⟨B,hB⟩:=hφ_cs.exists_bound_of_continuous hφ_c
 refine ((p74 ht i a).const_mul (max B 0)).mono'
  ((p133 t i a).mul (hφ_c.comp (z40.add continuous_id))).aestronglyMeasurable
  (z11 fun z=>?_)
 rw [norm_mul,mul_comm]
 exact z35 ((hB (y+z)).trans (le_max_left B 0)) (z63 _)
lemma p220 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3)
  {φ : Conf N→ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_cs:HasCompactSupport φ) (y:Conf N) :
  ∫ z:Conf N,p265 t z*fderiv ℝ φ (y+z) (dir i a) =
   -∫ z:Conf N,p260 t i a z*φ (y+z):=by
 by_cases hN0 : N=0
 · subst hN0; exact i.elim0
 obtain ⟨n,rfl⟩:∃ n,N=n+1:=⟨N - 1,by omega⟩
 let e':=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>E3) i
 have hm':=(volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>E3) i).symm
 have hi1:=p58 ht (p128 hφ (dir i a))
  (p6 hφ_cs (dir i a)) y
 have hi2:=p49 ht i a hφ.continuous hφ_cs y
 rw [← hm'.integral_comp e'.symm.measurableEmbedding,
   ← hm'.integral_comp e'.symm.measurableEmbedding]
 rw [show (∫ p:E3 × (Fin n → E3),p265 t (e'.symm p)*fderiv ℝ φ (y+e'.symm p) (dir i a)) =
    ∫ w:Fin n → E3,∫ z:E3,p265 t (e'.symm (z,w))*fderiv ℝ φ (y+e'.symm (z,w)) (dir i a)
    from integral_prod_symm _ ((hm'.integrable_comp hi1.aestronglyMeasurable).mpr hi1),
   show (∫ p:E3 × (Fin n → E3),p260 t i a (e'.symm p)*φ (y+e'.symm p)) =
    ∫ w:Fin n → E3,∫ z:E3,p260 t i a (e'.symm (z,w))*φ (y+e'.symm (z,w))
    from integral_prod_symm _ ((hm'.integrable_comp hi2.aestronglyMeasurable).mpr hi2),
   ← integral_neg]
 refine z36 (z11 fun w=>?_)
 let u:E3→ℝ:=fun z=>p265 t (e'.symm (z,w))
 let v:E3→ℝ:=fun z=>φ (y+e'.symm (z,w))
 have harg_eq (z:E3):e'.symm (z,w)=Function.update (e'.symm (0,w)) i z:=by
  funext j
  by_cases hj : j=i
  · subst hj; simp [e']
  · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj; simp [e',Fin.succAbove_ne]
 have hupd_cd:ContDiff ℝ 1 (fun z:E3=>Function.update (e'.symm (0,w)) i z):=by
  rw [contDiff_pi]; intro j
  by_cases hj : j=i
  ·
   subst hj
   have : (fun z:E3=>Function.update (e'.symm (0,w)) j z j)=id:=by funext z; simp
   rw [this]; exact contDiff_id
  · simpa [Function.update_of_ne hj] using contDiff_const
 have hu_cd:ContDiff ℝ 1 u:=by
  have : u=fun z=>p265 t (Function.update (e'.symm (0,w)) i z):=funext fun z=>by dsimp [u]; rw [harg_eq]
  rw [this]; exact (p190 t).comp hupd_cd
 have hv_cd:ContDiff ℝ 1 v:=by
  have : v=fun z=>φ (y+Function.update (e'.symm (0,w)) i z):=funext fun z=>by dsimp [v]; rw [harg_eq]
  rw [this]; exact hφ.comp (contDiff_const.add hupd_cd)
 have hv_cs:HasCompactSupport v:=by
  obtain ⟨B,hB⟩:=isBounded_iff_forall_norm_le.mp hφ_cs.isCompact.isBounded
  refine z12 (isCompact_closedBall (0:E3) (max B 0+‖y i‖)) ?_
  intro z hz
  have hmem:y+e'.symm (z,w)∈tsupport φ:=by
   by_contra hn; exact hz (z38 (f:=φ) hn)
  have h1:‖y i+z‖ ≤ ‖y+e'.symm (z,w)‖:=by
   have hi:=norm_le_pi_norm (y+e'.symm (z,w)) i
   simpa [e'] using hi
  have h2:‖z‖ ≤ ‖y i+z‖+‖y i‖:=by
   calc
    ‖z‖=‖(y i+z) - y i‖:=by congr 1; abel
    _ ≤ _:=norm_sub_le _ _
  exact mem_closedBall_zero_iff.mpr (by linarith [h1.trans (hB _ hmem),le_max_left B 0])
 have hu_fd (z:E3):fderiv ℝ u z (EuclideanSpace.single a 1)=p260 t i a (e'.symm (z,w)):=by
  have hl:=p64 (hu_cd.differentiable z50 z) (EuclideanSpace.single a 1)
  have hr:=p64 ((p190 t).differentiable z50 (e'.symm (z,w))) (dir i a)
  have hfeq:(fun s:ℝ=>u (z+s • EuclideanSpace.single a 1)) =
    fun s:ℝ=>p265 t (e'.symm (z,w)+s • dir i a):=by
   funext s; dsimp only [u]; congr 1; funext j
   by_cases hj : j=i
   · subst hj; simp [e',dir]
   · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj; simp [e',dir,Fin.succAbove_ne,Pi.single_eq_of_ne]
  rw [p148 ht] at hr
  exact hl.unique (hfeq ▸ hr)
 have hv_fd (z:E3):fderiv ℝ v z (EuclideanSpace.single a 1)=fderiv ℝ φ (y+e'.symm (z,w)) (dir i a):=by
  have hl:=p64 (hv_cd.differentiable z50 z) (EuclideanSpace.single a 1)
  have hr:=p64 (hφ.differentiable z50 (y+e'.symm (z,w))) (dir i a)
  have hfeq:(fun s:ℝ=>v (z+s • EuclideanSpace.single a 1)) =
    fun s:ℝ=>φ (y+e'.symm (z,w)+s • dir i a):=by
   funext s; dsimp only [v]; congr 1; funext j
   by_cases hj : j=i
   · subst hj; simp [e',dir]; abel
   · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj; simp [e',dir,Fin.succAbove_ne,Pi.single_eq_of_ne]
  exact hl.unique (hfeq ▸ hr)
 simpa [u,v,hu_fd,hv_fd] using p261 a u v hu_cd hv_cd hv_cs
lemma p213 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3)
  {φ : Conf N→ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_cs:HasCompactSupport φ) (y:Conf N) :
  ∫ z:Conf N,(((z i).ofLp a^2 / t^2 - 1 / t)*p265 t z)*φ (y+z) =
   -∫ z:Conf N,p260 t i a z*fderiv ℝ φ (y+z) (dir i a):=by
 by_cases hN0 : N=0
 · subst hN0; exact i.elim0
 obtain ⟨n,rfl⟩:∃ n,N=n+1:=⟨N - 1,by omega⟩
 let e':=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>E3) i
 have hm':=(volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>E3) i).symm
 have hi2:=p49 ht i a (p128 hφ (dir i a))
  (p6 hφ_cs (dir i a)) y
 have hi1:Integrable (fun z:Conf (n+1) =>
   (((z i).ofLp a^2 / t^2 - 1 / t)*p265 t z)*φ (y+z)) volume:=by
  obtain ⟨B,hB⟩:=hφ_cs.exists_bound_of_continuous hφ.continuous
  have hc:Continuous (fun z:Conf (n+1)=>(((z i).ofLp a^2 / t^2 - 1 / t)*p265 t z)*φ (y+z)) :=
   (((((p215 a).comp (continuous_apply i)).pow 2).div_const _).sub z40).mul
    (p146 t) |>.mul (hφ.continuous.comp (z40.add continuous_id))
  refine hc.integrable_of_hasCompactSupport ?_
  have hcs_t:HasCompactSupport (fun z:Conf (n+1)=>φ (y+z)) :=
   hφ_cs.comp_homeomorph (Homeomorph.addLeft y)
  exact z12 hcs_t.isCompact fun z hz=>by
   by_contra hn; exact hz (by simp [z38 hn])
 rw [← hm'.integral_comp e'.symm.measurableEmbedding,
   ← hm'.integral_comp e'.symm.measurableEmbedding]
 rw [show (∫ p:E3 × (Fin n → E3),(((e'.symm p i).ofLp a^2 / t^2 - 1 / t)*p265 t (e'.symm p))*φ (y+e'.symm p)) =
    ∫ w:Fin n → E3,∫ z:E3,(((e'.symm (z,w) i).ofLp a^2 / t^2 - 1 / t)*p265 t (e'.symm (z,w)))*φ (y+e'.symm (z,w))
    from integral_prod_symm _ ((hm'.integrable_comp hi1.aestronglyMeasurable).mpr hi1),
   show (∫ p:E3 × (Fin n → E3),p260 t i a (e'.symm p)*fderiv ℝ φ (y+e'.symm p) (dir i a)) =
    ∫ w:Fin n → E3,∫ z:E3,p260 t i a (e'.symm (z,w))*fderiv ℝ φ (y+e'.symm (z,w)) (dir i a)
    from integral_prod_symm _ ((hm'.integrable_comp hi2.aestronglyMeasurable).mpr hi2),
   ← integral_neg]
 refine z36 (z11 fun w=>?_)
 let u:E3→ℝ:=fun z=>p260 t i a (e'.symm (z,w))
 let v:E3→ℝ:=fun z=>φ (y+e'.symm (z,w))
 have harg_eq (z:E3):e'.symm (z,w)=Function.update (e'.symm (0,w)) i z:=by
  funext j
  by_cases hj : j=i
  · subst hj; simp [e']
  · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj; simp [e',Fin.succAbove_ne]
 have hupd_cd:ContDiff ℝ 1 (fun z:E3=>Function.update (e'.symm (0,w)) i z):=by
  rw [contDiff_pi]; intro j
  by_cases hj : j=i
  ·
   subst hj
   have : (fun z:E3=>Function.update (e'.symm (0,w)) j z j)=id:=by funext z; simp
   rw [this]; exact contDiff_id
  · simpa [Function.update_of_ne hj] using contDiff_const
 have hu_cd:ContDiff ℝ 1 u:=by
  have : u=fun z=>-((z.ofLp a) / t)*p265 t (Function.update (e'.symm (0,w)) i z) :=
   funext fun z=>by dsimp [u,p260]; rw [harg_eq]; simp [e']
  rw [this]
  exact (((p144 a).div_const t).neg).mul ((p190 t).comp hupd_cd)
 have hv_cd:ContDiff ℝ 1 v:=by
  have : v=fun z=>φ (y+Function.update (e'.symm (0,w)) i z):=funext fun z=>by dsimp [v]; rw [harg_eq]
  rw [this]; exact hφ.comp (contDiff_const.add hupd_cd)
 have hv_cs:HasCompactSupport v:=by
  obtain ⟨B,hB⟩:=isBounded_iff_forall_norm_le.mp hφ_cs.isCompact.isBounded
  refine z12 (isCompact_closedBall (0:E3) (max B 0+‖y i‖)) ?_
  intro z hz
  have hmem:y+e'.symm (z,w)∈tsupport φ:=by
   by_contra hn; exact hz (z38 (f:=φ) hn)
  have h1:‖y i+z‖ ≤ ‖y+e'.symm (z,w)‖:=by
   have hi:=norm_le_pi_norm (y+e'.symm (z,w)) i; simpa [e'] using hi
  have h2:‖z‖ ≤ ‖y i+z‖+‖y i‖:=by
   calc
    ‖z‖=‖(y i+z) - y i‖:=by congr 1; abel
    _ ≤ _:=norm_sub_le _ _
  exact mem_closedBall_zero_iff.mpr (by linarith [h1.trans (hB _ hmem),le_max_left B 0])
 have hu_fd (z:E3):fderiv ℝ u z (EuclideanSpace.single a 1) =
   ((z.ofLp a^2 / t^2 - 1 / t)*p265 t (e'.symm (z,w))):=by
  have hl:=p64 (hu_cd.differentiable z50 z) (EuclideanSpace.single a 1)
  have hcoord:HasDerivAt (fun s:ℝ=>-((z+s • EuclideanSpace.single a (1:ℝ)).ofLp a / t)) (-(1 / t)) 0:=by
   have : (fun s:ℝ=>-((z+s • EuclideanSpace.single a (1:ℝ)).ofLp a / t)) =
     fun s:ℝ=>-((z.ofLp a+s) / t):=by funext s; simp
   rw [this]; exact (((hasDerivAt_id (0:ℝ)).const_add _).div_const t).neg.congr_deriv (by ring)
  have hk:HasDerivAt (fun s:ℝ=>p265 t (e'.symm (z+s • EuclideanSpace.single a 1,w)))
    (p260 t i a (e'.symm (z,w))) 0:=by
   have hr:=p64 ((p190 t).differentiable z50 (e'.symm (z,w))) (dir i a)
   have hfeq:(fun s:ℝ=>p265 t (e'.symm (z+s • EuclideanSpace.single a 1,w))) =
     fun s:ℝ=>p265 t (e'.symm (z,w)+s • dir i a):=by
    funext s; congr 1; funext j
    by_cases hj : j=i
    · subst hj; simp [e',dir]
    · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj; simp [e',dir,Fin.succAbove_ne,Pi.single_eq_of_ne]
   rw [p148 ht] at hr; exact hfeq ▸ hr
  have hprod:=(HasDerivAt.mul hcoord hk).congr_deriv (by
   simp only [zero_smul,add_zero]; unfold p260
   have hzi:e'.symm (z,w) i=z:=Fin.insertNth_apply_same (α:=fun _=>E3) i z w
   rw [hzi])
  have huf:(fun s:ℝ=>u (z+s • EuclideanSpace.single a 1)) =
    (fun s:ℝ=>-((z+s • EuclideanSpace.single a (1:ℝ)).ofLp a / t)) *
     (fun s:ℝ=>p265 t (e'.symm (z+s • EuclideanSpace.single a 1,w))):=by
   funext s
   simp only [u,p260,Pi.mul_apply]
   have hzi:e'.symm (z+s • EuclideanSpace.single a 1,w) i=z+s • EuclideanSpace.single a 1 :=
    Fin.insertNth_apply_same (α:=fun _=>E3) i _ w
   rw [hzi]
  have hprod':HasDerivAt (fun s:ℝ=>u (z+s • EuclideanSpace.single a 1))
    ((z.ofLp a^2 / t^2 - 1 / t)*p265 t (e'.symm (z,w))) 0:=by
   rw [huf]
   refine hprod.congr_deriv ?_
   ring
  exact hl.unique hprod'
 have hv_fd (z:E3):fderiv ℝ v z (EuclideanSpace.single a 1)=fderiv ℝ φ (y+e'.symm (z,w)) (dir i a):=by
  have hl:=p64 (hv_cd.differentiable z50 z) (EuclideanSpace.single a 1)
  have hr:=p64 (hφ.differentiable z50 (y+e'.symm (z,w))) (dir i a)
  have hfeq:(fun s:ℝ=>v (z+s • EuclideanSpace.single a 1)) =
    fun s:ℝ=>φ (y+e'.symm (z,w)+s • dir i a):=by
   funext s; dsimp only [v]; congr 1; funext j
   by_cases hj : j=i
   · subst hj; simp [e',dir]; abel
   · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj; simp [e',dir,Fin.succAbove_ne,Pi.single_eq_of_ne]
  exact hl.unique (hfeq ▸ hr)
 have h0:=p261 a u v hu_cd hv_cd hv_cs
 have heq_l:(∫ z:E3,((z.ofLp a^2 / t^2 - 1 / t)*p265 t (e'.symm (z,w)))*v z) =
   -(∫ z:E3,u z*fderiv ℝ v z (EuclideanSpace.single a 1)):=by
  have h:=eq_neg_of_add_eq_zero_left (by
   have : (∫ z:E3,fderiv ℝ u z (EuclideanSpace.single a 1)*v z) +
     (∫ z:E3,u z*fderiv ℝ v z (EuclideanSpace.single a 1))=0:=by linarith [h0]
   exact this)
  simpa [hu_fd] using h
 have hzi (z:E3):e'.symm (z,w) i=z:=Fin.insertNth_apply_same (α:=fun _=>E3) i z w
 simpa [u,v,hv_fd,hzi] using heq_l
lemma p76 {N:ℕ} {t:ℝ} (ht:0 < t) (z:Conf N) :
  HasDerivAt (fun s=>p265 s z)
   ((1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,
    (((z i).ofLp a^2 / t^2 - 1 / t)*p265 t z)) t:=by
 have h3 (i:Fin N):HasDerivAt (fun s=>p259 s (z i))
   ((1 / 2:ℝ)*∑ a:Fin 3,(((z i).ofLp a^2 / t^2 - 1 / t)*p259 t (z i))) t:=by
  unfold p259
  have hp:=HasDerivAt.fun_finsetProd (u:=Finset.univ) (f:=fun a s=>p258 s ((z i).ofLp a))
   fun a _=>p61 ht ((z i).ofLp a)
  refine hp.congr_deriv ?_
  rw [z24]
  refine z18 rfl fun a _=>?_
  have hprod:p258 t ((z i).ofLp a)*∏ b∈Finset.univ.erase a,p258 t ((z i).ofLp b) =
    ∏ b:Fin 3,p258 t ((z i).ofLp b) :=
   z22 Finset.univ (fun b=>p258 t ((z i).ofLp b)) (z21 a)
  linear_combination (1 / 2:ℝ)*((z i).ofLp a^2 / t^2 - 1 / t)*hprod
 unfold p265
 have hp:=HasDerivAt.fun_finsetProd (u:=Finset.univ) (f:=fun i s=>p259 s (z i))
  fun i _=>h3 i
 refine hp.congr_deriv ?_
 rw [z24]
 refine z18 rfl fun i _=>?_
 have hprod:p259 t (z i)*∏ j∈Finset.univ.erase i,p259 t (z j) =
   ∏ j:Fin N,p259 t (z j) :=
  z22 Finset.univ (fun j=>p259 t (z j)) (z21 i)
 rw [smul_eq_mul,z24,z24,z24]
 refine z18 rfl fun a _=>?_
 linear_combination (1 / 2:ℝ)*((z i).ofLp a^2 / t^2 - 1 / t)*hprod
lemma p162 {N:ℕ} {φ : Conf N→ℝ} (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) :
  MemLp (fun x=>(φ x:ℂ)) 2 volume :=
 (z13.comp hφ_c).memLp_of_hasCompactSupport
  (z12 hφ_cs.isCompact fun x hx=>by
   by_contra hn; exact hx (by simp [z38 hn]))
lemma p221 {N:ℕ} {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : τ₀ < τ) (z:Conf N) :
  p265 τ z ≤ ((Real.sqrt (2*Real.pi*τ₀))⁻¹)^(3*N):=by
 have htp:0 < τ:=hτ₀.trans hτ
 unfold p265 p259
 calc
  ∏ j:Fin N,∏ b:Fin 3,p258 τ ((z j).ofLp b)
  _ ≤ ∏ _j:Fin N,∏ _b:Fin 3,(Real.sqrt (2*Real.pi*τ₀))⁻¹ :=
   Finset.prod_le_prod (fun _ _=>Finset.prod_nonneg fun _ _=>p205 htp _)
    fun j _=>Finset.prod_le_prod (fun _ _=>p205 htp _) fun b _=>by
     rw [p113 htp]
     exact (z34 (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity))) (by positivity)).trans
      (by
        rw [mul_one]
        have hpos:0 < Real.sqrt (2*Real.pi*τ₀):=Real.sqrt_pos.mpr (by positivity)
        exact inv_anti₀ hpos (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])))
  _=_:=by simp [pow_mul]
lemma p18 {N:ℕ} {τ : ℝ} (hτ : 0 < τ)
  {φ : Conf N→ℝ} (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) {B:ℝ}
  (hB:∀ x,‖φ x‖ ≤ B) (y:Conf N) :
  ‖∫ z:Conf N,p265 τ z*φ (y+z)‖ ≤ max B 0 :=
 calc
  ‖∫ z,p265 τ z*φ (y+z)‖
  _ ≤ ∫ z,‖p265 τ z*φ (y+z)‖:=norm_integral_le_integral_norm _
  _ ≤ ∫ z,p265 τ z*max B 0:=integral_mono (p58 hτ hφ_c hφ_cs y).norm
    ((p145 hτ).mul_const _) fun z=>by
     rw [norm_mul,z16 (p216 hτ z)]
     exact z34 ((hB _).trans (le_max_left B 0)) (p216 hτ z)
  _=max B 0:=by rw [integral_mul_const,p187 hτ,one_mul]
lemma p11 {N:ℕ} {τ : ℝ} (hτ : 0 < τ) (i:Fin N) (a:Fin 3)
  {φ : Conf N→ℝ} (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) {B:ℝ}
  (hB:∀ x,‖φ x‖ ≤ B) (y:Conf N) :
  ‖∫ z:Conf N,p260 τ i a z*φ (y+z)‖ ≤
   τ^(-(1 / 2:ℝ))*(Real.sqrt (2 / Real.pi)*max B 0) :=
 calc
  ‖∫ z,p260 τ i a z*φ (y+z)‖
  _ ≤ ∫ z,‖p260 τ i a z*φ (y+z)‖:=norm_integral_le_integral_norm _
  _ ≤ ∫ z,|p260 τ i a z| * max B 0:=integral_mono (p49 hτ i a hφ_c hφ_cs y).norm
    ((p74 hτ i a).mul_const _) fun z=>by
     rw [norm_mul,Real.norm_eq_abs]
     exact z34 ((hB _).trans (le_max_left B 0)) (z63 _)
  _=Real.sqrt (2 / (Real.pi*τ))*max B 0:=by rw [integral_mul_const,p99 hτ i a]
  _=τ^(-(1 / 2:ℝ))*(Real.sqrt (2 / Real.pi)*max B 0):=by
   rw [show 2 / (Real.pi*τ)=(2 / Real.pi)*τ⁻¹ by field_simp,
     z55 (by positivity),Real.sqrt_eq_rpow τ⁻¹,Real.inv_rpow hτ.le,
     ← z54 hτ.le]; ring
lemma p5 {N:ℕ} {g:Conf N→ℂ} (hg:MemLp g 2) :
  ∫⁻ y:Conf N,‖g y‖ₑ^2=ENNReal.ofReal (∫ y:Conf N,‖g y‖^2):=by
 rw [z37 ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  (z11 fun _=>z49 _)]
 exact z47 fun y=>by rw [← ofReal_norm,z32 (z48 _)]
lemma p31 {N:ℕ} {t:ℝ} (ht:0 < t) {F:Conf N→ℂ} (hF:MemLp F 2)
  {φ : Conf N→ℝ} (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) :
  Integrable (fun p:Conf N × Conf N =>
   (p265 t (p.1 - p.2):ℂ)*F p.2*(φ p.1:ℂ)) (volume.prod volume):=by
 have hφ_mem:=p162 hφ_c hφ_cs
 have h1:Integrable (fun p:Conf N × Conf N =>
   p265 t (p.1 - p.2)*(‖F p.2‖ * |φ p.1|)) (volume.prod volume):=by
  have hm:AEStronglyMeasurable (fun p:Conf N × Conf N =>
    p265 t (p.1 - p.2)*(‖F p.2‖ * |φ p.1|)) (volume.prod volume) :=
   ((p146 t).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
    (((hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).norm).mul
     (hφ_c.abs.comp continuous_fst).aestronglyMeasurable)
  refine (integrable_prod_iff hm).mpr ⟨z11 fun x =>
   ((p52 ht hF x).norm.mul_const _).congr (z11 fun y=>by
    dsimp only; rw [norm_mul,z14,z16 (p216 ht _)]; ring),?_⟩
  have hbd (x:Conf N):∫ y,‖p265 t (x - y)*(‖F y‖ * |φ x|)‖ =
    (∫ y,p265 t (x - y)*‖F y‖) * |φ x| := by
   simp_rw [z16 (z65 (p216 ht _) (z65 (z48 _) (z63 _))),
    ← mul_assoc]; exact integral_mul_const _ _
  simp_rw [hbd]
  have hrew (x:Conf N):p254 t (fun y=>(‖F y‖ : ℂ)) x =
    ((∫ y,p265 t (x - y)*‖F y‖ : ℝ):ℂ):=by
   unfold p254
   have hi:Integrable (fun y:Conf N=>p265 t (x - y)*‖F y‖) :=
    (p52 ht hF x).norm.congr (z11 fun y=>by
     dsimp only; rw [norm_mul,z14,z16 (p216 ht _)])
   simpa [Complex.ofReal_mul] using Complex.ofRealCLM.integral_comp_comm hi
  have hFn:MemLp (fun y:Conf N=>(‖F y‖ : ℂ)) 2 :=
   p9
    (z13.measurable.comp_aemeasurable hF.aestronglyMeasurable.aemeasurable.norm).aestronglyMeasurable
    (by simpa [← ofReal_norm] using p57 hF)
  have hm1:MemLp (fun x:Conf N=>((∫ y,p265 t (x - y)*‖F y‖ : ℝ):ℂ)) 2 :=
   p9
    ((p119 ht hFn).aestronglyMeasurable.congr (z11 hrew))
    (((z47 fun x=>by rw [← hrew x]).trans_le
     (p51 ht hFn.aestronglyMeasurable.aemeasurable)).trans_lt
     (p57 hFn))
  exact (hm1.norm.integrable_mul hφ_mem.norm).congr (z11 fun x=>by
   dsimp only [Pi.mul_apply]; rw [z14,z14,Real.norm_eq_abs,
    Real.norm_eq_abs,z62 (integral_nonneg fun _=>z65 (p216 ht _) (z48 _))])
 exact h1.mono' (((z13.comp ((p146 t).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul
  (hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
  (z13.comp (hφ_c.comp continuous_fst)).aestronglyMeasurable)
  (z11 fun p=>by
   rw [norm_mul,norm_mul,z14,z14,
     z16 (p216 ht _),Real.norm_eq_abs,mul_assoc])
lemma p19 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3)
  {F:Conf N→ℂ} (hF:MemLp F 2) {φ : Conf N→ℝ} (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) :
  Integrable (fun p:Conf N × Conf N =>
   (p260 t i a (p.1 - p.2):ℂ)*F p.2*(φ p.1:ℂ)) (volume.prod volume):=by
 have hφ_mem:=p162 hφ_c hφ_cs
 have h1:Integrable (fun p:Conf N × Conf N =>
   |p260 t i a (p.1 - p.2)| * (‖F p.2‖ * |φ p.1|)) (volume.prod volume):=by
  have hm:AEStronglyMeasurable (fun p:Conf N × Conf N =>
    |p260 t i a (p.1 - p.2)| * (‖F p.2‖ * |φ p.1|)) (volume.prod volume) :=
   ((p133 t i a).abs.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
    (((hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).norm).mul
     (hφ_c.abs.comp continuous_fst).aestronglyMeasurable)
  refine (integrable_prod_iff hm).mpr ⟨z11 fun x =>
   ((p45 ht i a hF x).norm.mul_const _).congr (z11 fun y=>by
    dsimp only; rw [norm_mul,z14,Real.norm_eq_abs]; ring),?_⟩
  have hbd (x:Conf N):∫ y,‖|p260 t i a (x - y)| * (‖F y‖ * |φ x|)‖ =
    (∫ y,|p260 t i a (x - y)| * ‖F y‖) * |φ x| := by
   simp_rw [z16 (z65 (z63 _) (z65 (z48 _) (z63 _))),
    ← mul_assoc]; exact integral_mul_const _ _
  simp_rw [hbd]
  have hrew (x:Conf N):(∫ y,((|p260 t i a (x - y)| : ℝ):ℂ)*(‖F y‖ : ℂ)) =
    ((∫ y,|p260 t i a (x - y)| * ‖F y‖ : ℝ):ℂ):=by
   have hi:Integrable (fun y:Conf N => |p260 t i a (x - y)| * ‖F y‖) :=
    (p45 ht i a hF x).norm.congr (z11 fun y=>by
     dsimp only; rw [norm_mul,z14,Real.norm_eq_abs])
   simpa [Complex.ofReal_mul] using Complex.ofRealCLM.integral_comp_comm hi
  let F₀:=hF.aestronglyMeasurable.mk F
  have hsm:StronglyMeasurable (fun x:Conf N=>∫ y,|p260 t i a (x - y)| * ‖F y‖):=by
   have heq:(fun x=>∫ y,|p260 t i a (x - y)| * ‖F y‖) =
     fun x=>∫ y,|p260 t i a (x - y)| * ‖F₀ y‖ :=
    funext fun x=>z36 (hF.aestronglyMeasurable.ae_eq_mk.mono fun y hy=>by
     dsimp only; rw [hy])
   rw [heq]
   exact (((p133 t i a).abs.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.mul
    (hF.aestronglyMeasurable.stronglyMeasurable_mk.norm.comp_measurable z43)).integral_prod_right'
  have hle:=p81 (p74 ht i a) (p133 t i a).abs
   (z13.measurable.comp_aemeasurable hF.aestronglyMeasurable.aemeasurable.norm)
  have hm1:MemLp (fun x:Conf N=>((∫ y,|p260 t i a (x - y)| * ‖F y‖ : ℝ):ℂ)) 2 :=
   p9 (z13.comp_stronglyMeasurable hsm).aestronglyMeasurable
    (((z47 fun x=>by rw [← hrew x]; rfl).trans_le hle).trans_lt (z30 (by
     rw [show (∫⁻ z,‖|p260 t i a z|‖ₑ)=ENNReal.ofReal (∫ z,|p260 t i a z|) by
      rw [z37 (p74 ht i a) (z11 fun _=>z63 _)]
      exact z47 fun z=>by rw [← ofReal_norm,z16 (z63 _)]]
     exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
     (by simpa [← ofReal_norm] using p57 hF)))
  exact (hm1.norm.integrable_mul hφ_mem.norm).congr (z11 fun x=>by
   dsimp only [Pi.mul_apply]; rw [z14,z14,Real.norm_eq_abs,
    Real.norm_eq_abs,z62 (integral_nonneg fun _=>z65 (z63 _) (z48 _))])
 exact h1.mono' (((z13.comp ((p133 t i a).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul
  (hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
  (z13.comp (hφ_c.comp continuous_fst)).aestronglyMeasurable)
  (z11 fun p=>by
   rw [norm_mul,norm_mul,z14,z14,
     Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc])
lemma p41 {N:ℕ} {t:ℝ} (ht:0 < t) {F:Conf N→ℂ} (hF:MemLp F 2)
  {φ : Conf N→ℝ} (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) :
  ∫ x,p254 t F x*(φ x:ℂ)=∫ y,F y*((∫ z,p265 t z*φ (y+z):ℝ):ℂ):=by
 calc
  ∫ x,p254 t F x*(φ x:ℂ)
  _=∫ x,∫ y,(p265 t (x - y):ℂ)*F y*(φ x:ℂ) :=
   z36 (z11 fun x=>by unfold p254; exact (integral_mul_const _ _).symm)
  _=∫ y,∫ x,(p265 t (x - y):ℂ)*F y*(φ x:ℂ) :=
   integral_integral_swap (p31 ht hF hφ_c hφ_cs)
  _=∫ y,F y*((∫ z,p265 t z*φ (y+z):ℝ):ℂ):=by
   refine z36 (z11 fun y=>?_)
   have hchg:∫ x,(p265 t (x - y):ℂ)*F y*(φ x:ℂ) =
     ∫ z,F y*((p265 t z*φ (y+z):ℝ):ℂ):=by
    rw [← integral_add_left_eq_self (fun x=>(p265 t (x - y):ℂ)*F y*(φ x:ℂ)) y]
    exact z36 (z11 fun z=>by dsimp only; rw [add_sub_cancel_left]; push_cast; ring)
   change ∫ x,(p265 t (x - y):ℂ)*F y*(φ x:ℂ)=_
   rw [hchg,z46]; congr 1
   exact Complex.ofRealCLM.integral_comp_comm (p58 ht hφ_c hφ_cs y)
lemma p32 {N:ℕ} {t:ℝ} (ht:0 < t) (i:Fin N) (a:Fin 3)
  {F:Conf N→ℂ} (hF:MemLp F 2) {φ : Conf N→ℝ} (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) :
  ∫ x,p247 t i a F x*(φ x:ℂ)=∫ y,F y*((∫ z,p260 t i a z*φ (y+z):ℝ):ℂ):=by
 calc
  ∫ x,p247 t i a F x*(φ x:ℂ)
  _=∫ x,∫ y,(p260 t i a (x - y):ℂ)*F y*(φ x:ℂ) :=
   z36 (z11 fun x=>by unfold p247; exact (integral_mul_const _ _).symm)
  _=∫ y,∫ x,(p260 t i a (x - y):ℂ)*F y*(φ x:ℂ) :=
   integral_integral_swap (p19 ht i a hF hφ_c hφ_cs)
  _=∫ y,F y*((∫ z,p260 t i a z*φ (y+z):ℝ):ℂ):=by
   refine z36 (z11 fun y=>?_)
   have hchg:∫ x,(p260 t i a (x - y):ℂ)*F y*(φ x:ℂ) =
     ∫ z,F y*((p260 t i a z*φ (y+z):ℝ):ℂ):=by
    rw [← integral_add_left_eq_self (fun x=>(p260 t i a (x - y):ℂ)*F y*(φ x:ℂ)) y]
    exact z36 (z11 fun z=>by dsimp only; rw [add_sub_cancel_left]; push_cast; ring)
   change ∫ x,(p260 t i a (x - y):ℂ)*F y*(φ x:ℂ)=_
   rw [hchg,z46]; congr 1
   exact Complex.ofRealCLM.integral_comp_comm (p49 ht i a hφ_c hφ_cs y)
lemma p92 {N:ℕ} {t:ℝ} (ht:0 < t) {F:Conf N→ℂ} (hF:MemLp F 2)
  (i:Fin N) (a:Fin 3):p214 (p254 t F) (p247 t i a F) i a:=fun η hη hη_cs=>by
 rw [p41 ht hF (p128 hη (dir i a)) (p6 hη_cs (dir i a)),
   p32 ht i a hF hη.continuous hη_cs,← integral_neg]
 refine z36 (z11 fun y=>?_)
 dsimp only; rw [p220 ht i a hη hη_cs y]; push_cast; ring
lemma p70 {N:ℕ} {F:Conf N→ℂ} (hF:MemLp F 2)
  (i:Fin N) (a:Fin 3) :
  p214 (p245 F) (p237 i a F) i a:=by
 intro η hη hη_cs
 have hη_mem:MemLp (fun x=>(η x:ℂ)) 2 volume :=
  (z13.comp hη.continuous).memLp_of_hasCompactSupport
   (z12 hη_cs.isCompact fun x hx=>by
    by_contra hn; exact hx (by simp [z38 hn]))
 have hdη_mem:MemLp (fun x=>(fderiv ℝ η x (dir i a):ℂ)) 2 volume :=
  (z13.comp (p128 hη (dir i a))).memLp_of_hasCompactSupport
   (z12 (hη_cs.fderiv ℝ).isCompact fun x hx=>by
    by_contra hn; exact hx (by simp [z38 hn]))
 have h1:=p30 hF hdη_mem
 have h2:=p17 i a hF hη_mem
 calc
  ∫ x,p245 F x*(fderiv ℝ η x (dir i a):ℂ)
  _=∫ x,∫ τ in Set.Ioi (0:ℝ),(Real.exp (-τ):ℂ)*p254 τ F x*(fderiv ℝ η x (dir i a):ℂ) :=
   z36 (z11 fun x=>by unfold p245; exact (integral_mul_const _ _).symm)
  _=∫ τ in Set.Ioi (0:ℝ),∫ x,(Real.exp (-τ):ℂ)*p254 τ F x*(fderiv ℝ η x (dir i a):ℂ) :=
   (integral_integral_swap h1).symm
  _=-∫ τ in Set.Ioi (0:ℝ),∫ x,(Real.exp (-τ):ℂ)*p247 τ i a F x*(η x:ℂ):=by
   rw [← integral_neg]
   refine setIntegral_congr_fun z45 fun τ hτ=>?_
   have hw:=p92 hτ hF i a η hη hη_cs
   calc
    ∫ x,(Real.exp (-τ):ℂ)*p254 τ F x*(fderiv ℝ η x (dir i a):ℂ)
    _=(Real.exp (-τ):ℂ)*∫ x,p254 τ F x*(fderiv ℝ η x (dir i a):ℂ):=by
     simp_rw [mul_assoc]; exact z46 _ _
    _=-((Real.exp (-τ):ℂ)*∫ x,p247 τ i a F x*(η x:ℂ)):=by rw [hw]; ring
    _=-∫ x,(Real.exp (-τ):ℂ)*p247 τ i a F x*(η x:ℂ):=by
     congr 1; simp_rw [mul_assoc]; exact (z46 _ _).symm
  _=-∫ x,∫ τ in Set.Ioi (0:ℝ),(Real.exp (-τ):ℂ)*p247 τ i a F x*(η x:ℂ):=by
   congr 1; exact integral_integral_swap h2
  _=-∫ x,p237 i a F x*(η x:ℂ):=by
   congr 1; exact z36 (z11 fun x=>by unfold p237; exact integral_mul_const _ _)
lemma p20 {N:ℕ} {φ : Conf N→ℝ}
  (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) (y:Conf N) :
  ContinuousOn (fun τ : ℝ=>∫ z:Conf N,p265 τ z*φ (y+z)) (Set.Ioi (0:ℝ)):=by
 intro τ₀ hτ₀
 have hp:0 < τ₀:=hτ₀
 obtain ⟨B,hB⟩:=hφ_cs.exists_bound_of_continuous hφ_c
 let K:Set (Conf N):=tsupport (fun z=>φ (y+z))
 have hK_cp:IsCompact K:=(hφ_cs.comp_homeomorph (Homeomorph.addLeft y)).isCompact
 let C:ℝ:=((Real.sqrt (2*Real.pi*(τ₀ / 2)))⁻¹)^(3*N)*max B 0
 have hint_ind:Integrable (K.indicator (fun _=>C)) volume :=
  (integrableOn_const hK_cp.measure_lt_top.ne).integrable_indicator hK_cp.measurableSet
 refine (continuousOn_of_dominated (F:=fun τ z=>p265 τ z*φ (y+z))
  (s:=Metric.ball τ₀ (τ₀ / 2)) (bound:=K.indicator (fun _=>C))
  (fun τ _=>((p146 τ).mul (hφ_c.comp (z40.add continuous_id))).aestronglyMeasurable)
  (fun τ hτ=>z11 fun z=>by
   have hτ_gt:τ₀ / 2 < τ:=by
    have:=(abs_lt.mp (by simpa [Metric.mem_ball,Real.dist_eq] using hτ)).1; linarith
   by_cases hz : z∈K
   ·
    rw [Set.indicator_of_mem hz,norm_mul,z16 (p216 (by linarith) _)]
    exact mul_le_mul (p221 (by linarith) hτ_gt z) ((hB _).trans (le_max_left B 0))
     (z48 _) (by positivity)
   · rw [Set.indicator_of_notMem hz,z38 hz]; simp)
  hint_ind
  (z11 fun z=>by
   have hpos:∀ τ∈Metric.ball τ₀ (τ₀ / 2),0 < τ:=fun τ hτ=>by
    have:=(abs_lt.mp (by simpa [Metric.mem_ball,Real.dist_eq] using hτ)).1; linarith
   refine ContinuousOn.mul ?_ continuousOn_const
   refine ContinuousOn.congr (f:=fun τ=>∏ i:Fin N,∏ a:Fin 3,
     (Real.sqrt (2*Real.pi*τ))⁻¹*Real.exp (-((z i).ofLp a^2 / (2*τ)))) ?_
    (fun τ hτ=>by unfold p265 p259; exact Finset.prod_congr rfl fun _ _ =>
     Finset.prod_congr rfl fun _ _=>p113 (hpos τ hτ) _)
   refine continuousOn_finsetProd _ fun _ _=>continuousOn_finsetProd _ fun _ _=>?_
   refine (ContinuousOn.inv₀ ((Real.continuous_sqrt.comp (z40.mul continuous_id)).continuousOn)
    fun τ hτ=>by
     have htp:0 < τ:=hpos τ hτ
     exact (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) htp)).ne').mul ?_
   exact z15.comp_continuousOn (ContinuousOn.neg
    (continuousOn_const.div (z40.mul continuous_id).continuousOn
     fun τ hτ=>(mul_pos two_pos (hpos τ hτ)).ne')))).continuousAt
   (Metric.ball_mem_nhds τ₀ (by linarith)) |>.continuousWithinAt
lemma p12 {N:ℕ} (i:Fin N) (a:Fin 3) {φ : Conf N→ℝ}
  (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) (y:Conf N) :
  ContinuousOn (fun τ : ℝ=>∫ z:Conf N,p260 τ i a z*φ (y+z)) (Set.Ioi (0:ℝ)):=by
 intro τ₀ hτ₀
 have hp:0 < τ₀:=hτ₀
 obtain ⟨B,hB⟩:=hφ_cs.exists_bound_of_continuous hφ_c
 let K:Set (Conf N):=tsupport (fun z=>φ (y+z))
 have hK_cp:IsCompact K:=(hφ_cs.comp_homeomorph (Homeomorph.addLeft y)).isCompact
 obtain ⟨R,hR⟩:=isBounded_iff_forall_norm_le.mp hK_cp.isBounded
 let C:ℝ:=(max R 0 / (τ₀ / 2))*((Real.sqrt (2*Real.pi*(τ₀ / 2)))⁻¹)^(3*N)*max B 0
 have hint_ind:Integrable (K.indicator (fun _=>C)) volume :=
  (integrableOn_const hK_cp.measure_lt_top.ne).integrable_indicator hK_cp.measurableSet
 refine (continuousOn_of_dominated (F:=fun τ z=>p260 τ i a z*φ (y+z))
  (s:=Metric.ball τ₀ (τ₀ / 2)) (bound:=K.indicator (fun _=>C))
  (fun τ _=>((p133 τ i a).mul (hφ_c.comp (z40.add continuous_id))).aestronglyMeasurable)
  (fun τ hτ=>z11 fun z=>by
   have hτ_gt:τ₀ / 2 < τ:=by
    have:=(abs_lt.mp (by simpa [Metric.mem_ball,Real.dist_eq] using hτ)).1; linarith
   by_cases hz : z∈K
   ·
    rw [Set.indicator_of_mem hz,norm_mul]
    have hzi:|(z i).ofLp a| ≤ max R 0 :=
     ((PiLp.norm_apply_le (z i) a).trans (norm_le_pi_norm z i)).trans ((hR z hz).trans (le_max_left R 0))
    have hdk:‖p260 τ i a z‖ ≤ (max R 0 / (τ₀ / 2))*((Real.sqrt (2*Real.pi*(τ₀ / 2)))⁻¹)^(3*N):=by
     have hτp:0 < τ:=by linarith
     unfold p260; rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_div,abs_of_pos hτp,
      z62 (p216 hτp _)]
     exact mul_le_mul (div_le_div₀ (le_max_right R 0) hzi (by linarith) hτ_gt.le)
      (p221 (by linarith) hτ_gt z) (p216 hτp _) (by positivity)
    exact mul_le_mul hdk ((hB _).trans (le_max_left B 0)) (z48 _) (by positivity)
   · rw [Set.indicator_of_notMem hz,z38 hz]; simp)
  hint_ind
  (z11 fun z=>by
   have hpos:∀ τ∈Metric.ball τ₀ (τ₀ / 2),0 < τ:=fun τ hτ=>by
    have:=(abs_lt.mp (by simpa [Metric.mem_ball,Real.dist_eq] using hτ)).1; linarith
   refine ContinuousOn.mul ?_ continuousOn_const
   unfold p260
   refine (ContinuousOn.neg (continuousOn_const.div continuousOn_id fun τ hτ=>(hpos τ hτ).ne')).mul ?_
   refine ContinuousOn.congr (f:=fun τ=>∏ j:Fin N,∏ b:Fin 3,
     (Real.sqrt (2*Real.pi*τ))⁻¹*Real.exp (-((z j).ofLp b^2 / (2*τ)))) ?_
    (fun τ hτ=>by unfold p265 p259; exact Finset.prod_congr rfl fun _ _ =>
     Finset.prod_congr rfl fun _ _=>p113 (hpos τ hτ) _)
   refine continuousOn_finsetProd _ fun _ _=>continuousOn_finsetProd _ fun _ _=>?_
   refine (ContinuousOn.inv₀ ((Real.continuous_sqrt.comp (z40.mul continuous_id)).continuousOn)
    fun τ hτ=>by
     have htp:0 < τ:=hpos τ hτ
     exact (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) htp)).ne').mul ?_
   exact z15.comp_continuousOn (ContinuousOn.neg
    (continuousOn_const.div (z40.mul continuous_id).continuousOn
     fun τ hτ=>(mul_pos two_pos (hpos τ hτ)).ne')))).continuousAt
   (Metric.ball_mem_nhds τ₀ (by linarith)) |>.continuousWithinAt
lemma p42 {N:ℕ} {φ : Conf N→ℝ}
  (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) (y:Conf N) :
  IntegrableOn (fun τ : ℝ=>Real.exp (-τ)*∫ z:Conf N,p265 τ z*φ (y+z)) (Set.Ioi 0):=by
 obtain ⟨B,hB⟩:=hφ_cs.exists_bound_of_continuous hφ_c
 refine (p47.mul_const (max B 0)).mono'
  (((z15.comp continuous_neg).continuousOn.mul
   (p20 hφ_c hφ_cs y)).aestronglyMeasurable z45) ?_
 filter_upwards [ae_restrict_mem z45] with τ hτ
 rw [norm_mul,z16 (z17 _).le]
 exact z34 (p18 hτ hφ_c hφ_cs hB y) (z17 _).le
lemma p33 {N:ℕ} (i:Fin N) (a:Fin 3) {φ : Conf N→ℝ}
  (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) (y:Conf N) :
  IntegrableOn (fun τ : ℝ=>Real.exp (-τ)*∫ z:Conf N,p260 τ i a z*φ (y+z)) (Set.Ioi 0):=by
 obtain ⟨B,hB⟩:=hφ_cs.exists_bound_of_continuous hφ_c
 refine (p0.mul_const (Real.sqrt (2 / Real.pi)*max B 0)).mono'
  (((z15.comp continuous_neg).continuousOn.mul
   (p12 i a hφ_c hφ_cs y)).aestronglyMeasurable z45) ?_
 filter_upwards [ae_restrict_mem z45] with τ hτ
 rw [norm_mul,z16 (z17 _).le,mul_assoc]
 exact z34 (p11 hτ i a hφ_c hφ_cs hB y) (z17 _).le
lemma p43 {N:ℕ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
  {η : Conf N→ℝ} (hη : ContDiff ℝ 1 η) (hη_cs:HasCompactSupport η) (y:Conf N) :
  HasDerivAt (fun τ : ℝ=>∫ z:Conf N,p265 τ z*η (y+z))
   (-(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,
    ∫ z:Conf N,p260 τ₀ i a z*fderiv ℝ η (y+z) (dir i a)) τ₀:=by
 obtain ⟨B,hB⟩:=hη_cs.exists_bound_of_continuous hη.continuous
 let K:Set (Conf N):=tsupport (fun z=>η (y+z))
 have hK_cp:IsCompact K:=(hη_cs.comp_homeomorph (Homeomorph.addLeft y)).isCompact
 obtain ⟨R,hR⟩:=isBounded_iff_forall_norm_le.mp hK_cp.isBounded
 let H₀ : ℝ:=((Real.sqrt (2*Real.pi*(τ₀ / 2)))⁻¹)^(3*N)
 let C:ℝ:=(1 / 2:ℝ)*(3*(N:ℝ))*((max R 0^2 / (τ₀ / 2)^2+1 / (τ₀ / 2))*H₀)*max B 0
 have hint_ind:Integrable (K.indicator (fun _=>C)) volume :=
  (integrableOn_const hK_cp.measure_lt_top.ne).integrable_indicator hK_cp.measurableSet
 let F' (τ : ℝ) (z:Conf N):ℝ :=
  ((1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,(((z i).ofLp a^2 / τ^2 - 1 / τ)*p265 τ z))*η (y+z)
 have hF'_meas:AEStronglyMeasurable (F' τ₀) volume :=
  (((z40.mul (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun a _ =>
   (((((p215 a).comp (continuous_apply i)).pow 2).div_const _).sub z40).mul
    (p146 τ₀))).mul (hη.continuous.comp (z40.add continuous_id)))).aestronglyMeasurable
 have hdom:∀ᵐ z:Conf N,∀ τ∈Metric.ball τ₀ (τ₀ / 2),‖F' τ z‖ ≤ K.indicator (fun _=>C) z:=by
  refine z11 fun z τ hτ=>?_
  have hτ_gt:τ₀ / 2 < τ:=by
   have:=(abs_lt.mp (by simpa [Metric.mem_ball,Real.dist_eq] using hτ)).1; linarith
  by_cases hz : z∈K
  ·
   rw [Set.indicator_of_mem hz]; dsimp only [F']; rw [norm_mul]
   have hhk:p265 τ z ≤ H₀:=p221 (by linarith) hτ_gt z
   have hsum_le:‖(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,(((z i).ofLp a^2 / τ^2 - 1 / τ)*p265 τ z)‖ ≤
     (1 / 2:ℝ)*(3*(N:ℝ))*((max R 0^2 / (τ₀ / 2)^2+1 / (τ₀ / 2))*H₀):=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
    have hs:|∑ i:Fin N,∑ a:Fin 3,(((z i).ofLp a^2 / τ^2 - 1 / τ)*p265 τ z)| ≤
      3*(N:ℝ)*((max R 0^2 / (τ₀ / 2)^2+1 / (τ₀ / 2))*H₀):=by
     calc
      _ ≤ ∑ i:Fin N,∑ a:Fin 3,|((z i).ofLp a^2 / τ^2 - 1 / τ)*p265 τ z| :=
        (z20 _ _).trans (z19 fun _ _=>z20 _ _)
      _ ≤ ∑ _i:Fin N,∑ _a:Fin 3,(max R 0^2 / (τ₀ / 2)^2+1 / (τ₀ / 2))*H₀ :=
       z19 fun i _=>z19 fun a _=>by
        rw [abs_mul,z62 (p216 (by linarith) _)]
        have hzi:|(z i).ofLp a| ≤ max R 0 :=
         ((PiLp.norm_apply_le (z i) a).trans (norm_le_pi_norm z i)).trans ((hR z hz).trans (le_max_left R 0))
        have hzi2:(z i).ofLp a^2 ≤ max R 0^2:=by
         simpa [sq_abs] using pow_le_pow_left₀ (z63 _) hzi 2
        have hsub:|(z i).ofLp a^2 / τ^2 - 1 / τ| ≤ max R 0^2 / (τ₀ / 2)^2+1 / (τ₀ / 2) :=
         (abs_sub _ _).trans (by
          have hτp:0 < τ:=by linarith
          rw [z62 (by positivity),abs_of_pos (one_div_pos.mpr hτp)]
          exact add_le_add
           (div_le_div₀ (by positivity) hzi2 (by positivity) (pow_le_pow_left₀ (by linarith) hτ_gt.le 2))
           (one_div_le_one_div_of_le (by linarith) hτ_gt.le))
        exact mul_le_mul hsub hhk (p216 (by linarith) _) (by positivity)
      _=_:=by simp; ring
    linarith
   exact mul_le_mul hsum_le ((hB _).trans (le_max_left B 0)) (z48 _) (by positivity)
  · rw [Set.indicator_of_notMem hz]; dsimp only [F']; rw [z38 hz]; simp
 have hres:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (Metric.ball_mem_nhds τ₀ (by linarith))
  (z11 fun τ=>((p146 τ).mul (hη.continuous.comp (z40.add continuous_id))).aestronglyMeasurable)
  (p58 hτ₀ hη.continuous hη_cs y) hF'_meas hdom hint_ind
  (z11 fun z τ hτ=>(p76 (by
   have:=(abs_lt.mp (by simpa [Metric.mem_ball,Real.dist_eq] using hτ)).1; linarith) z).mul_const (η (y+z)))).2
 refine hres.congr_deriv ?_
 have hint_term (i:Fin N) (a:Fin 3):Integrable (fun z:Conf N =>
   (((z i).ofLp a^2 / τ₀^2 - 1 / τ₀)*p265 τ₀ z)*η (y+z)) volume :=
  ((((((p215 a).comp (continuous_apply i)).pow 2).div_const _).sub z40).mul
   (p146 τ₀) |>.mul (hη.continuous.comp (z40.add continuous_id))).integrable_of_hasCompactSupport
   (z12 hK_cp fun z hz=>by
    by_contra hn; exact hz (by simp [z38 hn]))
 have hrew:(fun z:Conf N=>F' τ₀ z)=fun z =>
   (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,
    (((z i).ofLp a^2 / τ₀^2 - 1 / τ₀)*p265 τ₀ z)*η (y+z):=by
  funext z; dsimp only [F']; rw [mul_assoc,Finset.sum_mul]
  congr 1; exact z18 rfl fun i _=>Finset.sum_mul ..
 rw [hrew,z46,integral_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>hint_term i a]
 rw [show -(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,∫ z,p260 τ₀ i a z*fderiv ℝ η (y+z) (dir i a) =
   (1 / 2:ℝ)*∑ i:Fin N,-(∑ a:Fin 3,∫ z,p260 τ₀ i a z*fderiv ℝ η (y+z) (dir i a)) by
  rw [Finset.sum_neg_distrib]; ring]
 congr 1; refine z18 rfl fun i _=>?_
 rw [integral_finsetSum _ fun a _=>hint_term i a,← Finset.sum_neg_distrib]
 exact z18 rfl fun a _=>p213 hτ₀ i a hη hη_cs y
lemma p21 {N:ℕ} {η : Conf N→ℝ}
  (hη_c:Continuous η) (hη_cs:HasCompactSupport η) (y:Conf N) :
  Tendsto (fun k:ℕ=>∫ z:Conf N,p265 (1 / ((k:ℝ)+1)) z*η (y+z)) atTop (𝓝 (η y)):=by
 obtain ⟨B,hB⟩:=hη_cs.exists_bound_of_continuous hη_c
 rw [Metric.tendsto_atTop]
 intro ε hε
 obtain ⟨ρ,hρ_pos,hρ⟩:=Metric.continuousAt_iff.mp (hη_c.continuousAt (x:=y)) (ε / 2) (by linarith)
 have hB_pos:0 < 2*max B 0+1:=by positivity
 obtain ⟨K,hK⟩:=ENNReal.tendsto_atTop_zero.mp (p53 (N:=N) hρ_pos) _
  (ENNReal.ofReal_pos.mpr (by positivity:(0:ℝ) < (ε / 2) / (2*max B 0+1)))
 refine ⟨K,fun k hk=>?_⟩
 let t:ℝ:=1 / ((k:ℝ)+1)
 have ht:0 < t:=by positivity
 rw [Real.dist_eq,show (∫ z,p265 t z*η (y+z)) - η y=∫ z,p265 t z*(η (y+z) - η y) by
  have hc:∫ z:Conf N,p265 t z*η y=η y:=by rw [integral_mul_const,p187 ht,one_mul]
  conv_lhs=>arg 2; rw [← hc]
  rw [← integral_sub (p58 ht hη_c hη_cs y) ((p145 ht).mul_const _)]
  exact z36 (z11 fun _=>by dsimp only; ring)]
 have hint_out:Integrable (fun z:Conf N=>if ρ ≤ ‖z‖ then p265 t z*(2*max B 0) else 0) volume :=
  ((p145 ht).mul_const _).mono'
   (((p146 t).mul z40).measurable.ite
    (measurableSet_le z39 continuous_norm.measurable) z39).aestronglyMeasurable
   (z11 fun z=>by
    by_cases hz : ρ ≤ ‖z‖
    · rw [if_pos hz,z16 (z65 (p216 ht z) (by positivity))]
    · rw [if_neg hz,norm_zero]; exact z65 (p216 ht z) (by positivity))
 have htail_le:(∫ z:Conf N,if ρ ≤ ‖z‖ then p265 t z*(2*max B 0) else 0) < ε / 2:=by
  have h1:=hK k hk
  have hi:Integrable (fun z:Conf N=>if ρ ≤ ‖z‖ then p265 t z else 0) :=
   (p145 ht).mono'
    ((p146 t).measurable.ite
     (measurableSet_le z39 continuous_norm.measurable) z39).aestronglyMeasurable
    (z11 fun z=>by
     by_cases hz : ρ ≤ ‖z‖
     · rw [if_pos hz,z16 (p216 ht z)]
     · rw [if_neg hz,norm_zero]; exact p216 ht z)
  have hrew_tail:(∫⁻ z:Conf N,if ρ ≤ ‖z‖ then ENNReal.ofReal (p265 t z) else 0) =
    ENNReal.ofReal (∫ z:Conf N,if ρ ≤ ‖z‖ then p265 t z else 0):=by
   rw [z37 hi (z11 fun z=>by
    by_cases hz : ρ ≤ ‖z‖ <;> simp [hz,p216 ht z])]
   exact z47 fun z=>by by_cases hz:ρ ≤ ‖z‖ <;> simp [hz]
  rw [hrew_tail] at h1
  have hreal:(∫ z,if ρ ≤ ‖z‖ then p265 t z else 0) ≤ (ε / 2) / (2*max B 0+1) :=
   (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  rw [show (∫ z,if ρ ≤ ‖z‖ then p265 t z*(2*max B 0) else 0) =
    (∫ z,if ρ ≤ ‖z‖ then p265 t z else 0)*(2*max B 0) by
   rw [← integral_mul_const]; exact z36 (z11 fun z=>by
    by_cases hz : ρ ≤ ‖z‖ <;> simp [hz])]
  calc
   _ ≤ (ε / 2) / (2*max B 0+1)*(2*max B 0):=z35 hreal (by positivity)
   _ < (ε / 2) / (2*max B 0+1)*(2*max B 0+1):=mul_lt_mul_of_pos_left (by linarith) (by positivity)
   _=ε / 2:=div_mul_cancel₀ _ hB_pos.ne'
 have hint_sub:Integrable (fun z:Conf N=>p265 t z*(η (y+z) - η y)) volume :=
  ((p58 ht hη_c hη_cs y).sub ((p145 ht).mul_const (η y))).congr
   (z11 fun z=>by dsimp only [Pi.sub_apply]; ring)
 calc
  |∫ z,p265 t z*(η (y+z) - η y)|
  _ ≤ ∫ z,|p265 t z*(η (y+z) - η y)| := abs_integral_le_integral_abs
  _ ≤ ∫ z,(p265 t z*(ε / 2)+(if ρ ≤ ‖z‖ then p265 t z*(2*max B 0) else 0)) :=
   integral_mono hint_sub.abs (((p145 ht).mul_const _).add hint_out) fun z=>by
     rw [abs_mul,z62 (p216 ht z)]
     by_cases hz : ρ ≤ ‖z‖
     ·
      rw [if_pos hz]
      have h1:=(hB (y+z)).trans (le_max_left B 0)
      have h2:=(hB y).trans (le_max_left B 0)
      rw [Real.norm_eq_abs] at h1 h2
      have hsub_b:|η (y+z) - η y| ≤ 2*max B 0:=(abs_sub _ _).trans (by linarith)
      linarith [z34 hsub_b (p216 ht z),
       z65 (p216 ht z) (by linarith:(0:ℝ) ≤ ε / 2)]
     ·
      rw [if_neg hz,add_zero]
      exact z34 (by
       simpa [Real.dist_eq] using (hρ (by simpa [dist_eq_norm] using not_le.mp hz)).le) (p216 ht z)
  _=ε / 2+∫ z,if ρ ≤ ‖z‖ then p265 t z*(2*max B 0) else 0:=by
   rw [integral_add ((p145 ht).mul_const _) hint_out,integral_mul_const,p187 ht,one_mul]
  _ < ε:=by linarith
lemma p124 {N:ℕ} {F:Conf N→ℂ} (hF:MemLp F 2)
  (η : Conf N→ℝ) (hη : ContDiff ℝ 1 η) (hη_cs:HasCompactSupport η) :
  ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
   ∫ x,p237 i a F x*(fderiv ℝ η x (dir i a):ℂ)) +
   ∫ x,p245 F x*(η x:ℂ)=∫ x,F x*(η x:ℂ):=by
 have hη_mem:=p162 hη.continuous hη_cs
 have hdη_mem (i:Fin N) (a:Fin 3) :=
  p162 (p128 hη (dir i a)) (p6 hη_cs (dir i a))
 obtain ⟨B₀,hB₀⟩:=hη_cs.exists_bound_of_continuous hη.continuous
 have hpt_id (y:Conf N) :
   ((1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,
    ∫ τ in Set.Ioi (0:ℝ),Real.exp (-τ)*∫ z:Conf N,p260 τ i a z*fderiv ℝ η (y+z) (dir i a)) +
    ∫ τ in Set.Ioi (0:ℝ),Real.exp (-τ)*∫ z:Conf N,p265 τ z*η (y+z)=η y:=by
  let g0 (τ : ℝ):ℝ:=Real.exp (-τ)*∫ z:Conf N,p265 τ z*η (y+z)
  let gd (i:Fin N) (a:Fin 3) (τ : ℝ):ℝ :=
   Real.exp (-τ)*∫ z:Conf N,p260 τ i a z*fderiv ℝ η (y+z) (dir i a)
  let G (τ : ℝ):ℝ:=g0 τ+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,gd i a τ
  have hg0_int:IntegrableOn g0 (Set.Ioi 0):=p42 hη.continuous hη_cs y
  have hgd_int (i:Fin N) (a:Fin 3):IntegrableOn (gd i a) (Set.Ioi 0) :=
   p33 i a (p128 hη (dir i a)) (p6 hη_cs (dir i a)) y
  have hG_int:IntegrableOn G (Set.Ioi 0) :=
   hg0_int.add ((integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>hgd_int i a).const_mul _)
  have hh_deriv {τ : ℝ} (hτ : 0 < τ):HasDerivAt g0 (-G τ) τ:=by
   have he:HasDerivAt (fun s:ℝ=>Real.exp (-s)) (-Real.exp (-τ)) τ :=
    ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_id τ).neg).congr_deriv (by ring)
   have hmul:=he.mul (p43 hτ hη hη_cs y)
   refine hmul.congr_deriv ?_
   dsimp only [G,g0,gd]; simp_rw [← z24]; ring
  have hh_top:Tendsto g0 atTop (𝓝 0) :=
   squeeze_zero_norm' (a:=fun τ : ℝ=>Real.exp (-τ)*max B₀ 0)
    (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with τ hτ
      rw [norm_mul,z16 (z17 _).le]
      exact z34 (p18 hτ hη.continuous hη_cs hB₀ y) (z17 _).le)
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (max B₀ 0))
  have hftc (k:ℕ):g0 (1 / ((k:ℝ)+1))=∫ τ in Set.Ioi (1 / ((k:ℝ)+1)),G τ:=by
   have ha:0 < 1 / ((k:ℝ)+1):=by positivity
   simpa using (integral_Ioi_of_hasDerivAt_of_tendsto (a:=1 / ((k:ℝ)+1)) (m:=0)
    (f:=fun τ=>-g0 τ) (f':=G)
    (hh_deriv ha).continuousAt.neg.continuousWithinAt.tendsto
    (fun τ hτ=>(hh_deriv (ha.trans hτ)).neg.congr_deriv (neg_neg _))
    (hG_int.mono_set (Set.Ioi_subset_Ioi ha.le))
    (by simpa using hh_top.neg)).symm
  have hlhs_lim:Tendsto (fun k:ℕ=>g0 (1 / ((k:ℝ)+1))) atTop (𝓝 (η y)):=by
   simpa using (z15.continuousAt.tendsto.comp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).neg)).mul
    (p21 hη.continuous hη_cs y)
  have hrhs_lim:Tendsto (fun k:ℕ=>∫ τ in Set.Ioi (1 / ((k:ℝ)+1)),G τ) atTop
    (𝓝 (∫ τ in Set.Ioi (0:ℝ),G τ)):=by
   have heq_k (k:ℕ):(∫ τ in Set.Ioi (1 / ((k:ℝ)+1)),G τ) =
     ∫ τ in Set.Ioi (0:ℝ),(Set.Ioi (1 / ((k:ℝ)+1))).indicator G τ:=by
    rw [setIntegral_indicator z45,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by positivity:(0:ℝ) ≤ 1 / ((k:ℝ)+1)))]
   simp_rw [heq_k]
   exact tendsto_integral_of_dominated_convergence (fun τ=>‖G τ‖)
    (fun _=>hG_int.aestronglyMeasurable.indicator z45) hG_int.norm
    (fun k=>z11 fun τ=>by
     by_cases hτ : τ∈Set.Ioi (1 / ((k : ℝ)+1))
     · rw [Set.indicator_of_mem hτ]
     · rw [Set.indicator_of_notMem hτ,norm_zero]; exact z48 _)
    (by
      filter_upwards [ae_restrict_mem z45] with τ hτ
      exact z44.congr'
       (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (gt_mem_nhds hτ)).mono
        fun k hk=>(Set.indicator_of_mem hk G).symm))
  have hG_eq:=tendsto_nhds_unique hrhs_lim (hlhs_lim.congr hftc)
  dsimp only [G] at hG_eq
  rw [integral_add hg0_int ((integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>hgd_int i a).const_mul _),
    z46,integral_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>hgd_int i a] at hG_eq
  have heq_s:∑ i:Fin N,∫ τ in Set.Ioi (0:ℝ),∑ a:Fin 3,gd i a τ =
    ∑ i:Fin N,∑ a:Fin 3,∫ τ in Set.Ioi (0:ℝ),gd i a τ :=
   z18 rfl fun i _=>integral_finsetSum _ fun a _=>hgd_int i a
  rw [heq_s] at hG_eq; linarith
 have hres0_rew (y:Conf N):p245 (fun x=>(η x:ℂ)) y =
   ((∫ τ in Set.Ioi (0:ℝ),Real.exp (-τ)*∫ z:Conf N,p265 τ z*η (y+z):ℝ):ℂ):=by
  unfold p245
  have hc:=Complex.ofRealCLM.integral_comp_comm (p42 hη.continuous hη_cs y)
  have hL:(∫ τ in Set.Ioi (0:ℝ),(Real.exp (-τ):ℂ)*p254 τ (fun x=>(η x:ℂ)) y) =
    ∫ τ in Set.Ioi (0:ℝ),Complex.ofRealCLM (Real.exp (-τ)*∫ z,p265 τ z*η (y+z)) :=
   setIntegral_congr_fun z45 fun τ hτ=>by
    rw [p189 τ (fun x=>(η x:ℂ)) y,
      ← (p28 N).integral_comp (Homeomorph.neg (Conf N)).measurableEmbedding]
    have hm:=Complex.ofRealCLM.integral_comp_comm (p58 hτ hη.continuous hη_cs y)
    change (Real.exp (-τ):ℂ)*∫ z,(p265 τ (-z):ℂ)*(η (y - -z):ℂ)=_
    simp_rw [p234,sub_neg_eq_add]
    rw [show (∫ z,(p265 τ z:ℂ)*(η (y+z):ℂ))=((∫ z,p265 τ z*η (y+z):ℝ):ℂ) by
     simpa [Complex.ofReal_mul] using hm]; simp [Complex.ofReal_mul]
  exact hL.trans hc
 have hdres_rew (i:Fin N) (a:Fin 3) (y:Conf N) :
   p237 i a (fun x=>(fderiv ℝ η x (dir i a):ℂ)) y =
   -((∫ τ in Set.Ioi (0:ℝ),Real.exp (-τ)*∫ z:Conf N,p260 τ i a z*fderiv ℝ η (y+z) (dir i a):ℝ):ℂ):=by
  let φ : Conf N→ℝ:=fun x=>fderiv ℝ η x (dir i a)
  have hφ_c:=p128 hη (dir i a)
  have hφ_cs:=p6 hη_cs (dir i a)
  unfold p237
  have hc:=Complex.ofRealCLM.integral_comp_comm (p33 i a hφ_c hφ_cs y)
  have hL:(∫ τ in Set.Ioi (0:ℝ),(Real.exp (-τ):ℂ)*p247 τ i a (fun x=>(φ x:ℂ)) y) =
    -(∫ τ in Set.Ioi (0:ℝ),Complex.ofRealCLM (Real.exp (-τ)*∫ z,p260 τ i a z*φ (y+z))):=by
   rw [← integral_neg]
   refine setIntegral_congr_fun z45 fun τ hτ=>?_
   have hdm_sub:p247 τ i a (fun x=>(φ x:ℂ)) y=-((∫ z,p260 τ i a z*φ (y+z):ℝ):ℂ):=by
    unfold p247
    rw [← integral_add_left_eq_self (fun x=>(p260 τ i a (y - x):ℂ)*(φ x:ℂ)) y]
    rw [show (∫ z,(p260 τ i a (y - (y+z)):ℂ)*(φ (y+z):ℂ)) =
      -(∫ z,(p260 τ i a z:ℂ)*(φ (y+z):ℂ)) by
     rw [← integral_neg]; exact z36 (z11 fun z=>by
      dsimp only; rw [show y - (y+z)=-z by abel,p235]; push_cast; ring)]
    congr 1; simpa [Complex.ofReal_mul] using Complex.ofRealCLM.integral_comp_comm
     (p49 hτ i a hφ_c hφ_cs y)
   rw [hdm_sub]; simp [Complex.ofReal_mul]
  exact hL.trans (congrArg Neg.neg hc)
 have hI0_int:Integrable (fun y:Conf N=>F y*p245 (fun x=>(η x:ℂ)) y) :=
  hF.integrable_mul (p184 hη_mem)
 have hId_int (i:Fin N) (a:Fin 3) :
   Integrable (fun y:Conf N=>F y*p237 i a (fun x=>(fderiv ℝ η x (dir i a):ℂ)) y) :=
  hF.integrable_mul (p161 i a (hdη_mem i a))
 have hswap0:∫ x,p245 F x*(η x:ℂ)=∫ y,F y*p245 (fun x=>(η x:ℂ)) y:=by
  have hsm_k:=p8 (N:=N)
  have hfy_int:Integrable (fun p:ℝ × Conf N =>
    F p.2*(((Real.exp (-p.1)*∫ z:Conf N,p265 p.1 z*η (p.2+z)):ℝ):ℂ))
    ((volume.restrict (Set.Ioi (0:ℝ))).prod volume):=by
   let η_abs:Conf N→ℂ:=fun z=>((|η z| : ℝ):ℂ)
   have hη_abs_mem:MemLp η_abs 2 volume :=
    p162 hη.continuous.abs (z12 hη_cs.isCompact fun x hx=>by
     by_contra hn; exact hx (by simp [z38 hn]))
   have hsm_I:StronglyMeasurable (fun p:ℝ × Conf N=>∫ z:Conf N,p265 p.1 z*η (p.2+z)):=by
    convert ((hsm_k.comp_measurable
      ((z42.fst.prodMk (z39:Measurable fun _=>(0:Conf N))).prodMk z43.neg)).mul
     (hη.continuous.stronglyMeasurable.comp_measurable
      (z42.snd.add z43))).integral_prod_right' using 1
    · funext p; exact z36 (z11 fun _=>by simp)
    · exact inferInstance
   have haesm:AEStronglyMeasurable (fun p:ℝ × Conf N =>
     F p.2*(((Real.exp (-p.1)*∫ z:Conf N,p265 p.1 z*η (p.2+z)):ℝ):ℂ))
     ((volume.restrict (Set.Ioi (0:ℝ))).prod volume) :=
    (hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
     (z13.comp_stronglyMeasurable
      (((z15.comp continuous_neg).stronglyMeasurable.comp_measurable z42).mul hsm_I)).aestronglyMeasurable
   refine ⟨haesm,?_⟩; rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ haesm.enorm]
   have hm_e:Measurable (fun τ : ℝ=>ENNReal.ofReal (Real.exp (-τ))) :=
    (z15.measurable.comp (measurable_id (α:=ℝ)).neg).ennreal_ofReal
   calc
    ∫⁻ τ in Set.Ioi (0:ℝ),∫⁻ y:Conf N,
       ‖F y*(((Real.exp (-τ)*∫ z,p265 τ z*η (y+z)):ℝ):ℂ)‖ₑ
    _ ≤ ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)) *
       ((∫⁻ y,‖F y‖ₑ^2)^(1 / (2:ℝ))*(∫⁻ x,‖η_abs x‖ₑ^2)^(1 / (2:ℝ))) :=
     setLIntegral_mono' z45 fun τ hτ=>by
      have hpt (y:Conf N) :
        ‖F y*(((Real.exp (-τ)*∫ z,p265 τ z*η (y+z)):ℝ):ℂ)‖ₑ ≤
        ENNReal.ofReal (Real.exp (-τ))*(‖F y‖ₑ*‖p254 τ η_abs y‖ₑ):=by
       rw [enorm_mul,← ofReal_norm (Complex.ofReal _),z14,Real.norm_eq_abs,
         abs_mul,abs_of_pos (z17 _),z25 (z17 _).le]
       have hI:ENNReal.ofReal |∫ z,p265 τ z*η (y+z)| ≤ ‖p254 τ η_abs y‖ₑ:=by
        have hm_eq:p254 τ η_abs y=((∫ z,p265 τ z * |η (y+z)| : ℝ):ℂ):=by
         rw [p189 τ η_abs y,
           ← (p28 N).integral_comp (Homeomorph.neg (Conf N)).measurableEmbedding]
         change (∫ z,(p265 τ (-z):ℂ)*η_abs (y - -z))=_
         simp_rw [p234,sub_neg_eq_add]
         simpa [η_abs,Complex.ofReal_mul] using Complex.ofRealCLM.integral_comp_comm
          (p58 hτ hη.continuous.abs
           (z12 hη_cs.isCompact fun x hx=>by
            by_contra hn; exact hx (by simp [z38 hn])) y)
        rw [hm_eq,← ofReal_norm,z14,
          z16 (integral_nonneg fun z=>z65 (p216 hτ z) (z63 _))]
        exact z28 (abs_integral_le_integral_abs.trans_eq
         (z36 (z11 fun z=>by
          dsimp only; rw [abs_mul,z62 (p216 hτ z)])))
       calc
        ‖F y‖ₑ*(ENNReal.ofReal (Real.exp (-τ))*ENNReal.ofReal |∫ z,p265 τ z*η (y+z)|)
        _=ENNReal.ofReal (Real.exp (-τ))*(‖F y‖ₑ*ENNReal.ofReal |∫ z,p265 τ z*η (y+z)|):=by ring
        _ ≤ _:=z34 (z34 hI z64) z64
      refine (lintegral_mono hpt).trans ?_
      rw [z41 _ _ z26]
      have hcs:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
       hF.aestronglyMeasurable.aemeasurable.enorm
       (p119 hτ hη_abs_mem).aestronglyMeasurable.aemeasurable.enorm
      simp only [Pi.mul_apply,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,z29] at hcs
      exact z34 (hcs.trans (z34
       (ENNReal.rpow_le_rpow (p51 hτ hη_abs_mem.aestronglyMeasurable.aemeasurable) (by norm_num))
       z64)) z64
    _=(∫⁻ y,‖F y‖ₑ^2)^(1 / (2:ℝ))*(∫⁻ x,‖η_abs x‖ₑ^2)^(1 / (2:ℝ)):=by
     rw [lintegral_mul_const _ hm_e,← z37 p47
      (z11 fun _=>(z17 _).le),p91,ENNReal.ofReal_one,one_mul]
    _ < ⊤:=z30
     (z27 (by norm_num) (p57 hF).ne)
     (z27 (by norm_num) (p57 hη_abs_mem).ne)
  calc
   ∫ x,p245 F x*(η x:ℂ)
   _=∫ x,∫ τ in Set.Ioi (0:ℝ),(Real.exp (-τ):ℂ)*p254 τ F x*(η x:ℂ) :=
    z36 (z11 fun x=>by unfold p245; exact (integral_mul_const _ _).symm)
   _=∫ τ in Set.Ioi (0:ℝ),∫ x,(Real.exp (-τ):ℂ)*p254 τ F x*(η x:ℂ) :=
    (integral_integral_swap (p30 hF hη_mem)).symm
   _=∫ τ in Set.Ioi (0:ℝ),∫ y,F y*(((Real.exp (-τ)*∫ z,p265 τ z*η (y+z)):ℝ):ℂ) :=
    setIntegral_congr_fun z45 fun τ hτ=>by
     rw [show (∫ x,(Real.exp (-τ):ℂ)*p254 τ F x*(η x:ℂ)) =
       (Real.exp (-τ):ℂ)*∫ x,p254 τ F x*(η x:ℂ) by
      simp_rw [mul_assoc]; exact z46 _ _,
      p41 hτ hF hη.continuous hη_cs,← z46]
     exact z36 (z11 fun _=>by push_cast; ring)
   _=∫ y,∫ τ in Set.Ioi (0:ℝ),F y*(((Real.exp (-τ)*∫ z,p265 τ z*η (y+z)):ℝ):ℂ) :=
    integral_integral_swap hfy_int
   _=∫ y,F y*p245 (fun x=>(η x:ℂ)) y:=z36 (z11 fun y=>by
    dsimp only; rw [z46,hres0_rew y]; congr 1
    exact Complex.ofRealCLM.integral_comp_comm (p42 hη.continuous hη_cs y))
 have hswapd (i:Fin N) (a:Fin 3) :
   ∫ x,p237 i a F x*(fderiv ℝ η x (dir i a):ℂ) =
   -(∫ y,F y*p237 i a (fun x=>(fderiv ℝ η x (dir i a):ℂ)) y):=by
  let φ : Conf N→ℝ:=fun x=>fderiv ℝ η x (dir i a)
  have hφ_c:=p128 hη (dir i a)
  have hφ_cs:=p6 hη_cs (dir i a)
  have hφ_mem:=hdη_mem i a
  have hfy_int:Integrable (fun p:ℝ × Conf N =>
    F p.2*(((Real.exp (-p.1)*∫ z:Conf N,p260 p.1 i a z*φ (p.2+z)):ℝ):ℂ))
    ((volume.restrict (Set.Ioi (0:ℝ))).prod volume):=by
   let φ_abs:Conf N→ℂ:=fun z=>((|φ z| : ℝ):ℂ)
   have hφ_abs_mem:MemLp φ_abs 2 volume :=
    p162 hφ_c.abs (z12 hφ_cs.isCompact fun x hx=>by
     by_contra hn
     exact hx (by
      dsimp only [φ_abs]; simp only [abs_eq_zero]
      exact z38 hn))
   have hsm_I:StronglyMeasurable (fun p:ℝ × Conf N=>∫ z:Conf N,p260 p.1 i a z*φ (p.2+z)):=by
    convert (((p7 i a).comp_measurable
      ((z42.fst.prodMk (z39:Measurable fun _=>(0:Conf N))).prodMk z43.neg)).mul
     (hφ_c.stronglyMeasurable.comp_measurable
      (z42.snd.add z43))).integral_prod_right' using 1
    · funext p; exact z36 (z11 fun _=>by simp [φ])
    · exact inferInstance
   have haesm:AEStronglyMeasurable (fun p:ℝ × Conf N =>
     F p.2*(((Real.exp (-p.1)*∫ z:Conf N,p260 p.1 i a z*φ (p.2+z)):ℝ):ℂ))
     ((volume.restrict (Set.Ioi (0:ℝ))).prod volume) :=
    (hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
     (z13.comp_stronglyMeasurable
      (((z15.comp continuous_neg).stronglyMeasurable.comp_measurable z42).mul hsm_I)).aestronglyMeasurable
   refine ⟨haesm,?_⟩; rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ haesm.enorm]
   let K:ENNReal:=ENNReal.ofReal (Real.sqrt (2 / Real.pi)) *
    (∫⁻ y,‖F y‖ₑ^2)^(1 / (2:ℝ))*(∫⁻ x,‖φ_abs x‖ₑ^2)^(1 / (2:ℝ))
   have hm_w:Measurable (fun τ : ℝ=>ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ)))) :=
    ((z15.measurable.comp (measurable_id (α:=ℝ)).neg).mul
     ((measurable_id (α:=ℝ)).pow_const _)).ennreal_ofReal
   calc
    ∫⁻ τ in Set.Ioi (0:ℝ),∫⁻ y:Conf N,
       ‖F y*(((Real.exp (-τ)*∫ z,p260 τ i a z*φ (y+z)):ℝ):ℂ)‖ₑ
    _ ≤ ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ)))*K :=
     setLIntegral_mono' z45 fun τ hτ=>by
      have hp:0 < τ:=hτ
      have hrew (y:Conf N):(∫ x,((|p260 τ i a (y - x)| : ℝ):ℂ)*φ_abs x) =
        ((∫ z,|p260 τ i a z| * |φ (y+z)| : ℝ):ℂ):=by
       have hchg:(∫ z,|p260 τ i a z| * |φ (y+z)|)=∫ x,|p260 τ i a (y - x)| * |φ x| := by
        rw [← integral_add_left_eq_self (fun x => |p260 τ i a (y - x)| * |φ x|) y]
        exact z36 (z11 fun z=>by
         dsimp only; rw [show y - (y+z)=-z by abel,p235,abs_neg])
       rw [hchg]
       have hi:Integrable (fun x => |p260 τ i a (y - x)| * |φ x|):=by
        rw [← (measurePreserving_add_left volume y).integrable_comp_emb (measurableEmbedding_addLeft y)]
        exact (p49 hp i a hφ_c hφ_cs y).norm.congr (z11 fun z=>by
         dsimp only [Function.comp_apply]; rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
          show y - (y+z)=-z by abel,p235,abs_neg])
       simpa [φ_abs,Complex.ofReal_mul] using Complex.ofRealCLM.integral_comp_comm hi
      have hconv_le:∫⁻ y,‖((∫ z,|p260 τ i a z| * |φ (y+z)| : ℝ):ℂ)‖ₑ^2 ≤
        ENNReal.ofReal (2 / (Real.pi*τ))*∫⁻ x,‖φ_abs x‖ₑ^2:=by
       have hc:=p81 (p74 hp i a) (p133 τ i a).abs
        hφ_abs_mem.aestronglyMeasurable.aemeasurable
       refine (z47 fun y=>by rw [← hrew y]).trans_le (hc.trans_eq ?_)
       congr 1
       rw [show (∫⁻ z,‖|p260 τ i a z|‖ₑ)=ENNReal.ofReal (Real.sqrt (2 / (Real.pi*τ))) by
        rw [← p99 hp i a,
          z37 (p74 hp i a) (z11 fun _=>z63 _)]
        exact z47 fun z=>by rw [← ofReal_norm,z16 (z63 _)],
        ← z32 (Real.sqrt_nonneg _) 2,Real.sq_sqrt (by positivity)]
      have hsm_c:StronglyMeasurable (fun y:Conf N=>((∫ z,|p260 τ i a z| * |φ (y+z)| : ℝ):ℂ)) :=
       z13.comp_stronglyMeasurable
        (((p133 τ i a).abs.comp continuous_snd).stronglyMeasurable.mul
         (hφ_c.abs.comp (continuous_fst.add continuous_snd)).stronglyMeasurable).integral_prod_right'
      have hpt (y:Conf N) :
        ‖F y*(((Real.exp (-τ)*∫ z,p260 τ i a z*φ (y+z)):ℝ):ℂ)‖ₑ ≤
        ENNReal.ofReal (Real.exp (-τ))*(‖F y‖ₑ*‖((∫ z,|p260 τ i a z| * |φ (y+z)| : ℝ):ℂ)‖ₑ):=by
       rw [enorm_mul,← ofReal_norm (Complex.ofReal _),z14,Real.norm_eq_abs,
         abs_mul,abs_of_pos (z17 _),z25 (z17 _).le]
       have hI:ENNReal.ofReal |∫ z,p260 τ i a z*φ (y+z)| ≤
         ‖((∫ z,|p260 τ i a z| * |φ (y+z)| : ℝ):ℂ)‖ₑ:=by
        rw [← ofReal_norm,z14,
          z16 (integral_nonneg fun _=>z65 (z63 _) (z63 _))]
        exact z28 (abs_integral_le_integral_abs.trans_eq
         (z36 (z11 fun _=>abs_mul _ _)))
       calc
        ‖F y‖ₑ*(ENNReal.ofReal (Real.exp (-τ))*ENNReal.ofReal |∫ z,p260 τ i a z*φ (y+z)|)
        _=ENNReal.ofReal (Real.exp (-τ))*(‖F y‖ₑ*ENNReal.ofReal |∫ z,p260 τ i a z*φ (y+z)|):=by ring
        _ ≤ _:=z34 (z34 hI z64) z64
      refine (lintegral_mono hpt).trans ?_
      rw [z41 _ _ z26]
      have hcs:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
       hF.aestronglyMeasurable.aemeasurable.enorm hsm_c.measurable.enorm.aemeasurable
      simp only [Pi.mul_apply,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,z29] at hcs
      have hcb:=ENNReal.rpow_le_rpow hconv_le (by norm_num:(0:ℝ) ≤ 1 / 2)
      rw [z33 _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_pos (by positivity:(0:ℝ) < 2 / (Real.pi*τ)),
        show (2 / (Real.pi*τ))^(1 / (2:ℝ))=Real.sqrt (2 / Real.pi)*τ^(-(1 / 2:ℝ)) by
         rw [← Real.sqrt_eq_rpow,show 2 / (Real.pi*τ)=(2 / Real.pi)*τ⁻¹ by field_simp,
           z55 (by positivity),Real.sqrt_eq_rpow τ⁻¹,Real.inv_rpow hp.le,← z54 hp.le],
        z25 (Real.sqrt_nonneg _)] at hcb
      calc
       ENNReal.ofReal (Real.exp (-τ))*∫⁻ y,‖F y‖ₑ*‖((∫ z,|p260 τ i a z| * |φ (y+z)| : ℝ):ℂ)‖ₑ
       _ ≤ ENNReal.ofReal (Real.exp (-τ))*((∫⁻ y,‖F y‖ₑ^2)^(1 / (2:ℝ)) *
          ((ENNReal.ofReal (Real.sqrt (2 / Real.pi))*ENNReal.ofReal (τ^(-(1 / 2:ℝ)))) *
           (∫⁻ x,‖φ_abs x‖ₑ^2)^(1 / (2:ℝ)))) :=
        z34 (hcs.trans (z34 hcb z64)) z64
       _=ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ)))*K:=by
        dsimp only [K]; rw [z25 (z17 _).le]; ring
    _=(∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*τ^(-(1 / 2:ℝ))))*K :=
     lintegral_mul_const _ hm_w
    _ < ⊤:=z30 (by
     rw [← z37 p0
      (by
        filter_upwards [ae_restrict_mem z45] with τ hτ
        exact z65 (z17 _).le (z51 hτ _).le)]
     exact ENNReal.ofReal_lt_top)
     (z30 (z30 ENNReal.ofReal_lt_top
      (z27 (by norm_num) (p57 hF).ne))
      (z27 (by norm_num) (p57 hφ_abs_mem).ne))
  calc
   ∫ x,p237 i a F x*(φ x:ℂ)
   _=∫ x,∫ τ in Set.Ioi (0:ℝ),(Real.exp (-τ):ℂ)*p247 τ i a F x*(φ x:ℂ) :=
    z36 (z11 fun x=>by unfold p237; exact (integral_mul_const _ _).symm)
   _=∫ τ in Set.Ioi (0:ℝ),∫ x,(Real.exp (-τ):ℂ)*p247 τ i a F x*(φ x:ℂ) :=
    (integral_integral_swap (p17 i a hF hφ_mem)).symm
   _=∫ τ in Set.Ioi (0:ℝ),∫ y,F y*(((Real.exp (-τ)*∫ z,p260 τ i a z*φ (y+z)):ℝ):ℂ) :=
    setIntegral_congr_fun z45 fun τ hτ=>by
     rw [show (∫ x,(Real.exp (-τ):ℂ)*p247 τ i a F x*(φ x:ℂ)) =
       (Real.exp (-τ):ℂ)*∫ x,p247 τ i a F x*(φ x:ℂ) by
      simp_rw [mul_assoc]; exact z46 _ _,
      p32 hτ i a hF hφ_c hφ_cs,← z46]
     exact z36 (z11 fun _=>by push_cast; ring)
   _=∫ y,∫ τ in Set.Ioi (0:ℝ),F y*(((Real.exp (-τ)*∫ z,p260 τ i a z*φ (y+z)):ℝ):ℂ) :=
    integral_integral_swap hfy_int
   _=-(∫ y,F y*p237 i a (fun x=>(φ x:ℂ)) y):=by
    rw [← integral_neg]; refine z36 (z11 fun y=>?_)
    dsimp only; rw [z46]
    have hc:=Complex.ofRealCLM.integral_comp_comm (p33 i a hφ_c hφ_cs y)
    change (∫ τ in Set.Ioi (0:ℝ),((Real.exp (-τ)*∫ z,p260 τ i a z*φ (y+z):ℝ):ℂ))=_ at hc
    rw [hc,Complex.ofRealCLM_apply,hdres_rew i a y]; simp only [mul_neg,neg_neg]
 rw [hswap0]
 simp_rw [hswapd,Finset.sum_neg_distrib]
 have hsum_eq:∑ i:Fin N,∑ a:Fin 3,
   ∫ y,F y*p237 i a (fun x=>(fderiv ℝ η x (dir i a):ℂ)) y =
   ∫ y,∑ i:Fin N,∑ a:Fin 3,
    F y*p237 i a (fun x=>(fderiv ℝ η x (dir i a):ℂ)) y:=by
  rw [integral_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>hId_int i a]
  exact z18 rfl fun i _=>(integral_finsetSum _ fun a _=>hId_int i a).symm
 rw [hsum_eq,mul_neg,← z46,← integral_neg]
 have hneg_int:Integrable (fun y:Conf N =>
   -((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
    F y*p237 i a (fun x=>(fderiv ℝ η x (dir i a):ℂ)) y)) :=
  ((integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>hId_int i a).const_mul _).neg
 rw [← integral_add hneg_int hI0_int]
 refine z36 (z11 fun y=>?_)
 dsimp only [Pi.neg_apply]
 rw [hres0_rew y]; simp_rw [hdres_rew]
 have hc:-((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
   F y*-((∫ τ in Set.Ioi (0:ℝ),Real.exp (-τ) *
    ∫ z,p260 τ i a z*fderiv ℝ η (y+z) (dir i a):ℝ):ℂ)) +
   F y*((∫ τ in Set.Ioi (0:ℝ),Real.exp (-τ)*∫ z,p265 τ z*η (y+z):ℝ):ℂ) =
   F y*((((1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,
    ∫ τ in Set.Ioi (0:ℝ),Real.exp (-τ) *
     ∫ z,p260 τ i a z*fderiv ℝ η (y+z) (dir i a)) +
    ∫ τ in Set.Ioi (0:ℝ),Real.exp (-τ)*∫ z,p265 τ z*η (y+z):ℝ):ℂ):=by
  push_cast; simp_rw [mul_neg,Finset.sum_neg_distrib,← z24]; ring
 rw [hc,hpt_id y]
lemma p125 {N:ℕ} {w:Conf N→ℂ} {dw:Fin N → Fin 3 → Conf N→ℂ}
  (hw_mem:MemLp w 2) (hdw_mem:∀ i a,MemLp (dw i a) 2)
  (hdw:∀ i a,p214 w (dw i a) i a)
  (hpde:∀ η : Conf N→ℝ,ContDiff ℝ 1 η → HasCompactSupport η →
   ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,∫ x,dw i a x*(fderiv ℝ η x (dir i a):ℂ)) +
    ∫ x,w x*(η x:ℂ)=0) :
  w =ᵐ[volume] 0 ∧ ∀ i a,dw i a =ᵐ[volume] 0:=by
 obtain ⟨M,hMnn,hM⟩:=p27
 have hzero_moll {δ : ℝ} (hδ : 0 < δ):p254 δ w =ᵐ[volume] 0:=by
  let wd:Conf N→ℂ:=p254 δ w
  let dwd (i:Fin N) (a:Fin 3):Conf N→ℂ:=p254 δ (dw i a)
  have hwd_cd:ContDiff ℝ 1 wd:=p149 hδ hw_mem
  have hfderiv_wd (x:Conf N) (i:Fin N) (a:Fin 3) :
    fderiv ℝ wd x (dir i a)=dwd i a x:=by
   have hline:HasDerivAt (fun s:ℝ=>x+s • dir i a) (dir i a) (0:ℝ) :=
    (((hasDerivAt_id (0:ℝ)).smul_const (dir i a)).const_add x).congr_deriv (one_smul ℝ _)
   have hfd:HasFDerivAt wd (fderiv ℝ wd x) (x+(0:ℝ) • dir i a):=by
    simpa only [zero_smul,add_zero] using (hwd_cd.differentiable z50 x).hasFDerivAt
   have h1:HasDerivAt (fun s:ℝ=>wd (x+s • dir i a)) (fderiv ℝ wd x (dir i a)) (0:ℝ):=by
    have:=hfd.comp_hasDerivAt (0:ℝ) hline
    exact this
   exact (h1.unique (p65 hδ hw_mem x i a)).trans
    (p46 hδ hw_mem (hdw_mem i a) (hdw i a) x)
  have hwd_mem:MemLp wd 2 :=
   p9 (p119 hδ hw_mem).aestronglyMeasurable
    ((p51 hδ hw_mem.aestronglyMeasurable.aemeasurable).trans_lt (p57 hw_mem))
  have hcs_pair {G:Conf N→ℂ} (hG:MemLp G 2) {φ : Conf N→ℝ}
    (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) (z:Conf N) :
    ∫ y,‖G y‖ * |φ (y+z)| ≤
     (∫ y,‖G y‖^2)^(1 / (2:ℝ))*(∫ x,‖(φ x:ℂ)‖^2)^(1 / (2:ℝ)):=by
   have hφ_mem:=p162 hφ_c hφ_cs
   have hnn:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hG.aestronglyMeasurable.aemeasurable.enorm
    (hφ_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
     (measurePreserving_add_right volume z).quasiMeasurePreserving).aemeasurable.enorm
   simp only [Pi.mul_apply,Function.comp_apply,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,z29] at hnn
   have hsh_φ : ∫⁻ y:Conf N,‖(φ (y+z):ℂ)‖ₑ^2=∫⁻ x:Conf N,‖(φ x:ℂ)‖ₑ^2 :=
    (measurePreserving_add_right volume z).lintegral_comp_emb (measurableEmbedding_addRight z)
     (fun x:Conf N=>‖(φ x:ℂ)‖ₑ^2)
   rw [hsh_φ,p5 hG,p5 hφ_mem,
     ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _=>z49 _) (by norm_num),
     ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _=>z49 _) (by norm_num),
     ← z25 (Real.rpow_nonneg (integral_nonneg fun _=>z49 _) _)] at hnn
   have hL:∫⁻ y,‖G y‖ₑ*‖(φ (y+z):ℂ)‖ₑ=ENNReal.ofReal (∫ y,‖G y‖ * |φ (y+z)|):=by
    have hi:Integrable (fun y=>‖G y‖ * |φ (y+z)|) :=
     (hG.norm.integrable_mul (hφ_mem.norm.comp_measurePreserving (measurePreserving_add_right volume z))).congr
      (z11 fun y=>by
       dsimp only [Pi.mul_apply,Function.comp_apply]; rw [z14,Real.norm_eq_abs])
    rw [z37 hi (z11 fun _=>z65 (z48 _) (z63 _))]
    exact z47 fun y=>by
     rw [← ofReal_norm,← ofReal_norm (Complex.ofReal _),z14,Real.norm_eq_abs,
       ← z25 (z48 _)]
   rw [hL] at hnn
   exact (ENNReal.ofReal_le_ofReal_iff (z65
    (Real.rpow_nonneg (integral_nonneg fun _=>z49 _) _)
    (Real.rpow_nonneg (integral_nonneg fun _=>z49 _) _))).mp hnn
  have hswap_all {G:Conf N→ℂ} (hG:MemLp G 2) {φ : Conf N→ℝ}
    (hφ_c:Continuous φ) (hφ_cs:HasCompactSupport φ) :
    (∫ x,p254 δ G x*(φ x:ℂ)=∫ z,(p265 δ z:ℂ)*∫ y,G y*(φ (y+z):ℂ)) ∧
    Integrable (fun z:Conf N=>(p265 δ z:ℂ)*∫ y,G y*(φ (y+z):ℂ)) volume:=by
   have hφ_mem:=p162 hφ_c hφ_cs
   let C_cs:ℝ:=(∫ y,‖G y‖^2)^(1 / (2:ℝ))*(∫ x,‖(φ x:ℂ)‖^2)^(1 / (2:ℝ))
   have hint_prod:Integrable (fun p:Conf N × Conf N =>
     G p.1*((p265 δ p.2:ℂ)*(φ (p.1+p.2):ℂ))) (volume.prod volume):=by
    have hm:AEStronglyMeasurable (fun p:Conf N × Conf N =>
      p265 δ p.2*(‖G p.1‖ * |φ (p.1+p.2)|)) (volume.prod volume) :=
     ((p146 δ).comp continuous_snd).aestronglyMeasurable.mul
      (((hG.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).norm).mul
       (hφ_c.abs.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable)
    let G₀:=hG.aestronglyMeasurable.mk G
    have hm_int:AEStronglyMeasurable (fun z:Conf N =>
      ∫ y,‖p265 δ z*(‖G y‖ * |φ (y+z)|)‖) volume :=
     (((((p146 δ).comp continuous_fst).stronglyMeasurable.mul
      ((hG.aestronglyMeasurable.stronglyMeasurable_mk.norm.comp_measurable z43).mul
       (hφ_c.abs.comp (continuous_snd.add continuous_fst)).stronglyMeasurable)).norm).integral_prod_right').aestronglyMeasurable.congr
      (z11 fun z=>z36 (hG.aestronglyMeasurable.ae_eq_mk.mono fun y hy=>by
       simp only [Pi.mul_apply,Function.comp_apply,Pi.add_apply]; rw [← hy]))
    have h1:Integrable (fun p:Conf N × Conf N =>
      p265 δ p.2*(‖G p.1‖ * |φ (p.1+p.2)|)) (volume.prod volume) :=
     (integrable_prod_iff' hm).mpr ⟨z11 fun z =>
      ((hG.norm.integrable_mul (hφ_mem.norm.comp_measurePreserving (measurePreserving_add_right volume z))).const_mul (p265 δ z)).congr
       (z11 fun y=>by
        dsimp only [Pi.mul_apply,Function.comp_apply]; rw [z14,Real.norm_eq_abs]),
      ((p145 hδ).mul_const C_cs).mono' hm_int (z11 fun z=>by
       rw [z16 (integral_nonneg fun _=>z48 _)]
       simp_rw [z16 (z65 (p216 hδ z) (z65 (z48 _) (z63 _)))]
       rw [z46]
       exact z34 (hcs_pair hG hφ_c hφ_cs z) (p216 hδ z))⟩
    exact h1.mono' ((hG.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
     ((z13.comp ((p146 δ).comp continuous_snd)).aestronglyMeasurable.mul
      (z13.comp (hφ_c.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable))
     (z11 fun p=>by
      rw [norm_mul,norm_mul,z14,z14,
        z16 (p216 hδ _),Real.norm_eq_abs]; ring_nf; exact le_rfl)
   have hsm_z:AEStronglyMeasurable (fun z:Conf N=>∫ y,G y*(φ (y+z):ℂ)) volume :=
    ((hG.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable z43).mul
     (z13.comp (hφ_c.comp (continuous_snd.add continuous_fst))).stronglyMeasurable).integral_prod_right'.aestronglyMeasurable.congr
     (z11 fun z=>z36 (hG.aestronglyMeasurable.ae_eq_mk.mono fun y hy=>by
      simp only [Pi.mul_apply,Function.comp_apply,Pi.add_apply]; rw [hy]))
   refine ⟨?_,((p145 hδ).mul_const C_cs).mono'
    ((z13.comp (p146 δ)).aestronglyMeasurable.mul hsm_z)
    (z11 fun z=>by
     rw [norm_mul,z14,z16 (p216 hδ z)]
     refine z34 ?_ (p216 hδ z)
     exact (norm_integral_le_integral_norm _).trans ((z36 (z11 fun y=>by
      rw [norm_mul,z14,Real.norm_eq_abs])).trans_le (hcs_pair hG hφ_c hφ_cs z)))⟩
   rw [p41 hδ hG hφ_c hφ_cs]
   calc
    ∫ y,G y*((∫ z,p265 δ z*φ (y+z):ℝ):ℂ)
    _=∫ y,∫ z,G y*((p265 δ z:ℂ)*(φ (y+z):ℂ)) :=
     z36 (z11 fun y=>by
      dsimp only
      have hc:=Complex.ofRealCLM.integral_comp_comm (p58 hδ hφ_c hφ_cs y)
      change (∫ z,((p265 δ z*φ (y+z):ℝ):ℂ))=((∫ z,p265 δ z*φ (y+z):ℝ):ℂ) at hc
      rw [← hc,← z46]
      exact z36 (z11 fun z=>by push_cast; ring))
    _=∫ z,∫ y,G y*((p265 δ z:ℂ)*(φ (y+z):ℂ)):=integral_integral_swap hint_prod
    _=∫ z,(p265 δ z:ℂ)*∫ y,G y*(φ (y+z):ℂ) :=
     z36 (z11 fun z=>by
      dsimp only; rw [← z46]; exact z36 (z11 fun _=>by ring))
  have hpde_d (η : Conf N→ℝ) (hη : ContDiff ℝ 1 η) (hη_cs:HasCompactSupport η) :
    ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,∫ x,dwd i a x*(fderiv ℝ η x (dir i a):ℂ)) +
     ∫ x,wd x*(η x:ℂ)=0:=by
   have h0:=hswap_all hw_mem hη.continuous hη_cs
   have hd (i:Fin N) (a:Fin 3) :=
    hswap_all (hdw_mem i a) (p128 hη (dir i a)) (p6 hη_cs (dir i a))
   rw [h0.1]; simp_rw [show ∀ i a,∫ x,dwd i a x*(fderiv ℝ η x (dir i a):ℂ) =
     ∫ z,(p265 δ z:ℂ)*∫ y,dw i a y*(fderiv ℝ η (y+z) (dir i a):ℂ) from fun i a=>(hd i a).1]
   rw [show (∑ i:Fin N,∑ a:Fin 3,∫ z,(p265 δ z:ℂ)*∫ y,dw i a y*(fderiv ℝ η (y+z) (dir i a):ℂ)) =
     ∫ z,∑ i:Fin N,∑ a:Fin 3,(p265 δ z:ℂ)*∫ y,dw i a y*(fderiv ℝ η (y+z) (dir i a):ℂ) by
    rw [integral_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>(hd i a).2]
    exact z18 rfl fun i _=>(integral_finsetSum _ fun a _=>(hd i a).2).symm,
    ← z46,
    ← integral_add ((integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun a _=>(hd i a).2).const_mul _) h0.2]
   refine integral_eq_zero_of_ae (z11 fun z=>?_)
   let ηz:Conf N→ℝ:=fun y=>η (y+z)
   have hηz:ContDiff ℝ 1 ηz:=hη.comp (contDiff_id.add contDiff_const)
   have hfd (y:Conf N) (i:Fin N) (a:Fin 3) :
     fderiv ℝ ηz y (dir i a)=fderiv ℝ η (y+z) (dir i a) :=
    (p64 (hηz.differentiable z50 y) (dir i a)).unique
     ((by funext s; dsimp [ηz]; congr 1; abel :
      (fun s:ℝ=>ηz (y+s • dir i a))=fun s=>η (y+z+s • dir i a)) ▸
      p64 (hη.differentiable z50 (y+z)) (dir i a))
   have hp:=hpde ηz hηz (hη_cs.comp_homeomorph (Homeomorph.addRight z))
   simp_rw [hfd] at hp
   have hrew:((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
     (p265 δ z:ℂ)*∫ y,dw i a y*(fderiv ℝ η (y+z) (dir i a):ℂ)) +
     (p265 δ z:ℂ)*∫ y,w y*(η (y+z):ℂ) =
     (p265 δ z:ℂ)*(((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,
      ∫ y,dw i a y*(fderiv ℝ η (y+z) (dir i a):ℂ)) +
      ∫ y,w y*(η (y+z):ℂ)):=by
    simp_rw [← z24]; ring
   dsimp only; rw [hrew,hp,mul_zero]; rfl
  have hR_bd (R:ℝ) (hR:0 < R) :
    ∫ x,p236 R x^2*‖wd x‖^2 ≤
     ((3*(N:ℝ)*M^2) / (2*R^2))*∫ x,‖wd x‖^2:=by
   let χ : Conf N→ℝ:=p236 R
   have hχ_cd:ContDiff ℝ 1 χ:=p102 R
   have hχ_cs:HasCompactSupport χ:=p10 hR
   let η_re:Conf N→ℝ:=fun x=>χ x^2*(wd x).re
   let η_im:Conf N→ℝ:=fun x=>χ x^2*(wd x).im
   have hη_re_cd:ContDiff ℝ 1 η_re:=(hχ_cd.pow 2).mul (Complex.reCLM.contDiff.comp hwd_cd)
   have hη_im_cd:ContDiff ℝ 1 η_im:=(hχ_cd.pow 2).mul (Complex.imCLM.contDiff.comp hwd_cd)
   have hη_re_cs:HasCompactSupport η_re :=
    z12 hχ_cs.isCompact fun x hx=>by
     by_contra hn; exact hx (by simp [η_re,z38 hn])
   have hη_im_cs:HasCompactSupport η_im :=
    z12 hχ_cs.isCompact fun x hx=>by
     by_contra hn; exact hx (by simp [η_im,z38 hn])
   have hfd_re (x:Conf N) (i:Fin N) (a:Fin 3) :
     fderiv ℝ η_re x (dir i a) =
      2*χ x*fderiv ℝ χ x (dir i a)*(wd x).re+χ x^2*(dwd i a x).re:=by
    have hline:HasDerivAt (fun s:ℝ=>x+s • dir i a) (dir i a) (0:ℝ) :=
     (((hasDerivAt_id (0:ℝ)).smul_const (dir i a)).const_add x).congr_deriv (one_smul ℝ _)
    have hwd_l:HasDerivAt (fun s:ℝ=>wd (x+s • dir i a)) (dwd i a x) (0:ℝ):=by
     have:=(p65 hδ hw_mem x i a)
     rwa [p46 hδ hw_mem (hdw_mem i a) (hdw i a) x] at this
    have hre_l:HasDerivAt (fun s:ℝ=>(wd (x+s • dir i a)).re) (dwd i a x).re (0:ℝ) :=
     Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hwd_l
    have hχ_l:HasDerivAt (fun s:ℝ=>χ (x+s • dir i a)) (fderiv ℝ χ x (dir i a)) (0:ℝ) :=
     p64 (hχ_cd.differentiable z50 x) (dir i a)
    exact (p64 (hη_re_cd.differentiable z50 x) (dir i a)).unique
     (((hχ_l.pow 2).mul hre_l).congr_deriv (by
      simp only [Pi.pow_apply,zero_smul,add_zero,z58,show (2 - 1:ℕ)=1 from rfl,pow_one]))
   have hfd_im (x:Conf N) (i:Fin N) (a:Fin 3) :
     fderiv ℝ η_im x (dir i a) =
      2*χ x*fderiv ℝ χ x (dir i a)*(wd x).im+χ x^2*(dwd i a x).im:=by
    have hwd_l:HasDerivAt (fun s:ℝ=>wd (x+s • dir i a)) (dwd i a x) (0:ℝ):=by
     have:=(p65 hδ hw_mem x i a)
     rwa [p46 hδ hw_mem (hdw_mem i a) (hdw i a) x] at this
    have him_l:HasDerivAt (fun s:ℝ=>(wd (x+s • dir i a)).im) (dwd i a x).im (0:ℝ) :=
     Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hwd_l
    have hχ_l:HasDerivAt (fun s:ℝ=>χ (x+s • dir i a)) (fderiv ℝ χ x (dir i a)) (0:ℝ) :=
     p64 (hχ_cd.differentiable z50 x) (dir i a)
    exact (p64 (hη_im_cd.differentiable z50 x) (dir i a)).unique
     (((hχ_l.pow 2).mul him_l).congr_deriv (by
      simp only [Pi.pow_apply,zero_smul,add_zero,z58,show (2 - 1:ℕ)=1 from rfl,pow_one]))
   have hcs_r (f:Conf N→ℝ) (hf:Continuous f):Integrable (fun x=>χ x^2*f x) :=
    ((hχ_cd.continuous.pow 2).mul hf).integrable_of_hasCompactSupport
     (z12 hχ_cs.isCompact fun x hx=>by
      by_contra hn; exact hx (by simp [z38 hn]))
   have hreal_part (L:ℂ →L[ℝ] ℝ) (η : Conf N→ℝ) (hη_cd:ContDiff ℝ 1 η) (hη_cs:HasCompactSupport η)
     (heq:((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,∫ x,dwd i a x*(fderiv ℝ η x (dir i a):ℂ)) +
      ∫ x,wd x*(η x:ℂ)=0) :
     ((1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,∫ x,L (dwd i a x)*fderiv ℝ η x (dir i a)) +
      ∫ x,L (wd x)*η x=0:=by
    have hL:=congrArg L heq; rw [map_zero,map_add] at hL
    have h1:L (∫ x,wd x*(η x:ℂ))=∫ x,L (wd x)*η x:=by
     have hi:Integrable (fun x=>wd x*(η x:ℂ)) :=
      (hwd_cd.continuous.mul (z13.comp hη_cd.continuous)).integrable_of_hasCompactSupport
       (z12 hη_cs.isCompact fun x hx=>by
        by_contra hn; exact hx (by simp [z38 hn]))
     rw [← L.integral_comp_comm hi]
     exact z36 (z11 fun x=>by
      dsimp only
      rw [mul_comm,show (η x:ℂ)*wd x=(η x) • wd x from (Complex.real_smul ..).symm,
        map_smul,smul_eq_mul,mul_comm])
    have h2:L ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,∫ x,dwd i a x*(fderiv ℝ η x (dir i a):ℂ)) =
      (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,∫ x,L (dwd i a x)*fderiv ℝ η x (dir i a):=by
     rw [show (1 / 2:ℂ)*(∑ i,∑ a,_)=(1 / 2:ℝ) • (∑ i,∑ a,_) by
        rw [Complex.real_smul]; push_cast; rfl,
       map_smul,smul_eq_mul,map_sum]
     congr 1; refine z18 rfl fun i _=>by
      rw [map_sum]; refine z18 rfl fun a _=>?_
      have hi:Integrable (fun x=>dwd i a x*(fderiv ℝ η x (dir i a):ℂ)) :=
       ((p119 hδ (hdw_mem i a)).mul
        (z13.comp (p128 hη_cd (dir i a)))).integrable_of_hasCompactSupport
        (z12 (hη_cs.fderiv ℝ).isCompact fun x hx=>by
         by_contra hn; exact hx (by simp [z38 hn]))
      rw [← L.integral_comp_comm hi]
      exact z36 (z11 fun x=>by
       dsimp only
       rw [mul_comm,show (fderiv ℝ η x (dir i a):ℂ)*dwd i a x =
        (fderiv ℝ η x (dir i a)) • dwd i a x from (Complex.real_smul ..).symm,
        map_smul,smul_eq_mul,mul_comm])
    rw [h1,h2] at hL; exact hL
   have hre_eq:=hreal_part Complex.reCLM η_re hη_re_cd hη_re_cs (hpde_d η_re hη_re_cd hη_re_cs)
   have him_eq:=hreal_part Complex.imCLM η_im hη_im_cd hη_im_cs (hpde_d η_im hη_im_cd hη_im_cs)
   have hnsq (z:ℂ):‖z‖^2=z.re^2+z.im^2:=by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
   have h0:(∫ x,(wd x).re*η_re x)+∫ x,(wd x).im*η_im x=∫ x,χ x^2*‖wd x‖^2:=by
    rw [show (fun x=>(wd x).re*η_re x)=fun x=>χ x^2*(wd x).re^2 by funext x; dsimp [η_re]; ring,
      show (fun x=>(wd x).im*η_im x)=fun x=>χ x^2*(wd x).im^2 by funext x; dsimp [η_im]; ring,
      ← integral_add (hcs_r (fun x=>(wd x).re^2) ((Complex.reCLM.continuous.comp hwd_cd.continuous).pow 2))
       (hcs_r (fun x=>(wd x).im^2) ((Complex.imCLM.continuous.comp hwd_cd.continuous).pow 2))]
    exact z36 (z11 fun x=>by dsimp only; rw [← mul_add,hnsq])
   have hterm_add (i:Fin N) (a:Fin 3) :
     (∫ x,(dwd i a x).re*fderiv ℝ η_re x (dir i a)) +
      (∫ x,(dwd i a x).im*fderiv ℝ η_im x (dir i a)) =
     ∫ x,(χ x^2*‖dwd i a x‖^2 +
      2*χ x*fderiv ℝ χ x (dir i a)*((wd x).re*(dwd i a x).re+(wd x).im*(dwd i a x).im)):=by
    have hcd_d:=p119 hδ (hdw_mem i a)
    have hi_re:Integrable (fun x=>(dwd i a x).re*fderiv ℝ η_re x (dir i a)) :=
     ((Complex.reCLM.continuous.comp hcd_d).mul (p128 hη_re_cd (dir i a))).integrable_of_hasCompactSupport
      (z12 (hη_re_cs.fderiv ℝ).isCompact fun x hx=>by
       by_contra hn; exact hx (by simp [z38 hn]))
    have hi_im:Integrable (fun x=>(dwd i a x).im*fderiv ℝ η_im x (dir i a)) :=
     ((Complex.imCLM.continuous.comp hcd_d).mul (p128 hη_im_cd (dir i a))).integrable_of_hasCompactSupport
      (z12 (hη_im_cs.fderiv ℝ).isCompact fun x hx=>by
       by_contra hn; exact hx (by simp [z38 hn]))
    rw [← integral_add hi_re hi_im]
    exact z36 (z11 fun x=>by dsimp only; rw [hfd_re,hfd_im,hnsq]; ring)
   have hsum_add:(∑ i:Fin N,∑ a:Fin 3,∫ x,(dwd i a x).re*fderiv ℝ η_re x (dir i a)) +
     (∑ i:Fin N,∑ a:Fin 3,∫ x,(dwd i a x).im*fderiv ℝ η_im x (dir i a)) =
     ∑ i:Fin N,∑ a:Fin 3,∫ x,(χ x^2*‖dwd i a x‖^2 +
      2*χ x*fderiv ℝ χ x (dir i a)*((wd x).re*(dwd i a x).re+(wd x).im*(dwd i a x).im)):=by
    rw [← Finset.sum_add_distrib]
    exact z18 rfl fun i _=>by
     rw [← Finset.sum_add_distrib]; exact z18 rfl fun a _=>hterm_add i a
   have hterm_ge (i:Fin N) (a:Fin 3) :
     -(∫ x,fderiv ℝ χ x (dir i a)^2*‖wd x‖^2) ≤
     ∫ x,(χ x^2*‖dwd i a x‖^2 +
      2*χ x*fderiv ℝ χ x (dir i a)*((wd x).re*(dwd i a x).re+(wd x).im*(dwd i a x).im)):=by
    rw [← integral_neg]
    have hcd_d:=p119 hδ (hdw_mem i a)
    refine integral_mono
     ((((p128 hχ_cd (dir i a)).pow 2).mul (hwd_cd.continuous.norm.pow 2)).neg.integrable_of_hasCompactSupport
      (z12 (hχ_cs.fderiv ℝ).isCompact fun x hx=>by
       by_contra hn; exact hx (by simp [z38 hn])))
     ((hcs_r (fun x=>‖dwd i a x‖^2) (hcd_d.norm.pow 2)).add
      (((hχ_cd.continuous.mul (p128 hχ_cd (dir i a))).mul
       (((Complex.reCLM.continuous.comp hwd_cd.continuous).mul (Complex.reCLM.continuous.comp hcd_d)).add
        ((Complex.imCLM.continuous.comp hwd_cd.continuous).mul (Complex.imCLM.continuous.comp hcd_d)))).const_mul 2
       |>.integrable_of_hasCompactSupport
       (z12 hχ_cs.isCompact fun x hx=>by
        by_contra hn; exact hx (by simp [z38 hn]))
       |>.congr (z11 fun _=>by
        simp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply]
        dsimp only [wd,dwd]; ring))) fun x=>?_
    have hcs_re:|(wd x).re*(dwd i a x).re+(wd x).im*(dwd i a x).im| ≤ ‖wd x‖*‖dwd i a x‖ :=
     abs_le_of_sq_le_sq (by
      rw [mul_pow,hnsq (wd x),hnsq (dwd i a x)]
      nlinarith [z49 ((wd x).re*(dwd i a x).im - (wd x).im*(dwd i a x).re)]) (by positivity)
    have hχnn:0 ≤ χ x:=p134 R x
    have habs:|2*χ x*fderiv ℝ χ x (dir i a)*((wd x).re*(dwd i a x).re+(wd x).im*(dwd i a x).im)| ≤
      2*χ x * |fderiv ℝ χ x (dir i a)| * (‖wd x‖*‖dwd i a x‖):=by
     rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2),z62 hχnn]
     exact z34 hcs_re (by positivity)
    nlinarith [z49 (χ x*‖dwd i a x‖ - |fderiv ℝ χ x (dir i a)| * ‖wd x‖),
     (abs_le.mp habs).1,sq_abs (fderiv ℝ χ x (dir i a))]
   have hgrad_bd (i:Fin N) (a:Fin 3) :
     ∫ x,fderiv ℝ χ x (dir i a)^2*‖wd x‖^2 ≤ (M^2 / R^2)*∫ x,‖wd x‖^2:=by
    rw [← z46]
    refine integral_mono
     ((((p128 hχ_cd (dir i a)).pow 2).mul (hwd_cd.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (z12 (hχ_cs.fderiv ℝ).isCompact fun x hx=>by
       by_contra hn; exact hx (by simp [z38 hn])))
     (((memLp_two_iff_integrable_sq_norm hwd_mem.aestronglyMeasurable).mp hwd_mem).const_mul _) fun x=>by
      have hdx:|fderiv ℝ χ x (dir i a)| ≤ M / R:=by
       rw [show χ=p236 R from rfl,p75,abs_mul,
         z62 (Finset.prod_nonneg fun _ _=>p166 R _)]
       exact (mul_le_mul (hM R hR (x i) a)
        (Finset.prod_le_one (fun _ _=>p166 R _) (fun _ _=>p167 R _))
        (Finset.prod_nonneg fun _ _=>p166 R _) (by positivity)).trans_eq (mul_one _)
      exact z35
       (by simpa [sq_abs,div_pow] using pow_le_pow_left₀ (z63 _) hdx 2) (z49 _)
   have hsum_bd:∑ i:Fin N,∑ a:Fin 3,∫ x,fderiv ℝ χ x (dir i a)^2*‖wd x‖^2 ≤
     (3*(N:ℝ)*M^2 / R^2)*∫ x,‖wd x‖^2 :=
    (z19 fun i _=>z19 fun a _=>hgrad_bd i a).trans_eq (by simp; ring)
   have hsum_ge:-(∑ i:Fin N,∑ a:Fin 3,∫ x,fderiv ℝ χ x (dir i a)^2*‖wd x‖^2) ≤
     ∑ i:Fin N,∑ a:Fin 3,∫ x,(χ x^2*‖dwd i a x‖^2 +
      2*χ x*fderiv ℝ χ x (dir i a)*((wd x).re*(dwd i a x).re+(wd x).im*(dwd i a x).im)):=by
    rw [← Finset.sum_neg_distrib]
    exact z19 fun i _=>by
     rw [← Finset.sum_neg_distrib]; exact z19 fun a _=>hterm_ge i a
   change ((1 / 2:ℝ)*∑ i,∑ a,∫ x,(dwd i a x).re*fderiv ℝ η_re x (dir i a))+∫ x,(wd x).re*η_re x=0 at hre_eq
   change ((1 / 2:ℝ)*∑ i,∑ a,∫ x,(dwd i a x).im*fderiv ℝ η_im x (dir i a))+∫ x,(wd x).im*η_im x=0 at him_eq
   calc
    ∫ x,p236 R x^2*‖wd x‖^2
    _=(∫ x,(wd x).re*η_re x)+∫ x,(wd x).im*η_im x:=h0.symm
    _=-((1 / 2:ℝ)*((∑ i:Fin N,∑ a:Fin 3,∫ x,(dwd i a x).re*fderiv ℝ η_re x (dir i a)) +
       (∑ i:Fin N,∑ a:Fin 3,∫ x,(dwd i a x).im*fderiv ℝ η_im x (dir i a)))):=by
      linear_combination hre_eq+him_eq
    _=-((1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,∫ x,(χ x^2*‖dwd i a x‖^2 +
       2*χ x*fderiv ℝ χ x (dir i a)*((wd x).re*(dwd i a x).re+(wd x).im*(dwd i a x).im))):=by
      rw [hsum_add]
    _ ≤ (1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,∫ x,fderiv ℝ χ x (dir i a)^2*‖wd x‖^2:=by linarith
    _ ≤ (1 / 2:ℝ)*((3*(N:ℝ)*M^2 / R^2)*∫ x,‖wd x‖^2) :=
      z34 hsum_bd (by norm_num)
    _=((3*(N:ℝ)*M^2) / (2*R^2))*∫ x,‖wd x‖^2:=by ring
  have hfatou:∫⁻ x:Conf N,‖wd x‖ₑ^2 ≤ 0:=by
   have hlim_zero:Tendsto (fun k:ℕ =>
     ENNReal.ofReal (((3*(N:ℝ)*M^2) / (2*((k:ℝ)+1)^2))*∫ x,‖wd x‖^2)) atTop (𝓝 0):=by
    have h0:Tendsto (fun k:ℕ=>((3*(N:ℝ)*M^2) / (2*((k:ℝ)+1)^2))*∫ x,‖wd x‖^2)
      atTop (𝓝 0):=by
     have h1:=((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2).const_mul
      (((3*(N:ℝ)*M^2) / 2)*∫ x,‖wd x‖^2)
     rw [zero_pow two_ne_zero,mul_zero] at h1
     exact h1.congr fun k=>by field_simp
    have hc:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    rw [ENNReal.ofReal_zero] at hc
    exact hc
   have hle_k (k:ℕ):∫⁻ x:Conf N,ENNReal.ofReal (p236 ((k:ℝ)+1) x^2*‖wd x‖^2) ≤
     ENNReal.ofReal (((3*(N:ℝ)*M^2) / (2*((k:ℝ)+1)^2))*∫ x,‖wd x‖^2):=by
    have hkpos:(0:ℝ) < (k:ℝ)+1:=by positivity
    have hi:Integrable (fun x:Conf N=>p236 ((k:ℝ)+1) x^2*‖wd x‖^2) :=
     (((p102 ((k:ℝ)+1)).continuous.pow 2).mul
      (hwd_cd.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (z12 (p10 hkpos).isCompact fun x hx=>by
       by_contra hn; exact hx (by simp [z38 hn]))
    rw [← z37 hi (z11 fun _=>by positivity)]
    exact z28 (hR_bd ((k:ℝ)+1) hkpos)
   calc
    ∫⁻ x:Conf N,‖wd x‖ₑ^2
    _=∫⁻ x:Conf N,Filter.liminf (fun k:ℕ =>
       ENNReal.ofReal (p236 ((k:ℝ)+1) x^2*‖wd x‖^2)) atTop :=
     z47 fun x=>(show Tendsto (fun k:ℕ =>
       ENNReal.ofReal (p236 ((k:ℝ)+1) x^2*‖wd x‖^2)) atTop (𝓝 (‖wd x‖ₑ^2)) by
      rw [show ‖wd x‖ₑ^2=ENNReal.ofReal (‖wd x‖^2) by rw [← ofReal_norm,z32 (z48 _)]]
      have hr:Tendsto (fun k:ℕ=>p236 ((k:ℝ)+1) x^2*‖wd x‖^2) atTop (𝓝 (‖wd x‖^2)):=by
       simpa using ((p66 x).pow 2).mul_const (‖wd x‖^2)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr).liminf_eq.symm
    _ ≤ Filter.liminf (fun k:ℕ =>
       ∫⁻ x:Conf N,ENNReal.ofReal (p236 ((k:ℝ)+1) x^2*‖wd x‖^2)) atTop :=
     lintegral_liminf_le fun k =>
      (((p102 ((k:ℝ)+1)).continuous.pow 2).mul
       (hwd_cd.continuous.norm.pow 2)).measurable.ennreal_ofReal
    _ ≤ Filter.liminf (fun k:ℕ =>
       ENNReal.ofReal (((3*(N:ℝ)*M^2) / (2*((k:ℝ)+1)^2))*∫ x,‖wd x‖^2)) atTop :=
     Filter.liminf_le_liminf (z11 hle_k)
    _=0:=hlim_zero.liminf_eq
  filter_upwards [(lintegral_eq_zero_iff' (hwd_cd.continuous.measurable.enorm.pow_const 2).aemeasurable).mp
   (le_antisymm hfatou z64)] with x hx
  exact enorm_eq_zero.mp (by simpa using hx)
 have hw_zero_l:∫⁻ x:Conf N,‖w x‖ₑ^2=0:=by
  have hlim:=p118 hw_mem
  have heq (k:ℕ):∫⁻ x:Conf N,‖p254 (1 / ((k:ℝ)+1)) w x - w x‖ₑ^2 =
    ∫⁻ x:Conf N,‖w x‖ₑ^2 :=
   lintegral_congr_ae ((hzero_moll (by positivity:(0:ℝ) < 1 / ((k:ℝ)+1))).mono fun x hx=>by
    dsimp only [Pi.zero_apply] at hx ⊢; rw [hx,zero_sub,enorm_neg])
  simp_rw [heq] at hlim
  exact tendsto_nhds_unique z44 hlim
 have hw_zero:w =ᵐ[volume] 0:=by
  filter_upwards [(lintegral_eq_zero_iff' (hw_mem.aestronglyMeasurable.aemeasurable.enorm.pow_const 2)).mp hw_zero_l] with x hx
  exact enorm_eq_zero.mp (by simpa using hx)
 refine ⟨hw_zero,fun i a=>?_⟩
 have hwd0:p214 (0:Conf N→ℂ) (dw i a) i a:=fun η hη hη_cs=>by
  have h:=hdw i a η hη hη_cs
  have hl:∫ x,w x*(fderiv ℝ η x (dir i a):ℂ)=0 :=
   (z36 (hw_zero.mono fun x hx=>by
    change w x=0 at hx; rw [hx,zero_mul])).trans (by simp)
  rw [hl] at h; simpa using h
 exact p97 hwd0 (fun _ _ _=>by simp) (hdw_mem i a) MemLp.zero
lemma p198 {x:ℝ} (hx:0 < x):Real.exp (-x) ≤ 1 / x:=by
 rw [Real.exp_neg,one_div]
 exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])
lemma p77 {x:ℝ} (hx:0 < x):Real.exp (-x) ≤ 2 / x^2:=by
 have h:=Real.sum_le_exp_of_nonneg hx.le 3
 simp [Finset.sum_range_succ,Nat.factorial] at h
 rw [Real.exp_neg]
 calc
  (Real.exp x)⁻¹ ≤ (x^2 / 2)⁻¹:=inv_anti₀ (by positivity) (by linarith)
  _=2 / x^2:=by field_simp
lemma p22 {R:ℝ} (hR:0 < R) :
  ∫⁻ τ in Set.Ioo (0:ℝ) R,ENNReal.ofReal (τ^(-(1 / 2:ℝ)))=ENNReal.ofReal (2*Real.sqrt R):=by
 have hlim (k:ℕ):∫⁻ τ in Set.Ioc (1 / ((k:ℝ)+1)*R) R,ENNReal.ofReal (τ^(-(1 / 2:ℝ))) =
   ENNReal.ofReal (2*Real.sqrt R - 2*Real.sqrt (1 / ((k:ℝ)+1)*R)):=by
  let a:ℝ:=1 / ((k:ℝ)+1)*R
  have ha_pos:0 < a:=by positivity
  have ha_le:a ≤ R:=by
   have : 1 / ((k:ℝ)+1) ≤ 1:=div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by positivity)
   exact mul_le_of_le_one_left hR.le this
  have hc:ContinuousOn (fun τ : ℝ=>τ^(-(1 / 2:ℝ))) (Set.Icc a R) :=
   fun τ hτ=>(Real.continuousAt_rpow_const τ _ (Or.inl (ha_pos.trans_le hτ.1).ne')).continuousWithinAt
  have hi:IntegrableOn (fun τ : ℝ=>τ^(-(1 / 2:ℝ))) (Set.Ioc a R) volume :=
   (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← z37 hi
   (by
     filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
     exact (z51 (ha_pos.trans hτ.1) _).le)]
  congr 1
  rw [← intervalIntegral.integral_of_le ha_le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
     (f:=fun τ : ℝ=>2*τ^(1 / 2:ℝ)) (f':=fun τ : ℝ=>τ^(-(1 / 2:ℝ)))
     (fun τ hτ=>by
      have hp:0 < τ:=ha_pos.trans_le (by
       rcases (Set.mem_uIcc.mp hτ) with h | h
       · exact h.1
       · exact ha_le.trans h.1)
      exact ((Real.hasDerivAt_rpow_const (Or.inl hp.ne')).const_mul 2).congr_deriv (by norm_num; ring))
     (hc.intervalIntegrable_of_Icc ha_le)]
  simp_rw [← Real.sqrt_eq_rpow]; rfl
 have hconv:Tendsto (fun k:ℕ=>∫⁻ τ in Set.Ioc (1 / ((k:ℝ)+1)*R) R,ENNReal.ofReal (τ^(-(1 / 2:ℝ))))
   atTop (𝓝 (∫⁻ τ in Set.Ioo (0:ℝ) R,ENNReal.ofReal (τ^(-(1 / 2:ℝ))))):=by
  have hIoo_eq:(∫⁻ τ in Set.Ioo (0:ℝ) R,ENNReal.ofReal (τ^(-(1 / 2:ℝ)))) =
    ∫⁻ τ in Set.Ioo (0:ℝ) R,⨆ k:ℕ,(Set.Ioc (1 / ((k:ℝ)+1)*R) R).indicator
     (fun τ=>ENNReal.ofReal (τ^(-(1 / 2:ℝ)))) τ:=by
   refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ=>?_
   refine le_antisymm ?_ (iSup_le fun k=>Set.indicator_le_self _ _ τ)
   obtain ⟨k,hk⟩:=((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const R).eventually
    (gt_mem_nhds (by simpa using hτ.1)) |>.exists
   have hmem:τ∈Set.Ioc (1 / ((k:ℝ)+1)*R) R:=⟨hk,hτ.2.le⟩
   exact (Set.indicator_of_mem hmem (fun τ : ℝ=>ENNReal.ofReal (τ^(-(1 / 2:ℝ))))).symm.le.trans
    (le_iSup (fun j:ℕ=>(Set.Ioc (1 / ((j:ℝ)+1)*R) R).indicator
     (fun τ : ℝ=>ENNReal.ofReal (τ^(-(1 / 2:ℝ)))) τ) k)
  rw [hIoo_eq]
  have hsup:=lintegral_iSup
   (μ:=volume.restrict (Set.Ioo (0:ℝ) R))
   (f:=fun (k:ℕ) (τ : ℝ)=>(Set.Ioc (1 / ((k:ℝ)+1)*R) R).indicator
    (fun x=>ENNReal.ofReal (x^(-(1 / 2:ℝ)))) τ)
   (fun k=>((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioc)
   (fun k₁ k₂ hk τ=>Set.indicator_le_indicator_of_subset (fun x hx=>by
    refine ⟨?_,hx.2⟩
    have hle:1 / ((k₂ : ℝ)+1) ≤ 1 / ((k₁ : ℝ)+1) :=
     one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact (z35 hle hR.le).trans_lt hx.1) (fun _=>z64) τ)
  rw [hsup]
  have heq (k:ℕ):∫⁻ τ in Set.Ioc (1 / ((k:ℝ)+1)*R) R,ENNReal.ofReal (τ^(-(1 / 2:ℝ))) =
    ∫⁻ τ in Set.Ioo (0:ℝ) R,(Set.Ioc (1 / ((k:ℝ)+1)*R) R).indicator
     (fun τ=>ENNReal.ofReal (τ^(-(1 / 2:ℝ)))) τ:=by
   have ha_pos:0 < 1 / ((k:ℝ)+1)*R:=by positivity
   rw [setLIntegral_indicator measurableSet_Ioc,
     show Set.Ioc (1 / ((k:ℝ)+1)*R) R ∩ Set.Ioo 0 R=Set.Ioo (1 / ((k:ℝ)+1)*R) R by
      ext τ; simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioo]
      exact ⟨fun ⟨⟨h1,_⟩,_,h2⟩=>⟨h1,h2⟩,fun ⟨h1,h2⟩=>⟨⟨h1,h2.le⟩,ha_pos.trans h1,h2⟩⟩,
     ← restrict_Ioo_eq_restrict_Ioc]
  simp_rw [heq]
  refine tendsto_atTop_iSup fun k₁ k₂ hk=>setLIntegral_mono' measurableSet_Ioo fun τ _ =>
   Set.indicator_le_indicator_of_subset (fun x hx=>by
    refine ⟨?_,hx.2⟩
    have hle:1 / ((k₂ : ℝ)+1) ≤ 1 / ((k₁ : ℝ)+1) :=
     one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact (z35 hle hR.le).trans_lt hx.1) (fun _=>z64) τ
 have hrhs_lim:Tendsto (fun k:ℕ=>ENNReal.ofReal (2*Real.sqrt R - 2*Real.sqrt (1 / ((k:ℝ)+1)*R)))
   atTop (𝓝 (ENNReal.ofReal (2*Real.sqrt R))):=by
  refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
  simpa using z44.sub
   ((Real.continuous_sqrt.continuousAt.tendsto.comp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const R)).const_mul 2)
 rw [show (fun k:ℕ=>∫⁻ τ in Set.Ioc (1 / ((k:ℝ)+1)*R) R,ENNReal.ofReal (τ^(-(1 / 2:ℝ))))=_
  from funext hlim] at hconv
 exact tendsto_nhds_unique hconv hrhs_lim
lemma p71 {α R:ℝ} (hα : 1 < α) (hR:0 < R) :
  ∫⁻ τ in Set.Ici R,ENNReal.ofReal (τ^(-α))=ENNReal.ofReal (R^(1 - α) / (α - 1)):=by
 have hpos:0 < α - 1:=by linarith
 have hi:IntegrableOn (fun τ : ℝ=>τ^(-α)) (Set.Ioi R) volume :=
  integrableOn_Ioi_rpow_of_lt (by linarith) hR
 have hval:∫ τ in Set.Ioi R,τ^(-α)=R^(1 - α) / (α - 1):=by
  have h:=integral_Ioi_of_hasDerivAt_of_tendsto (a:=R) (m:=0)
   (f:=fun τ : ℝ=>-(τ^(1 - α) / (α - 1))) (f':=fun τ : ℝ=>τ^(-α))
   (((Real.hasDerivAt_rpow_const (Or.inl hR.ne')).div_const _).neg.continuousAt.continuousWithinAt)
   (fun τ hτ=>((Real.hasDerivAt_rpow_const (Or.inl (hR.trans hτ).ne')).div_const _).neg.congr_deriv (by
    rw [show (1 - α) - 1=-α by ring]; field_simp [hpos.ne']; ring))
   hi
   (by simpa [show -(α - 1)=1 - α by ring] using ((tendsto_rpow_neg_atTop hpos).div_const (α - 1)).neg)
  linarith
 rw [← restrict_Ioi_eq_restrict_Ici (μ:=volume) (a:=R),
   ← z37 hi
    (by
      filter_upwards [ae_restrict_mem z45] with τ hτ
      exact (z51 (hR.trans hτ) _).le),hval]
lemma p23 {r:ℝ} (hr:0 < r) :
  ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (τ^(-(3 / 2:ℝ))*Real.exp (-(r^2 / (4*τ)))) ≤
   ENNReal.ofReal (10*r⁻¹):=by
 have hsp:Set.Ioi (0:ℝ)=Set.Ioo 0 (r^2) ∪ Set.Ici (r^2):=by
  ext τ; simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioo,Set.mem_Ici]
  exact ⟨fun h=>(lt_or_ge τ (r^2)).imp (fun hlt=>⟨h,hlt⟩) id,
   fun h=>h.elim (·.1) (lt_of_lt_of_le (by positivity))⟩
 rw [hsp,lintegral_union measurableSet_Ici (Set.disjoint_left.mpr fun _ h1 h2=>not_le_of_gt h1.2 h2)]
 have h1:∫⁻ τ in Set.Ioo 0 (r^2),ENNReal.ofReal (τ^(-(3 / 2:ℝ))*Real.exp (-(r^2 / (4*τ)))) ≤
   ENNReal.ofReal (8*r⁻¹):=by
  calc
   _ ≤ ∫⁻ τ in Set.Ioo 0 (r^2),ENNReal.ofReal (4 / r^2)*ENNReal.ofReal (τ^(-(1 / 2:ℝ))) :=
     setLIntegral_mono' measurableSet_Ioo fun τ hτ=>by
      rw [← z25 (by positivity)]
      refine z28 ?_
      have hτp:0 < τ:=hτ.1
      have he:=p198 (by positivity:0 < r^2 / (4*τ))
      rw [show 1 / (r^2 / (4*τ))=4*τ / r^2 by field_simp] at he
      calc
       _ ≤ τ^(-(3 / 2:ℝ))*(4*τ / r^2):=z34 he (z51 hτ.1 _).le
       _=4 / r^2*(τ^(-(3 / 2:ℝ))*τ^(1:ℝ)):=by rw [Real.rpow_one]; ring
       _=4 / r^2*τ^(-(1 / 2:ℝ)):=by rw [← z56 hτ.1]; norm_num
   _=ENNReal.ofReal (4 / r^2)*∫⁻ τ in Set.Ioo 0 (r^2),ENNReal.ofReal (τ^(-(1 / 2:ℝ))) :=
     z41 _ _ z26
   _=ENNReal.ofReal (8*r⁻¹):=by
     rw [p22 (by positivity),← z25 (by positivity),
       Real.sqrt_sq hr.le]; congr 1; field_simp; ring
 have h2:∫⁻ τ in Set.Ici (r^2),ENNReal.ofReal (τ^(-(3 / 2:ℝ))*Real.exp (-(r^2 / (4*τ)))) ≤
   ENNReal.ofReal (2*r⁻¹):=by
  calc
   _ ≤ ∫⁻ τ in Set.Ici (r^2),ENNReal.ofReal (τ^(-(3 / 2:ℝ))) :=
     setLIntegral_mono' measurableSet_Ici fun τ hτ =>
      z28 ((z34 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
       (by have : 0 < τ:=(by positivity:0 < r^2).trans_le hτ; positivity)))
       (z51 ((by positivity:0 < r^2).trans_le hτ) _).le).trans_eq (mul_one _))
   _=ENNReal.ofReal ((r^2)^(1 - (3 / 2:ℝ)) / (3 / 2 - 1)) :=
     p71 (by norm_num) (by positivity)
   _=ENNReal.ofReal (2*r⁻¹):=by
     congr 1; rw [show (r^2:ℝ)^(1 - (3 / 2:ℝ))=r⁻¹ by
      rw [← Real.rpow_natCast r 2,← z53 hr.le]; norm_num; exact Real.rpow_neg_one r]
     norm_num; ring
 exact (add_le_add h1 h2).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
lemma p34 {r:ℝ} (hr:0 < r) :
  ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (τ^(-(2:ℝ))*Real.exp (-(r^2 / (4*τ)))) ≤
   ENNReal.ofReal (33*r^(-(2:ℝ))):=by
 have hsp:Set.Ioi (0:ℝ)=Set.Ioo 0 (r^2) ∪ Set.Ici (r^2):=by
  ext τ; simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioo,Set.mem_Ici]
  exact ⟨fun h=>(lt_or_ge τ (r^2)).imp (fun hlt=>⟨h,hlt⟩) id,
   fun h=>h.elim (·.1) (lt_of_lt_of_le (by positivity))⟩
 rw [hsp,lintegral_union measurableSet_Ici (Set.disjoint_left.mpr fun _ h1 h2=>not_le_of_gt h1.2 h2)]
 have h1:∫⁻ τ in Set.Ioo 0 (r^2),ENNReal.ofReal (τ^(-(2:ℝ))*Real.exp (-(r^2 / (4*τ)))) ≤
   ENNReal.ofReal (32*r^(-(2:ℝ))):=by
  calc
   _ ≤ ∫⁻ _τ in Set.Ioo 0 (r^2),ENNReal.ofReal (32 / r^4) :=
     setLIntegral_mono' measurableSet_Ioo fun τ hτ=>z28 (by
      have hτp:0 < τ:=hτ.1
      have he:=p77 (by positivity:0 < r^2 / (4*τ))
      rw [show 2 / (r^2 / (4*τ))^2=32*τ^2 / r^4 by field_simp; ring] at he
      calc
       _ ≤ τ^(-(2:ℝ))*(32*τ^2 / r^4):=z34 he (z51 hτ.1 _).le
       _=32 / r^4:=by
        rw [show τ^(-(2:ℝ))=(τ^2)⁻¹ by rw [z54 hτ.1.le]; norm_cast]
        field_simp [hτ.1.ne'])
   _=ENNReal.ofReal (32 / r^4)*volume (Set.Ioo (0:ℝ) (r^2)):=setLIntegral_const _ _
   _=ENNReal.ofReal (32*r^(-(2:ℝ))):=by
     rw [Real.volume_Ioo,sub_zero,← z25 (by positivity)]
     congr 1; rw [show r^(-(2:ℝ))=(r^2)⁻¹ by rw [z54 hr.le]; norm_cast]; field_simp
 have h2:∫⁻ τ in Set.Ici (r^2),ENNReal.ofReal (τ^(-(2:ℝ))*Real.exp (-(r^2 / (4*τ)))) ≤
   ENNReal.ofReal (r^(-(2:ℝ))):=by
  calc
   _ ≤ ∫⁻ τ in Set.Ici (r^2),ENNReal.ofReal (τ^(-(2:ℝ))) :=
     setLIntegral_mono' measurableSet_Ici fun τ hτ =>
      z28 ((z34 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
       (by have : 0 < τ:=(by positivity:0 < r^2).trans_le hτ; positivity)))
       (z51 ((by positivity:0 < r^2).trans_le hτ) _).le).trans_eq (mul_one _))
   _=ENNReal.ofReal ((r^2)^(1 - (2:ℝ)) / (2 - 1)) :=
     p71 (by norm_num) (by positivity)
   _=ENNReal.ofReal (r^(-(2:ℝ))):=by
     congr 1; rw [← Real.rpow_natCast r 2,← z53 hr.le]; norm_num
 exact (add_le_add h1 h2).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
lemma p24 {r:ℝ} (hr:0 < r) :
  ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (τ^(-(5 / 2:ℝ))*Real.exp (-(r^2 / (4*τ)))) ≤
   ENNReal.ofReal (65*r^(-(3:ℝ))):=by
 have hsp:Set.Ioi (0:ℝ)=Set.Ioo 0 (r^2) ∪ Set.Ici (r^2):=by
  ext τ; simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioo,Set.mem_Ici]
  exact ⟨fun h=>(lt_or_ge τ (r^2)).imp (fun hlt=>⟨h,hlt⟩) id,
   fun h=>h.elim (·.1) (lt_of_lt_of_le (by positivity))⟩
 rw [hsp,lintegral_union measurableSet_Ici (Set.disjoint_left.mpr fun _ h1 h2=>not_le_of_gt h1.2 h2)]
 have h1:∫⁻ τ in Set.Ioo 0 (r^2),ENNReal.ofReal (τ^(-(5 / 2:ℝ))*Real.exp (-(r^2 / (4*τ)))) ≤
   ENNReal.ofReal (64*r^(-(3:ℝ))):=by
  calc
   _ ≤ ∫⁻ τ in Set.Ioo 0 (r^2),ENNReal.ofReal (32 / r^4)*ENNReal.ofReal (τ^(-(1 / 2:ℝ))) :=
     setLIntegral_mono' measurableSet_Ioo fun τ hτ=>by
      rw [← z25 (by positivity)]
      refine z28 ?_
      have hτp:0 < τ:=hτ.1
      have he:=p77 (by positivity:0 < r^2 / (4*τ))
      rw [show 2 / (r^2 / (4*τ))^2=32*τ^2 / r^4 by field_simp; ring] at he
      calc
       _ ≤ τ^(-(5 / 2:ℝ))*(32*τ^2 / r^4):=z34 he (z51 hτ.1 _).le
       _=32 / r^4*(τ^(-(5 / 2:ℝ))*τ^(2:ℝ)):=by rw [← Real.rpow_natCast τ 2]; ring
       _=32 / r^4*τ^(-(1 / 2:ℝ)):=by rw [← z56 hτ.1]; norm_num
   _=ENNReal.ofReal (32 / r^4)*∫⁻ τ in Set.Ioo 0 (r^2),ENNReal.ofReal (τ^(-(1 / 2:ℝ))) :=
     z41 _ _ z26
   _=ENNReal.ofReal (64*r^(-(3:ℝ))):=by
     rw [p22 (by positivity),← z25 (by positivity),
       Real.sqrt_sq hr.le]; congr 1
     rw [show r^(-(3:ℝ))=(r^3)⁻¹ by rw [z54 hr.le]; norm_cast]; field_simp; ring
 have h2:∫⁻ τ in Set.Ici (r^2),ENNReal.ofReal (τ^(-(5 / 2:ℝ))*Real.exp (-(r^2 / (4*τ)))) ≤
   ENNReal.ofReal (r^(-(3:ℝ))):=by
  calc
   _ ≤ ∫⁻ τ in Set.Ici (r^2),ENNReal.ofReal (τ^(-(5 / 2:ℝ))) :=
     setLIntegral_mono' measurableSet_Ici fun τ hτ =>
      z28 ((z34 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
       (by have : 0 < τ:=(by positivity:0 < r^2).trans_le hτ; positivity)))
       (z51 ((by positivity:0 < r^2).trans_le hτ) _).le).trans_eq (mul_one _))
   _=ENNReal.ofReal ((r^2)^(1 - (5 / 2:ℝ)) / (5 / 2 - 1)) :=
     p71 (by norm_num) (by positivity)
   _ ≤ ENNReal.ofReal (r^(-(3:ℝ))):=z28 (by
     rw [← Real.rpow_natCast r 2,← z53 hr.le]
     have : (2:ℕ)*(1 - (5 / 2:ℝ))=-3:=by norm_num
     rw [this]; exact div_le_self (z51 hr _).le (by norm_num))
 exact (add_le_add h1 h2).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
noncomputable def K0e (z:E3):ENNReal :=
 ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*p259 τ z)
noncomputable def K1e (z:E3):ENNReal :=
 ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*∑ a:Fin 3,|p253 τ a z|)
noncomputable def K2e (z:E3):ENNReal :=
 ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*Real.sqrt (2 / (Real.pi*τ))*p259 τ z)
lemma p185 {τ : ℝ} (hτ : 0 < τ) (z:E3) :
  Real.exp (-τ)*p259 τ z ≤
   (2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖) *
    (τ^(-(3 / 2:ℝ))*Real.exp (-(‖z‖^2 / (4*τ)))):=by
 rw [p239 hτ z]
 have hsq:(Real.sqrt (2*Real.pi*τ))⁻¹^3=(2*Real.pi)^(-(3 / 2:ℝ))*τ^(-(3 / 2:ℝ)):=by
  rw [Real.sqrt_eq_rpow,← z54 (by positivity),← Real.rpow_natCast,
    ← z53 (by positivity),Real.mul_rpow (by positivity) hτ.le]
  norm_num
 have hexp:Real.exp (-τ)*Real.exp (-(‖z‖^2 / (2*τ))) ≤
   Real.exp (-‖z‖)*Real.exp (-(‖z‖^2 / (4*τ))):=by
  rw [← z52,← z52]
  refine Real.exp_le_exp.mpr ?_
  have ham:‖z‖ ≤ τ+‖z‖^2 / (4*τ):=by
   rw [show τ+‖z‖^2 / (4*τ)=(4*τ^2+‖z‖^2) / (4*τ) by field_simp]
   exact (le_div_iff₀ (by positivity)).mpr (by nlinarith [z49 (2*τ - ‖z‖)])
  have h24:‖z‖^2 / (2*τ)=2*(‖z‖^2 / (4*τ)):=by ring
  have hnn:0 ≤ ‖z‖^2 / (4*τ):=by positivity
  linarith
 calc
  Real.exp (-τ)*((2*Real.pi*τ)^(-(3 / 2:ℝ))*Real.exp (-(‖z‖^2 / (2*τ))))
  _=(2*Real.pi*τ)^(-(3 / 2:ℝ))*(Real.exp (-τ)*Real.exp (-(‖z‖^2 / (2*τ)))):=by ring
  _ ≤ (2*Real.pi*τ)^(-(3 / 2:ℝ))*(Real.exp (-‖z‖)*Real.exp (-(‖z‖^2 / (4*τ)))) :=
   z34 hexp (z51 (by positivity) _).le
  _=_:=by rw [Real.mul_rpow (by positivity) hτ.le]; ring
lemma p13 :
  ∫⁻ y:ℝ,ENNReal.ofReal (|y| ^ (-(8 / 9:ℝ))*Real.exp (-|y| / 3)) < ⊤:=by
 have hIoi:∫⁻ y in Set.Ioi (0:ℝ),ENNReal.ofReal (y^(-(8 / 9:ℝ))*Real.exp (-y / 3)) < ⊤:=by
  have hsp:Set.Ioi (0:ℝ)=Set.Ioo (0:ℝ) 1 ∪ Set.Ici (1:ℝ):=by
   ext y; simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioo,Set.mem_Ici]
   exact ⟨fun h=>(lt_or_ge y 1).imp (fun hlt=>⟨h,hlt⟩) id,
    fun h=>h.elim (·.1) (fun hy=>lt_of_lt_of_le zero_lt_one hy)⟩
  rw [hsp,lintegral_union measurableSet_Ici (Set.disjoint_left.mpr fun _ h1 h2=>not_le_of_gt h1.2 h2)]
  refine ENNReal.add_lt_top.mpr ⟨?_,?_⟩
  ·
   have hi:IntegrableOn (fun y:ℝ=>y^(-(8 / 9:ℝ))) (Set.Ioo 0 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:ℝ) < -(8 / 9))).1.mono_set Set.Ioo_subset_Ioc_self
   calc
    ∫⁻ y in Set.Ioo 0 1,ENNReal.ofReal (y^(-(8 / 9:ℝ))*Real.exp (-y / 3))
    _ ≤ ∫⁻ y in Set.Ioo 0 1,ENNReal.ofReal (y^(-(8 / 9:ℝ))) :=
     setLIntegral_mono' measurableSet_Ioo fun y hy =>
      z28 ((z34
       (Real.exp_le_one_iff.mpr (by linarith [hy.1])) (z51 hy.1 _).le).trans_eq (mul_one _))
    _=ENNReal.ofReal (∫ y in Set.Ioo 0 1,y^(-(8 / 9:ℝ))) :=
     (z37 hi
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact (z51 hy.1 _).le)).symm
    _ < ⊤:=ENNReal.ofReal_lt_top
  ·
   have hi:IntegrableOn (fun y:ℝ=>Real.exp (-(1 / 3:ℝ)*y)) (Set.Ici 1) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num:-(1 / 3:ℝ) < 0) 1).congr_set_ae Ioi_ae_eq_Ici.symm
   calc
    ∫⁻ y in Set.Ici 1,ENNReal.ofReal (y^(-(8 / 9:ℝ))*Real.exp (-y / 3))
    _ ≤ ∫⁻ y in Set.Ici 1,ENNReal.ofReal (Real.exp (-(1 / 3:ℝ)*y)) :=
     setLIntegral_mono' measurableSet_Ici fun y hy=>z28 (by
      have h1:y^(-(8 / 9:ℝ)) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
      exact (z35 h1 (z17 _).le).trans_eq (by rw [one_mul]; congr 1; ring))
    _=ENNReal.ofReal (∫ y in Set.Ici 1,Real.exp (-(1 / 3:ℝ)*y)) :=
     (z37 hi (z11 fun _=>(z17 _).le)).symm
    _ < ⊤:=ENNReal.ofReal_lt_top
 have hsp:(Set.univ:Set ℝ)=Set.Iic 0 ∪ Set.Ioi 0:=by ext y; simp
 rw [← setLIntegral_univ,hsp,lintegral_union z45 (Set.Iic_disjoint_Ioi le_rfl)]
 have hneg:∫⁻ y in Set.Iic (0:ℝ),ENNReal.ofReal (|y| ^ (-(8 / 9:ℝ))*Real.exp (-|y| / 3)) =
   ∫⁻ y in Set.Ioi (0:ℝ),ENNReal.ofReal (y^(-(8 / 9:ℝ))*Real.exp (-y / 3)):=by
  rw [← restrict_Iio_eq_restrict_Iic (μ:=volume) (a:=(0:ℝ))]
  have hm:MeasurePreserving Neg.neg (volume:Measure ℝ) (volume:Measure ℝ) :=
   Measure.measurePreserving_neg (volume:Measure ℝ)
  have heq:=hm.setLIntegral_comp_emb (Homeomorph.neg ℝ).measurableEmbedding
   (fun y:ℝ=>ENNReal.ofReal (|y| ^ (-(8 / 9:ℝ))*Real.exp (-|y| / 3))) (Set.Iio (0:ℝ))
  rw [show Neg.neg '' Set.Iio (0:ℝ)=Set.Ioi (0:ℝ) by ext y; simp] at heq
  simp_rw [abs_neg] at heq
  rw [heq]
  exact setLIntegral_congr_fun z45 fun y hy=>by
   have hp:0 < y:=hy; rw [abs_of_pos hp]
 rw [hneg,show ∫⁻ y in Set.Ioi (0:ℝ),ENNReal.ofReal (|y| ^ (-(8 / 9:ℝ))*Real.exp (-|y| / 3)) =
   ∫⁻ y in Set.Ioi (0:ℝ),ENNReal.ofReal (y^(-(8 / 9:ℝ))*Real.exp (-y / 3)) from
  setLIntegral_congr_fun z45 fun y hy=>by
   have hp:0 < y:=hy; rw [abs_of_pos hp]]
 exact ENNReal.add_lt_top.mpr ⟨hIoi,hIoi⟩
lemma p93 {g:ℝ → ENNReal} (hg:Measurable g) :
  ∫⁻ z:E3,∏ a:Fin 3,g (z.ofLp a)=(∫⁻ y:ℝ,g y)^3:=by
 rw [← p78.lintegral_comp_emb p222.measurableEmbedding]
 let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) 0
 have hm1:=(volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) 0).symm
 let e2:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 2=>ℝ) 0
 have hm2:=(volume_preserving_piFinSuccAbove (fun _:Fin 2=>ℝ) 0).symm
 have hstep1:∫⁻ v:Fin 3→ℝ,∏ a:Fin 3,g (v a) =
   ∫⁻ p:ℝ × (Fin 2→ℝ),g p.1*(g (p.2 0)*g (p.2 1)):=by
  rw [← hm1.lintegral_comp_emb e.symm.measurableEmbedding]
  refine z47 fun ⟨x,v⟩=>?_
  rw [Fin.prod_univ_three]
  have h0:e.symm (x,v) 0=x:=by simp [e]
  have h1:e.symm (x,v) 1=v 0:=by simp [e]
  have h2:e.symm (x,v) 2=v 1:=by
   change Fin.cons (α:=fun _:Fin 3=>ℝ) x v (Fin.succ 1)=v 1; exact Fin.cons_succ ..
  dsimp only [Function.comp_apply,Prod.fst,Prod.snd]
  rw [h0,h1,h2,mul_assoc]
 have h2:∫⁻ v:Fin 2→ℝ,g (v 0)*g (v 1)=(∫⁻ y:ℝ,g y)^2:=by
  have hstep2:∫⁻ v:Fin 2→ℝ,g (v 0)*g (v 1) =
    ∫⁻ p:ℝ × (Fin 1→ℝ),g p.1*g (p.2 0):=by
   rw [← hm2.lintegral_comp_emb e2.symm.measurableEmbedding]
   refine z47 fun ⟨x,v⟩=>?_
   have h0:e2.symm (x,v) 0=x:=by simp [e2]
   have h1:e2.symm (x,v) 1=v 0:=by simp [e2]
   dsimp only [Function.comp_apply,Prod.fst,Prod.snd]
   rw [h0,h1]
  have h1:∫⁻ v:Fin 1→ℝ,g (v 0)=∫⁻ y:ℝ,g y :=
   (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g
  have hm0:Measurable (fun v:Fin 1→ℝ=>g (v 0)):=hg.comp (measurable_pi_apply (0:Fin 1))
  rw [hstep2,show (volume:Measure (ℝ × (Fin 1→ℝ)))=volume.prod volume from rfl]
  have hfp:=lintegral_prod (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure (Fin 1→ℝ)))
   (fun p:ℝ × (Fin 1→ℝ)=>g p.1*g (p.2 0))
   ((hg.comp z42).mul (hm0.comp z43)).aemeasurable
  rw [hfp]
  simp_rw [lintegral_const_mul _ hm0,h1]
  rw [lintegral_mul_const _ hg,sq]
 have hm01:Measurable (fun v:Fin 2→ℝ=>g (v 0)*g (v 1)) :=
  (hg.comp (measurable_pi_apply (0:Fin 2))).mul (hg.comp (measurable_pi_apply (1:Fin 2)))
 change ∫⁻ v:Fin 3→ℝ,∏ a:Fin 3,g (v a)=_
 rw [hstep1,show (volume:Measure (ℝ × (Fin 2→ℝ)))=volume.prod volume from rfl]
 have hfp:=lintegral_prod (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure (Fin 2→ℝ)))
  (fun p:ℝ × (Fin 2→ℝ)=>g p.1*(g (p.2 0)*g (p.2 1)))
  ((hg.comp z42).mul (hm01.comp z43)).aemeasurable
 rw [hfp]
 simp_rw [lintegral_const_mul _ hm01,h2]
 rw [lintegral_mul_const _ hg]; ring
lemma p2 :
  ∫⁻ z:E3,ENNReal.ofReal (‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))^(4 / 3:ℝ) < ⊤:=by
 let g1:ℝ → ENNReal:=fun y=>ENNReal.ofReal (|y| ^ (-(8 / 9:ℝ))*Real.exp (-|y| / 3))
 have hprod:∫⁻ z:E3,∏ a:Fin 3,g1 (z.ofLp a)=(∫⁻ y:ℝ,g1 y)^3 :=
  p93 ((continuous_abs.measurable.pow_const _).mul
   (z15.measurable.comp (continuous_abs.measurable.neg.div_const 3))).ennreal_ofReal
 have hae_nz:∀ᵐ z:E3,∀ a:Fin 3,z.ofLp a≠0:=by
  rw [ae_all_iff]; intro a
  rw [ae_iff,show {z:E3 | ¬z.ofLp a≠0}=p222.symm ⁻¹' {v:Fin 3→ℝ | v a=0} by
   ext z; simp [p222]]
  rw [p78.symm.measure_preimage
   (measurableSet_eq_fun (measurable_pi_apply a) z39).nullMeasurableSet]
  have hpre:(MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) a).symm ⁻¹' {v:Fin 3→ℝ | v a=0} =
    ({0}:Set ℝ) ×ˢ (Set.univ:Set (Fin 2→ℝ)):=by
   ext ⟨x,v⟩; simp
  rw [← (volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) a).symm.measure_preimage
   (measurableSet_eq_fun (measurable_pi_apply a) z39).nullMeasurableSet,hpre,
   show (volume:Measure (ℝ × (Fin 2→ℝ)))=volume.prod volume from rfl,
   Measure.prod_prod,Real.volume_singleton,zero_mul]
 have hle:∫⁻ z:E3,ENNReal.ofReal (‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))^(4 / 3:ℝ) ≤
   ∫⁻ z:E3,∏ a:Fin 3,g1 (z.ofLp a):=by
  refine lintegral_mono_ae (hae_nz.mono fun z hz=>?_)
  have hz_pos:0 < ‖z‖:=(abs_pos.mpr (hz 0)).trans_le (PiLp.norm_apply_le z 0)
  rw [ENNReal.ofReal_rpow_of_pos (by positivity),
    show ∏ a:Fin 3,g1 (z.ofLp a) =
     ENNReal.ofReal (∏ a:Fin 3,|z.ofLp a| ^ (-(8 / 9:ℝ))*Real.exp (-|z.ofLp a| / 3)) from
     (ENNReal.ofReal_prod_of_nonneg fun a _=>by positivity).symm]
  refine z28 ?_
  rw [Real.mul_rpow (by positivity) (z17 _).le,← z53 hz_pos.le,
    ← Real.exp_mul,show (-(2:ℝ))*(4 / 3)=-(8 / 3) by norm_num]
  have hpow_le:‖z‖^(-(8 / 3:ℝ)) ≤ ∏ a:Fin 3,|z.ofLp a| ^ (-(8 / 9:ℝ)):=by
   have hcoord (a:Fin 3):‖z‖^(-(8 / 9:ℝ)) ≤ |z.ofLp a| ^ (-(8 / 9:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (hz a)) (PiLp.norm_apply_le z a) (by norm_num)
   calc
    ‖z‖^(-(8 / 3:ℝ))=∏ _a:Fin 3,‖z‖^(-(8 / 9:ℝ)):=by
      rw [Finset.prod_const,Finset.card_fin,← Real.rpow_natCast,← z53 hz_pos.le]; norm_num
    _ ≤ _:=Finset.prod_le_prod (fun _ _=>by positivity) (fun a _=>hcoord a)
  have hexp_le:Real.exp (-‖z‖*(4 / 3)) ≤ ∏ a:Fin 3,Real.exp (-|z.ofLp a| / 3):=by
   rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
   have hsum:∑ a:Fin 3,|z.ofLp a| ≤ 3*‖z‖ :=
    (z19 fun a _=>PiLp.norm_apply_le z a).trans_eq (by simp)
   have : ∑ a:Fin 3,(-|z.ofLp a| / 3)=-(∑ a:Fin 3,|z.ofLp a|) / 3:=by
    rw [← Finset.sum_div,Finset.sum_neg_distrib]
   linarith
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul hpow_le hexp_le (z17 _).le (Finset.prod_nonneg fun _ _=>by positivity)
 exact (hle.trans_eq hprod).trans_lt (ENNReal.pow_lt_top p13)
lemma p35 :
  ∫⁻ z:E3,ENNReal.ofReal (Real.exp (-‖z‖))^(4 / 3:ℝ) < ⊤:=by
 let g1:ℝ → ENNReal:=fun y=>ENNReal.ofReal (Real.exp (-|y| / 3))
 have h1d:∫⁻ y:ℝ,g1 y < ⊤:=by
  have hIoi:∫⁻ y in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-(1 / 3:ℝ)*y)) < ⊤:=by
   rw [← z37 (integrableOn_exp_mul_Ioi (by norm_num:-(1 / 3:ℝ) < 0) 0)
    (z11 fun _=>(z17 _).le)]
   exact ENNReal.ofReal_lt_top
  have hsp:(Set.univ:Set ℝ)=Set.Iic 0 ∪ Set.Ioi 0:=by ext y; simp
  rw [← setLIntegral_univ,hsp,lintegral_union z45 (Set.Iic_disjoint_Ioi le_rfl)]
  have hneg:∫⁻ y in Set.Iic (0:ℝ),g1 y=∫⁻ y in Set.Ioi (0:ℝ),g1 y:=by
   rw [← restrict_Iio_eq_restrict_Iic (μ:=volume) (a:=(0:ℝ))]
   have heq:=(Measure.measurePreserving_neg (volume:Measure ℝ)).setLIntegral_comp_emb
    (Homeomorph.neg ℝ).measurableEmbedding g1 (Set.Iio (0:ℝ))
   rw [show Neg.neg '' Set.Iio (0:ℝ)=Set.Ioi (0:ℝ) by ext y; simp] at heq
   simp_rw [g1,abs_neg] at heq
   exact heq.trans (setLIntegral_congr_fun z45 fun y _=>rfl)
  have hrew:∫⁻ y in Set.Ioi (0:ℝ),g1 y =
    ∫⁻ y in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-(1 / 3:ℝ)*y)) :=
   setLIntegral_congr_fun z45 fun y hy=>by
    dsimp [g1]; rw [abs_of_pos hy]; congr 2; ring
  rw [hneg,hrew]; exact ENNReal.add_lt_top.mpr ⟨hIoi,hIoi⟩
 have hprod:∫⁻ z:E3,∏ a:Fin 3,g1 (z.ofLp a)=(∫⁻ y:ℝ,g1 y)^3 :=
  p93
   (z15.measurable.comp (continuous_abs.measurable.neg.div_const 3)).ennreal_ofReal
 have hle:∫⁻ z:E3,ENNReal.ofReal (Real.exp (-‖z‖))^(4 / 3:ℝ) ≤
   ∫⁻ z:E3,∏ a:Fin 3,g1 (z.ofLp a) :=
  lintegral_mono fun z=>by
   rw [ENNReal.ofReal_rpow_of_pos (z17 _),← Real.exp_mul,
     show ∏ a:Fin 3,g1 (z.ofLp a)=ENNReal.ofReal (∏ a:Fin 3,Real.exp (-|z.ofLp a| / 3)) from
      (ENNReal.ofReal_prod_of_nonneg fun _ _=>(z17 _).le).symm,← Real.exp_sum]
   refine z28 (Real.exp_le_exp.mpr ?_)
   have hsum:∑ a:Fin 3,|z.ofLp a| ≤ 3*‖z‖ :=
    (z19 fun a _=>PiLp.norm_apply_le z a).trans_eq (by simp)
   have : ∑ a:Fin 3,(-|z.ofLp a| / 3)=-(∑ a:Fin 3,|z.ofLp a|) / 3:=by
    rw [← Finset.sum_div,Finset.sum_neg_distrib]
   linarith [z48 z]
 exact (hle.trans_eq hprod).trans_lt (ENNReal.pow_lt_top h1d)
lemma p199:∫⁻ z:E3,K0e z^(4 / 3:ℝ) < ⊤:=by
 let C₀ : ℝ:=(2*Real.pi)^(-(3 / 2:ℝ))*10
 have hpt:∀ᵐ z:E3,K0e z ≤ ENNReal.ofReal (C₀*(‖z‖^(-(2:ℝ))*Real.exp (-‖z‖)+Real.exp (-‖z‖))):=by
  have hnz:∀ᵐ z:E3,z≠0:=by rw [ae_iff]; simp
  filter_upwards [hnz] with z hz
  have hr:0 < ‖z‖:=norm_pos_iff.mpr hz
  calc
   K0e z ≤ ∫⁻ τ in Set.Ioi (0:ℝ),
      ENNReal.ofReal ((2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖)) *
       ENNReal.ofReal (τ^(-(3 / 2:ℝ))*Real.exp (-(‖z‖^2 / (4*τ)))) :=
     setLIntegral_mono' z45 fun τ hτ=>by
      rw [← z25 (by positivity)]; exact z28 (p185 hτ z)
   _=ENNReal.ofReal ((2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖)) *
      ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (τ^(-(3 / 2:ℝ))*Real.exp (-(‖z‖^2 / (4*τ)))) :=
     z41 _ _ z26
   _ ≤ ENNReal.ofReal ((2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖))*ENNReal.ofReal (10*‖z‖⁻¹) :=
     z34 (p23 hr) z64
   _ ≤ ENNReal.ofReal (C₀*(‖z‖^(-(2:ℝ))*Real.exp (-‖z‖)+Real.exp (-‖z‖))):=by
     rw [← z25 (by positivity)]
     refine z28 ?_
     have hinv:‖z‖⁻¹ ≤ ‖z‖^(-(2:ℝ))+1:=by
      by_cases h1 : ‖z‖ ≤ 1
      ·
       have : ‖z‖⁻¹ ≤ ‖z‖^(-(2:ℝ)):=by
        rw [show ‖z‖⁻¹=‖z‖^(-(1:ℝ)) from (Real.rpow_neg_one _).symm]
        exact Real.rpow_le_rpow_of_exponent_ge hr h1 (by norm_num)
       linarith
      ·
       push Not at h1
       have : ‖z‖⁻¹ ≤ 1:=inv_le_one_of_one_le₀ h1.le
       linarith [z51 hr (-(2:ℝ))]
     dsimp [C₀]; nlinarith [z35 hinv (z17 (-‖z‖)).le,
      z51 (by positivity:0 < 2*Real.pi) (-(3 / 2:ℝ))]
 have hpow_add (a b:ENNReal):(a+b)^(4 / 3:ℝ) ≤ 4*(a^(4 / 3:ℝ)+b^(4 / 3:ℝ)):=by
  have hm:a+b ≤ 2*max a b:=(add_le_add (le_max_left a b) (le_max_right a b)).trans_eq (by ring)
  have h2:(2:ENNReal)^(4 / 3:ℝ) ≤ 4:=by
   rw [show (4:ENNReal)=2^(2:ℝ) by norm_num]
   exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc
   (a+b)^(4 / 3:ℝ) ≤ (2*max a b)^(4 / 3:ℝ):=ENNReal.rpow_le_rpow hm (by norm_num)
   _=2^(4 / 3:ℝ)*max a b^(4 / 3:ℝ):=z33 _ _ (by norm_num)
   _ ≤ 4*(a^(4 / 3:ℝ)+b^(4 / 3:ℝ)):=mul_le_mul h2 (by
     rcases le_total a b with h | h
     · rw [max_eq_right h]; exact le_add_self
     · rw [max_eq_left h]; exact le_self_add) z64 z64
 calc
  ∫⁻ z:E3,K0e z^(4 / 3:ℝ)
  _ ≤ ∫⁻ z:E3,ENNReal.ofReal C₀^(4 / 3:ℝ)*(4 *
     (ENNReal.ofReal (‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))^(4 / 3:ℝ) +
      ENNReal.ofReal (Real.exp (-‖z‖))^(4 / 3:ℝ))) :=
    lintegral_mono_ae (hpt.mono fun z hz=>by
     calc
      K0e z^(4 / 3:ℝ) ≤ _:=ENNReal.rpow_le_rpow hz (by norm_num)
      _=ENNReal.ofReal C₀^(4 / 3:ℝ) *
         (ENNReal.ofReal (‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))+ENNReal.ofReal (Real.exp (-‖z‖)))^(4 / 3:ℝ):=by
        rw [z25 (by positivity),z33 _ _ (by norm_num),
          ENNReal.ofReal_add (by positivity) (z17 _).le]
      _ ≤ _:=z34 (hpow_add _ _) z64)
  _=ENNReal.ofReal C₀^(4 / 3:ℝ)*(4 *
     ((∫⁻ z:E3,ENNReal.ofReal (‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))^(4 / 3:ℝ)) +
      ∫⁻ z:E3,ENNReal.ofReal (Real.exp (-‖z‖))^(4 / 3:ℝ))):=by
    rw [z41 _ _ (z27 (by norm_num) z26).ne,
      z41 _ _ (by norm_num:(4:ENNReal)≠⊤),
      lintegral_add_left' (f:=fun z:E3=>ENNReal.ofReal (‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))^(4 / 3:ℝ))
       (((continuous_norm.measurable.pow_const _).mul
        (z15.measurable.comp continuous_norm.measurable.neg)).ennreal_ofReal.pow_const _).aemeasurable]
  _ < ⊤:=z30 (z27 (by norm_num) z26)
    (z30 (by norm_num) (ENNReal.add_lt_top.mpr ⟨p2,p35⟩))
lemma p200:∫⁻ z:E3,K1e z^(4 / 3:ℝ) < ⊤:=by
 let C₁ : ℝ:=3*(2*Real.pi)^(-(3 / 2:ℝ))*65
 have hpt:∀ᵐ z:E3,K1e z ≤ ENNReal.ofReal (C₁*(‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))):=by
  have hnz:∀ᵐ z:E3,z≠0:=by rw [ae_iff]; simp
  filter_upwards [hnz] with z hz
  have hr:0 < ‖z‖:=norm_pos_iff.mpr hz
  calc
   K1e z ≤ ∫⁻ τ in Set.Ioi (0:ℝ),
      ENNReal.ofReal (3*‖z‖*(2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖)) *
       ENNReal.ofReal (τ^(-(5 / 2:ℝ))*Real.exp (-(‖z‖^2 / (4*τ)))) :=
     setLIntegral_mono' z45 fun τ hτ=>by
      have hτp:0 < τ:=hτ
      rw [← z25 (by positivity)]
      refine z28 ?_
      have hsum_d:∑ a:Fin 3,|p253 τ a z| ≤ 3*‖z‖ / τ*p259 τ z:=by
       calc
        _ ≤ ∑ _a:Fin 3,(‖z‖ / τ*p259 τ z):=z19 fun a _=>by
          unfold p253
          simp only [abs_mul,abs_neg,abs_div,abs_of_pos hτp,z62 (p206 hτp z)]
          exact z35
           (div_le_div_of_nonneg_right (PiLp.norm_apply_le z a) hτp.le) (p206 hτp z)
        _=_:=by simp; ring
      calc
       Real.exp (-τ)*∑ a:Fin 3,|p253 τ a z|
       _ ≤ 3*‖z‖ / τ*(Real.exp (-τ)*p259 τ z):=by
        have:=z34 hsum_d (z17 (-τ)).le; linarith
       _ ≤ 3*‖z‖ / τ*((2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖) *
          (τ^(-(3 / 2:ℝ))*Real.exp (-(‖z‖^2 / (4*τ))))) :=
        z34 (p185 hτp z) (by positivity)
       _=_:=by
        rw [show τ^(-(5 / 2:ℝ))=τ^(-(3 / 2:ℝ)) / τ by
         rw [show -(5 / 2:ℝ)=-(3 / 2:ℝ) - 1 by norm_num,Real.rpow_sub hτp,Real.rpow_one]]
        ring
   _=ENNReal.ofReal (3*‖z‖*(2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖)) *
      ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (τ^(-(5 / 2:ℝ))*Real.exp (-(‖z‖^2 / (4*τ)))) :=
     z41 _ _ z26
   _ ≤ ENNReal.ofReal (3*‖z‖*(2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖)) *
      ENNReal.ofReal (65*‖z‖^(-(3:ℝ))) :=
     z34 (p24 hr) z64
   _=ENNReal.ofReal (C₁*(‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))):=by
     rw [← z25 (by positivity)]; congr 1
     have hz13:‖z‖*‖z‖^(-(3:ℝ))=‖z‖^(-(2:ℝ)):=by
      conv_lhs=>arg 1; rw [← Real.rpow_one ‖z‖]
      rw [← z56 hr]; norm_num
     calc
      3*‖z‖*(2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖)*(65*‖z‖^(-(3:ℝ)))
      _=C₁*((‖z‖*‖z‖^(-(3:ℝ)))*Real.exp (-‖z‖)):=by dsimp [C₁]; ring
      _=C₁*(‖z‖^(-(2:ℝ))*Real.exp (-‖z‖)):=by rw [hz13]
 calc
  ∫⁻ z:E3,K1e z^(4 / 3:ℝ)
  _ ≤ ENNReal.ofReal C₁^(4 / 3:ℝ)*∫⁻ z:E3,ENNReal.ofReal (‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))^(4 / 3:ℝ):=by
    rw [← z41 _ _ (z27 (by norm_num) z26).ne]
    exact lintegral_mono_ae (hpt.mono fun z hz=>by
     calc
      K1e z^(4 / 3:ℝ) ≤ _:=ENNReal.rpow_le_rpow hz (by norm_num)
      _=_:=by rw [z25 (by positivity),z33 _ _ (by norm_num)])
  _ < ⊤:=z30 (z27 (by norm_num) z26)
    p2
lemma p201:∫⁻ z:E3,K2e z^(4 / 3:ℝ) < ⊤:=by
 let C₂ : ℝ:=Real.sqrt (2 / Real.pi)*(2*Real.pi)^(-(3 / 2:ℝ))*33
 have hpt:∀ᵐ z:E3,K2e z ≤ ENNReal.ofReal (C₂*(‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))):=by
  have hnz:∀ᵐ z:E3,z≠0:=by rw [ae_iff]; simp
  filter_upwards [hnz] with z hz
  have hr:0 < ‖z‖:=norm_pos_iff.mpr hz
  calc
   K2e z ≤ ∫⁻ τ in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.sqrt (2 / Real.pi)*(2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖)) *
       ENNReal.ofReal (τ^(-(2:ℝ))*Real.exp (-(‖z‖^2 / (4*τ)))) :=
     setLIntegral_mono' z45 fun τ hτ=>by
      have hτp:0 < τ:=hτ
      rw [← z25 (by positivity)]
      refine z28 ?_
      have hsq:Real.sqrt (2 / (Real.pi*τ))=Real.sqrt (2 / Real.pi)*τ^(-(1 / 2:ℝ)):=by
       rw [show 2 / (Real.pi*τ)=(2 / Real.pi)*τ⁻¹ by field_simp,
         z55 (by positivity),Real.sqrt_eq_rpow τ⁻¹,Real.inv_rpow hτp.le,← z54 hτp.le]
      calc
       Real.exp (-τ)*Real.sqrt (2 / (Real.pi*τ))*p259 τ z
       _=Real.sqrt (2 / Real.pi)*τ^(-(1 / 2:ℝ))*(Real.exp (-τ)*p259 τ z):=by rw [hsq]; ring
       _ ≤ Real.sqrt (2 / Real.pi)*τ^(-(1 / 2:ℝ)) *
          ((2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖) *
           (τ^(-(3 / 2:ℝ))*Real.exp (-(‖z‖^2 / (4*τ))))) :=
        z34 (p185 hτ z) (by positivity)
       _=_:=by
        rw [show τ^(-(2:ℝ))=τ^(-(1 / 2:ℝ))*τ^(-(3 / 2:ℝ)) by
         rw [← z56 hτ]; norm_num]; ring
   _=ENNReal.ofReal (Real.sqrt (2 / Real.pi)*(2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖)) *
      ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (τ^(-(2:ℝ))*Real.exp (-(‖z‖^2 / (4*τ)))) :=
     z41 _ _ z26
   _ ≤ ENNReal.ofReal (Real.sqrt (2 / Real.pi)*(2*Real.pi)^(-(3 / 2:ℝ))*Real.exp (-‖z‖)) *
      ENNReal.ofReal (33*‖z‖^(-(2:ℝ))) :=
     z34 (p34 hr) z64
   _=ENNReal.ofReal (C₂*(‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))):=by
     rw [← z25 (by positivity)]; congr 1; dsimp [C₂]; ring
 calc
  ∫⁻ z:E3,K2e z^(4 / 3:ℝ)
  _ ≤ ENNReal.ofReal C₂^(4 / 3:ℝ)*∫⁻ z:E3,ENNReal.ofReal (‖z‖^(-(2:ℝ))*Real.exp (-‖z‖))^(4 / 3:ℝ):=by
    rw [← z41 _ _ (z27 (by norm_num) z26).ne]
    exact lintegral_mono_ae (hpt.mono fun z hz=>by
     calc
      K2e z^(4 / 3:ℝ) ≤ _:=ENNReal.rpow_le_rpow hz (by norm_num)
      _=_:=by rw [z25 (by positivity),z33 _ _ (by norm_num)])
  _ < ⊤:=z30 (z27 (by norm_num) z26)
    p2
lemma p94 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
  {g:α→β → ENNReal} (hg:Measurable (Function.uncurry g)) :
  (∫⁻ b,(∫⁻ a,g a b ∂μ)^2 ∂ν)^(1 / 2:ℝ) ≤
   ∫⁻ a,(∫⁻ b,g a b^2 ∂ν)^(1 / 2:ℝ) ∂μ:=by
 have hfin (g':α→β → ENNReal) (hg':Measurable (Function.uncurry g'))
   (hA_ne:(∫⁻ b,(∫⁻ a,g' a b ∂μ)^2 ∂ν)≠⊤) :
   (∫⁻ b,(∫⁻ a,g' a b ∂μ)^2 ∂ν)^(1 / 2:ℝ) ≤
    ∫⁻ a,(∫⁻ b,g' a b^2 ∂ν)^(1 / 2:ℝ) ∂μ:=by
  let A:ENNReal:=∫⁻ b,(∫⁻ a,g' a b ∂μ)^2 ∂ν
  by_cases hA0 : A=0
  · change A^(1 / 2:ℝ) ≤ _; rw [hA0,ENNReal.zero_rpow_of_pos (by norm_num)]; exact z64
  have hA_eq:A ≤ (∫⁻ a,(∫⁻ b,g' a b^2 ∂ν)^(1 / 2:ℝ) ∂μ)*A^(1 / 2:ℝ):=by
   calc
    A=∫⁻ b,(∫⁻ a,g' a b ∂μ)*(∫⁻ a',g' a' b ∂μ) ∂ν :=
      z47 fun b=>by rw [sq]
    _=∫⁻ b,∫⁻ a,g' a b*(∫⁻ a',g' a' b ∂μ) ∂μ ∂ν :=
      z47 fun b=>(lintegral_mul_const _ (hg'.comp (measurable_id.prodMk z39))).symm
    _=∫⁻ a,∫⁻ b,g' a b*(∫⁻ a',g' a' b ∂μ) ∂ν ∂μ :=
      lintegral_lintegral_swap (f:=fun b a=>g' a b*∫⁻ a',g' a' b ∂μ)
       (((hg'.comp measurable_swap).mul ((hg'.lintegral_prod_left').comp z42)).aemeasurable)
    _ ≤ ∫⁻ a,(∫⁻ b,g' a b^2 ∂ν)^(1 / 2:ℝ)*A^(1 / 2:ℝ) ∂μ :=
      lintegral_mono fun a=>by
       have hcs:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
        (f:=fun b=>g' a b) (g:=fun b=>∫⁻ a',g' a' b ∂μ)
        (hg'.comp (z39.prodMk measurable_id)).aemeasurable hg'.lintegral_prod_left'.aemeasurable
       simp only [Pi.mul_apply,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,z29] at hcs
       exact hcs
    _=(∫⁻ a,(∫⁻ b,g' a b^2 ∂ν)^(1 / 2:ℝ) ∂μ)*A^(1 / 2:ℝ) :=
      lintegral_mul_const _ (((hg'.pow_const 2).lintegral_prod_right').pow_const _)
  have hA_half:A=A^(1 / 2:ℝ)*A^(1 / 2:ℝ):=by
   rw [← ENNReal.rpow_add _ _ hA0 hA_ne]; norm_num
  have hA_h_ne0:A^(1 / 2:ℝ)≠0:=(ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hA_ne).ne'
  have hA_h_net:A^(1 / 2:ℝ)≠⊤:=(z27 (by norm_num) hA_ne).ne
  exact (ENNReal.mul_le_mul_iff_left hA_h_ne0 hA_h_net).mp (hA_half.symm.le.trans hA_eq)
 let sα:=spanningSets μ
 let sβ:=spanningSets ν
 let g_k (k:ℕ) (a:α) (b:β):ENNReal :=
  (sα k).indicator (fun _=>(sβ k).indicator (fun _=>min (g a b) k) b) a
 have hgk_m (k:ℕ):Measurable (Function.uncurry (g_k k)):=by
  have : Function.uncurry (g_k k) =
    (sα k ×ˢ sβ k).indicator (fun p=>min (g p.1 p.2) k):=by
   funext ⟨a,b⟩; dsimp [g_k]; by_cases ha:a∈sα k <;> by_cases hb:b∈sβ k <;> simp [ha,hb]
  rw [this]
  exact (hg.min z39).indicator ((measurableSet_spanningSets μ k).prod (measurableSet_spanningSets ν k))
 have hgk_mono:Monotone g_k:=fun k₁ k₂ hk a b=>by
  dsimp [g_k]
  by_cases ha : a∈sα k₁
  ·
   have ha2:a∈sα k₂:=monotone_spanningSets μ hk ha
   rw [Set.indicator_of_mem ha,Set.indicator_of_mem ha2]
   by_cases hb : b∈sβ k₁
   ·
    have hb2:b∈sβ k₂:=monotone_spanningSets ν hk hb
    rw [Set.indicator_of_mem hb,Set.indicator_of_mem hb2]
    exact min_le_min le_rfl (by exact_mod_cast hk)
   · rw [Set.indicator_of_notMem hb]; exact z64
  · rw [Set.indicator_of_notMem ha]; exact z64
 have hgk_sup (a:α) (b:β):⨆ k,g_k k a b=g a b:=by
  refine le_antisymm (iSup_le fun k=>by
   dsimp [g_k]; by_cases ha:a∈sα k <;> by_cases hb:b∈sβ k <;> simp [ha,hb]) ?_
  obtain ⟨k₁,hk₁⟩:=Set.mem_iUnion.mp (iUnion_spanningSets μ ▸ Set.mem_univ a)
  obtain ⟨k₂,hk₂⟩:=Set.mem_iUnion.mp (iUnion_spanningSets ν ▸ Set.mem_univ b)
  refine ENNReal.le_of_forall_pos_le_add fun ε _ _=>?_
  by_cases htop : g a b=⊤
  ·
   rw [htop]
   have hsup_top:⨆ k,g_k k a b=⊤:=eq_top_iff.mpr (le_of_not_gt fun hlt=>by
    obtain ⟨k₃,hk₃⟩:=exists_nat_gt (⨆ k,g_k k a b).toReal
    let k:=max (max k₁ k₂) k₃
    have hmem1:a∈sα k:=monotone_spanningSets μ (le_trans (le_max_left _ _) (le_max_left _ _)) hk₁
    have hmem2:b∈sβ k:=monotone_spanningSets ν (le_trans (le_max_right _ _) (le_max_left _ _)) hk₂
    have hk_le:(k:ENNReal) ≤ ⨆ j,g_k j a b:=by
     have : g_k k a b=(k:ENNReal):=by
      dsimp [g_k]; rw [Set.indicator_of_mem hmem1,Set.indicator_of_mem hmem2,htop,min_top_left]
     exact this ▸ le_iSup (fun j=>g_k j a b) k
    have : (k:ℝ) ≤ (⨆ j,g_k j a b).toReal:=by
     rw [← ENNReal.toReal_natCast k]
     exact ENNReal.toReal_mono hlt.ne hk_le
    linarith [show (k₃ : ℝ) ≤ (k:ℝ) by exact_mod_cast le_max_right (max k₁ k₂) k₃])
   rw [hsup_top]; exact le_self_add
  ·
   obtain ⟨k₃,hk₃⟩:=exists_nat_gt (g a b).toReal
   let k:=max (max k₁ k₂) k₃
   have hmem1:a∈sα k:=monotone_spanningSets μ (le_trans (le_max_left _ _) (le_max_left _ _)) hk₁
   have hmem2:b∈sβ k:=monotone_spanningSets ν (le_trans (le_max_right _ _) (le_max_left _ _)) hk₂
   have hg_le:g a b ≤ (k:ENNReal):=by
    rw [← ENNReal.ofReal_toReal htop,show (k:ENNReal)=ENNReal.ofReal (k:ℝ) by simp]
    exact z28 (hk₃.le.trans (by exact_mod_cast le_max_right _ _))
   have hk_eq:g_k k a b=g a b:=by
    dsimp [g_k]; rw [Set.indicator_of_mem hmem1,Set.indicator_of_mem hmem2,min_eq_left hg_le]
   exact (hk_eq ▸ le_iSup (fun k=>g_k k a b) k).trans le_self_add
 have hgk_lt (k:ℕ):(∫⁻ b,(∫⁻ a,g_k k a b ∂μ)^2 ∂ν)≠⊤:=by
  have hbd (b:β):∫⁻ a,g_k k a b ∂μ ≤ (sβ k).indicator (fun _=>(k:ENNReal)*μ (sα k)) b:=by
   by_cases hb : b∈sβ k
   ·
    rw [Set.indicator_of_mem hb]
    calc
     _ ≤ ∫⁻ a,(sα k).indicator (fun _=>(k:ENNReal)) a ∂μ :=
       lintegral_mono fun a=>by
        dsimp [g_k]; by_cases ha:a∈sα k <;> simp [ha,hb]
     _=(k:ENNReal)*μ (sα k):=by rw [lintegral_indicator_const (measurableSet_spanningSets μ k)]
   ·
    rw [Set.indicator_of_notMem hb]
    have h0:(fun a:α=>g_k k a b)=fun _=>0:=by
     funext a; dsimp [g_k]; by_cases ha:a∈sα k <;> simp [ha,hb]
    rw [h0]; simp
  have hbd_sq:∫⁻ b,(∫⁻ a,g_k k a b ∂μ)^2 ∂ν ≤ ((k:ENNReal)*μ (sα k))^2*ν (sβ k) :=
   (lintegral_mono fun b=>by
    by_cases hb : b∈sβ k
    · rw [Set.indicator_of_mem hb]; exact pow_le_pow_left' (by simpa [hb] using hbd b) 2
    ·
     rw [Set.indicator_of_notMem hb]
     have : ∫⁻ a,g_k k a b ∂μ=0:=le_antisymm (by simpa [hb] using hbd b) z64
     rw [this,zero_pow (by norm_num)]).trans_eq
    (lintegral_indicator_const (measurableSet_spanningSets ν k) _)
  exact (hbd_sq.trans_lt (z30 (ENNReal.pow_lt_top (z30 (ENNReal.natCast_lt_top k)
   (measure_spanningSets_lt_top μ k))) (measure_spanningSets_lt_top ν k))).ne
 have hL:(∫⁻ b,(∫⁻ a,g a b ∂μ)^2 ∂ν)^(1 / 2:ℝ) =
   ⨆ k,(∫⁻ b,(∫⁻ a,g_k k a b ∂μ)^2 ∂ν)^(1 / 2:ℝ):=by
  have hsup1 (b:β):(∫⁻ a,g a b ∂μ)=⨆ k,∫⁻ a,g_k k a b ∂μ:=by
   conv_lhs=>rw [show g=fun a b=>⨆ k,g_k k a b from funext fun a=>funext fun b=>(hgk_sup a b).symm]
   exact lintegral_iSup (fun k=>(hgk_m k).comp (measurable_id.prodMk z39)) (fun k₁ k₂ hk a=>hgk_mono hk a b)
  have hsup2:∫⁻ b,(∫⁻ a,g a b ∂μ)^2 ∂ν=⨆ k,∫⁻ b,(∫⁻ a,g_k k a b ∂μ)^2 ∂ν:=by
   have hsq_sup (b:β):(⨆ k,∫⁻ a,g_k k a b ∂μ)^2=⨆ k,(∫⁻ a,g_k k a b ∂μ)^2:=by
    refine le_antisymm ?_ (iSup_le fun k=>pow_le_pow_left' (le_iSup (fun k=>∫⁻ a,g_k k a b ∂μ) k) 2)
    rw [sq,ENNReal.iSup_mul]
    refine iSup_le fun k₁=>?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun k₂=>?_
    let k:=max k₁ k₂
    have hm:∀ i j,i ≤ j→∫⁻ a,g_k i a b ∂μ ≤ ∫⁻ a,g_k j a b ∂μ :=
     fun _ _ hij=>lintegral_mono fun a=>hgk_mono hij a b
    exact (mul_le_mul' (hm k₁ k (le_max_left _ _)) (hm k₂ k (le_max_right _ _))).trans
     (by rw [← sq]; exact le_iSup (fun j=>(∫⁻ a,g_k j a b ∂μ)^2) k)
   simp_rw [hsup1,hsq_sup]
   exact lintegral_iSup (fun k=>((hgk_m k).lintegral_prod_left').pow_const 2)
    (fun k₁ k₂ hk b=>pow_le_pow_left' (lintegral_mono fun a=>hgk_mono hk a b) 2)
  rw [hsup2]
  have ht1:Tendsto (fun k=>(∫⁻ b,(∫⁻ a,g_k k a b ∂μ)^2 ∂ν)^(1 / 2:ℝ)) atTop
    (𝓝 ((⨆ k,∫⁻ b,(∫⁻ a,g_k k a b ∂μ)^2 ∂ν)^(1 / 2:ℝ))) :=
   (ENNReal.continuous_rpow_const (y:=(1 / 2:ℝ))).continuousAt.tendsto.comp
    (tendsto_atTop_iSup fun k₁ k₂ hk=>lintegral_mono fun b=>pow_le_pow_left' (lintegral_mono fun a=>hgk_mono hk a b) 2)
  exact tendsto_nhds_unique ht1 (tendsto_atTop_iSup fun k₁ k₂ hk =>
   ENNReal.rpow_le_rpow (lintegral_mono fun b=>pow_le_pow_left' (lintegral_mono fun a=>hgk_mono hk a b) 2) (by norm_num))
 rw [hL]
 exact iSup_le fun k=>(hfin (g_k k) (hgk_m k) (hgk_lt k)).trans
  (lintegral_mono fun a=>ENNReal.rpow_le_rpow
   (lintegral_mono fun b=>pow_le_pow_left' (hgk_sup a b ▸ le_iSup (fun j=>g_k j a b) k) 2) (by norm_num))
lemma p95 {K f:E3 → ENNReal} (hK:Measurable K) (hf:Measurable f) :
  ∫⁻ z:E3,(∫⁻ w:E3,K (z - w)*f w)^4 ≤
   (∫⁻ u:E3,K u^(4 / 3:ℝ))^3*(∫⁻ w:E3,f w^2)^2:=by
 have hpt (z:E3):(∫⁻ w:E3,K (z - w)*f w)^4 ≤
   (∫⁻ w:E3,K (z - w)^(4 / 3:ℝ)*f w^2)*(∫⁻ w:E3,f w^2) *
    (∫⁻ u:E3,K u^(4 / 3:ℝ))^2:=by
  have hK_z:Measurable (fun w:E3=>K (z - w)):=hK.comp (z39.sub measurable_id)
  have hsplit (w:E3):K (z - w)*f w =
    ((K (z - w)^(4 / 3:ℝ)*f w^2)^(1 / 2:ℝ)*f w)^(1 / 2:ℝ) *
     (K (z - w)^(4 / 3:ℝ))^(1 / 2:ℝ):=by
   rw [z33 _ _ (by norm_num),
     ← z31,show (1 / 2:ℝ)*(1 / 2:ℝ)=1 / 4 by norm_num,
     z33 _ _ (by norm_num),
     ← z31,show (4 / 3:ℝ)*(1 / 4:ℝ)=1 / 3 by norm_num,
     ← z29 (f w) 2,← z31,show ((2:ℕ):ℝ)*(1 / 4:ℝ)=1 / 2 by norm_num,
     ← z31,show (4 / 3:ℝ)*(1 / 2:ℝ)=2 / 3 by norm_num]
   calc
    K (z - w)*f w=(K (z - w)^(1 / 3:ℝ)*K (z - w)^(2 / 3:ℝ)) *
       (f w^(1 / 2:ℝ)*f w^(1 / 2:ℝ)):=by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    _=_:=by ring
  have hcs1:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
   (f:=fun w=>((K (z - w)^(4 / 3:ℝ)*f w^2)^(1 / 2:ℝ)*f w)^(1 / 2:ℝ))
   (g:=fun w=>(K (z - w)^(4 / 3:ℝ))^(1 / 2:ℝ))
   ((((hK_z.pow_const (4 / 3:ℝ)).mul (hf.pow_const 2)).pow_const (1 / 2:ℝ)).mul hf |>.pow_const (1 / 2:ℝ)).aemeasurable
   ((hK_z.pow_const (4 / 3:ℝ)).pow_const (1 / 2:ℝ)).aemeasurable
  simp only [Pi.mul_apply,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,z29] at hcs1
  have hcs2:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
   (f:=fun w=>(K (z - w)^(4 / 3:ℝ)*f w^2)^(1 / 2:ℝ)) (g:=f)
   (((hK_z.pow_const (4 / 3:ℝ)).mul (hf.pow_const 2)).pow_const (1 / 2:ℝ)).aemeasurable hf.aemeasurable
  simp only [Pi.mul_apply,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,z29] at hcs2
  have h1:(∫⁻ w,K (z - w)*f w) ≤
    (∫⁻ w,(K (z - w)^(4 / 3:ℝ)*f w^2)^(1 / 2:ℝ)*f w)^(1 / 2:ℝ) *
     (∫⁻ w,K (z - w)^(4 / 3:ℝ))^(1 / 2:ℝ):=by
   refine (z47 hsplit).le.trans (hcs1.trans_eq ?_)
   congr 1
   ·
    congr 1; exact z47 fun w=>by
     rw [← z29,← z31]; norm_num
   ·
    congr 1; exact z47 fun w=>by
     rw [← z29,← z31]; norm_num
  have h2:∫⁻ w,(K (z - w)^(4 / 3:ℝ)*f w^2)^(1 / 2:ℝ)*f w ≤
    (∫⁻ w,K (z - w)^(4 / 3:ℝ)*f w^2)^(1 / 2:ℝ)*(∫⁻ w,f w^2)^(1 / 2:ℝ):=by
   refine hcs2.trans_eq ?_
   congr 1; congr 1; exact z47 fun w=>by
    rw [← z29,← z31]; norm_num
  have htr:∫⁻ w,K (z - w)^(4 / 3:ℝ)=∫⁻ u,K u^(4 / 3:ℝ):=by
   rw [← (measurePreserving_add_left volume z).lintegral_comp_emb (measurableEmbedding_addLeft z),
     ← (Measure.measurePreserving_neg volume).lintegral_comp_emb (Homeomorph.neg E3).measurableEmbedding]
   exact z47 fun w=>by congr 2; abel
  have hsq4 (x:ENNReal) (p:ℝ):(x^p)^4=x^(4*p):=by
   rw [← z29,← z31]; push_cast; ring_nf
  calc
   (∫⁻ w,K (z - w)*f w)^4
   _ ≤ ((∫⁻ w,(K (z - w)^(4 / 3:ℝ)*f w^2)^(1 / 2:ℝ)*f w)^(1 / 2:ℝ) *
      (∫⁻ u,K u^(4 / 3:ℝ))^(1 / 2:ℝ))^4:=by
     rw [← htr]; exact pow_le_pow_left' h1 4
   _=(∫⁻ w,(K (z - w)^(4 / 3:ℝ)*f w^2)^(1 / 2:ℝ)*f w)^2 *
      (∫⁻ u,K u^(4 / 3:ℝ))^2:=by
     rw [mul_pow,hsq4,hsq4]; norm_num
   _ ≤ ((∫⁻ w,K (z - w)^(4 / 3:ℝ)*f w^2)^(1 / 2:ℝ)*(∫⁻ w,f w^2)^(1 / 2:ℝ))^2 *
      (∫⁻ u,K u^(4 / 3:ℝ))^2 :=
     z35 (pow_le_pow_left' h2 2) z64
   _=_:=by
     rw [mul_pow,← z29,← z31,← z29,← z31]; norm_num
 calc
  ∫⁻ z:E3,(∫⁻ w:E3,K (z - w)*f w)^4
  _ ≤ ∫⁻ z:E3,(∫⁻ w:E3,K (z - w)^(4 / 3:ℝ)*f w^2) *
     ((∫⁻ w:E3,f w^2)*(∫⁻ u:E3,K u^(4 / 3:ℝ))^2) :=
    lintegral_mono fun z=>(hpt z).trans_eq (by ring)
  _=(∫⁻ z:E3,∫⁻ w:E3,K (z - w)^(4 / 3:ℝ)*f w^2) *
     ((∫⁻ w:E3,f w^2)*(∫⁻ u:E3,K u^(4 / 3:ℝ))^2) :=
    lintegral_mul_const _ (((hK.comp (z42.sub z43)).pow_const _).mul
     ((hf.comp z43).pow_const 2)).lintegral_prod_right'
  _=(∫⁻ w:E3,∫⁻ z:E3,K (z - w)^(4 / 3:ℝ)*f w^2) *
     ((∫⁻ w:E3,f w^2)*(∫⁻ u:E3,K u^(4 / 3:ℝ))^2):=by
    rw [lintegral_lintegral_swap (((hK.comp (z42.sub z43)).pow_const _).mul
     ((hf.comp z43).pow_const 2)).aemeasurable]
  _=(∫⁻ u:E3,K u^(4 / 3:ℝ))^3*(∫⁻ w:E3,f w^2)^2:=by
    have hinner (w:E3):∫⁻ z:E3,K (z - w)^(4 / 3:ℝ)*f w^2 =
      (∫⁻ u:E3,K u^(4 / 3:ℝ))*f w^2:=by
     rw [lintegral_mul_const _ (f:=fun z:E3=>K (z - w)^(4 / 3:ℝ))
        ((hK.comp (measurable_id.sub z39)).pow_const _),
       (measurePreserving_sub_right volume w).lintegral_comp_emb (measurableEmbedding_subRight w)
        (fun u:E3=>K u^(4 / 3:ℝ))]
    simp_rw [hinner]
    rw [lintegral_const_mul _ (hf.pow_const 2)]; ring
lemma p59 {K f:E3 → ENNReal} (hK:Measurable K) (hf:Measurable f) (ξ : E3) :
  ∫⁻ w:E3,K (ξ - w)*f w ≤
   (∫⁻ u:E3,K u^(4 / 3:ℝ))^(3 / 4:ℝ)*(∫⁻ w:E3,f w^4)^(1 / 4:ℝ):=by
 have hpq:Real.HolderConjugate (4 / 3:ℝ) 4:=by
  rw [Real.holderConjugate_iff]; norm_num
 have hcs:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
  (f:=fun w=>K (ξ - w)) (g:=f)
  (hK.comp (z39.sub measurable_id)).aemeasurable hf.aemeasurable
 have htr:∫⁻ w:E3,K (ξ - w)^(4 / 3:ℝ)=∫⁻ u:E3,K u^(4 / 3:ℝ):=by
  rw [← (measurePreserving_add_left volume ξ).lintegral_comp_emb (measurableEmbedding_addLeft ξ),
    ← (Measure.measurePreserving_neg volume).lintegral_comp_emb (Homeomorph.neg E3).measurableEmbedding]
  exact z47 fun w=>by congr 2; abel
 rw [htr,show (1:ℝ) / (4 / 3:ℝ)=3 / 4 by norm_num] at hcs
 have h4:(∫⁻ w:E3,f w^(4:ℝ))=∫⁻ w:E3,f w^4 :=
  z47 fun w=>by rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,z29]
 rw [h4] at hcs; exact hcs
lemma p142 {τ : ℝ} (hτ : 0 < τ) (y z w:E3) :
  |p259 τ (z - w) - p259 τ (y - w)| ≤
   ‖z - y‖*∫ θ in Set.Icc (0:ℝ) 1,∑ a:Fin 3,|p253 τ a (y+θ • (z - y) - w)| := by
 let γ (θ : ℝ):E3:=y+θ • (z - y) - w
 have hd (θ : ℝ):HasDerivAt (fun s:ℝ=>p259 τ (γ s))
   (∑ a:Fin 3,(z - y).ofLp a*p253 τ a (γ θ)) θ:=by
  have hg (a:Fin 3):HasDerivAt (fun s:ℝ=>p258 τ ((γ s).ofLp a))
    ((z - y).ofLp a*p252 τ ((γ θ).ofLp a)) θ:=by
   have hc:HasDerivAt (fun s:ℝ=>(γ s).ofLp a) ((z - y).ofLp a) θ:=by
    have h:=(((hasDerivAt_id θ).mul_const ((z - y).ofLp a)).const_add (y.ofLp a)).sub_const (w.ofLp a)
    exact h.congr_deriv (by ring) |> fun h'=>by
     simpa only [γ,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,one_mul,id_eq] using h'
   exact ((p130 hτ ((γ θ).ofLp a)).comp θ hc).congr_deriv (mul_comm _ _)
  have hprod_eq:(fun s:ℝ=>p259 τ (γ s)) =
    fun s=>p258 τ ((γ s).ofLp 0)*(p258 τ ((γ s).ofLp 1)*p258 τ ((γ s).ofLp 2)):=by
   funext s; unfold p259; rw [Fin.prod_univ_three]; ring
  rw [hprod_eq]
  refine ((hg 0).mul ((hg 1).mul (hg 2))).congr_deriv ?_
  have hd_a (a:Fin 3):p253 τ a (γ θ)=p252 τ ((γ θ).ofLp a)*∏ b∈Finset.univ.erase a,p258 τ ((γ θ).ofLp b):=by
   unfold p253 p259
   rw [← z22 Finset.univ (fun b=>p258 τ ((γ θ).ofLp b)) (z21 a)]
   unfold p252; ring
  rw [Fin.sum_univ_three,hd_a 0,hd_a 1,hd_a 2,
    show (Finset.univ:Finset (Fin 3)).erase 0={1,2} by decide,Finset.prod_pair (by decide),
    show (Finset.univ:Finset (Fin 3)).erase 1={0,2} by decide,Finset.prod_pair (by decide),
    show (Finset.univ:Finset (Fin 3)).erase 2={0,1} by decide,Finset.prod_pair (by decide)]
  dsimp only [Pi.mul_apply]; ring
 have hcont_d:Continuous (fun θ : ℝ=>∑ a:Fin 3,(z - y).ofLp a*p253 τ a (γ θ)) :=
  continuous_finsetSum _ fun a _=>z40.mul (by
   unfold p253
   exact ((((p215 a).comp (z40.add (continuous_id.smul z40) |>.sub z40)).div_const _).neg).mul
    (continuous_finsetProd _ fun b _=>by
     rw [show (fun θ : ℝ=>p258 τ ((γ θ).ofLp b))=fun θ=>(Real.sqrt (2*Real.pi*τ))⁻¹ *
      Real.exp (-((γ θ).ofLp b^2 / (2*τ))) from funext fun θ=>p113 hτ _]
     exact z40.mul (z15.comp
      ((((p215 b).comp (z40.add (continuous_id.smul z40) |>.sub z40)).pow 2).div_const _).neg)))
 have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
  (fun θ _=>hd θ) (hcont_d.intervalIntegrable 0 1)
 have hγ0:γ 0=y - w:=by simp [γ]
 have hγ1:γ 1=z - w:=by simp [γ]
 rw [hγ1,hγ0] at hftc
 rw [← hftc,intervalIntegral.integral_of_le (by norm_num:(0:ℝ) ≤ 1),← integral_Icc_eq_integral_Ioc]
 have hcont_r:Continuous (fun θ : ℝ=>∑ a:Fin 3,|p253 τ a (γ θ)|) :=
  continuous_finsetSum _ fun a _=>continuous_abs.comp (by
   unfold p253
   exact ((((p215 a).comp (z40.add (continuous_id.smul z40) |>.sub z40)).div_const _).neg).mul
    (continuous_finsetProd _ fun b _=>by
     rw [show (fun θ : ℝ=>p258 τ ((γ θ).ofLp b))=fun θ=>(Real.sqrt (2*Real.pi*τ))⁻¹ *
      Real.exp (-((γ θ).ofLp b^2 / (2*τ))) from funext fun θ=>p113 hτ _]
     exact z40.mul (z15.comp
      ((((p215 b).comp (z40.add (continuous_id.smul z40) |>.sub z40)).pow 2).div_const _).neg)))
 calc
  |∫ θ in Set.Icc (0:ℝ) 1,∑ a:Fin 3,(z - y).ofLp a*p253 τ a (γ θ)|
  _ ≤ ∫ θ in Set.Icc (0:ℝ) 1,|∑ a:Fin 3,(z - y).ofLp a*p253 τ a (γ θ)| := abs_integral_le_integral_abs
  _ ≤ ∫ θ in Set.Icc (0:ℝ) 1,‖z - y‖*∑ a:Fin 3,|p253 τ a (γ θ)| :=
   integral_mono (hcont_d.abs.integrableOn_Icc) ((hcont_r.const_mul ‖z - y‖).integrableOn_Icc) fun θ=>by
    rw [z24]
    exact (z20 _ _).trans (z19 fun a _=>by
     rw [abs_mul]; exact z35 (PiLp.norm_apply_le (z - y) a) (z63 _))
  _=‖z - y‖*∫ θ in Set.Icc (0:ℝ) 1,∑ a:Fin 3,|p253 τ a (γ θ)| := z46 _ _
lemma p111 {n:ℕ} {τ : ℝ} (_hτ : 0 < τ)
  {K:Conf n→ℝ} (hK_int:Integrable K) (hK_c:Continuous K) (hK_nn:∀ s,0 ≤ K s)
  {G:Conf n→ℂ} (hG:Measurable G) :
  (∫⁻ t:Conf n,(∫⁻ s:Conf n,ENNReal.ofReal (K (t - s))*‖G s‖ₑ)^2)^(1 / 2:ℝ) ≤
   ENNReal.ofReal (∫ s:Conf n,K s)*(∫⁻ s:Conf n,‖G s‖ₑ^2)^(1 / 2:ℝ):=by
 have h1:=p94 (μ:=(volume:Measure (Conf n))) (ν:=(volume:Measure (Conf n)))
  (g:=fun s t=>ENNReal.ofReal (K s)*‖G (t - s)‖ₑ)
  ((hK_c.measurable.ennreal_ofReal.comp z42).mul (hG.comp (z43.sub z42)).enorm)
 have hchg (t:Conf n):(∫⁻ s:Conf n,ENNReal.ofReal (K (t - s))*‖G s‖ₑ) =
   ∫⁻ s:Conf n,ENNReal.ofReal (K s)*‖G (t - s)‖ₑ:=by
  rw [← (measurePreserving_add_left volume t).lintegral_comp_emb (measurableEmbedding_addLeft t),
    ← (p28 n).lintegral_comp_emb (Homeomorph.neg (Conf n)).measurableEmbedding]
  exact z47 fun s=>by rw [show t - (t+-s)=s by abel,show t+-s=t - s by abel]
 simp_rw [hchg]
 refine h1.trans_eq ?_
 have hinner (s:Conf n):(∫⁻ t:Conf n,(ENNReal.ofReal (K s)*‖G (t - s)‖ₑ)^2)^(1 / 2:ℝ) =
   ENNReal.ofReal (K s)*(∫⁻ u:Conf n,‖G u‖ₑ^2)^(1 / 2:ℝ):=by
  simp_rw [mul_pow]
  rw [z41 _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne,
    (measurePreserving_sub_right volume s).lintegral_comp_emb (measurableEmbedding_subRight s)
     (fun u:Conf n=>‖G u‖ₑ^2),
    z33 _ _ (by norm_num),← z29,← z31,
    show ((2:ℕ):ℝ)*(1 / 2:ℝ)=1 by norm_num,z57]
 simp_rw [hinner]
 rw [lintegral_mul_const _ (f:=fun s=>ENNReal.ofReal (K s)) hK_c.measurable.ennreal_ofReal,
   ← z37 hK_int (z11 hK_nn)]
lemma p126 {n:ℕ} {α : Type*} [MeasurableSpace α]
  {f:α → E3} {g:α → Conf n} (hf:Measurable f) (hg:Measurable g) :
  Measurable (fun x=>Fin.cons (α:=fun _:Fin (n+1)=>E3) (f x) (g x)) :=
 measurable_pi_lambda _ fun j=>Fin.cases hf (fun k=>(measurable_pi_apply k).comp hg) j
lemma p127 {n:ℕ} {α : Type*} [TopologicalSpace α]
  {f:α → E3} {g:α → Conf n} (hf:Continuous f) (hg:Continuous g) :
  Continuous (fun x=>Fin.cons (α:=fun _:Fin (n+1)=>E3) (f x) (g x)) :=
 continuous_pi fun j=>Fin.cases hf (fun k=>(continuous_apply k).comp hg) j
lemma p96 {n:ℕ} {f:Conf (n+1) → ENNReal} (hf:Measurable f) :
  ∫⁻ x:Conf (n+1),f x=∫⁻ w:E3,∫⁻ s:Conf n,f (Fin.cons w s):=by
 let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>E3) 0
 have he:(fun p:E3 × Conf n=>Fin.cons p.1 p.2)=⇑e.symm :=
  funext fun p=>(Fin.insertNth_zero' p.1 p.2).symm
 have h1:=(split_config (n:=n)).lintegral_comp_emb (he ▸ e.symm.measurableEmbedding) f
 exact h1.symm.trans (lintegral_prod _ (hf.comp (p126 z42 z43)).aemeasurable)
lemma p72:Measurable (fun p:ℝ × E3=>p259 p.1 p.2):=by
 have hm:=(p8 (N:=1)).measurable.comp
  ((z42.prodMk (z39:Measurable fun _:ℝ × E3=>(0:Conf 1))).prodMk
   (measurable_pi_lambda _ fun _=>z43.neg))
 convert hm using 1; funext ⟨τ,x⟩
 change p259 τ x=p265 τ ((0:Conf 1) - fun _=>-x)
 rw [show (0:Conf 1) - (fun _=>-x)=fun _=>x by funext _; simp]; unfold p265; simp
lemma p60 (a:Fin 3):Measurable (fun p:ℝ × E3=>p253 p.1 a p.2):=by
 have hm:=(p7 (N:=1) 0 a).measurable.comp
  ((z42.prodMk (z39:Measurable fun _:ℝ × E3=>(0:Conf 1))).prodMk
   (measurable_pi_lambda _ fun _=>z43.neg))
 convert hm using 1; funext ⟨τ,x⟩
 change p253 τ a x=p260 τ 0 a ((0:Conf 1) - fun _=>-x)
 rw [show (0:Conf 1) - (fun _=>-x)=fun _=>x by funext _; simp]; unfold p260 p253 p265; simp
lemma p44 {n:ℕ} :
  Measurable (fun q:(ℝ × Conf n) × Conf n=>p265 q.1.1 (q.1.2 - q.2)) :=
 (p8 (N:=n)).measurable
lemma p202:Measurable K0e :=
 (((z15.comp continuous_neg).measurable.comp z43).mul
  (p72.comp (z43.prodMk z42))).ennreal_ofReal.lintegral_prod_right'
lemma p203:Measurable K1e :=
 (((z15.comp continuous_neg).measurable.comp z43).mul
  (z23 Finset.univ fun a _ =>
   (p60 a |>.comp (z43.prodMk z42)).abs)).ennreal_ofReal.lintegral_prod_right'
lemma p204:Measurable K2e :=
 ((((z15.comp continuous_neg).measurable.comp z43).mul
  (Real.continuous_sqrt.measurable.comp (z39.div (z39.mul z43)))).mul
  (p72.comp (z43.prodMk z42))).ennreal_ofReal.lintegral_prod_right'
lemma p36 {τ : ℝ} (hτ : 0 < τ) (y z w:E3) :
  Continuous (fun θ : ℝ=>∑ a:Fin 3,|p253 τ a (y+θ • (z - y) - w)|) :=
 continuous_finsetSum _ fun a _=>continuous_abs.comp (by
  unfold p253
  exact ((((p215 a).comp ((z40.add (continuous_id.smul z40)).sub z40)).div_const _).neg).mul
   (continuous_finsetProd _ fun b _=>by
    rw [show (fun θ : ℝ=>p258 τ ((y+θ • (z - y) - w).ofLp b)) =
     fun θ=>(Real.sqrt (2*Real.pi*τ))⁻¹*Real.exp (-((y+θ • (z - y) - w).ofLp b^2 / (2*τ)))
     from funext fun θ=>p113 hτ _]
    exact z40.mul (z15.comp
     ((((p215 b).comp ((z40.add (continuous_id.smul z40)).sub z40)).pow 2).div_const _).neg)))
lemma p143 {n:ℕ} {F₀ : Conf (n+1)→ℂ} (hF₀ : Measurable F₀)
  {k1:ℝ → E3→ℝ} {k2:ℝ → Conf n→ℝ} {I:ℝ→ℝ}
  (hk1_m:Measurable (Function.uncurry k1)) (hk1_nn:∀ τ,0 < τ→∀ x,0 ≤ k1 τ x)
  (hk2_m:Measurable (Function.uncurry k2))
  (hk2_int:∀ τ,0 < τ → Integrable (k2 τ))
  (hk2_c:∀ τ,0 < τ → Continuous (k2 τ))
  (hk2_nn:∀ τ,0 < τ→∀ s,0 ≤ k2 τ s)
  (hI_m:Measurable I)
  (hI_eq:∀ τ,0 < τ→∫ s:Conf n,k2 τ s=I τ)
  (_hI_nn:∀ τ,0 < τ→0 ≤ I τ)
  (z:E3) {f:Conf n → ENNReal}
  (hpt:∀ t:Conf n,f t ≤ ∫⁻ τ in Set.Ioi (0:ℝ),∫⁻ w:E3,
   ENNReal.ofReal (Real.exp (-τ)*k1 τ (z - w)) *
    ∫⁻ s:Conf n,ENNReal.ofReal (k2 τ (t - s))*‖F₀ (Fin.cons w s)‖ₑ) :
  (∫⁻ t:Conf n,f t^2)^(1 / 2:ℝ) ≤
   ∫⁻ w:E3,(∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*I τ*k1 τ (z - w))) *
    (∫⁻ s:Conf n,‖F₀ (Fin.cons w s)‖ₑ^2)^(1 / 2:ℝ):=by
 let h:E3 → ENNReal:=fun w=>(∫⁻ s:Conf n,‖F₀ (Fin.cons w s)‖ₑ^2)^(1 / 2:ℝ)
 have hm_int:Measurable (fun q:(ℝ × E3) × Conf n =>
   ∫⁻ s:Conf n,ENNReal.ofReal (k2 q.1.1 (q.2 - s))*‖F₀ (Fin.cons q.1.2 s)‖ₑ) :=
  (((hk2_m.comp ((z42.comp (z42.comp z42)).prodMk
   ((z43.comp z42).sub z43))).ennreal_ofReal).mul
   (hF₀.comp (p126 (z43.comp (z42.comp z42)) z43)).enorm).lintegral_prod_right'
 have hm_pair:Measurable (Function.uncurry fun p:ℝ × E3=>fun t:Conf n =>
   ENNReal.ofReal (Real.exp (-p.1)*k1 p.1 (z - p.2)) *
    ∫⁻ s:Conf n,ENNReal.ofReal (k2 p.1 (t - s))*‖F₀ (Fin.cons p.2 s)‖ₑ) :=
  ((((z15.comp continuous_neg).measurable.comp z42.fst).mul
   (hk1_m.comp (z42.fst.prodMk (z39.sub z42.snd)))).ennreal_ofReal).mul hm_int
 have hm_k1e:Measurable (fun p:ℝ × E3=>ENNReal.ofReal (Real.exp (-p.1)*I p.1*k1 p.1 (z - p.2))) :=
  (((z15.comp continuous_neg).measurable.comp z42).mul
   (hI_m.comp z42) |>.mul (hk1_m.comp (z42.prodMk (z39.sub z43)))).ennreal_ofReal
 have hh_m':Measurable h :=
  ((hF₀.comp (p126 z42 z43)).enorm.pow_const 2).lintegral_prod_right'.pow_const _
 let μp:Measure (ℝ × E3):=(volume.restrict (Set.Ioi (0:ℝ))).prod volume
 calc
  (∫⁻ t:Conf n,f t^2)^(1 / 2:ℝ)
  _ ≤ (∫⁻ t:Conf n,(∫⁻ p:ℝ × E3,
     ENNReal.ofReal (Real.exp (-p.1)*k1 p.1 (z - p.2)) *
      (∫⁻ s:Conf n,ENNReal.ofReal (k2 p.1 (t - s))*‖F₀ (Fin.cons p.2 s)‖ₑ) ∂μp)^2)^(1 / 2:ℝ) :=
    ENNReal.rpow_le_rpow (lintegral_mono fun t=>pow_le_pow_left' ((hpt t).trans_eq
     (lintegral_prod (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)
      (f:=fun p:ℝ × E3=>ENNReal.ofReal (Real.exp (-p.1)*k1 p.1 (z - p.2)) *
       ∫⁻ s:Conf n,ENNReal.ofReal (k2 p.1 (t - s))*‖F₀ (Fin.cons p.2 s)‖ₑ)
      (hm_pair.comp (measurable_id.prodMk z39)).aemeasurable).symm) 2) (by norm_num)
  _ ≤ ∫⁻ p:ℝ × E3,(∫⁻ t:Conf n,
     (ENNReal.ofReal (Real.exp (-p.1)*k1 p.1 (z - p.2)) *
      ∫⁻ s:Conf n,ENNReal.ofReal (k2 p.1 (t - s))*‖F₀ (Fin.cons p.2 s)‖ₑ)^2)^(1 / 2:ℝ) ∂μp :=
    p94 hm_pair
  _ ≤ ∫⁻ p:ℝ × E3,ENNReal.ofReal (Real.exp (-p.1)*I p.1*k1 p.1 (z - p.2))*h p.2 ∂μp:=by
    rw [lintegral_prod (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)
       (f:=fun p:ℝ × E3=>(∫⁻ t:Conf n,
        (ENNReal.ofReal (Real.exp (-p.1)*k1 p.1 (z - p.2)) *
         ∫⁻ s:Conf n,ENNReal.ofReal (k2 p.1 (t - s))*‖F₀ (Fin.cons p.2 s)‖ₑ)^2)^(1 / 2:ℝ))
       (((hm_pair.pow_const 2).lintegral_prod_right').pow_const _).aemeasurable,
      lintegral_prod (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)
       (f:=fun p:ℝ × E3=>ENNReal.ofReal (Real.exp (-p.1)*I p.1*k1 p.1 (z - p.2))*h p.2)
       (hm_k1e.mul (hh_m'.comp z43)).aemeasurable]
    refine setLIntegral_mono' z45 fun τ hτ=>lintegral_mono fun w=>?_
    simp_rw [mul_pow]
    rw [z41 _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne,
      z33 _ _ (by norm_num),← z29,← z31,
      show ((2:ℕ):ℝ)*(1 / 2:ℝ)=1 by norm_num,z57]
    exact (z34 ((p111 hτ (hk2_int τ hτ) (hk2_c τ hτ)
     (hk2_nn τ hτ) (hF₀.comp (p126 z39 measurable_id))).trans_eq
     (by
      rw [hI_eq τ hτ])) z64).trans_eq (by
      rw [← mul_assoc,← z25 (z65 (z17 _).le (hk1_nn τ hτ _))]
      congr 2; ring)
  _=∫⁻ w:E3,(∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)*I τ*k1 τ (z - w)))*h w:=by
    rw [lintegral_prod_symm (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)
       (f:=fun p:ℝ × E3=>ENNReal.ofReal (Real.exp (-p.1)*I p.1*k1 p.1 (z - p.2))*h p.2)
       (hm_k1e.mul (hh_m'.comp z43)).aemeasurable]
    exact z47 fun w=>lintegral_mul_const
     (μ:=volume.restrict (Set.Ioi (0:ℝ))) (h w)
     (f:=fun τ : ℝ=>ENNReal.ofReal (Real.exp (-τ)*I τ*k1 τ (z - w)))
     (hm_k1e.comp (measurable_id.prodMk z39))
lemma p112 {n:ℕ} {f₁ f₂ : Conf n → ENNReal}
  (hm₁ : Measurable f₁) (hm₂ : Measurable f₂) :
  (∫⁻ t,(f₁ t+f₂ t)^2)^(1 / 2:ℝ) ≤
   (∫⁻ t,f₁ t^2)^(1 / 2:ℝ)+(∫⁻ t,f₂ t^2)^(1 / 2:ℝ):=by
 let g:Bool → Conf n → ENNReal:=fun b t=>if b then f₁ t else f₂ t
 have hm_g:Measurable (Function.uncurry g) :=
  Measurable.ite (measurableSet_eq_fun z42 z39)
   (hm₁.comp z43) (hm₂.comp z43)
 simpa [g,lintegral_fintype,add_comm] using
  p94 (μ:=Measure.count) (ν:=volume) (g:=g) hm_g
lemma p37 {n:ℕ} {ι : Type*} [DecidableEq ι]
  (S:Finset ι) {f:ι → Conf n → ENNReal} (hf:∀ i,Measurable (f i)) :
  (∫⁻ t,(∑ i∈S,f i t)^2)^(1 / 2:ℝ) ≤ ∑ i∈S,(∫⁻ t,f i t^2)^(1 / 2:ℝ):=by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert i S hi ih =>
  simp_rw [Finset.sum_insert hi]
  exact (p112 (hf i) (z23 S fun j _=>hf j)).trans (add_le_add le_rfl ih)
lemma p73 {n:ℕ} {F₀ : Conf (n+1)→ℂ} (hF₀_m:Measurable F₀)
  (hF₀_L2:MemLp F₀ 2)
  (hm_k_sub:Measurable (fun p:ℝ × Conf n=>p265 p.1 p.2))
  (hmoll_int_L2:∀ z:E3,(∫⁻ t:Conf n,
   (∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F₀ (Fin.cons z t)‖ₑ)^2)^(1 / 2:ℝ) ≤
   ∫⁻ w:E3,K0e (z - w)*(∫⁻ s:Conf n,‖F₀ (Fin.cons w s)‖ₑ^2)^(1 / 2:ℝ))
  (hA₀_lt:(∫⁻ u:E3,K0e u^(4 / 3:ℝ))^(3 / 4:ℝ) *
   (∫⁻ w:E3,((∫⁻ s:Conf n,‖F₀ (Fin.cons w s)‖ₑ^2)^(1 / 2:ℝ))^4)^(1 / 4:ℝ) < ⊤)
  (z₁ z₂ : E3) :
  (∫⁻ t:Conf n,‖p245 F₀ (Fin.cons z₁ t) - p245 F₀ (Fin.cons z₂ t)‖ₑ^2)^(1 / 2:ℝ) ≤
   ENNReal.ofReal ‖z₁ - z₂‖ *
    ((∫⁻ u:E3,K1e u^(4 / 3:ℝ))^(3 / 4:ℝ) *
     (∫⁻ w:E3,((∫⁻ s:Conf n,‖F₀ (Fin.cons w s)‖ₑ^2)^(1 / 2:ℝ))^4)^(1 / 4:ℝ)):=by
 let h:E3 → ENNReal:=fun w=>(∫⁻ s:Conf n,‖F₀ (Fin.cons w s)‖ₑ^2)^(1 / 2:ℝ)
 have hh_m:Measurable h :=
  ((hF₀_m.comp (p126 z42 z43)).enorm.pow_const 2).lintegral_prod_right'.pow_const _
 have hcons_sub (z w:E3) (t s:Conf n) :
   Fin.cons (α:=fun _:Fin (n+1)=>E3) z t - Fin.cons w s=Fin.cons (z - w) (t - s):=by
  funext j; refine Fin.cases ?_ ?_ j <;> simp
 have hsm_m:=p4 hF₀_L2
 have hres_int_ae (z:E3):∀ᵐ t:Conf n,
   IntegrableOn (fun τ : ℝ=>(Real.exp (-τ):ℂ)*p254 τ F₀ (Fin.cons z t)) (Set.Ioi 0):=by
  have hsq_lt:∫⁻ t:Conf n,
    (∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F₀ (Fin.cons z t)‖ₑ)^2 < ⊤:=by
   have:=pow_le_pow_left' ((hmoll_int_L2 z).trans (p59 p202 hh_m z)) 2
   rw [← z29,← z31,show (1 / 2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,z57] at this
   exact this.trans_lt (ENNReal.pow_lt_top hA₀_lt)
  have hae_fin:∀ᵐ t:Conf n,
    (∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F₀ (Fin.cons z t)‖ₑ)^2 < ⊤ :=
   ae_lt_top ((((z15.comp continuous_neg).measurable.ennreal_ofReal.comp z43).mul
    (hsm_m.measurable.comp (z43.prodMk
     (p126 z39 z42))).enorm).lintegral_prod_right'.pow_const 2) hsq_lt.ne
  filter_upwards [hae_fin] with t ht
  refine ⟨(((z13.comp (z15.comp continuous_neg)).stronglyMeasurable.comp_measurable measurable_id).mul
   (hsm_m.comp_measurable (measurable_id.prodMk z39))).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hlt:∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F₀ (Fin.cons z t)‖ₑ < ⊤:=by
   by_contra h; rw [not_lt,top_le_iff] at h; simp [h] at ht
  exact (z47 fun τ=>by
   rw [enorm_mul,← ofReal_norm (Complex.ofReal _),z14,
     z16 (z17 _).le]).trans_lt hlt
 let μp:Measure ((ℝ × E3) × ℝ):=((volume.restrict (Set.Ioi (0:ℝ))).prod volume).prod (volume.restrict (Set.Icc (0:ℝ) 1))
 let g_lip (p:(ℝ × E3) × ℝ) (t:Conf n):ENNReal :=
  ENNReal.ofReal (Real.exp (-p.1.1)*∑ a:Fin 3,|p253 p.1.1 a (z₂+p.2 • (z₁ - z₂) - p.1.2)|) *
   ∫⁻ s:Conf n,ENNReal.ofReal (p265 p.1.1 (t - s))*‖F₀ (Fin.cons p.1.2 s)‖ₑ
 have hm_int_lip:Measurable (fun q:((ℝ × E3) × ℝ) × Conf n =>
   ∫⁻ s:Conf n,ENNReal.ofReal (p265 q.1.1.1 (q.2 - s))*‖F₀ (Fin.cons q.1.1.2 s)‖ₑ) :=
  (((hm_k_sub.comp ((z42.comp (z42.comp (z42.comp z42))).prodMk
   ((z43.comp z42).sub z43))).ennreal_ofReal).mul
   (hF₀_m.comp (p126 (z43.comp (z42.comp (z42.comp z42)))
    z43)).enorm).lintegral_prod_right'
 have hτ_m:Measurable (fun q:((ℝ × E3) × ℝ) × Conf n=>q.1.1.1) :=
  z42.comp (z42.comp z42)
 have hw_m:Measurable (fun q:((ℝ × E3) × ℝ) × Conf n=>q.1.1.2) :=
  z43.comp (z42.comp z42)
 have hθ_m:Measurable (fun q:((ℝ × E3) × ℝ) × Conf n=>q.1.2) :=
  z43.comp z42
 have harg_m:Measurable (fun q:((ℝ × E3) × ℝ) × Conf n=>z₂+q.1.2 • (z₁ - z₂) - q.1.1.2) :=
  (z39.add (hθ_m.smul_const (z₁ - z₂))).sub hw_m
 have hm_lip:Measurable (Function.uncurry g_lip) :=
  (((z15.comp continuous_neg).measurable.comp hτ_m).mul
   (z23 Finset.univ fun a _ =>
    ((p60 a).comp (hτ_m.prodMk harg_m)).abs)).ennreal_ofReal.mul
  hm_int_lip
 have hpt:∀ᵐ t:Conf n,‖p245 F₀ (Fin.cons z₁ t) - p245 F₀ (Fin.cons z₂ t)‖ₑ ≤
   ENNReal.ofReal ‖z₁ - z₂‖*∫⁻ p,g_lip p t ∂μp:=by
  filter_upwards [hres_int_ae z₁,hres_int_ae z₂] with t h1 h2
  calc
   ‖p245 F₀ (Fin.cons z₁ t) - p245 F₀ (Fin.cons z₂ t)‖ₑ
   _ ≤ ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ)) *
      ‖p254 τ F₀ (Fin.cons z₁ t) - p254 τ F₀ (Fin.cons z₂ t)‖ₑ:=by
     unfold p245; rw [← integral_sub h1 h2]
     exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun τ=>by
      rw [← mul_sub,enorm_mul,← ofReal_norm (Complex.ofReal _),z14,
        z16 (z17 _).le])
   _ ≤ ∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*∫⁻ w:E3,
      ENNReal.ofReal |p259 τ (z₁ - w) - p259 τ (z₂ - w)| *
       ∫⁻ s:Conf n,ENNReal.ofReal (p265 τ (t - s))*‖F₀ (Fin.cons w s)‖ₑ:=by
     refine setLIntegral_mono' z45 fun τ hτ=>z34 ?_ z64
     unfold p254
     rw [← integral_sub (p52 hτ hF₀_L2 _) (p52 hτ hF₀_L2 _)]
     refine (enorm_integral_le_lintegral_enorm _).trans ?_
     have hm_diff:Measurable (fun x:Conf (n+1) =>
       ‖(p265 τ (Fin.cons z₁ t - x):ℂ)*F₀ x - (p265 τ (Fin.cons z₂ t - x):ℂ)*F₀ x‖ₑ):=by
      have hm0:Measurable (fun x:Conf (n+1) =>
        ENNReal.ofReal |p265 τ (Fin.cons z₁ t - x) - p265 τ (Fin.cons z₂ t - x)| * ‖F₀ x‖ₑ) :=
       ((((p146 τ).measurable.comp (z39.sub measurable_id)).sub
        ((p146 τ).measurable.comp (z39.sub measurable_id))).abs.ennreal_ofReal).mul hF₀_m.enorm
      convert hm0 using 1; funext x
      rw [← sub_mul,enorm_mul,← Complex.ofReal_sub,← ofReal_norm,z14,Real.norm_eq_abs]
     rw [p96 hm_diff]
     refine lintegral_mono fun w=>?_
     rw [← z41 _ _ z26]
     exact lintegral_mono fun s=>by
      rw [← sub_mul,enorm_mul,← Complex.ofReal_sub,← ofReal_norm,z14,Real.norm_eq_abs,
        hcons_sub,hcons_sub,p233,p233,← sub_mul,abs_mul,z62 (p216 hτ _),
        z25 (z63 _),mul_assoc]
   _ ≤ ENNReal.ofReal ‖z₁ - z₂‖*∫⁻ p,g_lip p t ∂μp:=by
     have hgl_t:Measurable (fun p:(ℝ × E3) × ℝ=>g_lip p t) :=
      hm_lip.comp (measurable_id.prodMk (z39:Measurable fun _:(ℝ × E3) × ℝ=>t))
     have hstepA:∫⁻ p,g_lip p t ∂μp=∫⁻ q:ℝ × E3,(∫⁻ θ in Set.Icc (0:ℝ) 1,g_lip (q,θ) t)
       ∂((volume.restrict (Set.Ioi (0:ℝ))).prod volume) :=
      lintegral_prod (μ:=(volume.restrict (Set.Ioi (0:ℝ))).prod volume)
       (ν:=volume.restrict (Set.Icc (0:ℝ) 1)) (fun p=>g_lip p t) hgl_t.aemeasurable
     have hstepB:∫⁻ q:ℝ × E3,(∫⁻ θ in Set.Icc (0:ℝ) 1,g_lip (q,θ) t)
       ∂((volume.restrict (Set.Ioi (0:ℝ))).prod volume) =
       ∫⁻ τ in Set.Ioi (0:ℝ),∫⁻ w:E3,∫⁻ θ in Set.Icc (0:ℝ) 1,g_lip ((τ,w),θ) t :=
      lintegral_prod (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)
       (fun q:ℝ × E3=>∫⁻ θ in Set.Icc (0:ℝ) 1,g_lip (q,θ) t)
       hgl_t.lintegral_prod_right'.aemeasurable
     rw [hstepA,hstepB,← z41 _ _ z26]
     refine setLIntegral_mono' z45 fun τ hτ=>?_
     rw [← z41 _ _ z26,← z41 _ _ z26]
     refine lintegral_mono fun w=>?_
     have hcont_r:=p36 hτ z₂ z₁ w
     have hftc':ENNReal.ofReal |p259 τ (z₁ - w) - p259 τ (z₂ - w)| ≤
       ENNReal.ofReal ‖z₁ - z₂‖*∫⁻ θ in Set.Icc (0:ℝ) 1,
        ENNReal.ofReal (∑ a:Fin 3,|p253 τ a (z₂+θ • (z₁ - z₂) - w)|) :=
      (z28 (p142 hτ z₂ z₁ w)).trans_eq (by
       rw [z25 (z48 _),
         z37 hcont_r.integrableOn_Icc
          (z11 fun _=>Finset.sum_nonneg fun _ _=>z63 _)])
     calc
      ENNReal.ofReal (Real.exp (-τ)) *
        (ENNReal.ofReal |p259 τ (z₁ - w) - p259 τ (z₂ - w)| * _)
      _ ≤ ENNReal.ofReal (Real.exp (-τ)) *
         ((ENNReal.ofReal ‖z₁ - z₂‖*∫⁻ θ in Set.Icc (0:ℝ) 1,
          ENNReal.ofReal (∑ a:Fin 3,|p253 τ a (z₂+θ • (z₁ - z₂) - w)|))*_) :=
        z34 (z35 hftc' z64) z64
      _=ENNReal.ofReal ‖z₁ - z₂‖*∫⁻ θ in Set.Icc (0:ℝ) 1,g_lip ((τ,w),θ) t:=by
        rw [mul_assoc (ENNReal.ofReal ‖z₁ - z₂‖),mul_left_comm (ENNReal.ofReal (Real.exp (-τ)))]
        congr 1; rw [← lintegral_mul_const _ hcont_r.measurable.ennreal_ofReal,
         ← z41 _ _ z26]
        exact z47 fun θ=>by
         dsimp only [g_lip]; rw [z25 (z17 _).le,mul_assoc]
 calc
  (∫⁻ t:Conf n,‖p245 F₀ (Fin.cons z₁ t) - p245 F₀ (Fin.cons z₂ t)‖ₑ^2)^(1 / 2:ℝ)
  _ ≤ (∫⁻ t:Conf n,(ENNReal.ofReal ‖z₁ - z₂‖*∫⁻ p,g_lip p t ∂μp)^2)^(1 / 2:ℝ) :=
    ENNReal.rpow_le_rpow (lintegral_mono_ae (hpt.mono fun t ht=>pow_le_pow_left' ht 2)) (by norm_num)
  _=ENNReal.ofReal ‖z₁ - z₂‖*(∫⁻ t:Conf n,(∫⁻ p,g_lip p t ∂μp)^2)^(1 / 2:ℝ):=by
    simp_rw [mul_pow]
    rw [z41 _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne,
      z33 _ _ (by norm_num),← z29,← z31,
      show ((2:ℕ):ℝ)*(1 / 2:ℝ)=1 by norm_num,z57]
  _ ≤ ENNReal.ofReal ‖z₁ - z₂‖*∫⁻ p,(∫⁻ t:Conf n,g_lip p t^2)^(1 / 2:ℝ) ∂μp :=
    z34 (p94 hm_lip) z64
  _ ≤ ENNReal.ofReal ‖z₁ - z₂‖ *
     ((∫⁻ u:E3,K1e u^(4 / 3:ℝ))^(3 / 4:ℝ)*(∫⁻ w:E3,h w^4)^(1 / 4:ℝ)):=by
    refine z34 ?_ z64
    rw [lintegral_prod_symm (μ:=(volume.restrict (Set.Ioi (0:ℝ))).prod volume)
       (ν:=volume.restrict (Set.Icc (0:ℝ) 1))
       (f:=fun p=>(∫⁻ t:Conf n,g_lip p t^2)^(1 / 2:ℝ))
       (((hm_lip.pow_const 2).lintegral_prod_right').pow_const _).aemeasurable]
    let A1r:ENNReal:=(∫⁻ u:E3,K1e u^(4 / 3:ℝ))^(3 / 4:ℝ)*(∫⁻ w:E3,h w^4)^(1 / 4:ℝ)
    refine (setLIntegral_mono' measurableSet_Icc (g:=fun _=>A1r) fun θ _=>?_).trans_eq
     (by rw [setLIntegral_const,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one])
    refine (?_:∫⁻ q:ℝ × E3,(∫⁻ t:Conf n,g_lip (q,θ) t^2)^(1 / 2:ℝ)
      ∂((volume.restrict (Set.Ioi (0:ℝ))).prod volume) ≤
     ∫⁻ w:E3,K1e (z₂+θ • (z₁ - z₂) - w)*h w).trans
     (p59 p203 hh_m (z₂+θ • (z₁ - z₂)))
    have hm_gθ : Measurable (fun q:ℝ × E3=>(∫⁻ t:Conf n,g_lip (q,θ) t^2)^(1 / 2:ℝ)) :=
     (((hm_lip.pow_const 2).lintegral_prod_right').pow_const _).comp (measurable_id.prodMk z39)
    have hm_kθ : Measurable (fun q:ℝ × E3 =>
      ENNReal.ofReal (Real.exp (-q.1)*∑ a:Fin 3,|p253 q.1 a (z₂+θ • (z₁ - z₂) - q.2)|)) :=
     (((z15.comp continuous_neg).measurable.comp z42).mul
      (z23 Finset.univ fun a _ =>
       ((p60 a).comp
        (z42.prodMk (z39.sub z43))).abs)).ennreal_ofReal
    calc
     _ ≤ ∫⁻ q:ℝ × E3,ENNReal.ofReal (Real.exp (-q.1)*∑ a:Fin 3,
        |p253 q.1 a (z₂+θ • (z₁ - z₂) - q.2)|)*h q.2
        ∂((volume.restrict (Set.Ioi (0:ℝ))).prod volume):=by
       rw [lintegral_prod (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)
          (fun q:ℝ × E3=>(∫⁻ t:Conf n,g_lip (q,θ) t^2)^(1 / 2:ℝ)) hm_gθ.aemeasurable,
         lintegral_prod (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)
          (fun q:ℝ × E3=>ENNReal.ofReal (Real.exp (-q.1)*∑ a:Fin 3,
           |p253 q.1 a (z₂+θ • (z₁ - z₂) - q.2)|)*h q.2)
          (hm_kθ.mul (hh_m.comp z43)).aemeasurable]
       refine setLIntegral_mono' z45 fun τ hτ=>lintegral_mono fun w=>?_
       dsimp [g_lip]; simp_rw [mul_pow]
       rw [z41 _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne,
         z33 _ _ (by norm_num),← z29,← z31,
         show ((2:ℕ):ℝ)*(1 / 2:ℝ)=1 by norm_num,z57]
       exact z34 ((p111 hτ (p145 hτ) (p146 τ)
        (p216 hτ) (hF₀_m.comp (p126 z39 measurable_id))).trans_eq
        (by rw [p187 hτ,ENNReal.ofReal_one,one_mul]; rfl)) z64
     _=∫⁻ w:E3,K1e (z₂+θ • (z₁ - z₂) - w)*h w:=by
       rw [lintegral_prod_symm (μ:=volume.restrict (Set.Ioi (0:ℝ))) (ν:=volume)
          (fun q:ℝ × E3=>ENNReal.ofReal (Real.exp (-q.1)*∑ a:Fin 3,
           |p253 q.1 a (z₂+θ • (z₁ - z₂) - q.2)|)*h q.2)
          (hm_kθ.mul (hh_m.comp z43)).aemeasurable]
       exact z47 fun w=>lintegral_mul_const
        (μ:=volume.restrict (Set.Ioi (0:ℝ))) (h w)
        (f:=fun τ : ℝ=>ENNReal.ofReal (Real.exp (-τ)*∑ a:Fin 3,|p253 τ a (z₂+θ • (z₁ - z₂) - w)|))
        (hm_kθ.comp (measurable_id.prodMk z39))
lemma p50 {M n:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  (φ : Conf (n+1)→ℂ) (hcont:Continuous φ) (y:E3)
  {F₀ : Conf (n+1)→ℂ} (hF₀_L2:MemLp F₀ 2)
  {A₀ A₁ : ENNReal} (hA₀_lt:A₀ < ⊤) (hA₁_lt:A₁ < ⊤)
  (hu_eq:(fun x=>(Real.exp (-p251 Z R x):ℂ)*φ x) =ᵐ[volume] p245 F₀)
  (hv_unif:∀ z:E3,(∫⁻ t:Conf n,‖p245 F₀ (Fin.cons z t)‖ₑ^2)^(1 / 2:ℝ) ≤ A₀)
  (hv_lip:∀ z₁ z₂ : E3,
   (∫⁻ t:Conf n,‖p245 F₀ (Fin.cons z₁ t) - p245 F₀ (Fin.cons z₂ t)‖ₑ^2)^(1 / 2:ℝ) ≤
    ENNReal.ofReal ‖z₁ - z₂‖*A₁) :
  ∃ C:ℝ,0 ≤ C ∧ ∀ z:E3,dist z y ≤ 2 →
   let u:=fun t:Conf n=>φ (Fin.cons z t) - φ (Fin.cons y t)
   MemLp u 2 ∧ (∫ t,‖u t‖^2) ≤ C*dist z y^2:=by
 let N:=n+1
 set f₀:=p251 Z R
 set u:=fun x:Conf N=>(Real.exp (-f₀ x):ℂ)*φ x
 let M_f:ℝ:=Real.exp (p219 Z N)
 let L_f:ℝ:=M_f*p211 Z N
 let C_lip:ℝ:=2*(M_f^2*A₁.toReal^2+L_f^2*A₀.toReal^2)
 refine ⟨C_lip,z65 (by norm_num) (add_nonneg (z65 (z49 _) (z49 _)) (z65 (z49 _) (z49 _))),fun z _=>?_⟩
 have hS_ae:∀ᵐ w:E3,∀ᵐ t:Conf n,u (Fin.cons w t)=p245 F₀ (Fin.cons w t) :=
  Measure.ae_ae_of_ae_prod (split_config (n:=n).quasiMeasurePreserving.ae hu_eq)
 have hgood (w₁ w₂ : E3)
   (hw₁ : ∀ᵐ t:Conf n,u (Fin.cons w₁ t)=p245 F₀ (Fin.cons w₁ t))
   (hw₂ : ∀ᵐ t:Conf n,u (Fin.cons w₂ t)=p245 F₀ (Fin.cons w₂ t)) :
   ∫⁻ t:Conf n,‖φ (Fin.cons w₁ t) - φ (Fin.cons w₂ t)‖ₑ^2 ≤
    ENNReal.ofReal (C_lip*dist w₁ w₂^2):=by
  have hpt:∀ᵐ t:Conf n,‖φ (Fin.cons w₁ t) - φ (Fin.cons w₂ t)‖ₑ^2 ≤
    ENNReal.ofReal (2*M_f^2)*‖p245 F₀ (Fin.cons w₁ t) - p245 F₀ (Fin.cons w₂ t)‖ₑ^2 +
    ENNReal.ofReal (2*L_f^2*dist w₁ w₂^2)*‖p245 F₀ (Fin.cons w₂ t)‖ₑ^2:=by
   filter_upwards [hw₁,hw₂] with t ht₁ ht₂
   have hψ_eq (w:E3):φ (Fin.cons w t)=(Real.exp (f₀ (Fin.cons w t)):ℂ)*u (Fin.cons w t):=by
    dsimp [u]; rw [← mul_assoc,← Complex.ofReal_mul,← z52,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
   rw [hψ_eq w₁,hψ_eq w₂,ht₁,ht₂,
     show (Real.exp (f₀ (Fin.cons w₁ t)):ℂ)*p245 F₀ (Fin.cons w₁ t) -
      (Real.exp (f₀ (Fin.cons w₂ t)):ℂ)*p245 F₀ (Fin.cons w₂ t) =
      (Real.exp (f₀ (Fin.cons w₁ t)):ℂ)*(p245 F₀ (Fin.cons w₁ t) - p245 F₀ (Fin.cons w₂ t)) +
      ((Real.exp (f₀ (Fin.cons w₁ t)) - Real.exp (f₀ (Fin.cons w₂ t)):ℝ):ℂ)*p245 F₀ (Fin.cons w₂ t) by push_cast; ring]
   have he1:Real.exp (f₀ (Fin.cons w₁ t)) ≤ M_f :=
    Real.exp_le_exp.mpr (abs_le.mp (p178 Z R (Fin.cons w₁ t))).2
   have he2:|Real.exp (f₀ (Fin.cons w₁ t)) - Real.exp (f₀ (Fin.cons w₂ t))| ≤ L_f*dist w₁ w₂:=by
    have hmv:|Real.exp (f₀ (Fin.cons w₁ t)) - Real.exp (f₀ (Fin.cons w₂ t))| ≤
      M_f * |f₀ (Fin.cons w₁ t) - f₀ (Fin.cons w₂ t)| := by
     have ha:=(abs_le.mp (p178 Z R (Fin.cons w₁ t))).2
     have hb:=(abs_le.mp (p178 Z R (Fin.cons w₂ t))).2
     have hexp_mv {a b:ℝ} (hab:a ≤ b) (hbM:b ≤ p219 Z N) :
       |Real.exp a - Real.exp b| ≤ M_f * |a - b| := by
      have:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=Real.exp) (f':=Real.exp)
       (s:=Set.Icc a b) (C:=M_f) (fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt)
       (fun x hx=>by rw [z16 (z17 x).le]; exact Real.exp_le_exp.mpr (hx.2.trans hbM))
       (convex_Icc _ _) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
      simpa [Real.norm_eq_abs,abs_sub_comm] using this
     rcases le_total (f₀ (Fin.cons w₁ t)) (f₀ (Fin.cons w₂ t)) with h | h
     · exact hexp_mv h hb
     · rw [abs_sub_comm,abs_sub_comm (f₀ _)]; exact hexp_mv h ha
    have hlip_f:=p29 Z R 0 (Fin.cons w₂ t) w₁
    have hupd:Function.update (Fin.cons w₂ t:Conf (n+1)) 0 w₁=Fin.cons w₁ t:=by
     funext j; exact Fin.cases (by simp) (fun _=>by simp) j
    rw [hupd,Fin.cons_zero] at hlip_f
    rw [dist_eq_norm]
    exact hmv.trans (by dsimp [L_f]; nlinarith [z17 (p219 Z N)])
   have hnorm:‖(Real.exp (f₀ (Fin.cons w₁ t)):ℂ)*(p245 F₀ (Fin.cons w₁ t) - p245 F₀ (Fin.cons w₂ t)) +
      ((Real.exp (f₀ (Fin.cons w₁ t)) - Real.exp (f₀ (Fin.cons w₂ t)):ℝ):ℂ)*p245 F₀ (Fin.cons w₂ t)‖ ≤
     M_f*‖p245 F₀ (Fin.cons w₁ t) - p245 F₀ (Fin.cons w₂ t)‖ +
     L_f*dist w₁ w₂*‖p245 F₀ (Fin.cons w₂ t)‖ :=
    (norm_add_le _ _).trans (add_le_add
     (by
       rw [norm_mul,z14,z16 (z17 _).le]
       exact z35 he1 (z48 _))
     (by
       rw [norm_mul,z14,Real.norm_eq_abs]
       exact z35 he2 (z48 _)))
   have hM_nn0:0 ≤ 2*M_f^2:=z65 (by norm_num) (z49 _)
   have hL_nn0:0 ≤ 2*L_f^2*dist w₁ w₂^2:=z65 (z65 (by norm_num) (z49 _)) (z49 _)
   rw [← ofReal_norm,← z32 (z48 _)]
   have hsq_le:(M_f*‖p245 F₀ (Fin.cons w₁ t) - p245 F₀ (Fin.cons w₂ t)‖ +
     L_f*dist w₁ w₂*‖p245 F₀ (Fin.cons w₂ t)‖)^2 ≤
     2*M_f^2*‖p245 F₀ (Fin.cons w₁ t) - p245 F₀ (Fin.cons w₂ t)‖^2 +
     2*L_f^2*dist w₁ w₂^2*‖p245 F₀ (Fin.cons w₂ t)‖^2:=by
    nlinarith [z49 (M_f*‖p245 F₀ (Fin.cons w₁ t) - p245 F₀ (Fin.cons w₂ t)‖ -
     L_f*dist w₁ w₂*‖p245 F₀ (Fin.cons w₂ t)‖)]
   exact (z28 ((pow_le_pow_left₀ (z48 _) hnorm 2).trans hsq_le)).trans_eq (by
    rw [ENNReal.ofReal_add (z65 hM_nn0 (z49 _)) (z65 hL_nn0 (z49 _)),
      z25 hM_nn0,z25 hL_nn0,
      z32 (z48 (p245 F₀ (Fin.cons w₁ t) - p245 F₀ (Fin.cons w₂ t))),
      z32 (z48 (p245 F₀ (Fin.cons w₂ t))),
      ofReal_norm,ofReal_norm])
  have hsq_bd {g:Conf n → ENNReal} {B:ENNReal} (h:(∫⁻ t,g t^2)^(1 / 2:ℝ) ≤ B) :
    ∫⁻ t,g t^2 ≤ B^2:=by
   have:=pow_le_pow_left' h 2
   rwa [← z29,← z31,show (1 / 2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,z57] at this
  have hres_m (w:E3):Measurable (fun t:Conf n=>p245 F₀ (Fin.cons w t)) :=
   (((z13.comp (z15.comp continuous_neg)).stronglyMeasurable.comp_measurable z42).mul
    (p4 hF₀_L2)).integral_prod_left'.measurable.comp
    (p126 z39 measurable_id)
  have hM_nn:0 ≤ 2*M_f^2:=z65 (by norm_num) (z49 _)
  have hL_nn:0 ≤ 2*L_f^2*dist w₁ w₂^2:=z65 (z65 (by norm_num) (z49 _)) (z49 _)
  have hm_t1:Measurable (fun t:Conf n=>ENNReal.ofReal (2*M_f^2)*‖p245 F₀ (Fin.cons w₁ t) - p245 F₀ (Fin.cons w₂ t)‖ₑ^2) :=
   (((hres_m w₁).sub (hres_m w₂)).enorm.pow_const 2).const_mul _
  calc
   ∫⁻ t:Conf n,‖φ (Fin.cons w₁ t) - φ (Fin.cons w₂ t)‖ₑ^2
   _ ≤ ENNReal.ofReal (2*M_f^2)*(∫⁻ t:Conf n,‖p245 F₀ (Fin.cons w₁ t) - p245 F₀ (Fin.cons w₂ t)‖ₑ^2) +
     ENNReal.ofReal (2*L_f^2*dist w₁ w₂^2)*(∫⁻ t:Conf n,‖p245 F₀ (Fin.cons w₂ t)‖ₑ^2):=by
    refine (lintegral_mono_ae hpt).trans_eq ?_
    rw [lintegral_add_left' hm_t1.aemeasurable,
      z41 _ _ z26,
      z41 _ _ z26]
   _ ≤ ENNReal.ofReal (2*M_f^2)*(ENNReal.ofReal ‖w₁ - w₂‖*A₁)^2 +
     ENNReal.ofReal (2*L_f^2*dist w₁ w₂^2)*A₀^2 :=
    add_le_add (z34 (hsq_bd (hv_lip w₁ w₂)) z64)
     (z34 (hsq_bd (hv_unif w₂)) z64)
   _=ENNReal.ofReal (C_lip*dist w₁ w₂^2):=by
    rw [mul_pow,← z32 (z48 _),← dist_eq_norm,
      show A₀=ENNReal.ofReal A₀.toReal from (ENNReal.ofReal_toReal hA₀_lt.ne).symm,
      show A₁=ENNReal.ofReal A₁.toReal from (ENNReal.ofReal_toReal hA₁_lt.ne).symm,
      ← z32 ENNReal.toReal_nonneg,← z32 ENNReal.toReal_nonneg,
      ← z25 (z49 _),← z25 hM_nn,
      ← z25 hL_nn,
      ← ENNReal.ofReal_add (z65 hM_nn (z65 (z49 _) (z49 _)))
       (z65 hL_nn (z49 _))]
    congr 1; dsimp [C_lip]; ring
 have hex_seq (x:E3):∃ seq:ℕ → E3,Tendsto seq atTop (𝓝 x) ∧
   ∀ k,∀ᵐ t:Conf n,u (Fin.cons (seq k) t)=p245 F₀ (Fin.cons (seq k) t):=by
  have hmem (k:ℕ):∃ w∈Metric.ball x (1 / ((k:ℝ)+1)),
    ∀ᵐ t:Conf n,u (Fin.cons w t)=p245 F₀ (Fin.cons w t) :=
   Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume x (div_pos one_pos (by linarith [Nat.cast_nonneg (α:=ℝ) k]))).ne'
    (ae_restrict_of_ae hS_ae)
  choose seq hball hgood_k using hmem
  exact ⟨seq,Metric.tendsto_atTop.mpr fun ε hε=>by
   obtain ⟨K,hK⟩:=Filter.eventually_atTop.mp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (gt_mem_nhds hε))
   exact ⟨K,fun k hk=>(Metric.mem_ball.mp (hball k)).trans (hK k hk)⟩,hgood_k⟩
 obtain ⟨zk,hzk_lim,hzk_g⟩:=hex_seq z
 obtain ⟨yk,hyk_lim,hyk_g⟩:=hex_seq y
 have hfatou:∫⁻ t:Conf n,‖φ (Fin.cons z t) - φ (Fin.cons y t)‖ₑ^2 ≤
   ENNReal.ofReal (C_lip*dist z y^2):=by
  have hpt_lim (t:Conf n):Tendsto
    (fun k:ℕ=>‖φ (Fin.cons (zk k) t) - φ (Fin.cons (yk k) t)‖ₑ^2)
    atTop (𝓝 (‖φ (Fin.cons z t) - φ (Fin.cons y t)‖ₑ^2)):=by
   have hreal:Tendsto (fun k:ℕ=>‖φ (Fin.cons (zk k) t) - φ (Fin.cons (yk k) t)‖^2)
     atTop (𝓝 (‖φ (Fin.cons z t) - φ (Fin.cons y t)‖^2)) :=
    (((hcont.continuousAt.tendsto.comp ((p127 continuous_id z40).continuousAt.tendsto.comp hzk_lim)).sub
     (hcont.continuousAt.tendsto.comp ((p127 continuous_id z40).continuousAt.tendsto.comp hyk_lim))).norm).pow 2
   simpa only [Function.comp_def,z32 (z48 _),ofReal_norm] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hlim_r:Tendsto (fun k:ℕ=>ENNReal.ofReal (C_lip*dist (zk k) (yk k)^2))
    atTop (𝓝 (ENNReal.ofReal (C_lip*dist z y^2))) :=
   ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hzk_lim.dist hyk_lim).pow 2).const_mul C_lip)
  calc
   ∫⁻ t:Conf n,‖φ (Fin.cons z t) - φ (Fin.cons y t)‖ₑ^2
   _=∫⁻ t:Conf n,Filter.liminf (fun k=>‖φ (Fin.cons (zk k) t) - φ (Fin.cons (yk k) t)‖ₑ^2) atTop :=
     z47 fun t=>(hpt_lim t).liminf_eq.symm
   _ ≤ Filter.liminf (fun k=>∫⁻ t:Conf n,‖φ (Fin.cons (zk k) t) - φ (Fin.cons (yk k) t)‖ₑ^2) atTop :=
     lintegral_liminf_le fun k=>((hcont.comp (p127 z40 continuous_id)).sub
      (hcont.comp (p127 z40 continuous_id))).measurable.enorm.pow_const 2
   _ ≤ Filter.liminf (fun k=>ENNReal.ofReal (C_lip*dist (zk k) (yk k)^2)) atTop :=
     Filter.liminf_le_liminf (z11 fun k=>hgood (zk k) (yk k) (hzk_g k) (hyk_g k))
   _=ENNReal.ofReal (C_lip*dist z y^2):=hlim_r.liminf_eq
 have hcont_u:Continuous (fun t:Conf n=>φ (Fin.cons z t) - φ (Fin.cons y t)) :=
  (hcont.comp (p127 z40 continuous_id)).sub
   (hcont.comp (p127 z40 continuous_id))
 have hmem_u:MemLp (fun t:Conf n=>φ (Fin.cons z t) - φ (Fin.cons y t)) 2 :=
  p9 hcont_u.aestronglyMeasurable (hfatou.trans_lt ENNReal.ofReal_lt_top)
 refine ⟨hmem_u,?_⟩
 have hsq_eq:ENNReal.ofReal (∫ t:Conf n,‖φ (Fin.cons z t) - φ (Fin.cons y t)‖^2) =
   ∫⁻ t:Conf n,‖φ (Fin.cons z t) - φ (Fin.cons y t)‖ₑ^2:=by
  rw [z37 ((memLp_two_iff_integrable_sq_norm hmem_u.aestronglyMeasurable).mp hmem_u)
   (z11 fun _=>z49 _)]
  exact z47 fun t=>by rw [← ofReal_norm,z32 (z48 _)]
 rw [← hsq_eq] at hfatou
 exact (ENNReal.ofReal_le_ofReal_iff (z65
  (z65 (by norm_num) (add_nonneg (z65 (z49 _) (z49 _)) (z65 (z49 _) (z49 _))))
  (z49 _))).mp hfatou
lemma ground_state_lipschitz_L2 {M n:ℕ} (Z:Fin M→ℕ) (R:Fin M → E3)
  (ψ : (Fin (n+1) → Fin 2) → Conf (n+1)→ℂ)
  (hgs:IsGroundState (fun x=>-∑ k:Fin M,(Z k:ℝ) / dist x (R k)) ψ)
  (hcont:∀ s,Continuous (ψ s)) (y:E3) (s₀ : Fin (n+1) → Fin 2) :
  ∃ C:ℝ,0 ≤ C ∧ ∀ z:E3,dist z y ≤ 2 →
   let u:=fun t:Conf n=>ψ s₀ (Fin.cons z t) - ψ s₀ (Fin.cons y t)
   MemLp u 2 ∧ (∫ t,‖u t‖^2) ≤ C*dist z y^2:=by
 let N:=n+1
 obtain ⟨g,hg_mem,hg⟩:=hgs.1.1.2
 have hjp:=p160 Z R hgs hg_mem hg s₀
 set f₀:=p251 Z R; set df₀:=p244 Z R
 set u:=fun x:Conf N=>(Real.exp (-f₀ x):ℂ)*ψ s₀ x
 set du:=fun i a (x:Conf N)=>(Real.exp (-f₀ x):ℂ)*(g s₀ i a x - (df₀ i a x:ℂ)*ψ s₀ x)
 set E:=energy (fun x=>-∑ k:Fin M,(Z k:ℝ) / dist x (R k)) ψ
 set c₀:=fun x:Conf N=>1+E+(1 / 2:ℝ)*∑ i:Fin N,∑ a:Fin 3,df₀ i a x^2 - Wbdd Z R x
 set F:=fun x:Conf N=>(∑ i:Fin N,∑ a:Fin 3,(df₀ i a x:ℂ)*du i a x)+(c₀ x:ℂ)*u x
 obtain ⟨hu_mem,hdu_mem,hdu_w,hF_mem,hupde⟩:=hjp
 have hdiff_uniq:=p125 (hu_mem.sub (p184 hF_mem))
  (fun i a=>(hdu_mem i a).sub (p161 i a hF_mem))
  (fun i a η hη hη_cs=>by
   have h1:=hdu_w i a η hη hη_cs; have h2:=p70 hF_mem i a η hη hη_cs
   have hφ:=p162 hη.continuous hη_cs
   have hdφ:=p162 (p128 hη (dir i a)) (p6 hη_cs (dir i a))
   have hi_u:Integrable (fun x=>u x*(fderiv ℝ η x (dir i a):ℂ)):=hu_mem.integrable_mul hdφ
   have hi_r:Integrable (fun x=>p245 F x*(fderiv ℝ η x (dir i a):ℂ)):=(p184 hF_mem).integrable_mul hdφ
   have heq1:∫ x,((u - p245 F) x)*(fderiv ℝ η x (dir i a):ℂ) =
     (∫ x,u x*(fderiv ℝ η x (dir i a):ℂ)) - ∫ x,p245 F x*(fderiv ℝ η x (dir i a):ℂ):=by
    rw [← integral_sub hi_u hi_r]; exact z36 (z11 fun _=>by dsimp only [Pi.sub_apply]; ring)
   have heq2:∫ x,((du i a - p237 i a F) x)*(η x:ℂ) =
     (∫ x,du i a x*(η x:ℂ)) - ∫ x,p237 i a F x*(η x:ℂ):=by
    have hia:Integrable (fun x=>du i a x*(η x:ℂ)):=(hdu_mem i a).integrable_mul hφ
    have hib:Integrable (fun x=>p237 i a F x*(η x:ℂ)):=(p161 i a hF_mem).integrable_mul hφ
    rw [← integral_sub hia hib]
    exact z36 (z11 fun _=>by dsimp only [Pi.sub_apply]; ring)
   have heq1':∫ x,((u - p245 F) x)*(fderiv ℝ η x (dir i a):ℂ)=_:=heq1
   rw [heq1',heq2,h1,h2]; ring)
  (fun η hη hη_cs=>by
   have h1:=hupde η hη hη_cs; have h2:=p124 hF_mem η hη hη_cs
   have hφ:=p162 hη.continuous hη_cs
   have hdφ (i:Fin N) (a:Fin 3) :=
    p162 (p128 hη (dir i a)) (p6 hη_cs (dir i a))
   have hsub_d (i:Fin N) (a:Fin 3) :
     ∫ x,(du i a x - p237 i a F x)*(fderiv ℝ η x (dir i a):ℂ) =
     (∫ x,du i a x*(fderiv ℝ η x (dir i a):ℂ)) -
      ∫ x,p237 i a F x*(fderiv ℝ η x (dir i a):ℂ):=by
    have hi1:Integrable (fun x=>du i a x*(fderiv ℝ η x (dir i a):ℂ)) :=
     (hdu_mem i a).integrable_mul (hdφ i a)
    have hi2:Integrable (fun x=>p237 i a F x*(fderiv ℝ η x (dir i a):ℂ)) :=
     (p161 i a hF_mem).integrable_mul (hdφ i a)
    rw [← integral_sub hi1 hi2]
    exact z36 (z11 fun _=>by ring)
   have hsub_0:∫ x,(u x - p245 F x)*(η x:ℂ) =
     (∫ x,u x*(η x:ℂ)) - ∫ x,p245 F x*(η x:ℂ):=by
    have hi1:Integrable (fun x=>u x*(η x:ℂ)):=hu_mem.integrable_mul hφ
    have hi2:Integrable (fun x=>p245 F x*(η x:ℂ)):=(p184 hF_mem).integrable_mul hφ
    rw [← integral_sub hi1 hi2]
    exact z36 (z11 fun _=>by ring)
   have hsub_d' (i:Fin N) (a:Fin 3) :
     ∫ x,((du i a - p237 i a F) x)*(fderiv ℝ η x (dir i a):ℂ) =
     (∫ x,du i a x*(fderiv ℝ η x (dir i a):ℂ)) -
      ∫ x,p237 i a F x*(fderiv ℝ η x (dir i a):ℂ):=hsub_d i a
   have hsub_0':∫ x,((u - p245 F) x)*(η x:ℂ) =
     (∫ x,u x*(η x:ℂ)) - ∫ x,p245 F x*(η x:ℂ):=hsub_0
   change ((1 / 2:ℂ)*∑ i:Fin N,∑ a:Fin 3,∫ x,((du i a - p237 i a F) x)*(fderiv ℝ η x (dir i a):ℂ)) +
    ∫ x,((u - p245 F) x)*(η x:ℂ)=0
   simp_rw [hsub_d',hsub_0',Finset.sum_sub_distrib]; linear_combination h1 - h2)
 have hu_eq:u =ᵐ[volume] p245 F:=by filter_upwards [hdiff_uniq.1] with x hx; exact sub_eq_zero.mp hx
 have hdu_eq (i:Fin N) (a:Fin 3):du i a =ᵐ[volume] p237 i a F:=by
  filter_upwards [hdiff_uniq.2 i a] with x hx; exact sub_eq_zero.mp hx
 let F₀ : Conf N→ℂ:=hF_mem.aestronglyMeasurable.mk F
 have hF₀_m:Measurable F₀:=hF_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
 have hF_ae:F =ᵐ[volume] F₀:=hF_mem.aestronglyMeasurable.ae_eq_mk
 have hF₀_L2:MemLp F₀ 2:=p9 hF₀_m.aestronglyMeasurable
  ((lintegral_congr_ae (hF_ae.symm.mono fun x hx=>by dsimp only; rw [hx])).trans_lt (p57 hF_mem))
 have hres_eq_F0 (x:Conf N):p245 F x=p245 F₀ x :=
  setIntegral_congr_fun z45 fun τ _=>by
   congr 1; exact z36 (hF_ae.mono fun _ hy=>by dsimp only; rw [hy])
 have hdres_eq_F0 (i:Fin N) (a:Fin 3) (x:Conf N):p237 i a F x=p237 i a F₀ x :=
  setIntegral_congr_fun z45 fun τ _=>by
   congr 1; exact z36 (hF_ae.mono fun _ hy=>by dsimp only; rw [hy])
 let h:E3 → ENNReal:=fun w=>(∫⁻ t:Conf n,‖F₀ (Fin.cons w t)‖ₑ^2)^(1 / 2:ℝ)
 have hh_m:Measurable h :=
  ((hF₀_m.comp (p126 z42 z43)).enorm.pow_const 2).lintegral_prod_right'.pow_const _
 have hh_L2:∫⁻ w:E3,h w^2 < ⊤:=by
  have heq:∫⁻ w:E3,h w^2=∫⁻ x:Conf N,‖F₀ x‖ₑ^2:=by
   rw [p96 (hF₀_m.enorm.pow_const 2)]
   exact z47 fun w=>by dsimp [h]; rw [← z29,← z31]; norm_num
  rw [heq]; exact (lintegral_congr_ae (hF_ae.symm.mono fun _ hx=>by dsimp only; rw [hx])).trans_lt (p57 hF_mem)
 have hcons_sub (z w:E3) (t s:Conf n) :
   Fin.cons (α:=fun _:Fin (n+1)=>E3) z t - Fin.cons w s=Fin.cons (z - w) (t - s):=by
  funext j; refine Fin.cases ?_ ?_ j <;> simp
 have hsplit_moll (z:E3) (t:Conf n) {τ : ℝ} (hτ : 0 < τ) :
   ‖p254 τ F₀ (Fin.cons z t)‖ₑ ≤ ∫⁻ w:E3,ENNReal.ofReal (p259 τ (z - w)) *
    ∫⁻ s:Conf n,ENNReal.ofReal (p265 τ (t - s))*‖F₀ (Fin.cons w s)‖ₑ:=by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hm_integrand:Measurable (fun x:Conf N=>‖(p265 τ (Fin.cons z t - x):ℂ)*F₀ x‖ₑ):=by
   have hm0:Measurable (fun x:Conf N=>ENNReal.ofReal (p265 τ (Fin.cons z t - x))*‖F₀ x‖ₑ) :=
    (((p146 τ).measurable.comp (z39.sub measurable_id)).ennreal_ofReal).mul hF₀_m.enorm
   convert hm0 using 1; funext x
   rw [enorm_mul,← ofReal_norm,z14,z16 (p216 hτ _)]
  rw [p96 hm_integrand]
  refine lintegral_mono fun w=>?_
  rw [← z41 _ _ z26]
  exact lintegral_mono fun s=>by
   rw [enorm_mul,← ofReal_norm,z14,z16 (p216 hτ _),
     hcons_sub,p233,z25 (p206 hτ _),mul_assoc]
 have hm_k_sub:Measurable (fun p:ℝ × Conf n=>p265 p.1 p.2):=by
  have hm:=(p8 (N:=n)).measurable.comp
   ((z42.prodMk (z39:Measurable fun _:ℝ × Conf n=>(0:Conf n))).prodMk z43.neg)
  convert hm using 1; funext ⟨τ,s⟩
  change p265 τ s=p265 τ ((0:Conf n) - -s); simp
 have hm_dk_sub (j:Fin n) (a:Fin 3):Measurable (fun p:ℝ × Conf n => |p260 p.1 j a p.2|):=by
  have hm:=((p7 (N:=n) j a).measurable.comp
   ((z42.prodMk (z39:Measurable fun _:ℝ × Conf n=>(0:Conf n))).prodMk z43.neg)).abs
  convert hm using 1; funext ⟨τ,s⟩
  change |p260 τ j a s| = |p260 τ j a ((0:Conf n) - -s)|; simp
 have hmoll_int_L2 (z:E3):(∫⁻ t:Conf n,
   (∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F₀ (Fin.cons z t)‖ₑ)^2)^(1 / 2:ℝ) ≤
   ∫⁻ w:E3,K0e (z - w)*h w:=by
  have hbd:=p143 hF₀_m (k1:=p259) (k2:=p265) (I:=fun _=>1)
   p72 (fun _ hτ _=>p206 hτ _) hm_k_sub
   (fun _ hτ=>p145 hτ) (fun τ _=>p146 τ) (fun _ hτ=>p216 hτ)
   z39 (fun _ hτ=>p187 hτ) (fun _ _=>zero_le_one) z
   (f:=fun t=>∫⁻ τ in Set.Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-τ))*‖p254 τ F₀ (Fin.cons z t)‖ₑ)
   (fun t=>setLIntegral_mono' z45 fun τ hτ =>
    (z34 (hsplit_moll z t hτ) z64).trans_eq (by
     rw [← z41 _ _ z26]
     exact z47 fun w=>by
      rw [z25 (z17 _).le,mul_assoc,
        ← z41 _ _ z26]))
  simpa only [K0e,mul_one] using hbd
 have hv_bd (z:E3):(∫⁻ t:Conf n,‖p245 F₀ (Fin.cons z t)‖ₑ^2)^(1 / 2:ℝ) ≤
   ∫⁻ w:E3,K0e (z - w)*h w :=
  (ENNReal.rpow_le_rpow (lintegral_mono fun t=>pow_le_pow_left' ((enorm_integral_le_lintegral_enorm _).trans
   (setLIntegral_mono' z45 fun τ _=>by
    rw [enorm_mul,← ofReal_norm (Complex.ofReal _),z14,
      z16 (z17 _).le])) 2) (by norm_num)).trans (hmoll_int_L2 z)
 have hdv0_bd (a:Fin 3) (z:E3):(∫⁻ t:Conf n,‖p237 0 a F₀ (Fin.cons z t)‖ₑ^2)^(1 / 2:ℝ) ≤
   ∫⁻ w:E3,K1e (z - w)*h w:=by
  have hbd:=p143 hF₀_m (k1:=fun τ x=>∑ b:Fin 3,|p253 τ b x|)
   (k2:=p265) (I:=fun _=>1)
   (z23 Finset.univ fun b _=>(p60 b).abs)
   (fun _ _ _=>Finset.sum_nonneg fun _ _=>z63 _) hm_k_sub
   (fun _ hτ=>p145 hτ) (fun τ _=>p146 τ) (fun _ hτ=>p216 hτ)
   z39 (fun _ hτ=>p187 hτ) (fun _ _=>zero_le_one) z
   (f:=fun t=>‖p237 0 a F₀ (Fin.cons z t)‖ₑ)
   (fun t=>(enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' z45 fun τ hτ=>by
    have hτp:0 < τ:=hτ
    rw [enorm_mul,← ofReal_norm (Complex.ofReal _),z14,z16 (z17 _).le]
    have hinner_le:‖p247 τ 0 a F₀ (Fin.cons z t)‖ₑ ≤
      ∫⁻ w:E3,ENNReal.ofReal (∑ b:Fin 3,|p253 τ b (z - w)|) *
       ∫⁻ s:Conf n,ENNReal.ofReal (p265 τ (t - s))*‖F₀ (Fin.cons w s)‖ₑ:=by
     refine (enorm_integral_le_lintegral_enorm _).trans ?_
     have hm_int0:Measurable (fun x:Conf N=>‖(p260 τ 0 a (Fin.cons z t - x):ℂ)*F₀ x‖ₑ):=by
      have hm0:Measurable (fun x:Conf N=>ENNReal.ofReal |p260 τ 0 a (Fin.cons z t - x)| * ‖F₀ x‖ₑ) :=
       ((p133 τ 0 a).abs.measurable.comp (z39.sub measurable_id)).ennreal_ofReal.mul hF₀_m.enorm
      convert hm0 using 1; funext x; rw [enorm_mul,← ofReal_norm,z14,Real.norm_eq_abs]
     rw [p96 hm_int0]
     refine lintegral_mono fun w=>?_
     rw [← z41 _ _ z26]
     exact lintegral_mono fun s=>by
      rw [enorm_mul,← ofReal_norm,z14,Real.norm_eq_abs,hcons_sub,
        show p260 τ 0 a (Fin.cons (z - w) (t - s))=p253 τ a (z - w)*p265 τ (t - s) by
         unfold p260 p253; rw [p233]; simp; ring,
        abs_mul,z62 (p216 hτp _),z25 (z63 _),mul_assoc]
      exact z35
       (z28 (Finset.single_le_sum (f:=fun b:Fin 3 => |p253 τ b (z - w)|)
        (fun _ _=>z63 _) (z21 a))) z64
    calc
     ENNReal.ofReal (Real.exp (-τ))*‖p247 τ 0 a F₀ (Fin.cons z t)‖ₑ
     _ ≤ ENNReal.ofReal (Real.exp (-τ))*∫⁻ w:E3,ENNReal.ofReal (∑ b:Fin 3,|p253 τ b (z - w)|) *
        ∫⁻ s:Conf n,ENNReal.ofReal (p265 τ (t - s))*‖F₀ (Fin.cons w s)‖ₑ :=
       z34 hinner_le z64
     _=∫⁻ w:E3,ENNReal.ofReal (Real.exp (-τ)*∑ b:Fin 3,|p253 τ b (z - w)|) *
        ∫⁻ s:Conf n,ENNReal.ofReal (p265 τ (t - s))*‖F₀ (Fin.cons w s)‖ₑ:=by
       rw [← z41 _ _ z26]
       exact z47 fun w=>by
        rw [z25 (z17 _).le,mul_assoc]))
  simpa only [K1e,mul_one] using hbd
 have hdvs_bd (j:Fin n) (a:Fin 3) (z:E3) :
   (∫⁻ t:Conf n,‖p237 j.succ a F₀ (Fin.cons z t)‖ₑ^2)^(1 / 2:ℝ) ≤
    ∫⁻ w:E3,K2e (z - w)*h w:=by
  have hbd:=p143 hF₀_m (k1:=p259)
   (k2:=fun τ s => |p260 τ j a s|) (I:=fun τ=>Real.sqrt (2 / (Real.pi*τ)))
   p72 (fun _ hτ _=>p206 hτ _) (hm_dk_sub j a)
   (fun _ hτ=>p74 hτ j a) (fun τ _=>(p133 τ j a).abs)
   (fun _ _ _=>z63 _)
   (Real.continuous_sqrt.measurable.comp (z39.div (z39.mul measurable_id)))
   (fun _ hτ=>p99 hτ j a)
   (fun _ _=>Real.sqrt_nonneg _) z
   (f:=fun t=>‖p237 j.succ a F₀ (Fin.cons z t)‖ₑ)
   (fun t=>(enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' z45 fun τ hτ=>by
    have hτp:0 < τ:=hτ
    rw [enorm_mul,← ofReal_norm (Complex.ofReal _),z14,z16 (z17 _).le]
    have hinner_le:‖p247 τ j.succ a F₀ (Fin.cons z t)‖ₑ ≤
      ∫⁻ w:E3,ENNReal.ofReal (p259 τ (z - w)) *
       ∫⁻ s:Conf n,ENNReal.ofReal |p260 τ j a (t - s)| * ‖F₀ (Fin.cons w s)‖ₑ:=by
     refine (enorm_integral_le_lintegral_enorm _).trans ?_
     have hm_ints:Measurable (fun x:Conf N=>‖(p260 τ j.succ a (Fin.cons z t - x):ℂ)*F₀ x‖ₑ):=by
      have hm0:Measurable (fun x:Conf N=>ENNReal.ofReal |p260 τ j.succ a (Fin.cons z t - x)| * ‖F₀ x‖ₑ) :=
       ((p133 τ j.succ a).abs.measurable.comp (z39.sub measurable_id)).ennreal_ofReal.mul hF₀_m.enorm
      convert hm0 using 1; funext x; rw [enorm_mul,← ofReal_norm,z14,Real.norm_eq_abs]
     rw [p96 hm_ints]
     refine lintegral_mono fun w=>?_
     rw [← z41 _ _ z26]
     exact lintegral_mono fun s=>by
      rw [enorm_mul,← ofReal_norm,z14,Real.norm_eq_abs,hcons_sub,
        show p260 τ j.succ a (Fin.cons (z - w) (t - s))=p259 τ (z - w)*p260 τ j a (t - s) by
         unfold p260; rw [p233]; simp; ring,
        abs_mul,z62 (p206 hτp _),z25 (p206 hτp _),mul_assoc]
    calc
     ENNReal.ofReal (Real.exp (-τ))*‖p247 τ j.succ a F₀ (Fin.cons z t)‖ₑ
     _ ≤ ENNReal.ofReal (Real.exp (-τ))*∫⁻ w:E3,ENNReal.ofReal (p259 τ (z - w)) *
        ∫⁻ s:Conf n,ENNReal.ofReal |p260 τ j a (t - s)| * ‖F₀ (Fin.cons w s)‖ₑ :=
       z34 hinner_le z64
     _=∫⁻ w:E3,ENNReal.ofReal (Real.exp (-τ)*p259 τ (z - w)) *
        ∫⁻ s:Conf n,ENNReal.ofReal |p260 τ j a (t - s)| * ‖F₀ (Fin.cons w s)‖ₑ:=by
       rw [← z41 _ _ z26]
       exact z47 fun w=>by
        rw [z25 (z17 _).le,mul_assoc]))
  simpa only [K2e] using hbd
 let C_c0:ℝ := |1+E| + (3 / 2:ℝ)*(N:ℝ)*p211 Z N^2+3*p219 Z N
 let C_F:ℝ:=max (p211 Z N) C_c0
 have hF_bd_ae:∀ᵐ x:Conf N,‖F₀ x‖ₑ ≤ ENNReal.ofReal C_F *
   (‖p245 F₀ x‖ₑ+∑ i:Fin N,∑ a:Fin 3,‖p237 i a F₀ x‖ₑ):=by
  have hdu_all:∀ᵐ x:Conf N,∀ i a,du i a x=p237 i a F₀ x :=
   ae_all_iff.mpr fun i=>ae_all_iff.mpr fun a=>by
    filter_upwards [hdu_eq i a] with x hx; rw [hx,hdres_eq_F0]
  filter_upwards [hF_ae,hu_eq,hdu_all] with x hxF hxu hxdu
  rw [← hxF]
  have htri:‖F x‖ ≤ C_F*(‖p245 F₀ x‖+∑ i:Fin N,∑ a:Fin 3,‖p237 i a F₀ x‖):=by
   dsimp only [F]
   calc
    _ ≤ (∑ i:Fin N,∑ a:Fin 3,|df₀ i a x| * ‖du i a x‖) + |c₀ x| * ‖u x‖ :=
      (norm_add_le _ _).trans (add_le_add
       ((norm_sum_le _ _).trans (z19 fun i _ =>
        (norm_sum_le _ _).trans (z19 fun a _=>by
         rw [norm_mul,z14,Real.norm_eq_abs])))
       (by rw [norm_mul,z14,Real.norm_eq_abs]))
    _ ≤ (∑ i:Fin N,∑ a:Fin 3,C_F*‖p237 i a F₀ x‖)+C_F*‖p245 F₀ x‖ :=
      add_le_add (z19 fun i _=>z19 fun a _=>by
       rw [hxdu i a]
       exact z35 ((p156 Z R i a x).trans (le_max_left _ _)) (z48 _))
       (by
         rw [hxu,hres_eq_F0]
         have hc0:|c₀ x| ≤ C_c0:=by
          dsimp [c₀,C_c0]
          refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (by
           rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
           have : |∑ i:Fin N,∑ a:Fin 3,df₀ i a x^2| ≤ 3*(N:ℝ)*p211 Z N^2:=by
            calc
             |∑ i:Fin N,∑ a:Fin 3,df₀ i a x^2|
             _ ≤ ∑ i:Fin N,∑ a:Fin 3,|df₀ i a x^2| :=
               (z20 _ _).trans (z19 fun _ _=>z20 _ _)
             _ ≤ ∑ _i:Fin N,∑ _a:Fin 3,p211 Z N^2 :=
               z19 fun i _=>z19 fun a _=>by
                rw [z62 (z49 _),← sq_abs (df₀ i a x)]
                exact pow_le_pow_left₀ (z63 _) (p156 Z R i a x) 2
             _=3*(N:ℝ)*p211 Z N^2:=by
               simp only [z60,Finset.card_fin,nsmul_eq_mul,z58]; ring
           linarith))) (p228 Z R x))
         exact z35 (hc0.trans (le_max_right _ _)) (z48 _))
    _=_:=by simp_rw [← z24]; ring
  rw [← ofReal_norm]
  have hCF_nn:0 ≤ C_F:=((z63 _).trans (p156 Z R 0 0 0)).trans (le_max_left _ _)
  exact (z28 htri).trans_eq (by
   rw [z25 hCF_nn,
     ENNReal.ofReal_add (z48 _) (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>z48 _),
     ENNReal.ofReal_sum_of_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>z48 _,ofReal_norm]
   congr 2; exact z18 rfl fun i _=>by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _=>z48 _]
    exact z18 rfl fun a _=>ofReal_norm _)
 have hF_bd_slice:∀ᵐ z:E3,∀ᵐ t:Conf n,‖F₀ (Fin.cons z t)‖ₑ ≤ ENNReal.ofReal C_F *
   (‖p245 F₀ (Fin.cons z t)‖ₑ+∑ i:Fin N,∑ a:Fin 3,‖p237 i a F₀ (Fin.cons z t)‖ₑ) :=
  Measure.ae_ae_of_ae_prod (split_config (n:=n).quasiMeasurePreserving.ae hF_bd_ae)
 let Ktot:E3 → ENNReal:=fun z=>K0e z+3*K1e z+(3*n:ℕ)*K2e z
 have hKtot_m:Measurable Ktot :=
  (p202.add (z39.mul p203)).add (z39.mul p204)
 have hKtot_L43:∫⁻ z:E3,Ktot z^(4 / 3:ℝ) < ⊤:=by
  have hpow_add (a b:ENNReal):(a+b)^(4 / 3:ℝ) ≤ 4*(a^(4 / 3:ℝ)+b^(4 / 3:ℝ)):=by
   have hm:a+b ≤ 2*max a b:=(add_le_add (le_max_left a b) (le_max_right a b)).trans_eq (by ring)
   have h2:(2:ENNReal)^(4 / 3:ℝ) ≤ 4:=by
    rw [show (4:ENNReal)=2^(2:ℝ) by norm_num]
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
   calc
    (a+b)^(4 / 3:ℝ) ≤ (2*max a b)^(4 / 3:ℝ):=ENNReal.rpow_le_rpow hm (by norm_num)
    _=2^(4 / 3:ℝ)*max a b^(4 / 3:ℝ):=z33 _ _ (by norm_num)
    _ ≤ 4*(a^(4 / 3:ℝ)+b^(4 / 3:ℝ)):=mul_le_mul h2 (by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add) z64 z64
  calc
   ∫⁻ z:E3,Ktot z^(4 / 3:ℝ)
   _ ≤ ∫⁻ z:E3,4*(4*(K0e z^(4 / 3:ℝ)+(3*K1e z)^(4 / 3:ℝ))+((3*n:ℕ)*K2e z)^(4 / 3:ℝ)) :=
     lintegral_mono fun z=>(hpow_add _ _).trans (z34 (add_le_add (hpow_add _ _) le_rfl) z64)
   _ < ⊤:=by
     simp_rw [z33 _ _ (by norm_num:(0:ℝ) ≤ 4 / 3)]
     have h3_ne:(3:ENNReal)^(4 / 3:ℝ)≠⊤:=(z27 (by norm_num) (by norm_num)).ne
     have h3n_ne:((3*n:ℕ):ENNReal)^(4 / 3:ℝ)≠⊤ :=
      (z27 (by norm_num) (ENNReal.natCast_ne_top _)).ne
     rw [z41 _ _ (by norm_num),
       lintegral_add_left' (f:=fun z=>4*(K0e z^(4 / 3:ℝ)+3^(4 / 3:ℝ)*K1e z^(4 / 3:ℝ)))
        (((p202.pow_const _).add (z39.mul (p203.pow_const _))).const_mul _).aemeasurable,
       z41 _ _ (by norm_num),
       lintegral_add_left' (f:=fun z=>K0e z^(4 / 3:ℝ)) (p202.pow_const _).aemeasurable,
       z41 _ _ h3_ne,z41 _ _ h3n_ne]
     exact z30 (by norm_num) (ENNReal.add_lt_top.mpr
      ⟨z30 (by norm_num) (ENNReal.add_lt_top.mpr
       ⟨p199,z30 h3_ne.lt_top p200⟩),
       z30 h3n_ne.lt_top p201⟩)
 have hh_le_conv:∀ᵐ z:E3,h z ≤ ENNReal.ofReal C_F*∫⁻ w:E3,Ktot (z - w)*h w:=by
  filter_upwards [hF_bd_slice] with z hz
  let dn (i:Fin N) (a:Fin 3) (t:Conf n):ENNReal:=‖p237 i a F₀ (Fin.cons z t)‖ₑ
  have hm_r:Measurable (fun t:Conf n=>‖p245 F₀ (Fin.cons z t)‖ₑ) :=
   ((((z13.comp (z15.comp continuous_neg)).stronglyMeasurable.comp_measurable z42).mul
    (p4 hF₀_L2)).integral_prod_left'.measurable.comp
    (p126 z39 measurable_id)).enorm
  have hm_d (i:Fin N) (a:Fin 3):Measurable (dn i a) :=
   ((((z13.comp (z15.comp continuous_neg)).stronglyMeasurable.comp_measurable z42).mul
    (p3 i a hF₀_L2)).integral_prod_left'.measurable.comp
    (p126 z39 measurable_id)).enorm
  have h1:h z ≤ ENNReal.ofReal C_F *
    ((∫⁻ t,‖p245 F₀ (Fin.cons z t)‖ₑ^2)^(1 / 2:ℝ) +
     ∑ i:Fin N,∑ a:Fin 3,(∫⁻ t,dn i a t^2)^(1 / 2:ℝ)):=by
   refine (ENNReal.rpow_le_rpow (lintegral_mono_ae (hz.mono fun t ht=>pow_le_pow_left' ht 2)) (by norm_num)).trans ?_
   simp_rw [mul_pow]
   rw [z41 _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne,
     z33 _ _ (by norm_num),← z29,← z31,
     show ((2:ℕ):ℝ)*(1 / 2:ℝ)=1 by norm_num,z57]
   refine z34 ((p112 hm_r (z23 _ fun i _ =>
    z23 _ fun a _=>hm_d i a)).trans (add_le_add le_rfl ?_)) z64
   exact (p37 Finset.univ (f:=fun i t=>∑ a:Fin 3,dn i a t)
    (fun i=>z23 _ fun a _=>hm_d i a)).trans
    (z19 fun i _=>p37 Finset.univ (f:=dn i) (hm_d i))
  refine h1.trans (z34 ?_ z64)
  rw [Fin.sum_univ_succ]
  refine (add_le_add (hv_bd z) (add_le_add
   ((z19 fun a _=>hdv0_bd a z).trans_eq (by
    rw [z60,Finset.card_fin,nsmul_eq_mul,z58]))
   ((z19 fun j _=>z19 fun a _=>hdvs_bd j a z).trans_eq
    (show _=((3*n:ℕ):ENNReal)*∫⁻ w:E3,K2e (z - w)*h w by
     simp only [z60,Finset.card_fin,nsmul_eq_mul,Nat.cast_mul,z58]; ring)))).trans_eq ?_
  have hm0:Measurable (fun w:E3=>K0e (z - w)*h w) :=
   (p202.comp (z39.sub measurable_id)).mul hh_m
  have hm1:Measurable (fun w:E3=>K1e (z - w)*h w) :=
   (p203.comp (z39.sub measurable_id)).mul hh_m
  have hm2:Measurable (fun w:E3=>K2e (z - w)*h w) :=
   (p204.comp (z39.sub measurable_id)).mul hh_m
  rw [← lintegral_const_mul (3:ENNReal) hm1,
    ← lintegral_const_mul ((3*n:ℕ):ENNReal) hm2,
    ← lintegral_add_left' (f:=fun w=>3*(K1e (z - w)*h w)) (hm1.const_mul _).aemeasurable,
    ← lintegral_add_left' (f:=fun w=>K0e (z - w)*h w) hm0.aemeasurable]
  exact z47 fun w=>by dsimp [Ktot]; ring
 have hh_L4:∫⁻ z:E3,h z^4 < ⊤:=by
  calc
   ∫⁻ z:E3,h z^4
   _ ≤ ∫⁻ z:E3,ENNReal.ofReal C_F^4*(∫⁻ w:E3,Ktot (z - w)*h w)^4 :=
     lintegral_mono_ae (hh_le_conv.mono fun z hz=>by rw [← mul_pow]; exact pow_le_pow_left' hz 4)
   _=ENNReal.ofReal C_F^4*∫⁻ z:E3,(∫⁻ w:E3,Ktot (z - w)*h w)^4 :=
     z41 _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
   _ ≤ ENNReal.ofReal C_F^4*((∫⁻ u:E3,Ktot u^(4 / 3:ℝ))^3*(∫⁻ w:E3,h w^2)^2) :=
     z34 (p95 hKtot_m hh_m) z64
   _ < ⊤:=z30 (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
     (z30 (ENNReal.pow_lt_top hKtot_L43) (ENNReal.pow_lt_top hh_L2))
 let A₀ : ENNReal:=(∫⁻ u:E3,K0e u^(4 / 3:ℝ))^(3 / 4:ℝ)*(∫⁻ w:E3,h w^4)^(1 / 4:ℝ)
 let A₁ : ENNReal:=(∫⁻ u:E3,K1e u^(4 / 3:ℝ))^(3 / 4:ℝ)*(∫⁻ w:E3,h w^4)^(1 / 4:ℝ)
 have hA₀_lt:A₀ < ⊤:=z30
  (z27 (by norm_num) p199.ne) (z27 (by norm_num) hh_L4.ne)
 have hA₁_lt:A₁ < ⊤:=z30
  (z27 (by norm_num) p200.ne) (z27 (by norm_num) hh_L4.ne)
 have hv_unif (z:E3):(∫⁻ t:Conf n,‖p245 F₀ (Fin.cons z t)‖ₑ^2)^(1 / 2:ℝ) ≤ A₀ :=
  (hv_bd z).trans (p59 p202 hh_m z)
 have hv_lip (z₁ z₂ : E3) :
   (∫⁻ t:Conf n,‖p245 F₀ (Fin.cons z₁ t) - p245 F₀ (Fin.cons z₂ t)‖ₑ^2)^(1 / 2:ℝ) ≤
    ENNReal.ofReal ‖z₁ - z₂‖*A₁ :=
  p73 hF₀_m hF₀_L2 hm_k_sub hmoll_int_L2 hA₀_lt z₁ z₂
 exact p50 Z R (ψ s₀) (hcont s₀) y hF₀_L2 hA₀_lt hA₁_lt
  (by filter_upwards [hu_eq] with x hx; exact hx.trans (hres_eq_F0 x)) hv_unif hv_lip
end H2Proof
theorem OMA.solution:OMA.R_molecular_ground_state_density_strictly_positive_R1.H2 :=
 fun _ Z R _ _ _ _ _ ψ hgs hcont y s=>H2Proof.ground_state_lipschitz_L2 Z R ψ hgs hcont y s
