import OMAStatements.S_mo_180696
import Mathlib

/-!
Let J be integration from zero on the unit interval. The fundamental
theorem for absolutely continuous representatives identifies the graph
with the inverse of J composed with itself. Integration by parts shows
that the orthogonal complement of the range of J vanishes, and gives
the triangular integral kernel. Twice-integrated inputs from the unit
ball have uniformly bounded, uniformly Lipschitz representatives.
Arzelà–Ascoli gives compactness of the inverse. Powers of the coordinate
function show failure of symmetry and rule out any operator norm bound
for differentiation on the domain.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped BoundedContinuousFunction
namespace OMA.S_mo_180696

instance : IsProbabilityMeasure μ := ⟨by simp [μ]⟩

def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in 0..x, f t

theorem inside_ae : ∀ᵐ x ∂μ, x∈Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem ac_cont {u : ℝ → ℝ} (h : AC u) : ContinuousOn u (Icc 0 1) :=
  h.continuousOn.mono Icc_subset_uIcc

theorem integ (f : H) : IntervalIntegrable (f:ℝ→ℝ) volume 0 1 :=
  IntegrableOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact (Lp.memLp f).integrable one_le_two)

theorem prim_ac {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) : AC (prim f) :=
  h.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

theorem prim_deriv {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) :
    ∀ᵐ x ∂μ, HasDerivAt (prim f) (f x) x :=
  (ae_restrict_iff' measurableSet_Icc).2 (h.ae_hasDerivAt_integral.mono fun _ hx h1 =>
    hx (Icc_subset_uIcc h1) 0 left_mem_uIcc)

theorem prim_zero (f : ℝ → ℝ) : prim f 0=0 := intervalIntegral.integral_same

theorem sub_I {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : uIoc 0 x ⊆ Icc 0 1 :=
  uIoc_subset_uIcc.trans (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) hx)

theorem prim_congr {f g : ℝ → ℝ} (h : f =ᵐ[μ] g) : EqOn (prim f) (prim g) (Icc 0 1) := fun _ hx =>
  intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae_restrict_of_subset (sub_I hx) h)

theorem ac_eq_ae {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 1)) : f =ᵐ[μ] g :=
  inside_ae.mono h

theorem int_to (f : H) {x : ℝ} (hx : x∈Icc 0 1) : IntervalIntegrable (f:ℝ→ℝ) volume 0 x :=
  (integ f).mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hx))

theorem prim_bound (f : H) {x : ℝ} (hx : x∈Icc 0 1) : ‖prim f x‖≤‖f‖ := by
  have m := Lp.aestronglyMeasurable f
  calc
    ‖prim f x‖ ≤ ∫ t in uIoc 0 x, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ t, ‖f t‖ ∂μ := setIntegral_mono_set ((Lp.memLp f).integrable one_le_two).norm
      (.of_forall fun _ => norm_nonneg _) (sub_I hx).eventuallyLE
    _ ≤ ‖f‖ := by
      rw [integral_norm_eq_lintegral_enorm m,← eLpNorm_one_eq_lintegral_enorm]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two m)

theorem prim_mem (f : H) : MemLp (prim f) 2 μ :=
  .of_bound ((ac_cont (prim_ac (integ f))).aestronglyMeasurable measurableSet_Icc) ‖f‖
    (inside_ae.mono fun _ hx => prim_bound f hx)

def j (f : H) : H := (prim_mem f).toLp (prim f)

theorem j_bound (f : H) : ‖j f‖ ≤ ‖f‖ := by
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (f:=j f) (norm_nonneg f) (by
    filter_upwards [(prim_mem f).coeFn_toLp,inside_ae] with x hx hs; rw [j,hx]; exact prim_bound f hs)

def J : H →L[ℝ] H := LinearMap.mkContinuous
  ⟨⟨j,fun f g => MemLp.toLp_congr _ ((prim_mem f).add (prim_mem g)) (inside_ae.mono fun x hx => by
    rw [Pi.add_apply,prim_congr (Lp.coeFn_add f g) hx]
    exact intervalIntegral.integral_add (int_to f hx) (int_to g hx))⟩,
  fun c f => MemLp.toLp_congr (prim_mem _) ((prim_mem f).const_smul c) (inside_ae.mono fun x hx => by
    rw [prim_congr (Lp.coeFn_smul c f) hx]
    exact intervalIntegral.integral_smul c _)⟩ 1
  fun f => (j_bound f).trans_eq (one_mul _).symm

theorem J_coe (f : H) : ⇑(J f) =ᵐ[μ] prim f := (prim_mem f).coeFn_toLp

theorem j_inj : Function.Injective J := fun f g h => by
  have e := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one
    (show prim f =ᵐ[μ] prim g from (J_coe f).symm.trans (h ▸ J_coe g))
    (ac_cont (prim_ac (integ f))) (ac_cont (prim_ac (integ g)))
  have i : ∀ᵐ x ∂μ, x∈Ioo (0:ℝ) 1 := by
    rw [μ,← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo
  refine Lp.ext ?_
  filter_upwards [i,prim_deriv (integ f),prim_deriv (integ g)] with x h hf hg
  exact (hf.congr_of_eventuallyEq (e.symm.eventuallyEq_of_mem (Icc_mem_nhds h.1 h.2))).unique hg

theorem ac_prim {U : ℝ → ℝ} (g : H) (u : AC U) (h0 : U 0=0) (hu : ∀ᵐ x ∂μ, HasDerivAt U (g x) x) :
    U =ᵐ[μ] J g := by
  obtain ⟨c,hc⟩ := (u.sub (prim_ac (integ g))).const_of_ae_hasDerivAt_zero
    ((ae_restrict_iff' measurableSet_uIcc).1 (by
      rw [uIcc_of_le zero_le_one]
      filter_upwards [hu,prim_deriv (integ g)] with x a b
      simpa using a.sub b))
  refine (ac_eq_ae fun x hx => sub_eq_zero.1 ?_).trans (J_coe g).symm
  exact (hc x (Icc_subset_uIcc hx)).trans ((hc 0 left_mem_uIcc).symm.trans (by simp [h0,prim_zero]))

theorem graph_iff (u f : H) : graph u f ↔ u=J (J f) := by
  constructor
  · rintro ⟨U,V,hU,uac,vac,u0,v0,uv,vf⟩
    refine Lp.ext (hU.symm.trans (ac_prim (J f) uac u0 ?_))
    filter_upwards [uv,ac_prim f vac v0 vf] with x h k; exact k ▸ h
  · rintro rfl
    refine ⟨prim (J f),prim f,(J_coe _).symm,prim_ac (integ _),prim_ac (integ _),prim_zero _,prim_zero _,?_,prim_deriv (integ f)⟩
    filter_upwards [prim_deriv (integ (J f)),J_coe f] with x h k; exact k ▸ h

theorem interval_eq (f : ℝ → ℝ) : (∫ x in (0:ℝ)..1, f x)= ∫ x, f x ∂μ :=
  (intervalIntegral.integral_of_le zero_le_one).trans integral_Icc_eq_integral_Ioc.symm

theorem parts (f g : H) : inner ℝ (J f) g + inner ℝ f (J g) = prim f 1 * prim g 1 := by
  have eq := (prim_ac (integ f)).integral_deriv_mul_eq_sub (prim_ac (integ g))
  rw [interval_eq,prim_zero,zero_mul,sub_zero] at eq
  rw [← eq,L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [J_coe f,J_coe g,prim_deriv (integ f),prim_deriv (integ g)] with x a b c d
  simp [a,b,c.deriv,d.deriv]; ring

theorem mon_mem (n : ℕ) : MemLp (fun x : ℝ => x^n) 2 μ :=
  .of_bound (by fun_prop) 1 (inside_ae.mono fun _ h => by
    simpa [abs_of_nonneg h.1] using pow_le_one₀ h.1 h.2)

def mon (n : ℕ) : H := (mon_mem n).toLp (fun x => x^n)

theorem mon_coe (n : ℕ) : ⇑(mon n) =ᵐ[μ] fun x => x^n := (mon_mem n).coeFn_toLp

theorem mon_inner (m n : ℕ) : inner ℝ (mon m) (mon n)=1/((m:ℝ)+n+1) := by
  rw [L2.inner_def]
  refine (integral_congr_ae (g := fun x => x^(m+n)) ?_).trans (by rw [← interval_eq]; simp)
  filter_upwards [mon_coe m,mon_coe n] with x hm hn
  simp [hm,hn,pow_add,mul_comm]

theorem mon_graph (n : ℕ) : graph (mon (n+2)) ((((n:ℝ)+2)*(n+1)) • mon n) := by
  let c := (n:ℝ)+2
  refine ⟨fun x => x^(n+2), fun x => c*x^(n+1),(mon_coe _).symm,
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop),
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop),by simp,by simp,
    .of_forall fun x => by simpa [c] using hasDerivAt_pow (n+2) x,?_⟩
  filter_upwards [Lp.coeFn_smul (((n:ℝ)+2)*(n+1)) (mon n),mon_coe n] with x he hf
  rw [he,Pi.smul_apply,hf,smul_eq_mul]
  simpa [c,mul_assoc] using (hasDerivAt_pow (n+1) x).const_mul c
end OMA.S_mo_180696

open OMA.S_mo_180696 in
theorem OMA.solution : type_of% @OMA.S_mo_180696.main := by
  have two (f : H) : ⇑(J (J f)) =ᵐ[μ] prim (prim f) :=
    (J_coe (J f)).trans (ac_eq_ae (prim_congr (J_coe f)))
  refine ⟨⟨J.comp J,?_,?_,j_inj.comp j_inj,fun f => (two f).trans (ac_eq_ae fun x hx => ?_),graph_iff⟩,
    fun f => ⟨_,(graph_iff _ _).2 rfl,fun _ h => (graph_iff _ _).1 h⟩,
    fun _ _ _ h k => j_inj (j_inj (((graph_iff _ _).1 h).symm.trans ((graph_iff _ _).1 k))),
    ?_,?_,fun C => ?_,⟨_,_,_,_,mon_graph 0,mon_graph 1,?_⟩,⟨_,_,mon_graph 0,?_,fun U hu he => ?_⟩⟩
  · have i (f : H) : IntervalIntegrable (prim f) volume 0 1 :=
      (prim_ac (integ f)).continuousOn.intervalIntegrable
    let L (f : H) : Icc (0:ℝ) 1 →ᵇ ℝ := .mkOfCompact ⟨_,(ac_cont (prim_ac (i f))).domRestrict⟩
    have hc : IsCompact (closure (L '' Metric.closedBall 0 1)) := by
      apply BoundedContinuousFunction.arzela_ascoli (Icc (-1:ℝ) 1) isCompact_Icc
      · rintro _ x ⟨f,hf,rfl⟩
        exact abs_le.1 ((congrArg norm (prim_congr (J_coe f) x.2)).symm.trans_le
          (((prim_bound (J f) x.2).trans (j_bound f)).trans (mem_closedBall_zero_iff.1 hf)))
      · apply Metric.equicontinuous_of_continuity_modulus id tendsto_id
        rintro x y ⟨_,f,hf,rfl⟩
        refine le_trans ?_ (mul_le_of_le_one_left dist_nonneg (mem_closedBall_zero_iff.1 hf))
        have i' (v : Icc (0:ℝ) 1) := (i f).mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc v.2))
        exact (congrArg norm (intervalIntegral.integral_interval_sub_left (i' x) (i' y))).trans_le
          (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
            prim_bound f (uIcc_subset_Icc y.2 x.2 (uIoc_subset_uIcc ht)))
    apply (isCompactOperator_iff_image_closedBall_subset_compact (J.comp J).toLinearMap zero_lt_one).2
    let p : C(ℝ,Icc (0:ℝ) 1) := ⟨projIcc 0 1 zero_le_one,continuous_projIcc⟩
    refine ⟨_,hc.image ((BoundedContinuousFunction.toLp 2 μ ℝ).continuous.comp
      (BoundedContinuousFunction.continuous_compContinuous p)),?_⟩
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨L f,subset_closure ⟨f,hf,rfl⟩,Lp.ext ?_⟩
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ ((L f).compContinuous p),
      two f,inside_ae] with x hg hf hx
    exact hg.trans ((congrArg (prim (prim f)) (congrArg Subtype.val (projIcc_of_mem zero_le_one hx))).trans hf.symm)
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f =>
      ((j_bound _).trans (j_bound f)).trans_eq (one_mul _).symm
  · have int := int_to f hx
    have eq := (ContDiffOn.absolutelyContinuousOnInterval (by fun_prop) :
      AbsolutelyContinuousOnInterval (fun t : ℝ => x-t) 0 x).integral_mul_deriv_eq_deriv_mul
      (int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    simp at eq
    refine eq.symm.trans (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [int.ae_hasDerivAt_integral] with t ht hs
    rw [(ht (uIoc_subset_uIcc hs) 0 left_mem_uIcc).deriv]
  · simp only [graph_iff]
    exact isClosed_eq continuous_fst ((J.comp J).continuous.comp continuous_snd)
  · have d : DenseRange J := by
      change Dense (LinearMap.range J.toLinearMap : Set H)
      rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
      intro f hf
      have h (g : H) : inner ℝ (J g) f=0 := hf _ ⟨g,rfl⟩
      have e := parts f f
      rw [real_inner_comm (J f),h,add_zero] at e
      have e2 := parts (J f) f
      rw [h,mul_self_eq_zero.1 e.symm,mul_zero,zero_add] at e2
      exact j_inj ((inner_self_eq_zero.1 e2).trans (map_zero J).symm)
    exact (d.comp d J.continuous).mono (range_subset_iff.2 fun f => ⟨f,(graph_iff _ _).2 rfl⟩)
  · obtain ⟨n,hn⟩ := exists_nat_gt C
    refine ⟨_,_,mon_graph n,?_⟩
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    refine mul_lt_mul (by nlinarith [sq_nonneg ((n:ℝ)+1)]) (Lp.norm_le_norm_of_ae_le ?_)
      (norm_pos_iff.2 (ne_of_apply_ne (fun g => inner ℝ g g) ?_)) (by positivity)
    · filter_upwards [mon_coe (n+2),mon_coe n,inside_ae] with x a b h
      rw [a,b,norm_pow,norm_pow,Real.norm_of_nonneg h.1]
      exact pow_le_pow_of_le_one h.1 h.2 (by omega)
    · simp only [mon_inner,inner_zero_left]; positivity
  · norm_num [real_inner_smul_left,real_inner_smul_right,mon_inner]
  · filter_upwards [Lp.coeFn_smul (2:ℝ) (mon 0),mon_coe 0] with x he hf
    norm_num [he,hf]
  · simpa using Measure.eqOn_Icc_of_ae_eq volume zero_ne_one (he.trans (mon_coe 2)) (ac_cont hu)
      (by fun_prop) (right_mem_Icc.2 zero_le_one)
end
