import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

section

/-!
# Finite scalar moments on a smooth chart cover

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

On a compact convex coordinate ball, choose a finite set of
coordinate cuts separating every pair of points at distance at
least r. Such a finite set exists by compactness of the set of
separated pairs. Intersect with the two closed half spaces for
each cut. The cuts have measure zero and the resulting cells are
compact and convex. The cell constraints are vanishing integrals.
I extend these linear functionals on continuous functions to the
ambient vector space only to conform to the stated type.

The convex integral estimate from my earlier scalar argument bounds
the square integral by a constant times r squared times the local
Dirichlet integral. The constant depends only on dimension.
The variance calculation removes the additive constant on each
cell. Summing along the cuts counts no region of positive volume
twice. A compactness argument on unit covectors controls the
derivative of the pullback by the weighted sum of the squared
ambient directional derivatives. I use the given measure identity
on inverse images of the coordinate ball. Choose the finite cover
before the small cell size, so its multiplicity costs only a fixed
factor. Collect all the pulled back moments in one linear map.

This argument does not require connectedness or any spectral
information about the elliptic operator.

https://github.com/William7743/open-math-agents/commit/9ad222e85ccecadc3d2d030f4454111fff6c4161
https://github.com/William7743/open-math-agents/commit/780febf4dd980dafb19a6c370ffbe9265477aabc
https://github.com/William7743/open-math-agents/commit/c246fdc413f47ce82df71f24ae31c1a35192424e
-/

end

section



end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {B : Set E} {f g : E → ℝ}

def point (y : E) (t : ℝ) (x : E) : E := (1 - t/2) • x + (t/2) • y
def speed (x y : E) : E := (-(1/2:ℝ)) • x + (1/2:ℝ) • y

lemma point_zero (x y : E) : point y 0 x = x := by simp [point]
lemma mid_symm (x y : E) : point y 1 x = point x 1 y := by
  simp only [point,show (1:ℝ)-1/2 = 1/2 by norm_num,add_comm]

lemma point_inside (cv : Convex ℝ B) {x y : E} (hx : x ∈ B) (hy : y ∈ B)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : point y t x ∈ B :=
  cv hx hy (by linarith [ht.2] : 0 ≤ 1 - t/2) (by linarith [ht.1] : 0 ≤ t/2) (by ring)

lemma half_deriv (x y : E) (t : ℝ) :
    HasDerivAt (fun t => point y t x) (speed x y) t := by
  have d := (hasDerivAt_id' t).div_const (2:ℝ)
  exact ((d.const_sub 1).smul_const x).add (d.smul_const y)

lemma half_control (cv : Convex ℝ B) (df : ContDiff ℝ ∞ f) (dg : Continuous g)
    (ctrl : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, (fderiv ℝ f z (speed x y))^2 ≤ g z)
    {x y : E} (hx : x ∈ B) (hy : y ∈ B) :
    (f (point y 1 x) - f x)^2 ≤ ∫ t in Icc (0:ℝ) 1, g (point y t x) := by
  let p (t : ℝ) := point y t x
  let v (t : ℝ) := fderiv ℝ f (p t) (speed x y)
  let a := f (point y 1 x) - f x
  have cp : Continuous p := by unfold p point; fun_prop
  have dv : Continuous v := (df.continuous_fderiv (by simp) |>.comp cp).clm_apply continuous_const
  have d (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) : HasDerivAt (f ∘ p) (v t) t :=
    ((df.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (half_deriv x y t)
  have eq : (∫ t in Icc (0:ℝ) 1, v t) = a := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt d (dv.intervalIntegrable _ _)]
    simp only [Function.comp_apply,p,point_zero,a]
  have iv := dv.continuousOn.integrableOn_compact
    (μ:=volume) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have ig := (dg.comp cp).continuousOn.integrableOn_compact
    (μ:=volume) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have q := setIntegral_mono_on ((iv.const_mul (2*a)).sub (integrable_const (a^2))) ig
    measurableSet_Icc (fun t ht => by
      change 2 * a * v t - a^2 ≤ g (point y t x)
      have w : (v t)^2 ≤ g (point y t x) := ctrl _ hx _ hy _ (point_inside cv hx hy ht)
      nlinarith [sq_nonneg (a - v t)])
  rw [integral_sub' (iv.const_mul (2*a)) (integrable_const (a^2)),
    integral_const_mul,eq,setIntegral_const,Real.volume_real_Icc,smul_eq_mul] at q
  norm_num at q
  exact le_trans (show a^2 ≤ 2 * a * a - a^2 by nlinarith) (sub_le_iff_le_add.mpr q)

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {B : Set E} {f g : E → ℝ}

lemma dilate_control (cp : IsCompact B) (cv : Convex ℝ B) (dg : Continuous g)
    (nn : ∀ z ∈ B, 0 ≤ g z) {y : E} (hy : y ∈ B) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in B, g (point y t x)) ≤ (2:ℝ)^Module.finrank ℝ E * ∫ x in B, g x := by
  let s : ℝ := 1 - t/2
  have a : 1/2 ≤ s := by unfold s;linarith [ht.2]
  have pos : 0 < s := by linarith
  let L := s • ContinuousLinearMap.id ℝ E
  have df (x : E) : HasFDerivAt (point y t) L x :=
    ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul s).add_const ((t/2) • y)
  have inj : InjOn (point y t) B := by
    intro x _ z _ e
    exact (smul_right_inj pos.ne').mp (add_right_cancel (show s • x + (t/2) • y =
      s • z + (t/2) • y from e))
  have sub : (point y t) '' B ⊆ B := by
    rintro x ⟨z,hz,rfl⟩
    exact point_inside cv hz hy ht
  have le : (∫ x in (point y t) '' B, g x) ≤ ∫ x in B, g x :=
    setIntegral_mono_set (dg.continuousOn.integrableOn_compact cp)
      ((ae_restrict_iff' cp.measurableSet).mpr (Eventually.of_forall nn))
      (Eventually.of_forall fun _ hx => sub hx)
  have eq := integral_image_eq_integral_abs_det_fderiv_smul volume cp.measurableSet
    (fun x _ => (df x).hasFDerivWithinAt) inj g
  have det : L.det = s^Module.finrank ℝ E := by
    change LinearMap.det (s • (LinearMap.id : E →ₗ[ℝ] E)) = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  rw [eq,det,abs_of_pos (pow_pos pos _),integral_smul,smul_eq_mul] at le
  have ge : 0 ≤ ∫ x in B, g (point y t x) :=
    setIntegral_nonneg cp.measurableSet (fun x hx => nn _ (point_inside cv hx hy ht))
  have z := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a
    (Module.finrank ℝ E)) ge).trans le
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at z
  exact z

lemma half_integral (cp : IsCompact B) (cv : Convex ℝ B) (df : ContDiff ℝ ∞ f)
    (dg : Continuous g) (nn : ∀ z ∈ B, 0 ≤ g z)
    (ctrl : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, (fderiv ℝ f z (speed x y))^2 ≤ g z)
    {y : E} (hy : y ∈ B) :
    (∫ x in B, (f (point y 1 x) - f x)^2) ≤
      (2:ℝ)^Module.finrank ℝ E * ∫ z in B, g z := by
  let G := fun (x : E) (t : ℝ) => g (point y t x)
  have c : Continuous (uncurry G) := by unfold G uncurry point; fun_prop
  have ig : Integrable (uncurry G) ((volume.restrict B).prod
      (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact c.continuousOn.integrableOn_compact (cp.prod isCompact_Icc)
  have cf : Continuous (fun x => (f (point y 1 x) - f x)^2) :=
    ((df.continuous.comp (show Continuous (point y 1) by unfold point; fun_prop)).sub df.continuous).pow _
  refine (setIntegral_mono_on (cf.continuousOn.integrableOn_compact cp)
    ig.integral_prod_left cp.measurableSet (fun x hx => half_control cv df dg ctrl hx hy)).trans ?_
  refine (integral_integral_swap ig).le.trans ?_
  let A := (2:ℝ)^Module.finrank ℝ E * ∫ z in B, g z
  have h := setIntegral_mono_on ig.integral_prod_right (integrable_const A)
    measurableSet_Icc (fun t ht => dilate_control cp cv dg nn hy ht)
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul] at h
  rw [sub_zero,max_eq_left zero_le_one,one_mul] at h
  exact h

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {B : Set E} {f g : E → ℝ}

lemma symmetric_average (cp : IsCompact B) (pos : volume B ≠ 0)
    (D : E → E → ℝ) (dD : Continuous (uncurry D)) {A : ℝ}
    (bd : ∀ y ∈ B, (∫ x in B, D x y) ≤ A) :
    ∃ y ∈ B, (∫ x in B, D y x) ≤ A := by
  have i : Integrable (uncurry D) ((volume.restrict B).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact dD.continuousOn.integrableOn_compact (cp.prod cp)
  obtain ⟨x,hx,b⟩ := exists_le_setAverage pos cp.measure_lt_top.ne i.integral_prod_left
  have p : 0 < volume.real B := ENNReal.toReal_pos pos cp.measure_lt_top.ne
  have ic : IntegrableOn (fun _ => A) B := integrableOn_const cp.measure_lt_top.ne
  refine ⟨x,hx,b.trans ?_⟩
  rw [setAverage_eq,smul_eq_mul,inv_mul_le_iff₀ p]
  refine (integral_integral_swap i).le.trans ?_
  have q := setIntegral_mono_on i.integral_prod_right ic cp.measurableSet (fun x hx => bd x hx)
  rw [setIntegral_const,smul_eq_mul] at q
  exact q

theorem convex_gap (cp : IsCompact B) (cv : Convex ℝ B) (pos : volume B ≠ 0)
    (df : ContDiff ℝ ∞ f) (dg : Continuous g) (nn : ∀ z ∈ B, 0 ≤ g z)
    (ctrl : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, (fderiv ℝ f z (speed x y))^2 ≤ g z) :
    ∃ c : ℝ, (∫ x in B, (f x - c)^2) ≤
      (4 * (2:ℝ)^Module.finrank ℝ E) * ∫ z in B, g z := by
  let D (x y : E) := (f (point y 1 x) - f x)^2
  have cont := df.continuous
  have d : Continuous (uncurry D) := by unfold D point uncurry; fun_prop
  let A := (2:ℝ)^Module.finrank ℝ E * ∫ z in B, g z
  have bd (y : E) (hy : y ∈ B) : (∫ x in B, D x y) ≤ A :=
    half_integral cp cv df dg nn ctrl hy
  obtain ⟨y,hy,w⟩ := symmetric_average cp pos D d bd
  have h₁ : IntegrableOn (fun x => D x y) B :=
    (d.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact cp
  have h₂ : IntegrableOn (D y) B :=
    (d.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact cp
  have h₃ : IntegrableOn (fun x => (f x - f y)^2) B :=
    ((cont.sub continuous_const).pow 2).continuousOn.integrableOn_compact cp
  have q := setIntegral_mono_on h₃ ((h₁.add h₂).const_mul 2) cp.measurableSet (fun x _ => by
    change (f x - f y)^2 ≤ 2 * (D x y + D y x)
    unfold D
    rw [mid_symm x y]
    nlinarith [sq_nonneg (2*f (point x 1 y) - f x - f y)])
  rw [integral_const_mul,integral_add' h₁ h₂] at q
  refine ⟨f y,q.trans ?_⟩
  rw [mul_assoc 4]
  change 2 * ((∫ x in B, D x y) + (∫ x in B, D y x)) ≤ 4*A
  linarith only [bd y hy,w]

end
end WeakGraph

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}

abbrev Domain (m : ℕ) := Fin m → ℝ
abbrev Probe (E : Type) := (E → ℝ) →ₗ[ℝ] ℝ
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}

def separates (q : Fin m × ℝ) (x y : Domain m) : Prop :=
  (x q.1 < q.2 ∧ q.2 < y q.1) ∨ (y q.1 < q.2 ∧ q.2 < x q.1)

lemma cuts (cp : IsCompact K) (hr : 0 < r) :
    ∃ s : Finset (Fin m × ℝ), ∀ x ∈ K, ∀ y ∈ K, r ≤ dist x y →
      ∃ q ∈ s, separates q x y := by
  let V (q : Fin m × ℝ) := {z : Domain m × Domain m | separates q z.1 z.2}
  have op (q) : IsOpen (V q) := by
    have a := (continuous_apply (A:=fun _ : Fin m => ℝ) q.1).comp
      (continuous_fst (Y:=Domain m))
    have b := (continuous_apply (A:=fun _ : Fin m => ℝ) q.1).comp
      (continuous_snd (X:=Domain m))
    exact ((isOpen_lt a continuous_const).inter (isOpen_lt continuous_const b)).union
      ((isOpen_lt b continuous_const).inter (isOpen_lt continuous_const a))
  let B := (K ×ˢ K) ∩ {z : Domain m × Domain m | r ≤ dist z.1 z.2}
  have c : IsCompact B := (cp.prod cp).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have sub : B ⊆ ⋃ i, V i := by
    rintro ⟨x,y⟩ ⟨_,d⟩
    have ne : x ≠ y := dist_pos.mp (hr.trans_le d)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    apply mem_iUnion.mpr
    rcases lt_or_gt_of_ne hi with h|h
    · obtain ⟨t,h₁,h₂⟩ := exists_between h
      exact ⟨(i,t),Or.inl ⟨h₁,h₂⟩⟩
    · obtain ⟨t,h₁,h₂⟩ := exists_between h
      exact ⟨(i,t),Or.inr ⟨h₁,h₂⟩⟩
  obtain ⟨s,h⟩ := c.elim_finite_subcover V op sub
  refine ⟨s,fun x hx y hy d => ?_⟩
  obtain ⟨i,hi,eq⟩ := mem_iUnion₂.mp (h (show (x,y) ∈ B from ⟨⟨hx,hy⟩,d⟩))
  exact ⟨i,hi,eq⟩

lemma integral_halves (cp : IsCompact K) (q : Fin m × ℝ) (df : Continuous f) :
    (∫ x in K, f x) = (∫ x in K ∩ {x | x q.1 ≤ q.2}, f x) +
      ∫ x in K ∩ {x | q.2 ≤ x q.1}, f x := by
  let A := K ∩ {x | x q.1 ≤ q.2}
  let B := K ∩ {x | q.2 ≤ x q.1}
  have c : IsCompact A := cp.inter_right (isClosed_le (continuous_apply _) continuous_const)
  have d : IsCompact B := cp.inter_right (isClosed_le continuous_const (continuous_apply _))
  have h : AEDisjoint volume A B :=
    measure_mono_null (fun x hx => le_antisymm hx.1.2 hx.2.2)
      (Measure.pi_hyperplane (fun _ : Fin m => (volume : Measure ℝ)) q.1 q.2)
  have e : A ∪ B = K := by
    ext x
    simp only [A,B,mem_union,mem_inter_iff,mem_ofPred_eq,←and_or_left,le_total,and_true]
  exact (congrArg (fun s => ∫ x in s, f x) e.symm).trans (setIntegral_union₀ h
    d.measurableSet.nullMeasurableSet (df.continuousOn.integrableOn_compact c)
    (df.continuousOn.integrableOn_compact d))

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}

lemma continuous_probe (cp : IsCompact K) :
    ∃ p : Probe (Domain m), ∀ f, Continuous f → p f = ∫ x in K, f x := by
  let W : Submodule ℝ (Domain m → ℝ) :=
    { carrier := {g | Continuous g}
      zero_mem' := continuous_const
      add_mem' := fun {a b} ha hb => Continuous.add ha hb
      smul_mem' := fun c a ha => continuous_const.smul (show Continuous a from ha) }
  have i (a : W) : IntegrableOn a.val K :=
    (show Continuous a.val from a.property).continuousOn.integrableOn_compact cp
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun a => ∫ x in K, a.val x
      map_add' := fun a b => integral_add (i a) (i b)
      map_smul' := fun c a => integral_smul c a.val }
  obtain ⟨p,h⟩ := L.exists_extend
  exact ⟨p,fun f hf => DFunLike.congr_fun h ⟨f,hf⟩⟩

lemma variance (cp : IsCompact K) (df : Continuous f)
    (h : (∫ x in K, f x) = 0) (c : ℝ) :
    (∫ x in K, (f x)^2) ≤ ∫ x in K, (f x - c)^2 := by
  have a : IntegrableOn (fun x => (f x)^2) K := (df.pow 2).continuousOn.integrableOn_compact cp (μ:=volume)
  have b := (df.continuousOn.integrableOn_compact cp (μ:=volume)).const_mul (2*c)
  have d : IntegrableOn (fun _ => c^2) K := integrableOn_const cp.measure_lt_top.ne
  simp_rw [show ∀ x, (f x - c)^2 = (f x)^2 - 2*c*f x + c^2 by intro x;ring]
  have t : IntegrableOn (fun x => (f x)^2 - 2*c*f x) K := a.sub b
  rw [integral_add t d,integral_sub a b,integral_const_mul,h,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

def factor (m : ℕ) : ℝ := 4 * (2:ℝ)^Module.finrank ℝ (Domain m)

lemma local_zero (cp : IsCompact K) (cv : Convex ℝ K) (hr : 0 < r)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < r)
    (df : ContDiff ℝ ∞ f) (h : (∫ x in K, f x) = 0) :
    (∫ x in K, (f x)^2) ≤ (factor m * r^2) * ∫ x in K, ‖fderiv ℝ f x‖^2 := by
  by_cases p : volume K = 0
  · simp [Measure.restrict_eq_zero.mpr p]
  let g := fun z => r^2 * ‖fderiv ℝ f z‖^2
  have cg : Continuous g := continuous_const.mul
    ((df.continuous_fderiv (by simp)).norm.pow 2)
  have t (x) (hx : x ∈ K) (y) (hy : y ∈ K) (z) (_ : z ∈ K) :
      (fderiv ℝ f z (WeakGraph.speed x y))^2 ≤ g z := by
    have l : ‖WeakGraph.speed x y‖ ≤ r := by
      rw [show WeakGraph.speed x y = (1/2:ℝ) • (y-x) from by
        rw [WeakGraph.speed,neg_smul,smul_sub,sub_eq_add_neg,add_comm],norm_smul,
          Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),← dist_eq_norm]
      linarith [small y hy x hx]
    have e := ((fderiv ℝ f z).le_opNorm (WeakGraph.speed x y)).trans
      (mul_le_mul_of_nonneg_left l (norm_nonneg _))
    rw [Real.norm_eq_abs,mul_comm] at e
    unfold g
    rw [← mul_pow,← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr.le (norm_nonneg _))).mpr e
  obtain ⟨c,e⟩ := WeakGraph.convex_gap cp cv p df cg
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) t
  unfold g at e
  rw [integral_const_mul,←mul_assoc] at e
  exact (variance cp df.continuous h c).trans e

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}

lemma small_cells (s : Finset (Fin m × ℝ)) (hr : 0 < r) (cp : IsCompact K)
    (cv : Convex ℝ K) (sep : ∀ x ∈ K, ∀ y ∈ K, r ≤ dist x y → ∃ q ∈ s, separates q x y) :
    ∃ t : Finset (Probe (Domain m)), ∀ f, ContDiff ℝ ∞ f → (∀ l ∈ t, l f = 0) →
      (∫ x in K, (f x)^2) ≤ (factor m * r^2) * ∫ x in K, ‖fderiv ℝ f x‖^2 := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    obtain ⟨p,hp⟩ := continuous_probe cp
    refine ⟨{p},fun f df z => local_zero cp cv hr ?_ df ((hp _ df.continuous).symm.trans
      (z p (Finset.mem_singleton_self _)))⟩
    intro x hx y hy
    by_contra! h
    obtain ⟨a,ha,_⟩ := sep x hx y hy h
    exact Finset.notMem_empty a ha
  | @insert q s _ ih =>
    let A := K ∩ {x | x q.1 ≤ q.2}
    let B := K ∩ {x | q.2 ≤ x q.1}
    have a : IsCompact A := cp.inter_right (isClosed_le (continuous_apply _) continuous_const)
    have b : IsCompact B := cp.inter_right (isClosed_le continuous_const (continuous_apply _))
    have l : IsLinearMap ℝ (fun x : Domain m => x q.1) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    have t (x) (hx : x ∈ K) (y) (hy : y ∈ K) (d : r ≤ dist x y) (no : ¬ separates q x y) :
        ∃ i ∈ s, separates i x y := by
      obtain ⟨i,hi,h⟩ := sep x hx y hy d
      rcases Finset.mem_insert.mp hi with rfl|r
      · exact (no h).elim
      · exact ⟨i,r,h⟩
    obtain ⟨u,hu⟩ := ih a (cv.inter (convex_halfSpace_le l _)) (by
      intro x hx y hy d
      apply t x hx.1 y hy.1 d
      rintro (⟨_,h⟩|⟨_,h⟩)
      · exact (not_lt.mpr hy.2) h
      · exact (not_lt.mpr hx.2) h)
    obtain ⟨v,hv⟩ := ih b (cv.inter (convex_halfSpace_ge l _)) (by
      intro x hx y hy d
      apply t x hx.1 y hy.1 d
      rintro (⟨h,_⟩|⟨h,_⟩)
      · exact (not_lt.mpr hx.2) h
      · exact (not_lt.mpr hy.2) h)
    refine ⟨u ∪ v,fun f df z => ?_⟩
    rw [integral_halves (f:=fun x => (f x)^2) cp q (df.continuous.pow 2),
      integral_halves (f:=fun x => ‖fderiv ℝ f x‖^2) cp q ((df.continuous_fderiv (by simp)).norm.pow 2),mul_add]
    exact add_le_add (hu _ df (fun l hl => z l (Finset.mem_union_left _ hl)))
      (hv _ df (fun l hl => z l (Finset.mem_union_right _ hl)))

theorem scalar_cells (cp : IsCompact K) (cv : Convex ℝ K) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Finset (Probe (Domain m)), ∀ f, ContDiff ℝ ∞ f → (∀ l ∈ t, l f = 0) →
      (∫ x in K, (f x)^2) ≤ ε * ∫ x in K, ‖fderiv ℝ f x‖^2 := by
  have hp : 0 < factor m := by unfold factor; positivity
  let r := Real.sqrt (ε / factor m)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos he hp)
  obtain ⟨s,h⟩ := cuts cp hr
  have e : factor m * r^2 = ε := by
    rw [show r^2 = ε / factor m from Real.sq_sqrt (div_pos he hp).le,mul_div_cancel₀ _ hp.ne']
  simpa only [e] using small_cells s hr cp cv h

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}

lemma quadratic_ratio {E Y : Type} [TopologicalSpace E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {X : Set E} (cp : IsCompact X)
    {F G : E → Y → ℝ} (df : Continuous (uncurry F)) (dg : Continuous (uncurry G))
    (pos : ∀ x ∈ X, ∀ y ≠ 0, 0 < G x y)
    (fm : ∀ x c y, F x (c • y) = (c:ℝ)^2 * F x y)
    (gm : ∀ x c y, G x (c • y) = (c:ℝ)^2 * G x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ X, ∀ y, F x y ≤ C * G x y := by
  let S := Metric.sphere (0:Y) 1
  have nz (y : Y) (hy : y ∈ S) : y ≠ 0 := by
    intro h
    simpa [S,h] using hy
  have d : ContinuousOn (fun z : E × Y => F z.1 z.2 / G z.1 z.2) (X ×ˢ S) :=
    df.continuousOn.div dg.continuousOn (fun z hz => (pos z.1 hz.1 _ (nz _ hz.2)).ne')
  obtain ⟨C,b⟩ := (cp.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn d
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x hx y => ?_⟩
  by_cases z : y = 0
  · have a := fm x 0 y
    have q := gm x 0 y
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at a q
    rw [z,a,q,mul_zero]
  let c := ‖y‖⁻¹
  have c₀ : 0 < c := inv_pos.mpr (norm_pos_iff.mpr z)
  have m : c • y ∈ S := by
    rw [show S = Metric.sphere (0:Y) 1 from rfl,Metric.mem_sphere,dist_zero_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos c₀]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)
  have e := b (x,c • y) ⟨hx,m⟩
  rw [Real.norm_eq_abs] at e
  have k := (div_le_iff₀ (pos x hx _ (nz _ m))).mp ((le_abs_self _).trans
    (e.trans (le_max_left C 1)))
  rw [fm,gm,mul_left_comm (max C 1)] at k
  exact le_of_mul_le_mul_left k (sq_pos_of_pos c₀)

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] {e : I → E} {g : Domain m → E} {w : Domain m → ℝ} {P : E → E →L[ℝ] E}
  {X V : Set E} {U : Set (Domain m)} {u : E → ℝ}

def grad (e : I → E) (P : E → E →L[ℝ] E) (u : E → ℝ) (x : E) : ℝ :=
  ∑ i, (fderiv ℝ u x (P x (e i)))^2

lemma grad_nonneg (e : I → E) (P : E → E →L[ℝ] E) (u : E → ℝ) (x) : 0 ≤ grad e P u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma grad_cont (e : I → E) (p : ContDiff ℝ ∞ P) (d : ContDiff ℝ ∞ u) :
    Continuous (grad e P u) :=
  continuous_finsetSum _ fun _ _ => ((d.continuous_fderiv (by simp)).clm_apply
    (p.continuous.clm_apply continuous_const)).pow 2

lemma local_control (cp : IsCompact K) (dg : ContDiff ℝ ∞ g) (dw : Continuous w)
    (pw : ∀ y ∈ K, 0 < w y)
    (tot : ∀ L : E →L[ℝ] ℝ, (∀ i, L (e i) = 0) → L = 0)
    (fix : ∀ y ∈ K, ∀ v, P (g y) (fderiv ℝ g y v) = fderiv ℝ g y v) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ContDiff ℝ ∞ u → ∀ y ∈ K,
      ‖fderiv ℝ (u ∘ g) y‖^2 ≤ C * (w y * grad e P u (g y)) := by
  let F (x : Domain m) (L : E →L[ℝ] ℝ) := ‖L.comp (fderiv ℝ g x)‖^2
  let G (x : Domain m) (L : E →L[ℝ] ℝ) := w x * ∑ i, (L (e i))^2
  have df : Continuous (uncurry F) :=
    (continuous_snd.clm_comp ((dg.continuous_fderiv (by simp)).comp continuous_fst)).norm.pow 2
  have dG : Continuous (uncurry G) := (dw.comp continuous_fst).mul
    (continuous_finsetSum _ fun _ _ => (continuous_snd.clm_apply continuous_const).pow 2)
  have pos (x) (hx : x ∈ K) (L) (hL : L ≠ 0) : 0 < G x L := by
    apply mul_pos (pw x hx)
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro h
    apply hL
    exact tot _ (fun i => sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp h.symm i (Finset.mem_univ i)))
  have fm (x) (c : ℝ) (L) : F x (c • L) = c^2 * F x L := by
    unfold F
    rw [show (c • L).comp (fderiv ℝ g x) = c • L.comp (fderiv ℝ g x) by rfl,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have gm (x) (c : ℝ) (L) : G x (c • L) = c^2 * G x L := by
    simp only [G,_root_.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
    ring
  obtain ⟨C,hc,h⟩ := quadratic_ratio (F:=F) (G:=G) cp df dG pos fm gm
  refine ⟨C,hc,fun u du y hy => ?_⟩
  let L := (fderiv ℝ u (g y)).comp (P (g y))
  have eq : fderiv ℝ (u ∘ g) y = L.comp (fderiv ℝ g y) := by
    rw [fderiv_comp y (du.differentiable (by simp) _) (dg.differentiable (by simp) _)]
    ext v
    simp only [L,ContinuousLinearMap.comp_apply,fix y hy]
  rw [eq]
  exact h _ hy L

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] {e : I → E} {g : Domain m → E} {w : Domain m → ℝ} {P : E → E →L[ℝ] E}
  {X V : Set E} {U : Set (Domain m)} {u : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {inv : E → Domain m}

structure Chart (μ : Measure E) (X : Set E) (P : E → E →L[ℝ] E) (m : ℕ) where
  U : Set (Domain m)
  V : Set E
  g : Domain m → E
  r : E → Domain m
  w : Domain m → ℝ
  op : IsOpen U
  ov : IsOpen V
  z : 0 ∈ U
  dg : ContDiff ℝ ∞ g
  dr : ContDiff ℝ ∞ r
  dw : ContDiff ℝ ∞ w
  pos : ∀ y ∈ U, 0 < w y
  inside : ∀ y ∈ U, g y ∈ X ∩ V
  left : ∀ y ∈ U, r (g y) = y
  fix : ∀ y ∈ U, ∀ v, P (g y) (fderiv ℝ g y v) = fderiv ℝ g y v
  right : ∀ x ∈ X ∩ V, r x ∈ U ∧ g (r x) = x
  vol : μ.restrict V = ((volume.restrict U).withDensity
    (fun y => ENNReal.ofReal (w y))).map g

namespace Chart
variable (C : Chart μ X P m)

def window (C : Chart μ X P m) (K : Set (Domain m)) := C.V ∩ C.r ⁻¹' K

lemma window_meas (a : MeasurableSet K) : MeasurableSet (C.window K) :=
  C.ov.measurableSet.inter (C.dr.continuous.measurable a)

lemma change (a : MeasurableSet K) (s : K ⊆ C.U) (hu : Integrable u μ) :
    (∫ x in C.window K, u x ∂μ) = ∫ y in K, C.w y * u (C.g y) := by
  let T := C.window K
  have ht : MeasurableSet T := C.window_meas a
  have mp := C.dg.continuous.measurable
  have eq : C.g ⁻¹' T ∩ C.U = K := by
    ext y
    constructor
    · rintro ⟨⟨_,hy⟩,h⟩
      exact C.left y h ▸ (show C.r (C.g y) ∈ K from hy)
    · intro hy
      exact ⟨⟨(C.inside y (s hy)).2,show C.r (C.g y) ∈ K by rw [C.left y (s hy)]; exact hy⟩,s hy⟩
  have map := congrArg (fun ν : Measure E => ν.restrict T) C.vol
  rw [Measure.restrict_restrict ht,inter_eq_self_of_subset_left (show T ⊆ C.V from inter_subset_left),
    Measure.restrict_map mp ht,restrict_withDensity (mp ht),Measure.restrict_restrict (mp ht),eq] at map
  have mf : Integrable u (μ.restrict T) := hu.integrableOn
  change (∫ x in T, u x ∂μ) = _
  rw [map] at mf ⊢
  rw [integral_map C.dg.continuous.aemeasurable mf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (C.dw.continuous.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun a (fun y hy => ?_)
  rw [ENNReal.toReal_ofReal (C.pos y (s hy)).le,smul_eq_mul]

end Chart

lemma int_of_compact [IsFiniteMeasure μ] (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (d : Continuous u) : Integrable u μ := by
  obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn d.continuousOn
  exact (MemLp.of_bound (p:=2) d.aestronglyMeasurable C (car.mono b)).integrable (by norm_num)

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] {e : I → E} {g : Domain m → E} {w : Domain m → ℝ} {P : E → E →L[ℝ] E}
  {X V : Set E} {U : Set (Domain m)} {u : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {inv : E → Domain m}

variable [IsFiniteMeasure μ]

def TestCover (μ : Measure E) (e : I → E) (P : E → E →L[ℝ] E) (B : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : Finset (Probe E), ∀ u : E → ℝ, ContDiff ℝ ∞ u →
    (∀ l ∈ t, l u = 0) → (∫ x in B, (u x)^2 ∂μ) ≤ ε * ∫ x, grad e P u x ∂μ

lemma Chart.control (C : Chart μ X P m) (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (dp : ContDiff ℝ ∞ P) (tot : ∀ L : E →L[ℝ] ℝ, (∀ i, L (e i) = 0) → L = 0)
    (ck : IsCompact K) (cv : Convex ℝ K) (s : K ⊆ C.U) :
    TestCover μ e P (C.window K) := by
  classical
  obtain ⟨a,ha,b⟩ := local_control ck C.dg C.dw.continuous (fun y h => C.pos y (s h)) tot
    (P:=P) (fun y h => C.fix y (s h))
  obtain ⟨w,d⟩ := ck.exists_bound_of_continuousOn C.dw.continuous.continuousOn
  let R := max w 1
  have pR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro ε he
  let δ := ε / (R * a)
  have pd : 0 < δ := div_pos he (mul_pos pR ha)
  obtain ⟨t,h⟩ := scalar_cells ck cv pd
  let pull : (E → ℝ) →ₗ[ℝ] (Domain m → ℝ) :=
    { toFun := fun f => f ∘ C.g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨t.image (fun l => l.comp pull),fun u du z => ?_⟩
  have small := h (u ∘ C.g) (du.comp C.dg) (fun l hl => z _
    (Finset.mem_image_of_mem (fun l => l.comp pull) hl))
  have b₁ : (∫ x in C.window K, (u x)^2 ∂μ) ≤ R * ∫ y in K, ((u ∘ C.g) y)^2 := by
    have c : Continuous (fun y => ((u ∘ C.g) y)^2) := (du.continuous.comp C.dg.continuous).pow 2
    rw [C.change ck.measurableSet s (int_of_compact cp car (u:=fun x => (u x)^2)
      (du.continuous.pow 2)),←integral_const_mul]
    refine setIntegral_mono_on ((C.dw.continuous.mul c).continuousOn.integrableOn_compact ck)
      ((continuous_const.mul c).continuousOn.integrableOn_compact ck) ck.measurableSet ?_
    intro y hy
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((d _ hy).trans (le_max_left w 1))))
      (sq_nonneg _)
  have b₂ : (∫ y in K, ‖fderiv ℝ (u ∘ C.g) y‖^2) ≤ a * ∫ x, grad e P u x ∂μ := by
    have ds := grad_cont e dp du
    have int := int_of_compact cp car ds
    have k := setIntegral_le_integral (s:=C.window K) int (Eventually.of_forall (grad_nonneg e P u))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left k ha.le)
    rw [C.change ck.measurableSet s int,←integral_const_mul]
    exact setIntegral_mono_on ((((du.comp C.dg).continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact ck)
      ((continuous_const.mul (C.dw.continuous.mul (ds.comp C.dg.continuous))).continuousOn.integrableOn_compact ck)
      ck.measurableSet (b _ du)
  refine b₁.trans (le_trans (mul_le_mul_of_nonneg_left (small.trans
    (mul_le_mul_of_nonneg_left b₂ pd.le)) pR.le) ?_)
  have eq : R * (δ * a) = ε := by
    rw [←mul_assoc,mul_comm R, mul_assoc,show δ = ε / (R*a) from rfl,
      div_mul_cancel₀ _ (mul_pos pR ha).ne']
  rw [←mul_assoc δ,←mul_assoc R,eq]

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] {e : I → E} {g : Domain m → E} {w : Domain m → ℝ} {P : E → E →L[ℝ] E}
  {X V : Set E} {U : Set (Domain m)} {u : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {inv : E → Domain m}

lemma pack {D : Type} [AddCommGroup D] [Module ℝ D] (s : Finset (D →ₗ[ℝ] ℝ)) :
    ∃ q : D →ₗ[ℝ] (Fin s.card → ℝ), ∀ u, q u = 0 → ∀ l ∈ s, l u = 0 := by
  let j : ↥s ≃ Fin s.card := s.equivFin
  refine ⟨LinearMap.pi (fun i => (j.symm i).val),fun u eq l hl => ?_⟩
  have k : (j.symm (j ⟨l,hl⟩)).val u = 0 := congrFun eq (j ⟨l,hl⟩)
  simpa only [Equiv.symm_apply_apply] using k

variable [IsFiniteMeasure μ]

theorem global_control (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (loc : ∀ x ∈ X, ∃ T : Set E, MeasurableSet T ∧ x ∈ interior T ∧ TestCover μ e P T)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∃ p : (E → ℝ) →ₗ[ℝ] (Fin m → ℝ), ∀ u : E → ℝ, ContDiff ℝ ∞ u → p u = 0 →
      (∫ x, (u x)^2 ∂μ) ≤ ε * ∫ x, grad e P u x ∂μ := by
  classical
  choose T mt mi good using fun x : ↥X => loc x.val x.property
  have cov : X ⊆ ⋃ i, interior (T i) := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mi _⟩
  obtain ⟨s,h⟩ := cp.elim_finite_subcover _ (fun i => isOpen_interior) cov
  let δ := ε / (s.card + 1 : ℝ)
  have pd : 0 < δ := by unfold δ; positivity
  choose L bound using fun i => good i δ pd
  obtain ⟨p,van⟩ := pack (s.biUnion L)
  refine ⟨_,p,fun u du z => ?_⟩
  let f (x) := (u x)^2
  have mf : Integrable f μ := int_of_compact cp car (du.continuous.pow 2)
  let q (i) := (T i).indicator f
  have iq (i) (_ : i ∈ s) : Integrable (q i) μ := mf.indicator (mt i)
  have le : f ≤ᵐ[μ] fun x => ∑ i ∈ s, q i x := by
    filter_upwards [car] with x hx
    obtain ⟨i,hi,t⟩ := mem_iUnion₂.mp (h hx)
    have a (j : ↥X) (_ : j ∈ s) : 0 ≤ q j x := by
      by_cases m : x ∈ T j
      · simpa only [q,indicator_of_mem m,f] using sq_nonneg (u x)
      · simp [q,m]
    have r := Finset.single_le_sum a hi
    rw [show q i x = f x from indicator_of_mem (interior_subset t) _] at r
    exact r
  let G := ∫ x, grad e P u x ∂μ
  have b : (∑ i ∈ s, ∫ x, q i x ∂μ) ≤ ∑ _ ∈ s, δ * G := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [show q i = (T i).indicator f from rfl,integral_indicator (mt i)]
    exact bound i u du (fun l hl => van _ z _ (Finset.mem_biUnion.mpr ⟨i,hi,hl⟩))
  refine (integral_mono_ae mf (integrable_finsetSum _ iq) le).trans ?_
  rw [integral_finsetSum _ iq]
  refine b.trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc]
  have e' : (s.card:ℝ) * δ ≤ ε := by
    rw [show δ = ε / (s.card + 1 : ℝ) from rfl,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  exact mul_le_mul_of_nonneg_right e' (integral_nonneg (grad_nonneg e P u))

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}

open OMA.S_wp_hodge_conjecture

theorem on_variety : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n X cp E P dp I e μ fin car loc ε he
  have tot (L : HSpace n →L[ℝ] ℝ) (z : ∀ i, L (e i) = 0) : L = 0 := by
    ext v
    have sum : ∑ i : I, ((v i).re • e (.inl i) + (v i).im • e (.inr i)) = v := by
      unfold e
      change ∑ i : Fin (n+1) × Fin (n+1), ((v i).re • (Pi.single i 1 : HSpace n) + (v i).im • (Pi.single i Complex.I : HSpace n)) = v
      funext j
      simp [Finset.sum_apply,Pi.add_apply,Pi.single_apply,Complex.real_smul,Finset.sum_add_distrib,Complex.re_add_im]
    rw [←sum,map_sum]
    simp only [map_add,map_smul,z,smul_zero,add_zero,Finset.sum_const_zero]
    rfl
  refine global_control (e:=e) (P:=P) cp car ?_ he
  intro x mx
  obtain ⟨m,_,U,V,g,r,w,op,ov,mz,eq,dg,dr,dw,b,k,vol,_⟩ := loc x mx
  let C : Chart μ X P m :=
    ⟨U,V,g,r,w,op,ov,mz,dg,dr,dw,fun y h => (b y h).1,fun y h => (b y h).2.1,
      fun y h => (b y h).2.2.1,fun y h => (b y h).2.2.2,k,vol⟩
  obtain ⟨a,pa,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds mz)
  let B := Metric.closedBall (0 : Domain m) a
  have ck : IsCompact B := isCompact_closedBall _ _
  refine ⟨C.window B,C.window_meas ck.measurableSet,?_,
    C.control cp car dp tot ck (convex_closedBall _ _) s⟩
  have xv : x ∈ V := eq ▸ (C.inside _ C.z).2
  have er : r x = 0 := by rw [←eq]; exact C.left _ C.z
  exact mem_interior_iff_mem_nhds.mpr (inter_mem (ov.mem_nhds xv)
    (dr.continuous.continuousAt.preimage_mem_nhds (er ▸ Metric.closedBall_mem_nhds _ pa)))

end
end ScalarMoments

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact ScalarMoments.on_variety
