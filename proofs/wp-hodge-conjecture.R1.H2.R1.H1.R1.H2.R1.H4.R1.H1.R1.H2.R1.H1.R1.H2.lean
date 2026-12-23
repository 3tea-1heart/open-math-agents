import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

section

/-!
# Interior regularity from estimates on compactly supported tests

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

This proof works in every finite real dimension, with no symmetry
assumption on the coefficient matrix. The local problem asks for
a smooth function agreeing almost everywhere near zero. It places
no boundary or global ellipticity conditions on the input.

For Q = 1 minus the Laplacian, integrations by parts control each
second derivative by the L2 norm of Q applied to the test. The
range estimate uses normalized symmetric translation differences
and the supremum of a functional on translates. Hahn-Banach
extends an estimate from the range of Q to all tests. I apply this
to a seminorm adding epsilon times all first derivative norms.
A small perturbation argument absorbs half of a simultaneous bound,
then epsilon tends to zero. Commutation with coordinate derivatives
iterates the estimate for a family of functionals. Approximation
at powers of Q and a pointwise estimate from one-dimensional
integration give a smooth density for each functional.

For the local equation I multiply the deviation of the transposed
matrix from the identity by a cutoff in a sufficiently small set.
I use the family of smooth compact densities and local products of
the input functional with tests. The commutator with multiplication
has only first derivatives. The weak identity handles the localized
principal term. A second cutoff equal to one near zero and equality
of integrals against all tests give the requested germ.

This formalizes a case of classical elliptic regularity. Background
on the method of freezing coefficients and Sobolev estimates can be
found in L. C. Evans, Partial Differential Equations, Chapters 5-6.
The proof here is by dual estimates and uses Mathlib's test functions,
Hahn-Banach theorem, integration by parts and fundamental lemma.
The parent reduction supplies the elementary support lemma.

https://github.com/William7743/open-math-agents/commit/4b9e86c6436c51a718db8deb9904d7d83b7ded88
-/

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] 
  {ι : Type} [Fintype ι]

abbrev T (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : TopologicalSpace.Opens E), ℝ)

def D (v : E) : T E →ₗ[ℝ] T E :=
  (TestFunction.lineDerivCLM ℝ v : T E →L[ℝ] T E).toLinearMap

lemma D_apply (v : E) (f : T E) (x : E) : D v f x = fderiv ℝ f x v := by
  change (TestFunction.fderivCLM ℝ ⊤ ⊤ f) x v = _
  rw [TestFunction.fderivCLM_apply_of_le _ le_top]

lemma smooth (f : T E) : ContDiff ℝ ∞ f := f.contDiff

lemma diff (f : T E) : Differentiable ℝ f := (smooth f).differentiable (by simp)

lemma DD_apply (u v : E) (f : T E) (x : E) :
    D u (D v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  rw [D_apply, show ⇑(D v f) = fun y => fderiv ℝ f y v from funext (D_apply _ _)]
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((smooth f).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

lemma commute (u v : E) (f : T E) : D u (D v f) = D v (D u f) := by
  apply TestFunction.ext
  intro x
  rw [DD_apply,DD_apply]
  exact (smooth f).contDiffAt.isSymmSndFDerivAt (by simp; decide) u v

def Q (e : ι → E) : T E →ₗ[ℝ] T E :=
  LinearMap.id - ∑ i, (D (e i)).comp (D (e i))

lemma Q_apply (e : ι → E) (f : T E) :
    Q e f = f - ∑ i, D (e i) (D (e i) f) := by
  simp [Q, LinearMap.sum_apply]

lemma Q_commute (e : ι → E) (v : E) (f : T E) : Q e (D v f) = D v (Q e f) := by
  rw [Q_apply,Q_apply,map_sub,map_sum]
  exact congrArg (f := fun z => D v f - z) (Finset.sum_congr rfl (fun i _ => by
    rw [commute (e i) v,commute (e i) v]))
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma test_mem (f : T E) : MemLp f 2 (volume : Measure E) :=
  (smooth f).continuous.memLp_of_hasCompactSupport f.hasCompactSupport

def embed : T E →ₗ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun f := (test_mem f).toLp f
  map_add' f g := (test_mem f).toLp_add (test_mem g)
  map_smul' c f := (test_mem f).toLp_const_smul c

lemma inner_test (f g : T E) :
    ⟪embed f,embed g⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hf : ⇑(embed f) =ᵐ[volume] f := (test_mem f).coeFn_toLp
  have hg : ⇑(embed g) =ᵐ[volume] g := (test_mem g).coeFn_toLp
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

lemma prod_int (f g : T E) : Integrable (fun x => f x * g x) (volume : Measure E) :=
  ((smooth f).continuous.mul (smooth g).continuous).integrable_of_hasCompactSupport
    (f.hasCompactSupport.mul_right)

lemma ibp (v : E) (f g : T E) :
    ⟪embed f,embed (D v g)⟫_ℝ = -⟪embed (D v f),embed g⟫_ℝ := by
  rw [inner_test,inner_test]
  have a := prod_int (D v f) g
  have b := prod_int f (D v g)
  simp only [D_apply] at a b ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable a b (prod_int f g)
    (fun x _ => diff f x) (fun x _ => diff g x)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma energy (e : ι → E) (f g : T E) :
    ⟪embed f,embed (Q e g)⟫_ℝ =
      ⟪embed f,embed g⟫_ℝ + ∑ i, ⟪embed (D (e i) f),embed (D (e i) g)⟫_ℝ := by
  rw [Q_apply,map_sub,map_sum,inner_sub_right,inner_sum]
  simp only [ibp,Finset.sum_neg_distrib,sub_neg_eq_add]

def energySq (e : ι → E) (f : T E) :=
  ‖embed f‖^2 + ∑ i, ‖embed (D (e i) f)‖^2

lemma diagonal (e : ι → E) (f : T E) :
    ⟪embed f,embed (Q e f)⟫_ℝ = energySq e f := by
  simp only [energy, energySq,real_inner_self_eq_norm_sq]

lemma twice (e : ι → E) (f : T E) :
    ‖embed (Q e f)‖^2 = energySq e f + ∑ i, energySq e (D (e i) f) := by
  rw [←real_inner_self_eq_norm_sq,energy,real_inner_comm (embed f),diagonal]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Q_commute,real_inner_comm,diagonal]

lemma in_energy (e : ι → E) (f : T E) :
    ‖embed f‖^2 ≤ energySq e f := le_add_of_nonneg_right (Finset.sum_nonneg
      (fun _ _ => sq_nonneg _))

lemma energy_nonneg (e : ι → E) (f : T E) : 0 ≤ energySq e f :=
  (sq_nonneg _).trans (in_energy e f)

lemma grad_in_energy (e : ι → E) (i : ι) (f : T E) :
    ‖embed (D (e i) f)‖^2 ≤ energySq e f := by
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  exact Finset.single_le_sum (f := fun j => ‖embed (D (e j) f)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma energy_le (e : ι → E) (f : T E) :
    energySq e f ≤ ‖embed (Q e f)‖^2 := by
  rw [twice]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => energy_nonneg _ _))

lemma grad_energy_le (e : ι → E) (i : ι) (f : T E) :
    energySq e (D (e i) f) ≤ ‖embed (Q e f)‖^2 := by
  rw [twice]
  refine le_add_of_nonneg_of_le (energy_nonneg e f) ?_
  exact Finset.single_le_sum (f := fun j => energySq e (D (e j) f))
    (fun _ _ => energy_nonneg _ _) (Finset.mem_univ i)

lemma base_le (e : ι → E) (f : T E) : ‖embed f‖ ≤ ‖embed (Q e f)‖ :=
  le_of_sq_le_sq ((in_energy e f).trans (energy_le e f)) (norm_nonneg _)

lemma grad_le (e : ι → E) (i : ι) (f : T E) :
    ‖embed (D (e i) f)‖ ≤ ‖embed (Q e f)‖ :=
  le_of_sq_le_sq ((grad_in_energy e i f).trans (energy_le e f)) (norm_nonneg _)

lemma hess_le (e : ι → E) (i j : ι) (f : T E) :
    ‖embed (D (e i) (D (e j) f))‖ ≤ ‖embed (Q e f)‖ :=
  le_of_sq_le_sq ((grad_in_energy e i _).trans (grad_energy_le e j f)) (norm_nonneg _)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

def shift (a : E) : T E →ₗ[ℝ] T E where
  toFun f := ⟨fun x => f (x+a), (smooth f).comp (contDiff_id.add contDiff_const),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a), Set.subset_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma shift_apply (a : E) (f : T E) (x : E) : shift a f x = f (x+a) := rfl

lemma shift_shift (a b : E) (f : T E) : shift a (shift b f) = shift (a+b) f := by
  exact TestFunction.ext (fun x => by simp [add_assoc])

@[simp] lemma shift_zero (f : T E) : shift (0 : E) f = f := by
  exact TestFunction.ext (fun x => by simp)

lemma D_shift (v a : E) (f : T E) : D v (shift a f) = shift a (D v f) := by
  apply TestFunction.ext
  intro x
  rw [D_apply,shift_apply,D_apply]
  have h := (diff f (x+a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  change (fderiv ℝ (f ∘ fun y => id y+a) x) v = _
  rw [h.fderiv]
  rfl

lemma Q_shift (e : ι → E) (a : E) (f : T E) : Q e (shift a f) = shift a (Q e f) := by
  simp only [Q_apply,D_shift,map_sub,map_sum]

def err (v : E) (t : ℝ) : T E →ₗ[ℝ] T E :=
  (t^2)⁻¹ • (shift (t • v) + shift ((-t) • v) - (2 : ℝ) • LinearMap.id) -
    (D v).comp (D v)

lemma err_apply (v : E) (t : ℝ) (f : T E) :
    err v t f = (t^2)⁻¹ • (shift (t • v) f + shift ((-t) • v) f - (2 : ℝ) • f) -
      D v (D v f) := rfl

lemma D_err (u v : E) (t : ℝ) (f : T E) : D u (err v t f) = err v t (D u f) := by
  simp only [err_apply,map_sub,map_add,map_smul,D_shift]
  rw [commute u v,commute u v]

lemma line (f : T E) (x v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (D v f (x + s • v)) s := by
  rw [D_apply]
  have h : HasDerivAt (fun t : ℝ => x + t • v) v s := by
    simpa using (((hasDerivAt_id' s).smul_const v).const_add x)
  exact (diff f _).hasFDerivAt.comp_hasDerivAt s h

lemma mean_diff (f : T E) (x v : E) {t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ, |s| ≤ t ∧ err v t f x = D v (D v f) (x + s • v) - D v (D v f) x := by
  let F := fun s : ℝ => f (x + s • v)
  let G := fun s : ℝ => D v f (x + s • v)
  let H := fun s : ℝ => D v (D v f) (x + s • v)
  have d₁ : ∀ s, HasDerivAt F (G s) s := line f x v
  have d₂ : ∀ s, HasDerivAt G (H s) s := line (D v f) x v
  have d₃ : ∀ s, HasDerivAt (fun r => F (r+t) - F r) (G (s+t) - G s) s := by
    intro s
    have h := (d₁ (s+t)).comp s ((hasDerivAt_id' s).add_const t)
    rw [mul_one] at h
    exact h.sub (d₁ s)
  obtain ⟨c,hc,dc⟩ := exists_hasDerivAt_eq_slope _ _ (neg_lt_zero.mpr ht)
    (continuous_iff_continuousAt.mpr (fun x => (d₃ x).continuousAt)).continuousOn
    (fun x _ => d₃ x)
  obtain ⟨s,hs,ds⟩ := exists_hasDerivAt_eq_slope G H (show c < c+t by linarith)
    (continuous_iff_continuousAt.mpr (fun x => (d₂ x).continuousAt)).continuousOn
    (fun x _ => d₂ x)
  refine ⟨s,abs_le.mpr ⟨by linarith [hs.1,hc.1],by linarith [hs.2,hc.2]⟩,?_⟩
  change (t^2)⁻¹ * (F t + F (-t) - 2 * f x) - D v (D v f) x = H s - _
  have h0 : F 0 = f x := by simp [F]
  simp only [zero_add,neg_add_cancel,sub_neg_eq_add,h0] at dc
  rw [ds,dc,show c+t-c=t by ring]
  field_simp
  ring
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma shift_norm (a : E) (f : T E) : ‖embed (shift a f)‖ = ‖embed f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,inner_test,inner_test]
  exact integral_add_right_eq_self (fun x => f x * f x) a

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

open Metric

lemma err_tendsto (v : E) (f : T E) (x : E) :
    Tendsto (fun t : ℝ => err v t f x) (𝓝[>] 0) (𝓝 0) := by
  have h := (line (D v (D v f)) x v 0).continuousAt
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,q⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ,hδ,?_⟩
  intro t ht ht'
  change 0 < t at ht
  obtain ⟨s,hs,eq⟩ := mean_diff f x v ht
  rw [Real.dist_eq,sub_zero,abs_of_pos ht] at ht'
  have z := q (show dist s 0 < δ by rw [Real.dist_eq,sub_zero]; exact hs.trans_lt ht')
  simpa [eq,Real.dist_eq] using z

lemma small_shift_support (F : T E) (v : E) :
    ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ∀ s : ℝ, |s| ≤ 1 → F (x + s • v) = 0 := by
  obtain ⟨r,hr⟩ := F.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨closedBall 0 (r + ‖v‖), isCompact_closedBall _ _, ?_⟩
  intro x hx s hs
  by_contra hn
  have q := hr (subset_tsupport _ (show x+s • v ∈ support F from hn))
  rw [mem_closedBall,dist_zero_right] at q
  apply hx
  rw [mem_closedBall,dist_zero_right]
  calc
    ‖x‖ = ‖(x + s • v) - s • v‖ := by simp
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add q (by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs))

lemma err_dominated (v : E) (f : T E) :
    ∃ g : E → ℝ, Integrable g ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ x, ‖err v t f x * err v t f x‖ ≤ g x := by
  let F := D v (D v f)
  obtain ⟨K,hK,h⟩ := small_shift_support F v
  obtain ⟨M,hM⟩ := (smooth F).continuous.bounded_above_of_compact_support F.hasCompactSupport
  refine ⟨K.indicator (fun _ => (M+M)^2),
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne),?_⟩
  intro t ht h₁ x
  obtain ⟨s,hs,z⟩ := mean_diff f x v ht
  change err v t f x = F (x+s • v) - F x at z
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,norm_mul,z,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))) _
  · have q : F x = 0 := by simpa using h x hx 0 (by simp)
    simp [z,q,h x hx s (hs.trans h₁),indicator_of_notMem hx]

lemma error_norm (v : E) (f : T E) :
    Tendsto (fun t : ℝ => ‖embed (err v t f)‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨g,hg,h⟩ := err_dominated v f
  have ht : Tendsto (fun t : ℝ => ∫ x, err v t f x * err v t f x)
      (𝓝[>] 0) (𝓝 (∫ _x : E, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0) g
    · exact Eventually.of_forall (fun t => (prod_int _ _).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht'
      exact Eventually.of_forall (h t ht (le_of_lt ht'))
    · exact hg
    · exact Eventually.of_forall (fun x => by
        simpa using (err_tendsto v f x).mul (err_tendsto v f x))
  simp only [integral_zero, ← inner_test, real_inner_self_eq_norm_sq] at ht
  simpa using ht.sqrt

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

/-- Translation invariance and convergence of symmetric differences. -/
structure Regular (p : Seminorm ℝ (T E)) : Prop where
  isometry : ∀ a f, p (shift a f) = p f
  limit : ∀ v f, Tendsto (fun t : ℝ => p (err v t f)) (𝓝[>] 0) (𝓝 0)

lemma sup_trick {E' : Type} [Nonempty E'] (F : E' → ℝ) (_b : BddAbove (range F))
    {a r : ℝ} (hr : 0 ≤ r) (h : ∀ x, F x ≤ r * (sSup (range F) - F x) + a) :
    sSup (range F) ≤ a := by
  have hp : 0 < r + 1 := by linarith
  have h₀ : sSup (range F) ≤ (r * sSup (range F) + a)/(r+1) := by
    apply csSup_le (range_nonempty F)
    rintro _ ⟨x,rfl⟩
    apply (le_div_iff₀ hp).2
    linarith [h x]
  linarith [(le_div_iff₀ hp).1 h₀]

lemma test_sup {p : Seminorm ℝ (T E)} (hp : Regular p)
    (L : T E →ₗ[ℝ] ℝ) (bound : ∀ f, |L f| ≤ p f)
    (e : ι → E) (ann : ∀ f, L (Q e f) = 0)
    (f : T E) {t : ℝ} (ht : 0 < t) :
    L f ≤ ∑ i, p (err (e i) t f) := by
  let F := fun x => L (shift x f)
  let s := sSup (range F)
  have b : BddAbove (range F) := by
    refine ⟨p f, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact (le_abs_self _).trans ((bound _).trans_eq (hp.isometry x f))
  have up : ∀ x, F x ≤ s := fun x => le_csSup b (mem_range_self x)
  have h0 : L f ≤ s := by simpa [F] using up 0
  refine h0.trans (sup_trick F b (r := (Fintype.card ι : ℝ) * ((t^2)⁻¹ * 2)) (by positivity) ?_)
  intro x
  have hQ := ann (shift x f)
  rw [Q_shift,Q_apply,map_sub,map_sum,map_sub,map_sum,sub_eq_zero] at hQ
  have hs (i : ι) : L (shift x (D (e i) (D (e i) f))) ≤
      (t^2)⁻¹ * 2 * (s - F x) + p (err (e i) t f) := by
    have hd := (abs_le.mp (bound (shift x (err (e i) t f)))).1
    rw [hp.isometry] at hd
    have de : L (shift x (err (e i) t f)) =
        (t^2)⁻¹ * (F (x+t • e i) + F (x+(-t) • e i) - 2 * F x) -
          L (shift x (D (e i) (D (e i) f))) := by
      simp only [err_apply,map_sub,map_smul,map_add,shift_shift,smul_eq_mul,F]
    rw [de] at hd
    have ha := mul_le_mul_of_nonneg_left
      (add_le_add (up (x+t • e i)) (up (x+(-t) • e i))) (show 0 ≤ (t^2)⁻¹ by positivity)
    dsimp only [F] at ha hd ⊢
    linarith only [ha,hd]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [← hQ,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_assoc] at he
  exact he

lemma homogeneous {p : Seminorm ℝ (T E)} (hp : Regular p)
    (L : T E →ₗ[ℝ] ℝ) (bound : ∀ f, |L f| ≤ p f)
    (e : ι → E) (ann : ∀ f, L (Q e f) = 0) (f : T E) :
    L f = 0 := by
  have h (g : T E) : L g ≤ 0 := by
    have z : Tendsto (fun t : ℝ => ∑ i, p (err (e i) t g)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finset_sum Finset.univ (fun i _ => hp.limit (e i) g)
    exact ge_of_tendsto z (Eventually.mono self_mem_nhdsWithin (fun _ ht =>
      test_sup hp L bound e ann g ht))
  have z := h (-f)
  rw [map_neg] at z
  exact le_antisymm (h f) (neg_nonpos.mp z)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

lemma Regular.add {p q : Seminorm ℝ (T E)} (hp : Regular p) (hq : Regular q) :
    Regular (p + q) where
  isometry a f := by simp only [Seminorm.add_apply,hp.isometry,hq.isometry]
  limit v f := by simpa only [add_zero,Seminorm.add_apply] using (hp.limit v f).add (hq.limit v f)

lemma dense_estimate {p q : Seminorm ℝ (T E)} (hp : Regular p) (hq : Regular q)
    (L : T E →ₗ[ℝ] ℝ) (hl : ∀ f, |L f| ≤ p f)
    (e : ι → E) (im : ∀ f, |L (Q e f)| ≤ q (Q e f)) (g : T E) : |L g| ≤ q g := by
  let S := LinearMap.range (Q e)
  have h : ∀ x : S, (L.domRestrict S) x ≤ q x := by
    rintro ⟨y,⟨f,rfl⟩⟩
    exact (le_abs_self _).trans (im f)
  obtain ⟨G,hG,hb⟩ := Module.Dual.exists_extension_of_le_seminorm_real S (L.domRestrict S) h
  have h₁ (f : T E) : |(L-G) f| ≤ (p+q) f :=
    (abs_sub _ _).trans (add_le_add (hl f) (hb f))
  have h₂ (f : T E) : (L-G) (Q e f) = 0 := by
    change L (Q e f) - G (Q e f) = 0
    exact sub_eq_zero.mpr (hG ⟨Q e f,LinearMap.mem_range_self _ _⟩).symm
  have z := homogeneous (hp.add hq) (L-G) h₁ e h₂ g
  rw [LinearMap.sub_apply,sub_eq_zero] at z
  exact z.symm ▸ hb g

lemma eval_sum (s : Finset ι) (p : ι → Seminorm ℝ (T E)) (f : T E) :
    (∑ i ∈ s, p i) f = ∑ i ∈ s, p i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def weight (e : ι → E) (ε : ℝ) (f : T E) : ℝ :=
  ‖embed f‖ + ε * ∑ i, ‖embed (D (e i) f)‖

def lp : Seminorm ℝ (T E) := (normSeminorm ℝ _).comp embed

def wnorm (e : ι → E) (ε C : ℝ) : Seminorm ℝ (T E) :=
  C.toNNReal • (lp + ε.toNNReal • ∑ i, lp.comp (D (e i)))

lemma wnorm_apply (e : ι → E) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (f : T E) :
    wnorm e ε C f = C * weight e ε f := by
  simp only [wnorm,Seminorm.smul_apply,Seminorm.add_apply,eval_sum,Seminorm.comp_apply,
    NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ hε,Real.coe_toNNReal _ hC]
  rfl

lemma weight_reg (e : ι → E) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) :
    Regular (wnorm e ε C) where
  isometry a f := by simp only [wnorm_apply e hε hC,weight,D_shift,shift_norm]
  limit v f := by
    have h : Tendsto (fun t : ℝ => ∑ i, ‖embed (err v t (D (e i) f))‖)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => error_norm v (D (e i) f))
    simp only [wnorm_apply e hε hC,weight,D_err]
    simpa using ((error_norm v f).add (h.const_mul ε)).const_mul C

lemma lift_estimate (e : ι → E) (L : T E →ₗ[ℝ] ℝ)
    {ε C M : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (old : ∀ f, |L f| ≤ M * weight e ε f)
    (im : ∀ f, |L (Q e f)| ≤ C * weight e ε (Q e f)) (g : T E) :
    |L g| ≤ C * weight e ε g := by
  simp_rw [← wnorm_apply e hε hC] at im ⊢
  simp_rw [← wnorm_apply e hε hM] at old
  exact dense_estimate (weight_reg e hε hM) (weight_reg e hε hC) L old e im g

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def prod (a : T E) : T E →ₗ[ℝ] T E where
  toFun f := ⟨fun x => a x * f x,(smooth a).mul (smooth f),
    f.hasCompactSupport.mul_left,Set.subset_univ _⟩
  map_add' f g := TestFunction.ext (fun x => mul_add (a x) (f x) (g x))
  map_smul' c f := TestFunction.ext (fun x => mul_left_comm (a x) c (f x))

@[simp] lemma prod_apply (a f : T E) (x : E) : prod a f x = a x * f x := rfl

lemma leibniz (a f : T E) (v : E) :
    D v (prod a f) = prod (D v a) f + prod a (D v f) := by
  apply TestFunction.ext
  intro x
  rw [D_apply]
  change fderiv ℝ (⇑a * ⇑f) x v = D v a x * f x + a x * D v f x
  rw [D_apply,D_apply,fderiv_mul (diff a x) (diff f x)]
  simp [mul_comm,add_comm]

lemma weight_nonneg (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (f : T E) : 0 ≤ weight e ε f :=
  add_nonneg (norm_nonneg _) (mul_nonneg hε (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

lemma weight_base (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (f : T E) : ‖embed f‖ ≤ weight e ε f :=
  le_add_of_nonneg_right (mul_nonneg hε (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

lemma weight_grad (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (i : ι) (f : T E) :
    ε * ‖embed (D (e i) f)‖ ≤ weight e ε f := by
  refine le_add_of_nonneg_of_le (norm_nonneg _) (mul_le_mul_of_nonneg_left ?_ hε)
  exact Finset.single_le_sum (f := fun j => ‖embed (D (e j) f)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma prod_le (a : T E) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ x, ‖a x‖ ≤ B) (f : T E) :
    ‖embed (prod a f)‖ ≤ B * ‖embed f‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hB (norm_nonneg _))
  rw [mul_pow, ←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_test,
    inner_test,←integral_const_mul]
  apply integral_mono (prod_int _ _) ((prod_int f f).const_mul _)
  intro x
  simp only [prod_apply]
  have h : (a x)^2 ≤ B^2 := by
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (ha x) 2
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (f x))]

lemma prod_weight (e : ι → E) (a : T E) {B K ε : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (ha : ∀ x, ‖a x‖ ≤ B) (hd : ∀ i x, ‖D (e i) a x‖ ≤ K) (f : T E) :
    weight e ε (prod a f) ≤ B * weight e ε f +
      ε * (Fintype.card ι : ℝ) * K * ‖embed f‖ := by
  have h (i : ι) : ‖embed (D (e i) (prod a f))‖ ≤ K * ‖embed f‖ + B * ‖embed (D (e i) f)‖ := by
    rw [leibniz,map_add]
    exact (norm_add_le _ _).trans (add_le_add (prod_le _ hK (hd i) f) (prod_le _ hB ha _))
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum] at z
  unfold weight
  exact (add_le_add (prod_le _ hB ha f) (mul_le_mul_of_nonneg_left z hε)).trans_eq (by ring)

lemma hess_weight (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (i j : ι) (f : T E) :
    weight e ε (D (e i) (D (e j) f)) ≤ weight e ε (Q e f) := by
  refine add_le_add (hess_le e i j f) (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) ?_) hε)
  intro k _
  rw [commute (e k) (e i),commute (e k) (e j),←Q_commute]
  exact hess_le _ _ _ _

lemma basic_weight (e : ι → E) (i : ι) (f : T E) :
    weight e 1 (D (e i) f) ≤ (1 + (Fintype.card ι : ℝ)) * ‖embed (Q e f)‖ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hess_le e j i f)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [weight,one_mul,add_mul,one_mul]
  exact add_le_add (grad_le _ _ _) h

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def perturb (e : ι → E) (a : ι → ι → T E) : T E →ₗ[ℝ] T E :=
  ∑ i, ∑ j, (D (e i)).comp ((prod (a i j)).comp (D (e j)))

def P (e : ι → E) (a : ι → ι → T E) : T E →ₗ[ℝ] T E :=
  Q e + perturb e a

lemma perturb_apply (e : ι → E) (a : ι → ι → T E) (f : T E) :
    perturb e a f = ∑ i, ∑ j, D (e i) (prod (a i j) (D (e j) f)) := by
  simp only [perturb,LinearMap.sum_apply,LinearMap.comp_apply]

lemma uniform_const {R : ι → ℝ → Prop} (ex : ∀ i, ∃ c : ℝ, R i c)
    (mono : ∀ i c d, R i c → c ≤ d → R i d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, R i C := by
  choose c hc using ex
  obtain ⟨b,hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨max 0 b,le_max_left _ _,fun i => mono i _ _ (hc i)
    ((hb (mem_range_self i)).trans (le_max_right _ _))⟩

lemma deriv_bounds (e : ι → E) (a : ι → ι → T E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i j k x, ‖D (e k) (a i j) x‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := uniform_const (ι := ι × ι × ι)
    (R := fun p c => ∀ x, ‖D (e p.2.2) (a p.1 p.2.1) x‖ ≤ c)
    (fun p => (smooth _).continuous.bounded_above_of_compact_support
      (D (e p.2.2) (a p.1 p.2.1)).hasCompactSupport)
    (fun _ _ _ h hd x => (h x).trans hd)
  exact ⟨K,hK,fun i j k x => h (i,j,k) x⟩

def controls (e : ι → E) (L : T E →ₗ[ℝ] ℝ) (ε M : ℝ) : Prop :=
  ∀ i f, |L (D (e i) f)| ≤ M * weight e ε f

lemma contribution (e : ι → E) (a : ι → ι → T E) (L : T E →ₗ[ℝ] ℝ)
    {B K ε M : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (ha : ∀ i j x, ‖a i j x‖ ≤ B) (hd : ∀ i j k x, ‖D (e k) (a i j) x‖ ≤ K)
    (he : ε * (Fintype.card ι : ℝ) * K ≤ B)
    (small : (Fintype.card ι : ℝ) ^ 2 * (2 * B) ≤ 1/2)
    (old : controls e L ε M) (k : ι) (f : T E) :
    |L (perturb e a (D (e k) f))| ≤ M/2 * weight e ε (Q e f) := by
  let W := weight e ε (Q e f)
  have hW := weight_nonneg e hε (Q e f)
  have hb (i j : ι) : weight e ε (prod (a i j) (D (e j) (D (e k) f))) ≤ 2 * B * W := by
    have z := hess_weight e hε j k f
    have z' := (weight_base e hε _).trans z
    refine (prod_weight e (a i j) hB hK hε (ha i j) (hd i j) _).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left z hB)
      (mul_le_mul he z' (norm_nonneg _) hB)).trans_eq (by dsimp [W];ring)
  rw [perturb_apply,map_sum]
  have row (i : ι) : |L (∑ j, D (e i) (prod (a i j) (D (e j) (D (e k) f))))| ≤
      ∑ _j : ι, M * (2 * B * W) := by
    rw [map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    exact fun j _ => (old i _).trans (mul_le_mul_of_nonneg_left (hb i j) hM)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => row i)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp only [W]
  nlinarith only [mul_le_mul_of_nonneg_right small (mul_nonneg hM hW)]

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def LBound (L : T E →ₗ[ℝ] ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ f, |L f| ≤ A * ‖embed f‖

def weakBound (e : ι → E) (L : T E →ₗ[ℝ] ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ f, |L f| ≤ A * weight e 1 f

lemma absorb (e : ι → E) (L : T E →ₗ[ℝ] ℝ) {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hl : LBound L)
    (step : ∀ M, 0 ≤ M → controls e L ε M → controls e L ε (C+M/2)) :
    controls e L ε (2*C) := by
  let S := {M : ℝ | 0 ≤ M ∧ controls e L ε M}
  obtain ⟨A,hA,h⟩ := hl
  have ha : A/ε ∈ S := by
    refine ⟨by positivity,fun i f => (h _).trans ?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ hε,mul_assoc,mul_comm _ ε]
    exact mul_le_mul_of_nonneg_left (weight_grad e hε.le i f) hA
  have ne : S.Nonempty := ⟨_,ha⟩
  have low : BddBelow S := ⟨0,fun _ h => h.1⟩
  have hM : 0 ≤ sInf S := le_csInf ne (fun _ h => h.1)
  have best : controls e L ε (sInf S) := by
    intro i f
    rcases (weight_nonneg e hε.le f).eq_or_lt with he | hw
    · simpa [←he] using ha.2 i f
    · apply (div_le_iff₀ hw).mp
      exact le_csInf ne (fun _ h => (div_le_iff₀ hw).mpr (h.2 i f))
  have z : sInf S ≤ C+sInf S/2 := csInf_le low ⟨by positivity,step _ hM best⟩
  exact fun i f => (best i f).trans
    (mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg e hε.le f))

lemma improve (e : ι → E) (a : ι → ι → T E) (L : T E →ₗ[ℝ] ℝ)
    {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (rhs : ∀ f, |L (P e a f)| ≤ A * weight e 1 f)
    {M : ℝ} (hM : 0 ≤ M) (old : controls e L ε M)
    (est : ∀ i f, |L (perturb e a (D (e i) f))| ≤ M/2 * weight e ε (Q e f)) :
    controls e L ε (A*(1+Fintype.card ι)+M/2) := by
  intro i f
  refine lift_estimate e (L.comp (D (e i))) hε (by positivity) hM (old i) ?_ f
  intro g
  rw [LinearMap.comp_apply,←Q_commute]
  have z : Q e (D (e i) g) = P e a (D (e i) g) - perturb e a (D (e i) g) :=
    (add_sub_cancel_right _ _).symm
  rw [z,map_sub,add_mul]
  refine (abs_sub _ _).trans (add_le_add ((rhs _).trans ?_) (est i g))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((basic_weight e i g).trans
    (mul_le_mul_of_nonneg_left (weight_base e hε _) (by positivity))) hA

theorem gain (e : ι → E) (a : ι → ι → T E)
    {B : ℝ} (hB : 0 < B) (ha : ∀ i j x, ‖a i j x‖ ≤ B)
    (small : (Fintype.card ι : ℝ) ^ 2 * (2 * B) ≤ 1/2)
    (L : T E →ₗ[ℝ] ℝ) (hl : LBound L) (hr : weakBound e (L.comp (P e a))) (i : ι) :
    LBound (L.comp (D (e i))) := by
  obtain ⟨A,hA,rhs⟩ := hr
  obtain ⟨K,hK,hd⟩ := deriv_bounds e a
  let C := A*(1+(Fintype.card ι : ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, controls e L ε (2*C) := by
    have ht : Tendsto (fun ε : ℝ => ε * (Fintype.card ι : ℝ) * K) (𝓝[>] 0) (𝓝 0) := by
      have p : Continuous (fun ε : ℝ => ε * (Fintype.card ι : ℝ) * K) := by fun_prop
      simpa using (p.continuousAt.tendsto (x := 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hB)] with ε hε h
    exact absorb e L hε hC hl (fun M hM old =>
      improve e a L hA (le_of_lt hε) rhs hM old
        (contribution e a L hB.le hK (le_of_lt hε) hM ha hd h.le small old))
  refine ⟨2*C,by positivity,fun f => ?_⟩
  have t : Tendsto (fun ε : ℝ => 2*C * weight e ε f) (𝓝[>] 0) (𝓝 (2*C * ‖embed f‖)) := by
    have h : Continuous (fun ε : ℝ => 2*C * weight e ε f) := by unfold weight; fun_prop
    simpa [weight] using (h.continuousAt.tendsto (x := 0)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto t (ev.mono (fun _ h => h i f))

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

abbrev DualTest (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := T E →ₗ[ℝ] ℝ

inductive Step (e : ι → E) (S : DualTest E → Prop) : DualTest E → Prop
| zero : Step e S 0
| atom {L} : S L → Step e S L
| grad (i : ι) {L} : S L → Step e S (L.comp (D (e i)))
| add {L G} : Step e S L → Step e S G → Step e S (L + G)
| sub {L G} : Step e S L → Step e S G → Step e S (L - G)

def Multipliers (S : DualTest E → Prop) : Prop :=
  ∀ L, S L → ∀ b : T E, S (L.comp (prod b))

def System (e : ι → E) (a : ι → ι → T E) (S : DualTest E → Prop) : Prop :=
  ∀ L, S L → Step e S (L.comp (P e a))

variable {e : ι → E} {a : ι → ι → T E} {S : DualTest E → Prop}

lemma Step.sum {J : Type} (s : Finset J) {L : J → DualTest E}
    (h : ∀ j, Step e S (L j)) : Step e S (∑ j ∈ s, L j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Step.zero (e := e) (S := S))
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (h j).add ih

lemma mult_step (mul : Multipliers S) : Multipliers (Step e S) := by
  intro L h b
  induction h with
  | zero => exact Step.zero
  | atom h => exact Step.atom (mul _ h b)
  | grad i h =>
    rename_i L
    have hz : (L.comp (D (e i))).comp (prod b) =
        L.comp (prod (D (e i) b)) + (L.comp (prod b)).comp (D (e i)) := by
      ext f
      simp only [LinearMap.comp_apply,leibniz,map_add,LinearMap.add_apply]
    rw [hz]
    exact (Step.atom (mul _ h _)).add (Step.grad i (mul _ h _))
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

lemma commute_P (v : E) (e : ι → E) (a : ι → ι → T E) (f : T E) :
    D v (P e a f) = P e a (D v f) + perturb e (fun i j => D v (a i j)) f := by
  simp only [P, LinearMap.add_apply, perturb_apply,map_add,map_sum,← Q_commute]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [commute v (e i),leibniz,map_add,commute v (e j),add_comm]

lemma pert_step (mul : Multipliers S) (b : ι → ι → T E) (L : DualTest E) (h : S L) :
    Step e (Step e S) (L.comp (perturb e b)) := by
  have z : L.comp (perturb e b) =
      ∑ i, ∑ j, (((L.comp (D (e i))).comp (prod (b i j))).comp (D (e j))) := by
    ext f
    simp only [LinearMap.comp_apply,perturb_apply,map_sum,LinearMap.sum_apply]
  rw [z]
  exact Step.sum _ (fun i => Step.sum _ (fun j =>
    Step.grad j (mult_step mul _ (Step.grad i h) (b i j))))

lemma system_step (mul : Multipliers S) (sys : System e a S) : System e a (Step e S) := by
  intro L h
  induction h with
  | zero => exact Step.zero
  | atom h => exact Step.atom (sys _ h)
  | grad i h =>
    rename_i L
    have z : (L.comp (D (e i))).comp (P e a) =
        (L.comp (P e a)).comp (D (e i)) +
          L.comp (perturb e (fun j k => D (e i) (a j k))) := by
      ext f
      simp only [LinearMap.comp_apply,commute_P,map_add,LinearMap.add_apply]
    rw [z]
    exact (Step.grad i (sys _ h)).add (pert_step mul _ _ h)
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable {e : ι → E} {a : ι → ι → T E} {S : DualTest E → Prop}

def boundedBy (w : T E → ℝ) (L : DualTest E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f, |L f| ≤ C * w f

lemma boundedBy.zero (w : T E → ℝ) : boundedBy w 0 :=
  ⟨0,le_rfl,by simp⟩

lemma boundedBy.add {w : T E → ℝ} {L G : DualTest E}
    (h : boundedBy w L) (j : boundedBy w G) : boundedBy w (L+G) := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨K,hK,v⟩ := j
  exact ⟨C+K,add_nonneg hC hK,fun f =>
    (abs_add_le _ _).trans ((add_le_add (u f) (v f)).trans_eq (add_mul _ _ _).symm)⟩

lemma boundedBy.sub {w : T E → ℝ} {L G : DualTest E}
    (h : boundedBy w L) (j : boundedBy w G) : boundedBy w (L-G) := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨K,hK,v⟩ := j
  exact ⟨C+K,add_nonneg hC hK,fun f =>
    (abs_sub _ _).trans ((add_le_add (u f) (v f)).trans_eq (add_mul _ _ _).symm)⟩

lemma step_weak (hl : ∀ L, S L → LBound L) (G : DualTest E) (h : Step e S G) :
    weakBound e G := by
  change boundedBy (weight e 1) G
  induction h with
  | zero => exact boundedBy.zero _
  | atom h =>
    obtain ⟨C,hC,g⟩ := hl _ h
    exact ⟨C,hC,fun f => (g _).trans
      (mul_le_mul_of_nonneg_left (weight_base e zero_le_one f) hC)⟩
  | grad i h =>
    obtain ⟨C,hC,g⟩ := hl _ h
    exact ⟨C,hC,fun f => (g _).trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using weight_grad e zero_le_one i f) hC)⟩
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

def Small (a : ι → ι → T E) : Prop :=
  ∃ B : ℝ, 0 < B ∧ (∀ i j x, ‖a i j x‖ ≤ B) ∧ (Fintype.card ι : ℝ)^2 * (2*B) ≤ 1/2

lemma step_bound (ha : Small a) (sys : System e a S)
    (hl : ∀ L, S L → LBound L) (G : DualTest E) (h : Step e S G) : LBound G := by
  change boundedBy (fun f => ‖embed f‖) G
  induction h with
  | zero => exact boundedBy.zero _
  | atom h => exact hl _ h
  | grad i h =>
    obtain ⟨B,hB,hb,small⟩ := ha
    exact gain e a hB hb small _ (hl _ h) (step_weak hl _ (sys _ h)) i
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

lemma step_Q (e : ι → E) {L : DualTest E} (h : S L) :
    Step e (Step e S) (L.comp (Q e)) := by
  have z : L.comp (Q e) = L - ∑ i, (L.comp (D (e i))).comp (D (e i)) := by
    ext f
    simp only [LinearMap.comp_apply,Q_apply,LinearMap.sub_apply,LinearMap.sum_apply,map_sum,map_sub]
  rw [z]
  exact (Step.atom (Step.atom h)).sub (Step.sum _ (fun i => Step.grad i (Step.grad i h)))

def Elliptic (e : ι → E) (a : ι → ι → T E) (L : DualTest E) : Prop :=
  Small a ∧ ∃ S, Multipliers S ∧ System e a S ∧ (∀ G, S G → LBound G) ∧ S L

lemma Elliptic.bound {L : DualTest E} (h : Elliptic e a L) : LBound L := by
  obtain ⟨_,_,_,_,hl,h⟩ := h
  exact hl _ h

lemma Elliptic.derive {L : DualTest E} (h : Elliptic e a L) (i : ι) :
    Elliptic e a (L.comp (D (e i))) := by
  obtain ⟨ha,S,m,s,hb,u⟩ := h
  exact ⟨ha,Step e S,mult_step m,system_step m s,step_bound ha s hb,Step.grad i u⟩

lemma Elliptic.iterate {L : DualTest E} (h : Elliptic e a L) :
    Elliptic e a (L.comp (Q e)) := by
  obtain ⟨ha,S,m,s,hb,u⟩ := h
  have t := system_step m s
  exact ⟨ha,Step e (Step e S),mult_step (mult_step m),system_step (mult_step m) t,
    step_bound ha t (step_bound ha s hb),step_Q e u⟩

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {V H : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma approx_dual (A : V →ₗ[ℝ] H) (L : V →ₗ[ℝ] ℝ)
    {C : ℝ} (h : ∀ f, |L f| ≤ C * ‖A f‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : V, ∀ f, |L f - ⟪A u,A f⟫_ℝ| ≤ ε * ‖A f‖ := by
  let J := fun f => 2 * L f - ‖A f‖^2
  have hb : BddAbove (range J) := by
    refine ⟨C^2,?_⟩
    rintro _ ⟨f,rfl⟩
    change 2 * L f - ‖A f‖^2 ≤ C^2
    nlinarith [(le_abs_self _).trans (h f),sq_nonneg (C - ‖A f‖)]
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_lt_csSup (range_nonempty J)
    (sub_lt_self (sSup (range J)) (sq_pos_of_pos hε))
  refine ⟨u,fun f => ?_⟩
  by_cases hz : A f = 0
  · have p : |L f| ≤ 0 := by simpa [hz] using h f
    simpa [hz] using p
  let r := L f - ⟪A u,A f⟫_ℝ
  let t := r / ‖A f‖^2
  have ht : t * ‖A f‖^2 = r := div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hs : J (u + t • f) ≤ sSup (range J) := le_csSup hb (mem_range_self (u+t • f))
  dsimp only [J] at hu hs
  rw [map_add,map_smul,smul_eq_mul,map_add,map_smul,norm_add_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hs
  have p : 2 * t * r - t^2 * ‖A f‖^2 ≤ ε^2 := by
    dsimp only [r]
    linarith only [hu,hs]
  have p' : t * r ≤ ε^2 := by linarith only [p,congrArg (fun a => t*a) ht]
  apply le_of_sq_le_sq _ (mul_nonneg hε.le (norm_nonneg _))
  rw [sq_abs,mul_pow]
  change r^2 ≤ _
  calc
    r^2 = t * r * ‖A f‖^2 := by rw [mul_right_comm,ht,sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right p' (sq_nonneg _)

lemma Regular.compQ {p : Seminorm ℝ (T E)} (hp : Regular p) (e : ι → E) :
    Regular (p.comp (Q e)) where
  isometry a f := by simp only [Seminorm.comp_apply,Q_shift,hp.isometry]
  limit v f := by
    have c (t : ℝ) : Q e (err v t f) = err v t (Q e f) := by
      simp only [err_apply,map_sub,map_add,map_smul,Q_shift,Q_commute]
    simp only [Seminorm.comp_apply,c]
    exact hp.limit v _

def powers (e : ι → E) : ℕ → T E →ₗ[ℝ] T E
  | 0 => LinearMap.id
  | m+1 => (Q e).comp (powers e m)

lemma powers_last (e : ι → E) (m : ℕ) (f : T E) : powers e m (Q e f) = powers e (m+1) f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Q e (powers e m (Q e f)) = Q e (powers e (m+1) f)
    rw [ih]

lemma dense_powers {p q : Seminorm ℝ (T E)} (hp : Regular p) (hq : Regular q)
    (e : ι → E) (m : ℕ) (L : DualTest E) (hl : ∀ f, |L f| ≤ p f)
    (im : ∀ f, |L (powers e m f)| ≤ q (powers e m f)) (g : T E) : |L g| ≤ q g := by
  induction m generalizing p q L g with
  | zero => exact im g
  | succ m ih =>
    exact dense_estimate hp hq L hl e (fun f =>
      ih (hp.compQ e) (hq.compQ e) (L.comp (Q e)) (fun a => hl _) im f) g

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable {e : ι → E} {a : ι → ι → T E} {L : DualTest E} {m : ℕ} {ε : ℝ} {u : T E}

lemma Elliptic.power (h : Elliptic e a L) (k : ℕ) : Elliptic e a (L.comp (powers e k)) := by
  induction k generalizing L with
  | zero => exact h
  | succ k ih => exact ih h.iterate

lemma symmetry (e : ι → E) (f g : T E) :
    ⟪embed (Q e f), embed g⟫_ℝ = ⟪embed f,embed (Q e g)⟫_ℝ := by
  rw [real_inner_comm,energy,energy,real_inner_comm (embed f) (embed g)]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)

def against (u : T E) : DualTest E where
  toFun f := ⟪embed u,embed f⟫_ℝ
  map_add' f g := by rw [map_add,inner_add_right]
  map_smul' c f := by rw [map_smul,real_inner_smul_right];rfl

def Approximates (L : DualTest E) (u : T E) (ε : ℝ) : Prop :=
  ∀ f, |L f - ⟪embed u,embed f⟫_ℝ| ≤ ε * ‖embed f‖

lemma approx_extend (h : LBound L) (e : ι → E) (m : ℕ) (hε : 0 ≤ ε)
    (im : ∀ f, |L (powers e m f) - ⟪embed u,embed (powers e m f)⟫_ℝ| ≤
      ε * ‖embed (powers e m f)‖) : Approximates L u ε := by
  obtain ⟨C,hC,hb⟩ := h
  let p := wnorm e 0 (C+‖embed u‖)
  let q := wnorm e 0 ε
  have p0 (f : T E) : p f = (C+‖embed u‖)*‖embed f‖ := by
    simp [p,wnorm_apply e le_rfl (add_nonneg hC (norm_nonneg _)),weight]
  have q0 (f : T E) : q f = ε * ‖embed f‖ := by
    simp [q,wnorm_apply e le_rfl hε,weight]
  have old (f : T E) : |(L-against u) f| ≤ p f := by
    rw [p0,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hb f) (abs_real_inner_le_norm (embed u) (embed f)))
  have patch (f : T E) : |(L-against u) (powers e m f)| ≤ q (powers e m f) := by
    rw [q0]
    exact im f
  intro f
  rw [←q0]
  exact dense_powers (weight_reg e le_rfl (add_nonneg hC (norm_nonneg _)))
    (weight_reg e le_rfl hε) e m (L-against u) old patch f

lemma approx_exists (h : LBound L) (e : ι → E) (m : ℕ) (hε : 0 < ε) :
    ∃ f, Approximates L (powers e m f) ε := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨u,hu⟩ := approx_dual (embed.comp (powers e m)) (L.comp (powers e m))
    (C := C) (fun f => hb _) hε
  exact ⟨u,approx_extend ⟨C,hC,hb⟩ e m hε.le hu⟩

lemma approx_lower (h : LBound L) (e : ι → E) (hε : 0 ≤ ε)
    (high : Approximates (L.comp (Q e)) (Q e u) ε) : Approximates L u ε := by
  apply approx_extend h e 1 hε
  intro f
  change |L (Q e f) - ⟪embed u,embed (Q e f)⟫_ℝ| ≤ ε * ‖embed (Q e f)‖
  rw [← symmetry]
  exact (high f).trans (mul_le_mul_of_nonneg_left (base_le e f) hε)

lemma approx_all (h : Elliptic e a L) (m : ℕ) (hε : 0 < ε) :
    ∃ f, ∀ k ≤ m, Approximates (L.comp (powers e k)) (powers e k f) ε := by
  obtain ⟨u,hu⟩ := approx_exists (h.power m).bound e m hε
  refine ⟨u,?_⟩
  intro k hk
  induction m, hk using Nat.le_induction with
  | base => exact hu
  | succ m _ ih =>
    apply ih
    apply approx_lower (h.power m).bound e hε.le
    intro f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,powers_last]
    exact hu f

lemma approx_dist {v : T E} {δ : ℝ} (hu : Approximates L u ε) (hv : Approximates L v δ) (hp : 0 ≤ ε+δ) :
    ‖embed (u-v)‖ ≤ ε+δ := by
  have h := (abs_sub _ _).trans (add_le_add (hv (u-v)) (hu (u-v)))
  rw [sub_sub_sub_cancel_left,←inner_sub_left,←map_sub,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),←add_mul,add_comm δ] at h
  rcases (norm_nonneg (embed (u-v))).eq_or_lt with p | p
  · exact p ▸ hp
  · rw [sq] at h
    exact le_of_mul_le_mul_right h p

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma D_power (v : E) (e : ι → E) (k : ℕ) (f : T E) :
    D v (powers e k f) = powers e k (D v f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change D v (Q e (powers e k f)) = Q e (powers e k (D v f))
    rw [←Q_commute,ih]

lemma int_test (f : T E) : Integrable f :=
  (smooth f).continuous.integrable_of_hasCompactSupport f.hasCompactSupport

def squares (e : ι → E) : List ι → T E → T E
  | [], f => prod f f
  | i::l, f => squares e l f + squares e l (D (e i) f)

lemma square_integral (e : ι → E) (l : List ι) (f : T E) :
    ∫ x, squares e l f x ≤ 2^l.length * ‖embed (powers e l.length f)‖^2 := by
  induction l generalizing f with
  | nil =>
    change ∫ x, f x * f x ≤ (2:ℝ)^0 * ‖embed f‖^2
    rw [←inner_test,real_inner_self_eq_norm_sq,pow_zero,one_mul]
  | cons i l ih =>
    simp only [squares, List.length_cons,add_apply]
    rw [integral_add (int_test _) (int_test _)]
    have a := ih f
    have b := ih (D (e i) f)
    rw [←D_power] at b
    have h₁ := a.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (base_le e (powers e l.length f)) 2) (by positivity))
    have h₂ := b.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (grad_le e i (powers e l.length f)) 2) (by positivity))
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [pow_succ,powers,LinearMap.comp_apply]
    ring

lemma line_sobolev (f g : T ℝ) (h : ∀ s, HasDerivAt f (g s) s) (t : ℝ) :
    f t * f t ≤ ∫ s, f s * f s + g s * g s := by
  let F := prod f f
  have k : ContDiff ℝ 1 F := (smooth F).of_le (by decide)
  have d : deriv F = fun s => g s * f s + f s * g s :=
    funext (fun s => ((h s).mul (h s)).deriv)
  have p := HasCompactSupport.integral_Ioi_deriv_eq k F.hasCompactSupport t
  rw [d,← neg_eq_iff_eq_neg,←integral_neg] at p
  have m := (prod_int f f).add (prod_int g g)
  calc
    f t * f t = ∫ s in Ioi t, -(g s * f s + f s * g s) := p.symm
    _ ≤ ∫ s in Ioi t, f s * f s + g s * g s := by
      apply integral_mono ((prod_int g f).add (prod_int f g)).neg.integrableOn m.integrableOn
      intro x
      change -(g x * f x + f x * g x) ≤ f x * f x + g x * g x
      nlinarith [sq_nonneg (f x + g x)]
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun x => by
        change 0 ≤ f x * f x + g x * g x
        nlinarith [sq_nonneg (f x),sq_nonneg (g x)])) m

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

abbrev Rn (n : ℕ) := Fin n → ℝ
def axis {n : ℕ} (i : Fin n) : Rn n := Pi.single i (1 : ℝ)
def order : (n : ℕ) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (order n).map Fin.succ

lemma length_order (n : ℕ) : (order n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [order,ih]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def pull (A : F →L[ℝ] E) (hi : Injective A) (b : E) (f : T E) : T F :=
  ⟨fun x => f (A x + b),(smooth f).comp (A.contDiff.add contDiff_const),
    (shift b f).hasCompactSupport.comp_isClosedEmbedding
      (LinearMap.isClosedEmbedding_of_injective
        (LinearMap.ker_eq_bot.mpr (show Injective A.toLinearMap from hi))),
    Set.subset_univ _⟩

lemma pull_D (A : F →L[ℝ] E) (hi : Injective A) (b : E) (v : F) (f : T E) :
    D v (pull A hi b f) = pull A hi b (D (A v) f) := by
  apply TestFunction.ext
  intro x
  rw [D_apply]
  have h := (diff f (A x + b)).hasFDerivAt.comp x (A.hasFDerivAt.add_const b)
  change fderiv ℝ (f ∘ fun y => A y + b) x v = D (A v) f (A x+b)
  rw [h.fderiv,D_apply]
  rfl

variable {n : ℕ}

def pack (n : ℕ) : (ℝ × Rn n) ≃L[ℝ] Rn (n+1) :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) => ℝ)).toContinuousLinearEquiv

def headLin (n : ℕ) : ℝ →L[ℝ] Rn (n+1) :=
  (pack n).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ (Rn n))
def tailLin (n : ℕ) : Rn n →L[ℝ] Rn (n+1) :=
  (pack n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (Rn n))

lemma head_inj (n : ℕ) : Injective (headLin n) :=
  fun _ _ h => congrArg Prod.fst ((pack n).injective h)

lemma tail_inj (n : ℕ) : Injective (tailLin n) :=
  fun _ _ h => congrArg Prod.snd ((pack n).injective h)

lemma pack_eq (t : ℝ) (x : Rn n) : headLin n t + tailLin n x = pack n (t,x) := by
  change pack n (t,0) + pack n (0,x) = _
  rw [←map_add]
  simp

lemma head_one (n : ℕ) : headLin n 1 = axis 0 := by
  change Fin.cons (α := fun _ : Fin (n+1) => ℝ) (1:ℝ) (0 : Rn n) = _
  funext i
  cases i using Fin.cases with
  | zero => simp [axis]
  | succ i => simp [axis]

lemma tail_axis (i : Fin n) : tailLin n (axis i) = axis i.succ := by
  change Fin.cons (α := fun _ : Fin (n+1) => ℝ) (0:ℝ) (axis i) = _
  funext j
  cases j using Fin.cases with
  | zero => simp [axis]
  | succ j => simp [axis,Pi.single_apply]

def row (t : ℝ) (f : T (Rn (n+1))) : T (Rn n) :=
  pull _ (tail_inj n) (headLin n t) f

def col (x : Rn n) (f : T (Rn (n+1))) : T ℝ :=
  pull _ (head_inj n) (tailLin n x) f

lemma row_val (t : ℝ) (f : T (Rn (n+1))) (x : Rn n) : row t f x = f (pack n (t,x)) := by
  change f (tailLin n x + headLin n t) = _
  rw [add_comm (tailLin n x),pack_eq]

lemma col_val (x : Rn n) (f : T (Rn (n+1))) (t : ℝ) : col x f t = f (pack n (t,x)) := by
  change f (headLin n t + tailLin n x) = _
  rw [pack_eq]

lemma row_squares (t : ℝ) (f : T (Rn (n+1))) (l : List (Fin n)) (x : Rn n) :
    squares axis l (row t f) x = squares axis (l.map Fin.succ) f (pack n (t,x)) := by
  induction l generalizing f with
  | nil => simp [squares,row_val]
  | cons i l ih =>
    have h : D (axis i) (row t f) = row t (D (axis i.succ) f) := by
      simp only [row,pull_D,tail_axis]
    simp only [squares,List.map_cons,add_apply,h,ih]

lemma col_deriv (x : Rn n) (f : T (Rn (n+1))) (s : ℝ) :
    HasDerivAt (col x f) (col x (D (axis 0) f) s) s := by
  have h : D 1 (col x f) = col x (D (axis 0) f) := by
    simp only [col,pull_D,head_one]
  rw [←h,D_apply]
  exact (diff _ _).hasFDerivAt.hasDerivAt

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ}

lemma pack_pres (n : ℕ) : MeasurePreserving (pack n)
    ((volume : Measure ℝ).prod (volume : Measure (Rn n))) volume := by
  have q : ⇑(pack n) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm := by
    funext x
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
    rfl
  rw [q]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

lemma columns (f : T (Rn (n+1))) (x : Rn n) (t : ℝ) :
    f (pack n (t,x)) * f (pack n (t,x)) ≤
      ∫ s, f (pack n (s,x))*f (pack n (s,x)) +
        D (axis 0) f (pack n (s,x)) * D (axis 0) f (pack n (s,x)) := by
  simpa only [col_val] using line_sobolev _ _ (col_deriv x f) t

lemma sobolev_square (f : T (Rn n)) (x : Rn n) :
    f x * f x ≤ ∫ y, squares axis (order n) f y := by
  induction n with
  | zero =>
    rw [volume_pi,Measure.pi_of_empty _ x,integral_dirac]
    exact le_rfl
  | succ n ih =>
    obtain ⟨⟨t,z⟩,rfl⟩ := (pack n).surjective x
    let S := squares axis (order (n+1)) f
    have h := int_test S
    have k := ((pack_pres n).integrable_comp h.aestronglyMeasurable).mpr h
    have p := (pack_pres n).integral_comp (pack n).toHomeomorph.measurableEmbedding S
    change f (pack n (t,z))*f (pack n (t,z)) ≤ ∫ y, S y
    rw [←p]
    refine (columns f z t).trans ?_
    rw [integral_prod (fun p => S (pack n p)) k]
    have a := prod_int (col z f) (col z f)
    have b := prod_int (col z (D (axis 0) f)) (col z (D (axis 0) f))
    simp only [col_val] at a b
    apply integral_mono (a.add b) k.integral_prod_left
    intro s
    have c := add_le_add (ih (row s f) z) (ih (row s (D (axis 0) f)) z)
    rw [←integral_add (int_test _) (int_test _)] at c
    simp only [row_val,row_squares] at c
    exact c

theorem sup_bound (f : T (Rn n)) (x : Rn n) :
    ‖f x‖ ≤ (2:ℝ)^n * ‖embed (powers axis n f)‖ := by
  have h := (sobolev_square f x).trans (square_integral axis (order n) f)
  rw [length_order,←sq] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (by
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) (sq_nonneg _))

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ}

def Good (u : ℕ → T (Rn n)) : Prop :=
  ∀ k : ℕ, CauchySeq (fun j => embed (powers axis k (u j)))

def eps (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

lemma eps_pos (j : ℕ) : 0 < eps j := by unfold eps;positivity

lemma eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem approximate {a : Fin n → Fin n → T (Rn n)} {L : DualTest (Rn n)}
    (h : Elliptic axis a L) :
    ∃ u : ℕ → T (Rn n), Good u ∧ ∀ j, Approximates L (u j) (eps j) := by
  choose u hu using fun m => approx_all h m (eps_pos m)
  refine ⟨u,?_,fun j => hu j 0 (Nat.zero_le _)⟩
  intro k
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eps_lim.eventually
    (gt_mem_nhds (half_pos hε)))
  refine ⟨max k N,?_⟩
  intro i hi j hj
  have pi := hu i k ((le_max_left _ _).trans hi)
  have pj := hu j k ((le_max_left _ _).trans hj)
  rw [dist_eq_norm,←map_sub]
  exact (approx_dist pi pj (add_nonneg (eps_pos i).le (eps_pos j).le)).trans_lt
    (by linarith [hN i ((le_max_right _ _).trans hi),hN j ((le_max_right _ _).trans hj)])

variable {u : ℕ → T (Rn n)}

lemma Good.derive (h : Good u) (i : Fin n) : Good (fun j => D (axis i) (u j)) := by
  intro k
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h (k+1)) ε hε
  refine ⟨N,fun r hr s hs => ?_⟩
  have p := hN r hr s hs
  rw [dist_eq_norm,←map_sub,←map_sub,powers,LinearMap.comp_apply] at p
  rw [dist_eq_norm,←map_sub,←map_sub,←map_sub,←D_power]
  exact (grad_le _ _ _).trans_lt p

lemma Good.uniform (h : Good u) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ r ≥ N, ∀ s ≥ N, ∀ x, dist (u r x) (u s x) < ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h n) (ε/2^n) (by positivity)
  refine ⟨N,fun r hr s hs x => ?_⟩
  have p := hN r hr s hs
  rw [dist_eq_norm,←map_sub,←map_sub] at p
  rw [dist_eq_norm]
  exact (sup_bound (u r - u s) x).trans_lt
    (by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp p)

lemma Good.converges (h : Good u) :
    ∃ f : Rn n → ℝ, TendstoUniformly (fun j => ⇑(u j)) f atTop := by
  have hc (x : Rn n) : CauchySeq (fun j => u j x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := h.uniform ε hε
    exact ⟨N,fun r hr s hs => hN r hr s hs x⟩
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨f, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := h.uniform (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with r hr
  intro x
  have z := (hf x).dist (tendsto_const_nhds (x := u r x))
  exact lt_of_le_of_lt (le_of_tendsto z
    ((eventually_ge_atTop N).mono (fun s hs => (hN s hs r hr x).le))) (half_lt_self hε)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ} {u : ℕ → T (Rn n)} {f : Rn n → ℝ}

def rebuild (n : ℕ) : Rn n →L[ℝ] (Rn n →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun v := ∑ i, v i • (ContinuousLinearMap.proj i : Rn n →L[ℝ] ℝ)
    map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' c v := by simp [Finset.smul_sum,smul_smul] }

lemma basis_directions (v : Rn n) : ∑ i, v i • axis i = v := by
  funext j
  simp [Finset.sum_apply,axis,Pi.single_apply]

lemma rebuild_D (w : T (Rn n)) (x : Rn n) :
    rebuild n (fun i => D (axis i) w x) = fderiv ℝ w x := by
  ext v
  change (∑ i, D (axis i) w x • (ContinuousLinearMap.proj i : Rn n →L[ℝ] ℝ)) v = _
  have q := congrArg (fderiv ℝ w x) (basis_directions v)
  rw [map_sum] at q
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,D_apply,smul_eq_mul]
  simpa only [map_smul,smul_eq_mul,mul_comm] using q

lemma vector_uniform {g : Fin n → Rn n → ℝ}
    (h : ∀ i, TendstoUniformly (fun j => ⇑(D (axis i) (u j))) (g i) atTop) :
    TendstoUniformly (fun j x i => D (axis i) (u j) x) (fun x i => g i x) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have p : ∀ᶠ j in atTop, ∀ i : Fin n, ∀ x, dist (g i x) (D (axis i) (u j) x) < ε :=
    eventually_all.mpr (fun i => Metric.tendstoUniformly_iff.mp (h i) ε hε)
  exact p.mono (fun j hj x => (dist_pi_lt_iff hε).mpr (fun i => hj i x))

lemma Good.smooth_limit (h : Good u) (hf : TendstoUniformly (fun j => ⇑(u j)) f atTop) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro m
  induction m generalizing u f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact hf.continuous (Eventually.of_forall (fun j => (smooth (u j)).continuous)).frequently
  | succ m ih =>
    choose g hg using fun i => (h.derive i).converges
    have a := (rebuild n).uniformContinuous.comp_tendstoUniformly (vector_uniform hg)
    let G := fun x => rebuild n (fun i => g i x)
    have b : TendstoUniformly (fun j => fderiv ℝ (u j)) G atTop := by
      simpa only [Function.comp_def,rebuild_D,G] using a
    have p : ∀ x, HasFDerivAt f (G x) x :=
      hasFDerivAt_of_tendstoUniformly b (fun j x => (diff (u j) x).hasFDerivAt)
        hf.tendsto_at
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (p x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ f = G from funext fun x => (p x).fderiv]
    exact (rebuild n).contDiff.comp (contDiff_pi.mpr (fun i => ih (h.derive i) (hg i)))

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ}

lemma against_limit {u : ℕ → T (Rn n)} {f : Rn n → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : TendstoUniformly (fun j => ⇑(u j)) f atTop)
    (g : T (Rn n)) :
    Tendsto (fun j => ⟪embed (u j),embed g⟫_ℝ) atTop (𝓝 (∫ x, f x * g x)) := by
  simp_rw [inner_test]
  have a : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul (smooth g).continuous).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_left
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖f x * g x‖ + ‖g x‖)
  · exact Eventually.of_forall fun _ => (prod_int _ _).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp p 1 zero_lt_one] with j hj
    exact Eventually.of_forall (fun x => by
      have z := hj x
      rw [dist_eq_norm] at z
      refine (norm_le_norm_add_norm_sub (f x * g x) (u j x * g x)).trans
        (add_le_add le_rfl ?_)
      rw [←sub_mul,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) z.le)
  · exact a.norm.add (int_test g).norm
  · exact Eventually.of_forall fun x => (p.tendsto_at x).mul_const (g x)

/-- Smoothness of a weak scalar component in a system with a common divergence principal part. -/
theorem smooth_density {a : Fin n → Fin n → T (Rn n)} {L : DualTest (Rn n)}
    (h : Elliptic axis a L) :
    ∃ f : Rn n → ℝ, ContDiff ℝ ∞ f ∧ ∀ g : T (Rn n), L g = ∫ x, f x * g x := by
  obtain ⟨u,hu,hap⟩ := approximate h
  obtain ⟨f,hf⟩ := hu.converges
  have df := hu.smooth_limit hf
  refine ⟨f,df,fun g => ?_⟩
  have t := ((tendsto_const_nhds (x := L g)).sub (against_limit df hf g)).abs
  have p := eps_lim.mul_const ‖embed g‖
  have q := le_of_tendsto_of_tendsto t p (Eventually.of_forall (fun j => hap j g))
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at q
  exact q

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def mass (u : E → ℝ) (h : MemLp u 2 (volume : Measure E)) : DualTest E where
  toFun f := ⟪h.toLp u,embed f⟫_ℝ
  map_add' f g := by rw [map_add,inner_add_right]
  map_smul' c f := by rw [map_smul,real_inner_smul_right];rfl

lemma mass_apply {u : E → ℝ} (h : MemLp u 2 (volume : Measure E)) (f : T E) :
    mass u h f = ∫ x, u x * f x := by
  change ⟪h.toLp u,embed f⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  have hf : ⇑(embed f) =ᵐ[volume] f := (test_mem f).coeFn_toLp
  filter_upwards [hf,h.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

lemma mass_bound {u : E → ℝ} (h : MemLp u 2 (volume : Measure E)) :
    LBound (mass u h) :=
  ⟨‖h.toLp u‖,norm_nonneg _,fun f => abs_real_inner_le_norm _ (embed f)⟩

lemma against_bound (b : T E) : LBound (against b) :=
  ⟨‖embed b‖,norm_nonneg _,fun f => abs_real_inner_le_norm (embed b) (embed f)⟩

lemma product_assoc (a b c : T E) : prod a (prod b c) = prod (prod a b) c := by
  exact TestFunction.ext (fun x => (mul_assoc (a x) (b x) (c x)).symm)

lemma mult_against (b d : T E) : (against b).comp (prod d) = against (prod b d) := by
  ext f
  change ⟪embed b,embed (prod d f)⟫_ℝ = ⟪embed (prod b d),embed f⟫_ℝ
  simp only [inner_test,prod_apply,mul_assoc]

lemma transpose_P (e : ι → E) (a : ι → ι → T E) (b : T E) :
    (against b).comp (P e a) = against (P e (fun i j => a j i) b) := by
  ext f
  change ⟪embed b,embed (P e a f)⟫_ℝ =
    ⟪embed (P e (fun i j => a j i) b),embed f⟫_ℝ
  simp only [P,LinearMap.add_apply,perturb_apply,map_add,inner_add_left,inner_add_right,
    symmetry e b f,map_sum,inner_sum,sum_inner]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ibp, ←neg_inj, neg_neg, real_inner_comm (embed f) _, ibp,neg_neg]
  simp only [inner_test,prod_apply,mul_comm,mul_left_comm,mul_assoc]

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def Localized (S : DualTest E → Prop) (V : Set E)
    (L : DualTest E) : Prop :=
  (∃ b : T E, L = against b) ∨
  ∃ G, S G ∧ ∃ b : T E, tsupport ⇑b ⊆ V ∧ L = G.comp (prod b)

lemma D_sub (b : T E) (v : E) : tsupport ⇑(D v b) ⊆ tsupport ⇑b := by
  rw [show ⇑(D v b) = fun y => fderiv ℝ b y v from funext (D_apply _ _)]
  exact tsupport_fderiv_apply_subset ℝ v

lemma prod_sub (b d : T E) : tsupport ⇑(prod b d) ⊆ tsupport ⇑b :=
  tsupport_mul_subset_left (f := ⇑b) (g := ⇑d)

lemma localization_mult (S : DualTest E → Prop) (V : Set E) :
    Multipliers (Localized S V) := by
  intro L h d
  rcases h with ⟨b,rfl⟩ | ⟨G,hG,b,s,rfl⟩
  · exact Or.inl ⟨_,mult_against b d⟩
  · refine Or.inr ⟨G,hG,prod b d,(prod_sub _ _).trans s,?_⟩
    ext f
    exact congrArg G (product_assoc _ _ _)

lemma local_bound (S : DualTest E → Prop) (V : Set E) (h : ∀ L, S L → LBound L)
    (L : DualTest E) (hL : Localized S V L) : LBound L := by
  rcases hL with ⟨b,rfl⟩ | ⟨G,hG,b,s,rfl⟩
  · exact against_bound b
  obtain ⟨A,hA,bA⟩ := h _ hG
  obtain ⟨B,bB⟩ := (smooth b).continuous.bounded_above_of_compact_support b.hasCompactSupport
  have hB := (norm_nonneg _).trans (bB 0)
  refine ⟨A*B,mul_nonneg hA hB,fun f => ?_⟩
  rw [mul_assoc]
  exact (bA (prod b f)).trans (mul_le_mul_of_nonneg_left (prod_le b hB bB f) hA)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

def bracket (L : DualTest E) (b : T E) :
    (T E →ₗ[ℝ] T E) →ₗ[ℝ] DualTest E where
  toFun H := L.comp (H.comp (prod b)) - (L.comp (prod b)).comp H
  map_add' H J := by
    ext f
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,map_add]; abel
  map_smul' c H := by
    ext f
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,
      RingHom.id_apply,smul_sub]

lemma bracket_apply (L : DualTest E) (b : T E) (H : T E →ₗ[ℝ] T E) (f : T E) :
    bracket L b H f = L (H (prod b f)) - L (prod b (H f)) := rfl

lemma prod_swap (b f : T E) : prod b f = prod f b :=
  TestFunction.ext (fun _ => mul_comm _ _)

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma bracket_term (e : ι → E) {S : DualTest E → Prop} {L : DualTest E} (h : S L)
    {b : T E} {V : Set E} (s : tsupport ⇑b ⊆ V) (i j : ι) (M : T E →ₗ[ℝ] T E)
    (p : ∀ u v, M (prod u v) = prod (M u) v)
    (d : ∀ u : T E, tsupport ⇑(M u) ⊆ tsupport ⇑u) :
    Step e (Localized S V) (bracket L b ((D (e i)).comp (M.comp (D (e j))))) := by
  have r (u v) : M (prod u v) = prod u (M v) := by
    rw [prod_swap u v,p,prod_swap (M v) u]
  let a := M (D (e j) b)
  let c := M (D (e i) b)
  have ca : tsupport ⇑a ⊆ V := (d _).trans ((D_sub _ _).trans s)
  have cc : tsupport ⇑c ⊆ V := (d _).trans ((D_sub _ _).trans s)
  have eq : bracket L b ((D (e i)).comp (M.comp (D (e j)))) =
      L.comp (prod (D (e i) a)) + (L.comp (prod a)).comp (D (e i)) +
        (L.comp (prod c)).comp (D (e j)) := by
    ext f
    simp only [bracket_apply,LinearMap.comp_apply,LinearMap.add_apply]
    rw [leibniz,map_add,p,r b,map_add,leibniz,leibniz,←r (D (e i) b),p]
    simp only [a,c,map_add]; abel
  rw [eq]
  exact ((Step.atom (S := Localized S V)
    (Or.inr ⟨L,h,_,(D_sub _ _).trans ca,rfl⟩)).add
      (Step.grad i (Or.inr ⟨L,h,_,ca,rfl⟩))).add (Step.grad j (Or.inr ⟨L,h,_,cc,rfl⟩))

lemma bracket_step (e : ι → E) (a : ι → ι → T E) {S : DualTest E → Prop}
    {L : DualTest E} (h : S L) {b : T E} {V : Set E} (s : tsupport ⇑b ⊆ V) :
    Step e (Localized S V) (bracket L b (P e a)) := by
  have z : bracket L b LinearMap.id = 0 := by ext f; exact sub_self _
  simp only [P,Q,perturb,map_add,map_sub,map_sum,z]
  refine (Step.zero.sub (Step.sum _ (fun i => ?_))).add
    (Step.sum _ (fun i => Step.sum _ (fun j => ?_)))
  · exact bracket_term e h s i i LinearMap.id (by intros;rfl) (fun _ => Subset.rfl)
  · exact bracket_term e h s i j (prod (a i j)) (product_assoc _) (fun u => by
      rw [prod_swap]; exact prod_sub _ _)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma local_elliptic (e : ι → E) {a : ι → ι → T E} {S : DualTest E → Prop}
    {L : DualTest E} {V : Set E} (ha : Small a) (hl : ∀ G, S G → LBound G)
    (p : ∀ G, S G → ∀ b : T E, tsupport ⇑b ⊆ V →
      Step e (Localized S V) ((G.comp (P e a)).comp (prod b)))
    (h : S L) {b : T E} (s : tsupport ⇑b ⊆ V) :
    Elliptic e a (L.comp (prod b)) := by
  refine ⟨ha,Localized S V,localization_mult _ _,?_,local_bound _ _ hl,Or.inr ⟨L,h,b,s,rfl⟩⟩
  intro G hG
  rcases hG with ⟨c,rfl⟩ | ⟨G,hG,c,sc,rfl⟩
  · exact Step.atom (Or.inl ⟨_,transpose_P _ _ _⟩)
  have eq : (G.comp (prod c)).comp (P e a) =
      (G.comp (P e a)).comp (prod c) - bracket G c (P e a) := by
    ext f
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,bracket_apply,sub_sub_cancel]
  rw [eq]
  exact (p G hG c sc).sub (bracket_step e a hG sc)

lemma cutoff {V : Set E} (s : V ∈ 𝓝 0) :
    ∃ b : T E, tsupport ⇑b ⊆ V ∧ (∀ x, ‖b x‖ ≤ 1) ∧
      ∀ᶠ x in 𝓝 (0:E), b x = 1 := by
  obtain ⟨f,hf,cf,df,_,f0⟩ := exists_contDiff_tsupport_subset (n:=⊤) s
  let b := fun x => Real.smoothTransition (2 * f x)
  have db : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul df)
  have sb : tsupport b ⊆ tsupport f := by
    refine closure_mono (fun x hx => ?_)
    by_contra h
    exact hx (by simp [b,notMem_support.mp h,Real.smoothTransition.zero])
  have cb : HasCompactSupport b := cf.of_isClosed_subset (isClosed_tsupport _) sb
  refine ⟨⟨b,db,cb,Set.subset_univ _⟩,sb.trans hf,fun x => ?_,?_⟩
  · change ‖Real.smoothTransition (2 * f x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have ev : ∀ᶠ x in 𝓝 (0:E), 1 < 2 * f x :=
      (isOpen_lt continuous_const (continuous_const.mul df.continuous)).eventually_mem (by
        change 1 < 2 * f 0
        rw [f0]; norm_num)
    exact ev.mono fun x h => Real.smoothTransition.one_of_one_le h.le

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [DecidableEq ι]

lemma freeze (A : ι → ι → E → ℝ) (dA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hA : ∀ i j, A i j 0 = if i = j then 1 else 0) {O : Set E} (hO : O ∈ 𝓝 0) :
    ∃ (a : ι → ι → T E) (V : Set E), Small a ∧ V ∈ 𝓝 0 ∧ V ⊆ O ∧
      ∀ i j x, x ∈ V → a j i x = (if i = j then 1 else 0) - A i j x := by
  let n : ℝ := Fintype.card ι
  let B : ℝ := 1 / (4*(n^2+1))
  have pos : 0 < B := by unfold B; positivity
  have bd : n^2 * (2*B) ≤ 1/2 := by
    unfold B
    field_simp
    nlinarith
  let r := fun (i j : ι) x => (if i = j then 1 else 0) - A i j x
  have dr (i j) : ContDiff ℝ ∞ (r i j) := contDiff_const.sub (dA _ _)
  have near : ∀ᶠ x in 𝓝 (0:E), ∀ i j, ‖r i j x‖ < B := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    refine (isOpen_lt (dr i j).continuous.norm continuous_const).mem_nhds ?_
    change ‖r i j 0‖ < B
    simpa [r,hA] using pos
  obtain ⟨b,s,h,ev⟩ := cutoff near
  let a : ι → ι → T E := fun j i =>
    ⟨⇑b * r i j,(smooth b).mul (dr i j),b.hasCompactSupport.mul_right,Set.subset_univ _⟩
  refine ⟨a,O ∩ {x | b x = 1},⟨B,pos,?_,bd⟩,inter_mem hO ev,inter_subset_left,?_⟩
  · intro i j x
    change ‖b x * r j i x‖ ≤ B
    by_cases hx : b x = 0
    · rw [hx,zero_mul,norm_zero]; exact pos.le
    have hb : ‖r j i x‖ < B := s (subset_tsupport _ hx) j i
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h x)).trans hb.le
  · intro i j x hx
    change b x * r i j x = r i j x
    rw [show b x = 1 from hx.2,one_mul]

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable [DecidableEq ι]

def flux (e : ι → E) (a : ι → ι → T E) (f : T E) (i j : ι) : T E :=
  (if i = j then D (e i) f else 0) - prod (a j i) (D (e i) f)

lemma flux_sum (e : ι → E) (a : ι → ι → T E) (f : T E) :
    f - P e a f = ∑ i, ∑ j, D (e j) (flux e a f i j) := by
  simp only [flux,map_sub,apply_ite,map_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,P,LinearMap.add_apply,Q_apply,perturb_apply]
  rw [Finset.sum_comm (f := fun i j => D (e j) (prod (a j i) (D (e i) f)))]
  abel

lemma operator (e : ι → E) (A : ι → ι → E → ℝ) (a : ι → ι → T E)
    {V : Set E} (ha : ∀ i j x, x ∈ V → a j i x = (if i = j then 1 else 0) - A i j x)
    (f : T E) (hs : tsupport ⇑f ⊆ V) (x : E) :
    let d := fun (i : ι) (g : E → ℝ) (y : E) => fderiv ℝ g y (e i)
    (f - P e a f) x = ∑ i, ∑ j, d j (A i j * d i f) x := by
  intro d
  let ev : T E →+ ℝ := ⟨⟨fun g => g x,rfl⟩,fun _ _ => rfl⟩
  change ev (f - P e a f) = _
  rw [flux_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : ⇑(flux e a f i j) = A i j * d i f := by
    funext y
    have dd : d i f y = D (e i) f y := (D_apply _ _ _).symm
    rw [Pi.mul_apply,dd]
    change (if i = j then D (e i) f else (0:T E)) y - a j i y * D (e i) f y = _
    by_cases h : y ∈ V
    · rw [ha _ _ _ h]
      by_cases ne : i = j
      · rw [if_pos ne,if_pos ne]; ring
      · rw [if_neg ne,if_neg ne]
        change (0:ℝ) - _ = _
        ring
    · have z : D (e i) f y = 0 := notMem_support.mp fun hn =>
        h (hs (D_sub _ _ (subset_tsupport _ hn)))
      by_cases ne : i = j
      · rw [if_pos ne,z]; ring
      · rw [if_neg ne,z]
        change (0:ℝ) - _ = _
        ring
  change D (e j) (flux e a f i j) x = _
  rw [D_apply,eq]

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable [DecidableEq ι]

lemma mass_eq (e : ι → E) (A : ι → ι → E → ℝ) (a : ι → ι → T E)
    {V : Set E} (ha : ∀ i j x, x ∈ V → a j i x = (if i = j then 1 else 0) - A i j x)
    (u G : E → ℝ) (O : Set E) (sub : V ⊆ O) (m : MemLp (O.indicator u) 2 (volume : Measure E))
    (f : T E) (hs : tsupport ⇑f ⊆ V) :
    let d := fun (i : ι) (g : E → ℝ) (y : E) => fderiv ℝ g y (e i)
    (∫ x, u x * (∑ i, ∑ j, d j (A i j * d i f) x)) = (∫ x, G x * f x) →
    mass _ m (f - P e a f) = ∫ x, G x * f x := by
  intro d tst
  rw [mass_apply,←tst]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change O.indicator u x * (f - P e a f) x = u x * _
  rw [operator e A a ha f hs]
  by_cases z : x ∈ O
  · rw [indicator_of_mem z]
  · have zz := OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.support_operator e A f (x:=x)
      (fun h => z (sub (hs h)))
    change O.indicator u x * (∑ i, ∑ j, d j (A i j * d i f) x) = _
    rw [zz,mul_zero,mul_zero]

lemma scalar_step (e : ι → E) (a : ι → ι → T E)
    {G : E → ℝ} (dG : ContDiff ℝ ∞ G) (V : Set E)
    (L : DualTest E) (eq : ∀ f : T E, tsupport ⇑f ⊆ V →
      L (f - P e a f) = ∫ x, G x * f x)
    (b : T E) (s : tsupport ⇑b ⊆ V) :
    Step e (Localized (fun K => K = L) V) ((L.comp (P e a)).comp (prod b)) := by
  let c : T E := ⟨G * ⇑b,dG.mul (smooth b),b.hasCompactSupport.mul_left,Set.subset_univ _⟩
  have z : (L.comp (P e a)).comp (prod b) = L.comp (prod b) - against c := by
    ext f
    have h := eq (prod b f) ((prod_sub _ _).trans s)
    rw [map_sub] at h
    change L (P e a (prod b f)) = L (prod b f) - ⟪embed c,embed f⟫_ℝ
    rw [inner_test,eq_sub_iff_add_eq,add_comm,←eq_sub_iff_add_eq]
    refine Eq.trans ?_ h.symm
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => mul_assoc (G x) (b x) (f x))
  rw [z]
  exact (Step.atom (Or.inr ⟨L,rfl,b,s,rfl⟩)).sub (Step.atom (Or.inl ⟨c,rfl⟩))

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma mass_density {u v : E → ℝ} (m : MemLp u 2 (volume : Measure E))
    {b : T E} (dv : ContDiff ℝ ∞ v)
    (eq : ∀ f : T E, ((mass u m).comp (prod b)) f = ∫ x, v x * f x) :
    u * ⇑b =ᵐ[volume] v := by
  refine ae_eq_of_integral_contDiff_smul_eq
    (m.integrable_mul (test_mem b)).locallyIntegrable dv.continuous.locallyIntegrable ?_
  intro g dg cg
  let f : T E := ⟨g,dg,cg,Set.subset_univ _⟩
  have p := eq f
  rw [LinearMap.comp_apply,mass_apply] at p
  simp only [smul_eq_mul,Pi.mul_apply,mul_comm (g _)]
  rw [show g = ⇑f from rfl,←p]
  simp only [prod_apply,mul_assoc]

theorem interior : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n R d u O A G o z h dA dG a0 tst
  obtain ⟨a,V,small,hV,sub,frozen⟩ := freeze A dA a0 (o.mem_nhds z)
  obtain ⟨b,sb,_,ev⟩ := cutoff hV
  have m : MemLp (O.indicator u) 2 (volume : Measure R) :=
    (memLp_indicator_iff_restrict o.measurableSet).mpr h
  let L := mass _ m
  have eq (f : T R) (s : tsupport ⇑f ⊆ V) :
      L (f - P axis a f) = ∫ x, G x * f x :=
    mass_eq axis A a frozen u G O sub m f s
      (tst _ (smooth f) f.hasCompactSupport (s.trans sub))
  have p : Elliptic axis a (L.comp (prod b)) := by
    refine local_elliptic (S:=fun K => K = L) axis small ?_ ?_ rfl sb
    · rintro K rfl; exact mass_bound m
    · intro K hK
      rw [show K = L from hK]
      exact scalar_step axis a dG V L eq
  obtain ⟨v,dv,hv⟩ := smooth_density p
  have almost := mass_density m (b:=b) dv hv
  obtain ⟨U,hU,ou,zu⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds z) ev)
  refine ⟨v,dv,U,ou.mem_nhds zu,(ae_restrict_iff' ou.measurableSet).mpr ?_⟩
  filter_upwards [almost] with x hx
  intro xt
  have hx' := hU xt
  change O.indicator u x * b x = v x at hx
  rw [indicator_of_mem hx'.1,show b x = 1 from hx'.2,mul_one] at hx
  exact hx

end
end LocalResolvent

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact LocalResolvent.interior
