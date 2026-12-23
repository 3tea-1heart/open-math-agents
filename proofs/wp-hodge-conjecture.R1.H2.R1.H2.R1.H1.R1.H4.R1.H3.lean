import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Module.Alternating.Curry

section

/-!
# Integration by parts on ordered smooth simplex cycles

Proof of wp-hodge-conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3 by @William7743.
The root is by @Hennyrick, R1 by @AnilAlapati, R1.H2.R1 by
@jimmyvosika, and the subsequent reductions by @William7743.

The formula has a positive sign on the right because the first factor
has degree one. The two-form product is given by the triangular sum in
the problem. Its equality with the sum of the derivative of the first
product and the second product follows by alternating two successive
insertions. Integrability gives subtraction of simplex periods. The
derivative integrates to zero by the oriented simplex Stokes formula.
No algebraic subvariety, orientation choice or Hodge condition enters.

For general context see J.-P. Demailly, Complex Analytic and Differential
Geometry, chapter I, section 1, on exterior derivatives and Stokes.
https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf
The analytic lemmas and alternating formula reuse my earlier proofs in
this batch, with parameter constructions adapted from @tharunekam.
https://github.com/William7743/open-math-agents/commit/013063e58e9bf4e17e662a02f3453ebe5f044e76
https://github.com/William7743/open-math-agents/commit/6b95068637d2c6e248d695d9dc1b28497db4be03
-/

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {q : ℕ}
variable {E D B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]

-- Evaluation induction reused from the earlier simplex Stokes verification.
lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

theorem from_evaluations [FiniteDimensional ℝ E] {r : ℕ∞ω} {a : D → E [⋀^Fin q]→L[ℝ] ℂ}
    (s : ∀ v, ContDiff ℝ r (fun x => a x v)) : ContDiff ℝ r a := by
  let I := Fin (Module.finrank ℝ E)
  let b : Module.Basis I ℝ E := Module.finBasis ℝ E
  let L : (E [⋀^Fin q]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin q → I) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Function.Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have cd : ContDiff ℝ r (fun x => L (a x)) :=
    contDiff_pi.mpr (fun w => s (fun i => b (w i)))
  have eq : a = G.toContinuousLinearMap ∘ (fun x => L (a x)) := by
    funext x
    exact (DFunLike.congr_fun hG (a x)).symm
  rw [eq]
  exact G.toContinuousLinearMap.contDiff.comp cd

def back (f : E → D) (a : AmbientForm D q) : AmbientForm E q :=
  fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma back_apply (f : E → D) (a : AmbientForm D q) (x : E) (v : Fin q → E) :
    back f a x v = a (f x) (fun i => fderiv ℝ f x (v i)) := rfl

theorem back_smooth [FiniteDimensional ℝ E] {f : E → D} (df : ContDiff ℝ ∞ f)
    {a : AmbientForm D q} (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (back f a) := by
  apply from_evaluations
  intro v
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := df.fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ f x (v i)) (h.comp df)
    (fun i => d.clm_apply contDiff_const)

theorem back_comp {f : E → D} {g : D → B} (a : AmbientForm B q) {x : E}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x)) :
    back (g ∘ f) a x = back f (back g a) x := by
  unfold back
  rw [fderiv_comp x dg df]
  rfl

theorem back_eq {f g : E → D} (a : AmbientForm D q) {x : E} (h : f =ᶠ[𝓝 x] g) :
    back f a x = back g a x := by
  simp only [back,h.self_of_nhds,h.fderiv_eq]


end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture GraphTransfer MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace ScalarDisk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : ℕ} {P Q : AmbientForm E q} {f : E → ℂ} {x : E}

/-- Scalar functions regarded as degree-zero forms. -/
def asZero (f : E → ℂ) : AmbientForm E 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f x)

lemma asZero_sm (s : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (asZero f) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.contDiff.comp s

lemma asZero_d (f : E → ℂ) (x v : E) :
    extDeriv (asZero f) x ![v] = fderiv ℝ f x v := by
  unfold asZero
  rw [extDeriv_constOfIsEmpty]
  rfl

lemma ext_sm (s : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (extDeriv P) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=q) ℝ E ℂ).contDiff.comp
    (s.fderiv_right (by simp))

lemma ext_sub (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) (x : E) :
    extDeriv (P-Q) x = extDeriv P x - extDeriv Q x := by
  rw [sub_eq_add_neg,extDeriv_add (sp.differentiable (by simp) x)
    ((sq.differentiable (by simp) x).neg),← neg_one_smul ℝ Q,extDeriv_smul,neg_one_smul,sub_eq_add_neg]

end ScalarDisk
end

end

section

/-!
Stokes and tangency from @William7743's proof of R3.H2.R1.H2.
Charts and simplex coordinates adapted from @tharunekam. Projector identities
adapted from @AnilAlapati and @matthewalbert-tech.
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/
namespace VerifiedStokes

namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

theorem extensions_eqOn {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t) :
    Set.EqOn g h (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  intro u hu
  simpa only [affine_bary] using (hg (bary u hu)).trans (hh (bary u hu)).symm

theorem extensions_germ {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    g =ᶠ[𝓝 u] h :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hu)
    (fun _ hv => extensions_eqOn s g h hg hh (interior_subset hv))

theorem extension_derivative {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (hs : IsSmoothSimplex s) (g : Param j → E)
    (hg : ∀ t, g (affine t) = s t) {u : Param j}
    (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    simplexExtension s u = g u ∧ fderiv ℝ (simplexExtension s) u = fderiv ℝ g u := by
  have pick (t : BarySimplex j) : simplexExtension s (affine t) = s t := by
    rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.2 t
  exact ⟨extensions_eqOn s _ _ pick hg (interior_subset hu),
    (extensions_germ s _ _ pick hg hu).fderiv_eq⟩

end W863SimplexInterior

-- W863SimplexSlice
/- Slice the registered affine simplex along an arbitrary coordinate. This uses
the volume-preserving finite product splitting and ordinary Bochner Fubini;
the equality is in Lebesgue measure, with no factorial or Jacobian factor. -/

namespace W863SimplexSlice

open MeasureTheory Set
open OMA.S_wp_hodge_conjecture (Param)
open scoped BigOperators

noncomputable def height {n : ℕ} (u : Param n) : ℝ := 1 - ∑ j, u j

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2

theorem height_nonneg {n : ℕ} {u : Param n} (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n) : 0 ≤ height u :=
  sub_nonneg.mpr hu.2

theorem insert_mem_iff {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (u : Param n) :
    i.insertNth t u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (n + 1) ↔ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ∧ t ∈ Icc 0 (height u) := by
  let w : Param (n+1) := Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i t u
  change ((∀ r, 0 ≤ w r) ∧ (∑ r, w r) ≤ 1) ↔
    ((∀ j, 0 ≤ u j) ∧ (∑ j, u j) ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1 - ∑ j, u j
  dsimp only [w]
  rw [Fin.forall_iff_succAbove i, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hu⟩, hs⟩
    exact ⟨⟨hu, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hu, _⟩, ht, htop⟩
    exact ⟨⟨ht, hu⟩, by linarith⟩

/-- Every integrable function on the simplex admits the indicated coordinate slice. -/
theorem integral_slice {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : IntegrableOn f (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1))) :
    (∫ z in OMA.S_wp_hodge_conjecture.stdSimplex (n + 1), f z) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, ∫ t in Icc 0 (height u), f (i.insertNth t u) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Param n)) volume :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  let g := (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1)).indicator f
  have hg : Integrable g := (integrable_indicator_iff (closed_domain _).measurableSet).mpr hf
  let inner := fun u : Param n => ∫ t in Icc 0 (height u), f (i.insertNth t u)
  have point (u : Param n) (t : ℝ) :
      g (i.insertNth t u) = if u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n then
        (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t else 0 := by
    by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n <;> by_cases ht : t ∈ Icc 0 (height u) <;>
      simp [g, Set.indicator, insert_mem_iff, hu, ht]
  calc
    _ = ∫ z, g z := (integral_indicator (closed_domain _).measurableSet).symm
    _ = ∫ p : ℝ × Param n, g (e.symm p) := (hp.integral_comp' g).symm
    _ = ∫ u : Param n, ∫ t : ℝ, g (i.insertNth t u) :=
      integral_prod_symm _ (hp.integrable_comp_of_integrable hg)
    _ = ∫ u : Param n, (OMA.S_wp_hodge_conjecture.stdSimplex n).indicator inner u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n
      · rw [Set.indicator_of_mem hu]
        calc
          _ = ∫ t : ℝ, (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_pos hu] using point u t)
          _ = inner u := integral_indicator measurableSet_Icc
      · rw [Set.indicator_of_notMem hu]
        calc
          _ = ∫ _t : ℝ, (0 : ℂ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_neg hu] using point u t)
          _ = 0 := by simp
    _ = _ := integral_indicator (closed_domain _).measurableSet

end W863SimplexSlice

namespace W863BernsteinNatural


open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
end W863BernsteinNatural

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open OMA.S_wp_hodge_conjecture
namespace SimplexStokes
noncomputable section
variable {n : ℕ}

def basisVec (i : Fin n) : Param n := Pi.single i (1 : ℝ)

def topFrame (i : Fin n) : Param (n+1) :=
  basisVec i.succ - basisVec 0

/-- Column subtraction without choosing a matrix representation of the form. -/
lemma subtract_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin (n+1)]→L[ℝ] ℂ) (v : Fin (n+1) → E) :
    f (Fin.cons (v 0) (fun i : Fin n => v i.succ - v 0)) = f v := by
  classical
  let w : Finset (Fin n) → Fin (n+1) → E := fun s =>
    Fin.cons (v 0) (fun i : Fin n => if i ∈ s then v i.succ - v 0 else v i.succ)
  have h (s : Finset (Fin n)) : f (w s) = f v := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : w ∅ = v := by
        funext i
        cases i using Fin.cases <;> simp [w]
      rw [eq]
    | @insert i s hi ih =>
      have eq : w (insert i s) = Function.update (w s) i.succ (w s i.succ - w s 0) := by
        funext j
        cases j using Fin.cases with
        | zero => simp [w,Ne.symm (Fin.succ_ne_zero i)]
        | succ j =>
          by_cases h : j = i
          · subst j; simp [w,hi]
          · simp [w,h]
      have zero : f (Function.update (w s) i.succ (w s 0)) = 0 :=
        f.map_eq_zero_of_eq _ (i := i.succ) (j := 0) (by simp [Ne.symm (Fin.succ_ne_zero i)]) (Fin.succ_ne_zero _)
      rw [eq,f.map_update_sub,Function.update_eq_self,zero,sub_zero,ih]
  simpa only [w,Finset.mem_univ,if_true] using h Finset.univ

/-- The slant facet carries the alternating sum of all coordinate minors. -/
lemma slant_orientation (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
  let L : Param (n+1) →L[ℝ] ℝ := ∑ i : Fin (n+1), ContinuousLinearMap.proj i
  have hL (i : Fin (n+1)) : L (basisVec i) = 1 := by
    simp [L,basisVec,Pi.single_apply]
  let F := ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight η)
  have base : F basisVec = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
    simp only [F,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply,hL,one_smul]
  rw [← base,← subtract_first F basisVec]
  unfold F
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp [ContinuousLinearMap.smulRight_apply,hL]
  rfl

open W863SimplexSlice

abbrev Domain (n : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex n

def ins (i : Fin (n+1)) (t : ℝ) (x : Param n) : Param (n+1) :=
  i.insertNth t x

def topChart (i : Fin (n+1)) (x : Param n) : Param (n+1) :=
  ins i (height x) x

lemma swap_insert (i : Fin (n+1)) (a b : ℝ) (x : Param n) :
    ins i.castSucc a (ins i b x) = ins i.succ b (ins i a x) := by
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [← Fin.succAbove_succ_self i,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  · apply Fin.insertNth_eq_iff.mpr
    constructor
    · rw [Fin.removeNth_apply,Fin.succAbove_castSucc_self,Fin.insertNth_apply_same]
    · rw [Fin.removeNth_removeNth_eq_swap,Fin.succAbove_castSucc_self,Fin.predAbove_castSucc_self,
        Fin.removeNth_insertNth,Fin.removeNth_insertNth]

lemma height_ins (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    height (ins i t x) = height x - t := by
  unfold height ins
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

lemma adjacent (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    topChart i.castSucc (ins i t x) = topChart i.succ (ins i (height x-t) x) := by
  unfold topChart
  rw [height_ins,swap_insert,height_ins,sub_sub_cancel]

lemma continuous_height : Continuous (height (n := n)) :=
  continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

lemma continuous_top (i : Fin (n+1)) : Continuous (topChart i) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_height continuous_id

lemma continuous_base (i : Fin (n+1)) : Continuous (ins i 0) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id

lemma integral_chart {f : Param (n+1) → ℂ} (hf : Continuous f)
    (i : Fin (n+1)) :
    (∫ x in Domain n, f (topChart i x)) = ∫ x in Domain n, f (topChart 0 x) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have integ (r : Fin (n+2)) :
          IntegrableOn (fun x => f (topChart r x)) (Domain (n+1)) :=
        (hf.comp (continuous_top r)).continuousOn.integrableOn_compact (compact_domain _)
      rw [integral_slice i _ (integ i.succ),integral_slice i _ (integ i.castSucc)]
      apply setIntegral_congr_fun (closed_domain _).measurableSet
      intro x hx
      have h := height_nonneg hx
      change (∫ t in Icc (0:ℝ) (height x), f (topChart i.succ (ins i t x))) =
        ∫ t in Icc (0:ℝ) (height x), f (topChart i.castSucc (ins i t x))
      simp only [adjacent,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := height x)
          (fun t => f (topChart i.succ (ins i t x))) (height x)).symm

lemma ins_affine (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    ins i t x = ins i 0 x + t • basisVec i := by
  funext j
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,basisVec]
  · intro k
    simp [ins,basisVec,i.succAbove_ne k]

lemma ins_deriv (i : Fin (n+1)) (x : Param n) (t : ℝ) :
    HasDerivAt (fun r => ins i r x) (basisVec i) t := by
  have eq : (fun r => ins i r x) = fun r => ins i 0 x + r • basisVec i :=
    funext fun _ => ins_affine i _ x
  rw [eq]
  simpa only [id_eq,one_smul] using
    (((hasDerivAt_id' t).smul_const (basisVec i)).const_add (ins i 0 x))

lemma derivative_slice (i : Fin (n+1)) {f : Param (n+1) → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Domain (n+1), fderiv ℝ f x (basisVec i)) =
    (∫ x in Domain n, f (topChart i x)) - ∫ x in Domain n, f (ins i 0 x) := by
  have h : Continuous (fun x => fderiv ℝ f x (basisVec i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have top : IntegrableOn (fun x => f (topChart i x)) (Domain n) :=
    (hf.continuous.comp (continuous_top i)).continuousOn.integrableOn_compact (compact_domain _)
  have low : IntegrableOn (fun x => f (ins i 0 x)) (Domain n) :=
    (hf.continuous.comp (continuous_base i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [integral_slice i _ (h.continuousOn.integrableOn_compact (compact_domain _)),← integral_sub top low]
  apply setIntegral_congr_fun (closed_domain _).measurableSet
  intro x hx
  have r : Continuous (fun t => ins i t x) := continuous_iff_continuousAt.mpr fun t =>
    (ins_deriv i x t).continuousAt
  change (∫ t in Icc 0 (height x), fderiv ℝ f (ins i t x) (basisVec i)) =
    f (ins i (height x) x) - f (ins i 0 x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (height_nonneg hx)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => f (ins i t x)) (height_nonneg hx)
    (hf.continuous.comp r).continuousOn
    (fun t _ => ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (ins_deriv i x t))
    ((h.comp r).intervalIntegrable _ _)

lemma eval_smooth {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

lemma top_expansion (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1 : ℂ)^i.val * η (i.removeNth basisVec) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using slant_orientation η

lemma d_expansion {η : AmbientForm (Param (n+1)) n} {x : Param (n+1)}
    (h : DifferentiableAt ℝ η x) :
    extDeriv η x basisVec = ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
      fderiv ℝ (fun y => η y (i.removeNth basisVec)) x (basisVec i) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using extDeriv_apply h basisVec

lemma int_linear {m : ℕ} (a : Fin m → ℂ) {f : Fin m → Param n → ℂ}
    (hf : ∀ i, Continuous (f i)) {g : Param n → ℂ} (eq : ∀ x, g x = ∑ i, a i * f i x) :
    (∫ x in Domain n, g x) = ∑ i, a i * ∫ x in Domain n, f i x := by
  have h (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun x => a i * f i x) (volume.restrict (Domain n)) :=
    (continuous_const.mul (hf i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [funext eq,integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

set_option maxHeartbeats 600000 in
/-- Stokes in the registered affine simplex coordinates, including n = 0. -/
theorem stokes_domain {η : AmbientForm (Param (n+1)) n} (d : Differentiable ℝ η)
    (h : ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 fun y => η y v) :
    (∫ x in Domain (n+1), extDeriv η x basisVec) =
      (∫ x in Domain n, η (topChart 0 x) topFrame) -
        ∑ i : Fin (n+1), (-1 : ℂ)^i.val * ∫ x in Domain n, η (ins i 0 x) (i.removeNth basisVec) := by
  let f := fun (i : Fin (n+1)) (x : Param (n+1)) => η x (i.removeNth basisVec)
  let a := fun i : Fin (n+1) => (-1 : ℂ)^i.val
  have hf (i) : ContDiff ℝ 1 (f i) := h _
  have hd (i) : Continuous (fun x => fderiv ℝ (f i) x (basisVec i)) :=
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht (i) : Continuous (fun x => f i (topChart 0 x)) :=
    (hf i).continuous.comp (continuous_top _)
  rw [int_linear a hd (fun x => d_expansion (d x)),
      int_linear a ht (fun x => top_expansion (η (topChart 0 x))), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_slice i (hf i),integral_chart (hf i).continuous i,mul_sub]

open W863SimplexInterior W863BernsteinNatural

lemma face_val (t : BarySimplex n) (i : Fin (n+2)) (l : Fin (n+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove l) = t.val l := by
  rw [map_coord]
  simp only [Fin.succAbove_right_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma top_affine (t : BarySimplex n) :
    affine (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t) =
      topChart 0 (affine t) := by
  funext i
  change (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t).val
    ((0 : Fin (n+2)).succAbove i) = _
  rw [face_val]
  cases i using Fin.cases with
  | zero =>
    rw [topChart,ins,Fin.insertNth_apply_same]
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    exact eq_sub_of_add_eq total
  | succ i =>
    exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height (affine t))
      (affine t) i).symm

lemma base_affine (t : BarySimplex n) (i : Fin (n+1)) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) =
      ins i 0 (affine t) := by
  symm
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · change 0 = (_root_.stdSimplex.map i.succ.succAbove t).val i.succ
    rw [map_coord]
    simp [Fin.succAbove_ne]
  · funext l
    change t.val l.succ =
      (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove l).succ
    rw [← Fin.succ_succAbove_succ,face_val]

lemma smooth_base (i : Fin (n+1)) : ContDiff ℝ ∞ (ins i 0) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove i]
  simp only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const,fun j => contDiff_apply ℝ ℝ j⟩

lemma smooth_top : ContDiff ℝ ∞ (topChart (0 : Fin (n+1))) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove 0]
  simp only [topChart,ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i),
    fun j => contDiff_apply ℝ ℝ j⟩

lemma coord {m : ℕ} {g : Param n → Param m} {x : Param n}
    (h : DifferentiableAt ℝ g x) (v : Param n) (i : Fin m) :
    fderiv ℝ g x v i = fderiv ℝ (fun y => g y i) x v := by
  rw [fderiv_apply h]
  rfl

lemma dt (x : Param n) (l : Fin n) :
    fderiv ℝ (topChart 0) x (basisVec l) = topFrame l := by
  have h : DifferentiableAt ℝ (topChart (0 : Fin (n+1))) x :=
    (smooth_top.differentiable (by simp)) x
  funext i
  rw [coord h]
  cases i using Fin.cases with
  | zero =>
    have dh : HasFDerivAt height (0 - ∑ i : Fin n, ContinuousLinearMap.proj i :
        Param n →L[ℝ] ℝ) x := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
        (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply i x)
    simp only [topChart,ins,Fin.insertNth_apply_same]
    rw [dh.fderiv]
    simp [topFrame,basisVec,Pi.single_apply]
  | succ i =>
    have eq : (fun y : Param n => topChart 0 y i.succ) = fun y => y i := by
      funext y
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height y) y i
    rw [eq,(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    simp [topFrame,basisVec,Pi.single_apply]

lemma db (x : Param n) (i : Fin (n+1)) (l : Fin n) :
    fderiv ℝ (ins i 0) x (basisVec l) = i.removeNth basisVec l := by
  have h : DifferentiableAt ℝ (ins i 0) x := ((smooth_base i).differentiable (by simp)) x
  funext j
  rw [coord h]
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,Fin.removeNth_apply,basisVec]
  · intro j
    simp only [ins,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
    simp [basisVec,Pi.single_apply]

lemma convex_domain : Convex ℝ (Domain n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (Domain n), x ∈ interior (Domain n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (Domain n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

variable {N : ℕ}
lemma period_formula (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (affine t) = s t) :
    simplexPeriod η s = ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i)) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  obtain ⟨e,d⟩ := extension_derivative s hs g he hx
  simp only [e,d,basisVec]

def pull (η : AmbientForm (HSpace N) n) (g : Param (n+1) → HSpace N) :
    AmbientForm (Param (n+1)) n :=
  fun x => (η (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem pull_smooth {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {g : Param (n+1) → HSpace N} (hg : ContDiff ℝ ∞ g) :
    Differentiable ℝ (pull η g) ∧
      ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 (fun x => pull η g x v) := by
  have h := hη.comp (contDiff_infty.mp hg 1)
  have dh : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  constructor
  · exact fun x => (h.differentiable one_ne_zero x).continuousAlternatingMapCompContinuousLinearMap
      (dh.differentiable one_ne_zero x)
  · intro v
    exact eval_smooth (v := fun x i => fderiv ℝ g x (v i)) h fun i =>
      dh.clm_apply contDiff_const

lemma face_period (η : AmbientForm (HSpace N) n) (s : Simplex (n+1) (HSpace N))
    (g : Param (n+1) → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t, g (affine t) = s t)
    (i : Fin (n+2)) (τ : Param n → Param (n+1)) (v : Fin n → Param (n+1))
    (hτ : ContDiff ℝ ∞ τ)
    (hface : ∀ t : BarySimplex n,
      affine (_root_.stdSimplex.map i.succAbove t) = τ (affine t))
    (dτ : ∀ x l, fderiv ℝ τ x (basisVec l) = v l) :
    simplexPeriod η (simplexFace s i) =
      ∫ x in Domain n, pull η g (τ x) v := by
  have hf (t : BarySimplex n) : (g ∘ τ) (affine t) = simplexFace s i t := by
    rw [Function.comp_apply,← hface,he]
    rfl
  rw [period_formula η _ _ (hg.comp hτ) hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x (hg.differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  simp only [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.comp_apply,dτ]

set_option maxHeartbeats 800000 in
/-- Exact orientation of all faces, using the registered arbitrary
extensions on both sides. -/
theorem stokes_simplex {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {s : Simplex (n+1) (HSpace N)} (hs : IsSmoothSimplex s) :
    (∑ i : Fin (n+2), (-1 : ℂ)^i.val * simplexPeriod η (simplexFace s i)) =
      simplexPeriod (extDeriv η) s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  obtain ⟨dif,hp⟩ := pull_smooth hη h
  have st := stokes_domain dif hp
  have e : simplexPeriod (extDeriv η) s =
      ∫ x in Domain (n+1), extDeriv (pull η g) x basisVec := by
    rw [period_formula _ _ _ h he]
    apply integral_congr_ae
    filter_upwards with x
    unfold pull
    rw [extDeriv_pullback (hη.differentiable one_ne_zero (g x))
      (h.contDiffAt (x := x)) (by simp; decide)]
    rfl
  rw [e,st,Fin.sum_univ_succ,face_period η s g h he 0 (topChart 0) topFrame
    smooth_top top_affine dt]
  simp only [Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [face_period η s g h he i.succ (ins i 0) (i.removeNth basisVec) (smooth_base i)
    (fun t => base_affine t i) (fun x => db x i)]
  simp [pow_succ,neg_mul]

def periods (η : AmbientForm (HSpace N) n) :
    Chain n (HSpace N) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriod η)

theorem periods_eq (η : AmbientForm (HSpace N) n) (c : Chain n (HSpace N)) :
    periods η c = period η c := by
  simp only [periods,Finsupp.linearCombination_apply,period,Rat.smul_def]

theorem stokes_chain {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {c : Chain (n+1) (HSpace N)} (hs : IsSmoothChain c) :
    periods η (boundary n c) = periods (extDeriv η) c := by
  classical
  rw [boundary,Finsupp.linearCombination_apply,periods_eq _ c,period]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro s h
  dsimp only
  rw [map_smul,map_sum,← stokes_simplex hη (hs _ (Finsupp.mem_support_iff.mp h))]
  simp [periods,Finsupp.linearCombination_single,Rat.smul_def]

end
end SimplexStokes
end VerifiedStokes


open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n N q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set (HSpace n)} {c : Chain q (HSpace n)}

lemma germ_in {s : Simplex q (HSpace n)} (hi : ∀ t, s t ∈ K)
    {g : Param q → HSpace n} (eg : ∀ t, g (affine t) = s t)
    {y : Param q} (hy : y ∈ interior (Domain q)) : ∀ᶠ w in 𝓝 y, g w ∈ K := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
  have e := eg (bary w hw)
  rw [affine_bary] at e
  rw [e]
  exact hi _

theorem period_tangent {a b : AmbientForm (HSpace n) q}
    (hu : ChainIn K c) (hs : IsSmoothChain c)
    (h : ∀ (g : Param q → HSpace n), ContDiff ℝ ∞ g → ∀ x,
      (∀ᶠ w in 𝓝 x, g w ∈ K) → back g a x = back g b x) :
    period a c = period b c := by
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s sm
  have ne := Finsupp.mem_support_iff.mp sm
  obtain ⟨g,d,e⟩ := hs s ne
  have dg := contDiff_infty.mpr d
  dsimp only
  rw [period_formula _ _ g dg e,period_formula _ _ g dg e]
  congr 1
  apply integral_congr_ae
  filter_upwards [inside_ae (n:=q)] with y hy
  exact DFunLike.congr_fun (h g dg y (germ_in (hu s ne) e hy)) basisVec


end GraphTransfer
end

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
open GraphTransfer ScalarDisk
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
namespace LocalPotential
noncomputable section

variable {n d k : ℕ} {X : Set (HSpace n)} {θ : AmbientForm (HSpace n) 2}
  {W : Set (HSpace n)} {E : Type} [TopologicalSpace E]

def pt : BarySimplex 0 := _root_.stdSimplex.vertex 0

lemma zero_unique (t : BarySimplex 0) : pt = t := by
  apply Subtype.ext
  funext i
  have h := t.property.2
  rw [Fin.sum_univ_one] at h
  fin_cases i
  simpa [pt] using h.symm

lemma first_face (s : Simplex 1 E) : simplexFace s 0 pt = s (_root_.stdSimplex.vertex 1) := by
  change s (_root_.stdSimplex.map (0 : Fin 2).succAbove (_root_.stdSimplex.vertex 0)) = _
  rw [_root_.stdSimplex.map_vertex]
  rfl

lemma second_face (s : Simplex 1 E) : simplexFace s 1 pt = s (_root_.stdSimplex.vertex 0) := by
  change s (_root_.stdSimplex.map (1 : Fin 2).succAbove (_root_.stdSimplex.vertex 0)) = _
  rw [_root_.stdSimplex.map_vertex]
  rfl

lemma period_point (f : HSpace n → ℂ) (s : Simplex 0 (HSpace n)) :
    simplexPeriod (asZero f) s = f (s pt) := by
  have h : Domain 0 = Set.univ := by
    ext t
    simp [Domain,OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [period_formula _ _ (fun _ => s pt) contDiff_const
    (fun t => congrArg s (zero_unique t)),h,setIntegral_univ,
    Measure.volume_pi_eq_dirac (0:Param 0),integral_dirac]
  rfl

lemma period_exact {f : HSpace n → ℂ} (sf : ContDiff ℝ ∞ f)
    {s : Simplex 1 (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (extDeriv (asZero f)) s =
      f (s (_root_.stdSimplex.vertex 1)) - f (s (_root_.stdSimplex.vertex 0)) := by
  rw [← stokes_simplex (contDiff_infty.mp (asZero_sm sf) 1) hs,Fin.sum_univ_two]
  simp [period_point,first_face,second_face,sub_eq_add_neg]

lemma on_smooth {q : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    {K : Set (HSpace n)} (e : ∀ t, s t ∈ K)
    {α β : AmbientForm (HSpace n) q}
    (h : ∀ (g : Param q → HSpace n), ContDiff ℝ ∞ g → ∀ x,
      (∀ᶠ w in 𝓝 x, g w ∈ K) → back g α x = back g β x) :
    simplexPeriod α s = simplexPeriod β s := by
  classical
  have sm : IsSmoothChain (Finsupp.single s 1) := by
    intro t ht
    by_cases eq : t = s
    · exact eq.symm ▸ hs
    · exact (ht (Finsupp.single_eq_of_ne eq)).elim
  have hu : ChainIn K (Finsupp.single s 1) := by
    intro t ht
    by_cases eq : t = s
    · exact eq.symm ▸ e
    · exact (ht (Finsupp.single_eq_of_ne eq)).elim
  have calc' := period_tangent hu sm h
  rw [← periods_eq,← periods_eq] at calc'
  simpa [periods,Finsupp.linearCombination_single] using calc'

lemma period_sub {q : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    {P Q : AmbientForm (HSpace n) q} (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) :
    simplexPeriod (P - Q) s = simplexPeriod P s - simplexPeriod Q s := by
  obtain ⟨g,hg,eg⟩ := hs
  have dg := contDiff_infty.mpr hg
  have it {A : AmbientForm (HSpace n) q} (sa : ContDiff ℝ ∞ A) :
      IntegrableOn (fun x => A (g x) (fun i => fderiv ℝ g x (basisVec i))) (Domain q) := by
    have c := (ContinuousAlternatingMap.apply ℝ (Param q) ℂ basisVec).continuous.comp
      (back_smooth dg sa).continuous
    exact c.continuousOn.integrableOn_compact (VerifiedStokes.W863SimplexSlice.compact_domain q)
  rw [period_formula _ _ _ dg eg,period_formula _ _ _ dg eg,period_formula _ _ _ dg eg]
  exact integral_sub (it sp) (it sq)

end
end LocalPotential

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer ContinuousAlternatingMap
open scoped Topology BigOperators ContDiff
namespace CupForms
noncomputable section

variable {n j k q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℂ} {B : AmbientForm E q} {x : E} {A : AmbientForm E 1}

abbrev Alt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :=
  E [⋀^Fin q]→L[ℝ] ℂ

def linear : Alt E 1 →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ E (Alt E 0) ℂ
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    ∘L (ContinuousAlternatingMap.curryLeftLI (n:=0) (𝕜:=ℝ) (E:=E) (F:=ℂ)).toContinuousLinearMap

lemma linear_apply (a : Alt E 1) (v : E) : linear a v = a ![v] := by
  change a (Fin.cons v (0 : Fin 0 → E)) = _
  congr 1
  ext i
  fin_cases i
  rfl

def times : Alt E q →L[ℝ] ℂ →L[ℝ] Alt E q :=
  (ContinuousLinearMap.lsmul ℝ ℂ).flip

def pair (a : Alt E 1) (b : Alt E q) : E →L[ℝ] Alt E q :=
  times b ∘L linear a

lemma pair_apply (a : Alt E 1) (b : Alt E q) (u : E) :
    pair a b u = a ![u] • b := by
  rw [pair,ContinuousLinearMap.comp_apply,linear_apply]
  rfl

def wedge (A : AmbientForm E 1) (B : AmbientForm E q) : AmbientForm E (q+1) :=
  fun x => alternatizeUncurryFin (pair (A x) (B x))

lemma smooth_linear {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (g : S →L[ℝ] T) : ContDiff ℝ ∞ g :=
  g.contDiff

lemma scalar_times {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] {b : E → V} (sb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun y => (ContinuousLinearMap.lsmul ℝ ℂ).flip (b y)) :=
  ((ContinuousLinearMap.lsmul ℝ ℂ (E:=V)).flip.contDiff).comp sb

lemma clm_at {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : E → D →L[ℝ] V}
    (h : DifferentiableAt ℝ S x) (w : D) :
    HasFDerivAt (fun y => S y w) ((fderiv ℝ S x).flip w) x := by
  exact (ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp x h.hasFDerivAt

lemma pair_sm (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x => pair (A x) (B x)) :=
  by
    have h : ContDiff ℝ ∞ (fun y => times (B y)) :=
      scalar_times sb
    have g : ContDiff ℝ ∞ (fun y => linear (A y)) :=
      (smooth_linear (S:=Alt E 1) (T:=E →L[ℝ] ℂ) linear).comp sa
    exact h.clm_comp g

lemma wedge_sm (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (wedge A B) :=
  by
    let T : (E →L[ℝ] Alt E q) →L[ℝ] Alt E (q+1) := alternatizeUncurryFinCLM ℝ E ℂ
    have d : ContDiff ℝ ∞ T := smooth_linear (S:=E →L[ℝ] Alt E q) (T:=Alt E (q+1)) T
    exact d.comp (pair_sm sa sb)

lemma wedge_apply (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) (v : Fin (q+1) → E) :
    wedge A B x v = ∑ i : Fin (q+1), (-1 : ℤ)^i.val •
      (A x ![v i] * B x (i.removeNth v)) := by
  simp only [wedge,alternatizeUncurryFin_apply,pair_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]

lemma scalar_rule (sf : ContDiff ℝ ∞ f) (sb : ContDiff ℝ ∞ B) (x : E) :
    extDeriv (f • B) x =
      f x • extDeriv B x + wedge (extDeriv (asZero f)) B x := by
  have e : pair (extDeriv (asZero f) x) (B x) = (fderiv ℝ f x).smulRight (B x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [pair_apply,asZero_d]
    rfl
  rw [wedge,e,extDeriv,extDeriv,fderiv_smul (sf.differentiable (by simp) x)
    (sb.differentiable (by simp) x),alternatizeUncurryFin_add,alternatizeUncurryFin_smul]

def layer (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) :
    E →L[ℝ] E →L[ℝ] Alt E q := fderiv ℝ (fun y => pair (A y) (B y)) x

lemma deriv_layer (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x v w : E) :
    layer A B x v w = (fderiv ℝ A x v) ![w] • B x + A x ![w] • fderiv ℝ B x v := by
  let S := fun y => pair (A y) (B y)
  have h : DifferentiableAt ℝ S x := (pair_sm sa sb).differentiable (by simp) x
  have d := clm_at h w
  have t := (((ContinuousAlternatingMap.apply ℝ E ℂ ![w]).hasFDerivAt.comp x
    ((sa.differentiable (by simp) x).hasFDerivAt)).smul
    (sb.differentiable (by simp) x).hasFDerivAt)
  have e : (fun y => S y w) =
      fun y => (ContinuousAlternatingMap.apply ℝ E ℂ ![w] ∘ A) y • B y := by
    funext y
    exact pair_apply _ _ _
  rw [e] at d
  have eq := DFunLike.congr_fun (d.unique t) v
  rw [add_comm]
  exact eq

lemma deriv_wedge (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x : E) :
    extDeriv (wedge A B) x =
      alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E ℂ ∘L layer A B x) := by
  have h : DifferentiableAt ℝ (fun y => pair (A y) (B y)) x :=
    (pair_sm sa sb).differentiable (by simp) x
  have e : wedge A B =
      (alternatizeUncurryFinCLM ℝ E ℂ) ∘ (fun y => pair (A y) (B y)) := rfl
  rw [e,extDeriv,((alternatizeUncurryFinCLM ℝ E ℂ).hasFDerivAt.comp x h.hasFDerivAt).fderiv]
  rfl

end
end CupForms

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer ContinuousAlternatingMap
open scoped Topology BigOperators ContDiff
namespace CupForms
noncomputable section

variable {n j k q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℂ} {B : AmbientForm E q} {x : E} {A : AmbientForm E 1}

/-- Evaluation of the product of a two-form and a q-form. The second index
is indexed in the tuple left after deletion of the first index. -/
def product (θ : AmbientForm E 2) (B : AmbientForm E q) (x : E) (v : Fin (q+2) → E) : ℂ :=
  ∑ i : Fin (q+1), ∑ j ≥ i, (-1 : ℤ)^(i.val + j.val) •
    (θ x ![v i.castSucc,v j.succ] * B x (j.removeNth (i.castSucc.removeNth v)))

lemma two (A : AmbientForm E 1) (x u v : E) :
    extDeriv A x ![u,v] = (fderiv ℝ A x u) ![v] - (fderiv ℝ A x v) ![u] := by
  have e : (0:Fin 2).removeNth ![u,v] = ![v] := by ext i; fin_cases i; rfl
  have h : (1:Fin 2).removeNth ![u,v] = ![u] := by ext i; fin_cases i; rfl
  rw [extDeriv,alternatizeUncurryFin_apply,Fin.sum_univ_two,e,h]
  simp [sub_eq_add_neg]

def cross (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) :
    E →L[ℝ] E →L[ℝ] Alt E q := 
  ((ContinuousLinearMap.compL ℝ E (Alt E q) (Alt E q)).flip (fderiv ℝ B x)) ∘L
    ((ContinuousLinearMap.lsmul ℝ ℂ (E:=Alt E q)) ∘L linear (A x))

lemma cross_apply (A : AmbientForm E 1) (B : AmbientForm E q) (x u v : E) :
    cross A B x u v = A x ![u] • fderiv ℝ B x v := by
  rw [cross,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,linear_apply]
  rfl

lemma wedge_deriv (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) :
    wedge A (extDeriv B) x =
      alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E ℂ ∘L cross A B x) := by
  have eq : pair (A x) (extDeriv B x) =
      alternatizeUncurryFinCLM ℝ E ℂ ∘L cross A B x := by
    apply ContinuousLinearMap.ext
    intro u
    rw [pair_apply,ContinuousLinearMap.comp_apply,alternatizeUncurryFinCLM_apply,
      cross,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,linear_apply]
    exact (alternatizeUncurryFin_smul (A x ![u]) (fderiv ℝ B x)).symm
  rw [wedge,eq]

lemma deriv_rule (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x : E)
    (v : Fin (q+2) → E) :
    extDeriv (wedge A B) x v + wedge A (extDeriv B) x v =
      product (extDeriv A) B x v := by
  rw [deriv_wedge sa sb,wedge_deriv,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,product,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add,deriv_layer sa sb,deriv_layer sa sb,cross_apply,cross_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.add_apply,
    two]
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,sub_mul]
  congr 1
  abel

end
end CupForms

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1
open VerifiedStokes.SimplexStokes CupForms
open scoped Topology ContDiff BigOperators
namespace WeakTest
noncomputable section

variable {n q : ℕ} {P Q : AmbientForm (HSpace n) (q+1)}
lemma difference (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    {b : Chain (q+1) (HSpace n)} (sb : IsSmoothChain b) :
    period P b - period Q b = period (P-Q) b := by
  have e : periods (P-Q) b = (periods P - periods Q) b := by
    apply on_eq
    intro s hs
    simp only [periods,LinearMap.sub_apply,Finsupp.linearCombination_single,one_smul]
    exact LocalPotential.period_sub (sb s hs) sp sq
  rw [← periods_eq (P-Q),e,LinearMap.sub_apply,periods_eq,periods_eq]


theorem integration :
  ∀ (n k : ℕ) (z : Chain (2*k+2) (HSpace n)), IsSmoothChain z → IsCycle z →
    ∀ (A : AmbientForm (HSpace n) 1) (η : AmbientForm (HSpace n) (2*k)),
    ContDiff ℝ ∞ A → ContDiff ℝ ∞ η →
    ∀ G : AmbientForm (HSpace n) (2*k+2),
    (∀ x v, G x v = ∑ i : Fin (2*k+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (extDeriv A x ![v i.castSucc,v j.succ] * η x (j.removeNth (i.castSucc.removeNth v)))) →
    ∃ F : AmbientForm (HSpace n) (2*k+2),
      (∀ x v, F x v = ∑ i : Fin (2*k+2), (-1:ℤ)^i.val •
          (A x ![v i] * extDeriv η x (i.removeNth v))) ∧ period F z = period G z := by
  intro n k z sz cz A η sa se G hg
  let T := wedge A η
  let F := wedge A (extDeriv η)
  have st : ContDiff ℝ ∞ T := wedge_sm sa se
  have sf : ContDiff ℝ ∞ F := wedge_sm sa (smooth_derivative se)
  have he : G = extDeriv T + F := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rw [Pi.add_apply,ContinuousAlternatingMap.add_apply]
    exact (hg x v).trans (deriv_rule sa se x v).symm
  refine ⟨F,wedge_apply _ _,?_⟩
  have sg : ContDiff ℝ ∞ G := he.symm ▸ (smooth_derivative st).add sf
  have e := difference sg sf sz
  have d : G - F = extDeriv T := by rw [he,add_sub_cancel_right]
  change boundary (2*k+1) z = 0 at cz
  rw [d,← periods_eq (extDeriv T),← stokes_chain (contDiff_infty.mp st 1) sz,cz,map_zero] at e
  exact (sub_eq_zero.mp e).symm
end
end WeakTest

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  exact WeakTest.integration
