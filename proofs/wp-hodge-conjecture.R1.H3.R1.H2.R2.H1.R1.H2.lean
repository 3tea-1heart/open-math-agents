import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ordered cocycle readings and localized smooth forms

Credit: @William7743. The ambient model is due to @Hennyrick.
The preceding reductions are by @AnilAlapati, @jimmyvosika and @William7743.

The subdivision and mesh proofs below adapt @jangsa's
wp-hodge-conjecture.R1.H3.R3.H1, and the Stokes proof adapts
@William7743's wp-hodge-conjecture.R1.H2.R1.H2.R1.H2. Both were taken
from the public Apache 2.0 sources at 76e85e0e2cfe8179e7a271b1e6e649757e341417.
The original sources and credits are retained below.

First subdivide both representatives and their filling. A local cocycle
then has the same reading on one fine smooth cycle as on the initial
rounded cycle. Build a partition of unity on a neighbourhood of X. The
ordered front vertices of a simplex index a form integrated on its back
face. Stokes and the cancellation of the common face allow each coboundary
to be replaced by one exterior derivative, up to sign. The partition
contraction is local as an equality of germs, so all derivatives stay
supported in the prescribed region. A final scalar fixes the norm.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76e85e0e2cfe8179e7a271b1e6e649757e341417/proofs/wp-hodge-conjecture.R1.H2.R1.H2.R1.H2.lean
-- Credit: @William7743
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76e85e0e2cfe8179e7a271b1e6e649757e341417/reductions/wp-hodge-conjecture.R1.H3.R3.lean
-- Credit: @William7743
namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
variable {E : Type} [TopologicalSpace E] {n j : ℕ}

-- My chain lemmas in #326411 and #325942, reproduced locally.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326411
theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

end OMA.FineHodge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76e85e0e2cfe8179e7a271b1e6e649757e341417/proofs/wp-hodge-conjecture.R1.H3.R3.H1.lean
-- Credit: @jangsa
/-
Fine subdivision preserving all smooth periods

The chain homotopy is thin. Each (q+1)-simplex that it uses factors
through the original q-simplex by an affine reparametrization. Its
period against any (q+1)-form is zero by the dimension bound, and
Stokes gives simultaneous preservation of the q-periods. Neither the
Hodge type nor closedness of the test form is needed in positive degree.
Uniform continuity on the finitely many source simplices controls the
mesh. Enlarge a finite net by the vertices of the resulting chain.

This file adapts the following merged sources under Apache 2.0.
* @scipher888, PR 366223, wp-hodge-conjecture.R3.H2.R1.H1
  The affine subdivision, chain homotopy and contraction estimates.
* @longvvy, PR 363294, wp-hodge-conjecture.R3.H2.R2.H1
  The simplex calculus and Stokes theorem.
Both sources are taken at 0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91.
The import supplies @William7743's compactness and chain lemmas.
-/

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
noncomputable section

/-! ### Subdivision on chains -/

def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

lemma pushChain_comp {k : ℕ} {A B C_ : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C_]
    (f : C(B, C_)) (g : C(A, B)) (c : Chain k A) :
    pushChain f (pushChain g c) = pushChain (f.comp g) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, pushChain_single, pushChain_single]
    rfl

lemma pushChain_id {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    pushChain (ContinuousMap.id A) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single]
    rfl

lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

lemma boundary_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain (k + 1) A) :
    boundary k (pushChain f c) = pushChain f (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushChain_single]
    rfl

lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs; exact absurd rfl hs

lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) :
    ChainIn X (c₁ + c₂) := by
  intro s hs t
  have : c₁ s ≠ 0 ∨ c₂ s ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (by simp [h.1, h.2])
  rcases this with h | h
  · exact h₁ s h t
  · exact h₂ s h t

lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (q : ℚ) (hc : ChainIn X c) :
    ChainIn X (q • c) := by
  intro s hs t
  have : c s ≠ 0 := by
    intro h0; exact hs (by simp [h0])
  exact hc s this t

lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact chainIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  intro σ hσ t
  by_cases hEq : σ = s
  · subst hEq; exact hs t
  · exact absurd (Finsupp.single_eq_of_ne hEq) hσ

lemma chainIn_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Set A} {Y : Set B} {f : C(A, B)} (hf : ∀ x ∈ X, f x ∈ Y)
    {c : Chain k A} (hc : ChainIn X c) :
    ChainIn Y (pushChain f c) := by
  have hsum : pushChain f c = ∑ s ∈ c.support, Finsupp.single (f.comp s) (c s) := by
    rw [pushChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_single (f.comp s) (c s) fun t => hf (s t) (hc s hs0 t)

lemma chainIn_univ {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    ChainIn Set.univ c := fun _ _ _ => trivial

/-! ### Affine simplices and affine chains inside `BarySimplex m` -/

def stdVert (m : ℕ) (j : Fin (m + 1)) : BarySimplex m :=
  ⟨fun r => if r = j then (1 : ℝ) else 0, by
    refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

def affSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    Simplex k (BarySimplex m) where
  toFun t :=
    ⟨fun r => ∑ i : Fin (k + 1), t.val i * (v i).val r, by
      refine ⟨fun r => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 r), ?_⟩
      calc (∑ r : Fin (m + 1), ∑ i : Fin (k + 1), t.val i * (v i).val r)
          = ∑ i : Fin (k + 1), ∑ r : Fin (m + 1), t.val i * (v i).val r := Finset.sum_comm
        _ = ∑ i : Fin (k + 1), t.val i * ∑ r : Fin (m + 1), (v i).val r :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin (k + 1), t.val i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(v i).property.2, mul_one]
        _ = 1 := t.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => ?_
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

lemma affSimplex_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimplex v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

lemma affSimplex_stdVert_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a : Fin (k + 1)) : affSimplex v (stdVert k a) = v a := by
  ext r
  change ∑ i : Fin (k + 1), (if i = a then (1 : ℝ) else 0) * (v i).val r = (v a).val r
  simp

lemma affSimplex_stdVert (m : ℕ) :
    affSimplex (stdVert m) = ContinuousMap.id (BarySimplex m) := by
  ext t r
  change ∑ i : Fin (m + 1), t.val i * (if r = i then (1 : ℝ) else 0) = t.val r
  simp

lemma affSimplex_comp {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    (affSimplex v).comp (affSimplex w) = affSimplex (fun i => affSimplex v (w i)) := by
  ext t r
  change (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r) =
    ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r
  calc (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), t.val i * (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ = ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), t.val i * ((w i).val j * (v j).val r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

lemma stdSimplex_map_eq_affSimplex {k : ℕ} (i : Fin (k + 2)) :
    (⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩ :
      Simplex k (BarySimplex (k + 1))) =
    affSimplex (stdVert (k + 1) ∘ i.succAbove) := by
  ext t r
  change (Finsupp.mapDomain i.succAbove (Finsupp.equivFunOnFinite.symm t.val)) r =
    ∑ a : Fin (k + 1), t.val a * if r = i.succAbove a then (1 : ℝ) else 0
  by_cases hr : ∃ a : Fin (k + 1), i.succAbove a = r
  · rcases hr with ⟨a₀, rfl⟩
    rw [Finsupp.mapDomain_apply (Fin.succAbove_right_injective)]
    change t.val a₀ = ∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0
    have hsum : (∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0) =
        ∑ a : Fin (k + 1), if a = a₀ then t.val a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = a₀
      · subst h; simp
      · have hne : i.succAbove a₀ ≠ i.succAbove a := fun heq =>
          h (Fin.succAbove_right_injective heq).symm
        simp [h, hne]
    rw [hsum]; simp
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : r ≠ i.succAbove a := fun h => hr ⟨a, h.symm⟩
    simp [hne]

lemma simplexFace_affSimplex {k m : ℕ}
    (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimplex v) i = affSimplex (v ∘ i.succAbove) := by
  unfold simplexFace
  rw [stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 1
  funext a
  exact affSimplex_stdVert_apply v (i.succAbove a)

def bary {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : BarySimplex m :=
  ⟨fun r => (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (v i).val r, by
    refine ⟨fun r => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (v i).property.1 r), ?_⟩
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum : (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r) = (k : ℝ) + 1 := by
      calc (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r)
          = ∑ _i : Fin (k + 1), (1 : ℝ) := Finset.sum_congr rfl fun i _ => (v i).property.2
        _ = (k : ℝ) + 1 := by simp
    rw [hsum]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp⟩

lemma affSimplex_bary {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    affSimplex v (bary w) = bary (fun i => affSimplex v (w i)) := by
  ext r
  simp only [affSimplex_apply, bary]
  calc (∑ j : Fin (l + 1), ((1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j * (v j).val r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = (1 / ((k : ℝ) + 1)) * ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), (w i).val j * (v j).val r :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), (w i).val j * (v j).val r := by
        rw [Finset.sum_comm]

/-! ### Affine chains, cone operator, and `∂² = 0` -/

abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

def evalAff {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affSimplex v) (1 : ℚ))

lemma evalAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    evalAff (Finsupp.single v q) = Finsupp.single (affSimplex v) q := by
  simp [evalAff]

def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

lemma affBoundary_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affBoundary k m (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [affBoundary]

lemma evalAff_affBoundary {k m : ℕ} (c : AffChain (k + 1) m) :
    evalAff (affBoundary k m c) = boundary k (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, evalAff_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_single, simplexFace_affSimplex]

def affCone {k m : ℕ} (p : BarySimplex m) : AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

lemma affCone_single {k m : ℕ} (p : BarySimplex m)
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affCone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [affCone]

def aug {m : ℕ} : AffChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

lemma aug_single {m : ℕ} (v : Fin 1 → BarySimplex m) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

lemma affBoundary_affCone_zero {m : ℕ} (p : BarySimplex m) (c : AffChain 0 m) :
    affBoundary 0 m (affCone p c) = c - aug c • Finsupp.single (fun _ => p) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, aug_single, Fin.sum_univ_two]
    have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
      funext a; fin_cases a; rfl
    have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ => p := by
      funext a; fin_cases a; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      sub_eq_add_neg]
    simp

lemma affBoundary_affCone_succ {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone p c) = c - affCone p (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, affBoundary_single, Fin.sum_univ_succ]
    have h0 : Fin.cons p v ∘ (0 : Fin (k + 3)).succAbove = v := by
      funext a; simp
    have hsucc : ∀ i : Fin (k + 2),
        Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
      intro i
      funext a
      cases a using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ b =>
        simp only [Function.comp_apply, Fin.cons_succ]
        have hidx : i.succ.succAbove b.succ = (i.succAbove b).succ := by
          ext
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2 <;> (simp_all [Fin.lt_def, Fin.castSucc]; try omega)
        rw [hidx, Fin.cons_succ]
    rw [h0, Fin.val_zero, pow_zero, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_smul, map_sum, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsucc i, affCone_single, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]

lemma succAbove_comp_swap {k : ℕ} {i : Fin (k + 3)} {r : Fin (k + 2)}
    (hir : i.val ≤ r.val) :
    r.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (k + 2)).succAbove =
      i.succAbove ∘ r.succAbove := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove]
  ext
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [Fin.lt_def, Fin.castSucc] <;> omega

lemma double_face_cancel {k : ℕ} {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (g : (Fin (k + 1) → α) → M) (v : Fin (k + 3) → α) :
    (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) = 0 := by
  classical
  have hprod : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) =
      ∑ p : Fin (k + 3) × Fin (k + 2),
        ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← pow_add]
  rw [hprod]
  let P := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)
  let Q_ := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.1.val ≤ p.2.val)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)]
  change (∑ p ∈ P, _) + (∑ p ∈ Q_, _) = 0
  suffices hneg : (∑ p ∈ Q_, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      -(∑ p ∈ P, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) by
    rw [hneg, add_neg_cancel]
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun p hp => (p.2.succ, (⟨p.1.val, by
    have hle := (Finset.mem_filter.mp hp).2; omega⟩ : Fin (k + 2)))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [P, Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x => x.2.val) heq
    dsimp at h1 h2
    exact Prod.ext (Fin.ext h2) (Fin.succ_inj.mp h1)
  · intro q hq
    simp only [Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hgt : q.2.val < q.1.val := not_le.mp hq
    let p : Fin (k + 3) × Fin (k + 2) :=
      (⟨q.2.val, by omega⟩, ⟨q.1.val - 1, by omega⟩)
    refine ⟨p, ?_, ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
    · apply Prod.ext
      · apply Fin.ext; dsimp [p]; omega
      · apply Fin.ext; dsimp [p]
  · intro p hp
    have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
    have hcomp : p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        p.1.succAbove ∘ p.2.succAbove := succAbove_comp_swap hle
    have hfun : v ∘ p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        v ∘ p.1.succAbove ∘ p.2.succAbove := by
      funext x; exact congrArg v (congrFun hcomp x)
    rw [hfun]
    have hpow : (-1 : ℚ) ^ (p.2.succ.val + p.1.val) = -((-1 : ℚ) ^ (p.1.val + p.2.val)) := by
      rw [Fin.val_succ, show p.2.val + 1 + p.1.val = (p.1.val + p.2.val) + 1 by omega,
        pow_succ, mul_neg_one]
    change -((-1 : ℚ) ^ (p.1.val + p.2.val) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      ((-1 : ℚ) ^ (p.2.succ.val + p.1.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)
    rw [hpow, neg_smul]

def affMap {k m m' : ℕ} (f : BarySimplex m → BarySimplex m') :
    AffChain k m →ₗ[ℚ] AffChain k m' :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

lemma affMap_single {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affMap f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [affMap]

lemma evalAff_affMap {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l) :
    evalAff (affMap (affSimplex v) c) = pushChain (affSimplex v) (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affMap_single, evalAff_single, evalAff_single, pushChain_single, affSimplex_comp]
    rfl

lemma affMap_affCone {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (p : BarySimplex m) (c : AffChain k m) :
    affMap f (affCone p c) = affCone (f p) (affMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affCone_single, affMap_single, affMap_single, affCone_single]
    congr 1
    funext a
    cases a using Fin.cases <;> simp

/-! ### Universal barycentric subdivision `subdiv` and chain homotopy `homotop` -/

def subdiv : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain k m
  | 0, _, v => Finsupp.single v 1
  | k + 1, _, v =>
    affCone (bary v) (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove))

def homotop : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain (k + 1) m
  | 0, _, _ => 0
  | k + 1, _, v =>
    affCone (bary v) (Finsupp.single v 1 - subdiv (k + 1) v -
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove))

lemma affMap_subdiv {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (subdiv k w) = subdiv k (affSimplex f ∘ w)
  | 0, w => by simp [subdiv, affMap_single]
  | k + 1, w => by
    rw [subdiv, subdiv, affMap_affCone, affSimplex_bary, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_subdiv f k (w ∘ i.succAbove)]
    rfl

lemma affMap_homotop {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (homotop k w) = homotop k (affSimplex f ∘ w)
  | 0, w => by simp [homotop]
  | k + 1, w => by
    rw [homotop, homotop, affMap_affCone, affSimplex_bary]
    congr 1
    rw [map_sub, map_sub, affMap_single, affMap_subdiv, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_homotop f k (w ∘ i.succAbove)]
    rfl

lemma affBoundary_subdiv :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary k m (subdiv (k + 1) v) =
        ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [subdiv, affBoundary_affCone_zero]
    have haug : aug (∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove)) = 0 := by
      simp only [subdiv]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, aug_single, aug_single]
      norm_num
    rw [haug, zero_smul, sub_zero]
  | k + 1, m, v => by
    rw [subdiv, affBoundary_affCone_succ]
    have hzero : affBoundary k m
        (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary k m (((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • subdiv k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_subdiv k m (v ∘ i.succAbove)]
        rfl
      simp_rw [hterm]
      exact double_face_cancel (fun w => subdiv k w) v
    rw [hzero, map_zero, sub_zero]

lemma affBoundary_homotop_zero (m : ℕ) (v : Fin 1 → BarySimplex m) :
    affBoundary 0 m (homotop 0 v) = Finsupp.single v 1 - subdiv 0 v := by
  simp [homotop, subdiv]

lemma affBoundary_homotop_succ :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary (k + 1) m (homotop (k + 1) v) =
        Finsupp.single v 1 - subdiv (k + 1) v -
          ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have h0 : affBoundary 0 m (Finsupp.single v 1 - subdiv 1 v -
        ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • homotop 0 (v ∘ i.succAbove)) = 0 := by
      simp only [homotop, smul_zero, Finset.sum_const_zero, sub_zero, map_sub,
        affBoundary_single, affBoundary_subdiv, one_smul]
      have heq : (∑ i : Fin 2, Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) =
          ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [subdiv]
      rw [heq, sub_self]
    rw [h0, map_zero, sub_zero]
  | k + 1, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have hzero : affBoundary (k + 1) m (Finsupp.single v 1 - subdiv (k + 2) v -
        ∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sub, map_sub, affBoundary_single, one_smul, affBoundary_subdiv, map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary (k + 1) m (((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1 -
          ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove) -
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • homotop k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_homotop_succ k m (v ∘ i.succAbove), smul_sub, smul_sub]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        double_face_cancel (fun w => homotop k w) v, sub_zero]
      have h1 : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) (1 : ℚ)) =
          ∑ i : Fin (k + 3), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [h1, sub_sub_sub_cancel_right, sub_self]
    rw [hzero, map_zero, sub_zero]

/-! ### Subdivision and homotopy operators on singular chains `Chain k E` -/

def subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (subdiv k (stdVert k))))

def homotopChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (homotop k (stdVert k))))

lemma subdivChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    subdivChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (subdiv k (stdVert k))) := by
  simp [subdivChain]

lemma homotopChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    homotopChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (homotop k (stdVert k))) := by
  simp [homotopChain]

lemma boundary_subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary k (subdivChain (k + 1) c) = subdivChain k (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [subdivChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_subdiv, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subdivChain_single, map_smul, map_smul]
    congr 1
    unfold simplexFace
    rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
        stdVert (k + 1) ∘ i.succAbove := by
      funext a; exact affSimplex_stdVert_apply _ a
    rw [hcomp]

lemma boundary_homotopChain_zero {E : Type*} [TopologicalSpace E] (c : Chain 0 E) :
    boundary 0 (homotopChain 0 c) = c - subdivChain 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single s q =>
    rw [homotopChain_single, subdivChain_single, map_smul, boundary_pushChain,
      ← evalAff_affBoundary, affBoundary_homotop_zero, map_sub, map_sub,
      evalAff_single, pushChain_single, affSimplex_stdVert, ContinuousMap.comp_id,
      smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma boundary_homotopChain_succ (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary (k + 1) (homotopChain (k + 1) c) + homotopChain k (boundary k c) =
      c - subdivChain (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    have h := congrArg₂ (· + ·) hx hy
    have hlhs : boundary (k + 1) (homotopChain (k + 1) x) +
        boundary (k + 1) (homotopChain (k + 1) y) +
        (homotopChain k (boundary k x) + homotopChain k (boundary k y)) =
        (boundary (k + 1) (homotopChain (k + 1) x) + homotopChain k (boundary k x)) +
        (boundary (k + 1) (homotopChain (k + 1) y) + homotopChain k (boundary k y)) := by abel
    rw [hlhs, h]
    abel
  | single s q =>
    rw [homotopChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_homotop_succ,
      map_sub, map_sub, map_sub, map_sub, evalAff_single, pushChain_single,
      affSimplex_stdVert, ContinuousMap.comp_id, map_sum, map_sum, subdivChain_single,
      smul_sub, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsum : (∑ i : Fin (k + 2), homotopChain k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) =
        ∑ i : Fin (k + 2), pushChain s (evalAff (((-1 : ℚ) ^ i.val) • homotop k (stdVert (k + 1) ∘ i.succAbove))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [homotopChain_single, map_smul, map_smul]
      congr 1
      unfold simplexFace
      rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_homotop]
      have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
          stdVert (k + 1) ∘ i.succAbove := by
        funext a; exact affSimplex_stdVert_apply _ a
      rw [hcomp]
    rw [hsum]
    abel

lemma chainIn_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (subdivChain k c) := by
  have hsum : subdivChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (subdiv k (stdVert k))) := by
    rw [subdivChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

lemma chainIn_homotopChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (homotopChain k c) := by
  have hsum : homotopChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (homotop k (stdVert k))) := by
    rw [homotopChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

lemma isCycle_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    IsCycle (subdivChain k c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (subdivChain (j + 1) c) = 0
    rw [boundary_subdivChain, hc, map_zero]

lemma boundary_homotopChain_of_isCycle {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    boundary k (homotopChain k c) = c - subdivChain k c := by
  cases k with
  | zero => exact boundary_homotopChain_zero c
  | succ j =>
    have h := boundary_homotopChain_succ j c
    have hc' : boundary j c = 0 := hc
    rw [hc', map_zero, add_zero] at h
    exact h

/-! ### Iterated subdivision and mesh-diameter contraction -/

lemma chainIn_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact chainIn_subdivChain ih

lemma isCycle_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) {c : Chain k E} (hc : IsCycle c) :
    IsCycle ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact isCycle_subdivChain ih

lemma exists_homotopy_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hY : ChainIn Y c) (hc : IsCycle c) :
    ∃ b : Chain (k + 1) E, ChainIn Y b ∧ boundary k b = c - (subdivChain k)^[r] c := by
  refine ⟨∑ t ∈ Finset.range r, homotopChain k ((subdivChain k)^[t] c), ?_, ?_⟩
  · refine chainIn_sum (Finset.range r) _ fun t _ => ?_
    exact chainIn_homotopChain (chainIn_subdivIter t hY)
  · rw [map_sum]
    have hterm : ∀ t ∈ Finset.range r,
        boundary k (homotopChain k ((subdivChain k)^[t] c)) =
          (subdivChain k)^[t] c - (subdivChain k)^[t + 1] c := by
      intro t _
      rw [boundary_homotopChain_of_isCycle (isCycle_subdivIter t hc), Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hterm]
    clear hterm
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-- Affine-level iterated subdivision operator `AffChain k m →ₗ[ℚ] AffChain k m`. -/
def subdivAff (k m : ℕ) : AffChain k m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v : Fin (k + 1) → BarySimplex m => subdiv k v)

lemma subdivAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    subdivAff k m (Finsupp.single v q) = q • subdiv k v := by
  simp [subdivAff]

lemma subdivChain_evalAff {k m : ℕ} (c : AffChain k m) :
    subdivChain k (evalAff c) = evalAff (subdivAff k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [evalAff_single, subdivChain_single, subdivAff_single, map_smul,
      ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex v ∘ stdVert k = v := by
      funext a; exact affSimplex_stdVert_apply v a
    rw [hcomp]

lemma subdivChain_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain k A) :
    subdivChain k (pushChain f c) = pushChain f (subdivChain k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, subdivChain_single, subdivChain_single, map_smul, pushChain_comp]

lemma subdivIter_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) (s : Simplex k E) :
    (subdivChain k)^[r] (Finsupp.single s (1 : ℚ)) =
      pushChain s (evalAff ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ)))) := by
  induction r with
  | zero =>
    simp [evalAff_single, pushChain_single, affSimplex_stdVert]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, subdivChain_pushChain, subdivChain_evalAff,
      Function.iterate_succ_apply']

/-! ### Metric diameter contraction in `BarySimplex m` -/

lemma dist_le_one_barySimplex {m : ℕ} (x y : BarySimplex m) :
    dist x y ≤ 1 := by
  rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]
  intro r
  rw [Real.dist_eq]
  have hx0 : 0 ≤ x.val r := x.property.1 r
  have hy0 : 0 ≤ y.val r := y.property.1 r
  have hx1 : x.val r ≤ 1 := by
    calc x.val r ≤ ∑ i : Fin (m + 1), x.val i :=
          Finset.single_le_sum (fun i _ => x.property.1 i) (Finset.mem_univ r)
      _ = 1 := x.property.2
  have hy1 : y.val r ≤ 1 := by
    calc y.val r ≤ ∑ i : Fin (m + 1), y.val i :=
          Finset.single_le_sum (fun i _ => y.property.1 i) (Finset.mem_univ r)
      _ = 1 := y.property.2
  rw [abs_le]
  constructor <;> linarith

lemma dist_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (x y : BarySimplex k) :
    dist (affSimplex v x) (affSimplex v y) ≤ D := by
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq, affSimplex_apply, affSimplex_apply]
  have hdiff : (∑ i : Fin (k + 1), x.val i * (v i).val r) -
      (∑ j : Fin (k + 1), y.val j * (v j).val r) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r) := by
    have h1 : (∑ i : Fin (k + 1), x.val i * (v i).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc x.val i * (v i).val r = x.val i * (∑ j : Fin (k + 1), y.val j) * (v i).val r := by
            rw [y.property.2, mul_one]
        _ = (∑ j : Fin (k + 1), x.val i * y.val j) * (v i).val r := by rw [Finset.mul_sum]
        _ = ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := Finset.sum_mul _ _ _
    have h2 : (∑ j : Fin (k + 1), y.val j * (v j).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v j).val r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc y.val j * (v j).val r = (∑ i : Fin (k + 1), x.val i) * y.val j * (v j).val r := by
            rw [x.property.2, one_mul]
        _ = (∑ i : Fin (k + 1), x.val i * y.val j) * (v j).val r := by rw [Finset.sum_mul]
        _ = ∑ i : Fin (k + 1), x.val i * y.val j * (v j).val r := Finset.sum_mul _ _ _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)|
      ≤ ∑ i : Fin (k + 1), |∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (x.property.1 i) (y.property.1 j))]
        have hcoord : |(v i).val r - (v j).val r| ≤ D := by
          have := dist_le_pi_dist (v i).val (v j).val r
          rw [Real.dist_eq] at this
          exact this.trans (hv i j)
        exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg (x.property.1 i) (y.property.1 j))
    _ = D := by
        have : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D) =
            (∑ i : Fin (k + 1), x.val i) * (∑ j : Fin (k + 1), y.val j) * D := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [this, x.property.2, y.property.2, one_mul, one_mul]

lemma dist_bary_vertex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (a : Fin (k + 1)) :
    dist (bary v) (v a) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq]
  change |(1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r| ≤ _
  have hdiff : (1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r =
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsum_va : (∑ i : Fin (k + 1), (v a).val r) = ((k : ℝ) + 1) * (v a).val r := by
      simp
    have herase : (∑ i : Fin (k + 1), ((v i).val r - (v a).val r)) =
        ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), sub_self, zero_add]
    rw [← herase, Finset.sum_sub_distrib, hsum_va]
    field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
  have hcard : (Finset.univ.erase a).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    omega
  calc (1 / ((k : ℝ) + 1)) * |∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r)|
      ≤ (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, |(v i).val r - (v a).val r| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((k : ℝ) + 1)) * ∑ _i ∈ Finset.univ.erase a, D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        have := dist_le_pi_dist (v i).val (v a).val r
        rw [Real.dist_eq] at this
        exact this.trans (hv i a)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring

lemma dist_bary_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (t : BarySimplex k) :
    dist (bary v) (affSimplex v t) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq, affSimplex_apply]
  have hdiff : (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r =
      ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
    calc (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r
        = (∑ i : Fin (k + 1), t.val i) * (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [t.property.2, one_mul]
      _ = (∑ i : Fin (k + 1), t.val i * (bary v).val r) - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [Finset.sum_mul]
      _ = ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r)|
      ≤ ∑ i : Fin (k + 1), |t.val i * ((bary v).val r - (v i).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), t.val i * (((k : ℝ) / ((k : ℝ) + 1)) * D) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.property.1 i)]
        have hcoord : |(bary v).val r - (v i).val r| ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
          have := dist_le_pi_dist (bary v).val (v i).val r
          rw [Real.dist_eq] at this
          exact this.trans (dist_bary_vertex_le hD v hv i)
        exact mul_le_mul_of_nonneg_left hcoord (t.property.1 i)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [← Finset.sum_mul, t.property.2, one_mul]

lemma support_affCone_mem {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
    {w : Fin (k + 2) → BarySimplex m} (hw : affCone p c w ≠ 0) :
    ∃ w' : Fin (k + 1) → BarySimplex m, c w' ≠ 0 ∧ w = Fin.cons p w' := by
  have hsum : affCone p c = ∑ w' ∈ c.support, Finsupp.single (Fin.cons p w') (c w') := by
    rw [affCone, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun w' _ => by simp
  rw [hsum, Finsupp.finsetSum_apply] at hw
  obtain ⟨w', hw'mem, hw'ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  refine ⟨w', Finsupp.mem_support_iff.mp hw'mem, ?_⟩
  by_contra hne
  exact hw'ne (Finsupp.single_eq_of_ne hne)

lemma subdiv_support_diam :
    ∀ (k m : ℕ) {D : ℝ}, 0 ≤ D →
      ∀ (v : Fin (k + 1) → BarySimplex m),
        (∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D) →
        ∀ w : Fin (k + 1) → BarySimplex m, subdiv k v w ≠ 0 →
          (∀ c : Fin (k + 1), ∃ t : BarySimplex k, w c = affSimplex v t) ∧
          (∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D)
  | 0, m, D, hD, v, _, w, hw => by
    have heq : w = v := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    refine ⟨fun c => ⟨stdVert 0 c, (affSimplex_stdVert_apply w c).symm⟩, fun a b => ?_⟩
    have : a = b := Fin.ext (by omega)
    subst this; simp
  | k + 1, m, D, hD, v, hv, w, hw => by
    simp only [subdiv] at hw
    obtain ⟨w', hw'ne, rfl⟩ := support_affCone_mem (bary v) _ hw
    rw [Finsupp.finsetSum_apply] at hw'ne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'ne
    have hsub_ne : subdiv k (v ∘ i.succAbove) w' ≠ 0 := by
      intro h0; exact hi (by simp [h0])
    have hv_i : ∀ a b : Fin (k + 1), dist ((v ∘ i.succAbove) a) ((v ∘ i.succAbove) b) ≤ D :=
      fun a b => hv (i.succAbove a) (i.succAbove b)
    obtain ⟨hconv', hdiam'⟩ := subdiv_support_diam k m hD (v ∘ i.succAbove) hv_i w' hsub_ne
    have hconv_v : ∀ c : Fin (k + 1), ∃ t : BarySimplex (k + 1), w' c = affSimplex v t := by
      intro c
      obtain ⟨t', ht'⟩ := hconv' c
      refine ⟨affSimplex (stdVert (k + 1) ∘ i.succAbove) t', ?_⟩
      rw [ht']
      have hface := simplexFace_affSimplex v i
      unfold simplexFace at hface
      rw [stdSimplex_map_eq_affSimplex] at hface
      exact (congrArg (fun (f : Simplex k (BarySimplex m)) => f t') hface).symm
    have hratio : ((k : ℝ) / ((k : ℝ) + 1)) ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨fun c => ?_, fun a b => ?_⟩
    · cases c using Fin.cases with
      | zero =>
        refine ⟨bary (stdVert (k + 1)), ?_⟩
        rw [Fin.cons_zero, affSimplex_bary]
        congr 1
        funext j; exact (affSimplex_stdVert_apply v j).symm
      | succ c' =>
        rw [Fin.cons_succ]
        exact hconv_v c'
    · cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp; positivity
        | succ b' =>
          rw [Fin.cons_zero, Fin.cons_succ]
          obtain ⟨t, ht⟩ := hconv_v b'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          rw [Fin.cons_succ, Fin.cons_zero, dist_comm]
          obtain ⟨t, ht⟩ := hconv_v a'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
        | succ b' =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact (hdiam' a' b').trans (mul_le_mul_of_nonneg_right hratio hD)

lemma subdivAffIter_diam (k : ℕ) :
    ∀ r : ℕ, ∀ w : Fin (k + 1) → BarySimplex k,
      ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))) w ≠ 0 →
        ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by
  intro r
  induction r with
  | zero =>
    intro w hw a b
    have heq : w = stdVert k := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    simpa using dist_le_one_barySimplex (stdVert k a) (stdVert k b)
  | succ r ih =>
    intro w hw a b
    rw [Function.iterate_succ_apply'] at hw
    set c := (subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))
    have hsum : subdivAff k k c = ∑ v ∈ c.support, c v • subdiv k v := by
      rw [subdivAff, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hsum, Finsupp.finsetSum_apply] at hw
    obtain ⟨v, hvmem, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsub_ne : subdiv k v w ≠ 0 := by
      intro h0; exact hvne (by simp [h0])
    have hv_diam := ih v (Finsupp.mem_support_iff.mp hvmem)
    have hD0 : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by positivity
    have hstep := (subdiv_support_diam k k hD0 v hv_diam w hsub_ne).2 a b
    simpa [pow_succ'] using hstep

/-! ### Compactness of `BarySimplex j` -/

lemma isCompact_barySimplex (j : ℕ) :
    IsCompact (Set.univ : Set (BarySimplex j)) := by
  have hsub : _root_.stdSimplex ℝ (Fin (j + 1)) ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ r : Fin (j + 1), x r := Finset.single_le_sum (fun r _ => hx.1 r) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hclosed : IsClosed (_root_.stdSimplex ℝ (Fin (j + 1))) := by
    have heq : _root_.stdSimplex ℝ (Fin (j + 1)) =
        (⋂ i : Fin (j + 1), {x : Fin (j + 1) → ℝ | 0 ≤ x i}) ∩
        {x : Fin (j + 1) → ℝ | ∑ i : Fin (j + 1), x i = 1} := by
      ext x; simp [_root_.stdSimplex]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  have hcomp_box : IsCompact (Set.pi Set.univ (fun _ : Fin (j + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have : CompactSpace (BarySimplex j) :=
    isCompact_iff_compactSpace.mp (hcomp_box.of_isClosed_subset hclosed hsub)
  exact isCompact_univ

end
end OMA.FineHodge
namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open Filter
open scoped BigOperators
noncomputable section

/-- Trace any simplex surviving cancellation to one input simplex and a
tuple of vertices of the subdivided parameter simplex. -/
lemma trace_simplex {E : Type} [TopologicalSpace E] {j : ℕ} (r : ℕ) (a : Chain j E)
    (σ : Simplex j E) (hσ : (subdivChain j)^[r] a σ ≠ 0) :
    ∃ s ∈ a.support, ∃ w : Fin (j+1) → BarySimplex j,
      σ = s.comp (affSimplex w) ∧
      ∀ p q : Fin (j+1), dist (w p) (w q) ≤ ((j : ℝ) / (j+1)) ^ r := by
  classical
  have hu_eq : (subdivChain j)^[r] a =
      ∑ s ∈ a.support, a s • ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) := by
    clear hσ
    induction r with
    | zero => exact (OMA.FineHodge.atom_decomp a).symm
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun s _ => by
        rw [map_smul, Function.iterate_succ_apply']
  rw [hu_eq, Finsupp.finsetSum_apply] at hσ
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  have hiter_ne : ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) σ ≠ 0 := by
    intro h0
    exact hsne (by simp [h0])
  rw [subdivIter_single] at hiter_ne
  set c := (subdivAff j j)^[r] (Finsupp.single (stdVert j) (1 : ℚ))
  have hpush_eq : pushChain s (evalAff c) =
      ∑ w ∈ c.support, Finsupp.single (s.comp (affSimplex w)) (c w) := by
    have heval : evalAff c = ∑ w ∈ c.support, Finsupp.single (affSimplex w) (c w) := by
      rw [evalAff, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w _ => by simp
    rw [heval, map_sum]
    refine Finset.sum_congr rfl fun w _ => pushChain_single s (affSimplex w) (c w)
  rw [hpush_eq, Finsupp.finsetSum_apply] at hiter_ne
  obtain ⟨w, hwmem, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hiter_ne
  refine ⟨s,hs,w,?_,subdivAffIter_diam j r w (Finsupp.mem_support_iff.mp hwmem)⟩
  by_contra hne
  exact hwne (Finsupp.single_eq_of_ne hne)

lemma mesh {E : Type} [MetricSpace E] {j : ℕ} (a : Chain j E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ σ, (subdivChain j)^[r] a σ ≠ 0 →
      ∀ x y, dist (σ x) (σ y) < δ := by
  have : CompactSpace (BarySimplex j) := isCompact_univ_iff.mp (isCompact_barySimplex j)
  let c := (j : ℝ) / (j+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c < 1 := by
    unfold c
    rw [div_lt_one (by positivity)]
    linarith
  have hall : ∀ᶠ r : ℕ in atTop, ∀ s ∈ a.support, ∀ u v : BarySimplex j,
      dist u v ≤ c ^ r → dist (s u) (s v) < δ := by
    rw [Filter.eventually_all_finset]
    intro s _
    obtain ⟨ε,hε,he⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous s.continuous) δ hδ
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').eventually
      (gt_mem_nhds hε)] with r hr u v huv
    exact he (lt_of_le_of_lt huv hr)
  filter_upwards [hall] with r hr σ hσ x y
  obtain ⟨s,hs,w,rfl,hw⟩ := trace_simplex r a σ hσ
  exact hr s hs _ _ (dist_affSimplex_le (pow_nonneg hc r) w hw x y)

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open Filter MeasureTheory Set Topology
open scoped BigOperators
noncomputable section
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)

/-! An affine parametrization factors through a Euclidean space of the
dimension of the original simplex. This also applies to the one-higher
dimensional simplices in the chain homotopy. -/

def reparam {p q : ℕ} (v : Fin (p+1) → BarySimplex q) (t : Param p) : Param q :=
  fun j => (1 - ∑ i, t i) * (v 0).val j.succ + ∑ i, t i * (v i.succ).val j.succ

lemma reparam_smooth {p q : ℕ} (v : Fin (p+1) → BarySimplex q) :
    ContDiff ℝ CInf (reparam v) := by
  rw [contDiff_pi]
  intro j
  have h (i : Fin p) : ContDiff ℝ CInf (fun t : Param p => t i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i).contDiff
  exact ((contDiff_const.sub (ContDiff.sum fun i _ => h i)).mul contDiff_const).add
    (ContDiff.sum fun i _ => (h i).mul contDiff_const)

lemma reparam_bary {p q : ℕ} (v : Fin (p+1) → BarySimplex q) (x : BarySimplex p) :
    reparam v (fun i => x.val i.succ) = fun j => (affSimplex v x).val j.succ := by
  have hx := x.property.2
  rw [Fin.sum_univ_succ] at hx
  funext j
  rw [affSimplex_apply,Fin.sum_univ_succ]
  simp only [reparam,← hx,add_sub_cancel_right]

lemma affine_smooth {p q n : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    (v : Fin (p+1) → BarySimplex q) : IsSmoothSimplex (s.comp (affSimplex v)) := by
  obtain ⟨g,hg,he⟩ := hs
  refine ⟨g ∘ reparam v,fun r => (hg r).comp (contDiff_infty.mp (reparam_smooth v) r),?_⟩
  intro t
  rw [Function.comp_apply,reparam_bary]
  exact he _

open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
/-- All degrees, including a path that factors through a point. -/
lemma thin {q n : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    (v : Fin (q+2) → BarySimplex q) (β : AmbientForm (HSpace n) (q+1)) :
    simplexPeriod β (s.comp (affSimplex v)) = 0 := by
  obtain ⟨g,hg,he⟩ := hs
  have agree : ∀ t, (g ∘ reparam v) (affine t) = (s.comp (affSimplex v)) t := by
    intro t
    change g (reparam v (fun i => t.val i.succ)) = _
    rw [reparam_bary]
    exact he _
  rw [period_formula _ _ _ ((contDiff_infty.mpr hg).comp (reparam_smooth v)) agree]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u _
  have hdg : DifferentiableAt ℝ g (reparam v u) :=
    (hg 1).contDiffAt.differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ (reparam v) u :=
    (reparam_smooth v).contDiffAt.differentiableAt (by simp [CInf])
  let A := (β ((g ∘ reparam v) u)).compContinuousLinearMap (fderiv ℝ g (reparam v u))
  let w : Fin (q+1) → Param q := fun j => fderiv ℝ (reparam v) u (basisVec j)
  have hd : ¬ LinearIndependent ℝ w := by
    intro h
    have hle := h.fintype_card_le_finrank
    simp [Param] at hle
  rw [fderiv_comp u hdg hdr]
  exact A.toAlternatingMap.map_linearDependent w hd

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.SimplexStokes
open scoped BigOperators
noncomputable section

lemma smooth_iter {n q : ℕ} {c : Chain q (HSpace n)} (hc : IsSmoothChain c) (r : ℕ) :
    IsSmoothChain ((subdivChain q)^[r] c) := by
  intro σ hσ
  obtain ⟨s,hs,w,rfl,_⟩ := trace_simplex r c σ hσ
  exact affine_smooth (hc s (Finsupp.mem_support_iff.mp hs)) w

/-- Stokes on a simplex factored through a lower-dimensional simplex.
Closedness is unnecessary. -/
lemma thin_boundary {q n : ℕ} {s : Simplex q (HSpace n)}
    (hs : IsSmoothSimplex s) (v : Fin (q+2) → BarySimplex q)
    {ω : AmbientForm (HSpace n) q} (hω : ∀ r : ℕ, ContDiff ℝ r ω) :
    Finsupp.linearCombination ℚ (simplexPeriod ω)
      (boundary q (Finsupp.single (s.comp (affSimplex v)) 1)) = 0 := by
  have he := (stokes_simplex (η:=ω) (hω 1) (affine_smooth hs v)).symm
  rw [thin hs v] at he
  rw [boundary_single,one_smul,map_sum]
  simpa only [Finsupp.linearCombination_single,Rat.smul_def,Rat.cast_pow,
    Rat.cast_neg,Rat.cast_one] using he.symm

lemma period_step {q n : ℕ} {c : Chain q (HSpace n)}
    (hc : IsSmoothChain c) (hz : IsCycle c) {ω : AmbientForm (HSpace n) q}
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) :
    period ω (subdivChain q c) = period ω c := by
  let P := Finsupp.linearCombination ℚ (simplexPeriod ω)
  have hP (u : Chain q (HSpace n)) : P u = period ω u := by
    simp only [P,Finsupp.linearCombination_apply,period,Rat.smul_def]
  have h : ((P.comp (boundary q)).comp (homotopChain q)) c = 0 := by
    apply on_eq _ (0 : Chain q (HSpace n) →ₗ[ℚ] ℂ) c
    intro s hs
    change P (boundary q (homotopChain q (Finsupp.single s 1))) = 0
    rw [homotopChain_single,one_smul]
    suffices ∀ a : AffChain (q+1) q, P (boundary q (pushChain s (evalAff a))) = 0 from
      this _
    intro a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,zero_add]
    | single v b =>
      rw [evalAff_single,pushChain_single]
      have he : Finsupp.single (s.comp (affSimplex v)) b =
          b • Finsupp.single (s.comp (affSimplex v)) (1 : ℚ) := by simp
      rw [he,map_smul,map_smul,show P (boundary q
        (Finsupp.single (s.comp (affSimplex v)) 1)) = 0 from
        thin_boundary (hc s hs) v hω,smul_zero]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,boundary_homotopChain_of_isCycle hz,
    map_sub,hP,hP,sub_eq_zero] at h
  exact h.symm

lemma period_iter {q n : ℕ} {c : Chain q (HSpace n)}
    (hc : IsSmoothChain c) (hz : IsCycle c) (r : ℕ) {ω : AmbientForm (HSpace n) q}
    (hω : ∀ i : ℕ, ContDiff ℝ i ω) :
    period ω ((subdivChain q)^[r] c) = period ω c := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',period_step (smooth_iter hc r)
      (isCycle_subdivIter r hz) hω,ih]

end
end OMA.FineHodge


namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators
noncomputable section

variable {E : Type} [MetricSpace E] {j : ℕ}

/-- A cochain with the ordered, not necessarily alternating, sign convention. -/
def reading (h : E → E) (f : (Fin (j+1) → E) → ℚ) : Chain j E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun s : Simplex j E =>
    f (fun i => h (s (_root_.stdSimplex.vertex i))))

lemma reading_sum (h : E → E) (f : (Fin (j+1) → E) → ℚ) (u : Chain j E) :
    reading h f u =
      ∑ s ∈ u.support, u s * f (fun i => h (s (_root_.stdSimplex.vertex i))) := by
  simp only [reading, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

lemma local_boundary {X : Set E} {T : Finset E} {r η : ℝ} {h : E → E}
    (er : η ≤ r/8) (move : ∀ x ∈ X, h x ∈ T ∧ dist (h x) x < η)
    {f : (Fin (j+1) → E) → ℚ}
    (closed : ∀ v : Fin (j+2) → E, (∀ i, v i ∈ T) →
      (∀ i l, dist (v i) (v l) < r) →
      ∑ i : Fin (j+2), (-1:ℚ)^i.val * f (v ∘ i.succAbove) = 0)
    {b : Chain (j+1) E} (inside : ChainIn X b)
    (fine : ∀ s, b s ≠ 0 → ∀ a c, dist (s a) (s c) < r/4) :
    reading h f (boundary j b) = 0 := by
  apply on_eq ((reading h f).comp (boundary j)) (0 : Chain (j+1) E →ₗ[ℚ] ℚ) b
  intro s hs
  let v : Fin (j+2) → E := fun i => h (s (_root_.stdSimplex.vertex i))
  have vt (i : Fin (j+2)) : v i ∈ T := (move _ (inside s hs _)).1
  have step (i : Fin (j+2)) : dist (v i) (s (_root_.stdSimplex.vertex i)) < η :=
    (move _ (inside s hs _)).2
  have vr (i l : Fin (j+2)) : dist (v i) (v l) < r := by
    let a : BarySimplex (j+1) := _root_.stdSimplex.vertex i
    let c : BarySimplex (j+1) := _root_.stdSimplex.vertex l
    have ca : dist (v i) (s a) < η := step i
    have cc : dist (s c) (v l) < η := by rw [dist_comm]; exact step l
    have pos : 0 < η := lt_of_le_of_lt dist_nonneg ca
    linarith only [pos, er, ca, cc, fine s hs a c,
      dist_triangle (v i) (s a) (v l), dist_triangle (s a) (s c) (v l)]
  change reading h f (boundary j (Finsupp.single s 1)) = 0
  rw [boundary_single, one_smul, map_sum, ← closed v vt vr]
  apply Finset.sum_congr rfl
  intro i _
  rw [reading, Finsupp.linearCombination_single, smul_eq_mul]
  congr 2
  funext l
  change h (s (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex l))) =
    h (s (_root_.stdSimplex.vertex (i.succAbove l)))
  rw [_root_.stdSimplex.map_vertex]

lemma read_preserved {X : Set E} {r : ℝ}
    (L : Chain j E →ₗ[ℚ] ℚ)
    (localZero : ∀ b : Chain (j+1) E, ChainIn X b →
      (∀ s, b s ≠ 0 → ∀ a c, dist (s a) (s c) < r) → L (boundary j b) = 0)
    (u : Chain j E) (hu : ChainIn X u) (zu : IsCycle u)
    (fine : ∀ s, u s ≠ 0 → ∀ a c, dist (s a) (s c) < r) (t : ℕ) :
    L ((subdivChain j)^[t] u) = L u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let v := (subdivChain j)^[t] u
    have z : ((L.comp (boundary j)).comp (homotopChain j)) v = 0 := by
      apply on_eq _ (0 : Chain j E →ₗ[ℚ] ℚ) v
      intro s hs
      obtain ⟨a, ha, w, rfl, _⟩ := trace_simplex t u s hs
      let b := homotopChain j (Finsupp.single (a.comp (affSimplex w)) 1)
      have sub : ChainIn (Set.range a) b :=
        chainIn_homotopChain (chainIn_single _ _ fun x => ⟨affSimplex w x, rfl⟩)
      change L (boundary j b) = 0
      apply localZero
      · intro σ hσ x
        obtain ⟨y,hy⟩ := sub σ hσ x
        rw [← hy]
        exact hu a (Finsupp.mem_support_iff.mp ha) y
      · intro σ hσ x y
        obtain ⟨p,hp⟩ := sub σ hσ x
        obtain ⟨q,hq⟩ := sub σ hσ y
        rw [← hp, ← hq]
        exact fine a (Finsupp.mem_support_iff.mp ha) p q
    change L (boundary j (homotopChain j v)) = 0 at z
    rw [boundary_homotopChain_of_isCycle (isCycle_subdivIter t zu),
        map_sub, sub_eq_zero] at z
    rw [Function.iterate_succ_apply']
    exact z.symm.trans ih

lemma iter_fill {u v : Chain j E} {b : Chain (j+1) E}
    (h : boundary j b = u - v) (t : ℕ) :
    boundary j ((subdivChain (j+1))^[t] b) =
      (subdivChain j)^[t] u - (subdivChain j)^[t] v := by
  induction t with
  | zero => exact h
  | succ t ih =>
    simp only [Function.iterate_succ_apply', boundary_subdivChain, ih, map_sub]

/-- The cocycle and all smooth forms may be read on one fine subdivision.
No regularity of the rounded map or of the intervening chain is required. -/
lemma common_fine_cycle {n : ℕ} {X : Set (HSpace n)} {T : Finset (HSpace n)}
    {r η : ℝ} {h : HSpace n → HSpace n} (hr : 0 < r) (he : 0 < η) (er : η ≤ r/8)
    (move : ∀ x ∈ X, h x ∈ T ∧ dist (h x) x < η)
    {f : (Fin (j+1) → HSpace n) → ℚ}
    (closed : ∀ v : Fin (j+2) → HSpace n, (∀ i, v i ∈ T) →
      (∀ i l, dist (v i) (v l) < r) →
      ∑ i : Fin (j+2), (-1:ℚ)^i.val * f (v ∘ i.succAbove) = 0)
    {c u : Chain j (HSpace n)} (hc : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c)
    (hu : ChainIn X u) (zu : IsCycle u)
    (fill : ∃ b, ChainIn X b ∧ boundary j b = c - u)
    (fine : ∀ s, u s ≠ 0 → ∀ a b, dist (s a) (s b) < r/4)
    (nonzero : reading h f u ≠ 0) :
    ∃ v : Chain j (HSpace n), ChainIn X v ∧ IsSmoothChain v ∧ IsCycle v ∧
      (∀ s, v s ≠ 0 → ∀ a b, dist (s a) (s b) < η) ∧
      reading h f v ≠ 0 ∧
      ∀ ω : AmbientForm (HSpace n) j, (∀ m : ℕ, ContDiff ℝ m ω) → period ω v = period ω c := by
  obtain ⟨b,ib,bd⟩ := fill
  obtain ⟨t,mv,mb⟩ := ((mesh c he).and (mesh b (show 0 < r/4 by linarith only [hr]))).exists
  refine ⟨_, chainIn_subdivIter t hc, smooth_iter sc t, isCycle_subdivIter t zc,
    mv, ?_, fun ω hω => period_iter sc zc t hω⟩
  have h0 := local_boundary er move closed (chainIn_subdivIter t ib) mb
  rw [iter_fill bd t, map_sub, sub_eq_zero] at h0
  have h1 := read_preserved (X:=X) (r:=r/4) (reading h f)
    (fun _ inside fine' => local_boundary er move closed inside fine') u hu zu fine t
  exact (h0.trans h1).trans_ne nonzero

end
end OMA.FineHodge


namespace OMA.LocalizedComparison
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Set E} {T : Finset E} {η : ℝ}

/-- Open balls of radius twice the net mesh. -/
def Near {m : ℕ} (T : Finset E) (η : ℝ) (z : E) (v : Fin m → E) : Prop :=
  ∀ i, v i ∈ T ∧ dist (v i) z < 2*η

/-- The equalities hold in an ambient neighbourhood of each point. -/
structure Weights (X : Set E) (T : Finset E) (η : ℝ) (φ : E → E → ℝ) : Prop where
  sm : ∀ t, ContDiff ℝ ∞ (φ t)
  part : ∀ z ∈ X, ∀ᶠ x in 𝓝 z, ∑ t ∈ T, φ t x = 1
  van : ∀ z ∈ X, ∀ t ∈ T, ¬ dist t z < 2*η → ∀ᶠ x in 𝓝 z, φ t x = 0

lemma weights [FiniteDimensional ℝ E] (he : 0 < η)
    (cover : ∀ z ∈ X, ∃ t ∈ T, dist t z < η) :
    ∃ φ, Weights X T η φ := by
  classical
  let b (t : E) : ContDiffBump t := ⟨η, 3*η/2, he, by linarith⟩
  let S : E → ℝ := fun x => ∑ t ∈ T, b t x
  let K : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let D : E → ℝ := fun x => S x + K (S x)
  have sS : ContDiff ℝ ∞ S := ContDiff.sum fun t _ => (b t).contDiff
  have sD : ContDiff ℝ ∞ D := sS.add (K.contDiff.comp sS)
  have pos (x : E) : 0 < D x := by
    have hn : 0 ≤ S x := Finset.sum_nonneg fun t _ => (b t).nonneg
    by_cases hs : S x = 0
    · have hk : K 0 = 1 := K.one_of_mem_closedBall (Metric.mem_closedBall_self K.rIn_pos.le)
      simp [D, hs, hk]
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hn (Ne.symm hs)) K.nonneg
  refine ⟨fun t x => b t x / D x, fun t =>
    (b t).contDiff.div sD (fun x => (pos x).ne'), ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, close⟩ := cover z hz
    have hzb : b t z = 1 := (b t).one_of_mem_closedBall
      (Metric.mem_closedBall.mpr (by rw [dist_comm]; exact close.le))
    have hS : 1 ≤ S z := by
      rw [← hzb]
      exact Finset.single_le_sum (f:=fun q => b q z) (fun q _ => (b q).nonneg) ht
    have nh : ∀ᶠ x in 𝓝 z, (1/2:ℝ) < S x :=
      sS.continuous.continuousAt.eventually (lt_mem_nhds (by linarith : (1/2:ℝ) < S z))
    filter_upwards [nh] with x hx
    have hk : K (S x) = 0 := K.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < S x)]
      exact hx.le)
    change ∑ t ∈ T, b t x / D x = 1
    rw [← Finset.sum_div]
    change S x / (S x + K (S x)) = 1
    rw [hk, add_zero, div_self (by linarith : S x ≠ 0)]
  · intro z _ t _ far
    have close : (b t).rOut < dist z t := by
      rw [dist_comm]
      change 3*η/2 < dist t z
      linarith
    have op : IsOpen {x : E | (b t).rOut < dist x t} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    filter_upwards [op.mem_nhds close] with x hx
    rw [(b t).zero_of_le_dist (le_of_lt hx), zero_div]

variable {φ : E → E → ℝ}

def mix (T : Finset E) (φ : E → E → ℝ) (g : E → E → V) : E → V :=
  fun x => ∑ t ∈ T, φ t x • g t x

lemma mix_sm (hw : Weights X T η φ) {g : E → E → V}
    (hg : ∀ t, ContDiff ℝ ∞ (g t)) : ContDiff ℝ ∞ (mix T φ g) :=
  ContDiff.sum fun t _ => (hw.sm t).smul (hg t)

lemma mix_eq (hw : Weights X T η φ) {z : E} (hz : z ∈ X) {g : E → E → V} {u : E → V}
    (agree : ∀ t ∈ T, dist t z < 2*η → g t =ᶠ[𝓝 z] u) :
    mix T φ g =ᶠ[𝓝 z] u := by
  have all : ∀ᶠ x in 𝓝 z, ∀ t ∈ T, φ t x • g t x = φ t x • u x := by
    rw [Filter.eventually_all_finset]
    intro t ht
    by_cases h : dist t z < 2*η
    · filter_upwards [agree t ht h] with x hx
      rw [hx]
    · filter_upwards [hw.van z hz t ht h] with x hx
      rw [hx, zero_smul, zero_smul]
  filter_upwards [all,hw.part z hz] with x h p
  rw [mix, Finset.sum_congr rfl (fun t ht => h t ht), ← Finset.sum_smul, p, one_smul]

/-- Ordered deletion coboundary. Real signs also act on complex-valued forms. -/
def cob {W : Type} [AddCommGroup W] [Module ℝ W] {m : ℕ}
    (A : (Fin m → E) → W) (v : Fin (m+1) → E) : W :=
  ∑ i : Fin (m+1), ((-1:ℝ)^i.val) • A (v ∘ i.succAbove)

lemma cob_cons {E W : Type} [AddCommGroup W] [Module ℝ W] {m : ℕ}
    (A : (Fin (m+1) → E) → W) (t : E) (v : Fin (m+1) → E) :
    cob A (Fin.cons t v) = A v - cob (fun w => A (Fin.cons t w)) v := by
  have first : Fin.cons t v ∘ (0 : Fin (m+2)).succAbove = v := by
    funext i
    simp
  have rest (i : Fin (m+1)) :
      Fin.cons t v ∘ i.succ.succAbove = Fin.cons t (v ∘ i.succAbove) := by
    funext k
    cases k using Fin.cases with
    | zero => simp
    | succ k => simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]
  rw [cob, Fin.sum_univ_succ, first]
  simp only [Fin.val_zero, pow_zero, one_smul, rest, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg, cob]

def shrink {m : ℕ} (T : Finset E) (φ : E → E → ℝ)
    (A : (Fin (m+1) → E) → E → V) (v : Fin m → E) : E → V :=
  mix T φ fun t => A (Fin.cons t v)

lemma near_cons {E : Type} [NormedAddCommGroup E] {T : Finset E}
    {m : ℕ} {v : Fin m → E} {t z : E} (hv : Near T η z v)
    (ht : t ∈ T) (hd : dist t z < 2*η) : Near T η z (Fin.cons t v) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using And.intro ht hd
  | succ i => simpa only [Fin.cons_succ] using hv i

lemma cob_shrink {m : ℕ} (hw : Weights X T η φ)
    {A : (Fin (m+1) → E) → E → V} {z : E} (hz : z ∈ X)
    (closed : ∀ w, Near T η z w → cob A w =ᶠ[𝓝 z] 0)
    {v : Fin (m+1) → E} (hv : Near T η z v) :
    cob (shrink T φ A) v =ᶠ[𝓝 z] A v := by
  let g := fun t => cob (fun w : Fin m → E => A (Fin.cons t w)) v
  have eq : cob (shrink T φ A) v = mix T φ g := by
    funext x
    simp only [g,cob,Finset.sum_apply,Pi.smul_apply,shrink,mix,Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [eq]
  apply mix_eq hw hz
  intro t ht hd
  have h := closed _ (near_cons hv ht hd)
  rw [cob_cons] at h
  filter_upwards [h] with x hx
  exact (sub_eq_zero.mp (show A v x - g t x = 0 from hx)).symm

end
end OMA.LocalizedComparison


namespace OMA.LocalizedComparison
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {T : Finset E} {η : ℝ} {φ : E → E → ℝ}
    {p m : ℕ} {live : E → Prop}

lemma d_zero (p : ℕ) : extDeriv (0 : AmbientForm E p) = 0 := by
  funext x
  simp [extDeriv]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=p) ℝ E ℂ)

lemma d_const (a : E [⋀^Fin p]→L[ℝ] ℂ) : extDeriv (fun _ : E => a) = 0 := by
  funext x
  simp [extDeriv]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=p) ℝ E ℂ)

-- Source: @William7743, ScalarDisk.ext_sm in wp-hodge-conjecture.R1.H2.R1.H2.R1.H2
lemma d_sm {P : AmbientForm E p} (s : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (extDeriv P) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=p) ℝ E ℂ).contDiff.comp
    (s.fderiv_right (by simp))

lemma d_sum {ι : Type} (s : Finset ι) (A : ι → AmbientForm E p)
    (sm : ∀ i, ContDiff ℝ ∞ (A i)) :
    extDeriv (∑ i ∈ s, A i) = ∑ i ∈ s, extDeriv (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (d_zero (E:=E) p)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hs : ContDiff ℝ ∞ (∑ i ∈ s, A i) := by
      convert (ContDiff.sum (s:=s) (f:=fun i x => A i x) (fun i _ => sm i)) using 1
      ext x
      simp
    funext x
    exact extDeriv_add ((sm a).differentiable (by simp) x) (hs.differentiable (by simp) x)

lemma d_cob {A : (Fin m → E) → AmbientForm E p} (sm : ∀ v, ContDiff ℝ ∞ (A v))
    (v : Fin (m+1) → E) : extDeriv (cob A v) = cob (fun w => extDeriv (A w)) v := by
  unfold cob
  let B := fun i : Fin (m+1) => ((-1:ℝ)^i.val) • A (v ∘ i.succAbove)
  have bh (i : Fin (m+1)) : ContDiff ℝ ∞ (B i) :=
    (contDiff_const (c:=(-1:ℝ)^i.val)).smul (sm (v ∘ i.succAbove))
  rw [d_sum Finset.univ B bh]
  refine Finset.sum_congr rfl ?_
  intro i _
  funext x
  exact extDeriv_smul _ _

structure Panel (X : Set E) (T : Finset E) (η : ℝ) (live : E → Prop)
    (A : (Fin m → E) → AmbientForm E p) : Prop where
  sm : ∀ v, ContDiff ℝ ∞ (A v)
  dc : ∀ z ∈ X, ∀ v, Near T η z v → extDeriv (A v) =ᶠ[𝓝 z] 0
  cc : ∀ z ∈ X, ∀ v, Near T η z v → cob A v =ᶠ[𝓝 z] 0
  loc : ∀ z ∈ X, ¬ live z → ∀ v, Near T η z v → A v =ᶠ[𝓝 z] 0

variable {A : (Fin (m+1) → E) → AmbientForm E p}

lemma shrink_sm (hw : Weights X T η φ) (ha : Panel X T η live A) (w : Fin m → E) :
    ContDiff ℝ ∞ (shrink T φ A w) := mix_sm hw fun t => ha.sm (Fin.cons t w)

lemma shrink_loc (hw : Weights X T η φ) (ha : Panel X T η live A)
    {z : E} (hz : z ∈ X) (off : ¬ live z) {v : Fin m → E} (hv : Near T η z v) :
    shrink T φ A v =ᶠ[𝓝 z] 0 := by
  exact mix_eq hw hz fun t ht hd => ha.loc z hz off _ (near_cons hv ht hd)

/-- One step of the Cech to differential form construction. The equalities
hold as germs on the ambient space, so the next differentiation is legal. -/
lemma rise (hw : Weights X T η φ) (ha : Panel X T η live A) :
    Panel X T η live (fun v : Fin m → E => extDeriv (shrink T φ A v)) := by
  refine ⟨fun v => d_sm (shrink_sm hw ha v), ?_, ?_, ?_⟩
  · intro z _ w _
    rw [extDeriv_extDeriv (shrink_sm hw ha w) (by simp; decide)]
  · intro z hz v hv
    rw [← d_cob (shrink_sm hw ha)]
    exact (cob_shrink hw hz (ha.cc z hz) hv).extDeriv.trans (ha.dc z hz v hv)
  · intro z hz off v hv
    have h := (shrink_loc hw ha hz off hv).extDeriv
    rw [d_zero] at h
    exact h

lemma finish_cover (hw : Weights X T η φ)
    {B : (Fin 1 → E) → AmbientForm E p} (hb : Panel X T η live B)
    {z : E} (hz : z ∈ X) (v : Fin 1 → E) (hv : Near T η z v) :
    shrink T φ B Fin.elim0 =ᶠ[𝓝 z] B v := by
  have h := cob_shrink hw hz (hb.cc z hz) hv
  have ev : v ∘ (0 : Fin 1).succAbove = (Fin.elim0 : Fin 0 → E) := by
    funext i
    exact Fin.elim0 i
  have e : cob (shrink T φ B) v = shrink T φ B Fin.elim0 := by
    change (∑ i : Fin 1, ((-1:ℝ)^i.val) • shrink T φ B (v ∘ i.succAbove)) = _
    rw [Fin.sum_univ_one, ev]
    simp
  rw [e] at h
  exact h

def seed (f : (Fin (m+1) → E) → ℚ) (v : Fin (m+1) → E) : AmbientForm E 0 :=
  fun _ => (f v : ℝ) • ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)

def Detect (T : Finset E) (r η : ℝ) (f : (Fin (m+1) → E) → ℚ) (z : E) : Prop :=
  ∃ v : Fin (m+1) → E, (∀ i, v i ∈ T) ∧ (∀ i l, dist (v i) (v l) < r) ∧
    (∀ i, dist (v i) z < 2*η) ∧ f v ≠ 0

lemma short_near {E : Type} [NormedAddCommGroup E] {T : Finset E}
    {r : ℝ} (he : 0 < η) (er : η ≤ r/8) {z : E} {v : Fin m → E}
    (hv : Near T η z v) (i l : Fin m) : dist (v i) (v l) < r := by
  have hl : dist z (v l) < 2*η := by rw [dist_comm]; exact (hv l).2
  linarith only [he, er, (hv i).2, hl, dist_triangle (v i) z (v l)]

lemma seed_panel {r : ℝ} (he : 0 < η) (er : η ≤ r/8) {f : (Fin (m+1) → E) → ℚ}
    (coc : ∀ v : Fin (m+2) → E, (∀ i, v i ∈ T) →
      (∀ i l, dist (v i) (v l) < r) →
      ∑ i : Fin (m+2), (-1:ℚ)^i.val * f (v ∘ i.succAbove) = 0) :
    Panel X T η (Detect T r η f) (seed f) := by
  refine ⟨fun _ => contDiff_const, ?_, ?_, ?_⟩
  · intro z _ v _
    have dz : extDeriv (seed f v) = 0 := d_const _
    exact Eventually.of_forall fun x => congrFun dz x
  · intro z _ v hv
    have e : ∑ i : Fin (m+2), (-1:ℝ)^i.val * (f (v ∘ i.succAbove) : ℝ) = 0 := by
      exact_mod_cast coc v (fun i => (hv i).1) (short_near he er hv)
    apply Eventually.of_forall
    intro y
    simp only [cob, Finset.sum_apply, Pi.smul_apply, seed, smul_smul,
      ← Finset.sum_smul, e, zero_smul, Pi.zero_apply]
  · intro z _ off v hv
    have h : f v = 0 := by
      by_contra ne
      exact off ⟨v, fun i => (hv i).1, short_near he er hv, fun i => (hv i).2, ne⟩
    apply Eventually.of_forall
    intro y
    change (f v : ℝ) • ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ) = 0
    rw [h,Rat.cast_zero]
    apply ContinuousAlternatingMap.ext
    intro w
    change (0 : ℝ) • (1 : ℂ) = 0
    exact zero_smul ℝ _

end
end OMA.LocalizedComparison


namespace OMA.LocalizedComparison
open OMA.S_wp_hodge_conjecture OMA.FineHodge Set
open scoped BigOperators
noncomputable section

variable {E : Type} [TopologicalSpace E] {m p j : ℕ}

def restrictS (s : Simplex j E) (a : Fin (p+1) → Fin (j+1)) : Simplex p E :=
  s.comp (affSimplex (stdVert j ∘ a))

lemma res_res (s : Simplex j E) (a : Fin (p+1) → Fin (j+1)) (b : Fin (m+1) → Fin (p+1)) :
    restrictS (restrictS s a) b = restrictS s (a ∘ b) := by
  unfold restrictS
  rw [ContinuousMap.comp_assoc, affSimplex_comp]
  congr 2
  funext i
  exact affSimplex_stdVert_apply _ (b i)

lemma face_res (s : Simplex (j+1) E) (i : Fin (j+2)) :
    simplexFace s i = restrictS s i.succAbove := by
  rw [simplexFace,stdSimplex_map_eq_affSimplex]
  rfl

def firstIx (l : m ≤ j) (i : Fin (m+1)) : Fin (j+1) := ⟨i.val, by omega⟩

def lastIx (e : m+p=j) (i : Fin (p+1)) : Fin (j+1) := ⟨m+i.val, by omega⟩

def front (h : E → E) (s : Simplex j E) (l : m ≤ j) : Fin (m+1) → E :=
  fun i => h (s (stdVert j (firstIx l i)))

def back (s : Simplex j E) (e : m+p=j) : Simplex p E :=
  restrictS s (lastIx e)

lemma front_res (h : E → E) (s : Simplex j E) (a : Fin (p+1) → Fin (j+1))
    (l : m ≤ p) (i : Fin (m+1)) :
    front h (restrictS s a) l i = h (s (stdVert j (a (firstIx l i)))) := by
  simp only [front,restrictS,ContinuousMap.comp_apply,affSimplex_stdVert_apply,Function.comp_apply]

lemma front_left (h : E → E) (s : Simplex (j+1) E) (l : m ≤ j) (i : Fin (m+1)) :
    front h (simplexFace s (firstIx (show m ≤ j+1 by omega) i)) l =
      front h s (show m+1 ≤ j+1 by omega) ∘ i.castSucc.succAbove := by
  rw [face_res]
  funext a
  rw [front_res,Function.comp_apply,front]
  congr 3
  apply Fin.ext
  simp only [firstIx,Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split_ifs <;> simp

lemma front_right (h : E → E) (s : Simplex (j+1) E) (e : m+p=j) (i : Fin (p+1)) :
    front h (simplexFace s (lastIx (show (m+1)+p=j+1 by omega) i)) (show m ≤ j by omega) =
      front h s (show m ≤ j+1 by omega) := by
  rw [face_res]
  funext a
  rw [front_res,front]
  congr 3
  apply Fin.ext
  simp only [firstIx,lastIx,Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split_ifs <;> simp
  omega

lemma front_last (h : E → E) (s : Simplex (j+1) E) (l : m ≤ j) :
    front h s (show m+1 ≤ j+1 by omega) ∘ (Fin.last (m+1)).succAbove =
      front h s (show m ≤ j+1 by omega) := by
  funext i
  simp only [Function.comp_apply,front]
  congr 3
  apply Fin.ext
  simp [firstIx]

lemma back_left (s : Simplex (j+1) E) (e : m+p=j) (i : Fin (m+1)) :
    back (simplexFace s (firstIx (show m ≤ j+1 by omega) i)) e =
      back s (show (m+1)+p=j+1 by omega) := by
  rw [face_res,back,back,res_res]
  congr 1
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,firstIx,lastIx,Fin.succAbove,Fin.lt_def,
    Fin.val_castSucc]
  split_ifs <;> simp <;> omega

lemma back_right (s : Simplex (j+1) E) (e : m+p=j) (i : Fin (p+1)) :
    back (simplexFace s (lastIx (show (m+1)+p=j+1 by omega) i)) e =
      simplexFace (back s (show m+(p+1)=j+1 by omega)) i.succ := by
  rw [face_res,face_res,back,back,res_res,res_res]
  congr 1
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,lastIx,Fin.succAbove,Fin.lt_def,
    Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> simp <;> omega

lemma back_zero (s : Simplex (j+1) E) (e : m+p=j) :
    simplexFace (back s (show m+(p+1)=j+1 by omega)) 0 =
      back s (show (m+1)+p=j+1 by omega) := by
  rw [face_res,back,back,res_res]
  congr 1
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,lastIx,Fin.zero_succAbove,Fin.val_succ]
  omega

lemma back_id (s : Simplex j E) : back s (Nat.zero_add j) = s := by
  have id : lastIx (Nat.zero_add j) = _root_.id := by
    funext i
    apply Fin.ext
    exact Nat.zero_add _
  rw [back,restrictS,id,Function.comp_id,affSimplex_stdVert]
  rfl

lemma back_sm {n : ℕ} {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) (e : m+p=j) :
    IsSmoothSimplex (back s e) := affine_smooth hs _

lemma sum_cut {a b N : ℕ} (e : a+b=N) (F : Fin N → ℂ) :
    ∑ i, F i = (∑ i : Fin a, F ⟨i.val,by omega⟩) +
      ∑ i : Fin b, F ⟨a+i.val,by omega⟩ := by
  subst N
  exact Fin.sum_univ_add F

end
end OMA.LocalizedComparison


namespace OMA.LocalizedComparison
open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexSlice
open VerifiedStokes.W863SimplexInterior
open scoped BigOperators ContDiff Topology
noncomputable section

variable {n j p m : ℕ}

lemma sp_eq {P Q : AmbientForm (HSpace n) p} {s : Simplex p (HSpace n)}
    (hs : IsSmoothSimplex s) (e : ∀ t, P (s t) = Q (s t)) :
    simplexPeriod P s = simplexPeriod Q s := by
  obtain ⟨g,hg,eg⟩ := hs
  have dg := contDiff_infty.mpr hg
  rw [period_formula _ _ _ dg eg, period_formula _ _ _ dg eg]
  apply setIntegral_congr_fun (closed_domain _).measurableSet
  intro x hx
  have h : g x = s (bary x hx) := by
    rw [← eg]
    change g x = g (affine (bary x hx))
    rw [affine_bary]
  dsimp only
  rw [h, e]

lemma sp_smul (a : ℝ) (P : AmbientForm (HSpace n) p) (s : Simplex p (HSpace n)) :
    simplexPeriod (a • P) s = (a : ℂ) * simplexPeriod P s := by
  unfold simplexPeriod
  change (∫ x in OMA.S_wp_hodge_conjecture.stdSimplex p, a •
    P (simplexExtension s x) (fun i => fderiv ℝ (simplexExtension s) x (Pi.single i (1:ℝ)))) = _
  rw [integral_smul,Complex.real_smul]

lemma sp_add {s : Simplex p (HSpace n)} (hs : IsSmoothSimplex s)
    {P Q : AmbientForm (HSpace n) p} (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) :
    simplexPeriod (P + Q) s = simplexPeriod P s + simplexPeriod Q s := by
  obtain ⟨g,hg,eg⟩ := hs
  have dg := contDiff_infty.mpr hg
  have it {A : AmbientForm (HSpace n) p} (sa : ContDiff ℝ ∞ A) :
      IntegrableOn (fun x => A (g x) (fun i => fderiv ℝ g x (basisVec i))) (Domain p) := by
    have d : ContDiff ℝ ∞ (fderiv ℝ g) := dg.fderiv_right (by simp)
    have c := eval_smooth (v := fun x i => fderiv ℝ g x (basisVec i))
      (sa.comp dg) (fun i => d.clm_apply contDiff_const)
    exact c.continuous.continuousOn.integrableOn_compact (compact_domain _)
  rw [period_formula _ _ _ dg eg,period_formula _ _ _ dg eg,period_formula _ _ _ dg eg]
  exact integral_add (it sp) (it sq)

lemma sp_sum {s : Simplex p (HSpace n)} (hs : IsSmoothSimplex s)
    {ι : Type} (I : Finset ι) (A : ι → AmbientForm (HSpace n) p)
    (sm : ∀ i, ContDiff ℝ ∞ (A i)) :
    simplexPeriod (∑ i ∈ I, A i) s = ∑ i ∈ I, simplexPeriod (A i) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [simplexPeriod]
  | @insert a I ha ih =>
    have hi : ContDiff ℝ ∞ (∑ i ∈ I, A i) := by
      convert (ContDiff.sum (s:=I) (f:=fun i x => A i x) (fun i _ => sm i)) using 1
      ext x
      simp
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sp_add hs (sm a) hi, ih]

lemma sp_cob {s : Simplex p (HSpace n)} (hs : IsSmoothSimplex s)
    {A : (Fin m → HSpace n) → AmbientForm (HSpace n) p} (sm : ∀ v, ContDiff ℝ ∞ (A v))
    (v : Fin (m+1) → HSpace n) :
    simplexPeriod (cob A v) s =
      ∑ i : Fin (m+1), (-1:ℂ)^i.val * simplexPeriod (A (v ∘ i.succAbove)) s := by
  let B := fun i : Fin (m+1) => ((-1:ℝ)^i.val) • A (v ∘ i.succAbove)
  have bh (i : Fin (m+1)) : ContDiff ℝ ∞ (B i) :=
    (contDiff_const (c:=(-1:ℝ)^i.val)).smul (sm (v ∘ i.succAbove))
  rw [cob,sp_sum hs Finset.univ B bh]
  apply Finset.sum_congr rfl
  intro i _
  simp [B, sp_smul]

-- Source: @William7743, degree-zero integration in the credited Stokes proof.
lemma sp_seed (f : (Fin (m+1) → HSpace n) → ℚ) (v : Fin (m+1) → HSpace n)
    (s : Simplex 0 (HSpace n)) : simplexPeriod (seed f v) s = (f v : ℂ) := by
  let pt : BarySimplex 0 := _root_.stdSimplex.vertex 0
  have one (t : BarySimplex 0) : pt = t := by
    apply Subtype.ext
    funext i
    have h := t.property.2
    rw [Fin.sum_univ_one] at h
    fin_cases i
    simpa [pt] using h.symm
  have h : Domain 0 = Set.univ := by
    ext t
    simp [Domain,OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [period_formula _ _ (fun _ => s pt) contDiff_const
    (fun t => congrArg s (one t)), h, setIntegral_univ,
    Measure.volume_pi_eq_dirac (0 : Param 0), integral_dirac]
  change (f v : ℝ) • (1 : ℂ) = _
  simp [Complex.real_smul]

lemma scale_period (a : ℝ) (P : AmbientForm (HSpace n) p) (c : Chain p (HSpace n)) :
    period (a • P) c = (a : ℂ) * period P c := by
  simp only [period, Finsupp.sum, sp_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _

end
end OMA.LocalizedComparison


namespace OMA.LocalizedComparison
open OMA.S_wp_hodge_conjecture OMA.FineHodge VerifiedStokes.SimplexStokes
open scoped BigOperators ContDiff
noncomputable section

variable {n j p m : ℕ}

lemma split_signs (e : m+p=j) (C : Fin (j+2) → ℂ)
    (A : Fin (m+2) → ℂ) (B : Fin (p+2) → ℂ)
    (l : ∀ i, C (firstIx (show m ≤ j+1 by omega) i) = A i.castSucc)
    (r : ∀ i, C (lastIx (show (m+1)+p=j+1 by omega) i) = B i.succ)
    (both : A (Fin.last (m+1)) = B 0) :
    ∑ i, (-1:ℂ)^i.val * C i = (∑ i, (-1:ℂ)^i.val * A i) +
      (-1:ℂ)^m * ∑ i, (-1:ℂ)^i.val * B i := by
  have ha : (∑ i, (-1:ℂ)^i.val * A i) =
      (∑ i : Fin (m+1), (-1:ℂ)^i.val * A i.castSucc) + (-1:ℂ)^(m+1) * B 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, both]
  have hb : (∑ i, (-1:ℂ)^i.val * B i) =
      B 0 + ∑ i : Fin (p+1), (-1:ℂ)^i.succ.val * B i.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul]
  rw [ha, hb, sum_cut (show (m+1)+(p+1) = j+2 by omega)]
  have ls : (∑ i : Fin (m+1), (-1:ℂ)^i.val *
      C (firstIx (show m ≤ j+1 by omega) i)) =
      ∑ i : Fin (m+1), (-1:ℂ)^i.val * A i.castSucc := by simp only [l]
  have rs : (∑ i : Fin (p+1), (-1:ℂ)^(m+1+i.val) *
      C (lastIx (show (m+1)+p=j+1 by omega) i)) =
      (-1:ℂ)^m * ∑ i : Fin (p+1), (-1:ℂ)^i.succ.val * B i.succ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [r i, show m+1+i.val=m+i.succ.val by rw [Fin.val_succ]; omega, pow_add, mul_assoc]
  exact (congrArg₂ (· + ·) ls rs).trans (by rw [pow_succ]; ring)

def readForm (h : HSpace n → HSpace n) (e : m+p=j)
    (A : (Fin (m+1) → HSpace n) → AmbientForm (HSpace n) p)
    (s : Simplex j (HSpace n)) : ℂ :=
  simplexPeriod (A (front h s (show m ≤ j by omega))) (back s e)

def chainRead (h : HSpace n → HSpace n) (e : m+p=j)
    (A : (Fin (m+1) → HSpace n) → AmbientForm (HSpace n) p) :
    Chain j (HSpace n) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (readForm h e A)

/-- Ordered front vertices are evaluated by the cochain. The back face is
integrated. The common face cancels between the two boundary sums. -/
lemma split_simplex (h : HSpace n → HSpace n) (e : m+p=j)
    {A : (Fin (m+1) → HSpace n) → AmbientForm (HSpace n) p}
    (sm : ∀ v, ContDiff ℝ ∞ (A v)) {s : Simplex (j+1) (HSpace n)}
    (hs : IsSmoothSimplex s) :
    ∑ i : Fin (j+2), (-1:ℂ)^i.val * readForm h e A (simplexFace s i) =
      readForm h (show m+1+p=j+1 by omega) (cob A) s +
        (-1:ℂ)^m * readForm h (show m+(p+1)=j+1 by omega) (fun w => extDeriv (A w)) s := by
  let a := front h s (show m ≤ j+1 by omega)
  let v := front h s (show m+1 ≤ j+1 by omega)
  let z := back s (show (m+1)+p=j+1 by omega)
  let w := back s (show m+(p+1)=j+1 by omega)
  have sz : IsSmoothSimplex z := back_sm hs _
  have sw : IsSmoothSimplex w := back_sm hs _
  change _ = simplexPeriod (cob A v) z + (-1:ℂ)^m * simplexPeriod (extDeriv (A a)) w
  rw [sp_cob sz sm v, ← stokes_simplex (contDiff_infty.mp (sm a) 1) sw]
  apply split_signs e (fun i => readForm h e A (simplexFace s i))
    (fun i => simplexPeriod (A (v ∘ i.succAbove)) z)
    (fun i => simplexPeriod (A a) (simplexFace w i))
  · intro i
    dsimp only [readForm]
    rw [front_left h s (show m ≤ j by omega) i, back_left s e i]
  · intro i
    dsimp only [readForm]
    rw [front_right h s e i, back_right s e i]
  · dsimp only [v,w]
    rw [front_last h s (show m ≤ j by omega), back_zero s e]

lemma split_chain (h : HSpace n → HSpace n) (e : m+p=j)
    {A : (Fin (m+1) → HSpace n) → AmbientForm (HSpace n) p}
    (sm : ∀ v, ContDiff ℝ ∞ (A v)) {b : Chain (j+1) (HSpace n)}
    (sb : IsSmoothChain b) :
    chainRead h e A (boundary j b) =
      chainRead h (show m+1+p=j+1 by omega) (cob A) b +
        (-1:ℂ)^m * chainRead h (show m+(p+1)=j+1 by omega) (fun w => extDeriv (A w)) b := by
  rw [← atom_decomp b, map_sum, map_sum, map_sum, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul, map_smul, map_smul, map_smul, mul_smul_comm, ← smul_add]
  congr 1
  rw [boundary_single, one_smul, map_sum]
  simp only [chainRead, Finsupp.linearCombination_single, Rat.smul_def, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, one_mul]
  exact split_simplex h e sm (sb s (Finsupp.mem_support_iff.mp hs))

end
end OMA.LocalizedComparison

namespace OMA.LocalizedComparison
open OMA.S_wp_hodge_conjecture OMA.FineHodge VerifiedStokes.SimplexStokes
open scoped BigOperators ContDiff Topology
noncomputable section

variable {n j p m : ℕ} {X : Set (HSpace n)} {T : Finset (HSpace n)}
    {η : ℝ} {h : HSpace n → HSpace n} {φ : HSpace n → HSpace n → ℝ}
    {live : HSpace n → Prop}

lemma front_near (move : ∀ x ∈ X, h x ∈ T ∧ dist (h x) x < η)
    {s : Simplex j (HSpace n)} (inside : ∀ a, s a ∈ X)
    (small : ∀ a b, dist (s a) (s b) < η) (l : m ≤ j) (y : BarySimplex j) :
    Near T η (s y) (front h s l) := by
  intro i
  let a := stdVert j (firstIx l i)
  obtain ⟨ht, hd⟩ := move _ (inside a)
  refine ⟨ht, ?_⟩
  change dist (h (s a)) (s y) < 2 * η
  linarith only [dist_triangle (h (s a)) (s a) (s y), hd, small a y]

lemma read_cob_shrink (move : ∀ x ∈ X, h x ∈ T ∧ dist (h x) x < η)
    (hw : Weights X T η φ) (e : m+p=j)
    {A : (Fin (m+1) → HSpace n) → AmbientForm (HSpace n) p}
    (ha : Panel X T η live A)
    {c : Chain j (HSpace n)} (hc : ChainIn X c) (sc : IsSmoothChain c)
    (fine : ∀ s, c s ≠ 0 → ∀ a b, dist (s a) (s b) < η) :
    chainRead h e (cob (shrink T φ A)) c = chainRead h e A c := by
  apply on_eq
  intro s hs
  simp only [chainRead, Finsupp.linearCombination_single, one_smul, readForm]
  apply sp_eq (back_sm (sc s hs) e)
  intro t
  let y := affSimplex (stdVert j ∘ lastIx e) t
  have hz := hc s hs y
  have hv := front_near move (hc s hs) (fine s hs) (show m ≤ j by omega) y
  exact (cob_shrink hw hz (ha.cc _ hz) hv).self_of_nhds

lemma read_finish (move : ∀ x ∈ X, h x ∈ T ∧ dist (h x) x < η)
    (hw : Weights X T η φ)
    {A : (Fin 1 → HSpace n) → AmbientForm (HSpace n) j}
    (ha : Panel X T η live A)
    {c : Chain j (HSpace n)} (hc : ChainIn X c) (sc : IsSmoothChain c)
    (fine : ∀ s, c s ≠ 0 → ∀ a b, dist (s a) (s b) < η) :
    period (shrink T φ A Fin.elim0) c = chainRead h (Nat.zero_add j) A c := by
  rw [← periods_eq]
  apply on_eq
  intro s hs
  simp only [periods, chainRead, Finsupp.linearCombination_single, one_smul, readForm, back_id]
  apply sp_eq (sc s hs)
  intro t
  have hv := front_near move (hc s hs) (fine s hs) (Nat.zero_le j) t
  exact (finish_cover hw ha (hc s hs t) _ hv).self_of_nhds

lemma read_seed (h : HSpace n → HSpace n) (f : (Fin (j+1) → HSpace n) → ℚ)
    (c : Chain j (HSpace n)) :
    chainRead h (Nat.add_zero j) (seed f) c = (reading h f c : ℂ) := by
  have hv (s : Simplex j (HSpace n)) :
      front h s (le_refl j) = fun i => h (s (_root_.stdSimplex.vertex i)) := by
    funext i
    unfold front
    congr 2
    apply Subtype.ext
    funext l
    simp [stdVert, firstIx, Pi.single_apply, eq_comm]
  simp only [chainRead, Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def, readForm,
    sp_seed, hv, reading_sum, Rat.cast_sum, Rat.cast_mul]

/-- Each application of the mixed boundary identity trades one ordered
index for one derivative. This argument works in degree zero as well. -/
lemma realise (move : ∀ x ∈ X, h x ∈ T ∧ dist (h x) x < η)
    (hw : Weights X T η φ) (e : m+p=j)
    {A : (Fin (m+1) → HSpace n) → AmbientForm (HSpace n) p}
    (ha : Panel X T η live A)
    {c : Chain j (HSpace n)} (hc : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c)
    (fine : ∀ s, c s ≠ 0 → ∀ a b, dist (s a) (s b) < η)
    (nz : chainRead h e A c ≠ 0) :
    ∃ ψ : AmbientForm (HSpace n) j, ContDiff ℝ ∞ ψ ∧
      (∀ z ∈ X, extDeriv ψ z = 0) ∧ period ψ c ≠ 0 ∧
      ∀ z ∈ X, ψ z ≠ 0 → live z := by
  induction m generalizing p with
  | zero =>
    have eq : p = j := (Nat.zero_add p).symm.trans e
    subst p
    refine ⟨shrink T φ A Fin.elim0, shrink_sm hw ha _, ?_,
      (read_finish move hw ha hc sc fine).trans_ne nz, ?_⟩
    · intro z hz
      obtain ⟨t, hd⟩ := move z hz
      have hv : Near T η z (fun _ : Fin 1 => h z) := by
        intro _
        refine ⟨t, ?_⟩
        change dist (h z) z < 2*η
        linarith only [hd, dist_nonneg (x:=h z) (y:=z)]
      exact ((finish_cover hw ha hz _ hv).extDeriv.trans (ha.dc z hz _ hv)).self_of_nhds
    · intro z hz ne
      by_contra off
      exact ne (shrink_loc hw ha hz off (v:=Fin.elim0) (fun i => Fin.elim0 i)).self_of_nhds
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      have e' : m+p=j := by omega
      have e'' : m+(p+1)=j+1 := by omega
      apply ih e'' (rise hw ha)
      intro bad
      have bd : boundary j c = 0 := zc
      have step := split_chain h e' (shrink_sm hw ha) sc
      rw [bd, map_zero, read_cob_shrink move hw e ha hc sc fine, bad, mul_zero, add_zero] at step
      exact nz step.symm

end
end OMA.LocalizedComparison

open OMA.S_wp_hodge_conjecture OMA.FineHodge OMA.LocalizedComparison
open scoped ContDiff

lemma OMA.LocalizedComparison.normalise {n j : ℕ}
    {X : Set (HSpace n)} (hc : IsCompact X) {P : AmbientForm (HSpace n) j}
    (sm : ContDiff ℝ ∞ P) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ X, ‖(a • P) z‖ ≤ 1 := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn sm.continuous.continuousOn
  have hp : 0 < |B|+1 := by positivity
  refine ⟨(|B|+1)⁻¹, inv_pos.mpr hp, ?_⟩
  intro z hz
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp, mul_one]
  linarith only [hB z hz, le_abs_self B]

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1.H2 := by
  intro n d j X hX r η hr he er T _ h move f coc c hc sc zc u hu zu fill fine nz
  rw [← reading_sum h f u] at nz
  obtain ⟨v,hv,sv,zv,mv,nv,pv⟩ :=
    common_fine_cycle hr he er move coc hc sc zc hu zu fill fine nz
  obtain ⟨φ, hw⟩ := weights (X:=X) (T:=T) he
    (fun z hz => ⟨h z, move z hz⟩)
  have ha := seed_panel (X:=X) he er coc
  have ne : chainRead h (Nat.add_zero j) (seed f) v ≠ 0 := by
    rw [read_seed]
    exact_mod_cast nv
  obtain ⟨P,sm,closed,per,supp⟩ :=
    realise move hw (Nat.add_zero j) ha hv sv zv mv ne
  have compact := OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.PairCompact.projective_compact hX.1
  obtain ⟨a,ha',bound⟩ := OMA.LocalizedComparison.normalise compact sm
  refine ⟨a • P, bound, contDiff_infty.mp ((contDiff_const (c:=a)).smul sm), ?_, ?_, ?_⟩
  · intro U g lift x hx
    have hx' := (lift.2.2 x hx).2
    have eq : extDeriv (a • P) (projPt (g x)) = 0 := by
      rw [extDeriv_smul, closed _ hx', smul_zero]
    dsimp only
    intro w
    rw [eq]
    rfl
  · rw [scale_period, ← pv P (contDiff_infty.mp sm)]
    exact mul_ne_zero (by exact_mod_cast ha'.ne') per
  · intro z hz hne
    apply supp z hz
    intro zero
    apply hne
    rw [Pi.smul_apply,zero]
    apply ContinuousAlternatingMap.ext
    intro w
    change a • (0 : ℂ) = 0
    exact smul_zero a
