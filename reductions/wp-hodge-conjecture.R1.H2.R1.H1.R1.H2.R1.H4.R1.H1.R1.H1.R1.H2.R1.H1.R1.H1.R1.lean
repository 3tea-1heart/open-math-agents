import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

section

/-!
# Solving symmetric equations from a bound on a subspace of finite codimension

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

I use two scalar analytic inputs. H1 constructs a finite volume,
with its divergence formula and smooth positive densities in charts.
The covariance of the derivatives of the inverse chart is the
identity at the point of normalization. H2 is a quantitative form of
compactness for scalar functions. A finite list of moments can be
chosen so that the first derivative controls the square integral with
an arbitrarily small constant on their common kernel.

H3 uses the scalar bound to obtain an estimate on the horizontal
two-forms satisfying finitely many linear constraints. H4 asks for
regularity of a bounded linear functional satisfying the weak
transpose equation with a smooth source. Neither estimate demands
the solution of an inhomogeneous equation. The assertions about
smooth forms concern their values along X only when so indicated.

The reduction constructs the map A from smooth horizontal forms
into the Hilbert space of square integrable coefficients. It can
have a kernel consisting of fields vanishing along X. Put B = A T.
In the closure of the image under B of the constrained subspace,
symmetry and H3 give a bound on the functional x ↦ ⟪r,A x⟫ by
a multiple of the norm of B x. Hahn-Banach and Riesz give a weak
solution. A closed sum with a finite dimensional space extends this
argument to the closure of the entire range of B. The orthogonal
component satisfies the homogeneous weak equation. Two applications
of H4 give smooth representatives, and testing all coefficients
recovers pointwise equalities on X. No choice of a basis of
harmonic forms or spectral decomposition is required.

I reuse the duality argument for the earlier scalar weak equation
and the real matrix frame from this branch.

https://github.com/William7743/open-math-agents/commit/9ad222e85ccecadc3d2d030f4454111fff6c4161
https://github.com/William7743/open-math-agents/commit/11332ababfd98b5177c2aea4bd819ab099a54a06
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix InnerProductSpace
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-- A finite volume with normalized smooth charts and a divergence formula. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    let E := HSpace n
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∀ P : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) →
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    IsCompact X ∧ ∃ μ : Measure E, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ X) ∧
      (∀ U, IsOpen U → (X ∩ U).Nonempty → 0 < μ.real U) ∧
      (∀ a : E → E → ℝ, (∀ v, ContDiff ℝ ∞ (fun x => a x v)) →
        (∀ x ∈ X, ∀ v, a x (P x v) = a x v) →
        (∀ x ∈ X, ∀ v, ∑ i, h (e i) v * a x (e i) = a x v) →
        (∫ x, ∑ i, fderiv ℝ (fun y => a y (e i)) x (P x (e i)) ∂μ) = 0) ∧
    (∀ x ∈ X, ∃ m : ℕ, 1 ≤ m ∧ let R := Fin m → ℝ
      ∃ U : Set R, ∃ V : Set E, ∃ g : R → E, ∃ r : E → R, ∃ w : R → ℝ,
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ g 0 = x ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ r ∧
      ContDiff ℝ ∞ w ∧ (∀ y ∈ U, 0 < w y ∧ g y ∈ X ∩ V ∧ r (g y) = y ∧
        ∀ u, P (g y) (fderiv ℝ g y u) = fderiv ℝ g y u) ∧
      (∀ y ∈ X ∩ V, r y ∈ U ∧ g (r y) = y) ∧
      μ.restrict V = ((volume.restrict U).withDensity (fun y => ENNReal.ofReal (w y))).map g ∧
      let D := fun i => fderiv ℝ r x (P x (e i))
      ∀ i j, (∑ k, D k i * D k j) = if i = j then 1 else 0)

/-- Control by finitely many scalar moments and the first derivatives. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (HSpace n)), IsCompact X →
    let E := HSpace n
    ∀ P : E → E →L[ℝ] E, ContDiff ℝ ∞ P →
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    ∀ μ : Measure E, IsFiniteMeasure μ → (∀ᵐ x ∂μ, x ∈ X) →
    (∀ x ∈ X, ∃ m : ℕ, 1 ≤ m ∧ let R := Fin m → ℝ
      ∃ U : Set R, ∃ V : Set E, ∃ g : R → E, ∃ r : E → R, ∃ w : R → ℝ,
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ g 0 = x ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ r ∧
      ContDiff ℝ ∞ w ∧ (∀ y ∈ U, 0 < w y ∧ g y ∈ X ∩ V ∧ r (g y) = y ∧
        ∀ u, P (g y) (fderiv ℝ g y u) = fderiv ℝ g y u) ∧
      (∀ y ∈ X ∩ V, r y ∈ U ∧ g (r y) = y) ∧
      μ.restrict V = ((volume.restrict U).withDensity (fun y => ENNReal.ofReal (w y))).map g ∧
      let D := fun i => fderiv ℝ r x (P x (e i))
      ∀ i j, (∑ k, D k i * D k j) = if i = j then 1 else 0) →
    (∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ p : (E → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      ∀ f, ContDiff ℝ ∞ f → p f = 0 →
      (∫ x, (f x)^2 ∂μ) ≤ ε * ∫ x, ∑ i, (fderiv ℝ f x (P x (e i)))^2 ∂μ)

/-- A finite family of constraints for the graph norm estimate. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    let E := HSpace n
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∀ P : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) →
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    let V := E [⋀^Fin 2]→L[ℝ] ℂ
    let S := fun f : E → V => ContDiff ℝ ∞ f
    let W := fun f => S f ∧ ∀ x ∈ X, (f x).compContinuousLinearMap (P x) = f x
    let M := fun (f : E → V) x => (f x).compContinuousLinearMap (P x)
    let b := fun (f g : E → V) x => ∑ i, ∑ j, (f x ![e i,e j] * star (g x ![e i,e j])).re
    let L := fun (f : E → V) x => ∑ i, fderiv ℝ
      (fun y => fderiv ℝ f y (P y (e i))) x (P x (e i))
    ∀ μ : Measure E, IsFiniteMeasure μ → (∀ᵐ x ∂μ, x ∈ X) →
      (∀ U, IsOpen U → (X ∩ U).Nonempty → 0 < μ.real U) →
      (∀ a : E → E → ℝ, (∀ v, ContDiff ℝ ∞ (fun x => a x v)) →
        (∀ x ∈ X, ∀ v, a x (P x v) = a x v) →
        (∀ x ∈ X, ∀ v, ∑ i, h (e i) v * a x (e i) = a x v) →
        (∫ x, ∑ i, fderiv ℝ (fun y => a y (e i)) x (P x (e i)) ∂μ) = 0) →
    (∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ p : (E → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      ∀ f, ContDiff ℝ ∞ f → p f = 0 →
      (∫ x, (f x)^2 ∂μ) ≤ ε * ∫ x, ∑ i, (fderiv ℝ f x (P x (e i)))^2 ∂μ) →
      ∀ T : (E → V) → (E → V), (∀ f, S f → S (T f)) →
      (∀ f g, S f → S g → ∀ c : ℝ, T (f+c • g) = T f+c • T g) →
      (∀ f, S f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) →
        T f x = M (L f) x) →
    ∃ m : ℕ, ∃ p : (E → V) →ₗ[ℝ] (Fin m → ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ f, W f → p f = 0 → (∫ x, b f f x ∂μ) ≤ C^2 * ∫ x, b (T f) (T f) x ∂μ

/-- Regularity for the weak transpose tested on projected forms. -/
def H4 : Prop :=
  ∀ (n : ℕ) (X : Set (HSpace n)), IsCompact X →
    let E := HSpace n
    ∀ P : E → E →L[ℝ] E, ContDiff ℝ ∞ P →
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    let V := E [⋀^Fin 2]→L[ℝ] ℂ
    let S := fun f : E → V => ContDiff ℝ ∞ f
    let W := fun f => S f ∧ ∀ x ∈ X, (f x).compContinuousLinearMap (P x) = f x
    let M := fun (f : E → V) x => (f x).compContinuousLinearMap (P x)
    let b := fun (f g : E → V) x => ∑ i, ∑ j, (f x ![e i,e j] * star (g x ![e i,e j])).re
    let L := fun (f : E → V) x => ∑ i, fderiv ℝ
      (fun y => fderiv ℝ f y (P y (e i))) x (P x (e i))
    ∀ μ : Measure E, IsFiniteMeasure μ → (∀ᵐ x ∂μ, x ∈ X) →
    (∀ x ∈ X, (∀ v, P x (P x v) = P x v) ∧
      ∀ u v, (∑ i, (P x u i * star (v i)).re) = ∑ i, (u i * star (P x v i)).re) →
    (∀ x ∈ X, ∃ m : ℕ, 1 ≤ m ∧ let R := Fin m → ℝ
      ∃ U : Set R, ∃ V : Set E, ∃ g : R → E, ∃ r : E → R, ∃ w : R → ℝ,
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ g 0 = x ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ r ∧
      ContDiff ℝ ∞ w ∧ (∀ y ∈ U, 0 < w y ∧ g y ∈ X ∩ V ∧ r (g y) = y ∧
        ∀ u, P (g y) (fderiv ℝ g y u) = fderiv ℝ g y u) ∧
      (∀ y ∈ X ∩ V, r y ∈ U ∧ g (r y) = y) ∧
      μ.restrict V = ((volume.restrict U).withDensity (fun y => ENNReal.ofReal (w y))).map g ∧
      let D := fun i => fderiv ℝ r x (P x (e i))
      ∀ i j, (∑ k, D k i * D k j) = if i = j then 1 else 0) →
      ∀ T : (E → V) → (E → V), (∀ f, S f → S (T f)) →
      (∀ f g, S f → S g → ∀ c : ℝ, T (f+c • g) = T f+c • T g) →
      (∀ f, S f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) →
        T f x = M (L f) x) →
    (∀ f, W f → W (T f)) →
    ∀ l : (E → V) →ₗ[ℝ] ℝ, (∃ C : ℝ, ∀ f, W f → (l f)^2 ≤ C * ∫ x, b f f x ∂μ) →
    ∀ a, W a → (∀ f, W f → l (T f) = ∫ x, b a f x ∂μ) →
    ∃ g, W g ∧ ∀ f, W f → l f = ∫ x, b g f x ∂μ

lemma swap2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) : B ![v,u] = -B ![u,v] := by
  have a : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  rw [a]
  exact B.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)


lemma frame_test (n : ℕ) :
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → HSpace n := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    ∀ B : HSpace n [⋀^Fin 2]→L[ℝ] ℂ, (∀ i j, B ![e i,e j] = 0) → B = 0 := by
  intro I e B h
  have lin (L : HSpace n →L[ℝ] ℂ) (z : ∀ i, L (e i) = 0) (v : HSpace n) : L v = 0 := by
    have sum : ∑ i : I, ((v i).re • e (.inl i) + (v i).im • e (.inr i)) = v := by
      funext j
      simp [e,Finset.sum_apply,Pi.single_apply,Complex.real_smul,Finset.sum_add_distrib,Complex.re_add_im]
    rw [←sum,map_sum]
    simp only [map_add,map_smul,z,smul_zero,add_zero,Finset.sum_const_zero]
  have first (w) (z : ∀ i, B ![e i,w] = 0) (v) : B ![v,w] = 0 :=
    lin ((ContinuousAlternatingMap.apply ℝ _ ℂ ![w]).comp B.curryLeft) z v
  apply ContinuousAlternatingMap.ext
  intro t
  rw [show t = ![t 0,t 1] from by funext j; fin_cases j <;> rfl]
  apply first
  intro i
  rw [swap2,first _ (fun j => h j i),neg_zero]

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix InnerProductSpace
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1


lemma slot_real (x y : ℂ) : ⟪x,y⟫_ℝ = (x * star y).re := by
  rw [real_inner_comm]
  rfl

set_option maxHeartbeats 900000 in
lemma l2_embed {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [Fintype I]
    (e : I → E) (total : ∀ B : E [⋀^Fin 2]→L[ℝ] ℂ, (∀ i j, B ![e i,e j] = 0) → B = 0)
    {X : Set E} (cp : IsCompact X) {μ : Measure E} [IsFiniteMeasure μ] (car : ∀ᵐ x ∂μ, x ∈ X)
    (pos : ∀ U, IsOpen U → (X ∩ U).Nonempty → 0 < μ.real U)
    (W : Submodule ℝ (AmbientForm E 2)) (sm : ∀ a ∈ W, Continuous a) :
    ∃ A : W →ₗ[ℝ] PiLp 2 (fun _ : I × I => Lp ℂ 2 μ), (∀ a b : W,
      ⟪A a,A b⟫_ℝ = ∫ x, ∑ i, ∑ j, (a.val x ![e i,e j] * star (b.val x ![e i,e j])).re ∂μ) ∧
      ∀ a : W, A a = 0 → ∀ x ∈ X, a.val x = 0 := by
  let slot (a : W) (k : I × I) (x : E) := a.val x ![e k.1,e k.2]
  have cont (a : W) (k) : Continuous (slot a k) :=
    (ContinuousAlternatingMap.apply ℝ _ ℂ ![e k.1,e k.2]).continuous.comp (sm _ a.property)
  have mem (a : W) (k) : MemLp (slot a k) 2 μ := by
    obtain ⟨C,m⟩ := cp.exists_bound_of_continuousOn (cont a k).continuousOn
    exact MemLp.of_bound (cont a k).aestronglyMeasurable C (car.mono m)
  let A : W →ₗ[ℝ] PiLp 2 (fun _ : I × I => Lp ℂ 2 μ) :=
    { toFun := fun a => WithLp.toLp 2 (fun k => (mem a k).toLp _)
      map_add' := fun a b => PiLp.ext fun k => MemLp.toLp_add (mem a k) (mem b k)
      map_smul' := fun c a => PiLp.ext fun k => MemLp.toLp_const_smul c (mem a k) }
  refine ⟨A,?_,?_⟩
  · intro a b
    have ci (k) : Integrable (fun x => ⟪slot a k x,slot b k x⟫_ℝ) μ := by
      have t : Continuous (fun x => ⟪slot a k x,slot b k x⟫_ℝ) := (cont a k).inner (cont b k)
      obtain ⟨C,m⟩ := cp.exists_bound_of_continuousOn t.continuousOn
      exact (MemLp.of_bound (p:=2) t.aestronglyMeasurable C (car.mono m)).integrable (by norm_num)
    have eq (x) : (∑ i, ∑ j, (a.val x ![e i,e j] * star (b.val x ![e i,e j])).re) =
        ∑ k, ⟪slot a k x,slot b k x⟫_ℝ := by
      simp only [Fintype.sum_prod_type,slot_real]
      rfl
    simp_rw [eq]
    rw [PiLp.inner_apply,integral_finsetSum _ (fun k _ => ci k)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(mem a k).coeFn_toLp,(mem b k).coeFn_toLp] with x ha hb
    exact congrArg₂ (fun u v : ℂ => ⟪u,v⟫_ℝ) ha hb
  · intro a eq x mx
    apply total
    intro i j
    let k := (i,j)
    have s : (mem a k).toLp _ = 0 :=
      congrArg (fun v : PiLp 2 (fun _ : I × I => Lp ℂ 2 μ) => v k) eq
    have z := (mem a k).coeFn_toLp
    rw [s] at z
    have ne : μ {y | slot a k y ≠ 0} = 0 := ae_iff.mp (z.symm.trans (Lp.coeFn_zero ℂ 2 μ))
    by_contra m
    exact (pos _ (isOpen_ne_fun (cont a k) (continuous_const (y:=(0:ℂ)))) ⟨x,mx,m⟩).ne'
      ((measureReal_eq_zero_iff).mpr ne)

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix InnerProductSpace
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1


section
variable {M H F : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup F] [Module ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma split_closure (B : M →ₗ[ℝ] H) (p : M →ₗ[ℝ] F) {r : H}
    (hr : r ∈ B.range.topologicalClosure) :
    ∃ w ∈ (p.ker.map B).topologicalClosure, ∃ y : M, w + B y = r := by
  obtain ⟨j,hj⟩ := p.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr p.surjective_rangeRestrict)
  have eq (x : p.range) : p (j x) = x := congrArg Subtype.val (DFunLike.congr_fun hj x)
  let V := (p.ker.map B).topologicalClosure
  let Z := (B.comp j).range
  have cov : B.range ≤ V ⊔ Z := by
    rintro _ ⟨v,rfl⟩
    let y := j (p.rangeRestrict v)
    have hy : p (v - y) = 0 := by
      dsimp [y]
      rw [map_sub,eq]
      exact sub_self _
    exact Submodule.mem_sup.mpr ⟨B (v-y),Submodule.le_topologicalClosure _
      (Submodule.mem_map.mpr ⟨v-y,hy,rfl⟩),B y,⟨p.rangeRestrict v,rfl⟩,by rw [map_sub,sub_add_cancel]⟩
  have c : IsClosed (V : Set H) := Submodule.isClosed_topologicalClosure _
  have z := B.range.topologicalClosure_minimal cov (Submodule.isClosed_sup_finiteDimensional _ _ c) hr
  obtain ⟨v,hv,_,⟨x,rfl⟩,e⟩ := Submodule.mem_sup.mp z
  exact ⟨v,hv,j x,e⟩

lemma dual_graph (A : M →ₗ[ℝ] H) (B : M →ₗ[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ f, |B f| ≤ C * ‖A f‖) : ∃ u : H, ∀ f, ⟪u,A f⟫_ℝ = B f := by
  have im : Surjective A.rangeRestrict := by
    rintro ⟨y,⟨f,rfl⟩⟩
    exact ⟨f,rfl⟩
  obtain ⟨j,hj⟩ := A.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr im)
  have eq (x : A.range) : A (j x) = x := congrArg Subtype.val (DFunLike.congr_fun hj x)
  let p := C.toNNReal • normSeminorm ℝ H
  have pv (x : H) : p x = C * ‖x‖ := by
    change (C.toNNReal : ℝ) * ‖x‖ = _
    rw [Real.coe_toNNReal _ hc]
  have bd (x : A.range) : (B.comp j) x ≤ p x := by
    have v := (le_abs_self _).trans (h (j x))
    rw [eq] at v
    rw [pv]
    exact v
  obtain ⟨G,g,b⟩ := Module.Dual.exists_extension_of_le_seminorm_real _ _ bd
  let L : H →L[ℝ] ℝ := G.mkContinuous C (fun x => by rw [Real.norm_eq_abs]; exact (b x).trans_eq (pv _))
  obtain ⟨u,hu⟩ := (InnerProductSpace.toDual ℝ H).surjective L
  refine ⟨u,fun f => ?_⟩
  rw [←InnerProductSpace.toDual_apply_apply,hu]
  have k := h (j (A.rangeRestrict f) - f)
  rw [map_sub,map_sub,eq,show (A.rangeRestrict f).val = A f from rfl,sub_self,norm_zero,
    mul_zero,abs_nonpos_iff,sub_eq_zero] at k
  exact (g (A.rangeRestrict f)).trans k

lemma solve_weak (A B : M →ₗ[ℝ] H) (p : M →ₗ[ℝ] F)
    (symm : ∀ v w, ⟪B v,A w⟫_ℝ = ⟪B w,A v⟫_ℝ)
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ v, p v = 0 → ‖A v‖ ≤ C * ‖B v‖)
    {r : H} (hr : r ∈ B.range.topologicalClosure) :
    ∃ u : H, ∀ x : M, ⟪u,B x⟫_ℝ = ⟪r,A x⟫_ℝ := by
  obtain ⟨w,hw,y,rfl⟩ := split_closure B p hr
  have est (x : M) : |⟪w,A x⟫_ℝ| ≤ (C * ‖w‖) * ‖B x‖ := by
    let D := {z : H | |⟪z,A x⟫_ℝ| ≤ (C * ‖z‖) * ‖B x‖}
    have cd : IsClosed D := isClosed_le (continuous_id.inner continuous_const).abs
      ((continuous_const.mul continuous_id.norm).mul continuous_const)
    have inc : ↑(p.ker.map B) ⊆ D := by
      rintro _ ⟨v,hv,rfl⟩
      change |⟪B v,A x⟫_ℝ| ≤ _
      rw [symm]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (bound v hv) (norm_nonneg _)).trans_eq (mul_comm _ _))
    exact closure_minimal inc cd hw
  obtain ⟨u,hu⟩ := dual_graph B ((innerₗ H w).comp A) (mul_nonneg hc (norm_nonneg w)) est
  refine ⟨u + A y,fun x => ?_⟩
  rw [inner_add_left,inner_add_left,hu,real_inner_comm (B x),symm x y]
  rfl


lemma fredholm (A : M →ₗ[ℝ] H) (T : M →ₗ[ℝ] M) (p : M →ₗ[ℝ] F)
    (symm : ∀ v w, ⟪A (T v),A w⟫_ℝ = ⟪A (T w),A v⟫_ℝ)
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ v, p v = 0 → ‖A v‖ ≤ C * ‖A (T v)‖)
    (regular : ∀ (u : H) (f : M), (∀ x, ⟪u,A (T x)⟫_ℝ = ⟪A f,A x⟫_ℝ) →
      ∃ g : M, ∀ x, ⟪u,A x⟫_ℝ = ⟪A g,A x⟫_ℝ)
    (f : M) : ∃ g h : M, A f = A h + A (T g) ∧ A (T h) = 0 := by
  let B := A.comp T
  let Z := B.range.topologicalClosure
  let : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let r := Z.starProjection (A f)
  let s := A f - r
  have pr : r ∈ Z := Z.starProjection_apply_mem _
  have ps : s ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have zero (x : M) : ⟪s,A (T x)⟫_ℝ = 0 :=
    (Z.mem_orthogonal' s).mp ps (B x) (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _))
  obtain ⟨h,hh⟩ := regular s 0 (fun x => by rw [zero,map_zero,inner_zero_left])
  have zh : A (T h) = 0 := by
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [symm,real_inner_comm (A h),← hh,zero]
  obtain ⟨u,hu⟩ := solve_weak A B p symm hc bound pr
  have eq (x : M) : ⟪u,A (T x)⟫_ℝ = ⟪A (f-h),A x⟫_ℝ := by
    rw [show A (T x) = B x from rfl,hu,map_sub,inner_sub_left,← hh,show s = A f - r from rfl,
      inner_sub_left,sub_sub_cancel]
  obtain ⟨g,hg⟩ := regular u (f-h) eq
  refine ⟨g,h,?_,zh⟩
  have e (x : M) : ⟪A (f-h-T g),A x⟫_ℝ = 0 := by
    rw [map_sub,inner_sub_left,symm,real_inner_comm (A g),←hg,eq,sub_self]
  have eq' := (inner_self_eq_zero (𝕜 := ℝ)).mp (e (f-h-T g))
  rw [map_sub,map_sub,sub_eq_zero] at eq'
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp eq'


end

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix InnerProductSpace
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1


lemma from_moments {D H F : Type} [AddCommGroup D] [Module ℝ D] [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W : Submodule ℝ D) (A : W →ₗ[ℝ] H) (b : D → D → ℝ)
    (pair : ∀ v w : W, ⟪A v,A w⟫_ℝ = b v.val w.val)
    (T : D → D) (lin : ∀ f ∈ W, ∀ g ∈ W, ∀ c : ℝ, T (f+c • g) = T f+c • T g)
    (pres : ∀ f ∈ W, T f ∈ W)
    (sym : ∀ f g, f ∈ W → g ∈ W → b (T f) g = b (T g) f)
    (p : D →ₗ[ℝ] F) {C : ℝ} (hc : 0 ≤ C)
    (est : ∀ f ∈ W, p f = 0 → b f f ≤ C^2 * b (T f) (T f))
    (reg : ∀ l : D →ₗ[ℝ] ℝ, (∃ K : ℝ, ∀ f ∈ W, (l f)^2 ≤ K * b f f) →
      ∀ a ∈ W, (∀ f ∈ W, l (T f) = b a f) → ∃ g ∈ W, ∀ f ∈ W, l f = b g f)
    (f : W) : ∃ g h : W, A (f - (h + ⟨T g.val,pres _ g.property⟩)) = 0 ∧
      A ⟨T h.val,pres _ h.property⟩ = 0 := by
  have z : T 0 = 0 := by
    have r := lin 0 W.zero_mem 0 W.zero_mem 1
    simpa using r.symm
  let B : W →ₗ[ℝ] W :=
    { toFun := fun a => ⟨T a.val,pres _ a.property⟩
      map_add' := fun a b => Subtype.ext (by
        change T (a.val + b.val) = T a.val + T b.val
        simpa using lin _ a.property _ b.property 1)
      map_smul' := fun c a => Subtype.ext (by
        change T (c • a.val) = c • T a.val
        simpa [z] using lin 0 W.zero_mem _ a.property c) }
  have self (v w : W) : ⟪A (B v),A w⟫_ℝ = ⟪A (B w),A v⟫_ℝ := by
    rw [pair,pair]
    exact sym v.val w.val v.property w.property
  have bd (v : W) (m : (p.comp W.subtype) v = 0) : ‖A v‖ ≤ C * ‖A (B v)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)),mul_pow,
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,pair,pair]
    exact est v.val v.property m
  have smooth (u : H) (v : W) (e : ∀ x, ⟪u,A (B x)⟫_ℝ = ⟪A v,A x⟫_ℝ) :
      ∃ g : W, ∀ x, ⟪u,A x⟫_ℝ = ⟪A g,A x⟫_ℝ := by
    obtain ⟨l,h⟩ := ((innerₗ H u).comp A).exists_extend
    have eq (x : W) : l x.val = ⟪u,A x⟫_ℝ := DFunLike.congr_fun h x
    have norm (a) (ha : a ∈ W) : (l a)^2 ≤ ‖u‖^2 * b a a := by
      let w : W := ⟨a,ha⟩
      change (l w.val)^2 ≤ ‖u‖^2 * b w.val w.val
      rw [eq,←pair,real_inner_self_eq_norm_sq,←mul_pow,←sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (abs_real_inner_le_norm _ _)
    obtain ⟨g,mg,q⟩ := reg l ⟨_,norm⟩ v.val v.property (fun a ha =>
      (eq (B ⟨a,ha⟩)).trans ((e ⟨a,ha⟩).trans (pair _ _)))
    exact ⟨⟨g,mg⟩,fun x => (eq x).symm.trans ((q x.val x.property).trans (pair ⟨g,mg⟩ x).symm)⟩
  obtain ⟨g,h,dec,ker⟩ := fredholm A B (p.comp W.subtype) self hc bd smooth f
  exact ⟨g,h,by rw [map_sub,map_add]; exact sub_eq_zero.mpr dec,ker⟩

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix InnerProductSpace
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1


open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro charts scalar energy weak n d X hx hd E h P p I e V S W M b L
  obtain ⟨cp,μ,fin,car,pos,div,cover⟩ := charts n d X hx hd P p
  let : IsFiniteMeasure μ := fin
  have idem (x) (mx : x ∈ X) (v) : P x (P x v) = P x v := by
    obtain ⟨U,g,_,t,_,_,_,a,r⟩ := (p.2 _ mx).2
    obtain ⟨w,l⟩ := r v
    rw [l]
    exact a w
  refine ⟨μ,fin,car,pos,div,?_⟩
  intro T sm lin sym hor adj F s
  have control := scalar n X cp P p.1 μ fin car cover
  obtain ⟨m,q,C,hc,bound⟩ := energy n d X hx hd P p μ fin car pos div control T sm lin sym
  have reg := weak n X cp P p.1 μ fin car
    (fun x mx => ⟨idem x mx,(p.2 x mx).1⟩) cover T sm lin sym hor
  let D : Submodule ℝ (AmbientForm (HSpace n) 2) :=
    { carrier := {f | W f}
      zero_mem' := ⟨contDiff_const,fun x _ => by
        apply ContinuousAlternatingMap.ext
        intro t
        rfl⟩
      add_mem' := by
        intro a b ha hb
        refine ⟨ha.1.add hb.1,fun x mx => ?_⟩
        apply ContinuousAlternatingMap.ext
        intro t
        exact congrArg₂ (· + ·) (congrArg (fun v => v t) (ha.2 x mx))
          (congrArg (fun v => v t) (hb.2 x mx))
      smul_mem' := by
        intro c a ha
        refine ⟨ha.1.const_smul c,fun x mx => ?_⟩
        apply ContinuousAlternatingMap.ext
        intro t
        exact congrArg (fun v => c • v t) (ha.2 x mx) }
  obtain ⟨A,pair,test⟩ := l2_embed e (frame_test n) cp car pos D (fun _ hf => hf.1.continuous)
  have proj : W (M F) := ⟨restrict_sm p.1 s,fun x mx => repeat_projection (idem x mx) _⟩
  obtain ⟨g,k,dec,ker⟩ := from_moments D A (fun f g => ∫ x, b f g x ∂μ) pair T
    (fun f hf g hg => lin f g hf.1 hg.1) hor adj q hc bound reg ⟨M F,proj⟩
  refine ⟨g.val,k.val,g.property,k.property,?_,test _ ker⟩
  intro x mx
  exact sub_eq_zero.mp (test _ dec x mx)

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

end
