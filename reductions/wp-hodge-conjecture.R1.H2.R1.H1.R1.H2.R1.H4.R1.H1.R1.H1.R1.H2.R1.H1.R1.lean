import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.Bochner.Basic

section

/-!
# Two-form splitting from a symmetric elliptic operator

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

The metric is the real inner product on ambient complex matrices.
For a smooth orthogonal projection P, let m project every argument
of a form using P. The operation c contracts its first derivative
on pairs of projected real frame vectors and projects the remaining
arguments. It has the opposite sign to the usual codifferential.
I use the operator T given by m d c + c m d on two-forms.

H1 is a Fredholm alternative for arbitrary real-linear operators on
two-forms with the prescribed scalar principal part after projection.
The principal part is specified by testing a field whose value and
first tangential derivatives vanish at a point. Symmetry is required
only on horizontal fields. The measure in H1 must be finite, carried
by the variety, positive on each open set meeting it, and must obey
the stated divergence identity.

H2 asks for symmetry and the kernel calculation for the concrete
operator, from these measure properties alone. H3 asks for its
linearity, smoothness and horizontal image on horizontal fields,
the second derivative computation and the action of P on all lifts.

Given these inputs, take the potential V from H1. The one-form
is c V, the three-form is m d V, and their contributions are the
tangential differential of the former and c applied to the latter.
I check ambient smoothness, idempotence, the frame formulas and the
identity along every lift separately. The three inputs are open in
this file. The argument does not appeal to a formal Hodge theorem.

Earlier calculations of the projection and divergence are in the
following commits.

https://github.com/William7743/open-math-agents/commit/e1b48ad5dcddd25915bd58ce86199268836b2500
https://github.com/William7743/open-math-agents/commit/d1a24a81b07f251ede1d2eb185bfae728ac09856
https://github.com/William7743/open-math-agents/commit/50c49852b87f0715d6b995ad7ae0c959a1421e3a
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- A Fredholm alternative on the bundle of projected two-forms. -/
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
    let V := E [⋀^Fin 2]→L[ℝ] ℂ
    let S := fun f : E → V => ContDiff ℝ ∞ f
    let W := fun f => S f ∧ ∀ x ∈ X, (f x).compContinuousLinearMap (P x) = f x
    let M := fun (f : E → V) x => (f x).compContinuousLinearMap (P x)
    let b := fun (f g : E → V) x => ∑ i, ∑ j, (f x ![e i,e j] * star (g x ![e i,e j])).re
    let L := fun (f : E → V) x => ∑ i, fderiv ℝ
      (fun y => fderiv ℝ f y (P y (e i))) x (P x (e i))
    ∃ μ : Measure E, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ X) ∧
      (∀ U, IsOpen U → (X ∩ U).Nonempty → 0 < μ.real U) ∧
      (∀ a : E → E → ℝ, (∀ v, ContDiff ℝ ∞ (fun x => a x v)) →
        (∀ x ∈ X, ∀ v, a x (P x v) = a x v) →
        (∀ x ∈ X, ∀ v, ∑ i, h (e i) v * a x (e i) = a x v) →
        (∫ x, ∑ i, fderiv ℝ (fun y => a y (e i)) x (P x (e i)) ∂μ) = 0) ∧
      ∀ T : (E → V) → (E → V), (∀ f, S f → S (T f)) →
      (∀ f g, S f → S g → ∀ c : ℝ, T (f+c • g) = T f+c • T g) →
      (∀ f, S f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) →
        T f x = M (L f) x) →
      (∀ f, W f → W (T f)) →
      (∀ f g, W f → W g → (∫ x, b (T f) g x ∂μ) = ∫ x, b (T g) f x ∂μ) →
      ∀ A, S A → ∃ U H, W U ∧ W H ∧ (∀ x ∈ X, M A x = H x + T U x) ∧
        (∀ x ∈ X, T H x = 0)

/-- Symmetry and identification of the kernel by integration. -/
def H2 : Prop :=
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
    let b := fun (f g : E → V) x => ∑ i, ∑ j, (f x ![e i,e j] * star (g x ![e i,e j])).re
    let m := fun {k} (f : AmbientForm E k) x => (f x).compContinuousLinearMap (P x)
    let c := fun {k} (f : AmbientForm E (k+1)) =>
      m (fun x => ∑ i, (fderiv ℝ f x (P x (e i))).curryLeft (P x (e i)))
    let T := fun f : E → V => m (extDeriv (c f)) + c (m (extDeriv f))
    ∀ μ : Measure E, IsFiniteMeasure μ → (∀ᵐ x ∂μ, x ∈ X) →
      (∀ U, IsOpen U → (X ∩ U).Nonempty → 0 < μ.real U) →
      (∀ a : E → E → ℝ, (∀ v, ContDiff ℝ ∞ (fun x => a x v)) →
        (∀ x ∈ X, ∀ v, a x (P x v) = a x v) →
        (∀ x ∈ X, ∀ v, ∑ i, h (e i) v * a x (e i) = a x v) →
        (∫ x, ∑ i, fderiv ℝ (fun y => a y (e i)) x (P x (e i)) ∂μ) = 0) →
      (∀ f g, W f → W g → (∫ x, b (T f) g x ∂μ) = ∫ x, b (T g) f x ∂μ) ∧
      ∀ H, W H → (∀ x ∈ X, T H x = 0) →
        (∀ x ∈ X, c H x = 0) ∧ (∀ x ∈ X, m (extDeriv H) x = 0)

/-- The symbol and smoothness of the projected operator. -/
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
    let L := fun (f : E → V) x => ∑ i, fderiv ℝ
      (fun y => fderiv ℝ f y (P y (e i))) x (P x (e i))
    let m := fun {k} (f : AmbientForm E k) x => (f x).compContinuousLinearMap (P x)
    let c := fun {k} (f : AmbientForm E (k+1)) =>
      m (fun x => ∑ i, (fderiv ℝ f x (P x (e i))).curryLeft (P x (e i)))
    let T := fun f : E → V => m (extDeriv (c f)) + c (m (extDeriv f))
    (∀ f, S f → S (T f)) ∧
      (∀ f g, S f → S g → ∀ c : ℝ, T (f+c • g) = T f+c • T g) ∧
      (∀ f, S f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) →
        T f x = M (L f) x) ∧
      (∀ f, W f → W (T f)) ∧
    (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let x := projPt (g t)
      let D := fderiv ℝ (fun u => projPt (g u)) t
      ∀ v, P x (D v) = D v)

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

open ContinuousAlternatingMap

variable {n q : ℕ} {P : HSpace n → HSpace n →L[ℝ] HSpace n}

theorem restrict_sm (p : ContDiff ℝ ∞ P) {A : AmbientForm (HSpace n) q}
    (a : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun x => (A x).compContinuousLinearMap (P x)) := by
  apply OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.from_evaluations
  intro v
  exact OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.eval_smooth (v:=fun x i => P x (v i)) a (fun i => p.clm_apply contDiff_const)

theorem exterior_sm {A : AmbientForm (HSpace n) q} (a : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (extDeriv A) :=
  (alternatizeUncurryFinCLM (n:=q) ℝ (HSpace n) ℂ).contDiff.comp (a.fderiv_right (by simp))

theorem trace_sm {I : Type} [Fintype I] (e : I → HSpace n)
    (p : ContDiff ℝ ∞ P) {A : AmbientForm (HSpace n) (q+1)}
    (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun x => (∑ i, (fderiv ℝ A x (P x (e i))).curryLeft
      (P x (e i))).compContinuousLinearMap (P x)) := by
  apply restrict_sm p (A:=fun x => ∑ i, (fderiv ℝ A x (P x (e i))).curryLeft (P x (e i)))
  apply ContDiff.sum
  intro i _
  let l := (curryLeftLI (𝕜:=ℝ) (E:=HSpace n) (F:=ℂ) (n:=q)).toContinuousLinearMap
  have d : ContDiff ℝ ∞ (fun y => P y (e i)) := p.clm_apply contDiff_const
  exact (l.contDiff.comp ((s.fderiv_right (by simp)).clm_apply d)).clm_apply d

theorem trace_at {I : Type} [Fintype I] (e : I → HSpace n)
    (A : AmbientForm (HSpace n) (q+1)) (x : HSpace n) (t : Fin q → HSpace n) :
    ((∑ i, (fderiv ℝ A x (P x (e i))).curryLeft (P x (e i))).compContinuousLinearMap (P x)) t =
      ∑ i, fderiv ℝ A x (P x (e i)) (Matrix.vecCons (P x (e i)) (P x ∘ t)) := by
  rw [compContinuousLinearMap_apply,ContinuousAlternatingMap.sum_apply]
  rfl

lemma compose_two (Q : HSpace n →L[ℝ] HSpace n)
    (A : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (u v) :
    A.compContinuousLinearMap Q ![u,v] = A ![Q u,Q v] := by
  rw [compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

lemma compose_three (Q : HSpace n →L[ℝ] HSpace n)
    (A : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (u v w) :
    A.compContinuousLinearMap Q ![u,v,w] = A ![Q u,Q v,Q w] := by
  rw [compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

lemma repeat_projection {Q : HSpace n →L[ℝ] HSpace n} (e : ∀ v, Q (Q v) = Q v)
    (A : HSpace n [⋀^Fin q]→L[ℝ] ℂ) :
    (A.compContinuousLinearMap Q).compContinuousLinearMap Q = A.compContinuousLinearMap Q := by
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [compContinuousLinearMap_apply]
  congr 1
  exact funext fun i => e _

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

open ContinuousAlternatingMap

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro fred adj sym n d X hx hd E h P p A s
  let I := Fin (n+1) × Fin (n+1)
  let e : I ⊕ I → HSpace n := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
  let m := fun {k : ℕ} (f : AmbientForm (HSpace n) k) x => (f x).compContinuousLinearMap (P x)
  let c := fun {k : ℕ} (f : AmbientForm (HSpace n) (k+1)) =>
    m (fun x => ∑ i, (fderiv ℝ f x (P x (e i))).curryLeft (P x (e i)))
  let T := fun f : AmbientForm (HSpace n) 2 => m (extDeriv (c f)) + c (m (extDeriv f))
  obtain ⟨μ,fin,car,pos,div,inv⟩ := fred n d X hx hd P p
  obtain ⟨sm,lin,jet,hor,fix₀⟩ := sym n d X hx hd P p
  obtain ⟨self,ker⟩ := adj n d X hx hd P p μ fin car pos div
  obtain ⟨V,H,j,k,z,q⟩ := inv T sm lin jet hor self A s
  obtain ⟨o,cl⟩ := ker H k q
  have idp (x) (mx : x ∈ X) (v) : P x (P x v) = P x v := by
    obtain ⟨U,g,b,t,ht,_,_,a,r⟩ := (p.2 _ mx).2
    obtain ⟨w,l⟩ := r v
    rw [l]
    exact a w
  let G := m (extDeriv V)
  let R := c G
  let F := c V
  have g : ContDiff ℝ ∞ G := restrict_sm p.1 (exterior_sm j.1)
  have r : ContDiff ℝ ∞ R := trace_sm e p.1 g
  have f : ContDiff ℝ ∞ F := trace_sm e p.1 j.1
  refine ⟨H,R,F,G,k.1,r,f,g,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x mx u v
    rw [← compose_two,k.2 x mx]
  · intro x mx u v
    rw [← compose_two,show (R x).compContinuousLinearMap (P x) = R x from
      repeat_projection (idp x mx) _]
  · intro x mx u v w
    rw [← compose_three,show (G x).compContinuousLinearMap (P x) = G x from
      repeat_projection (idp x mx) _]
  · intro x mx v
    have a : c H x ![v] = 0 := by rw [show c H x = 0 from o x mx]; rfl
    unfold c m at a
    rw [trace_at,Fintype.sum_sum_type,←Finset.sum_add_distrib,
      show P x ∘ ![v] = ![P x v] from by funext i; fin_cases i; rfl] at a
    exact a
  · intro U g' a t ht x D v
    have mx : x ∈ X := (a.2.2 t ht).2
    have e₀ : P x ∘ (fun i => D (v i)) = (fun i => D (v i)) :=
      funext fun i => fix₀ U g' a t ht (v i)
    have b : m (extDeriv H) x (fun i => D (v i)) = 0 := by
      rw [show m (extDeriv H) x = 0 from cl x mx]; rfl
    rwa [show m (extDeriv H) x = (extDeriv H x).compContinuousLinearMap (P x) from rfl,
      compContinuousLinearMap_apply,e₀] at b
  · intro x mx u v
    unfold R c m
    rw [trace_at,Fintype.sum_sum_type,←Finset.sum_add_distrib,
      show P x ∘ ![u,v] = ![P x u,P x v] from by funext i; fin_cases i <;> rfl]
    rfl
  · intro U g' a t ht x D u v
    have mx : x ∈ X := (a.2.2 t ht).2
    have b : (A x).compContinuousLinearMap (P x) = H x +
        ((extDeriv F x).compContinuousLinearMap (P x) + R x) := z x mx
    have j (w) : P x (D w) = D w := fix₀ U g' a t ht w
    have e₀ := congrArg (fun Y => Y ![D u,D v]) b
    rw [compose_two (P x) (A x),ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.add_apply,
      compose_two (P x) (extDeriv F x),j u,j v] at e₀
    change A x ![D u,D v] = H x ![D u,D v] + R x ![D u,D v] + extDeriv F x ![D u,D v]
    rw [e₀,add_assoc,add_comm (R x _)]

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

end
