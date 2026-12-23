import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.Bochner.Basic

section

/-!
# Correcting a pure coclosed two-form by a projected trace

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

This is the degree-two analytic step of the inverse problem.
Here the input is coclosed. It need not be closed. I use the
projected Laplacian with the positive trace derivative convention.

H1 gives existence modulo the kernel under a symmetry condition,
with a volume on which that condition is to be checked. H2 is
the Green identity and the characterization of the kernel on
such a volume, together with the tangency of all test plots.
H3 removes an exact summand from a coclosed decomposition.
H4 is a compatibility of the harmonic projection with the two
nontrivial circle weights when the discrepancy is coexact.
These four inputs remain hypotheses.

I construct the candidate three-form by projecting the exterior
derivative of the smooth potential. I verify smoothness, the slot
and trace formulas, and the vanishing of the trace on the
difference. Applying H3 to this difference removes its exact
term. Only then do I apply H4 and return the three-form and the
closed representative of the required weight.

The trace and projection lemmas are adaptations of my earlier
degree-two calculations for the complementary period pairing.

https://github.com/William7743/open-math-agents/commit/11332ababfd98b5177c2aea4bd819ab099a54a06
https://github.com/William7743/open-math-agents/commit/07b473666e56ce684424b1e701e43165ad1e8201
https://github.com/William7743/open-math-agents/commit/8fa91c698aa16e46d438500701f473f26902a404
https://github.com/William7743/open-math-agents/commit/32c01ff6fcd1e05d1fc2d82ae214041af5069628
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-- Solve the projected Laplace equation modulo its kernel under symmetry. -/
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
    let b := fun (f g : E → V) x => ∑ i, ∑ j, (f x ![e i,e j] * star (g x ![e i,e j])).re
    let m := fun {k} (f : AmbientForm E k) x => (f x).compContinuousLinearMap (P x)
    let c := fun {k} (f : AmbientForm E (k+1)) =>
      m (fun x => ∑ i, (fderiv ℝ f x (P x (e i))).curryLeft (P x (e i)))
    let T := fun f : E → V => m (extDeriv (c f)) + c (m (extDeriv f))
    ∃ μ : Measure E, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ X) ∧
      (∀ U, IsOpen U → (X ∩ U).Nonempty → 0 < μ.real U) ∧
      (∀ a : E → E → ℝ, (∀ v, ContDiff ℝ ∞ (fun x => a x v)) →
        (∀ x ∈ X, ∀ v, a x (P x v) = a x v) →
        (∀ x ∈ X, ∀ v, ∑ i, h (e i) v * a x (e i) = a x v) →
        (∫ x, ∑ i, fderiv ℝ (fun y => a y (e i)) x (P x (e i)) ∂μ) = 0) ∧
      ((∀ f g, W f → W g → (∫ x, b (T f) g x ∂μ) = ∫ x, b (T g) f x ∂μ) →
       ∀ A, W A → ∃ U H, W U ∧ W H ∧ (∀ x ∈ X, A x = H x + T U x) ∧
         (∀ x ∈ X, T H x = 0))

/-- Green symmetry, the kernel test and agreement of the projection on all plots. -/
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
      (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let x := projPt (g t)
      let D := fderiv ℝ (fun u => projPt (g u)) t
      ∀ v, P x (D v) = D v) ∧
      ∀ H, W H → (∀ x ∈ X, T H x = 0) →
        (∀ x ∈ X, c H x = 0) ∧ (∀ x ∈ X, m (extDeriv H) x = 0)

/-- A coclosed sum of an exact and a coexact form has vanishing exact part. -/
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
    ∀ (A : AmbientForm E 2) (B : AmbientForm E 3) (F : AmbientForm E 1),
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ B → ContDiff ℝ ∞ F →
      (∀ x ∈ X, ∀ v, ∑ i, fderiv ℝ A x (P x (e i)) ![P x (e i),P x v] = 0) →
      (∀ x ∈ X, ∀ u v w, B x ![P x u,P x v,P x w] = B x ![u,v,w]) →
      (∀ x ∈ X, ∀ u v, A x ![u,v] =
        extDeriv F x ![P x u,P x v] +
        ∑ i, fderiv ℝ B x (P x (e i)) ![P x (e i),P x u,P x v]) →
      ∀ x ∈ X, ∀ u v, extDeriv F x ![P x u,P x v] = 0

/-- The harmonic part of a pure form up to a trace of a three-form has the same weight. -/
def H4 : Prop :=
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
    ∀ (H A : AmbientForm E 2) (B : AmbientForm E 3) (a : ℂ),
      ContDiff ℝ ∞ H → ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
      (∀ x ∈ X, ∀ u v, H x ![P x u,P x v] = H x ![u,v]) → (∀ x ∈ X, ∀ u v w, B x ![P x u,P x v,P x w] = B x ![u,v,w]) →
      (∀ x ∈ X, ∀ v, ∑ i, fderiv ℝ H x (P x (e i)) ![P x (e i),P x v] = 0) →
      (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        ∀ v : Fin 3 → HChartSpace d, extDeriv H x (fun i => D (v i)) = 0) →
      (∀ x ∈ X, ∀ u v, (A-H) x ![u,v] =
        ∑ i, fderiv ℝ B x (P x (e i)) ![P x (e i),P x u,P x v]) →
      (a = Complex.I ∨ a = -Complex.I) →
      (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        ∀ u v, A x ![D (Complex.I • u),D v] = a * A x ![D u,D v]) →
      (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        ∀ u v, H x ![D (Complex.I • u),D v] = a * H x ![D u,D v])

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

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {q : ℕ}

-- Evaluation on a finite basis, as in my earlier proof of the transpose estimate.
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



end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

open ContinuousAlternatingMap

variable {n q : ℕ} {P : HSpace n → HSpace n →L[ℝ] HSpace n}

theorem restrict_sm (p : ContDiff ℝ ∞ P) {A : AmbientForm (HSpace n) q}
    (a : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun x => (A x).compContinuousLinearMap (P x)) := by
  apply from_evaluations
  intro v
  exact eval_smooth (v:=fun x i => P x (v i)) a (fun i => p.clm_apply contDiff_const)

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

lemma trace_diff {I : Type} [Fintype I] (e : I → HSpace n) (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    {A H : AmbientForm (HSpace n) 2} (a : ContDiff ℝ ∞ A) (s : ContDiff ℝ ∞ H)
    (x v : HSpace n) :
    (∑ i, fderiv ℝ (A-H) x (P x (e i)) ![P x (e i),P x v]) =
      (∑ i, fderiv ℝ A x (P x (e i)) ![P x (e i),P x v]) -
      ∑ i, fderiv ℝ H x (P x (e i)) ![P x (e i),P x v] := by
  rw [fderiv_sub (a.differentiable (by simp) _) (s.differentiable (by simp) _)]
  simp only [ContinuousLinearMap.sub_apply,ContinuousAlternatingMap.sub_apply,Finset.sum_sub_distrib]

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

open ContinuousAlternatingMap

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro solve adj cancel weight n r X hx hr d E I e h P p A a sm hor tr sign pure
  have hd : 1 ≤ d := by dsimp [d]; omega
  let m := fun {k : ℕ} (f : AmbientForm (HSpace n) k) x => (f x).compContinuousLinearMap (P x)
  let c := fun {k : ℕ} (f : AmbientForm (HSpace n) (k+1)) =>
    m (fun x => ∑ i, (fderiv ℝ f x (P x (e i))).curryLeft (P x (e i)))
  let T := fun f : AmbientForm (HSpace n) 2 => m (extDeriv (c f)) + c (m (extDeriv f))
  obtain ⟨μ,fin,car,pos,div,inv⟩ := solve n d X hx hd P p
  obtain ⟨self,fix₀,ker⟩ := adj n d X hx hd P p μ fin car pos div
  have horA (x) (mx : x ∈ X) : (A x).compContinuousLinearMap (P x) = A x := by
    apply ContinuousAlternatingMap.ext
    intro t
    rw [show t = ![t 0,t 1] by funext j; fin_cases j <;> rfl,compose_two,hor _ mx]
  obtain ⟨V,H,j,k,z,q⟩ := inv self A ⟨sm,horA⟩
  obtain ⟨o,cl⟩ := ker H k q
  have idp (x) (mx : x ∈ X) (v) : P x (P x v) = P x v := by
    obtain ⟨U,g,b,t,ht,_,_,a,r⟩ := (p.2 _ mx).2
    obtain ⟨w,l⟩ := r v
    rw [l]
    exact a w
  let G := m (extDeriv V)
  let F := c V
  have g : ContDiff ℝ ∞ G := restrict_sm p.1 (exterior_sm j.1)
  have f : ContDiff ℝ ∞ F := trace_sm e p.1 j.1
  have hH (x) (mx : x ∈ X) (u v) : H x ![P x u,P x v] = H x ![u,v] := by
    rw [←compose_two,k.2 x mx]
  have hG (x) (mx : x ∈ X) (u v w) : G x ![P x u,P x v,P x w] = G x ![u,v,w] := by
    rw [←compose_three,show (G x).compContinuousLinearMap (P x) = G x from
      repeat_projection (idp x mx) _]
  have coH (x) (mx : x ∈ X) (v) :
      ∑ i, fderiv ℝ H x (P x (e i)) ![P x (e i),P x v] = 0 := by
    have h' : c H x ![v] = 0 := by rw [show c H x = 0 from o x mx]; rfl
    unfold c m at h'
    rw [trace_at,show P x ∘ ![v] = ![P x v] from by funext i; fin_cases i; rfl] at h'
    exact h'
  have closed (U : Set (HChartSpace d)) g' (hg : HolLiftInto X U g') t (ht : t ∈ U)
      (v : Fin 3 → HChartSpace d) :
      extDeriv H (projPt (g' t)) (fun i => fderiv ℝ (fun t => projPt (g' t)) t (v i)) = 0 := by
    let x := projPt (g' t)
    let D := fderiv ℝ (fun t => projPt (g' t)) t
    have mx : x ∈ X := (hg.2.2 t ht).2
    have z₀ : P x ∘ (fun i => D (v i)) = (fun i => D (v i)) :=
      funext fun i => fix₀ U g' hg t ht (v i)
    have b : m (extDeriv H) x (fun i => D (v i)) = 0 := by
      rw [show m (extDeriv H) x = 0 from cl x mx]; rfl
    rwa [show m (extDeriv H) x = (extDeriv H x).compContinuousLinearMap (P x) from rfl,
      compContinuousLinearMap_apply,z₀] at b
  have rep (x) (mx : x ∈ X) (u v) : (A-H) x ![u,v] = extDeriv F x ![P x u,P x v] +
      ∑ i, fderiv ℝ G x (P x (e i)) ![P x (e i),P x u,P x v] := by
    have t : A x = H x + ((extDeriv F x).compContinuousLinearMap (P x) + c G x) := z x mx
    rw [Pi.sub_apply,t,add_sub_cancel_left,ContinuousAlternatingMap.add_apply,compose_two]
    unfold c m
    rw [trace_at,show P x ∘ ![u,v] = ![P x u,P x v] from by funext i; fin_cases i <;> rfl]
  have van := cancel n d X hx hd P p (A-H) G F (sm.sub k.1) g f
    (fun x mx v => by rw [trace_diff e P sm k.1,tr x mx,coH x mx,sub_zero]) hG rep
  have dif (x) (mx : x ∈ X) (u v) : (A-H) x ![u,v] =
      ∑ i, fderiv ℝ G x (P x (e i)) ![P x (e i),P x u,P x v] := by
    rw [rep _ mx,van _ mx,zero_add]
  have w := weight n d X hx hd P p H A G a k.1 sm g hH hG coH closed dif sign pure
  exact ⟨H,G,k.1,g,hH,hG,dif,fun U f hf t ht => ⟨closed U f hf t ht,w U f hf t ht⟩⟩

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

end
