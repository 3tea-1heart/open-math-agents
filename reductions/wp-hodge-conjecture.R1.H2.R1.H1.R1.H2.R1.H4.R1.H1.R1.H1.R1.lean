import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

section

/-!
# A coclosed gauge and the cyclic sum with one twisted index

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

H1 asks for the smooth orthogonal tangent projection in the real
matrix inner product, together with a smooth quarter turn. The
derivative of the latter on two tangent inputs must be normal.
H2 asks for a coclosed correction to any smooth two-form, preserving
its differential on the locus and its periods. This is an elliptic
problem for the real induced metric. It has no type constraint and
does not require the input to be closed. The contraction uses both
the real and imaginary elementary matrices.
H3 is a first-order identity on an already closed and coclosed
horizontal form. It involves no construction of representatives,
cycles or periods. All three hypotheses remain to be proved here.

I use the correction and compute the full derivative of the form
obtained by turning both slots. The derivatives of the turn contribute
two terms. Projection kills their normal arguments by horizontality.
In the cyclic identity I turn all three arguments. The repeated turn
on the derivative slot supplies a minus sign and the other two slots
give exactly the derivatives left in the exterior derivative.
This proves closedness on every holomorphic lift, even at a point where
the differential of that lift is not injective.

For background on the harmonic representative and Kähler identities
see Demailly, Complex Analytic and Differential Geometry, Chapter VI.
I reuse my earlier finite-basis evaluation proof and the calculus of
two-form components in the following commits.

https://github.com/William7743/open-math-agents/commit/8fa91c698aa16e46d438500701f473f26902a404
https://github.com/William7743/open-math-agents/commit/06e84f06e5a8b2d38e4e2ee67d350798e6409f8a
https://github.com/William7743/open-math-agents/commit/12de75454bda9c97a6ec2555e43a7d1bade112bb
https://github.com/William7743/open-math-agents/commit/9ad222e85ccecadc3d2d030f4454111fff6c4161
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-- Smooth orthogonal tangent projections and parallel quarter turn. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    let E := HSpace n
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∃ P J : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) ∧
      ContDiff ℝ ∞ J ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        (∀ u, J x (D u) = D (Complex.I • u)) ∧
        ∀ u v, P x (fderiv ℝ J x (D u) (D v)) = 0

/-- Coclosed correction for arbitrary smooth two-forms. -/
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
    ∀ A : AmbientForm E 2, ContDiff ℝ ∞ A →
    ∃ B : AmbientForm E 2, ContDiff ℝ ∞ B ∧
      (∀ x ∈ X, ∀ u v, B x ![P x u,P x v] = B x ![u,v]) ∧
      (∀ x ∈ X, ∀ v,
        let f := fun u => fderiv ℝ B x (P x u) ![P x u,P x v]
        ∑ i : Fin (n+1) × Fin (n+1),
          (f (Pi.single i 1) + f (Pi.single i Complex.I)) = 0) ∧
      (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        ∀ v : Fin 3 → HChartSpace d,
          extDeriv B x (fun i => D (v i)) = extDeriv A x (fun i => D (v i))) ∧
      ∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z → period A z = period B z

/-- Vanishing of the cyclic sum with one twisted derivative index. -/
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
    ∀ B : AmbientForm E 2, ContDiff ℝ ∞ B →
    ((∀ x ∈ X, ∀ u v, B x ![P x u,P x v] = B x ![u,v]) ∧
      (∀ x ∈ X, ∀ v,
        let f := fun u => fderiv ℝ B x (P x u) ![P x u,P x v]
        ∑ i : Fin (n+1) × Fin (n+1),
          (f (Pi.single i 1) + f (Pi.single i Complex.I)) = 0)) →
    (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        ∀ v : Fin 3 → HChartSpace d, extDeriv B x (fun i => D (v i)) = 0) →
    ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let x := projPt (g t)
      let D := fderiv ℝ (fun s => projPt (g s)) t
      let T := fun u v w => fderiv ℝ B x (D (Complex.I • u)) ![D v,D w]
      ∀ u v w, T u v w + T v w u + T w u v = 0

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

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


lemma rotate_smooth [FiniteDimensional ℝ E] {J : E → E →L[ℝ] E} {B : AmbientForm E 2}
    (s : ContDiff ℝ ∞ J) (a : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x => (B x).compContinuousLinearMap (J x)) := by
  apply from_evaluations
  intro v
  exact eval_smooth (v:=fun x i => J x (v i)) a (fun _ => s.clm_apply contDiff_const)

lemma three (B : AmbientForm E 2) (x u v w : E) :
    extDeriv B x ![u,v,w] = fderiv ℝ B x u ![v,w] + fderiv ℝ B x v ![w,u] +
      fderiv ℝ B x w ![u,v] := by
  have a : (0:Fin 3).removeNth ![u,v,w] = ![v,w] := by funext i; fin_cases i <;> rfl
  have b : (1:Fin 3).removeNth ![u,v,w] = ![u,w] := by funext i; fin_cases i <;> rfl
  have c : (2:Fin 3).removeNth ![u,v,w] = ![u,v] := by funext i; fin_cases i <;> rfl
  have e : fderiv ℝ B x v ![w,u] = -fderiv ℝ B x v ![u,w] := by
    have h : ![w,u] = ![u,w] ∘ Equiv.swap (0:Fin 2) 1 := by
      funext i
      fin_cases i <;> simp
    rw [h]
    exact (fderiv ℝ B x v).toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_three,a,b,c,e]
  simp

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {B : AmbientForm E 2} {J : E → E →L[ℝ] E}

lemma post_linear {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {L : E →L[ℝ] F} {x : E} (h : HasFDerivAt f L x) (u : F →L[ℝ] G) :
    HasFDerivAt (fun y => u (f y)) (u.comp L) x :=
  (u.hasFDerivAt).comp x h

lemma differentiate_rotate (s : ContDiff ℝ ∞ J) (a : ContDiff ℝ ∞ B) (x u v w : E) :
    let R := fun y => (B y).compContinuousLinearMap (J y)
    fderiv ℝ R x u ![v,w] = B x ![J x v,fderiv ℝ J x u w] +
      B x ![fderiv ℝ J x u v,J x w] + fderiv ℝ B x u ![J x v,J x w] := by
  intro R
  let F := E [⋀^Fin 1]→L[ℝ] ℂ
  let N := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℂ)
    (0:Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let K := (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℂ) (n:=1)).toContinuousLinearMap
  let L := ((ContinuousLinearMap.compL ℝ E F (E →L[ℝ] ℂ)) N).comp K
  have useL (A : E [⋀^Fin 2]→L[ℝ] ℂ) (p q : E) : L A p q = A ![p,q] := by
    change A (Fin.cons p (fun _ : Fin 1 => q)) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  let Y := ContinuousAlternatingMap.apply ℝ E ℂ ![v,w]
  have eq : Y ∘ R = fun y => (L ∘ B) y (J y v) (J y w) := by
    funext y
    change _ = L (B y) (J y v) (J y w)
    rw [useL]
    change B y (J y ∘ ![v,w]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  have dR : DifferentiableAt ℝ R x := (rotate_smooth s a).differentiable (by simp) _
  have t : fderiv ℝ R x u ![v,w] = fderiv ℝ (Y ∘ R) x u := by
    rw [fderiv_comp _ (Y.differentiable _) dR,ContinuousLinearMap.fderiv]
    rfl
  have dJ := s.differentiable (by simp) x
  have de (b : E) : fderiv ℝ (fun y => J y b) x u = fderiv ℝ J x u b := by
    rw [fderiv_clm_apply dJ (differentiableAt_const b)]
    simp
  have lin : HasFDerivAt (⇑L ∘ B) (L.comp (fderiv ℝ B x)) x :=
    post_linear (G:= E →L[ℝ] E →L[ℝ] ℂ) (a.differentiable (by simp) x).hasFDerivAt L
  have m := lin.differentiableAt
  have k (b : E) : DifferentiableAt ℝ (fun y => J y b) x :=
    dJ.clm_apply (differentiableAt_const _)
  rw [t,eq,fderiv_clm_apply (m.clm_apply (k v)) (k w),fderiv_clm_apply m (k v),
    lin.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    de,comp_apply,useL,add_assoc]

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

lemma rotated_closed {n d : ℕ} {J : HSpace n → HSpace n →L[ℝ] HSpace n}
    {B : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ J) (a : ContDiff ℝ ∞ B)
    (x : HSpace n) (P : HSpace n →L[ℝ] HSpace n)
    (D : HChartSpace d →L[ℝ] HSpace n)
    (hor : ∀ u v, B x ![P u,P v] = B x ![u,v])
    (rot : ∀ u, J x (D u) = D (Complex.I • u))
    (par : ∀ u v, P (fderiv ℝ J x (D u) (D v)) = 0)
    (twist : let T := fun u v w => fderiv ℝ B x (D (Complex.I • u)) ![D v,D w]
             ∀ u v w, T u v w + T v w u + T w u v = 0) (v : Fin 3 → HChartSpace d) :
    extDeriv (fun y => (B y).compContinuousLinearMap (J y)) x (fun i => D (v i)) = 0 := by
  let R := fun y => (B y).compContinuousLinearMap (J y)
  have zero_left (u : HSpace n) : B x ![0,u] = 0 := by
    have eq : ![(0:HSpace n),u] = update ![u,u] 0 0 := by
      funext i
      fin_cases i <;> simp
    rw [eq,ContinuousAlternatingMap.map_update_zero]
  have zero_right (u : HSpace n) : B x ![u,0] = 0 := by
    have eq : ![u,(0:HSpace n)] = update ![u,u] 1 0 := by
      funext i
      fin_cases i <;> simp
    rw [eq,ContinuousAlternatingMap.map_update_zero]
  have step (u v w : HChartSpace d) : fderiv ℝ R x (D u) ![D v,D w] =
      fderiv ℝ B x (D u) ![D (Complex.I • v),D (Complex.I • w)] := by
    rw [show fderiv ℝ R x (D u) ![D v,D w] = _ from
      differentiate_rotate s a x (D u) (D v) (D w),←hor (J x (D v)),par,zero_right,
      ←hor (fderiv ℝ J x (D u) (D v)),par,zero_left,rot,rot,add_zero,zero_add]
  have h := twist (Complex.I • v 0) (Complex.I • v 1) (Complex.I • v 2)
  simp only [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,
    ContinuousAlternatingMap.neg_apply,←neg_add,neg_eq_zero] at h
  change extDeriv R x (fun i => D (v i)) = _
  have ev : (fun i => D (v i)) = ![D (v 0),D (v 1),D (v 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [ev,three,step,step,step]
  exact h

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro geometry gauge twist n r X hx hr d Z A ha
  have hd : 1 ≤ d := by dsimp [d]; omega
  obtain ⟨P,J,p,s,h⟩ := geometry n d X hx hd
  obtain ⟨B,b,hor,div,diff,periods⟩ := gauge n d X hx hd P p A ha.1
  have z : Z B := ⟨b,fun U g k t ht v => (diff U g k t ht v).trans (ha.2 U g k t ht v)⟩
  have c := twist n d X hx hd P p B b ⟨hor,div⟩ z.2
  let R := fun x => (B x).compContinuousLinearMap (J x)
  refine ⟨B,R,z,⟨rotate_smooth s b,?_⟩,periods,?_⟩
  · intro U g k t ht f v
    obtain ⟨rot,par⟩ := h U g k t ht
    exact rotated_closed s b (f t) (P (f t)) (fderiv ℝ f t)
      (hor (f t) (k.2.2 t ht).2) rot par (c U g k t ht) v
  intro U g k t ht x D u v
  have rot : ∀ a, J x (D a) = D (Complex.I • a) := (h U g k t ht).1
  change B x (J x ∘ ![D u,D v]) = _
  congr 1
  funext i
  fin_cases i
  · exact rot u
  · exact rot v

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

end
