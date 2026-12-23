import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Data.Fin.Tuple.Basic

section

/-!
# Trace correction by the real Poisson equation

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. Subsequent reductions on this path are mine.

H1 asks for a real scalar potential with prescribed Laplacian up to
a constant on a connected smooth projective variety. The principal
symbol is specified in normalized projective coordinates. H2 asks for
smooth ambient extension of the pointwise trace of a two-form. H3
asks for the ambient rotation on projective tangent vectors and
smoothness in lifted coordinates. H4 is the degree-one instance of
Stokes for the period conventions of the statement.

I apply H1 to the real and imaginary parts and pass through the
second Fréchet derivative using real-linear projections. For the
complex potential a the primitive is minus da composed with the
rotation. On a lift with projective map p its exterior derivative on
u,v is Hess(a o p)(v,Iu) minus Hess(a o p)(u,Iv). The proof uses only
a germ of the pullback equality, so it also applies to nonimmersive
lifts. Hessian symmetry gives simultaneous rotation invariance. The
trace contributes the sum of all real diagonal second derivatives
with positive sign. The new form is exact and has zero periods.

The coordinate computation uses the usual Kähler potential identity,
as in Griffiths and Harris, Principles of Algebraic Geometry, Chapter 0.
The two-entry exterior derivative calculation and ambient smoothness
adapt my earlier proofs including work building on @tharunekam.
https://github.com/William7743/open-math-agents/commit/8c44bafbea2a4d277dd2ebcb7ccc8cb29799ee40
https://github.com/William7743/open-math-agents/commit/8fa91c698aa16e46d438500701f473f26902a404
-/

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-- The real scalar Poisson equation in normalized coordinates. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k,
      x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) →
    ∀ F : HSpace n → ℝ, ContDiff ℝ ∞ F →
    ∃ (a : HSpace n → ℝ) (c : ℝ), ContDiff ℝ ∞ a ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let p := fun s => projPt (g s)
        let D := fderiv ℝ p t
        let v := fun i : Fin d => (Pi.single i (1 : ℂ) : HChartSpace d)
        let w := fun i => Complex.I • v i
        let e := fun i => D (v i)
        let f := fun i => D (w i)
        Injective D →
        (∀ i j, W (p t) ![e i,e j] = 0 ∧ W (p t) ![f i,f j] = 0 ∧
          W (p t) ![e i,f j] = if i = j then Complex.I else 0) →
        let H := fderiv ℝ (fderiv ℝ (a ∘ p)) t
        F (p t) + (∑ i, (H (v i) (v i) + H (w i) (w i))) = c

/-- The trace of a two-form has a smooth ambient extension. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k,
      x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) →
    ∀ B : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ B →
    ∃ F : HSpace n → ℂ, ContDiff ℝ ∞ F ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let p := fun s => projPt (g s)
        let D := fderiv ℝ p t
        let v := fun i : Fin d => (Pi.single i (1 : ℂ) : HChartSpace d)
        let w := fun i => Complex.I • v i
        let e := fun i => D (v i)
        let f := fun i => D (w i)
        Injective D →
        (∀ i j, W (p t) ![e i,e j] = 0 ∧ W (p t) ![f i,f j] = 0 ∧
          W (p t) ![e i,f j] = if i = j then Complex.I else 0) →
        ∑ i, B (p t) ![e i,f i] = F (p t)

/-- Ambient rotation of tangent vectors and smoothness of the lifted map. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    ∃ J : HSpace n → HSpace n →L[ℝ] HSpace n, ContDiff ℝ ∞ J ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let p := fun s => projPt (g s)
        let D := fderiv ℝ p t
        ContDiffAt ℝ ∞ p t ∧ ∀ v, J (p t) (D v) = D (Complex.I • v)

/-- Stokes in degree one for the specified chain and period conventions. -/
def H4 : Prop :=
  ∀ (n : ℕ) (A : AmbientForm (HSpace n) 1), ContDiff ℝ ∞ A →
    ∀ z, IsSmoothChain z → IsCycle z → period (extDeriv A) z = 0

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma d_one (A : AmbientForm E 1) (x u v : E) :
    extDeriv A x ![u,v] = (fderiv ℝ A x u) ![v] - (fderiv ℝ A x v) ![u] := by
  have e : (0:Fin 2).removeNth ![u,v] = ![v] := by ext i; fin_cases i; rfl
  have h : (1:Fin 2).removeNth ![u,v] = ![u] := by ext i; fin_cases i; rfl
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two,e,h]
  simp [sub_eq_add_neg]

lemma smooth_d (A : AmbientForm E 1) (h : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (extDeriv A) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=1) ℝ E ℂ).contDiff.comp
    (h.fderiv_right (by simp))

lemma rotated_primitive {J : E → E →L[ℝ] E} (hJ : ContDiff ℝ ∞ J)
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) :
    ∃ A : AmbientForm E 1, ContDiff ℝ ∞ A ∧
      ∀ x v, A x v = -fderiv ℝ a x (J x (v 0)) := by
  let lin := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℂ) (0 : Fin 1)
  let A : AmbientForm E 1 := fun x => lin (-(fderiv ℝ a x).comp (J x))
  have d : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  exact ⟨A,lin.toContinuousLinearEquiv.contDiff.comp (d.clm_comp hJ).neg,fun _ _ => rfl⟩

lemma projected_hessian {a : E → ℂ} {x : E} (ha : ContDiffAt ℝ ∞ a x)
    (L : ℂ →L[ℝ] ℝ) (u v : E) :
    L (fderiv ℝ (fderiv ℝ a) x u v) = fderiv ℝ (fderiv ℝ (L ∘ a)) x u v := by
  let lift := ContinuousLinearMap.compL ℝ E ℂ ℝ L
  have ev : fderiv ℝ (L ∘ a) =ᶠ[𝓝 x] lift ∘ (fderiv ℝ a) := by
    have h1 : ContDiffAt ℝ 1 a x := ha.of_le (by decide)
    filter_upwards [h1.eventually (by decide)] with y hy
    exact (L.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have d : ContDiffAt ℝ 1 (fderiv ℝ a) x := ha.fderiv_right (by decide)
  rw [ev.fderiv_eq, (lift.hasFDerivAt.comp x (d.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

variable {n d : ℕ} {X : Set (HSpace n)}

lemma mixed_hessian {A : AmbientForm (HSpace n) 1} (sA : ContDiff ℝ ∞ A)
    {J : HSpace n → HSpace n →L[ℝ] HSpace n}
    {a : HSpace n → ℂ} (sa : ContDiff ℝ ∞ a)
    (eval : ∀ x v, A x v = -fderiv ℝ a x (J x (v 0)))
    {p : HChartSpace d → HSpace n} {t : HChartSpace d}
    (germ : ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ p y ∧
      ∀ v, J (p y) (fderiv ℝ p y v) = fderiv ℝ p y (Complex.I • v)) (u v : HChartSpace d) :
    extDeriv A (p t) ![fderiv ℝ p t u,fderiv ℝ p t v] =
      fderiv ℝ (fderiv ℝ (a ∘ p)) t v (Complex.I • u) -
      fderiv ℝ (fderiv ℝ (a ∘ p)) t u (Complex.I • v) := by
  let R : HChartSpace d →L[ℝ] HChartSpace d :=
    Complex.I • ContinuousLinearMap.id ℝ (HChartSpace d)
  let lin := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜:=ℝ) (E:=HChartSpace d) (F:=ℂ) (0 : Fin 1)
  let T := lin.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (-((ContinuousLinearMap.compL ℝ (HChartSpace d) (HChartSpace d) ℂ).flip R))
  let C : AmbientForm (HChartSpace d) 1 :=
    fun y => (A (p y)).compContinuousLinearMap (fderiv ℝ p y)
  have ev : C =ᶠ[𝓝 t] T ∘ fderiv ℝ (a ∘ p) := by
    filter_upwards [germ] with y hy
    apply ContinuousAlternatingMap.ext
    intro w
    change A (p y) (fun i => fderiv ℝ p y (w i)) =
      - fderiv ℝ (a ∘ p) y (Complex.I • w 0)
    rw [eval,hy.2,fderiv_comp y (sa.differentiable (by simp) _) (hy.1.differentiableAt (by simp))]
    rfl
  have h := germ.self_of_nhds.1
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (a ∘ p)) t :=
    (sa.contDiffAt.comp t h).fderiv_right (by decide)
  have ec : fderiv ℝ C t = T.comp (fderiv ℝ (fderiv ℝ (a ∘ p)) t) :=
    ev.fderiv_eq.trans (T.hasFDerivAt.comp t
      (h2.differentiableAt (by simp)).hasFDerivAt).fderiv
  have z : extDeriv C t = (extDeriv A (p t)).compContinuousLinearMap (fderiv ℝ p t) :=
    extDeriv_pullback (sA.differentiable (by simp) _) h (by simp;decide)
  have q : extDeriv A (p t) ![fderiv ℝ p t u,fderiv ℝ p t v] = extDeriv C t ![u,v] := by
    rw [z,ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [q,d_one,ec]
  exact neg_sub_neg _ _

lemma rotation {p : HChartSpace d → HSpace n} {t : HChartSpace d}
    {a : HSpace n → ℂ} (sa : ContDiff ℝ ∞ a) (h : ContDiffAt ℝ ∞ p t)
    (u v : HChartSpace d) :
    let H := fderiv ℝ (fderiv ℝ (a ∘ p)) t
    H v (Complex.I • u) - H u (Complex.I • v) =
      H (Complex.I • v) (Complex.I • Complex.I • u) -
        H (Complex.I • u) (Complex.I • Complex.I • v) := by
  dsimp only
  have s := (sa.contDiffAt.comp t h).isSymmSndFDerivAt (by simp;decide)
  rw [smul_smul,smul_smul,Complex.I_mul_I,neg_one_smul,neg_one_smul,map_neg,map_neg,
    neg_sub_neg,s (Complex.I • u) v,s (Complex.I • v) u]

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

lemma complex_potential (realSolve : H1) (rotate : H3) :
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k,
      x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) →
    ∀ F : HSpace n → ℂ, ContDiff ℝ ∞ F →
    ∃ (a : HSpace n → ℂ) (c : ℂ), ContDiff ℝ ∞ a ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let p := fun s => projPt (g s)
        let D := fderiv ℝ p t
        let v := fun i : Fin d => (Pi.single i (1 : ℂ) : HChartSpace d)
        let w := fun i => Complex.I • v i
        let e := fun i => D (v i)
        let f := fun i => D (w i)
        Injective D →
        (∀ i j, W (p t) ![e i,e j] = 0 ∧ W (p t) ![f i,f j] = 0 ∧
          W (p t) ![e i,f j] = if i = j then Complex.I else 0) →
        let H := fderiv ℝ (fderiv ℝ (a ∘ p)) t
        F (p t) + (∑ i, (H (v i) (v i) + H (w i) (w i))) = c := by
  intro n d X hx hd W hW F hF
  obtain ⟨a,b,da,ea⟩ := realSolve n d X hx hd W hW (Complex.reCLM ∘ F)
    (Complex.reCLM.contDiff.comp hF)
  obtain ⟨k,m,dk,ek⟩ := realSolve n d X hx hd W hW (Complex.imCLM ∘ F)
    (Complex.imCLM.contDiff.comp hF)
  let φ : HSpace n → ℂ := fun x => (a x : ℂ) + Complex.I * (k x : ℂ)
  have dφ : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff.comp da).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp dk))
  refine ⟨φ,(b:ℂ) + Complex.I*(m:ℂ),dφ,?_⟩
  intro U g hg t ht p D v w e f inj norm H
  obtain ⟨_,_,hj⟩ := rotate n d X hx hd
  have hp : ContDiffAt ℝ ∞ p t := (hj U g hg t ht).1
  have d₀ : ContDiffAt ℝ ∞ (φ ∘ p) t := dφ.contDiffAt.comp t hp
  have re (r s) : (H r s).re = fderiv ℝ (fderiv ℝ (a ∘ p)) t r s := by
    have z : Complex.reCLM ∘ (φ ∘ p) = a ∘ p := by
      funext x
      simp [φ]
    exact (projected_hessian d₀ Complex.reCLM r s).trans
      (congrArg (fun G => fderiv ℝ (fderiv ℝ G) t r s) z)
  have im (r s) : (H r s).im = fderiv ℝ (fderiv ℝ (k ∘ p)) t r s := by
    have z : Complex.imCLM ∘ (φ ∘ p) = k ∘ p := by
      funext x
      simp [φ]
    exact (projected_hessian d₀ Complex.imCLM r s).trans
      (congrArg (fun G => fderiv ℝ (fderiv ℝ G) t r s) z)
  apply Complex.ext
  · simp only [Complex.add_re,Complex.re_sum,re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact ea U g hg t ht inj norm
  · simp only [Complex.add_im,Complex.im_sum,im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]
    exact ek U g hg t ht inj norm

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro solve trace rotate stokes n r X hx hr d Z W hW _ B hB
  have hd : 1 ≤ d := by dsimp only [d]; omega
  obtain ⟨F,hF,tr⟩ := trace n d X hx hd W hW B hB
  obtain ⟨a,c,sa,eq⟩ := complex_potential solve rotate n d X hx hd W hW F hF
  obtain ⟨J,sJ,rot⟩ := rotate n d X hx hd
  obtain ⟨A,sA,ev⟩ := rotated_primitive sJ sa
  have hess (U : Set (HChartSpace d)) g (hg : HolLiftInto X U g) (t) (ht : t ∈ U) :
      let p := fun s => projPt (g s)
      let D := fderiv ℝ p t
      let H := fderiv ℝ (fderiv ℝ (a ∘ p)) t
      ∀ u v, extDeriv A (p t) ![D u,D v] = H v (Complex.I • u) - H u (Complex.I • v) := by
    intro p D H u v
    exact mixed_hessian (p := p) (t := t) sA sa ev
      (Eventually.mono (hg.1.mem_nhds ht) (fun y hy => rot U g hg y hy)) u v
  refine ⟨extDeriv A,c,⟨smooth_d A sA,?_⟩,?_,?_,?_⟩
  · intro U g hg t ht p v
    rw [extDeriv_extDeriv sA (by simp;decide),Pi.zero_apply]
    rfl
  · intro z hz
    exact stokes n A sA z hz.2.1 hz.2.2
  · intro U g hg t ht x D u v
    let p := fun s => projPt (g s)
    exact (hess U g hg t ht u v).trans
      ((rotation (p:=p) (t:=t) sa (rot U g hg t ht).1 u v).trans
        (hess U g hg t ht _ _).symm)
  intro U g hg t ht x D e f inj norm
  let p := fun s => projPt (g s)
  let v := fun i : Fin d => (Pi.single i (1 : ℂ) : HChartSpace d)
  let w := fun i => Complex.I • v i
  let H := fderiv ℝ (fderiv ℝ (a ∘ p)) t
  have one (i : Fin d) : (B + extDeriv A) x ![e i,f i] =
      B x ![e i,f i] + (H (v i) (v i) + H (w i) (w i)) := by
    refine congrArg (B x ![e i,f i] + ·) ((hess U g hg t ht (v i) (w i)).trans ?_)
    change H (w i) (w i) - H (v i) (Complex.I • Complex.I • v i) = _
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,sub_neg_eq_add,add_comm]
  simp_rw [one]
  rw [Finset.sum_add_distrib]
  have e₀ : ∑ i, B x ![e i,f i] = F x := tr U g hg t ht inj norm
  rw [e₀]
  exact eq U g hg t ht inj norm

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

end
