import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

section

/-!
# The real projective Poisson equation from a weak equation

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. Subsequent reductions on this path are mine.

H1 asks for an ambient function with a common constant and a local
weak equation in every normalized chart. It includes normalization
of the coefficient matrix and vanishing of its column divergences
at the center. H2 is purely Euclidean interior regularity. H3 asks
for gluing almost-everywhere representatives in normalized charts.
These remain separate hypotheses.

I transfer tests to the smooth representative on the intersection
of its domain and the weak equation domain. Two integrations by
parts transpose both the derivatives and the coefficient indices.
Smooth tests then detect the residual at zero. The product rule
keeps the first derivative terms until their column sums vanish.
A real-linear splitting of complex coordinates transfers the
second derivative back to the lifted chart by germ equality.

This uses Mathlib integration by parts and its fundamental lemma
of the calculus of variations. I use the coordinates of my parent
reduction at
https://github.com/William7743/open-math-agents/commit/e2cf4f6f578240fe8a7c7a8a9bd07599b0facef8
-/

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-- Existence of a weak solution with a common constant in normalized charts. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k,
      x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) →
    ∀ F : HSpace n → ℝ, ContDiff ℝ ∞ F →
    let E := Fin (d+d) → ℝ
    let R := fun (y : E) (i : Fin d) => (y (i.castAdd d) : ℂ) + Complex.I * (y (Fin.natAdd d i) : ℂ)
    ∃ (u : HSpace n → ℝ) (c : ℝ),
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
        let q := fun y => p (t + R y)
        let D := fun (i : Fin (d+d)) (h : E → ℝ) (x : E) =>
          fderiv ℝ h x (Pi.single i (1 : ℝ) : E)
        ∃ (O : Set E) (A : Fin (d+d) → Fin (d+d) → E → ℝ) (G : E → ℝ),
          IsOpen O ∧ 0 ∈ O ∧ MemLp (u ∘ q) 2 (volume.restrict O) ∧
          (∀ i j, ContDiff ℝ ∞ (A i j)) ∧ ContDiff ℝ ∞ G ∧
          (∀ i j, A i j 0 = if i = j then 1 else 0) ∧
          (∀ j, ∑ i, D i (A i j) 0 = 0) ∧ G 0 = c - F (q 0) ∧
          ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            (∫ x, u (q x) * (∑ i, ∑ j, D j (A i j * D i φ) x)) = ∫ x, G x * φ x

/-- Interior smoothness for a scalar divergence equation normalized at one point. -/
def H2 : Prop :=
  ∀ N : ℕ,
    let E := Fin N → ℝ
    let D := fun (i : Fin N) (h : E → ℝ) (x : E) =>
      fderiv ℝ h x (Pi.single i (1 : ℝ) : E)
    ∀ (u : E → ℝ) (O : Set E) (A : Fin N → Fin N → E → ℝ) (G : E → ℝ),
      IsOpen O → 0 ∈ O → MemLp u 2 (volume.restrict O) →
      (∀ i j, ContDiff ℝ ∞ (A i j)) → ContDiff ℝ ∞ G →
      (∀ i j, A i j 0 = if i = j then 1 else 0) →
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        (∫ x, u x * (∑ i, ∑ j, D j (A i j * D i φ) x)) = ∫ x, G x * φ x) →
      ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ ∃ V ∈ 𝓝 (0:E), u =ᵐ[volume.restrict V] v

/-- Glue smooth representatives of the same almost-everywhere function. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k,
      x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) →
    ∀ u : HSpace n → ℝ,
    let E := Fin (d+d) → ℝ
    let R := fun (y : E) (i : Fin d) => (y (i.castAdd d) : ℂ) + Complex.I * (y (Fin.natAdd d i) : ℂ)
    let test := fun (P : (E → HSpace n) → Prop) =>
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
        P (fun y => p (t + R y))
    let agrees := fun (q : E → HSpace n) (b : E → ℝ) =>
      ∃ V ∈ 𝓝 (0:E), u ∘ q =ᵐ[volume.restrict V] b
    test (fun q => ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ agrees q b) →
    ∃ a : HSpace n → ℝ, ContDiff ℝ ∞ a ∧
      test (fun q => ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ agrees q b ∧ a ∘ q =ᶠ[𝓝 (0:E)] b)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma derivative_smooth {f : E → ℝ} (df : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
  (df.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma multiply_integrable {f g : E → ℝ} (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (hg : HasCompactSupport g) :
    Integrable (fun x => f x * g x) (volume : Measure E) :=
  (df.continuous.mul dg.continuous).integrable_of_hasCompactSupport hg.mul_left

lemma parts {f g : E → ℝ} (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (hg : HasCompactSupport g) (v : E) :
    (∫ x, f x * fderiv ℝ g x v) = -∫ x, fderiv ℝ f x v * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (multiply_integrable (derivative_smooth df v) dg hg)
    (multiply_integrable df (derivative_smooth dg v) (hg.fderiv_apply ℝ _))
    (multiply_integrable df dg hg)
    (fun x _ => df.differentiable (by simp) x)
    (fun x _ => dg.differentiable (by simp) x)

lemma transpose_term {f a g : E → ℝ} (df : ContDiff ℝ ∞ f) (da : ContDiff ℝ ∞ a)
    (dg : ContDiff ℝ ∞ g) (hg : HasCompactSupport g) (u v : E) :
    (∫ x, f x * fderiv ℝ (a * (fun y => fderiv ℝ g y u)) x v) =
    ∫ x, fderiv ℝ (a * (fun y => fderiv ℝ f y v)) x u * g x := by
  rw [parts (g := a * (fun y => fderiv ℝ g y u)) df (da.mul (derivative_smooth dg u)) (hg.fderiv_apply ℝ u).mul_left]
  have p := parts (f := a * (fun y => fderiv ℝ f y v)) (da.mul (derivative_smooth df v)) dg hg u
  have e : (fun x => fderiv ℝ f x v * (a * (fun y => fderiv ℝ g y u)) x) =
      fun x => (a * (fun y => fderiv ℝ f y v)) x * fderiv ℝ g x u := by
    funext x; simp only [Pi.mul_apply]; ring
  rw [e,p,neg_neg]

lemma read_zero {f : E → ℝ} (df : ContDiff ℝ ∞ f)
    {U : Set E} (o : IsOpen U) (z : 0 ∈ U)
    (t : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ y, g y • f y) = 0) : f 0 = 0 := by
  have a := o.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (df.continuous.locallyIntegrable.locallyIntegrableOn (μ := volume) (s := U)) t
  have h : f =ᵐ[volume.restrict U] fun _ => 0 :=
    (ae_restrict_iff' o.measurableSet).mpr a
  exact Measure.eqOn_open_of_ae_eq h o df.continuous.continuousOn continuousOn_const z

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  {ι : Type} [Fintype ι]

lemma transpose_sum (e : ι → E) (A : ι → ι → E → ℝ) (da : ∀ i j, ContDiff ℝ ∞ (A i j))
    {f g : E → ℝ} (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) (hg : HasCompactSupport g) :
    let D := fun (i : ι) (h : E → ℝ) (x : E) => fderiv ℝ h x (e i)
    (∫ x, f x * (∑ i, ∑ j, D j (A i j * D i g) x)) =
      ∫ x, (∑ i, ∑ j, D i (A i j * D j f) x) * g x := by
  intro D
  let P := fun (p : ι × ι) => D p.2 (A p.1 p.2 * D p.1 g)
  let Q := fun (p : ι × ι) => D p.1 (A p.1 p.2 * D p.2 f)
  have hP (p : ι × ι) : Integrable (fun x => f x * P p x) := by
    have sm := derivative_smooth ((da p.1 p.2).mul (derivative_smooth dg (e p.1))) (e p.2)
    have hh : HasCompactSupport (A p.1 p.2 * D p.1 g) :=
      (hg.fderiv_apply ℝ (e p.1)).mul_left
    exact multiply_integrable df sm (hh.fderiv_apply ℝ (e p.2))
  have hQ (p : ι × ι) : Integrable (fun x => Q p x * g x) :=
    multiply_integrable (derivative_smooth
      ((da p.1 p.2).mul (derivative_smooth df (e p.2))) (e p.1)) dg hg
  have main : (∫ x, f x * (∑ p, P p x)) = ∫ x, (∑ p, Q p x) * g x := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [integral_finsetSum _ (fun p _ => hP p),integral_finsetSum _ (fun p _ => hQ p)]
    exact Finset.sum_congr rfl fun p _ => transpose_term df (da p.1 p.2) dg hg _ _
  simpa only [Fintype.sum_prod_type,P,Q] using main

lemma support_operator (e : ι → E) (A : ι → ι → E → ℝ) (φ : E → ℝ) {x : E}
    (hx : x ∉ tsupport φ) :
    let D := fun (i : ι) (h : E → ℝ) (y : E) => fderiv ℝ h y (e i)
    (∑ i, ∑ j, D j (A i j * D i φ) x) = 0 := by
  intro D
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
  have z : x ∉ tsupport (A i j * D i φ) := fun hm =>
    hx (tsupport_fderiv_apply_subset ℝ (e i) (tsupport_mul_subset_right hm))
  change fderiv ℝ (A i j * D i φ) x (e j) = _
  rw [fderiv_of_notMem_tsupport ℝ z]
  rfl

lemma strong_zero (e : ι → E) (A : ι → ι → E → ℝ) (da : ∀ i j, ContDiff ℝ ∞ (A i j))
    {u f G : E → ℝ} (df : ContDiff ℝ ∞ f) (dG : ContDiff ℝ ∞ G)
    {V O : Set E} (hv : V ∈ 𝓝 0) (rep : u =ᵐ[volume.restrict V] f) (ho : O ∈ 𝓝 0) :
    let D := fun (i : ι) (h : E → ℝ) (x : E) => fderiv ℝ h x (e i)
    (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x, u x * (∑ i, ∑ j, D j (A i j * D i φ) x)) = ∫ x, G x * φ x) →
    (∑ i, ∑ j, D i (A i j * D j f) 0) = G 0 := by
  intro D h
  obtain ⟨U,sub,op,z⟩ := _root_.mem_nhds_iff.mp (inter_mem hv ho)
  have r : u =ᵐ[volume.restrict U] f :=
    rep.filter_mono (ae_mono (Measure.restrict_mono (sub.trans inter_subset_left) le_rfl))
  let g := fun x => ∑ i, ∑ j, D i (A i j * D j f) x
  have sg : ContDiff ℝ ∞ g := ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
    derivative_smooth ((da i j).mul (derivative_smooth df _)) _))
  change g 0 = G 0
  apply sub_eq_zero.mp
  refine read_zero (sg.sub dG) op z ?_
  intro φ sφ bφ tφ
  have hu := h φ sφ bφ (tφ.trans (sub.trans inter_subset_right))
  have eq : (∫ x, g x * φ x) = ∫ x, G x * φ x := by
    refine (transpose_sum e A da df sφ bφ).symm.trans (Eq.trans ?_ hu)
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' op.measurableSet).mp r] with x hx
    by_cases m : x ∈ U
    · rw [hx m]
    · have zero := support_operator e A φ (x := x) (fun h => m (tφ h))
      change f x * (∑ i, ∑ j, D j (A i j * D i φ) x) = _
      rw [zero,mul_zero,mul_zero]
  simp only [smul_eq_mul,mul_comm (φ _),sub_mul]
  rw [integral_sub (multiply_integrable sg sφ bφ) (multiply_integrable dG sφ bφ),eq,sub_self]

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  {ι : Type} [Fintype ι]

lemma hessian_at_zero {b : E → ℝ} (db : ContDiff ℝ ∞ b) (u v : E) :
    fderiv ℝ (fun x => fderiv ℝ b x v) 0 u = fderiv ℝ (fderiv ℝ b) 0 u v := by
  have d : ContDiff ℝ ∞ (fderiv ℝ b) := db.fderiv_right (by simp)
  rw [fderiv_clm_apply (d.differentiable (by simp) _) (differentiableAt_const v)]
  simp

lemma normalized_operator [DecidableEq ι] (e : ι → E) (A : ι → ι → E → ℝ)
    (da : ∀ i j, ContDiff ℝ ∞ (A i j)) (unit : ∀ i j, A i j 0 = if i = j then 1 else 0)
    {b : E → ℝ} (db : ContDiff ℝ ∞ b) :
    let D := fun (i : ι) (h : E → ℝ) (x : E) => fderiv ℝ h x (e i)
    (∀ j, ∑ i, D i (A i j) 0 = 0) →
    (∑ i, ∑ j, D i (A i j * D j b) 0) = ∑ i, fderiv ℝ (fderiv ℝ b) 0 (e i) (e i) := by
  intro D hd
  have p (i j) : D i (A i j * D j b) 0 = A i j 0 * D i (D j b) 0 + D j b 0 * D i (A i j) 0 := by
    have h : DifferentiableAt ℝ (D j b) 0 := (derivative_smooth db _).differentiable (by simp) _
    change fderiv ℝ (A i j * D j b) 0 (e i) = _
    rw [fderiv_mul ((da i j).differentiable (by simp) _) h]
    rfl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [p,Finset.sum_add_distrib,←Finset.mul_sum,hd j,mul_zero,add_zero]
  simp only [unit,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact hessian_at_zero db _ _

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma affine_hessian {b : E → ℝ} (db : ContDiff ℝ ∞ b) (L : V →L[ℝ] E)
    {f : V → ℝ} (t : V) (h : f =ᶠ[𝓝 t] fun x => b (L (x-t))) (w : V) :
    fderiv ℝ (fderiv ℝ f) t w w = fderiv ℝ (fderiv ℝ b) 0 (L w) (L w) := by
  let r := fun x => L (x-t)
  have dr (x) : HasFDerivAt r L x :=
    L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
  let T := (ContinuousLinearMap.compL ℝ V E ℝ).flip L
  have z : fderiv ℝ f =ᶠ[𝓝 t] T ∘ (fderiv ℝ b ∘ r) := by
    refine h.fderiv.trans (Eventually.of_forall ?_)
    intro x
    exact ((db.differentiable (by simp) _).hasFDerivAt.comp x (dr x)).fderiv
  have p : ContDiff ℝ ∞ (fderiv ℝ b) := db.fderiv_right (by simp)
  have q := (p.differentiable (by simp) (r t)).hasFDerivAt.comp t (dr t)
  rw [z.fderiv_eq,(T.hasFDerivAt.comp t q).fderiv]
  change fderiv ℝ (fderiv ℝ b) (r t) (L w) (L w) = _
  simp [r]

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

lemma split_coordinates (d : ℕ) :
    let E := Fin (d+d) → ℝ
    let R := fun (y : E) (i : Fin d) => (y (i.castAdd d) : ℂ) + Complex.I * (y (Fin.natAdd d i) : ℂ)
    ∃ L : HChartSpace d →L[ℝ] E, (∀ z, R (L z) = z) ∧
      (∀ i, L (Pi.single i (1:ℂ)) = Pi.single (i.castAdd d) (1:ℝ)) ∧
      (∀ i, L (Complex.I • (Pi.single i (1:ℂ) : HChartSpace d)) =
        Pi.single (Fin.natAdd d i) (1:ℝ)) := by
  intro E R
  let L : HChartSpace d →L[ℝ] (Fin (d+d) → ℝ) := LinearMap.toContinuousLinearMap {
    toFun z := Fin.append (fun i => (z i).re) (fun i => (z i).im)
    map_add' z w := by
      funext k
      cases k using Fin.addCases <;> simp only [Pi.add_apply,Fin.append_left,Fin.append_right,Complex.add_re,Complex.add_im]
    map_smul' c z := by
      funext k
      cases k using Fin.addCases <;> simp only [Pi.smul_apply,Fin.append_left,Fin.append_right,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,RingHom.id_apply,smul_eq_mul] <;> ring }
  have l (z : HChartSpace d) (i : Fin d) : L z (i.castAdd d) = (z i).re :=
    Fin.append_left (fun j : Fin d => (z j).re) (fun j : Fin d => (z j).im) i
  have r (z : HChartSpace d) (i : Fin d) : L z (Fin.natAdd d i) = (z i).im :=
    Fin.append_right (fun j : Fin d => (z j).re) (fun j : Fin d => (z j).im) i
  have ne (i j : Fin d) : i.castAdd d ≠ Fin.natAdd d j := by
    intro h
    have q := congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at q
    omega
  refine ⟨L,?_,?_,?_⟩
  · intro z
    funext i
    simp only [R,l,r]
    rw [mul_comm Complex.I,Complex.re_add_im]
  · intro i
    funext k
    cases k using Fin.addCases with
    | left j => rw [l]; by_cases e : j = i <;> simp only [Pi.single_apply,Pi.smul_apply,smul_eq_mul,ne,Ne.symm (ne _ _),Fin.castAdd_inj,Fin.natAdd_inj] <;> simp [e]
    | right j => rw [r]; by_cases e : j = i <;> simp only [Pi.single_apply,Pi.smul_apply,smul_eq_mul,ne,Ne.symm (ne _ _),Fin.castAdd_inj,Fin.natAdd_inj] <;> simp [e]
  · intro i
    funext k
    cases k using Fin.addCases with
    | left j => rw [l]; by_cases e : j = i <;> simp only [Pi.single_apply,Pi.smul_apply,smul_eq_mul,ne,Ne.symm (ne _ _),Fin.castAdd_inj,Fin.natAdd_inj] <;> simp [e]
    | right j => rw [r]; by_cases e : j = i <;> simp only [Pi.single_apply,Pi.smul_apply,smul_eq_mul,ne,Ne.symm (ne _ _),Fin.castAdd_inj,Fin.natAdd_inj] <;> simp [e]

lemma real_trace (d : ℕ) (f : HChartSpace d → ℝ) (t : HChartSpace d) :
    let E := Fin (d+d) → ℝ
    let R := fun (y : E) (i : Fin d) => (y (i.castAdd d) : ℂ) + Complex.I * (y (Fin.natAdd d i) : ℂ)
    let v := fun i : Fin d => (Pi.single i (1 : ℂ) : HChartSpace d)
    let w := fun i => Complex.I • v i
    let H := fderiv ℝ (fderiv ℝ f) t
    let e := fun i : Fin (d+d) => (Pi.single i (1:ℝ) : E)
    ∀ b : E → ℝ, ContDiff ℝ ∞ b → (fun y => f (t + R y)) =ᶠ[𝓝 (0:E)] b →
      (∑ i, (H (v i) (v i) + H (w i) (w i))) =
        ∑ i, fderiv ℝ (fderiv ℝ b) 0 (e i) (e i) := by
  intro E R v w H e b db h
  obtain ⟨L,inv,r,s⟩ := split_coordinates d
  have ht : Tendsto (fun x => L (x-t)) (𝓝 t) (𝓝 0) := by
    have hL : Continuous (fun x => L (x-t)) := by fun_prop
    simpa only [sub_self,map_zero] using hL.tendsto t
  have hb : f =ᶠ[𝓝 t] fun x => b (L (x-t)) := by
    filter_upwards [ht.eventually h] with x hx
    change f (t + R (L (x-t))) = b (L (x-t)) at hx
    have p : R (L (x-t)) = x-t := inv _
    simpa only [p,show t + (x-t) = x by abel] using hx
  rw [Finset.sum_add_distrib]
  conv_rhs => rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact (affine_hessian db L t hb (v i)).trans (by rw [show L (v i) = e (i.castAdd d) from r i])
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact (affine_hessian db L t hb (w i)).trans (by rw [show L (w i) = e (Fin.natAdd d i) from s i])

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro weak reg glue n d X hx hd W hw F hF
  obtain ⟨u,c,eq⟩ := weak n d X hx hd W hw F hF
  obtain ⟨a,da,reps⟩ := glue n d X hx hd W hw u (by
    intro U g h t ht p D v w e f inj norm
    obtain ⟨O,A,G,o,z,m,sA,sG,hA,_,_,tst⟩ := eq U g h t ht inj norm
    exact reg (d+d) _ O A G o z m sA sG hA tst)
  refine ⟨a,c,da,?_⟩
  intro U g h t ht p D v w e f inj norm H
  obtain ⟨O,A,G,o,z,m,sA,sG,hA,divZero,G0,tst⟩ := eq U g h t ht inj norm
  obtain ⟨b,db,⟨V,hv,ae⟩,germ⟩ := reps U g h t ht inj norm
  let E := Fin (d+d) → ℝ
  let R := fun (y : E) (i : Fin d) => (y (i.castAdd d) : ℂ) + Complex.I * (y (Fin.natAdd d i) : ℂ)
  let axis := fun i : Fin (d+d) => (Pi.single i (1:ℝ) : E)
  have ss := strong_zero axis A sA db sG hv ae (o.mem_nhds z) tst
  have nn := normalized_operator axis A sA hA db divZero
  have rr := real_trace d (a ∘ p) t b db germ
  have rz : R 0 = 0 := by funext i; simp [R,E]
  change G 0 = c - F (p (t + R 0)) at G0
  rw [rz,add_zero] at G0
  exact (congrArg (F (p t) + ·) (rr.trans (nn.symm.trans (ss.trans G0)))).trans (by abel)

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

end
