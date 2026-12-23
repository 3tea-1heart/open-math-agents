import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Calculus.ParametricIntegral

section

/-!
# Separate the rotation and scalar parts of the Kähler representative

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. I wrote the subsequent reductions on this path.

The three remaining tasks concern different operations on forms.
H1 finds a closed representative B of the same periods whose simultaneous
rotation on both arguments also has a closed representative R. In
degree two this amounts to separating the invariant and anti-invariant
parts. H2 is a scalar trace correction for any smooth two-form. It asks
for an invariant zero-period correction P so that B+P has constant
complex trace in every normalized chart. A potential solving a scalar
Poisson equation would give such a correction. H3 normalizes a single
projective frame at a point. No one of these statements requires a
simultaneous choice of the closed form and its conjugate dual.

I use B+P for the new representative. Its rotation is represented by
R+P. For trace b the dual is the sum of I times the conjugate of b
times the conjugated trace form, and (1-d) times the conjugate of R+P.
I verify its smooth tangential closedness, check the three blocks
including the mixed sign, and prove preservation of every period by
integrating on the chosen smooth extensions in the original model.

For the geometric background see Griffiths and Harris, Principles
of Algebraic Geometry, Chapter 0. The simplex evaluation and real-linear
postcomposition calculations adapt my previous work including chain
arguments based on @tharunekam.
https://github.com/William7743/open-math-agents/commit/67e5c790e49ed18862a4c36860e3dc8d88ce075a
https://github.com/William7743/open-math-agents/commit/06e84f06e5a8b2d38e4e2ee67d350798e6409f8a
https://github.com/William7743/open-math-agents/commit/acf482c2f0ec7224102b15180714f6a952bb5ec6
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

/-- A degree-two representative with closed simultaneous rotation. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let d := r+2
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ A : AmbientForm (HSpace n) 2, Z A →
    ∃ B R : AmbientForm (HSpace n) 2, Z B ∧ Z R ∧
      (∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z → period A z = period B z) ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        ∀ u v, R x ![D u,D v] = B x ![D (Complex.I • u),D (Complex.I • v)]

/-- Correct the trace by a closed invariant form with zero periods. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let d := r+2
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) → Z W →
    ∀ B : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ B →
    ∃ (P : AmbientForm (HSpace n) 2) (b : ℂ), Z P ∧
      (∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z → period P z = 0) ∧
      (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        ∀ u v, P x ![D u,D v] = P x ![D (Complex.I • u),D (Complex.I • v)]) ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        let e := fun i : Fin d => D (Pi.single i (1 : ℂ))
        let f := fun i : Fin d => D (Complex.I • (Pi.single i (1 : ℂ) : HChartSpace d))
        Injective D →
        (∀ i j, W x ![e i,e j] = 0 ∧ W x ![f i,f j] = 0 ∧
          W x ![e i,f j] = if i = j then Complex.I else 0) →
        ∑ i, (B+P) x ![e i,f i] = b

/-- Normalization of projective frames for the trace form. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) →
    ∀ x ∈ X, ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
        let D := fderiv ℝ (fun s => projPt (g s)) t
        let e := fun i : Fin d => D (Pi.single i (1 : ℂ))
        let f := fun i : Fin d => D (Complex.I • (Pi.single i (1 : ℂ) : HChartSpace d))
        projPt (g t) = x ∧ Injective D ∧
        (∀ i j, W x ![e i,e j] = 0 ∧ W x ![f i,f j] = 0 ∧
          W x ![e i,f j] = if i = j then Complex.I else 0)

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

open MeasureTheory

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
lemma period_plus {n j : ℕ} {z : Chain j (HSpace n)} (sz : IsSmoothChain z)
    {P Q : AmbientForm (HSpace n) j} (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) :
    period (P + Q) z = period P z + period Q z := by
  unfold period Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← mul_add]
  refine congrArg (fun u : ℂ => (z s:ℂ) * u) ?_
  have ss := sz s (Finsupp.mem_support_iff.mp hs)
  let g := simplexExtension s
  have dg : ContDiff ℝ ∞ g := by
    dsimp only [g]
    rw [simplexExtension,dif_pos ss]
    exact contDiff_infty.mpr ss.choose_spec.1
  let v (x) (i : Fin j) := fderiv ℝ g x (Pi.single i (1:ℝ))
  have dd : ContDiff ℝ ∞ (fderiv ℝ g) := dg.fderiv_right (by simp)
  have it {A : AmbientForm (HSpace n) j} (sa : ContDiff ℝ ∞ A) :
      IntegrableOn (fun x => A (g x) (v x)) (OMA.S_wp_hodge_conjecture.stdSimplex j) :=
    (eval_smooth (v:=v) (sa.comp dg) (fun _ => dd.clm_apply contDiff_const)).continuous.continuousOn.integrableOn_compact (compact_domain j)
  exact integral_add (it sp) (it sq)

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

lemma operations {n d : ℕ} (X : Set (HSpace n)) :
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    (∀ A B : AmbientForm (HSpace n) 2, Z A → Z B → Z (A+B)) ∧
    (∀ A : AmbientForm (HSpace n) 2, Z A → ∀ c : ℂ,
      ∃ B : AmbientForm (HSpace n) 2, Z B ∧ ∀ x v, B x v = c * star (A x v)) := by
  intro Z
  constructor
  · intro A B sa sb
    refine ⟨sa.1.add sb.1,?_⟩
    intro U g h t ht f v
    rw [extDeriv_add (sa.1.differentiable (by simp) _) (sb.1.differentiable (by simp) _),
      ContinuousAlternatingMap.add_apply,sa.2 _ _ h _ ht v,sb.2 _ _ h _ ht v,zero_add]
  intro A ha c
  let R : ℂ →L[ℝ] ℂ := c • Complex.conjCLE.toContinuousLinearMap
  let P := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (HSpace n) ℂ ℂ (Fin 2) R
  have sm : ContDiff ℝ ∞ (P ∘ A) := P.contDiff.comp ha.1
  refine ⟨P ∘ A,⟨sm,?_⟩,fun _ _ => rfl⟩
  intro U g h t ht f v
  let w := fun i => fderiv ℝ f t (v i)
  have e : extDeriv (P ∘ A) (f t) w = R (extDeriv A (f t) w) := by
    rw [extDeriv_apply (sm.differentiable (by simp) _),
      extDeriv_apply (ha.1.differentiable (by simp) _),map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    congr 1
    have s : Differentiable ℝ (fun y => A y (i.removeNth w)) :=
      (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ (i.removeNth w)).differentiable.comp
        (ha.1.differentiable (by simp))
    change fderiv ℝ (R ∘ (fun y => A y (i.removeNth w))) (f t) (w i) = _
    rw [fderiv_comp _ R.differentiableAt (s _),ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply]
  exact e.trans ((congrArg R (ha.2 _ _ h _ ht v)).trans (map_zero R))

lemma both_neg {n : ℕ} (A : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (u v : HSpace n) :
    A ![-u,-v] = A ![u,v] := by
  have e := A.map_smul_univ (fun _ => (-1:ℝ)) ![u,v]
  have t : (fun i => (-1:ℝ) • ![u,v] i) = ![-u,-v] := by
    funext i
    fin_cases i <;> simp
  simpa only [t,Fin.prod_univ_two,neg_mul_neg,one_mul,one_smul] using e

lemma turn {n : ℕ} (A : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (u v : HSpace n) :
    A ![v,-u] = A ![u,v] := by
  have e := A.map_smul_univ ![(1:ℝ),-1] ![v,u]
  have t : (fun i => ![(1:ℝ),-1] i • ![v,u] i) = ![v,-u] := by
    funext i
    fin_cases i <;> simp
  have s : A ![v,u] = -A ![u,v] := by
    have a : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
      ext i
      fin_cases i <;> simp
    rw [a]
    exact A.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)
  rw [← t,e,s,Fin.prod_univ_two]
  simp

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro split balance frames n r X hx hr d Z W form hw A ha
  obtain ⟨add,post⟩ := operations (d:=d) X
  obtain ⟨B,R,hb,hs,periods,rotation⟩ := split n r X hx hr A ha
  obtain ⟨P,b,hp,null,invariant,trace⟩ := balance n r X hx hr W form hw B hb.1
  let S := B+P
  let T := R+P
  obtain ⟨L,hl,el⟩ := post T (add R P hs hp) (-((d:ℂ)-1))
  obtain ⟨N,hn,en⟩ := post W hw (Complex.I * star b)
  refine ⟨S,N+L,add B P hb hp,add N L hn hl,?_,?_⟩
  · intro z hz
    exact (periods z hz).trans (by
      dsimp only [S]
      rw [period_plus hz.2.1 hb.1 hp.1,null z hz,add_zero])
  intro x mx
  obtain ⟨U,g,h,t,ht,pt,inj,norm⟩ := frames n d X hx (by dsimp [d]; omega) W form x mx
  refine ⟨U,g,h,t,ht,pt,inj,norm,?_⟩
  subst x
  let D := fderiv ℝ (fun t => projPt (g t)) t
  let l := fun i : Fin d => (Pi.single i (1:ℂ) : HChartSpace d)
  let e i := D (l i)
  let f i := D (Complex.I • l i)
  let y := projPt (g t)
  have tr : ∑ i, S y ![e i,f i] = b := trace U g h t ht inj norm
  have rot (u v : HChartSpace d) :
      T y ![D u,D v] = S y ![D (Complex.I • u),D (Complex.I • v)] := by
    exact congrArg₂ (· + ·) (rotation U g h t ht u v) (invariant U g h t ht u v)
  have jj (i) : D (Complex.I • Complex.I • l i) = -e i := by
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  intro i j
  have ex : T y ![e i,e j] = S y ![f i,f j] := rot _ _
  have ey : T y ![f i,f j] = S y ![e i,e j] := by
    exact (rot _ _).trans (by rw [jj,jj,both_neg])
  have em : T y ![e i,f j] = S y ![e j,f i] := by
    exact (rot _ _).trans (by rw [jj,turn])
  have fe (v) : (N+L) y v = (Complex.I * star b) * star (W y v) +
      (-((d:ℂ)-1)) * star (T y v) := congrArg₂ (· + ·) (en _ _) (el _ _)
  have nx : W y ![e i,e j] = 0 := (norm i j).1
  have ny : W y ![f i,f j] = 0 := (norm i j).2.1
  have nm : W y ![e i,f j] = if i = j then Complex.I else 0 := (norm i j).2.2
  refine ⟨?_,?_,?_⟩
  · rw [fe,nx,ex,star_zero,mul_zero,zero_add]
  · rw [fe,ny,ey,star_zero,mul_zero,zero_add]
  · rw [fe,nm,em,tr]
    by_cases h : i = j
    · simp only [if_pos h,Complex.star_def,Complex.conj_I]
      rw [mul_right_comm, mul_neg,Complex.I_mul_I,neg_neg,one_mul]
      ring
    · simp only [if_neg h,star_zero,mul_zero]
      ring

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

end
