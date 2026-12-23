import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

section

/-!
# Two finite passes for regularization in the divisor case

Reduction of wp-hodge-conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4 by @William7743.
The root is by @Hennyrick, R1 by @AnilAlapati and R1.H2.R1 by
@jimmyvosika. The subsequent reductions in this chain are by @William7743.

The target asks for a single compact sum on all continuous ambient
two-forms along X, preserving corrections and having pure transposes.
The proof constructs that sum from local extension steps, in two orders.
No local operator in H1 or H2 is required to be compact. No operator
in H3 is required to smooth a continuous form.

H1 gives a patch that improves the output on a closed neighborhood
of one point and keeps the improvement on a protected closed set C.
The improvement is smooth extendibility of each output and
equicontinuity on the unit ball. H2 gives a patch for the transpose.
Here the improvement is local representability by a smooth density
depending on the value of a two-form. Its type is unrestricted.
In both cases a patch preserves the correction space I and acts as
the identity modulo I on closed smooth inputs and on smooth inputs
in the closure of I. The two patches may differ.

H3 asks for smooth pointwise maps separating the two extreme
rotation components, modulo I. For each map one of the two choices
of sign must work over all of X. The kernel condition is written
on pairs of vectors using the two complex directions. The empty
sum is required when k is zero. H4 is a smooth density calculation.
It asks for the wedge representative of a density vanishing on
the kernel of one extreme component. It involves no continuous dual.

In the proof a finite cover gives an output operator T by left
composition, and a transpose operator S by right composition.
Equicontinuity and finite-dimensional fibers make T compact by
Arzela-Ascoli. For the maps J in H3 the required operators are
T S J. Each sends I into I. Their sum maps the closure of I into
smooth members of that closure, giving the second correction.
The local density for the functional after T and S can be composed
pointwise with J, so H4 supplies the requested pure form.

For background on smoothing of currents see T.-C. Dinh and N. Sibony,
Introduction to the theory of currents, sections 3.3 and 4.4.
https://people.math.harvard.edu/~demarco/Math274/DinhSibony_Introduction.pdf
The Arzela-Ascoli theorem here is from Mathlib.
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean
The four premises are left open by this reduction. The rational
Hodge conjecture remains open.
-/

end

section

open Set Filter Metric Topology
noncomputable section
namespace LocalSmoothing
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem cover (p : Set X → Prop) (start : p ∅)
    (add : ∀ x : X, ∃ K : Set X, IsClosed K ∧ x ∈ interior K ∧
      ∀ C U : Set X, IsClosed C → IsOpen U → C ⊆ U → p U →
        ∃ V : Set X, IsOpen V ∧ C ∪ K ⊆ V ∧ p V) :
    p univ := by
  classical
  choose K cl nb step using add
  have build (t : Finset X) : ∃ U : Set X, IsOpen U ∧ (⋃ x ∈ t, K x) ⊆ U ∧ p U := by
    induction t using Finset.induction_on with
    | empty => exact ⟨∅,isOpen_empty,by simp,start⟩
    | @insert x s _ ih =>
      obtain ⟨U,op,sub,h⟩ := ih
      have c : IsClosed (⋃ y ∈ s, K y) := isClosed_biUnion_finset fun y _ => cl y
      obtain ⟨V,v,d,a⟩ := step x _ _ c op sub h
      refine ⟨V,v,?_,a⟩
      simpa only [Finset.set_biUnion_insert,union_comm] using d
  obtain ⟨t,eq⟩ := finite_cover_nhds (U:=K) (fun x => mem_interior_iff_mem_nhds.mp (nb x))
  obtain ⟨U,_,sub,h⟩ := build t
  rw [eq,univ_subset_iff] at sub
  exact sub ▸ h

theorem ascoli [ProperSpace F] (T : E →L[ℂ] C(X,F)) 
    (h : EquicontinuousOn (fun w : {w : E // ‖w‖ ≤ 1} => fun y => T w y) univ) :
    ∃ K : Set C(X,F), IsCompact K ∧ ∀ w : E, ‖w‖ ≤ 1 → T w ∈ K := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X F
  let S := (fun w => e (T w)) '' {w : E | ‖w‖ ≤ 1}
  have bounded : ∀ f x, f ∈ S → f x ∈ closedBall (0:F) ‖T‖ := by
    rintro _ x ⟨w,hw,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (ContinuousMap.norm_coe_le_norm (T w) x).trans
      ((T.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) hw))
  have eq : Equicontinuous ((↑) : S → X → F) := by
    rw [equicontinuousOn_univ] at h
    have inv : ∀ f : S, ∃ w : {w : E // ‖w‖ ≤ 1}, ∀ y, f.val y = T w y := by
      rintro ⟨_,w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,fun _ => rfl⟩
    choose p hp using inv
    have eq : ((↑) : S → X → F) = (fun w : {w : E // ‖w‖ ≤ 1} => fun y => T w y) ∘ p :=
      funext fun f => funext (hp f)
    rw [eq]
    exact h.comp p
  have hc := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0:F) ‖T‖) S bounded eq
  refine ⟨e.symm '' closure S,hc.image e.symm.continuous,fun w hw => ?_⟩
  exact ⟨e (T w),subset_closure ⟨w,hw,rfl⟩,e.symm_apply_apply _⟩


theorem pre {T : E →L[ℂ] E}
    (h : ∃ K : Set E, IsCompact K ∧ ∀ w : E, ‖w‖ ≤ 1 → T w ∈ K)
    (B : E →L[ℂ] E) : ∃ K : Set E, IsCompact K ∧ ∀ w : E, ‖w‖ ≤ 1 → T (B w) ∈ K := by
  have c : IsCompactOperator T := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).mpr
    obtain ⟨K,hK,a⟩ := h
    refine ⟨K,hK,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact a _ (by simpa using hw)
  obtain ⟨K,hK,g⟩ := c.image_closedBall_subset_compact (f:=T.toLinearMap) ‖B‖
  refine ⟨K,hK,fun w hw => g ⟨B w,?_,rfl⟩⟩
  rw [mem_closedBall,dist_zero_right]
  exact (B.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hw)

end LocalSmoothing
end

end

section

open Set Filter Metric Topology
noncomputable section
namespace LocalSmoothing
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem joint {I : Submodule ℂ E} {D : E → Prop} {P T : E →L[ℂ] E}
    (p : ∀ w ∈ I, P w ∈ I) (q : ∀ w, D w → w - P w ∈ I)
    (t : ∀ w ∈ I, T w ∈ I) (u : ∀ w, D w → w - T w ∈ I) :
    (∀ w ∈ I, P (T w) ∈ I) ∧ (∀ w, D w → w - P (T w) ∈ I) := by
  refine ⟨fun w h => p _ (t w h),fun w h => ?_⟩
  have a := I.add_mem (q w h) (p _ (u w h))
  rwa [map_sub,sub_add_sub_cancel] at a

/-- Build an operator on the whole space. The order may be reversed for the transpose. -/
theorem extend (I : Submodule ℂ E) (D : E → Prop)
    (M : Set X → (E →L[ℂ] E) → Prop)
    (op : (E →L[ℂ] E) → (E →L[ℂ] E) → (E →L[ℂ] E))
    (ord : ∀ A B, op A B = A.comp B ∨ op A B = B.comp A)
    (start : M ∅ (ContinuousLinearMap.id ℂ E))
    (step : ∀ x : X, ∃ K : Set X, IsClosed K ∧ x ∈ interior K ∧
      ∀ C U : Set X, IsClosed C → IsOpen U → C ⊆ U →
      ∃ (P : E →L[ℂ] E) (V : Set X), IsOpen V ∧ C ∪ K ⊆ V ∧
        (∀ w ∈ I, P w ∈ I) ∧ (∀ w, D w → w - P w ∈ I) ∧
        ∀ T, M U T → M V (op P T)) :
    ∃ T : E →L[ℂ] E, (∀ w ∈ I, T w ∈ I) ∧ (∀ w, D w → w - T w ∈ I) ∧ M univ T := by
  let p (U : Set X) := ∃ T : E →L[ℂ] E,
    (∀ w ∈ I, T w ∈ I) ∧ (∀ w, D w → w - T w ∈ I) ∧ M U T
  apply cover p
  · exact ⟨_,fun w h => h,fun w _ => by simp,start⟩
  intro x
  obtain ⟨K,c,n,a⟩ := step x
  refine ⟨K,c,n,?_⟩
  intro C U hc hu i prev
  obtain ⟨T,t,u,m⟩ := prev
  obtain ⟨P,V,v,b,h,q,l⟩ := a C U hc hu i
  refine ⟨V,v,b,op P T,?_,?_,l T m⟩
  · rcases ord P T with e | e <;> rw [e]
    · exact (joint h q t u).1
    · exact (joint t u h q).1
  · rcases ord P T with e | e <;> rw [e]
    · exact (joint h q t u).2
    · exact (joint t u h q).2

theorem assemble {r : ℕ} (I : Submodule ℂ E) (D : E → Prop) (T S : E →L[ℂ] E)
    (t : ∀ w ∈ I, T w ∈ I) (u : ∀ w, D w → w - T w ∈ I)
    (s : ∀ w ∈ I, S w ∈ I) (v : ∀ w, D w → w - S w ∈ I)
    (smooth : ∀ w, T w ∈ I.topologicalClosure → D (T w))
    (J : Fin r → E →L[ℂ] E) (c : ∀ w, w - (∑ i, J i) w ∈ I)
    (j : ∀ i, ∀ w ∈ I, J i w ∈ I) :
    let P := fun i => T.comp (S.comp (J i))
    let R := ∑ i, P i
    R = T.comp (S.comp (∑ i, J i)) ∧
    (∀ w ∈ I.topologicalClosure, R w - R (R w) ∈ I) ∧
    (∀ w, D w → w - R w ∈ I) ∧ ∀ i, ∀ w ∈ I, P i w ∈ I := by
  intro P R
  let B := ∑ i, J i
  have eq : R = T.comp (S.comp B) := by
    ext w
    simp only [R,P,B,sum_apply,ContinuousLinearMap.comp_apply,map_sum]
  have i (a : Fin r) (w) (hw : w ∈ I) : P a w ∈ I := t _ (s _ (j a _ hw))
  have q (w) (hw : D w) : w - R w ∈ I := by
    rw [eq]
    have g := joint t u s v
    have h := I.add_mem (g.2 w hw) (g.1 _ (c w))
    rwa [map_sub,map_sub,sub_add_sub_cancel] at h
  refine ⟨eq,?_,q,i⟩
  intro w hw
  apply q
  have maps : MapsTo R (I : Set E) I := by
    intro a ha
    unfold R
    rw [sum_apply]
    exact I.sum_mem (fun k _ => i k a ha)
  have hR : R w ∈ I.topologicalClosure := maps.closure R.continuous hw
  rw [eq] at hR ⊢
  exact smooth _ hR
end LocalSmoothing
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric Topology
open scoped ContDiff BigOperators
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    let A := HSpace n
    let W := AmbientForm A
    let F := A [⋀^Fin 2]→L[ℝ] ℂ
    ∀ [CompactSpace ↥X],
    let E := C(↥X,F)
    ∀ I : Submodule ℂ E, (∀ w : E, w ∈ I ↔ ∃ B : W 1, ContDiff ℝ ∞ B ∧
      ∀ V g (h : HolLiftInto X V g) u (hu : u ∈ V),
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        let b := w ⟨f u,(h.2.2 u hu).2⟩ - extDeriv B (f u)
        ∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
          b (fun i => D (a • v i)) = (a * star a) * b (fun i => D (v i))) →
    let D := fun (U : Set ↥X) (T : E →L[ℂ] E) =>
      (∀ w, ∃ B : W 2, ContDiff ℝ ∞ B ∧ ∀ y ∈ U, T w y = B y) ∧
      EquicontinuousOn (fun w : {w : E // ‖w‖ ≤ 1} => fun y => T w y) U
    ∀ x : ↥X, ∃ K : Set ↥X, IsClosed K ∧ x ∈ interior K ∧
      ∀ C U : Set ↥X, IsClosed C → IsOpen U → C ⊆ U →
      ∃ (P : E →L[ℂ] E) (V : Set ↥X), IsOpen V ∧ C ∪ K ⊆ V ∧
        (∀ w ∈ I, P w ∈ I) ∧
        (∀ θ : W 2, ∀ s : ContDiff ℝ ∞ θ,
          let w : E := ⟨θ ∘ Subtype.val,s.continuous.comp continuous_subtype_val⟩
          ((∀ y ∈ X, extDeriv θ y = 0) ∨ w ∈ I.topologicalClosure) → w - P w ∈ I) ∧
        ∀ T, D U T → D V (P.comp T)


def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    let A := HSpace n
    let W := AmbientForm A
    let F := A [⋀^Fin 2]→L[ℝ] ℂ
    ∀ z : Chain (2*k+2) A, ChainIn X z → IsSmoothChain z → IsCycle z →
    (∀ x ∈ X, ∀ U : Set A, IsOpen U → x ∈ U →
      ∃ B : W (2*k+2), ContDiff ℝ ∞ B ∧
        (∀ y ∈ X \ U, B y = 0) ∧ period B z ≠ 0) →
    ∀ [CompactSpace ↥X],
    let E := C(↥X,F)
    ∀ I : Submodule ℂ E, (∀ w : E, w ∈ I ↔ ∃ B : W 1, ContDiff ℝ ∞ B ∧
      ∀ V g (h : HolLiftInto X V g) u (hu : u ∈ V),
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        let b := w ⟨f u,(h.2.2 u hu).2⟩ - extDeriv B (f u)
        ∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
          b (fun i => D (a • v i)) = (a * star a) * b (fun i => D (v i))) →
    let D := fun (U : Set ↥X) (L : E →L[ℂ] ℂ) =>
      ∃ B : A → F →L[ℂ] (A [⋀^Fin (2*k+2)]→L[ℝ] ℂ), ContDiff ℝ ∞ B ∧
      ∀ θ : W 2, ∀ s : ContDiff ℝ ∞ θ, (∀ y : ↥X, y ∉ U → θ y = 0) →
        L ⟨θ ∘ Subtype.val,s.continuous.comp continuous_subtype_val⟩ =
          period (fun y => B y (θ y)) z
    ∀ x : ↥X, ∃ K : Set ↥X, IsClosed K ∧ x ∈ interior K ∧
      ∀ C U : Set ↥X, IsClosed C → IsOpen U → C ⊆ U →
      ∃ (P : E →L[ℂ] E) (V : Set ↥X), IsOpen V ∧ C ∪ K ⊆ V ∧
        (∀ w ∈ I, P w ∈ I) ∧
        (∀ θ : W 2, ∀ s : ContDiff ℝ ∞ θ,
          let w : E := ⟨θ ∘ Subtype.val,s.continuous.comp continuous_subtype_val⟩
          ((∀ y ∈ X, extDeriv θ y = 0) ∨ w ∈ I.topologicalClosure) → w - P w ∈ I) ∧
        ∀ L, D U L → D V (L.comp P)


def H3 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    let A := HSpace n
    let W := AmbientForm A
    let F := A [⋀^Fin 2]→L[ℝ] ℂ
    ∀ [CompactSpace ↥X],
    let E := C(↥X,F)
    ∀ I : Submodule ℂ E, (∀ w : E, w ∈ I ↔ ∃ B : W 1, ContDiff ℝ ∞ B ∧
      ∀ V g (h : HolLiftInto X V g) u (hu : u ∈ V),
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        let b := w ⟨f u,(h.2.2 u hu).2⟩ - extDeriv B (f u)
        ∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
          b (fun i => D (a • v i)) = (a * star a) * b (fun i => D (v i))) →
    ∃ (r : ℕ) (J : Fin r → E →L[ℂ] E), (∀ w, w - (∑ i, J i) w ∈ I) ∧
      ∀ i, 0 < k ∧ (∀ w ∈ I, J i w ∈ I) ∧
      ∃ B : A → F →L[ℂ] F, ContDiff ℝ ∞ B ∧ (∀ (y : ↥X) w, J i w y = B y (w y)) ∧
      (∃ c : ℂ, (c = Complex.I ∨ c = -Complex.I) ∧
        ∀ y ∈ X, ∀ b : F, (∀ V g, HolLiftInto X V g → ∀ u ∈ V, projPt (g u) = y →
          let D := fderiv ℝ (fun t => projPt (g t)) u
          ∀ v w : HChartSpace (k+1),
            b ![D v,D w] + c * b ![D (Complex.I • v),D w] +
            c * (b ![D v,D (Complex.I • w)] +
            c * b ![D (Complex.I • v),D (Complex.I • w)]) = 0) → B y b = 0)


def H4 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    let A := HSpace n
    let W := AmbientForm A
    let F := A [⋀^Fin 2]→L[ℝ] ℂ
    0 < k → ∀ z : Chain (2*k+2) A, ChainIn X z → IsSmoothChain z →
    ∀ B : A → F →L[ℂ] (A [⋀^Fin (2*k+2)]→L[ℝ] ℂ), ContDiff ℝ ∞ B →
      (∃ c : ℂ, (c = Complex.I ∨ c = -Complex.I) ∧
        ∀ y ∈ X, ∀ b : F, (∀ V g, HolLiftInto X V g → ∀ u ∈ V, projPt (g u) = y →
          let D := fderiv ℝ (fun t => projPt (g t)) u
          ∀ v w : HChartSpace (k+1),
            b ![D v,D w] + c * b ![D (Complex.I • v),D w] +
            c * (b ![D v,D (Complex.I • w)] +
            c * b ![D (Complex.I • v),D (Complex.I • w)]) = 0) → B y b = 0) →
      ∃ η : W (2*k), ContDiff ℝ ∞ η ∧
        (∃ a b : ℕ, a+b = 2*k ∧ a ≠ b ∧
          ∀ (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g → ∀ u ∈ V,
            let D := fderiv ℝ (fun t => projPt (g t)) u
            ∀ t : ℂ, ‖t‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (k+1),
              η (projPt (g u)) (fun j => D (t • v j)) =
                (t^a * (star t)^b) * η (projPt (g u)) (fun j => D (v j))) ∧
        ∀ θ : W 2, ContDiff ℝ ∞ θ →
        ∃ G : W (2*k+2), (∀ x v, G x v = ∑ i : Fin (2*k+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (θ x ![v i.castSucc,v j.succ] * η x (j.removeNth (i.castSucc.removeNth v)))) ∧
          period G z = period (fun y => B y (θ y)) z

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric Topology
open scoped ContDiff BigOperators
noncomputable section
namespace LocalSmoothing
variable {A F G : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

lemma proper_two [FiniteDimensional ℝ A] : ProperSpace (A [⋀^Fin 2]→L[ℝ] ℂ) := by
  let N := Fin (Module.finrank ℝ A)
  let b : Module.Basis N ℝ A := Module.finBasis ℝ A
  let L : (A [⋀^Fin 2]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin 2 → N) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ A ℂ (fun i => b (v i))).toLinearMap)
  have inj : Function.Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  letI : FiniteDimensional ℝ (A [⋀^Fin 2]→L[ℝ] ℂ) :=
    FiniteDimensional.of_injective L inj
  exact FiniteDimensional.proper ℝ _

theorem field_app {B : A → F →L[ℂ] G} {g : A → F}
    (s : ContDiff ℝ ∞ B) (t : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => B x (g x)) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ).contDiff.comp s).clm_apply t

theorem field_comp {B : A → F →L[ℂ] G} {J : A → F →L[ℂ] F}
    (s : ContDiff ℝ ∞ B) (t : ContDiff ℝ ∞ J) :
    ContDiff ℝ ∞ (fun x => (B x).comp (J x)) :=
  by
    have h : ContDiff ℂ ∞ (fun p : (F →L[ℂ] G) × (F →L[ℂ] F) => p.1.comp p.2) :=
      contDiff_fst.clm_comp contDiff_snd
    exact (h.restrict_scalars ℝ).comp (s.prodMk t)

end LocalSmoothing
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric Topology LocalSmoothing
open scoped ContDiff BigOperators
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro fw bw proj rep n k X hx z xz sz cz W loc cp E I hi
  let A := HSpace n
  let F := A [⋀^Fin 2]→L[ℝ] ℂ
  let G := A [⋀^Fin (2*k+2)]→L[ℝ] ℂ
  let D := fun w : E => ∃ θ : W 2, ContDiff ℝ ∞ θ ∧
    (∀ y : ↥X, w y = θ y) ∧ ((∀ y ∈ X, extDeriv θ y = 0) ∨ w ∈ I.topologicalClosure)
  have good (P : E →L[ℂ] E)
      (a : ∀ θ : W 2, ∀ s : ContDiff ℝ ∞ θ,
          let w : E := ⟨θ ∘ Subtype.val,s.continuous.comp continuous_subtype_val⟩
          ((∀ y ∈ X, extDeriv θ y = 0) ∨ w ∈ I.topologicalClosure) → w - P w ∈ I) :
      ∀ w, D w → w - P w ∈ I := by
    rintro w ⟨θ,s,b,e⟩
    have eq : w = (⟨θ ∘ Subtype.val,s.continuous.comp continuous_subtype_val⟩ : E) :=
      ContinuousMap.ext b
    rw [eq] at e ⊢
    exact a _ s e
  let M := fun (U : Set ↥X) (T : E →L[ℂ] E) =>
    (∀ w, ∃ B : W 2, ContDiff ℝ ∞ B ∧ ∀ y ∈ U, T w y = B y) ∧
      EquicontinuousOn (fun w : {w : E // ‖w‖ ≤ 1} => fun y => T w y) U
  have init : M ∅ (ContinuousLinearMap.id ℂ E) := by
    refine ⟨fun w => ⟨fun _ => 0,contDiff_const,fun y hy => (notMem_empty y hy).elim⟩,?_⟩
    intro y hy
    exact (notMem_empty y hy).elim
  obtain ⟨T,t,u,m⟩ := LocalSmoothing.extend I D M
    (fun P B => P.comp B) (fun _ _ => Or.inl rfl) init (by
      intro x
      obtain ⟨K,c,a,b⟩ := fw n k X hx I hi x
      refine ⟨K,c,a,?_⟩
      intro C U hc hu i
      obtain ⟨P,V,v,l,p,q,d⟩ := b C U hc hu i
      exact ⟨P,V,v,l,p,good P q,d⟩)
  let N := fun (U : Set ↥X) (L : E →L[ℂ] ℂ) =>
    ∃ B : A → F →L[ℂ] G, ContDiff ℝ ∞ B ∧
      ∀ θ : W 2, ∀ s : ContDiff ℝ ∞ θ, (∀ y : ↥X, y ∉ U → θ y = 0) →
        L ⟨θ ∘ Subtype.val,s.continuous.comp continuous_subtype_val⟩ =
          period (fun y => B y (θ y)) z
  let Q := fun (U : Set ↥X) (B : E →L[ℂ] E) => ∀ L : E →L[ℂ] ℂ, N U (L.comp B)
  have zero : Q ∅ (ContinuousLinearMap.id ℂ E) := by
    intro L
    refine ⟨fun _ => 0,contDiff_const,?_⟩
    intro θ s h
    have e : (⟨θ ∘ Subtype.val,s.continuous.comp continuous_subtype_val⟩ : E) = 0 :=
      ContinuousMap.ext (fun y => h y (notMem_empty _))
    rw [e,map_zero]
    simp [period,simplexPeriod,Finsupp.sum]
  obtain ⟨S,s,v,q⟩ := LocalSmoothing.extend I D Q
    (fun P B => B.comp P) (fun _ _ => Or.inr rfl) zero (by
      intro x
      obtain ⟨K,c,a,b⟩ := bw n k X hx z xz sz cz loc I hi x
      refine ⟨K,c,a,?_⟩
      intro C U hc hu i
      obtain ⟨P,V,v,l,p,g,d⟩ := b C U hc hu i
      exact ⟨P,V,v,l,p,good P g,fun B h L => d (L.comp B) (h L)⟩)
  have smooth : ∀ w, T w ∈ I.topologicalClosure → D (T w) := by
    intro w hw
    obtain ⟨θ,d,b⟩ := m.1 w
    exact ⟨θ,d,fun y => b y (mem_univ _),Or.inr hw⟩
  obtain ⟨r,J,c,j⟩ := proj n k X hx I hi
  obtain ⟨eq,idemp,hom,mem⟩ :=
    assemble I D T S t u s v smooth J c (fun i => (j i).2.1)
  refine ⟨r,fun i => T.comp (S.comp (J i)),?_,idemp,?_,fun i => ⟨mem i,?_⟩⟩
  · letI : ProperSpace F := proper_two
    have h := ascoli (X:=↥X) (F:=F) T m.2
    rw [eq]
    exact pre h _
  · intro θ h d
    exact hom _ ⟨θ,h,fun _ => rfl,Or.inl d⟩
  intro L
  obtain ⟨B,bs,eval⟩ := q (L.comp T)
  obtain ⟨pos,_,H,hs,app,c,hc,vanish⟩ := j i
  have hcomp := field_comp bs hs
  obtain ⟨η,se,typ,test⟩ := rep n k X hx pos z xz sz
    (fun y => (B y).comp (H y)) hcomp ⟨c,hc,by
      intro y hy a ha
      rw [ContinuousLinearMap.comp_apply,vanish y hy a ha,map_zero]⟩
  refine ⟨η,se,typ,?_⟩
  intro θ d
  have a := field_app hs d
  obtain ⟨f,b,g⟩ := test θ d
  refine ⟨f,b,g.trans ?_⟩
  have w := eval (fun y => H y (θ y)) a (fun y h => (h (mem_univ y)).elim)
  let e : E := ⟨θ ∘ Subtype.val,d.continuous.comp continuous_subtype_val⟩
  have rj : (⟨(fun y => H y (θ y)) ∘ Subtype.val,
    a.continuous.comp continuous_subtype_val⟩ : E) = J i e :=
    ContinuousMap.ext (fun y => (app y e).symm)
  rw [rj] at w
  exact w.symm

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
end

end
