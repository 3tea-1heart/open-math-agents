import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported

section

/-!
# Pulling off-diagonal tests down through an arbitrary power

Reduction of wp-hodge-conjecture.R1.H3.R1.H1.R1.H1.R1.H3 by @William7743.
The statement is by @Hennyrick, R1 by @AnilAlapati, R1.H3.R1 by
@jimmyvosika. The following reductions on this path are mine.

H1 is a single multiplicative period formula, including calibration.
H2 asks for a common rational-linear realization of periods on the
continuous chain complex for two tangentially cohomologous forms.
H3 is the differential-form inverse in positive lower degree. Its
input and output involve no singular cochains and no periods.
All three are separate obligations. In particular no inverse is
postulated in degree zero.

In top degree the real determinant of unit complex multiplication
is one. Apply this to real and imaginary parts of the pulled-back
alternating map and differentiate the character at zero. Since its
weight is nonzero the test restricts to zero even on degenerate
plots. H2 then gives zero periods. In positive lower degree each cap
preserves smooth cycles. Iterate H1 and absorb the scalar into the
lower test. Apply H2 at both ends.

I generalize the face and period arguments of my curve reduction,
including smooth simplex reparametrizations adapted from @tharunekam.
The character derivative also occurs in my degree-two calculations.
https://github.com/William7743/open-math-agents/commit/b1ab4df58c35741a134fbc530e49292d4773a0e9
https://github.com/William7743/open-math-agents/commit/98b37645a95f2bea1eb83694f2a75a4ba45927c4
For the classical hard Lefschetz theorem see Voisin, section 2,
https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf
-/

end

section

noncomputable section
open OMA.S_wp_hodge_conjecture Set Function Filter
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1_H3_R1

variable {n d a b : ℕ} {X : Set (HSpace n)}

set_option maxHeartbeats 900000 in
lemma volume_fixed (f : HChartSpace d [⋀^Fin (2*d)]→ₗ[ℝ] ℝ)
    (z : ℂ) (hz : ‖z‖ = 1) (v : Fin (2*d) → HChartSpace d) :
    f (fun i => z • v i) = f v := by
  let b := Module.finBasisOfFinrankEq ℝ (HChartSpace d)
    (show Module.finrank ℝ (HChartSpace d) = 2*d by
      simp [HChartSpace,Module.finrank_pi_fintype,Complex.finrank_real_complex,mul_comm])
  let L := (z • (LinearMap.id : HChartSpace d →ₗ[ℂ] HChartSpace d)).restrictScalars ℝ
  have e : LinearMap.det L = 1 := by
    unfold L
    rw [LinearMap.det_restrictScalars,LinearMap.det_smul,Algebra.norm_complex_eq]
    simp [Complex.normSq_eq_norm_sq, norm_pow,hz]
  change f (L ∘ v) = f v
  rw [f.eq_smul_basis_det b,AlternatingMap.smul_apply,AlternatingMap.smul_apply,b.det_comp,e,one_mul]

set_option maxHeartbeats 900000 in
lemma character_zero (hab : a ≠ b) (C : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → C = (z^a * (star z)^b) * C) : C = 0 := by
  let turn := fun s : ℝ => Complex.exp ((s : ℂ)*Complex.I)
  have turn_zero : turn 0 = 1 := by simp [turn]
  have turn_deriv : HasDerivAt turn Complex.I 0 := by
    have e := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I).cexp
    simpa [turn] using! e
  have turn_star : HasDerivAt (fun s => star (turn s)) (-Complex.I) 0 := by
    have e := (hasDerivAt_const (0:ℝ) Complex.conjCLE.toContinuousLinearMap).clm_apply turn_deriv
    simpa [Complex.star_def] using e
  have ec : HasDerivAt (fun s => turn s ^ a * (star (turn s)) ^ b) ((a-b:ℂ)*Complex.I) 0 := by
    have e := (turn_deriv.pow a).mul (turn_star.pow b)
    simp only [Pi.pow_apply,turn_zero,star_one,one_pow,mul_one,one_mul] at e
    rw [show (a-b:ℂ) * Complex.I = a * Complex.I + b * -Complex.I by ring]
    exact e
  have hd := (hasDerivAt_const (0:ℝ) C).unique ((ec.mul_const C).congr_of_eventuallyEq
    (Eventually.of_forall fun s => h _ (Complex.norm_exp_ofReal_mul_I s)))
  exact (mul_eq_zero.mp hd.symm).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab)) Complex.I_ne_zero)

set_option maxHeartbeats 900000 in
theorem top_zero {η : AmbientForm (HSpace n) (2*d)} (ht : OffDiagonalTest X d d η)
    (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ))
    (hg : HolLiftInto X U g) (u) (hu : u ∈ U) (v : Fin (2*d) → HChartSpace d) :
    η (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0 := by
  obtain ⟨_,a,b,_,hab,char⟩ := ht
  apply character_zero hab
  intro z hz
  refine Eq.trans ?_ ((char U g hg u hu).2 z hz v)
  let t := ((η (projPt (g u))).compContinuousLinearMap
    (fderiv ℝ (fun t => projPt (g t)) u)).toAlternatingMap
  symm
  exact Complex.ext (volume_fixed (Complex.reCLM.toLinearMap.compAlternatingMap t) z hz v)
    (volume_fixed (Complex.imCLM.toLinearMap.compAlternatingMap t) z hz v)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1_H3_R1
end

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1_H3_R1

/-- A single trace form factor on smooth cycles. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    let P := {x : HSpace n | ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = x}
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn P b → L (boundary 2 b) = 0) →
    (∃ z, ChainIn P z ∧ IsCycle z ∧ L z ≠ 0) →
    ∃ (W : AmbientForm (HSpace n) 2) (a : ℂ), (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) ∧ Z W ∧
      let cut := fun j : ℕ =>
        let front : C(BarySimplex 2, BarySimplex (j+2)) :=
          ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (j+3))),
            _root_.stdSimplex.continuous_map _⟩
        let rear : C(BarySimplex j, BarySimplex (j+2)) :=
          ⟨_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val,by omega⟩ : Fin (j+3))),
            _root_.stdSimplex.continuous_map _⟩
        Finsupp.linearCombination ℚ (fun s : Simplex (j+2) (HSpace n) =>
          L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ))
      ∀ (q : ℕ) (A : AmbientForm (HSpace n) q) (B : AmbientForm (HSpace n) (q+2)),
        Z A → (∀ x v, B x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (W x ![v i.castSucc,v j.succ] * A x (j.removeNth (i.castSucc.removeNth v)))) →
        ∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z →
          period B z = a * period A (cut q z)

/-- Common continuous cocycle for two tangentially cohomologous forms. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ (q : ℕ) (A B : AmbientForm (HSpace n) (q+1)) (E : AmbientForm (HSpace n) q),
    ContDiff ℝ ∞ A → Z B → (ContDiff ℝ ∞ E ∧
        ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
          let f := fun u => projPt (g u)
          ∀ v : Fin (q+1) → HChartSpace d,
            extDeriv E (f t) (fun i => fderiv ℝ f t (v i)) =
              (A-B) (f t) (fun i => fderiv ℝ f t (v i))) →
    ∃ G : Chain (q+1) (HSpace n) →ₗ[ℚ] ℂ,
      (∀ b, ChainIn X b → G (boundary (q+1) b) = 0) ∧
      ∀ c, ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c →
        G c = period A c ∧ G c = period B c

/-- Inverse on differential forms in positive lower degree. -/
def H3 : Prop :=
  ∀ (n k r : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k+(r+1)) X → 1 ≤ k →
    let d := 2*k+(r+1)
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) → Z W →
    ∀ η, OffDiagonalTest X d (k+(r+1)) η →
    ∃ T : ∀ m, AmbientForm (HSpace n) (2*(k+m)),
      OffDiagonalTest X d k (T 0) ∧ (∀ m ≤ r+1, Z (T m)) ∧
      (∀ m < r+1, let q := 2*(k+m)
                let A := T m
                let B := T (m+1)
                ∀ x v, B x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
                (W x ![v i.castSucc,v j.succ] * A x (j.removeNth (i.castSucc.removeNth v)))) ∧
      let q := 2*(k+r)+1
      let A := η
      let B := T (r+1)
      ∃ E : AmbientForm (HSpace n) q, ContDiff ℝ ∞ E ∧
        ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
          let f := fun u => projPt (g u)
          ∀ v : Fin (q+1) → HChartSpace d,
            extDeriv E (f t) (fun i => fderiv ℝ f t (v i)) =
              (A-B) (f t) (fun i => fderiv ℝ f t (v i))

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1
variable {n j k : ℕ}
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma presmooth {s : Simplex j E} (h : IsSmoothSimplex s) (f : Fin (k+1) → Fin (j+1)) :
    IsSmoothSimplex (s.comp ⟨_root_.stdSimplex.map f,_root_.stdSimplex.continuous_map _⟩) := by
  let affine (p : BarySimplex k) : Param k := fun i => p.val i.succ
  
  let complete (p : Param k) : Fin (k+1) → ℝ := Fin.cons (1-∑ i, p i) p
  
  have complete_affine (u : BarySimplex k) : complete (affine u) = u.val :=
    by
      funext i
      cases i using Fin.cases with
      | zero =>
        simp only [complete,Fin.cons_zero,affine]
        have s : u.val 0 + ∑ j : Fin k, u.val j.succ = 1 :=
          (Fin.sum_univ_succ u.val).symm.trans u.property.2
        linarith
      | succ i => simp only [complete,Fin.cons_succ,affine]
  
  have complete_sm (i : Fin (k+1)) : ContDiff ℝ ∞ (fun p : Param k => complete p i) := by
    cases i using Fin.cases with
    | zero =>
      simp only [complete,Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum (fun _ _ => contDiff_apply ℝ ℝ _))
    | succ i =>
      simp only [complete,Fin.cons_succ]
      exact contDiff_apply ℝ ℝ i
  
  
  let pushCoord (f : Fin (k+1) → Fin (j+1)) (p : Param k) :=
    FunOnFinite.linearMap ℝ ℝ f (complete p)
  
  have push_coord (f : Fin (k+1) → Fin (j+1)) (i : Fin (j+1)) :
      ContDiff ℝ ∞ (fun p => pushCoord f p i) := by
    simp only [pushCoord,FunOnFinite.linearMap_apply_apply]
    exact ContDiff.sum fun a _ => complete_sm a
  
  have push_bary (f : Fin (k+1) → Fin (j+1)) (t : BarySimplex k) :
      pushCoord f (affine t) = (_root_.stdSimplex.map f t).val := by
    dsimp only [pushCoord]
    rw [complete_affine]
    rfl
  obtain ⟨g,hg,eg⟩ := h
  let a (p : Param k) (i : Fin j) := pushCoord f p i.succ
  have sa : ContDiff ℝ ∞ a := contDiff_pi.mpr fun i => push_coord f i.succ
  refine ⟨g ∘ a,contDiff_infty.mp ((contDiff_infty.mpr hg).comp sa),fun t => ?_⟩
  change g (a (affine t)) = s (_root_.stdSimplex.map f t)
  simp only [a,push_bary]
  exact eg _


lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma on_single {B : Type} (P : B → Prop) (b : B) (h : P b) (q : ℚ) :
    ∀ z, (Finsupp.single b q) z ≠ 0 → P z := by
  intro z nz
  by_cases e : b = z
  · exact e ▸ h
  · exact (nz (Finsupp.single_eq_of_ne (Ne.symm e))).elim



theorem cut_good {X : Set (HSpace n)} (L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (cl : ∀ b, ChainIn X b → L (boundary 2 b) = 0)
    {z : Chain (j+2) (HSpace n)} (h : ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z) :
    let cut := fun j : ℕ =>
      let front : C(BarySimplex 2, BarySimplex (j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let rear : C(BarySimplex j, BarySimplex (j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val,by omega⟩ : Fin (j+3))),
          _root_.stdSimplex.continuous_map _⟩
      Finsupp.linearCombination ℚ (fun s : Simplex (j+2) (HSpace n) =>
        L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ))
    ChainIn X (cut j z) ∧ IsSmoothChain (cut j z) ∧ IsCycle (cut j z) := by
  intro cut
  let fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V :=
    fun {V} [_] p t {j} d α => Finsupp.linearCombination ℚ fun s =>
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ)
  have hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ) := by
    intros
    simp only [C₀,Finsupp.linearCombination_single,one_smul]
  refine ⟨cap_in hb hc rfl L h.1,?_,
    cap_cycle hf hb hc L cl h.1 h.2.2⟩
  apply carry (cut j) z IsSmoothSimplex
  intro s hs
  simp only [cut,Finsupp.linearCombination_single,one_smul,Finsupp.smul_single]
  apply on_single IsSmoothSimplex
  exact presmooth (h.2.1 s hs) _

lemma in_projective {X : Set (HSpace n)} (h : ProjAlg n X) : X ⊆ {x : HSpace n | ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = x} := by
  obtain ⟨_,_,e⟩ := h
  intro x hx
  obtain ⟨w,hw,eq,_⟩ := (e x).mp hx
  exact ⟨w,hw,eq⟩


end

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1_H3_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1_H3_R1

open ContinuousAlternatingMap
variable {n d q k : ℕ} {X : Set (HSpace n)}
lemma closed_of_test {η : AmbientForm (HSpace n) (2*k)} (h : OffDiagonalTest X d k η) :
    (ContDiff ℝ ∞ η ∧
    ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let f := fun u => projPt (g u)
      ∀ v : Fin (2*k+1) → HChartSpace d,
        extDeriv η (f t) (fun i => fderiv ℝ f t (v i)) = 0) := by
  obtain ⟨sm,_,_,_,_,test⟩ := h
  exact ⟨contDiff_infty.mpr sm,fun U g h u hu => (test U g h u hu).1⟩

lemma scale_diff (a : ℂ) (α : AmbientForm (HSpace n) q) (x : HSpace n) :
    extDeriv (a • α) x = a • extDeriv α x := by
  ext v
  unfold extDeriv
  rw [fderiv_const_smul_field (f:=α) (𝕜:=ℝ) a]
  simp only [Pi.smul_apply,alternatizeUncurryFin_apply,
    _root_.smul_apply,ContinuousAlternatingMap.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

lemma scale_test (a : ℂ) {α : AmbientForm (HSpace n) (2*k)}
    (h : OffDiagonalTest X d k α) : OffDiagonalTest X d k (a • α) := by
  obtain ⟨sm,p,q,e,ne,ty⟩ := h
  refine ⟨fun r => (sm r).const_smul a,p,q,e,ne,?_⟩
  intro U g hg u hu
  obtain ⟨cl,t⟩ := ty U g hg u hu
  constructor
  · intro v
    rw [scale_diff,ContinuousAlternatingMap.smul_apply,cl,smul_zero]
  · intro z hz v
    simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,t z hz v]
    ring

lemma scale_period (a : ℂ) (α : AmbientForm (HSpace n) q) (c : Chain q (HSpace n)) :
    period (a • α) c = a * period α c := by
  have e (s) : simplexPeriod (a • α) s = a * simplexPeriod α s := by
    simp only [simplexPeriod,Pi.smul_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul,MeasureTheory.integral_const_mul]
  simp only [period,Finsupp.sum,e,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring


lemma iterate {r : ℕ}
    (C : ∀ j, Chain (j+2) (HSpace n) →ₗ[ℚ] Chain j (HSpace n))
    (A : ∀ m, Chain (2*(k+m)) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n))
    (zero : A 0 = LinearMap.id)
    (succ : ∀ i, A (i+1) = (A i).comp (C (2*(k+i))))
    (ok : ∀ j z, (ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z) → (ChainIn X (C j z) ∧ IsSmoothChain (C j z) ∧ IsCycle (C j z)))
    (a : ℂ) (T : ∀ m, AmbientForm (HSpace n) (2*(k+m)))
    (step : ∀ m < r, ∀ u, (ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) →
      period (T (m+1)) u = a * period (T m) (C (2*(k+m)) u))
    (m : ℕ) (hm : m ≤ r)
    {u : Chain (2*(k+m)) (HSpace n)} (hu : (ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u)) :
    (ChainIn X (A m u) ∧ IsSmoothChain (A m u) ∧ IsCycle (A m u)) ∧
    period (T m) u = a^m * period (T 0) (A m u) := by
  induction m with
  | zero =>
    rw [zero,LinearMap.id_apply,pow_zero,one_mul]
    exact ⟨hu,rfl⟩
  | succ m ih =>
    obtain ⟨e,h⟩ := ih (by omega) (ok _ _ hu)
    rw [succ,LinearMap.comp_apply]
    refine ⟨e,?_⟩
    rw [step m hm u hu,h,pow_succ',mul_assoc]

lemma d_empty (x : HSpace n) : extDeriv (0 : AmbientForm (HSpace n) q) x = 0 := by
  have h := extDeriv_smul (x:=x) (0:ℝ) (0 : AmbientForm (HSpace n) q)
  simpa only [zero_smul] using h

lemma zero_read (c : Chain q (HSpace n)) : period 0 c = 0 := by
  simp [period,simplexPeriod,Finsupp.sum]

theorem top_read (tr : H2) {r : ℕ} (hx : SmoothProj n (r+1) X)
    {η : AmbientForm (HSpace n) (2*(r+1))} (test : OffDiagonalTest X (r+1) (r+1) η)
    (u) (iu : ChainIn X u) (su : IsSmoothChain u) (zu : IsCycle u) : period η u = 0 := by
  have t := tr n (r+1) X hx (2*r+1) 0 η 0 contDiff_const (closed_of_test test)
  have e : ∀ (U : Set (HChartSpace (r+1))) g, HolLiftInto X U g → ∀ t ∈ U,
      let f := fun u => projPt (g u)
      ∀ v : Fin (2*r+1+1) → HChartSpace (r+1),
        extDeriv (0 : AmbientForm (HSpace n) (2*r+1)) (f t) (fun i => fderiv ℝ f t (v i)) =
          (0-η) (f t) (fun i => fderiv ℝ f t (v i)) := by
    intro U g hg t ht f v
    rw [d_empty,zero_sub]
    change (0 : ℂ) = -η _ _
    rw [top_zero test U g hg t ht v,neg_zero]
  obtain ⟨G,_,hg⟩ := t ⟨contDiff_const,e⟩
  exact ((hg u ⟨iu,su,zu⟩).2.symm.trans (hg u ⟨iu,su,zu⟩).1).trans (zero_read u)

lemma get_read (tr : H2) (hx : SmoothProj n d X)
    {β : AmbientForm (HSpace n) (2*(k+1))} (test : OffDiagonalTest X d (k+1) β) :
    ∃ G : Chain (2*(k+1)) (HSpace n) →ₗ[ℚ] ℂ,
      (∀ b, ChainIn X b → G (boundary (2*(k+1)) b) = 0) ∧
      ∀ c, ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c → G c = period β c := by
  have h := closed_of_test test
  have t := tr n d X hx (2*k+1) β β 0 h.1 h
  have e : ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let f := fun u => projPt (g u)
      ∀ v : Fin (2*k+1+1) → HChartSpace d,
        extDeriv (0 : AmbientForm (HSpace n) (2*k+1)) (f t) (fun i => fderiv ℝ f t (v i)) =
          (β-β) (f t) (fun i => fderiv ℝ f t (v i)) := by
    intro U g hg t ht f v
    rw [d_empty,sub_self]
    rfl
  obtain ⟨G,cl,rG⟩ := t ⟨contDiff_const,e⟩
  exact ⟨G,cl,fun c hc => (rG c hc).1⟩

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1_H3_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1_H3_R1

lemma top_read_eq {n r m : ℕ} {X : Set (HSpace n)} (tr : H2)
    (hx : SmoothProj n (r+1) X) (e : m = r+1)
    {η : AmbientForm (HSpace n) (2*m)} (test : OffDiagonalTest X (r+1) m η)
    (u) (iu : ChainIn X u) (su : IsSmoothChain u) (zu : IsCycle u) : period η u = 0 := by
  subst m
  exact top_read tr hx test u iu su zu

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro amb tr inv n k r X hx hr
  cases r with
  | zero => omega
  | succ r =>
    intro P L cl nz C A η test
    cases k with
    | zero =>
      left
      simp only [Nat.mul_zero,zero_add] at hx test
      exact top_read_eq tr hx (Nat.zero_add (r+1)) test
    | succ k =>
      right
      obtain ⟨W,a,traceW,flatW,cup⟩ := amb n _ X hx L cl nz
      obtain ⟨T,ty,flat,wedge,E,diff⟩ := inv n (k+1) r X hx (by omega) W traceW flatW η test
      have clX : ∀ b, ChainIn X b → L (boundary 2 b) = 0 :=
        fun b ib => cl _ (fun s hs t => in_projective hx.1 (ib s hs t))
      have each (m) (hm : m < r+1) : ∀ u, (ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) →
          period (T (m+1)) u = a * period (T m) (C (2*(k+1+m)) u) :=
        cup _ _ _ (flat m hm.le) (wedge m hm)
      have hβ := scale_test (a^(r+1)) ty
      obtain ⟨G,cG,rG⟩ := get_read tr hx hβ
      refine ⟨_,hβ,G,cG,fun c ic sc zc => rG c ⟨ic,sc,zc⟩,?_⟩
      intro u iu su zu
      have good : (ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) := ⟨iu,su,zu⟩
      obtain ⟨_,_,read⟩ := tr n _ X hx (2*(k+1+r)+1) η (T (r+1)) E
        (closed_of_test test).1 (flat (r+1) le_rfl) diff
      have eq := (read u good).1.symm.trans (read u good).2
      obtain ⟨last,pair⟩ := iterate (k:=k+1) C A rfl (fun _ => rfl)
        (fun _ _ hz => cut_good L clX hz) a T each (r+1) le_rfl good
      rw [eq,pair,rG _ last,scale_period]

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1_H3_R1

end
