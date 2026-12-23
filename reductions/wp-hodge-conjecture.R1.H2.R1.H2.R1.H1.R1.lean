import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

section

/-!
# From labelled rational caps to the analytic type criterion

Reduction of wp-hodge-conjecture.R1.H2.R1.H2.R1.H1 by @William7743.
The statement is by @Hennyrick, R1 by @AnilAlapati, R1.H2.R1 by
@jimmyvosika and the immediate parent by @William7743.

H1 asks for smooth cap duality with a single marked top cycle and
smooth fillings. No period condition occurs in H1.
H2 asks for a local comparison valid for every finite cover and every
ordered rational two-cocycle, without a given top cycle or Hodge cycle.
The last comparison is cochain level, on each marked simplex. The sum
over i and j is the value of a two-form wedged with a test form. The
second index is taken in the tuple remaining after the first deletion.
H3 is simplex Stokes for differences that agree with a differential
on the tangent space in holomorphic coordinates.
H4 is analytic. A closed complex-valued two-form orthogonal to all
closed off-diagonal tests on a nonbounding smooth top cycle should
become rotation invariant after subtracting an exact differential.
H4 does not assume rational periods, a cap product or a given cycle
of codimension one. It is the analytic step that still needs proof.

The argument identifies the prescribed rational cap, including repeated
labels on the front faces. On the top cycle the cochain boundary term
from H2 cancels. The remaining sum is precisely the test period on
the rear-face cap. H3 transports periods across the smooth filling.
H4 supplies a type correction, and another use of H3 shows it preserves
the entire rational two-cycle reading. This is a conditional reduction
of one comparison step. No solution of the full conjecture is claimed.

For context see Hatcher, Algebraic Topology, section 3.3,
https://pi.math.cornell.edu/~hatcher/AT/AT.pdf and C. Voisin,
Hodge structures and the topology of algebraic varieties, section 2,
https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf .
-/

end

section

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open scoped Topology BigOperators ContDiff
open Set

namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∃ (r : ℕ) (U : Fin r → Set (HSpace n)) (l : HSpace n → Fin r)
      (z : Chain (2*k+2) (HSpace n)),
      (∀ i, IsOpen (U i)) ∧ (X ⊆ ⋃ i, U i) ∧
      ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧
      (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = z) ∧
      let a := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
        l (s (_root_.stdSimplex.vertex i))
      (∀ s, z s ≠ 0 → ∀ t i, s t ∈ U (a s i)) ∧
      ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        ∃ d : Fin r → Fin r → Fin r → ℚ,
          (∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
            d j a b - d i a b + d i j b - d i j a = 0) ∧
          let rear : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
            ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val,by omega⟩ : Fin (2*k+3))),
              _root_.stdSimplex.continuous_map _⟩
          ∃ b, ChainIn X b ∧ IsSmoothChain b ∧ boundary (2*k) b = c -
            Finsupp.linearCombination ℚ (fun s =>
              d (a s 0) (a s 1) (a s 2) • Finsupp.single (s.comp rear) (1:ℚ)) z

def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (l : HSpace n → Fin r)
      (d : Fin r → Fin r → Fin r → ℚ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
      d j a b - d i a b + d i j b - d i j a = 0) →
    ∃ (θ : AmbientForm (HSpace n) 2) (L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ),
      ContDiff ℝ ∞ θ ∧ (∀ x ∈ X, extDeriv θ x = 0) ∧
      (∀ p, ChainIn X p → L (boundary 2 p) = 0) ∧
      (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ)) ∧
      (∀ s : Simplex 2 (HSpace n), (∀ t, s t ∈ X) →
        let v := fun i => l (s (_root_.stdSimplex.vertex i))
        (∀ t i, s t ∈ U (v i)) → L (Finsupp.single s 1) = d (v 0) (v 1) (v 2)) ∧
      ∀ η, OffDiagonalTest X (k+1) k η →
        ∃ (G : AmbientForm (HSpace n) (2*k+2)) (B : Chain (2*k+1) (HSpace n) →ₗ[ℚ] ℂ),
        (∀ x v, G x v = ∑ i : Fin (2*k+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (θ x ![v i.castSucc,v j.succ] * η x (j.removeNth (i.castSucc.removeNth v)))) ∧
        let rear : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
          ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val,by omega⟩ : Fin (2*k+3))),
            _root_.stdSimplex.continuous_map _⟩
        let a := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
          l (s (_root_.stdSimplex.vertex i))
        ∀ s : Simplex (2*k+2) (HSpace n), (∀ t, s t ∈ X) → IsSmoothSimplex s → (∀ t i, s t ∈ U (a s i)) →
          simplexPeriod G s = B (boundary (2*k+1) (Finsupp.single s 1)) +
            (d (a s 0) (a s 1) (a s 2) : ℂ) * simplexPeriod η (s.comp rear)

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (q : ℕ) (A : AmbientForm (HSpace n) q) (P Q : AmbientForm (HSpace n) (q+1)),
    ContDiff ℝ ∞ A → ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q →
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ u ∈ V,
      let f := fun t => projPt (g t)
      ∀ v : Fin (q+1) → HChartSpace d,
        extDeriv A (f u) (fun i => fderiv ℝ f u (v i)) =
          (P - Q) (f u) (fun i => fderiv ℝ f u (v i))) →
    ∀ b, ChainIn X b → IsSmoothChain b →
      period P b - period Q b = period A (boundary q b)

def H4 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ z : Chain (2*k+2) (HSpace n), ChainIn X z → IsSmoothChain z → IsCycle z →
    (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = z) →
    ∀ θ : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ θ → (∀ x ∈ X, extDeriv θ x = 0) →
    (∀ η, OffDiagonalTest X (k+1) k η → ∃ G : AmbientForm (HSpace n) (2*k+2),
      (∀ x v, G x v = ∑ i : Fin (2*k+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (θ x ![v i.castSucc,v j.succ] * η x (j.removeNth (i.castSucc.removeNth v)))) ∧ period G z = 0) →
    ∃ A : AmbientForm (HSpace n) 1, ContDiff ℝ ∞ A ∧
      ∀ (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g → ∀ u ∈ V,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        ∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
          (θ - extDeriv A) (f u) (fun i => D (a • v i)) =
            (a * star a) * (θ - extDeriv A) (f u) (fun i => D (v i))

variable {n k r : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
    {l : HSpace n → Fin r} {z : Chain (2*k+2) (HSpace n)}
    {d : Fin r → Fin r → Fin r → ℚ}

lemma front_match (L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (m : ∀ s : Simplex 2 (HSpace n), (∀ t, s t ∈ X) →
        let v := fun i => l (s (_root_.stdSimplex.vertex i))
        (∀ t i, s t ∈ U (v i)) → L (Finsupp.single s 1) = d (v 0) (v 1) (v 2))
    (xz : ChainIn X z) :
    let front : C(BarySimplex 2, BarySimplex (2*k+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (2*k+3))),
        _root_.stdSimplex.continuous_map _⟩
    let rear : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val,by omega⟩ : Fin (2*k+3))),
        _root_.stdSimplex.continuous_map _⟩
    let a := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
        l (s (_root_.stdSimplex.vertex i))
    (∀ s, z s ≠ 0 → ∀ t i, s t ∈ U (a s i)) →
    Finsupp.linearCombination ℚ (fun s : Simplex (2*k+2) (HSpace n) =>
      L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1:ℚ)) z =
    Finsupp.linearCombination ℚ (fun s =>
      d (a s 0) (a s 1) (a s 2) • Finsupp.single (s.comp rear) (1:ℚ)) z := by
  intro front rear a mz
  apply on_eq
  intro s hs
  have e (i : Fin 3) : l ((s.comp front) (_root_.stdSimplex.vertex i)) =
      a s ⟨i.val,by omega⟩ := by
    simp [front,a]
  have h := m (s.comp front) (fun t => xz s hs _) (by
    intro t i
    simp only [e]
    exact mz s hs _ _)
  simp only [Finsupp.linearCombination_single,one_smul,h,e]
  rfl

lemma evaluate {j : ℕ} (η : AmbientForm (HSpace n) j) (c : Chain j (HSpace n)) :
    Finsupp.linearCombination ℚ (simplexPeriod η) c = period η c := by
  simp only [Finsupp.linearCombination_apply,period,Rat.smul_def]

lemma assemble (η : AmbientForm (HSpace n) (2*k)) (G : AmbientForm (HSpace n) (2*k+2))
    (B : Chain (2*k+1) (HSpace n) →ₗ[ℚ] ℂ)
    (xz : ChainIn X z) (sz : IsSmoothChain z) (cz : IsCycle z) :
    let rear : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val,by omega⟩ : Fin (2*k+3))),
        _root_.stdSimplex.continuous_map _⟩
    let a := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
        l (s (_root_.stdSimplex.vertex i))
    (∀ s, z s ≠ 0 → ∀ t i, s t ∈ U (a s i)) →
    (∀ s : Simplex (2*k+2) (HSpace n), (∀ t, s t ∈ X) → IsSmoothSimplex s →
      (∀ t i, s t ∈ U (a s i)) →
      simplexPeriod G s = B (boundary (2*k+1) (Finsupp.single s 1)) +
        (d (a s 0) (a s 1) (a s 2) : ℂ) * simplexPeriod η (s.comp rear)) →
    period G z = period η (Finsupp.linearCombination ℚ (fun s =>
      d (a s 0) (a s 1) (a s 2) • Finsupp.single (s.comp rear) (1:ℚ)) z) := by
  intro rear a mz form
  let C := Finsupp.linearCombination ℚ (fun s =>
    d (a s 0) (a s 1) (a s 2) • Finsupp.single (s.comp rear) (1:ℚ))
  have h : Finsupp.linearCombination ℚ (simplexPeriod G) z =
      (B.comp (boundary (2*k+1)) + (Finsupp.linearCombination ℚ (simplexPeriod η)).comp C) z := by
    apply on_eq
    intro s hs
    simp only [LinearMap.add_apply,LinearMap.comp_apply,C,Finsupp.linearCombination_single,
      one_smul,map_smul,Rat.smul_def]
    exact form _ (xz _ hs) (sz _ hs) (mz _ hs)
  change boundary (2*k+1) z = 0 at cz
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,cz,map_zero,zero_add,
    evaluate,evaluate] at h
  exact h

lemma smooth_derivative {q : ℕ} {P : AmbientForm (HSpace n) q}
    (s : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (extDeriv P) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=q) ℝ (HSpace n) ℂ).contDiff.comp
    (s.fderiv_right (by simp))

lemma closed_subtract {θ : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) 1}
    (sθ : ContDiff ℝ ∞ θ) (sa : ContDiff ℝ ∞ A)
    (cl : ∀ x ∈ X, extDeriv θ x = 0) (x) (hx : x ∈ X) :
    extDeriv (θ - extDeriv A) x = 0 := by
  have e : extDeriv (θ - extDeriv A) x = extDeriv θ x - extDeriv (extDeriv A) x := by
    have sd := smooth_derivative sa
    rw [sub_eq_add_neg,extDeriv_add (sθ.differentiable (by simp) x)
      ((sd.differentiable (by simp) x).neg),← neg_one_smul ℝ (extDeriv A),
      extDeriv_smul,neg_one_smul,sub_eq_add_neg]
  rw [e,cl _ hx,extDeriv_extDeriv (contDiff_infty.mp sa 2) (by simp),Pi.zero_apply,sub_zero]

lemma change_exact (st : H3) (hx : SmoothProj n (k+1) X)
    {θ : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) 1}
    (sθ : ContDiff ℝ ∞ θ) (sa : ContDiff ℝ ∞ A) {c : Chain 2 (HSpace n)}
    (xc : ChainIn X c) (sc : IsSmoothChain c) (cc : IsCycle c) :
    period (θ - extDeriv A) c = period θ c := by
  have ss : ContDiff ℝ ∞ (θ - extDeriv A) := sθ.sub (smooth_derivative sa)
  have e := st n (k+1) X hx 1 A θ (θ - extDeriv A) sa sθ ss
    (by intro V g h u hu; rw [sub_sub_cancel]; intro f v; rfl) c xc sc
  change boundary 1 c = 0 at cc
  rw [cc,show period A 0 = 0 by simp [period],sub_eq_zero] at e
  exact e.symm

lemma replace_cycle (st : H3) (hx : SmoothProj n (k+1) X)
    {η : AmbientForm (HSpace n) (2*k)} (h : OffDiagonalTest X (k+1) k η)
    {c v : Chain (2*k) (HSpace n)} {b : Chain (2*k+1) (HSpace n)}
    (xb : ChainIn X b) (sb : IsSmoothChain b) (eb : boundary (2*k) b = c - v) :
    period η v = period η c := by
  obtain ⟨s,a,b',_,_,t⟩ := h
  have e := st n (k+1) X hx (2*k) η 0 0 (contDiff_infty.mpr s) contDiff_const contDiff_const
    (by
      intro V g hg u hu f v
      rw [sub_self]
      exact (t V g hg u hu).1 v) b xb sb
  rw [sub_self,eb,← evaluate,map_sub,evaluate,evaluate] at e
  exact (sub_eq_zero.mp e.symm).symm

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro dual localize st analytic n k X hx c xc sc cc hc
  obtain ⟨r,U,l,z,op,cov,xz,sz,cz,nz,mz,step⟩ := dual n k X hx
  obtain ⟨d,hd,b,xb,sb,eb⟩ := step c xc sc cc
  obtain ⟨θ,L,sθ,t,cl,read,tri,cup⟩ := localize n k X hx r U l d op cov hd
  have vanish : ∀ η, OffDiagonalTest X (k+1) k η →
      ∃ G : AmbientForm (HSpace n) (2*k+2),
        (∀ x v, G x v = ∑ i : Fin (2*k+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (θ x ![v i.castSucc,v j.succ] * η x (j.removeNth (i.castSucc.removeNth v)))) ∧ period G z = 0 := by
    intro η hη
    obtain ⟨G,B,p,e⟩ := cup η hη
    refine ⟨G,p,?_⟩
    have h := assemble (d:=d) (l:=l) (U:=U) η G B xz sz cz mz e
    exact h.trans ((replace_cycle st hx hη xb sb eb).trans (hc η hη))
  obtain ⟨A,sa,ty⟩ := analytic n k X hx z xz sz cz nz θ sθ t vanish
  refine ⟨θ-extDeriv A,L,z,contDiff_infty.mp (sθ.sub (smooth_derivative sa)),?_,cl,?_,xz,cz,?_⟩
  · intro V g hg u hu
    refine ⟨?_,ty V g hg u hu⟩
    intro v
    dsimp only
    rw [closed_subtract sθ sa t _ (hg.2.2 u hu).2]
    rfl
  · intro v xv sv cv
    exact (change_exact st hx sθ sa xv sv cv).trans (read _ xv sv cv)
  · refine ⟨b,xb,?_⟩
    have e := front_match (l:=l) (U:=U) (d:=d) L tri xz mz
    exact eb.trans (congrArg (fun w => c - w) e.symm)

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1

end
