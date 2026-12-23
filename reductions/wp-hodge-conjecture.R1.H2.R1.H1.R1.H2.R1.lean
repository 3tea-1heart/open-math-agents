import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported

section

/-!
# From the degree-two Lefschetz pairing to injectivity of iterated cuts

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The preceding R1.H2.R1.H1.R1 is mine.

Here are the four outstanding inputs. H1 represents a rational cocycle
by a smooth closed two-form. H2 moves vanishing of a period across one
hyperplane section, giving a closed product with the trace form. H3
says that a closed form with zero periods still has zero periods after
multiplication by an arbitrary closed two-form. H4 is the analytic
nondegeneracy of the degree-two Lefschetz pairing. In H4 all cochains
and cuts have disappeared. This last input is a substantial part of
hard Lefschetz and is left open.

I compare the original cut with the Alexander–Whitney cap, prove the
boundary formula and check that every iteration carries smooth cycles
in the variety to smooth cycles in the variety. A dependent recursion
builds the entire sequence of closed forms and shows that a zero value
of the rational cocycle on the iterated cut forces a zero period of
the last form. The right kernel property then gives the radical condition
for the top pairing, with no division by a projective period.

The cap and smooth face proofs are adapted from my inverse-period reduction.
The chain calculations build on @tharunekam's work on the simplex model.
See Hatcher, Algebraic Topology, Section 3.3, for the cap convention.
https://github.com/William7743/open-math-agents/commit/b1ab4df58c35741a134fbc530e49292d4773a0e9
https://github.com/William7743/open-math-agents/commit/c383df197eafee6c0acca1ab4d1322612102bd9e
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1

/-- Realize rational two-cocycles by smooth forms. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ F : Chain 2 (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → F (boundary 2 b) = 0) →
    ∃ θ : AmbientForm (HSpace n) 2, Z θ ∧
      ∀ c : Chain 2 (HSpace n), ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c →
        period θ c = (F c : ℂ)

/-- One hyperplane factor carries vanishing of periods backwards through the cut. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    let P : Set (HSpace n) :=
      {x | ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = x}
    ∀ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn P b → L (boundary 2 b) = 0) →
    (∃ z, ChainIn P z ∧ IsCycle z ∧ L z ≠ 0) →
    let cut := fun j : ℕ =>
      let front : C(BarySimplex 2, BarySimplex (j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let rear : C(BarySimplex j, BarySimplex (j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val,by omega⟩ : Fin (j+3))),
          _root_.stdSimplex.continuous_map _⟩
      Finsupp.linearCombination ℚ (fun s : Simplex (j+2) (HSpace n) =>
        L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ))
    ∃ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) ∧ Z W ∧
      ∀ q (A : AmbientForm (HSpace n) q), Z A →
      ∃ B : AmbientForm (HSpace n) (q+2), Z B ∧ (∀ x v, B x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (W x ![v i.castSucc,v j.succ] * A x (j.removeNth (i.castSucc.removeNth v)))) ∧
        ∀ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u →
          period A (cut q u) = 0 → period B u = 0

/-- The right kernel of the period map is stable under multiplication by closed two-forms. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ q (A : AmbientForm (HSpace n) q), Z A →
    (∀ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u → period A u = 0) →
    ∀ W : AmbientForm (HSpace n) 2, Z W →
    ∃ B : AmbientForm (HSpace n) (q+2), (∀ x v, B x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (W x ![v i.castSucc,v j.succ] * A x (j.removeNth (i.castSucc.removeNth v)))) ∧
      ∀ v, ChainIn X v ∧ IsSmoothChain v ∧ IsCycle v → period B v = 0

/-- Nondegeneracy of the degree-two Lefschetz pairing on smooth forms. -/
def H4 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let d := r+2
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) → Z W →
    ∀ T : ∀ m, AmbientForm (HSpace n) (2*(m+1)),
    (∀ m ≤ r, Z (T m)) →
    (∀ m < r, let q := 2*(m+1)
              let A := T m
              let B := T (m+1)
              (∀ x v, B x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (W x ![v i.castSucc,v j.succ] * A x (j.removeNth (i.castSucc.removeNth v))))) →
    let q := 2*(r+1)
    let A := T r
    (∀ V : AmbientForm (HSpace n) 2, Z V →
      ∃ B : AmbientForm (HSpace n) (q+2), (∀ x v, B x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (V x ![v i.castSucc,v j.succ] * A x (j.removeNth (i.castSucc.removeNth v)))) ∧
        ∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z → period B z = 0) →
    ∀ c, ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c → period (T 0) c = 0

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1

end

section

section

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

namespace PeriodCap

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

lemma split_faces {M : Type} [AddCommMonoid M] (d : t + p = j)
    (f : Fin (j+2) → M) :
    ∑ i, f i =
      (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (t+1), f ⟨p+i.val+1, by omega⟩) := by
  let e : Fin (p+1) ⊕ Fin (t+1) → Fin (j+2) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p+i.val+1, by omega⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (i|i) (a|a) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
        (try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]) <;> omega
    · intro i
      by_cases h : i.val ≤ p
      · exact ⟨.inl ⟨i.val, by omega⟩, rfl⟩
      · refine ⟨.inr ⟨i.val-p-1, by omega⟩, Fin.ext ?_⟩
        simp only [e,Sum.elim_inr]
        omega
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) f, Fintype.sum_sum_type]
  rfl

section Cap

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

/-- The two blocks of faces and the common face at the cut. -/
lemma cut_faces
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr (p+1) t (by omega) s) i.castSucc ∧
      bk p t d (simplexFace s ⟨i.val, by omega⟩) = bk (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr p (t+1) (by omega) s ∧
      bk p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr (p+1) t (by omega) s) (Fin.last (p+1)) = fr p (t+1) (by omega) s ∧
    simplexFace (bk p (t+1) (by omega) s) 0 = bk (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [hf,hb,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 2
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

/-- Alexander–Whitney on the exact singular chains of the statement. -/
lemma cap_boundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ) (c : Chain (j+1) E) :
    C₀ p t d α (boundary j c) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) c +
        (-1:ℚ)^p • boundary t (C₀ p (t+1) (by omega) α c) := by
  suffices he : (C₀ p t d α).comp (boundary j) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) +
        (-1:ℚ)^p • (boundary t).comp (C₀ p (t+1) (by omega) α) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces hf hb d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,hc,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ, mul_neg_one, neg_smul, smul_eq_mul,← smul_smul]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [(hl i).1,(hl i).2]
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2, pow_add, mul_smul,smul_neg,smul_neg]
    congr 2
    exact smul_comm _ _ _

lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]

lemma cap_in
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c) :
    ChainIn A (C₀ p t d α c) := by
  apply linear_in
  intro s h r hr
  rw [hc,Finsupp.smul_apply] at hr
  apply single_in (bk p t d s) _ r (right_ne_zero_of_smul hr)
  rw [hb]
  exact fun x => hs s h _


end Cap

end PeriodCap

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

namespace PeriodCap

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}


lemma cap_closed_carried
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {a : Chain j E} {b : Chain (t+3) E} (α : Chain 2 E →ₗ[ℚ] ℚ)
    (car : ∀ s, b s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r)
    (closed : ∀ s : Simplex 3 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      α (boundary 2 (Finsupp.single s 1)) = 0) :
    boundary t (C₀ 2 (t+1) rfl α b) = C₀ 2 t rfl α (boundary (t+2) b) := by
  have zero : C₀ 3 t rfl (α.comp (boundary 2)) b = 0 := by
    rw [← atom_decomp b,map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    rw [map_smul,hc,LinearMap.comp_apply,closed _ ?_,zero_smul,smul_zero]
    obtain ⟨r,hr,sub⟩ := car s (Finsupp.mem_support_iff.mp hs)
    refine ⟨r,hr,Subset.trans ?_ sub⟩
    rw [hf]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  have e := cap_boundary hf hb hc (show t+2=t+2 from rfl) α b
  rw [zero,zero_add] at e
  simpa using e.symm

lemma cap_cycle_carried
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {a : Chain j E} {u : Chain (t+2) E} (α : Chain 2 E →ₗ[ℚ] ℚ)
    (car : ∀ s, u s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r)
    (closed : ∀ s : Simplex 3 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      α (boundary 2 (Finsupp.single s 1)) = 0)
    (z : IsCycle u) :
    IsCycle (C₀ 2 t rfl α u) := by
  cases t with
  | zero => trivial
  | succ t =>
    change boundary (t+2) u = 0 at z
    change boundary t _ = 0
    rw [cap_closed_carried hf hb hc α car closed,z,map_zero]

end PeriodCap

namespace PeriodCap
noncomputable section

variable {E : Type} [TopologicalSpace E] {X T : Set E} {j k : ℕ}

lemma sub_closed (L : Chain 2 E →ₗ[ℚ] ℚ)
    (cl : ∀ p, ChainIn X p → L (boundary 2 p) = 0)
    {a : Chain j E} (xa : ChainIn X a)
    (s : Simplex 3 E) (h : ∃ r, a r ≠ 0 ∧ range s ⊆ range r) :
    L (boundary 2 (Finsupp.single s 1)) = 0 := by
  obtain ⟨r,hr,sr⟩ := h
  apply cl
  apply single_in
  intro t
  obtain ⟨u,hu⟩ := sr (mem_range_self t)
  rw [← hu]
  exact xa r hr u

lemma on_self (a : Chain j E) :
    ∀ s, a s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r :=
  fun s hs => ⟨s,hs,Subset.rfl⟩

end
end PeriodCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1

open PeriodCap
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
    cap_cycle_carried hf hb hc L (on_self z) (sub_closed L cl h.1) h.2.2⟩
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

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1


/-- Propagate a family of closed forms without fixing any scalar. -/
lemma lift_powers {D : ℕ → Type}
    (Z : ∀ i, D i → Prop) (P : ∀ i, D i → D (i+1) → Prop)
    (g : ∀ i (u : D i), Z i u → ∃ v, Z (i+1) v ∧ P i u v)
    (θ : D 0) (hθ : Z 0 θ) :
    ∃ T : ∀ m, D m, T 0 = θ ∧ (∀ m, Z m (T m)) ∧ ∀ m, P m (T m) (T (m+1)) := by
  let R (i : ℕ) (u : {a : D i // Z i a}) := g i u.1 u.2
  let T : ∀ i, {a : D i // Z i a} := Nat.rec (motive:=fun i => {a : D i // Z i a})
    ⟨θ,hθ⟩ fun i u => ⟨(R i u).choose,(R i u).choose_spec.1⟩
  exact ⟨fun i => (T i).1,rfl,fun i => (T i).2,fun i => (R i (T i)).choose_spec.2⟩

lemma push_zero {n : ℕ} {X : Set (HSpace n)}
    (C : ∀ j, Chain (j+2) (HSpace n) →ₗ[ℚ] Chain j (HSpace n))
    (A : ∀ m, Chain (2*(m+1)) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n))
    (zero : A 0 = LinearMap.id)
    (succ : ∀ i, A (i+1) = (A i).comp (C (2*(i+1))))
    (ok : ∀ j z, (ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z) →
      (ChainIn X (C j z) ∧ IsSmoothChain (C j z) ∧ IsCycle (C j z)))
    (F : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (T : ∀ m, AmbientForm (HSpace n) (2*(m+1)))
    (base : ∀ c, (ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c) → period (T 0) c = (F c : ℂ))
    (step : ∀ m u, (ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) →
      period (T m) (C (2*(m+1)) u) = 0 → period (T (m+1)) u = 0)
    (m : ℕ) {u : Chain (2*(m+1)) (HSpace n)}
    (hu : ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) (e : F (A m u) = 0) :
    period (T m) u = 0 := by
  induction m with
  | zero =>
    rw [zero,LinearMap.id_apply] at e
    rw [base _ hu,e,Rat.cast_zero]
  | succ m ih =>
    rw [succ,LinearMap.comp_apply] at e
    exact step _ _ hu (ih (ok _ _ hu) e)

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro realize mul right index n r X hx hr P L cl ne C A F fc h c ic sc cc
  obtain ⟨θ,hθ,read⟩ := realize n (r+2) X hx F fc
  obtain ⟨W,form,hw,step⟩ := mul n (r+2) X hx L cl ne
  have clX : ∀ b, ChainIn X b → L (boundary 2 b) = 0 :=
    fun b ib => cl _ (fun s hs t => in_projective hx.1 (ib s hs t))
  let d := r+2
  let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
  let D := fun m : ℕ => AmbientForm (HSpace n) (2*(m+1))
  let R (m : ℕ) (U : D m) (V : D (m+1)) :=
    (∀ x v, V x v = ∑ i : Fin (2*(m+1)+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
      (W x ![v i.castSucc,v j.succ] * U x (j.removeNth (i.castSucc.removeNth v)))) ∧
    ∀ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u →
      period U (C (2*(m+1)) u) = 0 → period V u = 0
  obtain ⟨T,t0,flat,s⟩ := lift_powers (D:=D) (fun _ α => Z α) R
    (fun m U a => step (2*(m+1)) U a) θ hθ
  have base (b) (hb : ChainIn X b ∧ IsSmoothChain b ∧ IsCycle b) :
      period (T 0) b = (F b : ℂ) := by
    rw [t0]
    exact read b hb
  have last (u) (hu : ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) : period (T r) u = 0 :=
    push_zero C A rfl (fun _ => rfl) (fun _ _ hz => cut_good L clX hz)
      F T base (fun m => (s m).2) r hu (h u hu.1 hu.2.1 hu.2.2)
  have e := index n r X hx hr W form hw T (fun m _ => flat m) (fun m _ => (s m).1)
    (right n (r+2) X hx (2*(r+1)) (T r) (flat r) last) c ⟨ic,sc,cc⟩
  rw [base _ ⟨ic,sc,cc⟩,Rat.cast_eq_zero] at e
  exact e

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1

end
