import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported

section

/-!
# Inverse periods from a differential form lift and a single wedge comparison

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H3 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The preceding R1.H2.R1.H1.R1 is mine.

There are four remaining hypotheses. H1 compares the periods of the
unnormalized trace form on projective space to a scalar multiple of the
given nontrivial rational cocycle. No division by this scalar occurs.
H2 is a single product comparison on smooth cycles, with a factor of
degree two. H3 is the analytic inverse for closed off-diagonal forms,
modulo an explicit tangential differential. It uses no rational
cochains, singular cycles or periods. H4 compares periods on two
homologous smooth cycles across a continuous filling.

The proof includes the cap signs, support and smoothness of the rear
face. Each cap gives a smooth cycle, so H2 can be iterated without
assuming any cochain identity on all singular simplices. The power of
the normalization scalar is absorbed into the low-degree test. To
extend the period functional, first quotient all chains by continuous
boundaries in the variety. H4 kills the kernel of the map from smooth
cycles to this quotient. An algebraic extension on the quotient
therefore gives the requested functional on all continuous chains.

I adapt cap and smooth face calculations from my earlier
R1.H2.R1.H2.R1.H4 and R1.H2.R1.H2.R1.H1.R1.H1, with earlier simplex
constructions by @tharunekam. The dimension estimate also appears in
my R1.H2.R1.H1.R1.H1.
https://github.com/William7743/open-math-agents/commit/a21cdb98392ec3b4d6d815ed5983fd28e97a6116
https://github.com/William7743/open-math-agents/commit/cb9019001f0808ed065816a8489c61b3bb1658bb
For context on the classical hard Lefschetz theorem see Voisin,
Hodge structures and the topology of algebraic varieties, section 2.
https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

/-- Normalize projective two-periods. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ n →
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
      ∀ z : Chain 2 (HSpace n), ChainIn P z ∧ IsSmoothChain z ∧ IsCycle z →
        period W z = a * (L z : ℂ)

/-- Compare a single degree-two factor. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ (W : AmbientForm (HSpace n) 2) (L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ) (a : ℂ),
    Z W → (∀ b, ChainIn X b → L (boundary 2 b) = 0) →
    (∀ z : Chain 2 (HSpace n), ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z →
      period W z = a * (L z : ℂ)) →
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

/-- The differential form inverse modulo a tangential differential. -/
def H3 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let d := r+2
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) → Z W →
    ∀ η, OffDiagonalTest X d (r+1) η →
    ∃ T : ∀ m, AmbientForm (HSpace n) (2*(m+1)),
      OffDiagonalTest X d 1 (T 0) ∧ (∀ m ≤ r, Z (T m)) ∧
      (∀ m < r, let q := 2*(m+1)
                let A := T m
                let B := T (m+1)
                ∀ x v, B x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
                (W x ![v i.castSucc,v j.succ] * A x (j.removeNth (i.castSucc.removeNth v)))) ∧
      let q := 2*r+1
      let A := η
      let B := T r
      ∃ E : AmbientForm (HSpace n) q, ContDiff ℝ ∞ E ∧
        ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
          let f := fun u => projPt (g u)
          ∀ v : Fin (q+1) → HChartSpace d,
            extDeriv E (f t) (fun i => fderiv ℝ f t (v i)) =
              (A-B) (f t) (fun i => fderiv ℝ f t (v i))

/-- Tangential exactness and continuous homology on smooth cycles. -/
def H4 : Prop :=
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
    ∀ u v, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u →
      ChainIn X v ∧ IsSmoothChain v ∧ IsCycle v →
      (∃ b, ChainIn X b ∧ boundary (q+1) b = u-v) → period A u = period B v

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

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
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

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

lemma room {r : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n (r+2) X) : 1 ≤ n := by
  obtain ⟨x,hm⟩ := hx.2.1.nonempty
  obtain ⟨U,V,g,_,_,_,hv,im,_,_,inj⟩ := hx.2.2 x hm
  have hu' : x ∈ (fun t => projPt (g t)) '' U := by rw [im];exact ⟨hm,hv⟩
  obtain ⟨u,hu,_⟩ := hu'
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℝ (fun t => projPt (g t)) u).toLinearMap) (inj u hu)
  by_contra! hn
  have : n = 0 := by omega
  subst n
  have hp : 0 < Module.finrank ℝ ℂ := Module.finrank_pos
  simp [HChartSpace,HSpace,Module.finrank_pi_fintype] at h
  nlinarith


end

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1
variable {n d k : ℕ} {X : Set (HSpace n)}

lemma factor {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (L : V →ₗ[ℚ] ℂ) (h : ∀ v, f v = 0 → L v = 0) :
    ∃ M : W →ₗ[ℚ] ℂ, ∀ v, L v = M (f v) := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨M,e⟩ := (L.comp g).exists_extend
  refine ⟨M,fun v => ?_⟩
  have inv : f (g (f.rangeRestrict v)) = f v := by
    exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict v))
  have z := h (v - g (f.rangeRestrict v)) (by rw [map_sub,inv,sub_self])
  rw [map_sub,sub_eq_zero] at z
  exact z.trans (DFunLike.congr_fun e (f.rangeRestrict v)).symm

lemma closed_of_test {η : AmbientForm (HSpace n) (2*k)} (h : OffDiagonalTest X d k η) :
    (ContDiff ℝ ∞ η ∧
    ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let f := fun u => projPt (g u)
      ∀ v : Fin (2*k+1) → HChartSpace d,
        extDeriv η (f t) (fun i => fderiv ℝ f t (v i)) = 0) := by
  obtain ⟨sm,_,_,_,_,test⟩ := h
  exact ⟨contDiff_infty.mpr sm,fun U g h u hu => (test U g h u hu).1⟩

lemma period_descent (st : H4) (hx : SmoothProj n d X)
    {β : AmbientForm (HSpace n) 2} (hβ : (ContDiff ℝ ∞ β ∧
    ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let f := fun u => projPt (g u)
      ∀ v : Fin (2+1) → HChartSpace d,
        extDeriv β (f t) (fun i => fderiv ℝ f t (v i)) = 0)) :
    ∃ G : Chain 2 (HSpace n) →ₗ[ℚ] ℂ,
      (∀ b, ChainIn X b → G (boundary 2 b) = 0) ∧
      ∀ c, (ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c) → G c = period β c := by
  let M : Submodule ℚ (Chain 2 (HSpace n)) := {
    carrier := {c | (ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c)}
    zero_mem' := ⟨fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,map_zero (boundary 1)⟩
    add_mem' := by
      rintro p q ⟨ip,sp,zp⟩ ⟨iq,sq,zq⟩
      refine ⟨on_add ip iq,sm_add sp sq,?_⟩
      change boundary 1 (p+q) = 0
      rw [map_add,show boundary 1 p = 0 from zp,show boundary 1 q = 0 from zq,add_zero]
    smul_mem' := by
      rintro a p ⟨ip,sp,zp⟩
      refine ⟨on_scale a ip,sm_scale a sp,?_⟩
      change boundary 1 (a • p) = 0
      rw [map_smul,show boundary 1 p = 0 from zp,smul_zero] }
  let B : Submodule ℚ (Chain 2 (HSpace n)) := {
    carrier := {c | ∃ b, ChainIn X b ∧ boundary 2 b = c}
    zero_mem' := ⟨0,fun _ h => (h rfl).elim,map_zero _⟩
    add_mem' := by
      rintro p q ⟨a,ia,rfl⟩ ⟨b,ib,rfl⟩
      exact ⟨a+b,on_add ia ib,map_add _ _ _⟩
    smul_mem' := by
      rintro r p ⟨a,ia,rfl⟩
      exact ⟨r • a,on_scale r ia,map_smul _ _ _⟩ }
  let T := B.mkQ.comp M.subtype
  let R : Chain 2 (HSpace n) →ₗ[ℚ] ℂ := Finsupp.linearCombination ℚ (simplexPeriod β)
  have read (c) : R c = period β c := by
    simp only [R,Finsupp.linearCombination_apply,period,Rat.smul_def]
  have triv : (ContDiff ℝ ∞ (0 : AmbientForm (HSpace n) 1) ∧
    ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let f := fun u => projPt (g u)
      ∀ v : Fin (1+1) → HChartSpace d,
        extDeriv (0 : AmbientForm (HSpace n) 1) (f t) (fun i => fderiv ℝ f t (v i)) =
          (β-β) (f t) (fun i => fderiv ℝ f t (v i))) := by
    refine ⟨contDiff_const,?_⟩
    intro U g hg t ht f v
    have h := extDeriv_smul (x:=f t) (0:ℝ) (0 : AmbientForm (HSpace n) 1)
    simp only [zero_smul] at h
    rw [h,sub_self]
    rfl
  have vanish (p : M) (h : T p = 0) : R.comp M.subtype p = 0 := by
    have hb : p.val ∈ B := (Submodule.Quotient.mk_eq_zero B).mp h
    obtain ⟨b,ib,eb⟩ := hb
    have z : (ChainIn X (0 : Chain 2 (HSpace n)) ∧ IsSmoothChain (0 : Chain 2 (HSpace n)) ∧ IsCycle (0 : Chain 2 (HSpace n))) := M.zero_mem
    change R p.val = 0
    rw [read,st n d X hx 1 β β 0 hβ.1 hβ triv p.val 0 p.property z
      ⟨b,ib,by rw [sub_zero];exact eb⟩,← read,map_zero]
  obtain ⟨N,eN⟩ := factor T (R.comp M.subtype) vanish
  refine ⟨N.comp B.mkQ,fun b ib => ?_,fun c hc => ?_⟩
  · have hb : boundary 2 b ∈ B := ⟨b,ib,rfl⟩
    rw [LinearMap.comp_apply,show B.mkQ (boundary 2 b) = 0 from
      (Submodule.Quotient.mk_eq_zero B).mpr hb,map_zero]
  · exact (eN ⟨c,hc⟩).symm.trans (read c)

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

open ContinuousAlternatingMap
variable {n d q k : ℕ} {X : Set (HSpace n)}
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
    (A : ∀ m, Chain (2*(m+1)) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n))
    (zero : A 0 = LinearMap.id)
    (succ : ∀ i, A (i+1) = (A i).comp (C (2*(i+1))))
    (ok : ∀ j z, (ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z) → (ChainIn X (C j z) ∧ IsSmoothChain (C j z) ∧ IsCycle (C j z)))
    (a : ℂ) (T : ∀ m, AmbientForm (HSpace n) (2*(m+1)))
    (step : ∀ m < r, ∀ u, (ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) →
      period (T (m+1)) u = a * period (T m) (C (2*(m+1)) u))
    (m : ℕ) (hm : m ≤ r)
    {u : Chain (2*(m+1)) (HSpace n)} (hu : (ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u)) :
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

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1.H3 := by
  intro amb cup inv st n r X hx hr P L cl nz C A η test
  obtain ⟨W,a,traceW,flatW,read⟩ := amb n (r+2) X hx (room hx) L cl nz
  obtain ⟨T,ty,flat,wedge,E,diff⟩ := inv n r X hx hr W traceW flatW η test
  have clX : ∀ b, ChainIn X b → L (boundary 2 b) = 0 :=
    fun b ib => cl _ (fun s hs t => in_projective hx.1 (ib s hs t))
  have rd : ∀ z, (ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z) → period W z = a * (L z : ℂ) :=
    fun z hz => read z ⟨fun s hs t => in_projective hx.1 (hz.1 s hs t),hz.2⟩
  have each (m) (hm : m < r) : ∀ u, (ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) →
      period (T (m+1)) u = a * period (T m) (C (2*(m+1)) u) :=
    cup n (r+2) X hx W L a flatW clX rd _ _ _ (flat m hm.le) (wedge m hm)
  have hβ := scale_test (a^r) ty
  obtain ⟨G,cG,rG⟩ := period_descent st hx (closed_of_test hβ)
  refine ⟨_,hβ,G,cG,fun c ic sc zc => rG c ⟨ic,sc,zc⟩,?_⟩
  intro u iu su zu
  have good : (ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) := ⟨iu,su,zu⟩
  have eq := st n (r+2) X hx (2*r+1) η (T r) E (closed_of_test test).1
    (flat r le_rfl) diff u u good good ⟨0,fun _ h => (h rfl).elim,by rw [map_zero,sub_self]⟩
  obtain ⟨last,pair⟩ := iterate C A rfl (fun _ => rfl)
    (fun _ _ hz => cut_good L clX hz) a T each r le_rfl good
  rw [eq,pair,rG _ last,scale_period]

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

end
