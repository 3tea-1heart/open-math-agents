import OMAReductions.R_wp_hodge_conjecture_R1_H3_R2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fin.Tuple.Basic

/-!
# An ambient cap and the residual cycle off a linear section

Credit: @William7743. Statement by @Hennyrick. R1 by @AnilAlapati.
The parent R1.H3.R2 is my reduction. The elementary chain lemmas it
provides credit @matthewalbert-tech. The general front and rear face
identities below adapt my proof of the Chern cap reduction.
-- Source: https://github.com/William7743/open-math-agents/blob/cad558dfa80a318c49342e1bcea07d61bb474f3a/reductions/wp-hodge-conjecture.R2.H1.R2.H4.R1.lean
The separation argument uses the parent and the smooth simplex
conventions in @tharunekam's proof of the ordinary support step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)

Write h for the polarization, p = 2(d-1-k) and, when d ≤ 2k, m = 2k-d.
Below, X is connected, Y is the reduced smooth hyperplane section,
and B is the smooth underlying common zero set of m+1 linear equations
when needed. The required dimensions force the complete intersections
to be proper. Multiplicities in these equations only change the nonzero
rational factors in the class of Y and the class of B.

Classical meaning of the proposed inputs, external to this Lean proof:
H1 follows from Bertini, connectedness and smooth fundamental cycles.
H2 tests rational cohomology. The front and rear sum is the evaluation
of a cup product on the chosen top cycle. If it vanishes for all M,
Poincare duality gives h L = 0. When 2k < d this suffices by hard
Lefschetz. Otherwise L also restricts to zero on U, the complement of B.
Purity gives a Gysin preimage on B of degree p. This lifts from X by
weak Lefschetz since dim B = p+1. Even for a set-theoretic complete
intersection the complement is covered by m+1 affine opens with affine
intersections, giving the required relative vanishing by duality.
Now L = h^(m+1) b up to scale, and h^(m+2) is injective in degree p.

For H3 and d ≤ 2k, apply the inverse of h^(m+2) to the Gysin image of
the test class on Y. Multiply the result by h^(m+1), dividing by the
factor in [Y]. This has the required type and pairing. It vanishes on
U since there h comes from projective m-space. For d = 2k+1 use the
inverse of h on degree d-1. For d > 2k+1 use weak Lefschetz on Y.
These arguments use smooth singular comparison and forms on the
embedded variety. For the classical Lefschetz theorems see Voisin,
Hodge structures and the topology of algebraic varieties, 2.13-2.14:
https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf
H4 is only the single-simplex Stokes input.

The formal proof uses joint injectivity to produce one cap with an
ordinary closed rational cochain M, one smooth residual cycle in U and
a smooth boundary. The two cycles are first obtained without type.
The test transfer and Stokes give their separate periods. The proof
checks the face signs including the shared vertex, smooth extensions,
and the change in the dimension of the chart tests. The four inputs
are explicit premises, and the parent is not invoked as a theorem.
-/

open OMA.S_wp_hodge_conjecture Set
open OMA.R_wp_hodge_conjecture_R1_H3_R2
open scoped BigOperators ContDiff

namespace OMA.R_wp_hodge_conjecture_R1_H3_R2_H2_R1

/-- A smooth hyperplane with a nonbounding smooth top cycle, and, when
d ≤ 2k, a smooth linear section of codimension 2k-d+1. The two sections
can be chosen independently. -/
def H1 : Prop :=
  ∀ (n d k : ℕ), 2 ≤ k → k < d →
  ∀ X : Set (HSpace n), SmoothProj n d X →
  ∃ p : ℕ, 2*k+p = 2*(d-1) ∧
  ∃ Y U : Set (HSpace n), Y ⊆ X ∧ U ⊆ X ∧ SmoothProj n (d-1) Y ∧
    (∃ l : Fin (n+1) → ℂ, Y = {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (∑ i, l i * z i) = 0}) ∧
    ((2*k < d ∧ U = ∅) ∨ ∃ m, d+m = 2*k ∧
      (∃ A : Fin (m+1) → Fin (n+1) → ℂ,
        U = {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
          (fun a => ∑ i, A a i * z i) ≠ 0}) ∧ SmoothProj n (p+1) (X \ U)) ∧
  ∃ t : Chain (2*k+p) (HSpace n), ChainIn Y t ∧ IsSmoothChain t ∧ IsCycle t ∧
    ¬ ∃ b, ChainIn Y b ∧ boundary (2*k+p) b = t

/-- Ordinary joint injectivity of restriction to the open and cup with
the hyperplane. L need only be closed on smooth chains. M is an ordinary
closed cochain. There are no Hodge type assumptions. -/
def H2 : Prop :=
  ∀ (n d k : ℕ), 2 ≤ k → k < d →
  ∀ X : Set (HSpace n), SmoothProj n d X →
  ∀ p : ℕ, 2*k+p = 2*(d-1) →
  ∀ Y U : Set (HSpace n), Y ⊆ X → U ⊆ X → SmoothProj n (d-1) Y →
    (∃ l : Fin (n+1) → ℂ, Y = {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (∑ i, l i * z i) = 0}) →
    ((2*k < d ∧ U = ∅) ∨ ∃ m, d+m = 2*k ∧
      (∃ A : Fin (m+1) → Fin (n+1) → ℂ,
        U = {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
          (fun a => ∑ i, A a i * z i) ≠ 0}) ∧ SmoothProj n (p+1) (X \ U)) →
  ∀ t : Chain (2*k+p) (HSpace n), ChainIn Y t → IsSmoothChain t → IsCycle t →
    (¬ ∃ b, ChainIn Y b ∧ boundary (2*k+p) b = t) →
  let F : Simplex (2*k+p) (HSpace n) → Simplex p (HSpace n) := fun σ =>
    σ.comp ⟨_root_.stdSimplex.map (fun i : Fin (p+1) =>
      (⟨i.val, by omega⟩ : Fin (2*k+p+1))), _root_.stdSimplex.continuous_map _⟩
  let G : Simplex (2*k+p) (HSpace n) → Simplex (2*k) (HSpace n) := fun σ =>
    σ.comp ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) =>
      (⟨p+i.val, by omega⟩ : Fin (2*k+p+1))), _root_.stdSimplex.continuous_map _⟩
  ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → IsSmoothChain b → L (boundary (2*k) b) = 0) →
    (∀ a, ChainIn U a → IsSmoothChain a → IsCycle a → L a = 0) →
    (∀ M : Chain p (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → M (boundary p b) = 0) →
      (∑ σ ∈ t.support, (t σ * M (Finsupp.single (F σ) 1)) •
        L (Finsupp.single (G σ) 1)) = 0) →
    ∀ a, ChainIn X a → IsSmoothChain a → IsCycle a → L a = 0

/-- Transfer one off-diagonal test from Y to X. Only the pairings
against restrictions of ambient cochains are specified. In the range
d ≤ 2k the transfer must also have zero periods away from the linear base. -/
def H3 : Prop :=
  ∀ (n d k : ℕ), 2 ≤ k → k < d →
  ∀ X : Set (HSpace n), SmoothProj n d X →
  ∀ p : ℕ, 2*k+p = 2*(d-1) →
  ∀ Y U : Set (HSpace n), Y ⊆ X → U ⊆ X → SmoothProj n (d-1) Y →
    (∃ l : Fin (n+1) → ℂ, Y = {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (∑ i, l i * z i) = 0}) →
    ((2*k < d ∧ U = ∅) ∨ ∃ m, d+m = 2*k ∧
      (∃ A : Fin (m+1) → Fin (n+1) → ℂ,
        U = {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
          (fun a => ∑ i, A a i * z i) ≠ 0}) ∧ SmoothProj n (p+1) (X \ U)) →
  ∀ t : Chain (2*k+p) (HSpace n), ChainIn Y t → IsSmoothChain t → IsCycle t →
    (¬ ∃ b, ChainIn Y b ∧ boundary (2*k+p) b = t) →
  let F : Simplex (2*k+p) (HSpace n) → Simplex p (HSpace n) := fun σ =>
    σ.comp ⟨_root_.stdSimplex.map (fun i : Fin (p+1) =>
      (⟨i.val, by omega⟩ : Fin (2*k+p+1))), _root_.stdSimplex.continuous_map _⟩
  let G : Simplex (2*k+p) (HSpace n) → Simplex (2*k) (HSpace n) := fun σ =>
    σ.comp ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) =>
      (⟨p+i.val, by omega⟩ : Fin (2*k+p+1))), _root_.stdSimplex.continuous_map _⟩
  ∀ η, OffDiagonalTest Y (d-1) k η →
    ∃ ξ, OffDiagonalTest X d k ξ ∧
      (∀ a, ChainIn U a → IsSmoothChain a → IsCycle a → period ξ a = 0) ∧
      ∀ M : Chain p (HSpace n) →ₗ[ℚ] ℚ,
        (∀ b, ChainIn X b → M (boundary p b) = 0) →
        (∑ σ ∈ t.support, (t σ * M (Finsupp.single (F σ) 1)) • simplexPeriod η (G σ)) =
        (∑ σ ∈ t.support, (t σ * M (Finsupp.single (F σ) 1)) • simplexPeriod ξ (G σ))

/-- Stokes on a single smooth simplex, for tangentially closed forms. -/
def H4 : Prop :=
  ∀ (n d k : ℕ), 2 ≤ k → k < d →
  ∀ X : Set (HSpace n), SmoothProj n d X →
  ∀ ξ, OffDiagonalTest X d k ξ →
  ∀ s : Simplex (2*k+1) (HSpace n), (∀ x, s x ∈ X) → IsSmoothSimplex s →
    period ξ (boundary (2*k) (Finsupp.single s 1)) = 0

section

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

end

section

variable {j p t n d k : ℕ}

lemma smooth_precompose {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (f : Fin (p+1) → Fin (j+1)) :
    IsSmoothSimplex (s.comp ⟨_root_.stdSimplex.map f,_root_.stdSimplex.continuous_map _⟩) := by
  obtain ⟨g,dg,eg⟩ := hs
  let a : Param p → Fin (p+1) → ℝ := fun x => Fin.cons (1 - ∑ i, x i) x
  have da (l : ℕ) : ContDiff ℝ l a := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [a,Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
    · simp only [a,Fin.cons_succ]
      exact contDiff_apply ℝ ℝ i
  have ea (x : BarySimplex p) : a (fun i => x.val i.succ) = x.val := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [a,Fin.cons_zero]
      have hx := x.property.2
      rw [Fin.sum_univ_succ] at hx
      linarith
    · simp [a]
  let h : (Fin (p+1) → ℝ) →L[ℝ] (Fin (j+1) → ℝ) :=
    (FunOnFinite.linearMap ℝ ℝ f).toContinuousLinearMap
  let r : Param p → Param j := fun x i => h (a x) i.succ
  have dr (l : ℕ) : ContDiff ℝ l r := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ ℝ i.succ).comp (h.contDiff.comp (da l))
  refine ⟨g ∘ r,fun l => (dg l).comp (dr l),fun x => ?_⟩
  change g (fun i => h (a (fun i => x.val i.succ)) i.succ) =
    s (_root_.stdSimplex.map f x)
  rw [ea]
  exact eg (_root_.stdSimplex.map f x)

lemma smooth_plus {a b : Chain j (HSpace n)} (ha : IsSmoothChain a)
    (hb : IsSmoothChain b) : IsSmoothChain (a+b) := by
  intro s hs
  by_cases h : a s = 0
  · exact hb _ (by simpa only [Finsupp.add_apply,h,zero_add] using hs)
  · exact ha _ h

lemma smooth_times {a : Chain j (HSpace n)} (q : ℚ) (ha : IsSmoothChain a) :
    IsSmoothChain (q • a) := by
  intro s hs
  rw [Finsupp.smul_apply] at hs
  exact ha _ (right_ne_zero_of_smul hs)

lemma smooth_null : IsSmoothChain (0 : Chain j (HSpace n)) :=
  fun _ h => False.elim (h rfl)

lemma restrict_test {X Y : Set (HSpace n)} (h : Y ⊆ X)
    {η : AmbientForm (HSpace n) (2*k)} (he : OffDiagonalTest X d k η) :
    OffDiagonalTest Y (d-1) k η := by
  obtain ⟨dη,a,b,ab,ne,tan⟩ := he
  refine ⟨dη,a,b,ab,ne,?_⟩
  intro U g hg u hu
  let P : HChartSpace d →L[ℂ] HChartSpace (d-1) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨i.val,by omega⟩
  let I : HChartSpace (d-1) →L[ℂ] HChartSpace d :=
    ContinuousLinearMap.pi fun i => if ok : i.val < d-1 then
      ContinuousLinearMap.proj ⟨i.val,ok⟩ else 0
  have ri (x) : P (I x) = x := by
    ext i
    change (if ok : i.val < d-1 then
      (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (d-1) => ℂ) ⟨i.val,ok⟩)
      else 0) x = _
    rw [dif_pos i.isLt]
    rfl
  have h' : HolLiftInto X (P ⁻¹' U) (g ∘ P) :=
    ⟨hg.1.preimage P.continuous,hg.2.1.comp P.differentiable.differentiableOn
      (fun _ y => y),fun x hx => ⟨(hg.2.2 _ hx).1,h (hg.2.2 _ hx).2⟩⟩
  have hI : I u ∈ P ⁻¹' U := by change P (I u) ∈ U; rwa [ri]
  obtain ⟨closed,typ⟩ := tan _ _ h' (I u) hI
  let f := fun x => projPt (g x)
  have de (x) : fderiv ℝ (f ∘ P) (I u) (I x) = fderiv ℝ f u x := by
    by_cases hd : DifferentiableAt ℝ (f ∘ P) (I u)
    · have eq : (f ∘ P) ∘ I = f := by funext y; simp only [Function.comp_apply,ri]
      have e := fderiv_comp u hd (I.differentiable.restrictScalars ℝ).differentiableAt
      rw [eq] at e
      rw [e]
      change _ = fderiv ℝ (f ∘ P) (I u) (fderiv ℝ (I.restrictScalars ℝ) u x)
      rw [ContinuousLinearMap.fderiv]
      rfl
    · have hn : ¬ DifferentiableAt ℝ f u := by
        intro hf
        apply hd
        exact DifferentiableAt.comp (I u) (by rwa [ri] : DifferentiableAt ℝ f (P (I u)))
          (P.differentiable.restrictScalars ℝ).differentiableAt
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hn]
      rfl
  constructor
  · intro v
    have l := closed (fun i => I (v i))
    change extDeriv η (f (P (I u))) (fun i => fderiv ℝ (f ∘ P) (I u) (I (v i))) = 0 at l
    simp only [de,ri] at l
    exact l
  · intro z hz v
    have l := typ z hz (fun i => I (v i))
    change η (f (P (I u))) (fun i => fderiv ℝ (f ∘ P) (I u) (z • I (v i))) =
      (z ^ a * (star z) ^ b) * η (f (P (I u)))
        (fun i => fderiv ℝ (f ∘ P) (I u) (I (v i))) at l
    simp only [← I.map_smul,de,ri] at l
    exact l

end

section

variable {j p t n d k : ℕ} {E : Type} [TopologicalSpace E]
variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

variable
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

include hc in
lemma cap_sum {A : Type} [AddCommGroup A] [Module ℚ A]
    (δ : t+p=j) (M : Chain p E →ₗ[ℚ] ℚ) (c : Chain j E)
    (L : Chain t E →ₗ[ℚ] A) :
    L (C₀ p t δ M c) = ∑ s ∈ c.support,
      (c s * M (Finsupp.single (fr p t δ s) 1)) •
        L (Finsupp.single (bk p t δ s) 1) := by
  calc
    _ = L (C₀ p t δ M (∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ))) := by
      rw [atom_decomp]
    _ = _ := by
      simp only [map_sum,map_smul,hc,smul_smul]

include hc in
lemma cap_parameter (δ : t+p=j) (c : Chain j E) :
    ∃ R : (Chain p E →ₗ[ℚ] ℚ) →ₗ[ℚ] Chain t E,
      ∀ M, R M = C₀ p t δ M c := by
  refine ⟨⟨⟨fun M => C₀ p t δ M c,?_⟩,?_⟩,fun M => rfl⟩
  · intro M N
    change C₀ p t δ (M+N) c = (C₀ p t δ M+C₀ p t δ N) c
    apply on_eq
    intro s _
    rw [LinearMap.add_apply,hc,hc,hc,LinearMap.add_apply,add_smul]
  · intro q M
    change C₀ p t δ (q • M) c = (q • C₀ p t δ M) c
    apply on_eq
    intro s _
    rw [LinearMap.smul_apply,hc,hc,LinearMap.smul_apply,smul_assoc]

include hf hb hc in
lemma cap_is_cycle {X : Set E} (δ : t+p=j)
    (M : Chain p E →ₗ[ℚ] ℚ) (cl : ∀ b, ChainIn X b → M (boundary p b) = 0)
    {c : Chain j E} (ic : ChainIn X c) (zc : IsCycle c) :
    IsCycle (C₀ p t δ M c) := by
  cases t with
  | zero => trivial
  | succ t =>
    cases j with
    | zero => omega
    | succ j =>
      have eq : t+p=j := by omega
      have key := cap_boundary hf hb hc eq M c
      have az : C₀ (p+1) t (show t+(p+1)=j+1 by omega) (M.comp (boundary p)) c =
          (0 : Chain (j+1) E →ₗ[ℚ] Chain t E) c := by
        apply on_eq
        intro s hs
        rw [hc,LinearMap.comp_apply,cl _ (single_in _ ?_),zero_smul]
        · rfl
        · rw [hf]
          exact fun x => ic _ hs _
      change boundary j c = 0 at zc
      rw [zc,map_zero,az,LinearMap.zero_apply,zero_add] at key
      exact (smul_eq_zero.mp key.symm).resolve_left (by simp)

end

section

variable {j p n : ℕ}

/-- The ordinary test controls a subspace of actual chains. The three
summands are a linear family of representatives, smooth cycles on U,
and boundaries of smooth chains in X. -/
lemma separate_caps (X U : Set (HSpace n))
    (R : (Chain p (HSpace n) →ₗ[ℚ] ℚ) →ₗ[ℚ] Chain j (HSpace n))
    (c : Chain j (HSpace n))
    (test : ∀ L : Chain j (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → IsSmoothChain b → L (boundary j b) = 0) →
      (∀ a, ChainIn U a → IsSmoothChain a → IsCycle a → L a = 0) →
      (∀ M : Chain p (HSpace n) →ₗ[ℚ] ℚ,
        (∀ b, ChainIn X b → M (boundary p b) = 0) → L (R M) = 0) → L c = 0) :
    ∃ M : Chain p (HSpace n) →ₗ[ℚ] ℚ,
        (∀ b, ChainIn X b → M (boundary p b) = 0) ∧
      ∃ u : Chain j (HSpace n), ChainIn U u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ IsSmoothChain b ∧ boundary j b = c - (R M + u) := by
  let W : Submodule ℚ (Chain j (HSpace n)) := {
    carrier := {x | ∃ M : Chain p (HSpace n) →ₗ[ℚ] ℚ,
        (∀ b, ChainIn X b → M (boundary p b) = 0) ∧
      ∃ u : Chain j (HSpace n), ChainIn U u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ IsSmoothChain b ∧ boundary j b = x - (R M + u)}
    zero_mem' := ⟨0,fun _ _ => rfl,0,chainIn_zero' _,smooth_null,isCycle_zero',
      0,chainIn_zero' _,smooth_null,by simp⟩
    add_mem' := by
      rintro x y ⟨M,cM,u,iu,su,zu,b,ib,sb,eb⟩ ⟨N,cN,v,iv,sv,zv,a,ia,sa,ea⟩
      refine ⟨M+N,?_,u+v,chainIn_add iu iv,smooth_plus su sv,add_cycles zu zv,
        b+a,chainIn_add ib ia,smooth_plus sb sa,?_⟩
      · intro z hz
        rw [LinearMap.add_apply,cM z hz,cN z hz,add_zero]
      · rw [map_add,eb,ea,map_add]
        abel
    smul_mem' := by
      rintro q x ⟨M,cM,u,iu,su,zu,b,ib,sb,eb⟩
      refine ⟨q • M,?_,q • u,scale_in q iu,smooth_times q su,scale_cycle q zu,
        q • b,scale_in q ib,smooth_times q sb,?_⟩
      · intro z hz
        rw [LinearMap.smul_apply,cM z hz,smul_zero]
      · rw [map_smul,eb,map_smul,smul_sub,smul_add] }
  change c ∈ W
  by_contra bad
  obtain ⟨L,nz,v⟩ := Submodule.exists_le_ker_of_notMem bad
  apply nz
  apply test L
  · intro b ib sb
    exact v ⟨0,fun _ _ => rfl,0,chainIn_zero' _,smooth_null,isCycle_zero',b,ib,sb,by simp⟩
  · intro a ia sa za
    exact v ⟨0,fun _ _ => rfl,a,ia,sa,za,0,chainIn_zero' _,smooth_null,by simp⟩
  · intro M cM
    exact v ⟨M,cM,0,chainIn_zero' _,smooth_null,isCycle_zero',
      0,chainIn_zero' _,smooth_null,by simp⟩

lemma period_linear (η : AmbientForm (HSpace n) j) :
    ∃ A : Chain j (HSpace n) →ₗ[ℚ] ℂ,
      (∀ c, A c = period η c) ∧ ∀ s, A (Finsupp.single s 1) = simplexPeriod η s := by
  refine ⟨Finsupp.linearCombination ℚ (simplexPeriod η),?_,?_⟩
  · intro c
    simp only [Finsupp.linearCombination_apply,period,Rat.smul_def]
  · intro s
    rw [Finsupp.linearCombination_single,one_smul]

end

section

variable {j p t n d k : ℕ} {E : Type} [TopologicalSpace E]
variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

variable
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

include hb hc in
lemma smooth_cap (δ : t+p=j) (M : Chain p (HSpace n) →ₗ[ℚ] ℚ)
    (c : Chain j (HSpace n)) (sc : IsSmoothChain c) :
    IsSmoothChain (C₀ p t δ M c) := by
  classical
  intro s hs
  by_contra bad
  apply hs
  rw [← atom_decomp c,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  rw [map_smul,hc,Finsupp.smul_apply,Finsupp.smul_apply]
  have ne : s ≠ bk p t δ σ := by
    intro e
    apply bad
    rw [e,hb]
    exact smooth_precompose (sc σ (Finsupp.mem_support_iff.mp hσ)) _
  rw [Finsupp.single_eq_of_ne ne,smul_zero,smul_zero]

include hc in
lemma cap_period (δ : t+p=j) (M : Chain p (HSpace n) →ₗ[ℚ] ℚ)
    (c : Chain j (HSpace n)) (η : AmbientForm (HSpace n) t) :
    period η (C₀ p t δ M c) = ∑ s ∈ c.support,
      (c s * M (Finsupp.single (fr p t δ s) 1)) • simplexPeriod η (bk p t δ s) := by
  obtain ⟨A,a,z⟩ := period_linear η
  rw [← a,cap_sum hc]
  exact Finset.sum_congr rfl fun s _ => by rw [z]

lemma read_periods (stokes : H4)
    {X : Set (HSpace n)} (hx : SmoothProj n d X) (lo : 2 ≤ k) (hi : k < d)
    {c v u : Chain (2*k) (HSpace n)} {b : Chain (2*k+1) (HSpace n)}
    (ib : ChainIn X b) (sb : IsSmoothChain b) (eb : boundary (2*k) b = c-(v+u))
    (dc : ∀ η, OffDiagonalTest X d k η → period η c = 0)
    (η : AmbientForm (HSpace n) (2*k)) (hη : OffDiagonalTest X d k η) :
    period η v + period η u = 0 := by
  obtain ⟨A,a,_⟩ := period_linear η
  have z : A (boundary (2*k) b) = (0 : Chain (2*k+1) (HSpace n) →ₗ[ℚ] ℂ) b := by
    change (A.comp (boundary (2*k))) b = _
    apply on_eq
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.zero_apply,a]
    exact stokes n d k lo hi X hx η hη s (ib _ hs) (sb _ hs)
  rw [LinearMap.zero_apply,eb,map_sub,map_add,a,a,a,dc η hη,zero_sub,neg_eq_zero] at z
  exact z

lemma supported_empty {a : Chain j (HSpace n)} (h : ChainIn ∅ a) : a = 0 := by
  ext s
  by_contra ne
  exact h s ne (_root_.stdSimplex.vertex 0)

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H3_R2.H2 := by
  classical
  intro chooseFlag ordinary transfer stokes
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
  intro n d k lo hi X hx c ic sc zc dc
  obtain ⟨p,dim,Y,U,sy,su,hy,lin,flag,t,it,st,zt,top⟩ := chooseFlag n d k lo hi X hx
  have test := ordinary n d k lo hi X hx p dim Y U sy su hy lin flag t it st zt top
  have pair := transfer n d k lo hi X hx p dim Y U sy su hy lin flag t it st zt top
  obtain ⟨R,r⟩ := cap_parameter hc (show 2*k+p=2*k+p from rfl) t
  obtain ⟨M,cl,u,iu,su',zu,b,ib,sb,eb⟩ :=
    separate_caps X U R c (by
      intro L bl ul ml
      apply test L bl ul _ c ic sc zc
      intro N clN
      have val := ml N clN
      rw [r,cap_sum hc rfl] at val
      exact val)
  rw [r] at eb
  let v := C₀ p (2*k) rfl M t
  have hxy := chainIn_mono sy it
  have iv : ChainIn Y v := cap_in hb hc rfl M it
  have sv : IsSmoothChain v := smooth_cap hb hc rfl M t st
  have zv : IsCycle v := cap_is_cycle hf hb hc rfl M cl hxy zt
  have value (ξ) (hξ : OffDiagonalTest X d k ξ) : period ξ v + period ξ u = 0 :=
    read_periods stokes hx lo hi ib sb eb dc ξ hξ
  have dv : ∀ η, OffDiagonalTest Y (d-1) k η → period η v = 0 := by
    intro η hη
    obtain ⟨ξ,hξ,away,agree⟩ := pair η hη
    have z := value ξ hξ
    rw [away u iu su' zu,add_zero] at z
    rw [← z]
    unfold v
    rw [cap_period hc rfl,cap_period hc rfl]
    exact agree M cl
  have du : ∀ ξ, OffDiagonalTest X d k ξ → period ξ u = 0 := by
    intro ξ hξ
    have z := value ξ hξ
    rw [dv ξ (restrict_test sy hξ),zero_add] at z
    exact z
  refine ⟨Y,sy,hy,v,u,iv,sv,zv,dv,chainIn_mono su iu,su',zu,du,?_,b,ib,eb⟩
  rcases flag with ⟨_,e⟩|⟨m,dm,⟨A,eq⟩,_⟩
  · left
    rw [e] at iu
    exact supported_empty iu
  · right
    refine ⟨m,dm,A,?_⟩
    rw [eq] at iu
    exact fun s hs x => (iu _ hs x).2

end OMA.R_wp_hodge_conjecture_R1_H3_R2_H2_R1
