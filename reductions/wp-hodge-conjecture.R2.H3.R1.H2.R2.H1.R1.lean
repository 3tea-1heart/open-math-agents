import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2

/-!
# Intermediate Hodge support through finite approximate identity tests

Reduction wp-hodge-conjecture.R2.H3.R1.H2.R2.H1.R1.
Credit: @William7743. Statement by @Hennyrick, parent steps by
@matthewalbert-tech, @gdyan2022 and @William7743.

H1 is open. The degree is fixed per detector. After the mesh bound and
a finite dictionary of ambient homogeneous polynomials are given,
choose a detected cycle. Only the first vertices are tested. No centre,
projection, compact carrier, patch system or coherent sequence is given.
The tolerance depends only on the dimension N of the test space.
A matrix within 1/(N+1) of the identity entrywise is nonsingular by
strict diagonal dominance.

H2 is independent of cycles. It turns a failure of exact interpolation
on columns of projectors into a homogeneous equation on every small
sample after any linear projection. The main argument uses the parent's
minimal-persistence lemma to force all entries of any putative exact
identity to be tested on a single cycle.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1
open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2 (projective_compact min_persistent)
open Set Metric MvPolynomial Module

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k → j + 1 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary (2*k) b) = 0) → φ c ≠ 0 →
  ∃ e : ℕ, let N := finrank ℂ (homogeneousSubmodule (Fin (j+2)) ℂ e)
    ∀ δ : ℝ, 0 < δ → ∀ Q : Finset (MvPolynomial (Fin (n+1)) ℂ),
    ∃ a : Chain (2*k) (HSpace n), ChainIn X a ∧ IsCycle a ∧ φ a ≠ 0 ∧
      (∀ s ∈ a.support, ∀ t, dist (s t) (s (_root_.stdSimplex.vertex 0)) < δ) ∧
      ∀ x : Fin N → HSpace n,
        (∀ i, ∃ s ∈ a.support, x i = s (_root_.stdSimplex.vertex 0)) →
        ∀ (b : Fin N → Fin (n+1)) (p : Fin N → MvPolynomial (Fin (n+1)) ℂ),
        (∀ l, p l ∈ Q ∧ (p l).IsHomogeneous e) →
        ∃ i l, 1 / ((N:ℝ)+1) ≤
          dist (eval (fun r => x i (r,b i)) (p l)) (if i = l then (1:ℂ) else 0)

def H2 : Prop :=
  ∀ (n j e : ℕ) (K : Set (HSpace n)),
    let N := finrank ℂ (homogeneousSubmodule (Fin (j+2)) ℂ e)
    (∀ x : Fin N → HSpace n, (∀ i, x i ∈ K) →
      ∀ (b : Fin N → Fin (n+1)) (p : Fin N → MvPolynomial (Fin (n+1)) ℂ),
      (∀ l, (p l).IsHomogeneous e) →
      ∃ i l, eval (fun r => x i (r,b i)) (p l) ≠ if i = l then (1:ℂ) else 0) →
    ∀ (L : Fin (j+2) → Fin (n+1) → ℂ) (A : Finset (Fin (n+1) → ℂ)),
      (∀ z ∈ A, z ≠ 0 ∧ projPt z ∈ K) → A.card ≤ N →
      ∃ p : MvPolynomial (Fin (j+2)) ℂ, p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z ∈ A, eval (fun q => ∑ r, L q r * z r) p = 0

lemma common_budgets {ι P : Type} [Fintype ι] (r : ι → ℝ) (pos : ∀ i, 0 < r i)
    (Q : ι → Finset P) (A : Finset P) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i, δ ≤ r i) ∧
      ∃ T : Finset P, A ⊆ T ∧ ∀ i, Q i ⊆ T := by
  classical
  let S := insert (1:ℝ) (Finset.univ.image r)
  obtain ⟨a, ha, least⟩ := Finset.exists_min_image S id
    ⟨1, Finset.mem_insert_self _ _⟩
  have p : 0 < a := by
    rcases Finset.mem_insert.mp ha with rfl | hi
    · exact zero_lt_one
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    exact pos i
  refine ⟨a,p,fun i => least (r i) (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem r (Finset.mem_univ i))), A ∪ Finset.univ.biUnion Q,
    Finset.subset_union_left, ?_⟩
  intro i
  exact Finset.Subset.trans (Finset.subset_biUnion_of_mem Q (Finset.mem_univ i))
    Finset.subset_union_right

lemma entry_neighbourhood {n N : ℕ} (x : Fin N → HSpace n)
    (b : Fin N → Fin (n+1)) (p : Fin N → MvPolynomial (Fin (n+1)) ℂ)
    (exactly : ∀ i l, eval (fun r => x i (r,b i)) (p l) =
      if i = l then (1:ℂ) else 0) :
    ∃ U : Fin N → Set (HSpace n), (∀ i, IsOpen (U i)) ∧ (∀ i, x i ∈ U i) ∧
      ∀ i y, y ∈ U i → ∀ l, dist (eval (fun r => y (r,b i)) (p l))
          (if i = l then (1:ℂ) else 0) < 1 / ((N:ℝ)+1) := by
  let f (i l : Fin N) (y : HSpace n) := eval (fun r => y (r,b i)) (p l)
  let U (i : Fin N) := ⋂ l, f i l ⁻¹' ball (if i = l then (1:ℂ) else 0) (1 / ((N:ℝ)+1))
  refine ⟨U, ?_, ?_, fun i y hy l => Metric.mem_ball.mp (Set.mem_iInter.mp hy l)⟩
  · intro i
    apply isOpen_iInter_of_finite
    intro l
    have cf : Continuous (f i l) :=
      (p l).continuous_eval.comp (continuous_pi fun r => continuous_apply (r,b i))
    exact isOpen_ball.preimage cf
  · intro i
    apply mem_iInter.mpr
    intro l
    change eval (fun r => x i (r,b i)) (p l) ∈ ball (if i = l then (1:ℂ) else 0) (1 / ((N:ℝ)+1))
    rw [exactly i l]
    exact Metric.mem_ball_self (by positivity)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2.H1 := by
  classical
  intro finite algebra n d X hx k j hk kj jd jk jn c ic sc zc per old φ cl nz
  obtain ⟨e, challenge⟩ := finite n d X hx k j hk kj jd jk jn c ic sc zc per old φ cl nz
  let N := finrank ℂ (homogeneousSubmodule (Fin (j+2)) ℂ e)
  let first (s : Simplex (2*k) (HSpace n)) := s (_root_.stdSimplex.vertex 0)
  let P (V : Set (HSpace n)) :=
    ∀ δ : ℝ, 0 < δ → ∀ Q : Finset (MvPolynomial (Fin (n+1)) ℂ),
    ∃ a : Chain (2*k) (HSpace n), ChainIn X a ∧ IsCycle a ∧ φ a ≠ 0 ∧
      (∀ s ∈ a.support, ∀ t, dist (s t) (first s) < δ) ∧
      (∀ s ∈ a.support, first s ∈ V) ∧
      ∀ x : Fin N → HSpace n, (∀ i, ∃ s ∈ a.support, x i = first s) →
        ∀ (b : Fin N → Fin (n+1)) (p : Fin N → MvPolynomial (Fin (n+1)) ℂ),
        (∀ l, p l ∈ Q ∧ (p l).IsHomogeneous e) →
        ∃ i l, 1 / ((N:ℝ)+1) ≤
          dist (eval (fun r => x i (r,b i)) (p l)) (if i = l then (1:ℂ) else 0)
  have init : ∀ V, IsOpen V → X ⊆ V → P V := by
    intro V _ xv δ pos Q
    obtain ⟨a,ia,za,na,mesh,tests⟩ := challenge δ pos Q
    exact ⟨a,ia,za,na,mesh,fun s hs => xv (ia s (Finsupp.mem_support_iff.mp hs) _),tests⟩
  obtain ⟨K,kx,ck,persist,small⟩ := min_persistent P (projective_compact hx.1) init
  have equations := algebra n j e K
  have block : ∀ x : Fin N → HSpace n, (∀ i, x i ∈ K) →
      ∀ (b : Fin N → Fin (n+1)) (p : Fin N → MvPolynomial (Fin (n+1)) ℂ),
      (∀ l, (p l).IsHomogeneous e) →
      ∃ i l, eval (fun r => x i (r,b i)) (p l) ≠ if i = l then (1:ℂ) else 0 := by
    intro x xi b p hp
    by_contra! full
    obtain ⟨U,op,hit,close⟩ := entry_neighbourhood x b p full
    have fails (i : Fin N) : ∃ V, IsOpen V ∧ K \ U i ⊆ V ∧ ¬ P V := by
      have bad := small (K \ U i) sdiff_subset (ck.diff (op i))
        (fun sub => (sub (xi i)).2 (hit i))
      push Not at bad
      exact bad
    choose V ov outside bad using fails
    unfold P at bad
    push Not at bad
    choose r pos Q refuse using bad
    obtain ⟨δ,hδ,le,T,dict,inc⟩ := common_budgets r pos Q (Finset.univ.image p)
    let W := ⋂ i, U i ∪ V i
    have ow : IsOpen W := isOpen_iInter_of_finite fun i => (op i).union (ov i)
    have kw : K ⊆ W := by
      intro y hy
      apply mem_iInter.mpr
      intro i
      by_cases h : y ∈ U i
      · exact Or.inl h
      exact Or.inr (outside i ⟨hy,h⟩)
    obtain ⟨a,ia,za,na,mesh,near,test⟩ := persist W ow kw δ hδ T
    have hits (i : Fin N) : ∃ s ∈ a.support, first s ∈ U i := by
      by_contra! miss
      have inside : ∀ s ∈ a.support, first s ∈ V i :=
        fun s hs => (mem_iInter.mp (near s hs) i).resolve_left (miss s hs)
      have fail := refuse i a ia za na
        (fun s hs t => (mesh s hs t).trans_le (le i)) inside
      obtain ⟨y,sel,b',p',ok,lt⟩ := fail
      obtain ⟨u,l,h⟩ := test y sel b' p' (fun l => ⟨inc i (ok l).1,(ok l).2⟩)
      exact (lt u l).not_ge h
    choose s hs hsU using hits
    obtain ⟨i,l,h⟩ := test (fun i => first (s i)) (fun i => ⟨s i,hs i,rfl⟩) b p
      (fun l => ⟨dict (Finset.mem_image_of_mem p (Finset.mem_univ l)),hp l⟩)
    exact (close i _ (hsU i) l).not_ge h
  refine ⟨K,kx,ck,⟨K,kx,fun _ => K, fun _ => ⟨ck.isClosed,kx⟩,
    fun y hy => ⟨0,hy⟩,?_,?_⟩,?_⟩
  · intro i l _
    simp
  · intro i L
    refine ⟨e,?_⟩
    simpa only [union_self] using equations block L
  · intro W ow kw
    obtain ⟨δ,hd,sub⟩ := ck.exists_thickening_subset_open ow kw
    have fromK : K ⊆ thickening (δ/2) K :=
      fun y hy => mem_thickening_iff.mpr ⟨y,hy,by rw [dist_self]; positivity⟩
    obtain ⟨a,ia,za,na,mesh,near,_⟩ :=
      persist _ isOpen_thickening fromK (δ/2) (by positivity) ∅
    refine ⟨a,?_,za,na⟩
    intro s hs t
    have mem := Finsupp.mem_support_iff.mpr hs
    obtain ⟨y,hy,dy⟩ := mem_thickening_iff.mp (near s mem)
    refine ⟨ia s hs t,sub (mem_thickening_iff.mpr ⟨y,hy,?_⟩)⟩
    exact (dist_triangle _ (first s) _).trans_lt
      ((add_lt_add (mesh s mem t) dy).trans_eq (add_halves δ))

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1

