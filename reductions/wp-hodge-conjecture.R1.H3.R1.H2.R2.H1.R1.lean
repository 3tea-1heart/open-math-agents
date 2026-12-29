import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A finite weighted rank criterion for the simultaneous rounded Gram problem

Credit to @William7743. The statement is by @Hennyrick, the initial split
by @AnilAlapati, the upper branch by @jimmyvosika and its finite Gram
reduction by @William7743.

This is a conditional reduction. H1 asks for a weighted sample for each
finite panel of detectable forms and an arbitrarily small unnormalised
mean square row error. Neither total weight nor sample size is bounded.
H2 compares an individual short-tuple cocycle with a smooth closed form.
Neither input contains a simultaneous choice on the prescribed net.

The proof chooses one obstruction per possible failed subset of the
finite net and samples the resulting panel once. The error budget keeps
a witness for every obstruction after discarding inaccurate rows. The
remaining rows have a common low-dimensional approximation. Uniform
continuity allows their centres to move to nearby net points.
-/

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators ComplexConjugate

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1

/-- Normalised detector readings and an absolute squared low-rank error. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∃ D : ℕ, 0 < D ∧
    let I := Fin (k+1) → Fin (D+1)
    ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ ω ∈ F,
        (∀ z ∈ X, ‖ω z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r ω) ∧
        (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let F := fun t => projPt (g t)
            let L := fderiv ℝ F u
            ∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (F u) (fun i => L (v i)) = 0) ∧
        ∃ c : Chain (2*k) (HSpace n), ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
          (∀ α, OffDiagonalTest X d k α → period α c = 0) ∧ period ω c ≠ 0) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (x : Fin N → HSpace n) (w e : Fin N → ℝ)
      (V : Submodule ℂ (Fin N → Fin (n+1) → ℂ)),
      (∀ i, x i ∈ X) ∧ (∀ i, 0 ≤ w i) ∧
      (∀ ω ∈ F, 1 ≤ ∑ i, w i * ‖ω (x i)‖) ∧
      (∑ i, w i * e i ^ 2) < ε ∧
      Module.finrank ℂ V < Fintype.card I ∧
      ∀ i j, ∃ a ∈ V, ∀ b q,
        ‖a b q - (∑ l, star (x i (l,j)) * x b (l,q)) ^ ((k+1)*D)‖ ≤ e i

/-- Localized comparison of a nerve cocycle with a smooth closed form.
No tensor power, type constraint, or algebraic-support assertion occurs. -/
def H2 : Prop :=
  ∀ (n d j : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ r η : ℝ, 0 < r → 0 < η → η ≤ r/8 →
  ∀ T : Finset (HSpace n), (∀ x ∈ T, x ∈ X) →
  ∀ h : HSpace n → HSpace n, (∀ x ∈ X, h x ∈ T ∧ dist (h x) x < η) →
  ∀ f : (Fin (j+1) → HSpace n) → ℚ,
    (∀ v : Fin (j+2) → HSpace n, (∀ i, v i ∈ T) →
      (∀ i l, dist (v i) (v l) < r) →
      ∑ i : Fin (j+2), (-1:ℚ)^i.val * f (v ∘ i.succAbove) = 0) →
  ∀ c : Chain j (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  ∀ u, ChainIn X u → IsCycle u →
    (∃ b, ChainIn X b ∧ boundary j b = c-u) →
    (∀ s, u s ≠ 0 → ∀ a b, dist (s a) (s b) < r/4) →
    (∑ s ∈ u.support, u s * f (fun i => h (s (_root_.stdSimplex.vertex i)))) ≠ 0 →
    ∃ ω : AmbientForm (HSpace n) j, (∀ z ∈ X, ‖ω z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r ω) ∧
      (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let F := fun t => projPt (g t)
            let D := fderiv ℝ F u
            ∀ v : Fin (j+1) → HChartSpace d,
              extDeriv ω (F u) (fun i => D (v i)) = 0) ∧ period ω c ≠ 0 ∧
      ∀ z ∈ X, ω z ≠ 0 →
        ∃ v : Fin (j+1) → HSpace n, (∀ i, v i ∈ T) ∧
          (∀ i l, dist (v i) (v l) < r) ∧ (∀ i, dist (v i) z < 2*η) ∧ f v ≠ 0

lemma common_positive {I : Type} [Fintype I] (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ d i := by
  classical
  by_cases h : Nonempty I
  · letI := h
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
    exact ⟨d i, hd i, fun j => hi j (Finset.mem_univ j)⟩
  · exact ⟨1, one_pos, fun i => False.elim (h ⟨i⟩)⟩

/-- Each detector survives the same quadratic truncation.
There is no upper bound on the sum of the weights. -/
lemma survivor {A : Type} [Fintype A] (w e f : A → ℝ) {δ : ℝ}
    (hd : 0 < δ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, f i ≤ 1)
    (mass : 1 ≤ ∑ i, w i * f i)
    (err : (∑ i, w i * e i ^ 2) < δ ^ 2) :
    ∃ i, e i < δ ∧ f i ≠ 0 := by
  by_contra none
  apply (not_le_of_gt err)
  calc
    δ ^ 2 ≤ δ ^ 2 * ∑ i, w i * f i :=
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left mass (sq_nonneg δ)
    _ = ∑ i, δ ^ 2 * (w i * f i) := by rw [Finset.mul_sum]
    _ ≤ ∑ i, w i * e i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : e i < δ
      · have z : f i = 0 := by
          by_contra h
          exact none ⟨i, hi, h⟩
        rw [z, mul_zero, mul_zero]
        exact mul_nonneg (hw i) (sq_nonneg _)
      · rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (hw i)
        have top : δ ^ 2 * f i ≤ δ ^ 2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf i) (sq_nonneg δ)
        exact top.trans (pow_le_pow_left₀ hd.le (le_of_not_gt hi) 2)

/-- A tuple of more rows than the dimension of their common subspace
has singular evaluation matrix, even with repeated columns. -/
lemma singular {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    (V : Submodule ℂ (A → B → ℂ))
    (small : Module.finrank ℂ V < Fintype.card I)
    (u : I → A) (j : I → B) (f : I → A → B → ℂ) (mem : ∀ a, f a ∈ V) :
    Matrix.det (Matrix.of fun a b : I => f a (u b) (j b)) = 0 := by
  classical
  let ev : (A → B → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun z b => z (u b) (j b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro hli
  have ind : LinearIndependent ℂ f := by
    apply LinearIndependent.of_comp ev
    exact hli
  have incl : Submodule.span ℂ (Set.range f) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact mem a
  have dim := Submodule.finrank_mono incl
  rw [finrank_span_eq_card ind] at dim
  exact (not_lt_of_ge dim) small

/-- Stability of the Gram determinant under simultaneous perturbations
of points and arbitrary complex entries. -/
lemma stability {n t : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {X : Set (HSpace n)} (hX : IsCompact X) {r : ℝ} (hr : 0 < r)
    (j : I → Fin (n+1)) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : I → HSpace n, (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
      (∀ i, dist (x i) (y i) < δ) →
    ∀ E : I → I → ℂ, (∀ a b, ‖E a b‖ < δ) →
      Matrix.det (Matrix.of fun a b : I => (∑ l, star (y a (l,j a)) * y b (l,j b)) ^ t + E a b) = 0 →
      ‖Matrix.det (Matrix.of fun a b : I => (∑ l, star (x a (l,j a)) * x b (l,j b)) ^ t)‖ < r := by
  classical
  let P := (I → HSpace n) × (I → I → ℂ)
  let K : Set (I → HSpace n) := Set.pi Set.univ (fun _ => X)
  let L : Set (I → I → ℂ) := Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_univ_pi (fun _ => hX)
  have hL : IsCompact L := isCompact_closedBall _ _
  let f : P → ℂ := fun z => Matrix.det (Matrix.of fun a b : I =>
    (∑ l, star (z.1 a (l,j a)) * z.1 b (l,j b)) ^ t + z.2 a b)
  have cf : Continuous f := by
    unfold f
    apply Continuous.matrix_det
    apply continuous_matrix
    intro a b
    simp only [Matrix.of_apply]
    apply Continuous.add
    · apply Continuous.pow
      apply continuous_finsetSum
      intro l _
      have col (i : I) : Continuous (fun z : P => z.1 i (l,j i)) :=
        (continuous_apply (l,j i)).comp ((continuous_apply i).comp continuous_fst)
      exact (col a).star.mul (col b)
    · exact (continuous_apply b).comp ((continuous_apply a).comp continuous_snd)
  obtain ⟨d, hd, act⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod hL).uniformContinuousOn_of_continuous cf.continuousOn) r hr
  refine ⟨min d 1, lt_min hd one_pos, ?_⟩
  intro x y hx hy close E hE van
  have xy : dist x y < d := (dist_pi_lt_iff hd).mpr fun i =>
    (close i).trans_le (min_le_left _ _)
  have h0 : 0 < min d 1 := lt_min hd one_pos
  have e0 : dist E 0 < min d 1 := by
    apply (dist_pi_lt_iff h0).mpr
    intro a
    apply (dist_pi_lt_iff h0).mpr
    intro b
    change dist (E a b) 0 < min d 1
    rw [dist_zero_right]
    exact hE a b
  have eL : E ∈ L :=
    Metric.mem_closedBall.mpr (e0.le.trans (min_le_right _ _))
  have zL : (0 : I → I → ℂ) ∈ L :=
    Metric.mem_closedBall.mpr (by rw [dist_self]; exact zero_le_one)
  have ne : dist ((x,0) : P) (y,E) < d := by
    rw [Prod.dist_eq]
    change max (dist x y) (dist (0 : I → I → ℂ) E) < d
    apply max_lt xy
    rw [dist_comm]
    exact e0.trans_le (min_le_left _ _)
  have hz : f (y,E) = 0 := van
  have m := act (x,0) ⟨fun i _ => hx i, zL⟩ (y,E) ⟨fun i _ => hy i, eL⟩ ne
  rw [hz, dist_zero_right] at m
  simpa only [f, Pi.zero_apply, add_zero] using m

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.H1 := by
  classical
  intro spectral comparison n d X hX k lo hi
  obtain ⟨D, hD, samples⟩ := spectral n d X hX k lo hi
  let I := Fin (k+1) → Fin (D+1)
  refine ⟨D, hD, fun r hr => ?_⟩
  have compact := OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.PairCompact.projective_compact hX.1
  choose radii pos stable using fun j : I → Fin (n+1) =>
    stability (t:=(k+1)*D) compact hr j
  obtain ⟨δ, hδ, low⟩ := common_positive radii pos
  let η := min (r/8) (δ/2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηr : η ≤ r/8 := min_le_left _ _
  have two : 2*η ≤ δ := by
    have aux : η ≤ δ/2 := min_le_right _ _
    linarith
  refine ⟨η, hη, by linarith, ?_⟩
  intro T hT h move
  let admissible := fun ω : AmbientForm (HSpace n) (2*k) =>
        (∀ z ∈ X, ‖ω z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r ω) ∧
        (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let F := fun t => projPt (g t)
            let L := fderiv ℝ F u
            ∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (F u) (fun i => L (v i)) = 0) ∧
        ∃ c : Chain (2*k) (HSpace n), ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
          (∀ α, OffDiagonalTest X d k α → period α c = 0) ∧ period ω c ≠ 0
  let missed := fun (S : Finset (HSpace n)) (ω : AmbientForm (HSpace n) (2*k)) =>
    admissible ω ∧ ∀ z ∈ X, ω z ≠ 0 → ∃ y ∈ T, y ∉ S ∧ dist y z < 2*η
  let U := T.powerset.filter fun S => ∃ ω, missed S ω
  have witness (s : ↥U) : ∃ ω, missed s.val ω :=
    (Finset.mem_filter.mp s.property).2
  choose pick hp using witness
  let F := Finset.univ.image pick
  have good : ∀ ω ∈ F, admissible ω := by
    intro ω ho
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ho
    exact (hp s).1
  obtain ⟨N, x, w, e, V, hx, hw, charge, err, small, row⟩ :=
    samples F good (δ ^ 2) (pow_pos hδ 2)
  let K := fun (i : Fin N) (j : Fin (n+1)) (b : Fin N) (q : Fin (n+1)) =>
    (∑ l, star (x i (l,j)) * x b (l,q)) ^ ((k+1)*D)
  let S := T.filter fun y => ∃ i, e i < δ ∧ dist y (x i) < 2*η
  have sub : S ⊆ T := Finset.filter_subset _ _
  refine ⟨S, sub, ?_, ?_⟩
  · intro y hy j
    have at_point (a : I) : ∃ i, e i < δ ∧ dist (y a) (x i) < 2*η :=
      (Finset.mem_filter.mp (hy a)).2
    choose g hg using at_point
    have approx (a : I) : ∃ f ∈ V, ∀ b q, ‖f b q - K (g a) (j a) b q‖ ≤ e (g a) :=
      row (g a) (j a)
    choose f hf gap using approx
    let E := fun a b : I => f a (g b) (j b) - K (g a) (j a) (g b) (j b)
    apply stable j y (fun a => x (g a)) (fun a => hT _ (sub (hy a)))
      (fun a => hx _) (fun a => (hg a).2.trans_le (two.trans (low j))) E
      (fun a b => ((gap a (g b) (j b)).trans_lt (hg a).1).trans_le (low j))
    have eq : (Matrix.of fun a b : I => K (g a) (j a) (g b) (j b) + E a b) =
        Matrix.of fun a b : I => f a (g b) (j b) := by
      ext a b
      change K (g a) (j a) (g b) (j b) + (f a (g b) (j b) -
        K (g a) (j a) (g b) (j b)) = f a (g b) (j b)
      rw [add_comm, sub_add_cancel]
    exact (congrArg Matrix.det eq).trans (singular V small g j f hf)
  · intro f cocycle onS c cx smooth cycle diag u ux uc homologous fine
    by_contra bad
    obtain ⟨ω, bounded, reg, closed, nz, loc⟩ :=
      comparison n d (2*k) X hX r η hr hη hηr T hT h move f cocycle
        c cx smooth cycle u ux uc homologous fine bad
    have miss : missed S ω := by
      refine ⟨⟨bounded, reg, closed, c, cx, smooth, cycle, diag, nz⟩, ?_⟩
      intro z hz live
      obtain ⟨v, vt, short, near, detected⟩ := loc z hz live
      have outside : ∃ i, v i ∉ S := by
        by_contra absent
        apply detected
        refine onS v ?_ short
        intro i
        by_contra hn
        exact absent ⟨i, hn⟩
      obtain ⟨i, hout⟩ := outside
      exact ⟨v i, vt i, hout, near i⟩
    have mem : S ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr sub, ω, miss⟩
    let s : ↥U := ⟨S, mem⟩
    have hf : pick s ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ s)
    obtain ⟨i, acc, live⟩ := survivor w e (fun i => ‖pick s (x i)‖) hδ hw
      (fun i => (hp s).1.1 _ (hx i)) (charge _ hf) err
    have nz' : pick s (x i) ≠ 0 := norm_ne_zero_iff.mp live
    obtain ⟨y, hy, outside, close⟩ := (hp s).2 _ (hx i) nz'
    exact outside (Finset.mem_filter.mpr ⟨hy, i, acc, close⟩)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1
