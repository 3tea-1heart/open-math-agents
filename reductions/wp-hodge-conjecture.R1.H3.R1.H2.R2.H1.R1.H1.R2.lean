import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A product formula criterion for weighted Gram sampling

By @William7743. The projective statement is due to @Hennyrick, the
first split to @AnilAlapati and the upper branch to @jimmyvosika.

H1, still open, asks for simultaneous arithmetic approximations to
a finite detecting panel. Only D is uniform across panels. Heights,
rings, and the paired ring maps may vary with the precision. One side
of every pair has a height bound. The other must fit finitely many
small k-parameter Taylor expansions. These can vary with the map.
There is no rank or Gram hypothesis on the original complex points.

H2 is a determinant estimate using a product lower bound. H3 controls
the rank and tail after multiplying truncated expansions. Together
they kill every large monomial minor over the approximating ring.
Row rescaling and continuity transfer the vanishing to the prescribed
complex columns. Expanding the exact Gram powers then gives a common
space with zero error. No uniform lower bound on detector mass is needed.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2
open OMA.S_wp_hodge_conjecture Set Matrix Module
open scoped BigOperators

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∃ D : ℕ, 0 < D ∧
    let L := (D+1)^(k+1)
    let m := (k+1)*D
    let T := 10*(m+1)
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
    ∃ (N : ℕ) (x : Fin N → HSpace n),
      (∀ i, x i ∈ X) ∧ (∀ ω ∈ F, ∃ i, ω (x i) ≠ 0) ∧
      ∀ ε : ℝ, 0 < ε →
      ∃ (A : Subring ℂ) (z : Fin N → Fin (n+1) → A)
        (c : Fin N → Fin (n+1) → ℂ) (s : ℕ) (σ τ : Fin s → A →+* ℂ) (H : ℝ),
        0 < s ∧ 2^L * (L.factorial : ℝ)^2 < H ∧ ((T^k : ℝ)+1)^m < H ∧
        (∀ i j l, ‖c i j * (z i l : ℂ) - x i (l,j)‖ ≤ ε) ∧
        (∀ a : A, a ≠ 0 → 1 ≤ ∏ v, ‖σ v a‖ * ‖τ v a‖) ∧
        ∀ v, (∀ i l, ‖σ v (z i l)‖ ≤ H) ∧
        ∃ (J : ℕ) (h : Fin N → Fin J) (t : Fin N → Fin k → ℂ)
          (P : Fin J → (Fin k → Fin T) → Fin (n+1) → ℂ),
          2*(J*T^k) ≤ L ∧ (∀ i q, ‖t i q‖ ≤ H⁻¹) ∧
          (∀ a b l, ‖P a b l‖ ≤ H) ∧
          ∀ i l, ‖τ v (z i l) - ∑ b, P (h i) b l *
            ∏ q, t i q ^ (b q).val‖ ≤ (H⁻¹)^T

def H2 : Prop :=
  ∀ (A : Subring ℂ) (L m s : ℕ) (σ τ : Fin s → A →+* ℂ) (H : ℝ),
  0 < s → 0 < L → 2^L * (L.factorial : ℝ)^2 < H →
  (∀ a : A, a ≠ 0 → 1 ≤ ∏ v, ‖σ v a‖ * ‖τ v a‖) →
  ∀ M : Matrix (Fin L) (Fin L) A,
    (∀ v i j, ‖σ v (M i j)‖ ≤ H^m) →
    (∀ v, ∃ B : Matrix (Fin L) (Fin L) ℂ, 2*B.rank ≤ L ∧
      ∀ i j, ‖B i j‖ ≤ H^(m+1) ∧
        ‖τ v (M i j) - B i j‖ ≤ (H⁻¹)^(7*(m+1))) →
    M.det = 0

def H3 : Prop :=
  ∀ (k n m L J : ℕ) (H : ℝ),
    let T := 10*(m+1)
    1 < H → ((T^k : ℝ)+1)^m < H →
    ∀ (y : Fin L → Fin (n+1) → ℂ) (h : Fin L → Fin J)
      (t : Fin L → Fin k → ℂ) (P : Fin J → (Fin k → Fin T) → Fin (n+1) → ℂ),
      (∀ i q, ‖t i q‖ ≤ H⁻¹) →
      (∀ a b l, ‖P a b l‖ ≤ H) →
      (∀ i l, ‖y i l - ∑ b, P (h i) b l *
        ∏ q, t i q ^ (b q).val‖ ≤ (H⁻¹)^T) →
      ∀ p : Fin L → Fin m → Fin (n+1),
      ∃ B : Matrix (Fin L) (Fin L) ℂ, B.rank ≤ J*T^k ∧
        ∀ i j, ‖B i j‖ ≤ H^(m+1) ∧
          ‖(∏ l, y i (p j l)) - B i j‖ ≤ (H⁻¹)^(7*(m+1))

/-- Select the desired number of independent vectors from an indexed family. -/
lemma select_lin {I J : Type} [Fintype I]
    (v : I → J → ℂ) {s : ℕ}
    (d : s ≤ finrank ℂ (Submodule.span ℂ (range v))) :
    ∃ g : Fin s → I, LinearIndependent ℂ (v ∘ g) := by
  classical
  obtain ⟨K, f, inj, eq, ind⟩ := exists_linearIndependent' ℂ v
  let _ := Fintype.ofInjective f inj
  rw [← eq, finrank_span_eq_card ind] at d
  let g := fun i : Fin s => (Fintype.equivFin K).symm (Fin.castLE d i)
  refine ⟨f ∘ g, ind.comp g ?_⟩
  intro a b e
  have h := (Fintype.equivFin K).symm.injective e
  exact Fin.ext (congrArg (fun i : Fin (Fintype.card K) => i.val) h)

lemma rank_from_minors {I J : Type} [Fintype I] [Fintype J]
    {s : ℕ} (A : Matrix I J ℂ)
    (kill : ∀ p : Fin s → I, ∀ q : Fin s → J, (A.submatrix p q).det = 0) :
    A.rank < s := by
  classical
  by_contra! ge
  have upper := ge
  rw [Matrix.rank_eq_finrank_span_cols] at upper
  obtain ⟨q, hq⟩ := select_lin A.col upper
  let B := A.submatrix id q
  have heq : B.rank = s := by
    rw [Matrix.rank_eq_finrank_span_cols]
    change finrank ℂ (Submodule.span ℂ (range (A.col ∘ q))) = s
    rw [finrank_span_eq_card hq, Fintype.card_fin]
  have hz : s ≤ finrank ℂ (Submodule.span ℂ (range B.row)) := by
    rw [← Matrix.rank_eq_finrank_span_row, heq]
  obtain ⟨p, hp⟩ := select_lin B.row hz
  have hi : IsUnit (A.submatrix p q) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp hp
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hi).ne_zero (kill p q)

lemma height_one {L : ℕ} {H : ℝ} (h : 2^L * (L.factorial : ℝ)^2 < H) :
    1 < H := by
  have hL : (1 : ℝ) ≤ L.factorial := by exact_mod_cast Nat.factorial_pos L
  exact lt_of_le_of_lt (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)) (one_le_pow₀ hL)) h

/-- Different projective columns share a lift but may require different scales. -/
lemma scaled_minor {A : Subring ℂ} {L m n : ℕ}
    (z : Fin L → Fin (n+1) → A) (u : Fin L → ℂ)
    (p : Fin L → Fin m → Fin (n+1))
    (zero : (Matrix.of fun i j => ∏ a, z i (p j a)).det = 0) :
    (Matrix.of fun i j => ∏ a, (u i * (z i (p j a) : ℂ))).det = 0 := by
  let M := Matrix.of fun i j => ∏ a, z i (p j a)
  have h : (A.subtype.mapMatrix M).det = 0 := by
    rw [← RingHom.map_det, show M.det = 0 from zero, map_zero]
  have e : (Matrix.of fun i j => ∏ a, (u i * (z i (p j a) : ℂ))) =
      Matrix.of fun i j => (u i)^m * (A.subtype.mapMatrix M) i j := by
    ext i j
    change (∏ a, (u i * (z i (p j a) : ℂ))) =
      (u i)^m * A.subtype (∏ a, z i (p j a))
    simp [Finset.prod_mul_distrib, map_prod]
  rw [e, Matrix.det_mul_column, h, mul_zero]

/-- Repetitions of rows and columns are allowed. -/
lemma arithmetic_minor (height : H2) (jets : H3)
    {A : Subring ℂ} {n k L m s : ℕ}
    (σ τ : Fin s → A →+* ℂ) {H : ℝ} (hs : 0 < s) (hL : 0 < L)
    (big : 2^L * (L.factorial : ℝ)^2 < H)
    (size : ((((10*(m+1) : ℕ) : ℝ)^k)+1)^m < H)
    (norm : ∀ a : A, a ≠ 0 → 1 ≤ ∏ v, ‖σ v a‖ * ‖τ v a‖)
    (z : Fin L → Fin (n+1) → A)
    (charts : ∀ v, (∀ i l, ‖σ v (z i l)‖ ≤ H) ∧
        ∃ (J : ℕ) (h : Fin L → Fin J) (t : Fin L → Fin k → ℂ)
          (P : Fin J → (Fin k → Fin (10*(m+1))) → Fin (n+1) → ℂ),
          2*(J*(10*(m+1))^k) ≤ L ∧ (∀ i q, ‖t i q‖ ≤ H⁻¹) ∧
          (∀ a b l, ‖P a b l‖ ≤ H) ∧
          ∀ i l, ‖τ v (z i l) - ∑ b, P (h i) b l *
            ∏ q, t i q ^ (b q).val‖ ≤ (H⁻¹)^(10*(m+1)))
    (p : Fin L → Fin m → Fin (n+1)) :
    (Matrix.of fun i j => ∏ a, z i (p j a)).det = 0 := by
  have gt := height_one big
  apply height A L m s σ τ H hs hL big norm
  · intro v i j
    change ‖σ v (∏ a, z i (p j a))‖ ≤ H^m
    rw [map_prod, norm_prod]
    calc
      _ ≤ ∏ _ : Fin m, H := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun a _ => (charts v).1 i (p j a))
      _ = H^m := by simp
  · intro v
    obtain ⟨J, h, t, P, dim, small, coeff, err⟩ := (charts v).2
    obtain ⟨B, low, close⟩ := jets k n m L J H gt size (fun i l => τ v (z i l))
      h t P small coeff err p
    refine ⟨B, le_trans (Nat.mul_le_mul_left 2 low) dim, ?_⟩
    intro i j
    simp only [Matrix.of_apply, map_prod]
    exact close i j

/-- The subrings need not be identified with one another along the approximations. -/
lemma closed_minor {n L m : ℕ} (v : Fin L → Fin (n+1) → ℂ)
    (p : Fin L → Fin m → Fin (n+1))
    (approx : ∀ ε : ℝ, 0 < ε → ∃ y : Fin L → Fin (n+1) → ℂ,
      (∀ i j, ‖y i j - v i j‖ ≤ ε) ∧
      (Matrix.of fun i j => ∏ a, y i (p j a)).det = 0) :
    (Matrix.of fun i j => ∏ a, v i (p j a)).det = 0 := by
  let D := fun y : Fin L → Fin (n+1) → ℂ =>
    (Matrix.of fun i j => ∏ a, y i (p j a)).det
  have c : Continuous D := by
    unfold D
    apply Continuous.matrix_det
    fun_prop
  have cl := isClosed_eq c (continuous_const (y := (0:ℂ)))
  change v ∈ {y | D y = 0}
  rw [← cl.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε e
  obtain ⟨y, hy, h⟩ := approx (ε/2) (half_pos e)
  refine ⟨y, h, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos e).le).mpr ?_) (half_lt_self e)
  intro i
  exact (pi_norm_le_iff_of_nonneg (half_pos e).le).mpr (hy i)

lemma gram_span {n N L m : ℕ} (x : Fin N → HSpace n)
    (rk : (Matrix.of fun i : Fin N × Fin (n+1) =>
      fun p : Fin m → Fin (n+1) => ∏ a, x i.1 (p a,i.2)).rank < L) :
    ∃ V : Submodule ℂ (Fin N → Fin (n+1) → ℂ),
    finrank ℂ V < L ∧ ∀ i j, (fun b q =>
      (∑ l, star (x i (l,j)) * x b (l,q)) ^ m) ∈ V := by
  classical
  let A := Matrix.of fun i : Fin N × Fin (n+1) =>
      fun p : Fin m → Fin (n+1) => ∏ a, x i.1 (p a,i.2)
  let W := Submodule.span ℂ (range A.col)
  let f : ((Fin N × Fin (n+1)) → ℂ) →ₗ[ℂ] (Fin N → Fin (n+1) → ℂ) :=
    { toFun := fun y i j => y (i,j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨W.map f, ?_, ?_⟩
  · rw [Matrix.rank_eq_finrank_span_cols] at rk
    exact lt_of_le_of_lt (Submodule.finrank_map_le _ _) rk
  intro i j
  let c := fun p : Fin m → Fin (n+1) => ∏ a, star (x i (p a,j))
  have mem : (∑ p, c p • A.col p) ∈ W := by
    apply Submodule.sum_mem
    intro p _
    exact W.smul_mem _ (Submodule.subset_span (mem_range_self p))
  refine ⟨_, mem, ?_⟩
  ext b q
  change (∑ p, c p • A.col p) (b,q) =
    (∑ l, star (x i (l,j)) * x b (l,q))^m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have eq := Fintype.prod_sum (fun (_ : Fin m) (l : Fin (n+1)) =>
    star (x i (l,j)) * x b (l,q))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at eq
  rw [eq]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.prod_mul_distrib]
  rfl

/-- One sufficiently large common weight suffices on a finite panel. -/
lemma unit_cost {n N j : ℕ} (x : Fin N → HSpace n)
    (F : Finset (AmbientForm (HSpace n) j)) (hits : ∀ ω ∈ F, ∃ i, ω (x i) ≠ 0) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ ω ∈ F, 1 ≤ ∑ i, w * ‖ω (x i)‖ := by
  classical
  let t := fun ω : AmbientForm (HSpace n) j => ∑ i, ‖ω (x i)‖
  have pos : ∀ ω ∈ F, 0 < t ω := by
    intro ω h
    obtain ⟨i, hi⟩ := hits ω h
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨i, Finset.mem_univ _, norm_pos_iff.mpr hi⟩
  refine ⟨∑ ω ∈ F, (t ω)⁻¹, Finset.sum_nonneg (fun ω h => (inv_pos.mpr (pos ω h)).le), ?_⟩
  intro ω h
  rw [← Finset.mul_sum]
  have q := pos ω h
  calc
    1 = (t ω)⁻¹ * t ω := (inv_mul_cancel₀ q.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun a => (t a)⁻¹)
        (fun a ha => (inv_pos.mpr (pos a ha)).le) h) q.le

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1.H1 := by
  classical
  intro data height jets n d X hx k low high
  obtain ⟨D, hd, ps⟩ := data n d X hx k low high
  let L := (D+1)^(k+1)
  let m := (k+1)*D
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨D, hd, ?_⟩
  intro I F hF ε e
  obtain ⟨N, x, hx, hits, lift⟩ := ps F hF
  let A := Matrix.of fun i : Fin N × Fin (n+1) =>
    fun p : Fin m → Fin (n+1) => ∏ a, x i.1 (p a, i.2)
  have rk : A.rank < L := by
    apply rank_from_minors
    intro g p
    apply closed_minor (fun i l => x (g i).1 (l,(g i).2)) p
    intro δ hδ
    obtain ⟨S, z, c, s, σ, τ, H, hs, big, size, near, norm, charts⟩ := lift δ hδ
    refine ⟨fun i l => c (g i).1 (g i).2 * (z (g i).1 l : ℂ),
      fun i l => near (g i).1 (g i).2 l, ?_⟩
    apply scaled_minor (fun i => z (g i).1) (fun i => c (g i).1 (g i).2) p
    apply arithmetic_minor height jets (k := k) σ τ hs hL big size norm
    intro v
    obtain ⟨bound, J, h, t, P, dim, small, coeff, err⟩ := charts v
    exact ⟨fun i => bound (g i).1, J, fun i => h (g i).1, fun i => t (g i).1, P,
      dim, fun i => small (g i).1, coeff, fun i => err (g i).1⟩
  obtain ⟨V, dim, mem⟩ := gram_span (m := m) x rk
  obtain ⟨w, hw, cover⟩ := unit_cost x F hits
  refine ⟨N, x, fun _ => w, fun _ => 0, V, hx, fun _ => hw, cover, ?_, ?_, ?_⟩
  · simpa using e
  · simpa [I, Fintype.card_fun, L] using dim
  · intro i j
    refine ⟨_, mem i j, ?_⟩
    intro b q
    simp [m]

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2
