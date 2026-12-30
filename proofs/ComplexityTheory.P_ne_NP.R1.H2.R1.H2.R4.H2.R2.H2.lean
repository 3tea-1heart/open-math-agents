import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2

-- Credit: @William7743
-- Source: OpenAI, Arithmetic tensor geometry, Theorem 1.1 and the lower bound per copy.
-- https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026
-- This proof for the specified single triangle uses elementary rank and determinant estimates.

/-
# A finite proof for the two errors in the parent reduction

Contributors: William7743 with Codex.
For each cut the small Frobenius error leaves rank at least half of the
diagonal dimension. Clear the dyadic denominators in a maximal minor.
An excessively low rational rank would force more divisibility than
the determinant's absolute value permits. Every cut therefore costs
at least a quarter of the diagonal dimension.
-/

-- Numbers258
namespace Geo258

lemma size_bound (d n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ d^n) :
    m * (2^n * (d^n + 1)) ≤ 2^((2*d+2)*n) := by
  have h : d^n ≤ 2^(d*n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have h' : d^n+1 ≤ 2^(d*n+1) := by
    rw [pow_succ]
    have : 0 < 2^(d*n) := by positivity
    omega
  calc
    _ ≤ 2^(d*n) * (2^n * 2^(d*n+1)) :=
      Nat.mul_le_mul (hm.trans h) (Nat.mul_le_mul_left _ h')
    _ = 2^(d*n + (n + (d*n+1))) := by rw [pow_add 2 (d*n) (n+_),pow_add 2 n]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma arithmetic_rank (d n m r v : ℕ) (hn : 4*d+4 ≤ n) (hm : m ≤ d^n)
    (hv : 0 < v) (hd : (2^(n*n))^(m-r) ∣ v)
    (hu : v ≤ (m * (2^n * (d^n + 1)))^m) : m ≤ 2*r := by
  have h := (Nat.le_of_dvd hv hd).trans
    (hu.trans (Nat.pow_le_pow_left (size_bound d n m (by omega) hm) m))
  rw [← pow_mul,← pow_mul] at h
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have hk : n * (m-r) ≤ (2*d+2)*m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
    nlinarith only [he]
  have hs := Nat.mul_le_mul_right (m-r) hn
  have : 2*(m-r) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*d+2)
    nlinarith only [hs,hk]
  omega

private lemma step_gain (a n : ℕ) : (a+n)*a^n ≤ a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h := Nat.mul_le_mul_right (a+1) ih
    nlinarith only [h, Nat.zero_le (n*a^n)]

lemma strict_gain (d n : ℕ) (hd : 1 < d) (hn : 64*d^3 ≤ n) :
    64 * (d^3-1)^n < (d^n)^3 := by
  let a := d^3-1
  have h1 : 1 < d^3 := one_lt_pow₀ hd (by decide)
  have ha : 0 < a := by unfold a; omega
  have hg := step_gain a n
  have he : d^3 = a+1 := by unfold a; omega
  rw [← pow_mul, Nat.mul_comm n 3, pow_mul, he]
  apply Nat.lt_of_mul_lt_mul_left (a := a)
  have hm := Nat.mul_lt_mul_of_pos_right (show a*64 < a+n by rw [he] at hn; omega)
    (by positivity : 0 < a^n)
  exact lt_of_lt_of_le (by rw [← mul_assoc]; exact hm) hg

end Geo258

-- Minor258
namespace Geo258

theorem big_minor {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) :
    ∃ r c : Fin A.rank → ι, (A.submatrix r c).det ≠ 0 := by
  classical
  have select {α V : Type} [Finite α] [AddCommGroup V] [Module ℚ V] (v : α → V) :
      ∃ a : Fin (Module.finrank ℚ (Submodule.span ℚ (Set.range v))) → α,
        LinearIndependent ℚ (v ∘ a) := by
    obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ v
    let _ : Finite κ := Finite.of_injective a ha
    let _ : Fintype κ := Fintype.ofFinite κ
    have hcard := finrank_span_eq_card hli
    rw [hspan] at hcard
    let e := (Fintype.equivFinOfCardEq hcard.symm).symm
    exact ⟨a ∘ e, hli.comp e e.injective⟩
  have hrows := select A.row
  rw [← A.rank_eq_finrank_span_row] at hrows
  obtain ⟨r, hr⟩ := hrows
  let B : Matrix (Fin A.rank) ι ℚ := A.submatrix r id
  have hr' : LinearIndependent ℚ B.row := hr
  have hB : B.rank = A.rank := by simpa using hr'.rank_matrix
  have hcols := select B.col
  rw [← B.rank_eq_finrank_span_cols, hB] at hcols
  obtain ⟨c, hc⟩ := hcols
  refine ⟨r, c, ?_⟩
  have hc' : LinearIndependent ℚ (A.submatrix r c).col := hc
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hc')).ne_zero

end Geo258

-- DetMod258
namespace Geo258

theorem det_dvd {m : ℕ} (A W G : Matrix (Fin m) (Fin m) ℤ) (Q : ℤ)
    (h : A = W + Q • G) : Q ^ (m - (W.map (Int.castRingHom ℚ)).rank) ∣ A.det := by
  classical
  let Wq := W.map (Int.castRingHom ℚ)
  let F := (Matrix.detRowAlternating : (Fin m → ℤ) [⋀^Fin m]→ₗ[ℤ] ℤ).toMultilinearMap
  have hExpand : (W + Q • G).det =
      ∑ s : Finset (Fin m), Matrix.det (s.piecewise (Q • G) W) := by
    rw [add_comm W]
    exact F.map_add_univ (Q • G) W
  rw [h, hExpand]
  apply Finset.dvd_sum
  intro s _
  let M : Matrix (Fin m) (Fin m) ℤ := s.piecewise G W
  have hScale : Matrix.det (s.piecewise (Q • G) W) = Q ^ s.card * M.det := by
    have hRows : s.piecewise (Q • G) W = s.piecewise (fun i => Q • M i) M := by
      funext i
      by_cases hi : i ∈ s <;> simp only [M, Finset.piecewise, hi, if_true, if_false]
      rfl
    rw [hRows]
    change F (s.piecewise (fun i => Q • M i) M) = Q ^ s.card * F M
    simpa [smul_eq_mul] using F.map_piecewise_smul (fun _ => Q) M s
  rw [hScale]
  by_cases hCount : m - Wq.rank ≤ s.card
  · exact dvd_mul_of_dvd_left (pow_dvd_pow Q hCount) M.det
  · have hZero : M.det = 0 := by
      have hZeroQ : (M.map (Int.castRingHom ℚ)).det = 0 := by
        by_contra hNonzero
        let T := {i : Fin m // i ∈ sᶜ}
        let Wsub : Matrix T (Fin m) ℚ := Wq.submatrix Subtype.val id
        have hLI := (Matrix.linearIndependent_rows_of_det_ne_zero hNonzero).comp
          (fun i : T => i.val) Subtype.val_injective
        have hSubRows : (fun i : T => M.map (Int.castRingHom ℚ) i.val) = Wsub.row := by
          funext i j
          have hi : i.val ∉ s := Finset.mem_compl.mp i.property
          change (Int.castRingHom ℚ) ((s.piecewise G W) i.val j) =
            (Int.castRingHom ℚ) (W i.val j)
          rw [s.piecewise_eq_of_notMem G W hi]
        have hSubLI : LinearIndependent ℚ Wsub.row := by
          rw [← hSubRows]
          exact hLI
        have hRank : Wsub.rank ≤ Wq.rank := Wq.rank_submatrix_le Subtype.val id
        have hCard : Fintype.card T = m - s.card := by
          simp [T, Fintype.card_coe]
        rw [hSubLI.rank_matrix, hCard] at hRank
        omega
      exact_mod_cast ((Int.cast_det M).trans hZeroQ)
    simp [hZero]

end Geo258

-- DetUpper258
namespace Geo258

theorem det_abs {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (K : ℕ)
    (h : ∀ i j, (A i j).natAbs ≤ K) : A.det.natAbs ≤ (m * K) ^ m := by
  classical
  let term (σ : Equiv.Perm (Fin m)) : ℤ := Equiv.Perm.sign σ • ∏ i, A (σ i) i
  have term_le (σ : Equiv.Perm (Fin m)) : (term σ).natAbs ≤ K ^ m := by
    dsimp only [term]
    rw [Units.smul_def, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs, one_mul]
    calc
      (∏ i, A (σ i) i).natAbs = ∏ i, (A (σ i) i).natAbs := by
        exact map_prod Int.natAbsHom (fun i : Fin m => A (σ i) i) Finset.univ
      _ ≤ ∏ _i : Fin m, K := Finset.prod_le_prod' fun i _ => h (σ i) i
      _ = K ^ m := by simp
  calc
    A.det.natAbs = (∑ σ, term σ).natAbs := by rw [Matrix.det_apply]
    _ ≤ ∑ σ, (term σ).natAbs := Int.natAbs_sum_le Finset.univ term
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), K ^ m := Finset.sum_le_sum fun σ _ => term_le σ
    _ = m.factorial * K ^ m := by simp [Fintype.card_perm]
    _ ≤ m ^ m * K ^ m := Nat.mul_le_mul_right _ (Nat.factorial_le_pow m)
    _ = (m * K) ^ m := (mul_pow m K m).symm

end Geo258

-- Frobenius258
open scoped BigOperators Matrix

namespace Geo258

private theorem rat_real_rank_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) : (A.map (Rat.castHom ℝ)).rank ≤ A.rank := by
  classical
  -- Factor through the rational range before extending scalars.
  let f := A.mulVecLin
  let b := Module.finBasis ℚ f.range
  let p := Pi.basisFun ℚ ι
  let C := LinearMap.toMatrix b p f.range.subtype
  let D := LinearMap.toMatrix p b f.rangeRestrict
  have hcomp := LinearMap.toMatrix_comp p b p f.range.subtype f.rangeRestrict
  change LinearMap.toMatrix p p f = C * D at hcomp
  have hCD : C * D = A := by
    rw [← hcomp]
    change LinearMap.toMatrix (Pi.basisFun ℚ ι) (Pi.basisFun ℚ ι) A.mulVecLin = A
    rw [← Matrix.toLin_symm, Matrix.toLin_eq_toLin']
    exact Matrix.toLin'.symm_apply_apply A
  conv_lhs => rw [← hCD, Matrix.map_mul]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  change (C.map (Rat.castHom ℝ)).rank ≤ Module.finrank ℚ f.range
  simpa only [Fintype.card_fin] using Matrix.rank_le_card_width (C.map (Rat.castHom ℝ))

private theorem real_nullity_le_error {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    (Fintype.card ι : ℝ) ≤ (B.rank : ℝ) + ∑ i, ∑ j, ((1 - B) i j)^2 := by
  classical
  let E := EuclideanSpace ℝ ι
  let f : E →ₗ[ℝ] E := B.toEuclideanLin
  let K := f.ker
  let d := Module.finrank ℝ K
  let b := stdOrthonormalBasis ℝ K
  let v (k : Fin d) : E := (b k : K)
  let row (i : ι) : E := WithLp.toLp 2 ((1 - B) i)
  have hv : Orthonormal ℝ v := K.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal
  have hentry (i : ι) (k : Fin d) : inner ℝ (v k) (row i) = v k i := by
    have hzero : f (v k) = 0 := LinearMap.mem_ker.mp (b k).property
    have hmul : B *ᵥ WithLp.ofLp (v k) = 0 := by
      exact congrArg (fun x : E => WithLp.ofLp x) hzero
    rw [real_inner_comm (row i) (v k), PiLp.inner_apply]
    simp only [Real.inner_apply]
    change ((1 - B) *ᵥ WithLp.ofLp (v k)) i = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hmul, sub_zero]
  have hrow (i : ι) : ∑ k : Fin d, (v k i)^2 ≤ ∑ j, ((1 - B) i j)^2 := by
    have hb := hv.sum_inner_products_le (s := Finset.univ) (row i)
    have hnorm : ‖row i‖ ^ 2 = ∑ j, ((1 - B) i j)^2 :=
      EuclideanSpace.real_norm_sq_eq (row i)
    simpa only [hentry, Real.norm_eq_abs, sq_abs, hnorm] using hb
  have hunit (k : Fin d) : ∑ i, (v k i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hv.norm_eq_one, one_pow]
  have hd : (d : ℝ) ≤ ∑ i, ∑ j, ((1 - B) i j)^2 := by
    calc
      (d : ℝ) = ∑ k : Fin d, (1 : ℝ) := by simp
      _ = ∑ k : Fin d, ∑ i, (v k i)^2 := by simp only [hunit]
      _ = ∑ i, ∑ k : Fin d, (v k i)^2 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i
  have hrank : B.rank = Module.finrank ℝ f.range := by
    change B.rank = Module.finrank ℝ (Matrix.toEuclideanLin B).range
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact B.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis
  have hrn : B.rank + d = Fintype.card ι := by
    rw [hrank]
    exact f.finrank_range_add_finrank_ker.trans (finrank_euclideanSpace (𝕜 := ℝ))
  have hrn' : (B.rank : ℝ) + d = Fintype.card ι := by exact_mod_cast hrn
  linarith

theorem rank_loss {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ)
    (h : 2 * (∑ i, ∑ j, ((if i = j then (1 : ℚ) else 0) - A i j)^2) ≤
      (Fintype.card ι : ℚ)) : Fintype.card ι ≤ 2 * A.rank := by
  let B := A.map (Rat.castHom ℝ)
  have hcast :
      (↑(∑ i, ∑ j, ((if i = j then (1 : ℚ) else 0) - A i j)^2) : ℝ) =
        ∑ i, ∑ j, ((1 - B) i j)^2 := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [B, hij]
  have herr : 2 * (∑ i, ∑ j, ((1 - B) i j)^2) ≤ (Fintype.card ι : ℝ) := by
    rw [← hcast]
    exact_mod_cast h
  have hrank : (B.rank : ℝ) ≤ A.rank := by
    exact_mod_cast rat_real_rank_le A
  have hreal : (Fintype.card ι : ℝ) ≤ 2 * (A.rank : ℝ) := by
    linarith [real_nullity_le_error B]
  exact_mod_cast hreal

end Geo258

-- Mixed258
namespace Geo258
open Finset

private lemma small_entry {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ)
    (E : 2 * (∑ i, ∑ j, ((if i=j then (1:ℚ) else 0) - A i j)^2) ≤ (Fintype.card ι : ℚ))
    (i j : ι) : |A i j| ≤ (Fintype.card ι : ℚ) + 1 := by
  let err (u v : ι) := ((if u=v then (1:ℚ) else 0) - A u v)^2
  have h1 : err i j ≤ ∑ u, ∑ v, err u v := by
    apply le_trans (b := ∑ v, err i v)
    · exact single_le_sum (f := err i) (fun _ _ => sq_nonneg _) (mem_univ j)
    · exact single_le_sum (f := fun u => ∑ v, err u v)
        (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i)
  change 2 * (∑ u, ∑ v, err u v) ≤ _ at E
  have he : 2 * err i j ≤ (Fintype.card ι : ℚ) := le_trans (by gcongr) E
  have hc : 1 ≤ (Fintype.card ι : ℚ) := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast (Fintype.card_pos (α := ι))
  have he' : |(if i=j then (1:ℚ) else 0) - A i j| ≤ (Fintype.card ι : ℚ) := by
    unfold err at he
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((Fintype.card ι : ℚ) - 1)]
  rw [abs_le] at he' ⊢
  split at he' <;> constructor <;> linarith

lemma mixed {ι : Type} [Fintype ι] [DecidableEq ι]
  (d n : ℕ) (hn : 4*d+4 ≤ n) (hc : Fintype.card ι = d^n)
  (A W : Matrix ι ι ℚ) (G Z : Matrix ι ι ℤ)
  (hw : ∀ i j, (2:ℚ)^n * W i j = Z i j)
  (ha : ∀ i j, A i j = W i j + (2:ℚ)^(n*n) * G i j)
  (E : 2 * (∑ i, ∑ j, ((if i=j then (1:ℚ) else 0) - A i j)^2) ≤ (Fintype.card ι : ℚ)) :
    Fintype.card ι ≤ 4 * W.rank := by
  let m := A.rank
  obtain ⟨r,c,hdet⟩ := big_minor A
  let V := Z.submatrix r c
  let G' : Matrix (Fin m) (Fin m) ℤ := (2:ℤ)^n • G.submatrix r c
  let U := V + (2:ℤ)^(n*n) • G'
  let castZ := Int.castRingHom ℚ
  have castU (i j : Fin m) : castZ (U i j) = (2:ℚ)^n * A (r i) (c j) := by
    change ((Z (r i) (c j) + (2:ℤ)^(n*n) * ((2:ℤ)^n * G (r i) (c j)) : ℤ) : ℚ) = _
    push_cast
    rw [← hw,ha]
    ring
  have heq : castZ.mapMatrix U = (2:ℚ)^n • A.submatrix r c := by
    ext i j
    exact castU i j
  have hu : U.det ≠ 0 := by
    intro hzero
    have eq := castZ.map_det U
    rw [hzero,map_zero,heq,Matrix.det_smul] at eq
    exact (mul_ne_zero (by positivity) hdet) eq.symm
  have hub : U.det.natAbs ≤ (m * (2^n * (d^n + 1)))^m := by
    apply det_abs
    intro i j
    have uabs := small_entry A E (r i) (c j)
    rw [hc] at uabs
    have hh : |(U i j : ℚ)| ≤ (2:ℚ)^n * ((d^n : ℕ) + (1:ℚ)) := by
      change |castZ (U i j)| ≤ _
      rw [castU,abs_mul,abs_of_pos (by positivity : (0:ℚ) < 2^n)]
      exact mul_le_mul_of_nonneg_left uabs (by positivity)
    have hint : |U i j| ≤ ((2^n * (d^n+1) : ℕ) : ℤ) := by exact_mod_cast hh
    rw [abs_le] at hint
    omega
  have hd := Int.natAbs_dvd_natAbs.mpr (det_dvd U V G' ((2:ℤ)^(n*n)) rfl)
  simp only [Int.natAbs_pow, show (2:ℤ).natAbs = 2 by decide] at hd
  have hr := arithmetic_rank d n m _ _ hn (A.rank_le_card_width.trans_eq hc)
    (Int.natAbs_pos.mpr hu) hd hub
  have hv : V.map castZ = ((2:ℚ)^n • (1 : Matrix (Fin m) (Fin m) ℚ)) * W.submatrix r c := by
    rw [Matrix.smul_mul,Matrix.one_mul]
    ext i j
    exact (hw (r i) (c j)).symm
  have he : (V.map castZ).rank ≤ W.rank := by
    rw [hv]
    exact (Matrix.rank_mul_le_right _ _).trans (W.rank_submatrix_le _ _)
  have := rank_loss A E
  change Fintype.card ι ≤ 2 * m at this
  change m ≤ 2 * (V.map castZ).rank at hr
  omega
end Geo258

-- Slice258
namespace Geo258
open Finset

lemma slice_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (n d : ℕ) (hn : 4*d+4 ≤ n) (hcard : Fintype.card ι = d^n)
    (W : ι → ι → ι → ℚ) (G : ι → ι → ι → ℤ)
    (hint : ∀ i j k, ∃ z : ℤ, (2:ℚ)^n * W i j k = z)
    (herr : (n:ℚ) * (∑ i, ∑ j, ∑ k,
      ((if i = j ∧ j = k then (1:ℚ) else 0) - W i j k - (2:ℚ)^(n*n) * G i j k)^2)
      ≤ (d:ℚ)^n)
    (f : ι × ι → ι × ι × ι) (hf : Function.Injective f)
    (diag : ∀ i j, ((f (i,j)).1 = (f (i,j)).2.1 ∧ (f (i,j)).2.1 = (f (i,j)).2.2) ↔ i = j)
    (P : Matrix ι ι ℚ)
    (hp : ∀ i j, P i j = W (f (i,j)).1 (f (i,j)).2.1 (f (i,j)).2.2) :
    Fintype.card ι ≤ 4 * P.rank := by
  classical
  choose z hz using hint
  let H : Matrix ι ι ℤ := fun i j => G (f (i,j)).1 (f (i,j)).2.1 (f (i,j)).2.2
  let Z : Matrix ι ι ℤ := fun i j => z (f (i,j)).1 (f (i,j)).2.1 (f (i,j)).2.2
  let A : Matrix ι ι ℚ := fun i j => P i j + (2:ℚ)^(n*n) * H i j
  let E := fun v : ι × ι × ι =>
    ((if v.1 = v.2.1 ∧ v.2.1 = v.2.2 then (1:ℚ) else 0)
      - W v.1 v.2.1 v.2.2 - (2:ℚ)^(n*n) * G v.1 v.2.1 v.2.2)^2
  have sub : (∑ x, E (f x)) ≤ ∑ v, E v := by
    rw [← Finset.sum_image hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have bound : 2 * (∑ x, E (f x)) ≤ (Fintype.card ι : ℚ) := by
    rw [hcard,Nat.cast_pow]
    refine (mul_le_mul (by exact_mod_cast (show 2 ≤ n by omega)) sub
      (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity : 0 ≤ (n:ℚ))).trans ?_
    simpa only [Fintype.sum_prod_type, E] using herr
  have ha : 2 * (∑ i, ∑ j, ((if i=j then (1:ℚ) else 0) - A i j)^2)
      ≤ (Fintype.card ι : ℚ) := by
    rw [Fintype.sum_prod_type] at bound
    simpa only [A, H, hp, E, diag, sub_add_eq_sub_sub] using bound
  exact mixed d n hn hcard A P H Z (fun i j => by rw [hp]; exact hz _ _ _)
    (fun _ _ => rfl) ha

end Geo258

-- Cost258
namespace Geo258

/-- Finite mixed-error bound at the three cuts. For a dimension d^n
shared index and n ≥ 4d + 4, the product of the three wire dimensions
is at least d^(3n/2)/8. Only the combined entries of W must be dyadic. -/
lemma cost_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (n d : ℕ) (hn : 4*d+4 ≤ n) (hcard : Fintype.card ι = d^n)
    (a b c : ℕ)
    (X : ι → Fin a → Fin b → ℚ) (Y : ι → Fin a → Fin c → ℚ)
    (Z : ι → Fin b → Fin c → ℚ) (G : ι → ι → ι → ℤ) :
    let W := fun i j k : ι => ∑ u, ∑ v, ∑ w, X i u v * Y j u w * Z k v w
    (∀ i j k, ∃ z : ℤ, (2:ℚ)^n * W i j k = z) →
    (n:ℚ) * (∑ i, ∑ j, ∑ k,
      ((if i = j ∧ j = k then (1:ℚ) else 0) - W i j k - (2:ℚ)^(n*n) * G i j k)^2)
      ≤ (d:ℚ)^n →
    (d^n)^3 ≤ 64 * (a*b*c)^2 := by
  intro W hint herr
  have hab : Fintype.card ι ≤ 4 * (a * b) := by
    let A : Matrix ι (Fin a × Fin b) ℚ := fun i p => X i p.1 p.2
    let B : Matrix (Fin a × Fin b) ι ℚ :=
      fun p j => ∑ w, Y j p.1 w * Z j p.2 w
    have hwidth : (A * B).rank ≤ a * b := by
      simpa using (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
    refine le_trans (slice_bound n d hn hcard W G hint herr
      (fun x => (x.1,x.2,x.2)) (by rintro ⟨i,j⟩ ⟨l,k⟩ h; simp at h ⊢; tauto)
      (by intro i j; simp) (A * B) ?_) (Nat.mul_le_mul_left 4 hwidth)
    intro i j
    change (A * B) i j = W i j j
    rw [Matrix.mul_apply]
    simp [W, A, B, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  have hac : Fintype.card ι ≤ 4 * (a * c) := by
    let A : Matrix ι (Fin a × Fin c) ℚ := fun i p => Y i p.1 p.2
    let B : Matrix (Fin a × Fin c) ι ℚ :=
      fun p j => ∑ v, X j p.1 v * Z j v p.2
    have hwidth : (A * B).rank ≤ a * c := by
      simpa using (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
    refine le_trans (slice_bound n d hn hcard W G hint herr
      (fun x => (x.2,x.1,x.2)) (by rintro ⟨i,j⟩ ⟨l,k⟩ h; simp at h ⊢; tauto)
      (by intro i j; simp [eq_comm]) (A * B) ?_) (Nat.mul_le_mul_left 4 hwidth)
    intro i j
    calc
      (A * B) i j = ∑ u, ∑ w, ∑ v, X j u v * Y i u w * Z j v w := by
        rw [Matrix.mul_apply]
        simp [A, B, Fintype.sum_prod_type, Finset.mul_sum,
          mul_assoc, mul_left_comm]
      _ = ∑ u, ∑ v, ∑ w, X j u v * Y i u w * Z j v w := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
  have hbc : Fintype.card ι ≤ 4 * (b * c) := by
    let A : Matrix ι (Fin b × Fin c) ℚ := fun i p => Z i p.1 p.2
    let B : Matrix (Fin b × Fin c) ι ℚ :=
      fun p j => ∑ u, X j u p.1 * Y j u p.2
    have hwidth : (A * B).rank ≤ b * c := by
      simpa using (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
    refine le_trans (slice_bound n d hn hcard W G hint herr
      (fun x => (x.2,x.2,x.1)) (by rintro ⟨i,j⟩ ⟨l,k⟩ h; simp at h ⊢; tauto)
      (by intro i j; simp [eq_comm]) (A * B) ?_) (Nat.mul_le_mul_left 4 hwidth)
    intro i j
    calc
      (A * B) i j = ∑ v, ∑ w, ∑ u, X j u v * Y j u w * Z i v w := by
        rw [Matrix.mul_apply]
        simp [A, B, Fintype.sum_prod_type, Finset.mul_sum,
          mul_comm, mul_left_comm]
      _ = ∑ v, ∑ u, ∑ w, X j u v * Y j u w * Z i v w := by
        apply Finset.sum_congr rfl
        intro v _
        exact Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ w, X j u v * Y j u w * Z i v w := Finset.sum_comm
  calc
    _ = Fintype.card ι * Fintype.card ι * Fintype.card ι := by rw [hcard]; ring
    _ ≤ 4*(a*b) * (4*(a*c)) * (4*(b*c)) := Nat.mul_le_mul (Nat.mul_le_mul hab hac) hbc
    _ = 64 * (a*b*c)^2 := by ring

end Geo258

-- Done258
/-
A finite proof of the specific arithmetic tensor assertion H2 in our
Half-Clique reduction. The machine-to-tensor implication H1 is still open.
-/

namespace Geo258

open OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2

theorem rigidity : H2 := by
  intro ι instF instD d
  let n := 64 * d^3 + 4*d + 4
  have hn : 4*d+4 ≤ n := by unfold n; omega
  have hg : 64*d^3 ≤ n := by unfold n; omega
  refine ⟨n,by omega,?_⟩
  intro I
  rintro ⟨a,b,c,ha,hb,hc,hcost,X,Y,Z,G,hint,herr⟩
  by_cases hd : 1 < d
  · have hcard : Fintype.card I = d^n := by
      unfold I
      rw [Fintype.card_fun, Fintype.card_fin]
    have lower := cost_bound n d hn hcard a b c X Y Z G hint herr
    exact (strict_gain d n hd hg).not_ge (lower.trans (Nat.mul_le_mul_left 64 hcost))
  · have hzero : d^3-1 = 0 := by
      interval_cases d <;> decide
    have hpos : 0 < (a*b*c)^2 := by positivity
    rw [hzero,zero_pow (show n ≠ 0 by omega)] at hcost
    omega

end Geo258

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2.H2 := Geo258.rigidity
