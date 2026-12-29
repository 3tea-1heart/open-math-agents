import OMAReductions.R_mo_495145_R1_H2_R1
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.PathConnected

-- Credit: @ordinarybob

namespace MO495145Proof

open scoped BigOperators
open Polynomial


/-! ### Part 1: L1 norms, totalDegree bounds, and Principal Subresultant Coefficients (PSC) -/

/-- L1 norm of an integer multivariate polynomial: sum of absolute values of coefficients. -/
noncomputable def mvL1 {σ : Type*} (f : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ f.support, (f.coeff m).natAbs

lemma mvL1_zero {σ : Type*} : mvL1 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvL1]

lemma mvL1_eq_sum_of_subset {σ : Type*} (f : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : f.support ⊆ S) : mvL1 f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold mvL1
  refine Finset.sum_subset hS ?_
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

lemma mvL1_add {σ : Type*} (f g : MvPolynomial σ ℤ) : mvL1 (f + g) ≤ mvL1 f + mvL1 g := by
  classical
  let S := f.support ∪ g.support
  have hfg : (f + g).support ⊆ S := MvPolynomial.support_add
  rw [mvL1_eq_sum_of_subset (f + g) hfg,
    mvL1_eq_sum_of_subset f Finset.subset_union_left,
    mvL1_eq_sum_of_subset g Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

lemma mvL1_neg {σ : Type*} (f : MvPolynomial σ ℤ) : mvL1 (-f) = mvL1 f := by
  unfold mvL1
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [MvPolynomial.coeff_neg]

lemma mvL1_sub {σ : Type*} (f g : MvPolynomial σ ℤ) : mvL1 (f - g) ≤ mvL1 f + mvL1 g := by
  rw [sub_eq_add_neg, ← mvL1_neg g]
  exact mvL1_add f (-g)

lemma mvL1_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvL1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvL1_add _ _).trans (Nat.add_le_add_left ih _)

lemma mvL1_monomial {σ : Type*} (m : σ →₀ ℕ) (c : ℤ) :
    mvL1 (MvPolynomial.monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [mvL1_zero]
  · unfold mvL1
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]

lemma mvL1_C {σ : Type*} (c : ℤ) : mvL1 (MvPolynomial.C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [← MvPolynomial.monomial_zero', mvL1_monomial]

lemma mvL1_X {σ : Type*} (i : σ) : mvL1 (MvPolynomial.X i : MvPolynomial σ ℤ) = 1 := by
  rw [MvPolynomial.X, mvL1_monomial]; rfl

lemma mvL1_smul_int {σ : Type*} (c : ℤ) (f : MvPolynomial σ ℤ) :
    mvL1 (MvPolynomial.C c * f) = c.natAbs * mvL1 f := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [mvL1_zero]
  · have hsub : (MvPolynomial.C c * f).support ⊆ f.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
      exact MvPolynomial.mem_support_iff.mpr (fun h => hm (by rw [h, mul_zero]))
    rw [mvL1_eq_sum_of_subset _ hsub, mvL1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

lemma mvL1_mul {σ : Type*} (f g : MvPolynomial σ ℤ) : mvL1 (f * g) ≤ mvL1 f * mvL1 g := by
  classical
  have hrepr : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.monomial_mul]
  rw [hrepr]
  calc mvL1 (∑ a ∈ f.support, ∑ b ∈ g.support,
          MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b))
      ≤ ∑ a ∈ f.support, mvL1 (∑ b ∈ g.support,
          MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b)) := mvL1_sum _ _
    _ ≤ ∑ a ∈ f.support, ∑ b ∈ g.support,
          mvL1 (MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b)) :=
        Finset.sum_le_sum fun a _ => mvL1_sum _ _
    _ = ∑ a ∈ f.support, ∑ b ∈ g.support, (f.coeff a).natAbs * (g.coeff b).natAbs := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [mvL1_monomial, Int.natAbs_mul]
    _ = mvL1 f * mvL1 g := by
        unfold mvL1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

lemma mvL1_prod {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvL1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    change mvL1 (MvPolynomial.C (1 : ℤ) : MvPolynomial σ ℤ) ≤ 1
    rw [mvL1_C]; decide
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mvL1_mul _ _).trans (Nat.mul_le_mul_left _ ih)

lemma mvL1_det {σ : Type*} {s : ℕ} (M : Matrix (Fin s) (Fin s) (MvPolynomial σ ℤ))
    {H : ℕ} (hM : ∀ i j, mvL1 (M i j) ≤ H) :
    mvL1 M.det ≤ s.factorial * H ^ s := by
  rw [Matrix.det_apply]
  calc mvL1 (∑ τ : Equiv.Perm (Fin s), Equiv.Perm.sign τ • ∏ i : Fin s, M (τ i) i)
      ≤ ∑ τ : Equiv.Perm (Fin s), mvL1 (Equiv.Perm.sign τ • ∏ i : Fin s, M (τ i) i) :=
        mvL1_sum _ _
    _ = ∑ τ : Equiv.Perm (Fin s), mvL1 (∏ i : Fin s, M (τ i) i) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, mvL1_neg]
    _ ≤ ∑ _τ : Equiv.Perm (Fin s), H ^ s := by
        refine Finset.sum_le_sum fun τ _ => ?_
        calc mvL1 (∏ i : Fin s, M (τ i) i)
            ≤ ∏ i : Fin s, mvL1 (M (τ i) i) := mvL1_prod _ _
          _ ≤ ∏ _i : Fin s, H := Finset.prod_le_prod' fun i _ => hM (τ i) i
          _ = H ^ s := by simp
    _ = s.factorial * H ^ s := by
        simp [Fintype.card_perm, Fintype.card_fin]

lemma totalDegree_det {σ : Type*} {s : ℕ} (M : Matrix (Fin s) (Fin s) (MvPolynomial σ ℤ))
    {D : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ s * D := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro τ _
  have hsign : (Equiv.Perm.sign τ • ∏ i : Fin s, M (τ i) i).totalDegree ≤
      (∏ i : Fin s, M (τ i) i).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  refine hsign.trans ?_
  calc (∏ i : Fin s, M (τ i) i).totalDegree
      ≤ ∑ i : Fin s, (M (τ i) i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin s, D := Finset.sum_le_sum fun i _ => hM (τ i) i
    _ = s * D := by simp

/-! ### Relating `finSuccEquiv` coefficients to `totalDegree` and `mvL1` -/

lemma totalDegree_coeff_finSuccEquiv {m : ℕ} (f : MvPolynomial (Fin (m + 1)) ℤ) (j : ℕ) :
    ((MvPolynomial.finSuccEquiv ℤ m f).coeff j).totalDegree ≤ f.totalDegree := by
  rw [MvPolynomial.totalDegree]
  rw [Finset.sup_le_iff]
  intro d hd
  rw [MvPolynomial.mem_support_coeff_finSuccEquiv] at hd
  have hle := MvPolynomial.le_totalDegree hd
  have hsum : (Finsupp.cons j d).sum (fun _ e => e) = j + d.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [Fin.sum_univ_succ]
    simp
  omega

lemma natDegree_finSuccEquiv_le_totalDegree {m : ℕ} (f : MvPolynomial (Fin (m + 1)) ℤ) :
    (MvPolynomial.finSuccEquiv ℤ m f).natDegree ≤ f.totalDegree := by
  rw [MvPolynomial.natDegree_finSuccEquiv]
  exact MvPolynomial.degreeOf_le_totalDegree f 0

lemma mvL1_coeff_finSuccEquiv {m : ℕ} (f : MvPolynomial (Fin (m + 1)) ℤ) (j : ℕ) :
    mvL1 ((MvPolynomial.finSuccEquiv ℤ m f).coeff j) ≤ mvL1 f := by
  classical
  unfold mvL1
  have hinj : Function.Injective (Finsupp.cons j : (Fin m →₀ ℕ) → (Fin (m + 1) →₀ ℕ)) := by
    intro a b hab
    ext i
    have := congrFun (congrArg DFunLike.coe hab) i.succ
    simpa using this
  have hsub : ((MvPolynomial.finSuccEquiv ℤ m f).coeff j).support.image (Finsupp.cons j) ⊆
      f.support := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨d, hd, rfl⟩
    exact MvPolynomial.mem_support_coeff_finSuccEquiv.mp hd
  calc ∑ d ∈ ((MvPolynomial.finSuccEquiv ℤ m f).coeff j).support,
          (((MvPolynomial.finSuccEquiv ℤ m f).coeff j).coeff d).natAbs
      = ∑ d ∈ ((MvPolynomial.finSuccEquiv ℤ m f).coeff j).support,
          (f.coeff (Finsupp.cons j d)).natAbs := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    _ = ∑ u ∈ ((MvPolynomial.finSuccEquiv ℤ m f).coeff j).support.image (Finsupp.cons j),
          (f.coeff u).natAbs :=
        (Finset.sum_image (f := fun u => (f.coeff u).natAbs)
          (fun a _ b _ hab => hinj hab)).symm
    _ ≤ ∑ u ∈ f.support, (f.coeff u).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-! ### Polynomial truncation and Principal Subresultant Coefficients (PSC) -/

/-- Truncation of a polynomial `P` to degree at most `d`. -/
noncomputable def polyTrunc {R : Type*} [Semiring R] (d : ℕ) (P : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (P.coeff i)

lemma coeff_polyTrunc {R : Type*} [Semiring R] (d : ℕ) (P : R[X]) (i : ℕ) :
    (polyTrunc d P).coeff i = if i ≤ d then P.coeff i else 0 := by
  unfold polyTrunc
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hi : i ≤ d
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi]
    · intro hi'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro b hb
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hbi : b ≠ i := by omega
    simp [hbi]

lemma map_polyTrunc {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (d : ℕ) (P : R[X]) :
    (polyTrunc d P).map φ = polyTrunc d (P.map φ) := by
  ext i
  rw [Polynomial.coeff_map, coeff_polyTrunc, coeff_polyTrunc, Polynomial.coeff_map]
  split_ifs <;> simp

/-- Sylvester submatrix `S_k(A, B)` of size `(p + q - 2k) × (p + q - 2k)` for `k < min p q`.
Row `r` encodes the coefficient of `X^(k + r)` in `U * A + V * B` where
`deg U < q - k` (columns `0 .. q - k - 1`) and `deg V < p - k` (columns `q - k .. p + q - 2k - 1`). -/
def sylvesterSubmatrix {R : Type*} [CommRing R] (k p q : ℕ) (A B : R[X]) :
    Matrix (Fin (p + q - 2 * k)) (Fin (p + q - 2 * k)) R :=
  Matrix.of fun r c =>
    if c.val < q - k then
      if c.val ≤ k + r.val then A.coeff (k + r.val - c.val) else 0
    else
      let j := c.val - (q - k)
      if j ≤ k + r.val then B.coeff (k + r.val - j) else 0

/-- Principal subresultant coefficient `psc_k(p, q, A, B) = det S_k(A, B)`. -/
def psc {R : Type*} [CommRing R] (k p q : ℕ) (A B : R[X]) : R :=
  (sylvesterSubmatrix k p q A B).det

lemma psc_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k p q : ℕ) (A B : R[X]) :
    φ (psc k p q A B) = psc k p q (A.map φ) (B.map φ) := by
  unfold psc
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvesterSubmatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- Over any field, `M.det = 0` iff there exists a nonzero vector `w` with `M.mulVec w = 0`. -/
lemma det_eq_zero_iff_exists_mulVec_eq_zero {K : Type*} [Field K] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) K) :
    M.det = 0 ↔ ∃ w : Fin s → K, w ≠ 0 ∧ M.mulVec w = 0 := by
  have h1 : M.det = 0 ↔ ¬ IsUnit M.det := by rw [isUnit_iff_ne_zero, not_not]
  rw [h1, ← not_iff_not, not_not]
  push Not
  rw [← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hU w hw hmul
    apply hw
    have hinv : (↑hU.unit⁻¹ : Matrix (Fin s) (Fin s) K) * M = 1 := hU.unit.inv_mul
    calc w = (1 : Matrix (Fin s) (Fin s) K).mulVec w := by simp
      _ = ((↑hU.unit⁻¹ : Matrix (Fin s) (Fin s) K) * M).mulVec w := by rw [hinv]
      _ = (↑hU.unit⁻¹ : Matrix (Fin s) (Fin s) K).mulVec (M.mulVec w) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  · intro hinj
    have hlin : Function.Injective M.mulVecLin := by
      intro x y hxy
      have hsub : M.mulVec (x - y) = 0 := by
        change M.mulVecLin (x - y) = 0
        rw [map_sub, hxy, sub_self]
      by_contra hne
      exact hinj (x - y) (sub_ne_zero.mpr hne) hsub
    have hbij : Function.Bijective M.mulVecLin :=
      ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
    let e : (Fin s → K) ≃ₗ[K] (Fin s → K) := LinearEquiv.ofBijective M.mulVecLin hbij
    let N : Matrix (Fin s) (Fin s) K := LinearMap.toMatrix' e.symm.toLinearMap
    have hM : M = LinearMap.toMatrix' M.mulVecLin := by
      ext i j
      simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hMN : M * N = 1 := by
      conv_lhs => rw [hM]
      rw [← LinearMap.toMatrix'_comp]
      have hcomp : M.mulVecLin.comp e.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro v; exact e.apply_symm_apply v
      rw [hcomp, LinearMap.toMatrix'_id]
    have hNM : N * M = 1 := by
      conv_lhs => rw [hM]
      rw [← LinearMap.toMatrix'_comp]
      have hcomp : e.symm.toLinearMap.comp M.mulVecLin = LinearMap.id := by
        apply LinearMap.ext; intro v; exact e.symm_apply_apply v
      rw [hcomp, LinearMap.toMatrix'_id]
    exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

/-- Core Sylvester submatrix multiplication identity over any field. -/
lemma sylvesterSubmatrix_mulVec_coeff {K : Type*} [Field K] {k p q : ℕ}
    (hk : k < min p q) (A B : K[X]) (hA : A.natDegree = p) (hB : B.natDegree = q)
    (w : Fin (p + q - 2 * k) → K) :
    let U : K[X] := ∑ i ∈ Finset.range (q - k),
      Polynomial.monomial i (if hi : i < p + q - 2 * k then w ⟨i, hi⟩ else 0)
    let V : K[X] := ∑ j ∈ Finset.range (p - k),
      Polynomial.monomial j (if hj : q - k + j < p + q - 2 * k then w ⟨q - k + j, hj⟩ else 0)
    (sylvesterSubmatrix k p q A B).mulVec w = 0 ↔
      ∀ m : ℕ, k ≤ m → (U * A + V * B).coeff m = 0 := by
  intro U V
  have hkp : k < p := lt_of_lt_of_le hk (min_le_left _ _)
  have hkq : k < q := lt_of_lt_of_le hk (min_le_right _ _)
  have hU_coeff : ∀ i, U.coeff i =
      if hi : i < q - k then w ⟨i, by omega⟩ else 0 := by
    intro i
    dsimp [U]
    rw [Polynomial.finsetSum_coeff]
    by_cases hi : i < q - k
    · rw [dif_pos hi, Finset.sum_eq_single i]
      · simp [show i < p + q - 2 * k by omega]
      · intro b _ hbi; simp [Polynomial.coeff_monomial, hbi]
      · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
    · rw [dif_neg hi, Finset.sum_eq_zero]
      intro b hb
      have hbi : b ≠ i := by have := Finset.mem_range.mp hb; omega
      simp [Polynomial.coeff_monomial, hbi]
  have hV_coeff : ∀ j, V.coeff j =
      if hj : j < p - k then w ⟨q - k + j, by omega⟩ else 0 := by
    intro j
    dsimp [V]
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : j < p - k
    · rw [dif_pos hj, Finset.sum_eq_single j]
      · simp [show q - k + j < p + q - 2 * k by omega]
      · intro b _ hbj; simp [Polynomial.coeff_monomial, hbj]
      · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
    · rw [dif_neg hj, Finset.sum_eq_zero]
      intro b hb
      have hbj : b ≠ j := by have := Finset.mem_range.mp hb; omega
      simp [Polynomial.coeff_monomial, hbj]
  have hUA_zero : ∀ m, p + q - k ≤ m → (U * A).coeff m = 0 := by
    intro m hm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 < q - k
    · have hx2 : A.natDegree < x.2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2, mul_zero]
    · rw [hU_coeff x.1, dif_neg hx1, zero_mul]
  have hVB_zero : ∀ m, p + q - k ≤ m → (V * B).coeff m = 0 := by
    intro m hm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 < p - k
    · have hx2 : B.natDegree < x.2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2, mul_zero]
    · rw [hV_coeff x.1, dif_neg hx1, zero_mul]
  have hrow : ∀ r : Fin (p + q - 2 * k),
      (sylvesterSubmatrix k p q A B).mulVec w r = (U * A + V * B).coeff (k + r.val) := by
    intro r
    rw [Matrix.mulVec, dotProduct, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have hpart1 : ∑ c ∈ (Finset.univ : Finset (Fin (p + q - 2 * k))).filter (fun c => c.val < q - k),
        sylvesterSubmatrix k p q A B r c * w c =
        ∑ x ∈ Finset.antidiagonal (k + r.val), U.coeff x.1 * A.coeff x.2 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => U.coeff i * A.coeff j)]
      symm
      calc ∑ i ∈ Finset.range (k + r.val + 1), U.coeff i * A.coeff (k + r.val - i)
          = ∑ i ∈ (Finset.range (q - k)).filter (fun i => i ≤ k + r.val),
              (if hi : i < p + q - 2 * k then w ⟨i, hi⟩ else 0) * A.coeff (k + r.val - i) := by
            refine Finset.sum_bij_ne_zero (fun i _ _ => i) ?_ ?_ ?_ ?_
            · intro i hi hne
              have hile : i ≤ k + r.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hiq : i < q - k := by
                by_contra hc
                exact hne (by rw [hU_coeff i, dif_neg hc, zero_mul])
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiq, hile⟩
            · intro _ _ _ _ _ _ h; exact h
            · intro i hi hne
              rcases Finset.mem_filter.mp hi with ⟨hiq, hile⟩
              have hiq' : i < q - k := Finset.mem_range.mp hiq
              refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hile), ?_, rfl⟩
              rw [hU_coeff i, dif_pos hiq']
              simpa [show i < p + q - 2 * k by omega] using hne
            · intro i hi hne
              have hiq : i < q - k := by
                by_contra hc
                exact hne (by rw [hU_coeff i, dif_neg hc, zero_mul])
              rw [hU_coeff i, dif_pos hiq, dif_pos (show i < p + q - 2 * k by omega)]
        _ = ∑ c ∈ (Finset.univ : Finset (Fin (p + q - 2 * k))).filter (fun c => c.val < q - k),
              sylvesterSubmatrix k p q A B r c * w c := by
            symm
            refine Finset.sum_bij_ne_zero (fun c _ _ => c.val) ?_ ?_ ?_ ?_
            · intro c hc hne
              have hcq : c.val < q - k := (Finset.mem_filter.mp hc).2
              have hle : c.val ≤ k + r.val := by
                by_contra hlt
                simp [sylvesterSubmatrix, hcq, hlt] at hne
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcq, hle⟩
            · intro a _ _ b _ _ hab; exact Fin.ext hab
            · intro i hi hne
              rcases Finset.mem_filter.mp hi with ⟨hiq, hile⟩
              have hiq' : i < q - k := Finset.mem_range.mp hiq
              have his : i < p + q - 2 * k := by omega
              refine ⟨⟨i, his⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiq'⟩, ?_, rfl⟩
              simp only [sylvesterSubmatrix, Matrix.of_apply, if_pos hiq', if_pos hile]
              rw [mul_comm]
              simpa [his] using hne
            · intro c hc hne
              have hcq : c.val < q - k := (Finset.mem_filter.mp hc).2
              have hle : c.val ≤ k + r.val := by
                by_contra hlt
                simp [sylvesterSubmatrix, hcq, hlt] at hne
              simp only [sylvesterSubmatrix, Matrix.of_apply, if_pos hcq, if_pos hle,
                dif_pos c.isLt, Fin.eta]
              exact mul_comm _ _
    have hpart2 : ∑ c ∈ (Finset.univ : Finset (Fin (p + q - 2 * k))).filter (fun c => ¬ c.val < q - k),
        sylvesterSubmatrix k p q A B r c * w c =
        ∑ x ∈ Finset.antidiagonal (k + r.val), V.coeff x.1 * B.coeff x.2 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => V.coeff i * B.coeff j)]
      symm
      calc ∑ j ∈ Finset.range (k + r.val + 1), V.coeff j * B.coeff (k + r.val - j)
          = ∑ j ∈ (Finset.range (p - k)).filter (fun j => j ≤ k + r.val),
              (if hj : q - k + j < p + q - 2 * k then w ⟨q - k + j, hj⟩ else 0) *
                B.coeff (k + r.val - j) := by
            refine Finset.sum_bij_ne_zero (fun j _ _ => j) ?_ ?_ ?_ ?_
            · intro j hj hne
              have hjle : j ≤ k + r.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hjp : j < p - k := by
                by_contra hc
                exact hne (by rw [hV_coeff j, dif_neg hc, zero_mul])
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjp, hjle⟩
            · intro _ _ _ _ _ _ h; exact h
            · intro j hj hne
              rcases Finset.mem_filter.mp hj with ⟨hjp, hjle⟩
              have hjp' : j < p - k := Finset.mem_range.mp hjp
              refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), ?_, rfl⟩
              rw [hV_coeff j, dif_pos hjp']
              simpa [show q - k + j < p + q - 2 * k by omega] using hne
            · intro j hj hne
              have hjp : j < p - k := by
                by_contra hc
                exact hne (by rw [hV_coeff j, dif_neg hc, zero_mul])
              rw [hV_coeff j, dif_pos hjp, dif_pos (show q - k + j < p + q - 2 * k by omega)]
        _ = ∑ c ∈ (Finset.univ : Finset (Fin (p + q - 2 * k))).filter (fun c => ¬ c.val < q - k),
              sylvesterSubmatrix k p q A B r c * w c := by
            symm
            refine Finset.sum_bij_ne_zero (fun c _ _ => c.val - (q - k)) ?_ ?_ ?_ ?_
            · intro c hc hne
              have hge : ¬ c.val < q - k := (Finset.mem_filter.mp hc).2
              have hclt := c.isLt
              have hjp : c.val - (q - k) < p - k := by omega
              have hle : c.val - (q - k) ≤ k + r.val := by
                by_contra hlt
                exact hne (by simp [sylvesterSubmatrix, hge]; intro h; omega)
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjp, hle⟩
            · intro a ha _ b hb _ hab
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by omega)
            · intro j hj hne
              rcases Finset.mem_filter.mp hj with ⟨hjp, hjle⟩
              have hjp' : j < p - k := Finset.mem_range.mp hjp
              have hjs : q - k + j < p + q - 2 * k := by omega
              refine ⟨⟨q - k + j, hjs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_, by dsimp; omega⟩
              simp only [sylvesterSubmatrix, Matrix.of_apply, show ¬ (q - k + j < q - k) by omega,
                if_false, Nat.add_sub_cancel_left, if_pos hjle]
              rw [mul_comm]
              simpa [hjs] using hne
            · intro c hc hne
              have hge : ¬ c.val < q - k := (Finset.mem_filter.mp hc).2
              have hclt := c.isLt
              have hle : c.val - (q - k) ≤ k + r.val := by
                by_contra hlt
                exact hne (by simp [sylvesterSubmatrix, hge]; intro h; omega)
              have hlt' : q - k + (c.val - (q - k)) < p + q - 2 * k := by omega
              simp only [sylvesterSubmatrix, Matrix.of_apply, if_neg hge, if_pos hle, dif_pos hlt']
              have hidx : (⟨q - k + (c.val - (q - k)), hlt'⟩ : Fin (p + q - 2 * k)) = c :=
                Fin.ext (by dsimp; omega)
              rw [hidx, mul_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin (p + q - 2 * k) => c.val < q - k),
      hpart1, hpart2]
  constructor
  · intro hw m hm
    by_cases hlt : m < p + q - k
    · have hr : m - k < p + q - 2 * k := by omega
      have h0 := congrFun hw ⟨m - k, hr⟩
      rw [hrow ⟨m - k, hr⟩, show k + (m - k) = m by omega] at h0
      exact h0
    · rw [Polynomial.coeff_add, hUA_zero m (by omega), hVB_zero m (by omega), add_zero]
  · intro hm
    funext r
    rw [hrow r]
    exact hm (k + r.val) (Nat.le_add_right k r.val)

/-- Subresultant GCD characterization over any field `K`:
for `A, B : K[X]` of exact degrees `p ≥ 1, q ≥ 1` and `k < min p q`:
- if `k < (EuclideanDomain.gcd A B).natDegree`, then `psc k p q A B = 0`;
- if `k = (EuclideanDomain.gcd A B).natDegree`, then `psc k p q A B ≠ 0`. -/
lemma psc_eq_zero_of_lt_natDegree_gcd {K : Type*} [Field K] [DecidableEq K] {k p q : ℕ}
    (hk : k < min p q) {A B : K[X]} (hA : A.natDegree = p) (hB : B.natDegree = q)
    (hlt : k < (EuclideanDomain.gcd A B).natDegree) :
    psc k p q A B = 0 := by
  have hkp : k < p := lt_of_lt_of_le hk (min_le_left _ _)
  have hkq : k < q := lt_of_lt_of_le hk (min_le_right _ _)
  have hA0 : A ≠ 0 := by intro h; rw [h, natDegree_zero] at hA; omega
  have hB0 : B ≠ 0 := by intro h; rw [h, natDegree_zero] at hB; omega
  set D := EuclideanDomain.gcd A B
  have hD0 : D ≠ 0 := fun h => hA0 (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left A B))
  obtain ⟨A', hA'⟩ := EuclideanDomain.gcd_dvd_left A B
  obtain ⟨B', hB'⟩ := EuclideanDomain.gcd_dvd_right A B
  have hA'0 : A' ≠ 0 := right_ne_zero_of_mul (hA' ▸ hA0)
  have hB'0 : B' ≠ 0 := right_ne_zero_of_mul (hB' ▸ hB0)
  have hdegA' : A'.natDegree < p - k := by
    have := Polynomial.natDegree_mul hD0 hA'0
    rw [← hA', hA] at this; omega
  have hdegB' : B'.natDegree < q - k := by
    have := Polynomial.natDegree_mul hD0 hB'0
    rw [← hB', hB] at this; omega
  let w : Fin (p + q - 2 * k) → K := fun c =>
    if c.val < q - k then B'.coeff c.val else -(A'.coeff (c.val - (q - k)))
  rw [psc, det_eq_zero_iff_exists_mulVec_eq_zero]
  refine ⟨w, ?_, ?_⟩
  · intro hw
    apply hB'0
    ext i
    by_cases hi : i < q - k
    · have := congrFun hw ⟨i, by omega⟩
      simpa [w, hi] using this
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · refine (sylvesterSubmatrix_mulVec_coeff hk A B hA hB w).mpr ?_
    have hUeq : (∑ i ∈ Finset.range (q - k),
        Polynomial.monomial i (if hi : i < p + q - 2 * k then w ⟨i, hi⟩ else 0)) = B' := by
      ext i
      rw [Polynomial.finsetSum_coeff]
      by_cases hi : i < q - k
      · rw [Finset.sum_eq_single i]
        · simp [w, hi, show i < p + q - 2 * k by omega]
        · intro b _ hbi; simp [Polynomial.coeff_monomial, hbi]
        · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
        intro b hb
        have hbi : b ≠ i := by have := Finset.mem_range.mp hb; omega
        simp [Polynomial.coeff_monomial, hbi]
    have hVeq : (∑ j ∈ Finset.range (p - k),
        Polynomial.monomial j (if hj : q - k + j < p + q - 2 * k then w ⟨q - k + j, hj⟩ else 0)) = -A' := by
      ext j
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_neg]
      by_cases hj : j < p - k
      · rw [Finset.sum_eq_single j]
        · simp [w, show ¬ (q - k + j < q - k) by omega,
            show q - k + j < p + q - 2 * k by omega]
        · intro b _ hbj; simp [Polynomial.coeff_monomial, hbj]
        · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero, Finset.sum_eq_zero]
        intro b hb
        have hbj : b ≠ j := by have := Finset.mem_range.mp hb; omega
        simp [Polynomial.coeff_monomial, hbj]
    rw [hUeq, hVeq]
    have hzero : B' * A + (-A') * B = 0 := by
      calc B' * A + (-A') * B
          = B' * (D * A') + (-A') * (D * B') := by
              exact congrArg₂ (· + ·) (congrArg (B' * ·) hA') (congrArg ((-A') * ·) hB')
        _ = 0 := by ring
    intro m _; rw [hzero, Polynomial.coeff_zero]

lemma psc_ne_zero_of_eq_natDegree_gcd {K : Type*} [Field K] [DecidableEq K] {k p q : ℕ}
    (hk : k < min p q) {A B : K[X]} (hA : A.natDegree = p) (hB : B.natDegree = q)
    (heq : (EuclideanDomain.gcd A B).natDegree = k) :
    psc k p q A B ≠ 0 := by
  have hkp : k < p := lt_of_lt_of_le hk (min_le_left _ _)
  have hkq : k < q := lt_of_lt_of_le hk (min_le_right _ _)
  have hA0 : A ≠ 0 := by intro h; rw [h, natDegree_zero] at hA; omega
  have hB0 : B ≠ 0 := by intro h; rw [h, natDegree_zero] at hB; omega
  rw [psc, ne_eq, det_eq_zero_iff_exists_mulVec_eq_zero]
  rintro ⟨w, hw0, hmul⟩
  have hmul' := (sylvesterSubmatrix_mulVec_coeff hk A B hA hB w).mp hmul
  set U : K[X] := ∑ i ∈ Finset.range (q - k),
    Polynomial.monomial i (if hi : i < p + q - 2 * k then w ⟨i, hi⟩ else 0)
  set V : K[X] := ∑ j ∈ Finset.range (p - k),
    Polynomial.monomial j (if hj : q - k + j < p + q - 2 * k then w ⟨q - k + j, hj⟩ else 0)
  set D := EuclideanDomain.gcd A B
  have hD0 : D ≠ 0 := fun h => hA0 (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left A B))
  have hdvd : D ∣ U * A + V * B :=
    dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left A B) U)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right A B) V)
  have hsum_zero : U * A + V * B = 0 := by
    by_contra hne
    have hle : D.natDegree ≤ (U * A + V * B).natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt : (U * A + V * B).natDegree < k := by
      by_contra hge
      push Not at hge
      have hlc : (U * A + V * B).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      exact hlc (hmul' _ hge)
    omega
  obtain ⟨A', hA'⟩ := EuclideanDomain.gcd_dvd_left A B
  obtain ⟨B', hB'⟩ := EuclideanDomain.gcd_dvd_right A B
  have hA'0 : A' ≠ 0 := right_ne_zero_of_mul (hA' ▸ hA0)
  have hB'0 : B' ≠ 0 := right_ne_zero_of_mul (hB' ▸ hB0)
  have hrel : U * A' = (-V) * B' := by
    have hmul' : D * (U * A' + V * B') = 0 := by
      calc D * (U * A' + V * B') = U * (D * A') + V * (D * B') := by ring
        _ = U * A + V * B := by rw [← hA', ← hB']
        _ = 0 := hsum_zero
    have h0 := (mul_eq_zero.mp hmul').resolve_left hD0
    linear_combination h0
  have hcop : IsCoprime A' B' := by
    have hbez : A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B = D :=
      (EuclideanDomain.gcd_eq_gcd_ab A B).symm
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    have h1 : D * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B' - 1) = 0 := by
      calc D * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B' - 1)
          = (D * A') * EuclideanDomain.gcdA A B + (D * B') * EuclideanDomain.gcdB A B - D := by ring
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B - D := by rw [← hA', ← hB']
        _ = 0 := sub_eq_zero.mpr hbez
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hD0)
  have hB'dvdU : B' ∣ U := hcop.symm.dvd_of_dvd_mul_right ⟨-V, by rw [hrel, mul_comm]⟩
  have hU0 : U = 0 := by
    by_contra hUne
    have hle : B'.natDegree ≤ U.natDegree := Polynomial.natDegree_le_of_dvd hB'dvdU hUne
    have hdegB' : B'.natDegree = q - k := by
      have := Polynomial.natDegree_mul hD0 hB'0
      rw [← hB', hB, heq] at this; omega
    have hUzero_ge : ∀ m, q - k ≤ m → U.coeff m = 0 := by
      intro m hm
      dsimp [U]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
      intro i hi
      have hne' : i ≠ m := by have := Finset.mem_range.mp hi; omega
      simp [Polynomial.coeff_monomial, hne']
    have hdegU : U.natDegree < q - k := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hUne (hUzero_ge U.natDegree hge)
    omega
  have hV0 : V = 0 := by
    rw [hU0, zero_mul] at hrel
    exact neg_eq_zero.mp ((mul_eq_zero.mp hrel.symm).resolve_right hB'0)
  apply hw0
  funext c
  by_cases hc : c.val < q - k
  · have h0 := congrArg (fun P : K[X] => P.coeff c.val) hU0
    dsimp [U] at h0
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single c.val] at h0
    · simpa [Polynomial.coeff_monomial] using h0
    · intro b _ hbc; simp [Polynomial.coeff_monomial, hbc]
    · intro hc'; exact absurd (Finset.mem_range.mpr hc) hc'
  · have hj : c.val - (q - k) < p - k := by omega
    have h0 := congrArg (fun P : K[X] => P.coeff (c.val - (q - k))) hV0
    dsimp [V] at h0
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (c.val - (q - k))] at h0
    · simp only [Polynomial.coeff_monomial, ↓reduceIte,
        show q - k + (c.val - (q - k)) < p + q - 2 * k by omega, ↓reduceDIte] at h0
      have hidx : (⟨q - k + (c.val - (q - k)), by omega⟩ : Fin (p + q - 2 * k)) = c :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at h0
    · intro b _ hbj; simp [Polynomial.coeff_monomial, hbj]
    · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'

/-- Two pairs `(A₁, B₁)` and `(A₂, B₂)` of equal positive degrees with identical PSC vanishing
patterns have identical `natDegree (gcd A B)`. -/
lemma natDegree_gcd_eq_of_psc_iff {K : Type*} [Field K] [DecidableEq K] {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    {A₁ B₁ A₂ B₂ : K[X]} (hA₁ : A₁.natDegree = p) (hB₁ : B₁.natDegree = q)
    (hA₂ : A₂.natDegree = p) (hB₂ : B₂.natDegree = q)
    (hpsc : ∀ k < min p q, psc k p q A₁ B₁ = 0 ↔ psc k p q A₂ B₂ = 0) :
    (EuclideanDomain.gcd A₁ B₁).natDegree = (EuclideanDomain.gcd A₂ B₂).natDegree := by
  set m₁ := (EuclideanDomain.gcd A₁ B₁).natDegree
  set m₂ := (EuclideanDomain.gcd A₂ B₂).natDegree
  have hle_min : ∀ (A B : K[X]), A.natDegree = p → B.natDegree = q →
      (EuclideanDomain.gcd A B).natDegree ≤ min p q := by
    intro A B hA hB
    have hA0 : A ≠ 0 := by intro h; rw [h, natDegree_zero] at hA; omega
    have hB0 : B ≠ 0 := by intro h; rw [h, natDegree_zero] at hB; omega
    exact le_min
      (hA ▸ Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left A B) hA0)
      (hB ▸ Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right A B) hB0)
  have hm₁ : m₁ ≤ min p q := hle_min A₁ B₁ hA₁ hB₁
  have hm₂ : m₂ ≤ min p q := hle_min A₂ B₂ hA₂ hB₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hlt' : m₁ < min p q := lt_of_lt_of_le hlt hm₂
    have h1 := psc_ne_zero_of_eq_natDegree_gcd hlt' hA₁ hB₁ rfl
    have h2 := psc_eq_zero_of_lt_natDegree_gcd hlt' hA₂ hB₂ hlt
    exact h1 ((hpsc m₁ hlt').mpr h2)
  · have hlt' : m₂ < min p q := lt_of_lt_of_le hlt hm₁
    have h1 := psc_eq_zero_of_lt_natDegree_gcd hlt' hA₁ hB₁ hlt
    have h2 := psc_ne_zero_of_eq_natDegree_gcd hlt' hA₂ hB₂ rfl
    exact h2 ((hpsc m₂ hlt').mp h1)

lemma mvL1_natCast_mul {σ : Type*} (k : ℕ) (f : MvPolynomial σ ℤ) :
    mvL1 ((k : MvPolynomial σ ℤ) * f) = k * mvL1 f := by
  have hk : (k : MvPolynomial σ ℤ) = MvPolynomial.C (k : ℤ) := by simp
  rw [hk, mvL1_smul_int]
  simp

lemma totalDegree_natCast_mul_le {σ : Type*} (k : ℕ) (f : MvPolynomial σ ℤ) :
    ((k : MvPolynomial σ ℤ) * f).totalDegree ≤ f.totalDegree := by
  have hk : (k : MvPolynomial σ ℤ) = MvPolynomial.C (k : ℤ) := by simp
  rw [hk]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

lemma mvL1_psc_le {m : ℕ} {k p q D H : ℕ} (_hk : k < min p q)
    (hp : p ≤ D) (hq : q ≤ D) (hD : 1 ≤ D) (hH : 1 ≤ H)
    {A B : (MvPolynomial (Fin m) ℤ)[X]}
    (hA : ∀ i, mvL1 (A.coeff i) ≤ D * H)
    (hB : ∀ i, mvL1 (B.coeff i) ≤ D * H) :
    mvL1 (psc k p q A B) ≤ (2 * D * D * H) ^ (2 * D) := by
  have hmat : ∀ r c, mvL1 (sylvesterSubmatrix k p q A B r c) ≤ D * H := by
    intro r c
    simp only [sylvesterSubmatrix, Matrix.of_apply]
    split_ifs
    · exact hA _
    · simp [mvL1_zero]
    · exact hB _
    · simp [mvL1_zero]
  set s := p + q - 2 * k
  have hs : s ≤ 2 * D := by omega
  have h1 : mvL1 (psc k p q A B) ≤ s.factorial * (D * H) ^ s := mvL1_det _ hmat
  have hfac : s.factorial ≤ s ^ s := Nat.factorial_le_pow s
  have hbase : s * (D * H) ≤ 2 * D * D * H := by
    calc s * (D * H) ≤ (2 * D) * (D * H) := Nat.mul_le_mul_right _ hs
      _ = 2 * D * D * H := by ring
  have hpos : 1 ≤ 2 * D * D * H :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hD) hD) hH
  calc mvL1 (psc k p q A B)
      ≤ s.factorial * (D * H) ^ s := h1
    _ ≤ s ^ s * (D * H) ^ s := Nat.mul_le_mul_right _ hfac
    _ = (s * (D * H)) ^ s := (Nat.mul_pow _ _ _).symm
    _ ≤ (2 * D * D * H) ^ s := Nat.pow_le_pow_left hbase s
    _ ≤ (2 * D * D * H) ^ (2 * D) := Nat.pow_le_pow_right hpos hs

lemma totalDegree_psc_le {m : ℕ} {k p q D : ℕ} (hp : p ≤ D) (hq : q ≤ D)
    {A B : (MvPolynomial (Fin m) ℤ)[X]}
    (hA : ∀ i, (A.coeff i).totalDegree ≤ D)
    (hB : ∀ i, (B.coeff i).totalDegree ≤ D) :
    (psc k p q A B).totalDegree ≤ 2 * D * D := by
  have hmat : ∀ r c, (sylvesterSubmatrix k p q A B r c).totalDegree ≤ D := by
    intro r c
    simp only [sylvesterSubmatrix, Matrix.of_apply]
    split_ifs
    · exact hA _
    · simp
    · exact hB _
    · simp
  have hs : p + q - 2 * k ≤ 2 * D := by omega
  calc (psc k p q A B).totalDegree
      ≤ (p + q - 2 * k) * D := totalDegree_det _ hmat
    _ ≤ (2 * D) * D := Nat.mul_le_mul_right D hs
    _ = 2 * D * D := by ring



/-! ### Part 2a: Root multiplicities, GCD degree over ℂ, and complex root continuity -/

lemma rootMultiplicity_gcd {F G : ℂ[X]} (hF : F ≠ 0) (hG : G ≠ 0) (z : ℂ) :
    (EuclideanDomain.gcd F G).rootMultiplicity z =
      min (F.rootMultiplicity z) (G.rootMultiplicity z) := by
  classical
  set D := EuclideanDomain.gcd F G
  have hD0 : D ≠ 0 := fun h => hF (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left F G))
  apply le_antisymm
  · exact le_min
      ((Polynomial.le_rootMultiplicity_iff hF).mpr
        ((Polynomial.pow_rootMultiplicity_dvd D z).trans (EuclideanDomain.gcd_dvd_left F G)))
      ((Polynomial.le_rootMultiplicity_iff hG).mpr
        ((Polynomial.pow_rootMultiplicity_dvd D z).trans (EuclideanDomain.gcd_dvd_right F G)))
  · rw [Polynomial.le_rootMultiplicity_iff hD0]
    refine EuclideanDomain.dvd_gcd ?_ ?_
    · exact (pow_dvd_pow (X - C z) (min_le_left _ _)).trans
        (Polynomial.pow_rootMultiplicity_dvd F z)
    · exact (pow_dvd_pow (X - C z) (min_le_right _ _)).trans
        (Polynomial.pow_rootMultiplicity_dvd G z)

lemma rootMultiplicity_derivative_of_pos {F : ℂ[X]} (hF : F ≠ 0) (z : ℂ)
    (hpos : 0 < F.rootMultiplicity z) :
    (Polynomial.derivative F).rootMultiplicity z = F.rootMultiplicity z - 1 := by
  classical
  set e := F.rootMultiplicity z
  obtain ⟨Q, hQ⟩ := Polynomial.pow_rootMultiplicity_dvd F z
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hF)
  have hQeval : Q.eval z ≠ 0 := by
    intro h0
    have hdvd : (X - C z) ∣ Q := Polynomial.dvd_iff_isRoot.mpr h0
    obtain ⟨R, hR⟩ := hdvd
    have hpow : (X - C z) ^ (e + 1) ∣ F := by
      refine ⟨R, ?_⟩
      rw [hQ, hR, pow_succ]; ring
    have hle := (Polynomial.le_rootMultiplicity_iff hF).mpr hpow
    omega
  have hpow_e : (X - C z) ^ e = (X - C z) ^ (e - 1) * (X - C z) := by
    have he : e = (e - 1) + 1 := by omega
    conv_lhs => rw [he, pow_succ]
  have hderiv : Polynomial.derivative F =
      (X - C z) ^ (e - 1) * (C (e : ℂ) * Q + (X - C z) * Polynomial.derivative Q) := by
    rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one]
    rw [hpow_e]
    ring
  set W : ℂ[X] := C (e : ℂ) * Q + (X - C z) * Polynomial.derivative Q
  have hWeval : W.eval z ≠ 0 := by
    simp only [W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hQeval
  have hF'0 : Polynomial.derivative F ≠ 0 := by
    rw [hderiv]
    refine mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z)) ?_
    intro hW0
    exact hWeval (by rw [hW0, Polynomial.eval_zero])
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hge : e ≤ (Polynomial.derivative F).rootMultiplicity z := by omega
    have hdvd : (X - C z) ^ e ∣ Polynomial.derivative F :=
      (pow_dvd_pow (X - C z) hge).trans
        (Polynomial.pow_rootMultiplicity_dvd (Polynomial.derivative F) z)
    obtain ⟨R, hR⟩ := hdvd
    have hmul : (X - C z) ^ (e - 1) * W = (X - C z) ^ (e - 1) * ((X - C z) * R) := by
      calc (X - C z) ^ (e - 1) * W = Polynomial.derivative F := hderiv.symm
        _ = (X - C z) ^ e * R := hR
        _ = (X - C z) ^ (e - 1) * ((X - C z) * R) := by rw [hpow_e, mul_assoc]
    have hW : W = (X - C z) * R :=
      mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z)) hmul
    exact hWeval (by rw [hW, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul])
  · rw [Polynomial.le_rootMultiplicity_iff hF'0, hderiv]
    exact dvd_mul_right _ _

lemma natDegree_eq_sum_rootMultiplicity (F : ℂ[X]) :
    F.natDegree = ∑ z ∈ F.roots.toFinset, F.rootMultiplicity z := by
  classical
  have hsp : F.Splits := IsAlgClosed.splits F
  rw [hsp.natDegree_eq_card_roots]
  rw [Finset.sum_congr rfl (fun z _ => (Polynomial.count_roots F).symm)]
  exact (Multiset.toFinset_sum_count_eq F.roots).symm

lemma natDegree_gcd_eq_sum_min_rootMultiplicity {F G : ℂ[X]} (hF : F ≠ 0) (hG : G ≠ 0) :
    (EuclideanDomain.gcd F G).natDegree =
      ∑ z ∈ F.roots.toFinset, min (F.rootMultiplicity z) (G.rootMultiplicity z) := by
  classical
  set D := EuclideanDomain.gcd F G
  have hD0 : D ≠ 0 := fun h => hF (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left F G))
  have hsub : D.roots.toFinset ⊆ F.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD0, Polynomial.IsRoot] at hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF, Polynomial.IsRoot]
    obtain ⟨Q, hQ⟩ := EuclideanDomain.gcd_dvd_left F G
    rw [hQ, Polynomial.eval_mul, hz, zero_mul]
  rw [natDegree_eq_sum_rootMultiplicity D]
  calc ∑ z ∈ D.roots.toFinset, D.rootMultiplicity z
      = ∑ z ∈ F.roots.toFinset, D.rootMultiplicity z := by
        refine Finset.sum_subset hsub ?_
        intro z _ hz
        rw [← Polynomial.count_roots]
        exact Multiset.count_eq_zero.mpr (fun hm => hz (Multiset.mem_toFinset.mpr hm))
    _ = ∑ z ∈ F.roots.toFinset, min (F.rootMultiplicity z) (G.rootMultiplicity z) := by
        refine Finset.sum_congr rfl fun z _ => rootMultiplicity_gcd hF hG z

lemma natDegree_eq_distinctRoots_add_gcd_derivative {F : ℂ[X]} (hF : 1 ≤ F.natDegree) :
    F.natDegree = F.roots.toFinset.card + (EuclideanDomain.gcd F (Polynomial.derivative F)).natDegree := by
  classical
  have hF0 : F ≠ 0 := by intro h; rw [h, natDegree_zero] at hF; omega
  have hF'0 : Polynomial.derivative F ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun P : ℂ[X] => P.coeff (F.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcoeff
    have hidx : F.natDegree - 1 + 1 = F.natDegree := by omega
    have hcast : ((F.natDegree - 1 : ℕ) : ℂ) + 1 = (F.natDegree : ℂ) := by exact_mod_cast hidx
    rw [hidx, hcast] at hcoeff
    have hlc : F.coeff F.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF0
    have hnat : ((F.natDegree : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hlc hnat hcoeff
  rw [natDegree_gcd_eq_sum_min_rootMultiplicity hF0 hF'0,
    natDegree_eq_sum_rootMultiplicity F, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hpos : 0 < F.rootMultiplicity z := by
    rw [← Polynomial.count_roots]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)
  rw [rootMultiplicity_derivative_of_pos hF0 z hpos, min_eq_right (Nat.sub_le _ 1)]
  omega

/-- Cauchy upper bound for complex roots of a polynomial of degree `d ≥ 1`. -/
lemma cauchy_root_norm_le {F : ℂ[X]} {d : ℕ} (hd : F.natDegree = d) (hd1 : 1 ≤ d)
    {w : ℂ} (hw : F.eval w = 0) :
    ‖w‖ ≤ 1 + (∑ k ∈ Finset.range d, ‖F.coeff k‖) / ‖F.coeff d‖ := by
  have hF0 : F ≠ 0 := by intro h; rw [h, natDegree_zero] at hd; omega
  have hlc : ‖F.coeff d‖ > 0 := norm_pos_iff.mpr (hd ▸ Polynomial.leadingCoeff_ne_zero.mpr hF0)
  by_cases hw1 : ‖w‖ ≤ 1
  · have hnn : 0 ≤ (∑ k ∈ Finset.range d, ‖F.coeff k‖) / ‖F.coeff d‖ :=
      div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hlc.le
    linarith
  · push Not at hw1
    have hwpos : 0 < ‖w‖ := by linarith
    have heval : F.coeff d * w ^ d = -(∑ k ∈ Finset.range d, F.coeff k * w ^ k) := by
      have h1 : F.eval w = ∑ k ∈ Finset.range (d + 1), F.coeff k * w ^ k :=
        Polynomial.eval_eq_sum_range' (p := F) (n := d + 1) (by omega) w
      rw [hw, Finset.sum_range_succ] at h1
      linear_combination -h1
    have hnorm : ‖F.coeff d‖ * ‖w‖ ^ d ≤ (∑ k ∈ Finset.range d, ‖F.coeff k‖) * ‖w‖ ^ (d - 1) := by
      calc ‖F.coeff d‖ * ‖w‖ ^ d
          = ‖F.coeff d * w ^ d‖ := by rw [norm_mul, norm_pow]
        _ = ‖∑ k ∈ Finset.range d, F.coeff k * w ^ k‖ := by rw [heval, norm_neg]
        _ ≤ ∑ k ∈ Finset.range d, ‖F.coeff k * w ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range d, ‖F.coeff k‖ * ‖w‖ ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, norm_pow]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hk' : k ≤ d - 1 := by have := Finset.mem_range.mp hk; omega
            exact pow_le_pow_right₀ hw1.le hk'
        _ = (∑ k ∈ Finset.range d, ‖F.coeff k‖) * ‖w‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hpow : ‖w‖ ^ d = ‖w‖ * ‖w‖ ^ (d - 1) := by
      have hde : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hde, pow_succ, mul_comm]
    have hpos_pow : 0 < ‖w‖ ^ (d - 1) := pow_pos hwpos _
    have hmul : ‖F.coeff d‖ * ‖w‖ ≤ ∑ k ∈ Finset.range d, ‖F.coeff k‖ := by
      nlinarith
    have hdiv : ‖w‖ ≤ (∑ k ∈ Finset.range d, ‖F.coeff k‖) / ‖F.coeff d‖ := by
      rw [le_div_iff₀ hlc, mul_comm]; exact hmul
    linarith

/-- Continuity of `eval` on `ℂ[X]` parameterized by coefficients up to degree `d`. -/
lemma norm_eval_sub_le {F G : ℂ[X]} {d : ℕ} (hF : F.natDegree ≤ d) (hG : G.natDegree ≤ d)
    {w : ℂ} {R : ℝ} (hR : 1 ≤ R) (hw : ‖w‖ ≤ R) :
    ‖F.eval w - G.eval w‖ ≤ (∑ k ∈ Finset.range (d + 1), ‖F.coeff k - G.coeff k‖) * R ^ d := by
  have h1 : F.eval w = ∑ k ∈ Finset.range (d + 1), F.coeff k * w ^ k :=
    Polynomial.eval_eq_sum_range' (p := F) (n := d + 1) (Nat.lt_succ_of_le hF) w
  have h2 : G.eval w = ∑ k ∈ Finset.range (d + 1), G.coeff k * w ^ k :=
    Polynomial.eval_eq_sum_range' (p := G) (n := d + 1) (Nat.lt_succ_of_le hG) w
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.range (d + 1), (F.coeff k * w ^ k - G.coeff k * w ^ k)‖
      ≤ ∑ k ∈ Finset.range (d + 1), ‖F.coeff k * w ^ k - G.coeff k * w ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (d + 1), ‖F.coeff k - G.coeff k‖ * R ^ d := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [← sub_mul, norm_mul, norm_pow]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (pow_le_pow_left₀ (norm_nonneg w) hw k).trans (pow_le_pow_right₀ hR hkd)
    _ = (∑ k ∈ Finset.range (d + 1), ‖F.coeff k - G.coeff k‖) * R ^ d := (Finset.sum_mul _ _ _).symm

/-- Linear product of `(X - C (r i))` equals a polynomial iff its roots multiset is `ofFn r`. -/
lemma roots_eq_ofFn_of_eq_C_mul_prod {F : ℂ[X]} {d : ℕ} {c : ℂ} (hc : c ≠ 0)
    (r : Fin d → ℂ) (hF : F = C c * ∏ i : Fin d, (X - C (r i))) :
    F.roots = Multiset.ofList (List.ofFn r) := by
  have hprod0 : (∏ i : Fin d, (X - C (r i)) : ℂ[X]) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (r i)
  rw [hF, Polynomial.roots_C_mul _ hc, Polynomial.roots_prod (f := fun i => X - C (r i)) Finset.univ hprod0]
  simp only [Polynomial.roots_X_sub_C]
  have hlist : (Finset.univ : Finset (Fin d)).val.bind (fun i => ({r i} : Multiset ℂ)) =
      (Finset.univ : Finset (Fin d)).val.map r := by
    simp [Multiset.bind_singleton]
  rw [hlist]
  have huniv : (Finset.univ : Finset (Fin d)).val = Multiset.ofList (List.finRange d) := rfl
  rw [huniv, Multiset.map_coe, ← List.ofFn_eq_map]

/-- Existence of a root tuple `r : Fin d → ℂ` representing `F.roots` for `F : ℂ[X]` of degree `d`. -/
lemma exists_root_tuple {F : ℂ[X]} {d : ℕ} (hd : F.natDegree = d) :
    ∃ r : Fin d → ℂ,
      F = C F.leadingCoeff * ∏ i : Fin d, (X - C (r i)) ∧
      F.roots = Multiset.ofList (List.ofFn r) := by
  have hsp : F.Splits := IsAlgClosed.splits F
  have hcard : F.roots.card = d := hd ▸ hsp.natDegree_eq_card_roots.symm
  let l : List ℂ := F.roots.toList
  have hlen : l.length = d := by simp [l, hcard]
  let r : Fin d → ℂ := fun i => l[i.val]'(by omega)
  have hofFn : List.ofFn r = l := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp [r]
  have hms : F.roots = Multiset.ofList (List.ofFn r) := by
    rw [hofFn]; exact (Multiset.coe_toList F.roots).symm
  refine ⟨r, ?_, hms⟩
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsp.natDegree_eq_card_roots.symm
  conv_lhs => rw [← hfac]
  congr 1
  rw [hms, Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_comp']
  exact List.prod_ofFn (f := fun i => X - C (r i))

/-- Coefficientwise convergence of `C (c n) * ∏ (X - C (r n i))` when `c n → c` and `r n → r`. -/
lemma tendsto_coeff_C_mul_prod {d : ℕ} (c : ℕ → ℂ) (c₀ : ℂ) (r : ℕ → Fin d → ℂ) (r₀ : Fin d → ℂ)
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀))
    (hr : ∀ i : Fin d, Filter.Tendsto (fun n => r n i) Filter.atTop (nhds (r₀ i))) (k : ℕ) :
    Filter.Tendsto (fun n => (C (c n) * ∏ i : Fin d, (X - C (r n i))).coeff k)
      Filter.atTop (nhds ((C c₀ * ∏ i : Fin d, (X - C (r₀ i))).coeff k)) := by
  have hprod : ∀ (S : Finset (Fin d)) (m : ℕ),
      Filter.Tendsto (fun n => (∏ i ∈ S, (X - C (r n i))).coeff m)
        Filter.atTop (nhds ((∏ i ∈ S, (X - C (r₀ i))).coeff m)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro m; simp
    | @insert a S ha ih =>
      intro m
      simp only [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine tendsto_finsetSum _ fun x _ => ?_
      refine Filter.Tendsto.mul ?_ (ih x.2)
      rcases x.1 with _ | _ | j
      · simpa using (hr a).neg
      · simp
      · simp [Polynomial.coeff_X]
  simp only [Polynomial.coeff_C_mul]
  exact hc.mul (hprod Finset.univ k)

/-- Complex root continuity on disjoint open disks via Bolzano–Weierstrass and `[0,1]` connectedness.
For any `F₀ : ℂ[X]` of degree `d ≥ 1` and radius `ε > 0` separating distinct roots of `F₀`,
there exists `δ > 0` such that any `F : ℂ[X]` of degree `d` with all coefficients within `δ` of `F₀`
has all its roots inside `⋃ z ∈ F₀.roots.toFinset, ball z ε`, and inside each `ball z ε` the
multiplicity count equals `F₀.rootMultiplicity z`. -/
theorem complex_roots_continuous_disks {F₀ : ℂ[X]} {d : ℕ} (hd : F₀.natDegree = d) (hd1 : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ z₁ ∈ F₀.roots.toFinset, ∀ z₂ ∈ F₀.roots.toFinset, z₁ ≠ z₂ → 2 * ε ≤ ‖z₁ - z₂‖) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ F : ℂ[X], F.natDegree = d → (∀ k ≤ d, ‖F.coeff k - F₀.coeff k‖ < δ) →
        (∀ w ∈ F.roots, ∃ z ∈ F₀.roots.toFinset, w ∈ Metric.ball z ε) ∧
        (∀ z ∈ F₀.roots.toFinset,
          (F.roots.filter (fun w => @decide (w ∈ Metric.ball z ε) (Classical.propDecidable _))).card =
            F₀.rootMultiplicity z) := by
  classical
  have hF₀0 : F₀ ≠ 0 := by intro h; rw [h, natDegree_zero] at hd; omega
  have hlc₀ : 0 < ‖F₀.coeff d‖ := norm_pos_iff.mpr (hd ▸ Polynomial.leadingCoeff_ne_zero.mpr hF₀0)
  set δ₁ : ℝ := ‖F₀.coeff d‖ / 2 with hδ₁_def
  have hδ₁ : 0 < δ₁ := half_pos hlc₀
  set S : Finset ℂ := F₀.roots.toFinset
  set M₀ : ℝ := ∑ k ∈ Finset.range d, (‖F₀.coeff k‖ + δ₁)
  set R : ℝ := max 1 (1 + M₀ / δ₁)
  have hR1 : 1 ≤ R := le_max_left _ _
  -- Bound on roots of any polynomial `G` with `natDegree ≤ d` and coeffs within `δ₁` of `F₀`
  have hroot_le_R : ∀ G : ℂ[X], G.natDegree = d → (∀ k ≤ d, ‖G.coeff k - F₀.coeff k‖ < δ₁) →
      ∀ w : ℂ, G.eval w = 0 → ‖w‖ ≤ R := by
    intro G hGd hGδ w hw
    have h1 := cauchy_root_norm_le hGd hd1 hw
    have hlcG : δ₁ < ‖G.coeff d‖ := by
      have htri : ‖F₀.coeff d‖ - ‖G.coeff d‖ ≤ ‖G.coeff d - F₀.coeff d‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (F₀.coeff d) (G.coeff d)
      have hlt := hGδ d le_rfl
      linarith [hδ₁_def]
    have hsumG : ∑ k ∈ Finset.range d, ‖G.coeff k‖ ≤ M₀ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkd : k ≤ d := by have := Finset.mem_range.mp hk; omega
      have htri : ‖G.coeff k‖ - ‖F₀.coeff k‖ ≤ ‖G.coeff k - F₀.coeff k‖ :=
        norm_sub_norm_le (G.coeff k) (F₀.coeff k)
      linarith [hGδ k hkd]
    have hdiv : (∑ k ∈ Finset.range d, ‖G.coeff k‖) / ‖G.coeff d‖ ≤ M₀ / δ₁ := by
      have hnn : 0 ≤ ∑ k ∈ Finset.range d, ‖G.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc (∑ k ∈ Finset.range d, ‖G.coeff k‖) / ‖G.coeff d‖
          ≤ M₀ / ‖G.coeff d‖ := div_le_div_of_nonneg_right hsumG (by linarith)
        _ ≤ M₀ / δ₁ := div_le_div_of_nonneg_left (hnn.trans hsumG) hδ₁ hlcG.le
    exact le_trans (by linarith) (le_max_right _ _)
  -- Compact complement `K = closedBall 0 R \ ⋃ z ∈ S, ball z ε`
  let U : Set ℂ := ⋃ z ∈ S, Metric.ball z ε
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R \ U
  have hU_open : IsOpen U := isOpen_biUnion fun z _ => Metric.isOpen_ball
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) R).diff hU_open
  have hF₀_nz_K : ∀ w ∈ K, 0 < ‖F₀.eval w‖ := by
    intro w hw
    rw [norm_pos_iff]
    intro h0
    have hwS : w ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF₀0).mpr h0)
    exact hw.2 (Set.mem_iUnion₂.mpr ⟨w, hwS, Metric.mem_ball_self hε⟩)
  -- Positive minimum `η` of `‖F₀.eval w‖` on `K`
  have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ w ∈ K, η ≤ ‖F₀.eval w‖ := by
    by_cases hKn : K.Nonempty
    · have hcont : ContinuousOn (fun w : ℂ => ‖F₀.eval w‖) K :=
        (F₀.continuous.norm).continuousOn
      obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_compact.exists_isMinOn hKn hcont
      exact ⟨‖F₀.eval w₀‖, hF₀_nz_K w₀ hw₀K, fun w hw => hw₀min hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKn
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKn] at hw; exact hw.elim⟩
  obtain ⟨η, hη, hη_le⟩ := hη_ex
  have hdenom : 0 < ((d + 1 : ℕ) : ℝ) * R ^ d :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos d)) (pow_pos (by linarith) d)
  set δ : ℝ := min δ₁ (η / (2 * ((d + 1 : ℕ) : ℝ) * R ^ d))
  have hδ : 0 < δ := lt_min hδ₁ (div_pos hη (by linarith))
  refine ⟨δ, hδ, fun F hFd hFδ => ?_⟩
  have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le₂ : δ ≤ η / (2 * ((d + 1 : ℕ) : ℝ) * R ^ d) := min_le_right _ _
  -- Homotopy `Ft t = (1 - t) * F₀ + t * F` for `t ∈ [0, 1]`
  let Ft : ℝ → ℂ[X] := fun t => C ((1 - t : ℝ) : ℂ) * F₀ + C (t : ℂ) * F
  have hFt_coeff : ∀ t : ℝ, ∀ k : ℕ, (Ft t).coeff k - F₀.coeff k = (t : ℂ) * (F.coeff k - F₀.coeff k) := by
    intro t k
    simp only [Ft, Polynomial.coeff_add, Polynomial.coeff_C_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hFt_deg_le : ∀ t : ℝ, (Ft t).natDegree ≤ d := by
    intro t
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hd.le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hFd.le
  have hFt_near : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k ≤ d, ‖(Ft t).coeff k - F₀.coeff k‖ < δ := by
    intro t ht k hk
    rw [hFt_coeff t k, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖F.coeff k - F₀.coeff k‖ ≤ 1 * ‖F.coeff k - F₀.coeff k‖ :=
          mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖F.coeff k - F₀.coeff k‖ := one_mul _
      _ < δ := hFδ k hk
  have hFt_deg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Ft t).natDegree = d := by
    intro t ht
    apply le_antisymm (hFt_deg_le t)
    apply Polynomial.le_natDegree_of_ne_zero
    have hlt := (hFt_near t ht d le_rfl).trans_le hδ_le₁
    intro h0
    rw [h0, zero_sub, norm_neg] at hlt
    linarith [hδ₁_def]
  have hFt_no_K : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ K, (Ft t).eval w ≠ 0 := by
    intro t ht w hwK h0
    have hsub := norm_eval_sub_le (hFt_deg_le t) hd.le hR1 (by simpa [Metric.mem_closedBall] using hwK.1)
    rw [h0, zero_sub, norm_neg] at hsub
    have hsum : ∑ k ∈ Finset.range (d + 1), ‖(Ft t).coeff k - F₀.coeff k‖ < ((d + 1 : ℕ) : ℝ) * δ := by
      have hlt_sum : ∑ k ∈ Finset.range (d + 1), ‖(Ft t).coeff k - F₀.coeff k‖ <
          ∑ _k ∈ Finset.range (d + 1), δ := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero d)) ?_
        intro k hk
        exact hFt_near t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      simpa using hlt_sum
    have hmul : (∑ k ∈ Finset.range (d + 1), ‖(Ft t).coeff k - F₀.coeff k‖) * R ^ d < η := by
      have h1 : (∑ k ∈ Finset.range (d + 1), ‖(Ft t).coeff k - F₀.coeff k‖) * R ^ d <
          ((d + 1 : ℕ) : ℝ) * δ * R ^ d :=
        mul_lt_mul_of_pos_right hsum (pow_pos (by linarith) d)
      have h2 : ((d + 1 : ℕ) : ℝ) * δ * R ^ d ≤ η / 2 := by
        have h3 : 2 * ((d + 1 : ℕ) : ℝ) * R ^ d > 0 := by positivity
        have h4 : δ * (2 * ((d + 1 : ℕ) : ℝ) * R ^ d) ≤ η := (le_div_iff₀ h3).mp hδ_le₂
        linarith
      linarith
    linarith [hη_le w hwK]
  have hFt_roots_in_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ (Ft t).roots, w ∈ U := by
    intro t ht w hw
    have hFt0 : Ft t ≠ 0 := by intro h; have h1 := hFt_deg t ht; rw [h, natDegree_zero] at h1; omega
    have hev : (Ft t).eval w = 0 := (Polynomial.mem_roots hFt0).mp hw
    have hwR : ‖w‖ ≤ R := hroot_le_R (Ft t) (hFt_deg t ht)
      (fun k hk => (hFt_near t ht k hk).trans_le hδ_le₁) w hev
    by_contra hwU
    exact hFt_no_K t ht w ⟨by simpa [Metric.mem_closedBall] using hwR, hwU⟩ hev
  -- First conclusion (at `t = 1`, `Ft 1 = F`)
  have hFt1 : Ft 1 = F := by simp [Ft]
  have hFt0 : Ft 0 = F₀ := by simp [Ft]
  refine ⟨?_, ?_⟩
  · intro w hw
    have hwU := hFt_roots_in_U 1 ⟨zero_le_one, le_rfl⟩ w (hFt1.symm ▸ hw)
    rcases Set.mem_iUnion₂.mp hwU with ⟨z, hz, hb⟩
    exact ⟨z, hz, hb⟩
  -- Second conclusion: for each `z ∈ S`, `t ↦ count in ball z ε` is locally constant on `[0, 1]`
  intro z hzS
  let N : Set.Icc (0 : ℝ) 1 → ℕ := fun t =>
    ((Ft t.1).roots.filter (fun w => @decide (w ∈ Metric.ball z ε) (Classical.propDecidable _))).card
  have hN_cont : Continuous N := by
    rw [continuous_discrete_rng]
    intro m
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    change N t₀ = m at ht₀
    have hev : ∀ᶠ t in nhds t₀, N t = N t₀ := by
      by_contra hnot
      have hfreq : ∃ᶠ t in nhds t₀, N t ≠ N t₀ := Filter.not_eventually.mp hnot
      have hseq : ∃ u : ℕ → Set.Icc (0 : ℝ) 1,
          Filter.Tendsto u Filter.atTop (nhds t₀) ∧ ∀ n, N (u n) ≠ N t₀ := by
        have hex : ∀ n : ℕ, ∃ t : Set.Icc (0 : ℝ) 1,
            dist t t₀ < 1 / ((n : ℝ) + 1) ∧ N t ≠ N t₀ := by
          intro n
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hmem : ∀ᶠ t in nhds t₀, dist t t₀ < 1 / ((n : ℝ) + 1) :=
            Metric.ball_mem_nhds t₀ hpos
          obtain ⟨t, htne, htdist⟩ := (hfreq.and_eventually hmem).exists
          exact ⟨t, htdist, htne⟩
        choose u hu_dist hu_ne using hex
        refine ⟨u, Metric.tendsto_atTop.mpr fun r hr => ?_, hu_ne⟩
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
        refine ⟨M, fun n hn => ?_⟩
        have hn1 : (1 : ℝ) / ((n : ℝ) + 1) < r := by
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_lt_iff₀ hpos]
          have h1 : 1 / r < (n : ℝ) + 1 := lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ_of_le hn)
          have := (div_lt_iff₀ hr).mp h1
          linarith
        exact (hu_dist n).trans hn1
      obtain ⟨u, hu_tend, hu_ne⟩ := hseq
      have htuples : ∀ n : ℕ, ∃ r : Fin d → ℂ,
          Ft (u n).1 = C (Ft (u n).1).leadingCoeff * ∏ i : Fin d, (X - C (r i)) ∧
          (Ft (u n).1).roots = Multiset.ofList (List.ofFn r) :=
        fun n => exists_root_tuple (hFt_deg (u n).1 (u n).2)
      choose r hr_fac hr_roots using htuples
      have hr_mem : ∀ n : ℕ, r n ∈ Set.univ.pi (fun _ : Fin d => Metric.closedBall (0 : ℂ) R) := by
        intro n i _
        have hmem : r n i ∈ (Ft (u n).1).roots := by
          rw [hr_roots n]
          exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
        have hFt_nz : Ft (u n).1 ≠ 0 := by
          intro h; have h1 := hFt_deg (u n).1 (u n).2; rw [h, natDegree_zero] at h1; omega
        have hev' : (Ft (u n).1).eval (r n i) = 0 := (Polynomial.mem_roots hFt_nz).mp hmem
        simpa [Metric.mem_closedBall] using
          hroot_le_R (Ft (u n).1) (hFt_deg (u n).1 (u n).2)
            (fun k hk => (hFt_near (u n).1 (u n).2 k hk).trans_le hδ_le₁) (r n i) hev'
      have hbox_compact : IsCompact (Set.univ.pi (fun _ : Fin d => Metric.closedBall (0 : ℂ) R)) :=
        isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) R
      obtain ⟨r₀, _, φ, hφ_mono, hφ_tend⟩ := hbox_compact.tendsto_subseq hr_mem
      have huφ_tend : Filter.Tendsto (fun n => (u (φ n)).1) Filter.atTop (nhds t₀.1) :=
        (continuous_subtype_val.tendsto t₀).comp (hu_tend.comp hφ_mono.tendsto_atTop)
      have hcoeff_tend : ∀ k : ℕ,
          Filter.Tendsto (fun n => (Ft (u (φ n)).1).coeff k) Filter.atTop (nhds ((Ft t₀.1).coeff k)) := by
        intro k
        have hcont : Continuous (fun t : ℝ => (Ft t).coeff k) := by
          simp only [Ft, Polynomial.coeff_add, Polynomial.coeff_C_mul]
          exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
            ((Complex.continuous_ofReal).mul continuous_const)
        exact (hcont.tendsto t₀.1).comp huφ_tend
      have hlc_tend : Filter.Tendsto (fun n => (Ft (u (φ n)).1).leadingCoeff)
          Filter.atTop (nhds (Ft t₀.1).leadingCoeff) := by
        have h1 : ∀ n, (Ft (u (φ n)).1).leadingCoeff = (Ft (u (φ n)).1).coeff d := by
          intro n; rw [Polynomial.leadingCoeff, hFt_deg (u (φ n)).1 (u (φ n)).2]
        have h2 : (Ft t₀.1).leadingCoeff = (Ft t₀.1).coeff d := by
          rw [Polynomial.leadingCoeff, hFt_deg t₀.1 t₀.2]
        simp_rw [h1, h2]
        exact hcoeff_tend d
      have hfac_t₀ : Ft t₀.1 = C (Ft t₀.1).leadingCoeff * ∏ i : Fin d, (X - C (r₀ i)) := by
        ext k
        have ht1 := hcoeff_tend k
        have ht2 := tendsto_coeff_C_mul_prod
          (fun n => (Ft (u (φ n)).1).leadingCoeff) (Ft t₀.1).leadingCoeff
          (fun n => r (φ n)) r₀ hlc_tend
          (fun i => (continuous_apply i).tendsto r₀ |>.comp hφ_tend) k
        have heq : (fun n => (Ft (u (φ n)).1).coeff k) =
            (fun n => (C (Ft (u (φ n)).1).leadingCoeff * ∏ i : Fin d, (X - C (r (φ n) i))).coeff k) := by
          funext n; rw [← hr_fac (φ n)]
        rw [heq] at ht1
        exact tendsto_nhds_unique ht1 ht2
      have hFt₀_nz : Ft t₀.1 ≠ 0 := by
        intro h; have h1 := hFt_deg t₀.1 t₀.2; rw [h, natDegree_zero] at h1; omega
      have hroots_t₀ : (Ft t₀.1).roots = Multiset.ofList (List.ofFn r₀) :=
        roots_eq_ofFn_of_eq_C_mul_prod (Polynomial.leadingCoeff_ne_zero.mpr hFt₀_nz) r₀ hfac_t₀
      have hnot_sphere : ∀ i : Fin d, r₀ i ∈ Metric.ball z ε ∨ r₀ i ∈ (Metric.closedBall z ε)ᶜ := by
        intro i
        have hmem : r₀ i ∈ (Ft t₀.1).roots := by
          rw [hroots_t₀]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
        obtain ⟨z', hz'S, hz'ball⟩ := Set.mem_iUnion₂.mp (hFt_roots_in_U t₀.1 t₀.2 (r₀ i) hmem)
        by_cases hzz' : z' = z
        · left; rwa [← hzz']
        · right
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
          have h2ε := hsep z' hz'S z hzS hzz'
          have hd1' : dist (r₀ i) z' < ε := Metric.mem_ball.mp hz'ball
          have htri : dist z' z ≤ dist z' (r₀ i) + dist (r₀ i) z := dist_triangle _ _ _
          rw [dist_comm z' (r₀ i)] at htri
          simp only [Complex.dist_eq] at htri hd1' ⊢
          linarith
      have hev_i : ∀ i : Fin d, ∀ᶠ n in Filter.atTop,
          (r (φ n) i ∈ Metric.ball z ε ↔ r₀ i ∈ Metric.ball z ε) := by
        intro i
        have hti : Filter.Tendsto (fun n => r (φ n) i) Filter.atTop (nhds (r₀ i)) :=
          ((continuous_apply i).tendsto r₀).comp hφ_tend
        rcases hnot_sphere i with hin | hout
        · filter_upwards [hti.eventually (Metric.isOpen_ball.mem_nhds hin)] with n hn
          exact ⟨fun _ => hin, fun _ => hn⟩
        · have hopen : IsOpen (Metric.closedBall z ε)ᶜ := Metric.isClosed_closedBall.isOpen_compl
          filter_upwards [hti.eventually (hopen.mem_nhds hout)] with n hn
          have hnot_in : r (φ n) i ∉ Metric.ball z ε :=
            fun hm => hn (Metric.ball_subset_closedBall hm)
          have hnot_in₀ : r₀ i ∉ Metric.ball z ε :=
            fun hm => hout (Metric.ball_subset_closedBall hm)
          exact ⟨fun h => (hnot_in h).elim, fun h => (hnot_in₀ h).elim⟩
      have hev_all : ∀ᶠ n in Filter.atTop,
          ∀ i : Fin d, (r (φ n) i ∈ Metric.ball z ε ↔ r₀ i ∈ Metric.ball z ε) :=
        Filter.eventually_all.mpr hev_i
      obtain ⟨n, hn⟩ := hev_all.exists
      have hcount_eq : N (u (φ n)) = N t₀ := by
        dsimp only [N]
        rw [hr_roots (φ n), hroots_t₀]
        simp only [Multiset.filter_coe, Multiset.coe_card]
        have hlen_eq : ∀ {m : ℕ} (p : ℂ → Bool) (f g : Fin m → ℂ),
            (∀ i, p (f i) = p (g i)) →
            ((List.ofFn f).filter p).length = ((List.ofFn g).filter p).length := by
          intro m p
          induction m with
          | zero => intro f g _; simp
          | succ m ih =>
            intro f g hfg
            simp only [List.ofFn_succ, List.filter_cons, hfg 0]
            split_ifs
            · simp [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ)]
            · exact ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ)
        exact hlen_eq _ (r (φ n)) r₀ (fun i => by simp [hn i])
      exact hu_ne (φ n) hcount_eq
    filter_upwards [hev] with t ht
    exact ht.trans ht₀
  -- Connectedness of `[0, 1]` gives `N 1 = N 0`
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hconst : N ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = N ⟨0, ⟨le_rfl, zero_le_one⟩⟩ :=
    IsPreconnected.constant (isPreconnected_univ) (s := Set.univ)
      (f := N) (fun t _ => hN_cont.continuousWithinAt) (Set.mem_univ _) (Set.mem_univ _)
  have hN1 : N ⟨1, ⟨zero_le_one, le_rfl⟩⟩ =
      (F.roots.filter (fun w => @decide (w ∈ Metric.ball z ε) (Classical.propDecidable _))).card := by
    simp [N, hFt1]
  have hN0 : N ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = F₀.rootMultiplicity z := by
    simp only [N, hFt0, ← Polynomial.count_roots]
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    refine Multiset.filter_congr fun w hw => ?_
    simp only [decide_eq_true_eq]
    constructor
    · intro hwball
      have hwS : w ∈ S := Multiset.mem_toFinset.mpr hw
      by_contra hne
      have h2ε := hsep w hwS z hzS (Ne.symm hne)
      have hlt : ‖w - z‖ < ε := by simpa [Metric.mem_ball, Complex.dist_eq] using hwball
      linarith
    · intro heq
      subst heq
      exact Metric.mem_ball_self hε
  rw [← hN1, hconst, hN0]


/-! ### Part 2b: Real root continuity and pairwise root trichotomy on connected subsets -/

/-- A real polynomial's complex roots are closed under complex conjugation. -/
lemma eval_conj_map_ofReal (P : ℝ[X]) (w : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ w) =
      starRingEnd ℂ ((P.map (algebraMap ℝ ℂ)).eval w) := by
  have hmap : (P.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = P.map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp
  conv_lhs => rw [← hmap]
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_map]

/-- Real roots of `P : ℝ[X]` correspond bijectively to complex roots of `P.map ofReal` with `im = 0`. -/
lemma mem_roots_real_iff_map_complex {P : ℝ[X]} (hP : P ≠ 0) (x : ℝ) :
    x ∈ P.roots ↔ (x : ℂ) ∈ (P.map (algebraMap ℝ ℂ)).roots := by
  have hPc : P.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hP
  rw [Polynomial.mem_roots hP, Polynomial.mem_roots hPc, Polynomial.IsRoot, Polynomial.IsRoot]
  have hev : (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
    change (P.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ x) = algebraMap ℝ ℂ (P.eval x)
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rw [hev]
  exact Complex.ofReal_eq_zero.symm

/-- If a polynomial `F : ℂ[X]` has the same number of distinct roots as `F₀`, all its roots lie in
disjoint balls `ball z ε` (`z ∈ F₀.roots.toFinset`), and each ball contains at least one root
(counted with multiplicity `F₀.rootMultiplicity z`), then each ball contains a UNIQUE distinct root
of `F`, and its multiplicity equals `F₀.rootMultiplicity z`. -/
lemma unique_root_in_each_ball {F₀ F : ℂ[X]} {ε : ℝ} (_hε : 0 < ε)
    (hcard : F.roots.toFinset.card = F₀.roots.toFinset.card)
    (hsep : ∀ z₁ ∈ F₀.roots.toFinset, ∀ z₂ ∈ F₀.roots.toFinset, z₁ ≠ z₂ → 2 * ε ≤ ‖z₁ - z₂‖)
    (_hcover : ∀ w ∈ F.roots, ∃ z ∈ F₀.roots.toFinset, w ∈ Metric.ball z ε)
    (hmult : ∀ z ∈ F₀.roots.toFinset,
      (F.roots.filter (fun w => @decide (w ∈ Metric.ball z ε) (Classical.propDecidable _))).card =
        F₀.rootMultiplicity z) :
    ∀ z ∈ F₀.roots.toFinset, ∃! w, w ∈ F.roots.toFinset ∧ w ∈ Metric.ball z ε := by
  classical
  -- First, each `z ∈ F₀.roots.toFinset` has at least one root of `F` in `ball z ε`
  have hex : ∀ z ∈ F₀.roots.toFinset, ∃ w ∈ F.roots.toFinset, w ∈ Metric.ball z ε := by
    intro z hz
    have hpos : 0 < F₀.rootMultiplicity z := by
      rw [← Polynomial.count_roots]
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)
    have hne : (F.roots.filter (fun w => @decide (w ∈ Metric.ball z ε) (Classical.propDecidable _))).card ≠ 0 := by
      rw [hmult z hz]; omega
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hne)
    rw [Multiset.mem_filter] at hw
    exact ⟨w, Multiset.mem_toFinset.mpr hw.1, of_decide_eq_true hw.2⟩
  -- For each `z ∈ S₀`, let `B z = F.roots.toFinset.filter (· ∈ ball z ε)`.
  -- The sets `B z` are pairwise disjoint, nonempty, and subsets of `F.roots.toFinset`.
  let B : ℂ → Finset ℂ := fun z => F.roots.toFinset.filter (fun w => w ∈ Metric.ball z ε)
  have hB_pos : ∀ z ∈ F₀.roots.toFinset, 1 ≤ (B z).card := by
    intro z hz
    obtain ⟨w, hw, hwb⟩ := hex z hz
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwb⟩⟩
  have hB_disj : Set.PairwiseDisjoint (F₀.roots.toFinset : Set ℂ) B := by
    intro z₁ hz₁ z₂ hz₂ hne
    change Disjoint (B z₁) (B z₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hb₁ : ‖w - z₁‖ < ε := by simpa [Metric.mem_ball, Complex.dist_eq] using (Finset.mem_filter.mp hw₁).2
    have hb₂ : ‖w - z₂‖ < ε := by simpa [Metric.mem_ball, Complex.dist_eq] using (Finset.mem_filter.mp hw₂).2
    have h2ε := hsep z₁ hz₁ z₂ hz₂ hne
    have htri : ‖z₁ - z₂‖ ≤ ‖w - z₁‖ + ‖w - z₂‖ := by
      calc ‖z₁ - z₂‖ = ‖(w - z₂) - (w - z₁)‖ := by congr 1; ring
        _ ≤ ‖w - z₂‖ + ‖w - z₁‖ := norm_sub_le _ _
        _ = ‖w - z₁‖ + ‖w - z₂‖ := add_comm _ _
    linarith
  have hB_sub : F₀.roots.toFinset.biUnion B ⊆ F.roots.toFinset := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨z, _, hwB⟩
    exact (Finset.mem_filter.mp hwB).1
  have hsum_le : ∑ z ∈ F₀.roots.toFinset, (B z).card ≤ F.roots.toFinset.card := by
    rw [← Finset.card_biUnion hB_disj]
    exact Finset.card_le_card hB_sub
  have hsum_eq : ∑ z ∈ F₀.roots.toFinset, (B z).card = ∑ _z ∈ F₀.roots.toFinset, 1 := by
    apply le_antisymm
    · simpa [hcard] using hsum_le
    · exact Finset.sum_le_sum hB_pos
  have hB_one : ∀ z ∈ F₀.roots.toFinset, (B z).card = 1 := by
    intro z hz
    by_contra hne
    have hge2 : 2 ≤ (B z).card := by have := hB_pos z hz; omega
    have hlt : ∑ u ∈ F₀.roots.toFinset, 1 < ∑ u ∈ F₀.roots.toFinset, (B u).card :=
      Finset.sum_lt_sum hB_pos ⟨z, hz, by omega⟩
    omega
  intro z hz
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (hB_one z hz)
  refine ⟨w, ?_, ?_⟩
  · have hmem : w ∈ B z := by rw [hw_eq]; exact Finset.mem_singleton_self w
    exact ⟨(Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩
  · intro w' ⟨hw'r, hw'b⟩
    have hmem : w' ∈ B z := Finset.mem_filter.mpr ⟨hw'r, hw'b⟩
    rw [hw_eq, Finset.mem_singleton] at hmem
    exact hmem

/-- If `w` is the unique root of `F` in `ball z ε`, then `F.rootMultiplicity w = F₀.rootMultiplicity z`. -/
lemma rootMultiplicity_eq_of_unique_in_ball {F₀ F : ℂ[X]} {ε : ℝ} {z w : ℂ}
    (_hw_mem : w ∈ F.roots.toFinset) (hw_ball : w ∈ Metric.ball z ε)
    (huniq : ∀ w', w' ∈ F.roots.toFinset → w' ∈ Metric.ball z ε → w' = w)
    (hmult : (F.roots.filter (fun u => @decide (u ∈ Metric.ball z ε) (Classical.propDecidable _))).card =
      F₀.rootMultiplicity z) :
    F.rootMultiplicity w = F₀.rootMultiplicity z := by
  classical
  rw [← Polynomial.count_roots, Multiset.count_eq_card_filter_eq, ← hmult]
  congr 1
  refine Multiset.filter_congr fun u hu => ?_
  simp only [decide_eq_true_eq]
  constructor
  · intro heq; subst heq; exact hw_ball
  · intro hub; exact (huniq u (Multiset.mem_toFinset.mpr hu) hub).symm

/-- Existence of a positive radius `ε` separating all distinct complex roots of a finite set `S`
and separating all non-real roots from `ℝ` (`z.im ≠ 0 → ε ≤ |z.im|`). -/
lemma exists_separating_radius (S : Finset ℂ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → 2 * ε ≤ ‖z₁ - z₂‖) ∧
      (∀ z ∈ S, z.im ≠ 0 → ε ≤ |z.im|) := by
  classical
  let D₁ : Finset ℝ := (S.offDiag).image (fun p => ‖p.1 - p.2‖ / 2)
  let D₂ : Finset ℝ := (S.filter (fun z => z.im ≠ 0)).image (fun z => |z.im|)
  let D : Finset ℝ := insert ε₀ (D₁ ∪ D₂)
  have hDne : D.Nonempty := Finset.insert_nonempty _ _
  have hDpos : ∀ r ∈ D, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hε₀
    · rcases Finset.mem_union.mp hr' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
        have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
        exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      · rcases Finset.mem_image.mp h2 with ⟨z, hz, rfl⟩
        exact abs_pos.mpr (Finset.mem_filter.mp hz).2
  set ε := D.min' hDne
  refine ⟨ε, hDpos ε (Finset.min'_mem D hDne),
    Finset.min'_le D ε₀ (Finset.mem_insert_self _ _), ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hne
    have hmem : ‖z₁ - z₂‖ / 2 ∈ D := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(z₁, z₂), Finset.mem_offDiag.mpr ⟨hz₁, hz₂, hne⟩, rfl⟩))
    have hle := Finset.min'_le D _ hmem
    linarith
  · intro z hz him
    have hmem : |z.im| ∈ D := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, him⟩, rfl⟩))
    exact Finset.min'_le D _ hmem

/-- Sorted `j`-th real root of a polynomial `P : ℝ[X]` (assuming `P.roots.toFinset.card = r`). -/
noncomputable def kthRealRoot (P : ℝ[X]) (r : ℕ) (j : Fin r) : ℝ :=
  if h : P.roots.toFinset.card = r then
    (P.roots.toFinset.orderEmbOfFin h) j
  else 0

lemma kthRealRoot_mem {P : ℝ[X]} {r : ℕ} (h : P.roots.toFinset.card = r) (j : Fin r) :
    kthRealRoot P r j ∈ P.roots.toFinset := by
  simp only [kthRealRoot, dif_pos h]
  exact Finset.orderEmbOfFin_mem _ h j

lemma kthRealRoot_strictMono {P : ℝ[X]} {r : ℕ} (h : P.roots.toFinset.card = r) :
    StrictMono (kthRealRoot P r) := by
  intro i j hij
  simp only [kthRealRoot, dif_pos h]
  exact (P.roots.toFinset.orderEmbOfFin h).strictMono hij

lemma mem_roots_toFinset_iff_exists_kthRealRoot {P : ℝ[X]} {r : ℕ} (h : P.roots.toFinset.card = r)
    (x : ℝ) :
    x ∈ P.roots.toFinset ↔ ∃ j : Fin r, x = kthRealRoot P r j := by
  constructor
  · intro hx
    have hmem : x ∈ Set.range (P.roots.toFinset.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hmem with ⟨j, rfl⟩
    exact ⟨j, by simp [kthRealRoot, dif_pos h]⟩
  · rintro ⟨j, rfl⟩
    exact kthRealRoot_mem h j

/-- If two Finsets `A, B : Finset ℝ` of cardinality `r` satisfy that every `i`-th element of `A`
has a unique element of `B` within `< ε` (where `2ε` separates elements of `A`) and every element
of `B` lies within `< ε` of some element of `A`, then `|B_j - A_j| < ε` for every `j : Fin r`. -/
lemma orderEmbOfFin_dist_lt {A B : Finset ℝ} {r : ℕ} (hA : A.card = r) (hB : B.card = r)
    {ε : ℝ} (hsep : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → 2 * ε ≤ |a₁ - a₂|)
    (hmatch : ∀ a ∈ A, ∃ b ∈ B, |b - a| < ε) :
    ∀ j : Fin r, |(B.orderEmbOfFin hB) j - (A.orderEmbOfFin hA) j| < ε := by
  let eA := A.orderEmbOfFin hA
  let eB := B.orderEmbOfFin hB
  -- Choose `g : Fin r → ℝ` with `g j ∈ B` and `|g j - eA j| < ε`
  have hch : ∀ j : Fin r, ∃ b ∈ B, |b - eA j| < ε :=
    fun j => hmatch (eA j) (Finset.orderEmbOfFin_mem A hA j)
  choose g hgB hg_lt using hch
  -- `g` is strictly monotone, hence equals `eB`!
  have hg_mono : StrictMono g := by
    intro i j hij
    have hlt : eA i < eA j := eA.strictMono hij
    have hne : eA i ≠ eA j := ne_of_lt hlt
    have h2ε : 2 * ε ≤ |eA i - eA j| := hsep _ (Finset.orderEmbOfFin_mem A hA i)
      _ (Finset.orderEmbOfFin_mem A hA j) hne
    have habs : |eA i - eA j| = eA j - eA i := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    have h1 := (abs_lt.mp (hg_lt i)).2
    have h2 := (abs_lt.mp (hg_lt j)).1
    linarith
  have hg_img : (Finset.univ : Finset (Fin r)).image g = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hgB j
    · rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_fin, hB]
  have hg_eq : g = fun j => eB j := by
    funext j
    have huniq := Finset.orderEmbOfFin_unique hB (fun i => hgB i) hg_mono
    exact congrFun huniq j
  intro j
  rw [← congrFun hg_eq j]
  exact hg_lt j

/-- Real polynomial delineability on a connected subset `C`:
if `P : Y → ℝ[X]` has continuous coefficients, constant degree `d ≥ 1` on `C`, and constant
number of distinct complex roots on `C`, then:
1. The number of distinct real roots `r` is constant on `C`;
2. Each sorted real root function `y ↦ kthRealRoot (P y) r j` is continuous on `C`. -/
theorem real_poly_delineable_single {Y : Type*} [TopologicalSpace Y] {C : Set Y}
    (hC : IsConnected C) {P : Y → ℝ[X]} {d : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ y ∈ C, (P y).natDegree = d)
    (hcont : ∀ k ≤ d, ContinuousOn (fun y => (P y).coeff k) C)
    (hdist : ∀ y₁ ∈ C, ∀ y₂ ∈ C,
      ((P y₁).map (algebraMap ℝ ℂ)).roots.toFinset.card =
      ((P y₂).map (algebraMap ℝ ℂ)).roots.toFinset.card) :
    ∃ r : ℕ,
      (∀ y ∈ C, (P y).roots.toFinset.card = r) ∧
      (∀ j : Fin r, ContinuousOn (fun y => kthRealRoot (P y) r j) C) := by
  classical
  let Pc : Y → ℂ[X] := fun y => (P y).map (algebraMap ℝ ℂ)
  have hPc_deg : ∀ y ∈ C, (Pc y).natDegree = d := by
    intro y hy
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg y hy]
  have hP_ne : ∀ y ∈ C, P y ≠ 0 := by
    intro y hy h0; have := hdeg y hy; rw [h0, natDegree_zero] at this; omega
  -- Key local lemma: around any `y₀ ∈ C` and any `ε₀ > 0`, for `y ∈ C` near `y₀`,
  -- `(P y).roots.toFinset.card = (P y₀).roots.toFinset.card` AND each real root of `P y₀`
  -- has a unique real root of `P y` within `< ε` (`ε ≤ ε₀`).
  have hlocal : ∀ y₀ ∈ C, ∀ ε₀ > 0, ∃ ε > 0, ε ≤ ε₀ ∧
      (∀ a₁ ∈ (P y₀).roots.toFinset, ∀ a₂ ∈ (P y₀).roots.toFinset, a₁ ≠ a₂ → 2 * ε ≤ |a₁ - a₂|) ∧
      ∃ U ∈ nhdsWithin y₀ C, ∀ y ∈ U,
        (P y).roots.toFinset.card = (P y₀).roots.toFinset.card ∧
        (∀ a ∈ (P y₀).roots.toFinset, ∃ b ∈ (P y).roots.toFinset, |b - a| < ε) := by
    intro y₀ hy₀ ε₀ hε₀
    obtain ⟨ε, hε, hε_le, hsep, him_sep⟩ :=
      exists_separating_radius (Pc y₀).roots.toFinset ε₀ hε₀
    obtain ⟨δ, hδ, hdisks⟩ := complex_roots_continuous_disks (hPc_deg y₀ hy₀) hd1 hε hsep
    -- Build neighborhood `U ∈ nhdsWithin y₀ C` where `∀ k ≤ d, |(P y).coeff k - (P y₀).coeff k| < δ`
    have hU_k : ∀ k : Fin (d + 1),
        {y ∈ C | |(P y).coeff k.val - (P y₀).coeff k.val| < δ} ∈ nhdsWithin y₀ C := by
      intro k
      have hck := (hcont k.val (Nat.lt_succ_iff.mp k.isLt)) y₀ hy₀
      have hopen : Metric.ball ((P y₀).coeff k.val) δ ∈ nhds ((P y₀).coeff k.val) :=
        Metric.ball_mem_nhds _ hδ
      have hpre := hck hopen
      filter_upwards [hpre, self_mem_nhdsWithin] with y hy hyC
      exact ⟨hyC, by simpa [Metric.mem_ball, Real.dist_eq] using hy⟩
    let U : Set Y := ⋂ k : Fin (d + 1), {y ∈ C | |(P y).coeff k.val - (P y₀).coeff k.val| < δ}
    have hU_mem : U ∈ nhdsWithin y₀ C := Filter.iInter_mem.mpr hU_k
    refine ⟨ε, hε, hε_le, ?_, U, hU_mem, ?_⟩
    · intro a₁ ha₁ a₂ ha₂ hne
      have ha₁c : (a₁ : ℂ) ∈ (Pc y₀).roots.toFinset :=
        Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex (hP_ne y₀ hy₀) a₁).mp
          (Multiset.mem_toFinset.mp ha₁))
      have ha₂c : (a₂ : ℂ) ∈ (Pc y₀).roots.toFinset :=
        Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex (hP_ne y₀ hy₀) a₂).mp
          (Multiset.mem_toFinset.mp ha₂))
      have h2ε := hsep (a₁ : ℂ) ha₁c (a₂ : ℂ) ha₂c (by exact_mod_cast hne)
      simpa [← Complex.ofReal_sub, Complex.norm_real] using h2ε
    · intro y hyU
      have hyC : y ∈ C := (Set.mem_iInter.mp hyU ⟨0, Nat.succ_pos d⟩).1
      have hnear : ∀ k ≤ d, ‖(Pc y).coeff k - (Pc y₀).coeff k‖ < δ := by
        intro k hk
        have hk' := (Set.mem_iInter.mp hyU ⟨k, Nat.lt_succ_of_le hk⟩).2
        have hsub : (Pc y).coeff k - (Pc y₀).coeff k = (((P y).coeff k - (P y₀).coeff k : ℝ) : ℂ) := by
          simp [Pc, Polynomial.coeff_map]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        exact hk'
      obtain ⟨hcover, hmult⟩ := hdisks (Pc y) (hPc_deg y hyC) hnear
      have huniq := unique_root_in_each_ball hε (hdist y hyC y₀ hy₀) hsep hcover hmult
      -- Every real root of `P y₀` lifts to a unique real root of `P y` in `ball a ε`
      have hreal_lift : ∀ a ∈ (P y₀).roots.toFinset,
          ∃! b, b ∈ (P y).roots.toFinset ∧ |b - a| < ε := by
        intro a ha
        have hac : (a : ℂ) ∈ (Pc y₀).roots.toFinset :=
          Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex (hP_ne y₀ hy₀) a).mp
            (Multiset.mem_toFinset.mp ha))
        obtain ⟨w, ⟨hw_r, hw_b⟩, hw_u⟩ := huniq (a : ℂ) hac
        have hw_conj_r : starRingEnd ℂ w ∈ (Pc y).roots.toFinset := by
          have hPcy0 : Pc y ≠ 0 :=
            (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr (hP_ne y hyC)
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPcy0, Polynomial.IsRoot]
          rw [eval_conj_map_ofReal, (Polynomial.mem_roots hPcy0).mp (Multiset.mem_toFinset.mp hw_r),
            map_zero]
        have hw_conj_b : starRingEnd ℂ w ∈ Metric.ball (a : ℂ) ε := by
          simp only [Metric.mem_ball, Complex.dist_eq] at hw_b ⊢
          have hconj : starRingEnd ℂ w - (a : ℂ) = starRingEnd ℂ (w - (a : ℂ)) := by
            simp [map_sub]
          rw [hconj, Complex.norm_conj]
          exact hw_b
        have hstar : starRingEnd ℂ w = w := hw_u (starRingEnd ℂ w) ⟨hw_conj_r, hw_conj_b⟩
        have him0 : w.im = 0 := by
          have := congrArg Complex.im hstar
          simp at this
          linarith
        have hweq : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl (by simp [him0])
        refine ⟨w.re, ⟨?_, ?_⟩, ?_⟩
        · exact Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex (hP_ne y hyC) w.re).mpr
            (by rw [hweq]; exact Multiset.mem_toFinset.mp hw_r))
        · simp only [Metric.mem_ball, Complex.dist_eq] at hw_b
          rw [← hweq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hw_b
          exact hw_b
        · intro b ⟨hb_r, hb_lt⟩
          have hbc : (b : ℂ) ∈ (Pc y).roots.toFinset :=
            Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex (hP_ne y hyC) b).mp
              (Multiset.mem_toFinset.mp hb_r))
          have hbb : (b : ℂ) ∈ Metric.ball (a : ℂ) ε := by
            simpa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs] using hb_lt
          have hbw : (b : ℂ) = w := hw_u (b : ℂ) ⟨hbc, hbb⟩
          exact congrArg Complex.re hbw
      -- Conversely, every real root `b` of `P y` lies within `< ε` of some real root `a` of `P y₀`
      have hreal_back : ∀ b ∈ (P y).roots.toFinset,
          ∃ a ∈ (P y₀).roots.toFinset, |b - a| < ε := by
        intro b hb
        have hbc : (b : ℂ) ∈ (Pc y).roots :=
          (mem_roots_real_iff_map_complex (hP_ne y hyC) b).mp (Multiset.mem_toFinset.mp hb)
        obtain ⟨z, hzS, hzb⟩ := hcover (b : ℂ) hbc
        have hzim : z.im = 0 := by
          by_contra him
          have hle := him_sep z hzS him
          have hlt : ‖(b : ℂ) - z‖ < ε := by simpa [Metric.mem_ball, Complex.dist_eq] using hzb
          have him_le : |z.im| ≤ ‖(b : ℂ) - z‖ := by
            have := Complex.abs_im_le_norm ((b : ℂ) - z)
            simpa using this
          linarith
        have hzeq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hzim])
        refine ⟨z.re, ?_, ?_⟩
        · exact Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex (hP_ne y₀ hy₀) z.re).mpr
            (by rw [hzeq]; exact Multiset.mem_toFinset.mp hzS))
        · simp only [Metric.mem_ball, Complex.dist_eq] at hzb
          rw [← hzeq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hzb
          exact hzb
      -- Count equality via injection `(P y₀).roots.toFinset ↔ (P y).roots.toFinset`
      have hcard_eq : (P y).roots.toFinset.card = (P y₀).roots.toFinset.card := by
        apply le_antisymm
        · choose f hfA hf_lt using fun (b : (P y).roots.toFinset) => hreal_back b.1 b.2
          have hf_inj : Function.Injective f := by
            intro b₁ b₂ hfeq
            obtain ⟨b', _, hb'_u⟩ := hreal_lift (f b₁) (hfA b₁)
            have h1 : b₁.1 = b' := hb'_u b₁.1 ⟨b₁.2, hf_lt b₁⟩
            have h2 : b₂.1 = b' := hb'_u b₂.1 ⟨b₂.2, hfeq ▸ hf_lt b₂⟩
            exact Subtype.ext (h1.trans h2.symm)
          have hsub : (Finset.univ.image f) ⊆ (P y₀).roots.toFinset := by
            intro a ha
            rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
            exact hfA b
          have := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe] at this
          exact this
        · choose g hg_spec using fun (a : (P y₀).roots.toFinset) =>
            (hreal_lift a.1 a.2).exists
          have hg_inj : Function.Injective g := by
            intro a₁ a₂ hgeq
            by_contra hne
            have hne' : a₁.1 ≠ a₂.1 := fun h => hne (Subtype.ext h)
            have ha₁c : (a₁.1 : ℂ) ∈ (Pc y₀).roots.toFinset :=
              Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex (hP_ne y₀ hy₀) a₁.1).mp
                (Multiset.mem_toFinset.mp a₁.2))
            have ha₂c : (a₂.1 : ℂ) ∈ (Pc y₀).roots.toFinset :=
              Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex (hP_ne y₀ hy₀) a₂.1).mp
                (Multiset.mem_toFinset.mp a₂.2))
            have h2ε := hsep (a₁.1 : ℂ) ha₁c (a₂.1 : ℂ) ha₂c (by exact_mod_cast hne')
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2ε
            have h1 : |g a₁ - a₁.1| < ε := (hg_spec a₁).2
            have h2 : |g a₁ - a₂.1| < ε := hgeq ▸ (hg_spec a₂).2
            have htri : |a₁.1 - a₂.1| ≤ |g a₁ - a₁.1| + |g a₁ - a₂.1| := by
              calc |a₁.1 - a₂.1| = |(g a₁ - a₂.1) - (g a₁ - a₁.1)| := by congr 1; ring
                _ ≤ |g a₁ - a₂.1| + |g a₁ - a₁.1| := abs_sub _ _
                _ = |g a₁ - a₁.1| + |g a₁ - a₂.1| := add_comm _ _
            linarith
          have hsub : (Finset.univ.image g) ⊆ (P y).roots.toFinset := by
            intro b hb
            rcases Finset.mem_image.mp hb with ⟨a, _, rfl⟩
            exact (hg_spec a).1
          have := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe] at this
          exact this
      exact ⟨hcard_eq, fun a ha => by obtain ⟨b, ⟨hb, hlt⟩, _⟩ := hreal_lift a ha; exact ⟨b, hb, hlt⟩⟩
  -- Since `C` is connected and `y ↦ (P y).roots.toFinset.card` is locally constant on `C`, it is constant!
  obtain ⟨y_base, hy_base⟩ := hC.nonempty
  set r := (P y_base).roots.toFinset.card
  have hrcard : ∀ y ∈ C, (P y).roots.toFinset.card = r := by
    let f : C → ℕ := fun y => (P y.1).roots.toFinset.card
    have hf_cont : Continuous f := by
      rw [continuous_discrete_rng]
      intro m
      rw [isOpen_iff_mem_nhds]
      intro y₀ hy₀
      obtain ⟨_, _, _, _, U, hU, hU_spec⟩ := hlocal y₀.1 y₀.2 1 zero_lt_one
      obtain ⟨t, ht_open, hy₀t, htU⟩ := mem_nhdsWithin.mp hU
      have hmem : Subtype.val ⁻¹' U ∈ nhds y₀ :=
        Filter.mem_of_superset ((ht_open.preimage continuous_subtype_val).mem_nhds hy₀t)
          (fun y hy => htU ⟨hy, y.2⟩)
      filter_upwards [hmem] with y hy
      exact (hU_spec y.1 hy).1.trans hy₀
    have : ConnectedSpace C := Subtype.connectedSpace hC
    intro y hy
    exact IsPreconnected.constant isPreconnected_univ (s := Set.univ) (f := f)
      (fun t _ => hf_cont.continuousWithinAt) (Set.mem_univ ⟨y, hy⟩) (Set.mem_univ ⟨y_base, hy_base⟩)
  refine ⟨r, hrcard, fun j => ?_⟩
  intro y₀ hy₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε₀ hε₀
  obtain ⟨ε, hε, hε_le, hsep, U, hU, hU_spec⟩ := hlocal y₀ hy₀ ε₀ hε₀
  filter_upwards [hU, self_mem_nhdsWithin] with y hy hyC
  have hdist_lt := orderEmbOfFin_dist_lt (hrcard y₀ hy₀) (hrcard y hyC) hsep (hU_spec y hy).2 j
  simp only [kthRealRoot, dif_pos (hrcard y hyC), dif_pos (hrcard y₀ hy₀), Real.dist_eq]
  exact hdist_lt.trans_le hε_le

/-- Pairwise root trichotomy on connected `C`: two continuous real root curves of `P, Q`
(with constant distinct complex root counts and constant `natDegree (gcd P_ℂ Q_ℂ)` on `C`)
are either identically equal on `C` or strictly ordered (`<` everywhere or `>` everywhere). -/
theorem common_real_roots_trichotomy {Y : Type*} [TopologicalSpace Y] {C : Set Y}
    (hC : IsConnected C) {P Q : Y → ℝ[X]} {dP dQ rP rQ : ℕ}
    (hdP1 : 1 ≤ dP) (hdQ1 : 1 ≤ dQ)
    (hdegP : ∀ y ∈ C, (P y).natDegree = dP) (hdegQ : ∀ y ∈ C, (Q y).natDegree = dQ)
    (hcontP : ∀ k ≤ dP, ContinuousOn (fun y => (P y).coeff k) C)
    (hcontQ : ∀ k ≤ dQ, ContinuousOn (fun y => (Q y).coeff k) C)
    (hdistP : ∀ y₁ ∈ C, ∀ y₂ ∈ C,
      ((P y₁).map (algebraMap ℝ ℂ)).roots.toFinset.card =
      ((P y₂).map (algebraMap ℝ ℂ)).roots.toFinset.card)
    (hdistQ : ∀ y₁ ∈ C, ∀ y₂ ∈ C,
      ((Q y₁).map (algebraMap ℝ ℂ)).roots.toFinset.card =
      ((Q y₂).map (algebraMap ℝ ℂ)).roots.toFinset.card)
    (hgcd : ∀ y₁ ∈ C, ∀ y₂ ∈ C,
      (EuclideanDomain.gcd ((P y₁).map (algebraMap ℝ ℂ)) ((Q y₁).map (algebraMap ℝ ℂ))).natDegree =
      (EuclideanDomain.gcd ((P y₂).map (algebraMap ℝ ℂ)) ((Q y₂).map (algebraMap ℝ ℂ))).natDegree)
    (hrP : ∀ y ∈ C, (P y).roots.toFinset.card = rP)
    (hrQ : ∀ y ∈ C, (Q y).roots.toFinset.card = rQ)
    (hξP : ∀ j : Fin rP, ContinuousOn (fun y => kthRealRoot (P y) rP j) C)
    (hξQ : ∀ j : Fin rQ, ContinuousOn (fun y => kthRealRoot (Q y) rQ j) C)
    (jP : Fin rP) (jQ : Fin rQ) :
    (∀ y ∈ C, kthRealRoot (P y) rP jP = kthRealRoot (Q y) rQ jQ) ∨
    (∀ y ∈ C, kthRealRoot (P y) rP jP < kthRealRoot (Q y) rQ jQ) ∨
    (∀ y ∈ C, kthRealRoot (Q y) rQ jQ < kthRealRoot (P y) rP jP) := by
  classical
  let Pc : Y → ℂ[X] := fun y => (P y).map (algebraMap ℝ ℂ)
  let Qc : Y → ℂ[X] := fun y => (Q y).map (algebraMap ℝ ℂ)
  have hPc_deg : ∀ y ∈ C, (Pc y).natDegree = dP := fun y hy => by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hdegP y hy]
  have hQc_deg : ∀ y ∈ C, (Qc y).natDegree = dQ := fun y hy => by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hdegQ y hy]
  have hPc_ne : ∀ y ∈ C, Pc y ≠ 0 := fun y hy h => by
    have := hPc_deg y hy; rw [h, natDegree_zero] at this; omega
  have hQc_ne : ∀ y ∈ C, Qc y ≠ 0 := fun y hy h => by
    have := hQc_deg y hy; rw [h, natDegree_zero] at this; omega
  -- Show `E = {y : C | ξP jP y = ξQ jQ y}` is clopen in `C`!
  let ξ₁ : C → ℝ := fun y => kthRealRoot (P y.1) rP jP
  let ξ₂ : C → ℝ := fun y => kthRealRoot (Q y.1) rQ jQ
  have hξ₁_cont : Continuous ξ₁ := continuousOn_iff_continuous_domRestrict.mp (hξP jP)
  have hξ₂_cont : Continuous ξ₂ := continuousOn_iff_continuous_domRestrict.mp (hξQ jQ)
  let E : Set C := {y : C | ξ₁ y = ξ₂ y}
  have hE_closed : IsClosed E := isClosed_eq hξ₁_cont hξ₂_cont
  have hE_open : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro y₀ hy₀
    change ξ₁ y₀ = ξ₂ y₀ at hy₀
    set S₀ : Finset ℂ := (Pc y₀.1).roots.toFinset ∪ (Qc y₀.1).roots.toFinset
    obtain ⟨ε, hε, _, hsepS₀, _⟩ := exists_separating_radius S₀ 1 zero_lt_one
    have hsepP : ∀ z₁ ∈ (Pc y₀.1).roots.toFinset, ∀ z₂ ∈ (Pc y₀.1).roots.toFinset,
        z₁ ≠ z₂ → 2 * ε ≤ ‖z₁ - z₂‖ :=
      fun z₁ h1 z₂ h2 hne => hsepS₀ z₁ (Finset.mem_union_left _ h1) z₂ (Finset.mem_union_left _ h2) hne
    have hsepQ : ∀ z₁ ∈ (Qc y₀.1).roots.toFinset, ∀ z₂ ∈ (Qc y₀.1).roots.toFinset,
        z₁ ≠ z₂ → 2 * ε ≤ ‖z₁ - z₂‖ :=
      fun z₁ h1 z₂ h2 hne => hsepS₀ z₁ (Finset.mem_union_right _ h1) z₂ (Finset.mem_union_right _ h2) hne
    obtain ⟨δP, hδP, hdisksP⟩ := complex_roots_continuous_disks (hPc_deg y₀.1 y₀.2) hdP1 hε hsepP
    obtain ⟨δQ, hδQ, hdisksQ⟩ := complex_roots_continuous_disks (hQc_deg y₀.1 y₀.2) hdQ1 hε hsepQ
    -- Neighborhood in `C` where `P`, `Q` coefficients are within `δP, δQ` and `|ξ₁ y - ξ₁ y₀| < ε`, `|ξ₂ y - ξ₂ y₀| < ε`
    have hU_P : ∀ k : Fin (dP + 1),
        {y : C | |(P y.1).coeff k.val - (P y₀.1).coeff k.val| < δP} ∈ nhds y₀ := by
      intro k
      have hck : Continuous (fun y : C => (P y.1).coeff k.val) :=
        continuousOn_iff_continuous_domRestrict.mp (hcontP k.val (Nat.lt_succ_iff.mp k.isLt))
      exact hck.continuousAt (Metric.ball_mem_nhds _ hδP)
    have hU_Q : ∀ k : Fin (dQ + 1),
        {y : C | |(Q y.1).coeff k.val - (Q y₀.1).coeff k.val| < δQ} ∈ nhds y₀ := by
      intro k
      have hck : Continuous (fun y : C => (Q y.1).coeff k.val) :=
        continuousOn_iff_continuous_domRestrict.mp (hcontQ k.val (Nat.lt_succ_iff.mp k.isLt))
      exact hck.continuousAt (Metric.ball_mem_nhds _ hδQ)
    have hU_ξ₁ : {y : C | |ξ₁ y - ξ₁ y₀| < ε} ∈ nhds y₀ :=
      hξ₁_cont.continuousAt (Metric.ball_mem_nhds _ hε)
    have hU_ξ₂ : {y : C | |ξ₂ y - ξ₂ y₀| < ε} ∈ nhds y₀ :=
      hξ₂_cont.continuousAt (Metric.ball_mem_nhds _ hε)
    filter_upwards [Filter.iInter_mem.mpr hU_P, Filter.iInter_mem.mpr hU_Q, hU_ξ₁, hU_ξ₂] with
      y hyP hyQ hyξ₁ hyξ₂
    -- Apply disk continuity to `Pc y` and `Qc y`
    have hnearP : ∀ k ≤ dP, ‖(Pc y.1).coeff k - (Pc y₀.1).coeff k‖ < δP := by
      intro k hk
      have h1 := Set.mem_iInter.mp hyP ⟨k, Nat.lt_succ_of_le hk⟩
      have hsub : (Pc y.1).coeff k - (Pc y₀.1).coeff k =
          (((P y.1).coeff k - (P y₀.1).coeff k : ℝ) : ℂ) := by
        simp [Pc, Polynomial.coeff_map]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      exact h1
    have hnearQ : ∀ k ≤ dQ, ‖(Qc y.1).coeff k - (Qc y₀.1).coeff k‖ < δQ := by
      intro k hk
      have h1 := Set.mem_iInter.mp hyQ ⟨k, Nat.lt_succ_of_le hk⟩
      have hsub : (Qc y.1).coeff k - (Qc y₀.1).coeff k =
          (((Q y.1).coeff k - (Q y₀.1).coeff k : ℝ) : ℂ) := by
        simp [Qc, Polynomial.coeff_map]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      exact h1
    obtain ⟨hcovP, hmulP⟩ := hdisksP (Pc y.1) (hPc_deg y.1 y.2) hnearP
    obtain ⟨hcovQ, hmulQ⟩ := hdisksQ (Qc y.1) (hQc_deg y.1 y.2) hnearQ
    have huniqP := unique_root_in_each_ball hε (hdistP y.1 y.2 y₀.1 y₀.2) hsepP hcovP hmulP
    have huniqQ := unique_root_in_each_ball hε (hdistQ y.1 y.2 y₀.1 y₀.2) hsepQ hcovQ hmulQ
    -- For every `w ∈ (Pc y.1).roots.toFinset`, it lies in a unique `ball z ε` (`z ∈ S₀`),
    -- and its multiplicity in `Pc y` equals `Pc y₀`'s multiplicity at `z`,
    -- and if `w` is ALSO a root of `Qc y`, then `w` lies in `ball z ε` so `z ∈ (Qc y₀).roots.toFinset`
    -- and `Qc y`'s multiplicity at `w` equals `Qc y₀`'s multiplicity at `z`!
    -- Therefore, the sum of `min (mult_P w) (mult_Q w)` over `w ∈ (Pc y).roots.toFinset` is bounded
    -- term-by-term by `∑ z ∈ (Pc y₀).roots.toFinset, min (mult_{P₀} z) (mult_{Q₀} z)` with EQUALITY
    -- only if for every common root `z` of `P₀` and `Q₀`, the unique root of `Pc y` in `ball z ε`
    -- EQUALS the unique root of `Qc y` in `ball z ε`!
    have hP_to_z : ∀ w ∈ (Pc y.1).roots.toFinset, ∃ z ∈ (Pc y₀.1).roots.toFinset,
        w ∈ Metric.ball z ε := fun w hw => hcovP w (Multiset.mem_toFinset.mp hw)
    -- Map `z ∈ (Pc y₀).roots.toFinset` to the unique `wP z ∈ (Pc y).roots.toFinset ∩ ball z ε`
    choose wP hwP_spec hwP_uniq using fun (z : (Pc y₀.1).roots.toFinset) => huniqP z.1 z.2
    have hwP_inj : Function.Injective wP := by
      intro z₁ z₂ heq
      by_contra hne
      have h1 : ‖wP z₁ - z₁.1‖ < ε := by simpa [Metric.mem_ball, Complex.dist_eq] using (hwP_spec z₁).2
      have h2 : ‖wP z₁ - z₂.1‖ < ε := by
        simpa [Metric.mem_ball, Complex.dist_eq, heq] using (hwP_spec z₂).2
      have h2ε := hsepP z₁.1 z₁.2 z₂.1 z₂.2 (fun h => hne (Subtype.ext h))
      have htri : ‖z₁.1 - z₂.1‖ ≤ ‖wP z₁ - z₁.1‖ + ‖wP z₁ - z₂.1‖ := by
        calc ‖z₁.1 - z₂.1‖ = ‖(wP z₁ - z₂.1) - (wP z₁ - z₁.1)‖ := by congr 1; ring
          _ ≤ ‖wP z₁ - z₂.1‖ + ‖wP z₁ - z₁.1‖ := norm_sub_le _ _
          _ = ‖wP z₁ - z₁.1‖ + ‖wP z₁ - z₂.1‖ := add_comm _ _
      linarith
    have hwP_img : (Finset.univ.image wP) = (Pc y.1).roots.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; rcases Finset.mem_image.mp hw with ⟨z, _, rfl⟩; exact (hwP_spec z).1
      · rw [Finset.card_image_of_injective _ hwP_inj, Finset.card_univ, Fintype.card_coe,
          hdistP y.1 y.2 y₀.1 y₀.2]
    have hterm_le : ∀ z : (Pc y₀.1).roots.toFinset,
        min ((Pc y.1).rootMultiplicity (wP z)) ((Qc y.1).rootMultiplicity (wP z)) ≤
          min ((Pc y₀.1).rootMultiplicity z.1) ((Qc y₀.1).rootMultiplicity z.1) := by
      intro z
      have hPeq : (Pc y.1).rootMultiplicity (wP z) = (Pc y₀.1).rootMultiplicity z.1 :=
        rootMultiplicity_eq_of_unique_in_ball (hwP_spec z).1 (hwP_spec z).2
          (fun w' h1 h2 => hwP_uniq z w' ⟨h1, h2⟩) (hmulP z.1 z.2)
      rw [hPeq]
      refine min_le_min_left _ ?_
      by_cases hwQ : wP z ∈ (Qc y.1).roots.toFinset
      · obtain ⟨z', hz'Q, hz'b⟩ := hcovQ (wP z) (Multiset.mem_toFinset.mp hwQ)
        have hzz' : z' = z.1 := by
          by_contra hne
          have h2ε := hsepS₀ z' (Finset.mem_union_right _ hz'Q) z.1 (Finset.mem_union_left _ z.2) hne
          have h1 : ‖wP z - z'‖ < ε := by simpa [Metric.mem_ball, Complex.dist_eq] using hz'b
          have h2 : ‖wP z - z.1‖ < ε := by simpa [Metric.mem_ball, Complex.dist_eq] using (hwP_spec z).2
          have htri : ‖z' - z.1‖ ≤ ‖wP z - z'‖ + ‖wP z - z.1‖ := by
            calc ‖z' - z.1‖ = ‖(wP z - z.1) - (wP z - z')‖ := by congr 1; ring
              _ ≤ ‖wP z - z.1‖ + ‖wP z - z'‖ := norm_sub_le _ _
              _ = ‖wP z - z'‖ + ‖wP z - z.1‖ := add_comm _ _
          linarith
        subst hzz'
        obtain ⟨wQ, ⟨hwQ_r, hwQ_b⟩, hwQ_u⟩ := huniqQ z.1 hz'Q
        have hQeq := rootMultiplicity_eq_of_unique_in_ball hwQ_r hwQ_b
          (fun w' h1 h2 => hwQ_u w' ⟨h1, h2⟩) (hmulQ z.1 hz'Q)
        have hweq : wP z = wQ := hwQ_u (wP z) ⟨hwQ, hz'b⟩
        rw [hweq, hQeq]
      · have h0 : (Qc y.1).rootMultiplicity (wP z) = 0 := by
          rw [← Polynomial.count_roots]
          exact Multiset.count_eq_zero.mpr (fun hm => hwQ (Multiset.mem_toFinset.mpr hm))
        rw [h0]; exact Nat.zero_le _
    -- Sum of LHS equals sum of RHS by `hgcd`, so EVERY term has equality!
    have hsum_eq : ∑ z : (Pc y₀.1).roots.toFinset,
        min ((Pc y.1).rootMultiplicity (wP z)) ((Qc y.1).rootMultiplicity (wP z)) =
        ∑ z : (Pc y₀.1).roots.toFinset,
        min ((Pc y₀.1).rootMultiplicity z.1) ((Qc y₀.1).rootMultiplicity z.1) := by
      have h1 := hgcd y.1 y.2 y₀.1 y₀.2
      rw [natDegree_gcd_eq_sum_min_rootMultiplicity (hPc_ne y.1 y.2) (hQc_ne y.1 y.2),
        natDegree_gcd_eq_sum_min_rootMultiplicity (hPc_ne y₀.1 y₀.2) (hQc_ne y₀.1 y₀.2)] at h1
      rw [← hwP_img, Finset.sum_image (fun a _ b _ hab => hwP_inj hab)] at h1
      rw [h1]
      exact (Finset.sum_coe_sort (Pc y₀.1).roots.toFinset
        (fun z => min ((Pc y₀.1).rootMultiplicity z) ((Qc y₀.1).rootMultiplicity z))).symm
    have hterm_eq : ∀ z : (Pc y₀.1).roots.toFinset,
        min ((Pc y.1).rootMultiplicity (wP z)) ((Qc y.1).rootMultiplicity (wP z)) =
          min ((Pc y₀.1).rootMultiplicity z.1) ((Qc y₀.1).rootMultiplicity z.1) := by
      intro z
      by_contra hne
      have hlt : min ((Pc y.1).rootMultiplicity (wP z)) ((Qc y.1).rootMultiplicity (wP z)) <
          min ((Pc y₀.1).rootMultiplicity z.1) ((Qc y₀.1).rootMultiplicity z.1) :=
        lt_of_le_of_ne (hterm_le z) hne
      have hsum_lt := Finset.sum_lt_sum (fun u _ => hterm_le u) ⟨z, Finset.mem_univ z, hlt⟩
      omega
    -- Apply to `z₀ = (ξ₁ y₀ : ℂ)` which is a common root of `Pc y₀` and `Qc y₀`!
    set z₀ : ℂ := (ξ₁ y₀ : ℂ)
    have hP₀_ne : P y₀.1 ≠ 0 := fun h => by have := hdegP y₀.1 y₀.2; rw [h, natDegree_zero] at this; omega
    have hQ₀_ne : Q y₀.1 ≠ 0 := fun h => by have := hdegQ y₀.1 y₀.2; rw [h, natDegree_zero] at this; omega
    have hPy_ne : P y.1 ≠ 0 := fun h => by have := hdegP y.1 y.2; rw [h, natDegree_zero] at this; omega
    have hQy_ne : Q y.1 ≠ 0 := fun h => by have := hdegQ y.1 y.2; rw [h, natDegree_zero] at this; omega
    have hz₀P : z₀ ∈ (Pc y₀.1).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex hP₀_ne (ξ₁ y₀)).mp
        (Multiset.mem_toFinset.mp (kthRealRoot_mem (hrP y₀.1 y₀.2) jP)))
    have hz₀Q : z₀ ∈ (Qc y₀.1).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex hQ₀_ne (ξ₁ y₀)).mp
        (hy₀ ▸ Multiset.mem_toFinset.mp (kthRealRoot_mem (hrQ y₀.1 y₀.2) jQ)))
    -- Both `(ξ₁ y : ℂ)` and `(ξ₂ y : ℂ)` lie in `ball z₀ ε` and are roots of `Pc y` and `Qc y` respectively!
    have hξ₁_in : (ξ₁ y : ℂ) ∈ (Pc y.1).roots.toFinset ∧ (ξ₁ y : ℂ) ∈ Metric.ball z₀ ε :=
      ⟨Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex hPy_ne (ξ₁ y)).mp
        (Multiset.mem_toFinset.mp (kthRealRoot_mem (hrP y.1 y.2) jP))),
       by simpa [Metric.mem_ball, Complex.dist_eq, z₀, ← Complex.ofReal_sub, Complex.norm_real] using hyξ₁⟩
    have hξ₂_in : (ξ₂ y : ℂ) ∈ (Qc y.1).roots.toFinset ∧ (ξ₂ y : ℂ) ∈ Metric.ball z₀ ε :=
      ⟨Multiset.mem_toFinset.mpr ((mem_roots_real_iff_map_complex hQy_ne (ξ₂ y)).mp
        (Multiset.mem_toFinset.mp (kthRealRoot_mem (hrQ y.1 y.2) jQ))),
       by simpa [Metric.mem_ball, Complex.dist_eq, z₀, hy₀, ← Complex.ofReal_sub, Complex.norm_real] using hyξ₂⟩
    have hwP_eq_ξ₁ : wP ⟨z₀, hz₀P⟩ = (ξ₁ y : ℂ) := (hwP_uniq ⟨z₀, hz₀P⟩ (ξ₁ y : ℂ) hξ₁_in).symm
    -- By `hterm_eq`, `Qc y` has positive multiplicity at `wP ⟨z₀, hz₀P⟩ = (ξ₁ y : ℂ)`!
    have hmin_pos : 0 < min ((Pc y₀.1).rootMultiplicity z₀) ((Qc y₀.1).rootMultiplicity z₀) := by
      refine lt_min ?_ ?_
      · rw [← Polynomial.count_roots]; exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz₀P)
      · rw [← Polynomial.count_roots]; exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz₀Q)
    have hQ_mult_pos : 0 < (Qc y.1).rootMultiplicity (ξ₁ y : ℂ) := by
      have heq := hterm_eq ⟨z₀, hz₀P⟩
      rw [hwP_eq_ξ₁] at heq
      have hlt : 0 < min ((Pc y.1).rootMultiplicity (ξ₁ y : ℂ)) ((Qc y.1).rootMultiplicity (ξ₁ y : ℂ)) :=
        heq ▸ hmin_pos
      exact (lt_min_iff.mp hlt).2
    have hξ₁_in_Q : (ξ₁ y : ℂ) ∈ (Qc y.1).roots.toFinset := by
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, Polynomial.count_roots]
      exact hQ_mult_pos
    obtain ⟨wQ, _, hwQ_u⟩ := huniqQ z₀ hz₀Q
    have h1 : (ξ₁ y : ℂ) = wQ := hwQ_u (ξ₁ y : ℂ) ⟨hξ₁_in_Q, hξ₁_in.2⟩
    have h2 : (ξ₂ y : ℂ) = wQ := hwQ_u (ξ₂ y : ℂ) hξ₂_in
    exact Complex.ofReal_injective (h1.trans h2.symm)
  -- Since `C` is connected and `E` is clopen in `C`, either `E = univ` or `E = ∅`!
  have : ConnectedSpace C := Subtype.connectedSpace hC
  rcases isClopen_iff.mp ⟨hE_closed, hE_open⟩ with hEmpty | hUniv
  · -- `E = ∅`, so `ξ₁ y - ξ₂ y` is continuous and nowhere zero on connected `C`!
    have hdiff_cont : Continuous (fun y : C => ξ₁ y - ξ₂ y) := hξ₁_cont.sub hξ₂_cont
    have hdiff_ne : ∀ y : C, ξ₁ y - ξ₂ y ≠ 0 := by
      intro y h0
      have hyE : y ∈ E := sub_eq_zero.mp h0
      rw [hEmpty] at hyE
      exact hyE
    obtain ⟨y₀, hy₀⟩ := hC.nonempty
    rcases lt_or_gt_of_ne (hdiff_ne ⟨y₀, hy₀⟩) with hlt | hgt
    · right; left
      intro y hy
      by_contra hge
      push Not at hge
      have h0mem : (0 : ℝ) ∈ Set.Icc (ξ₁ ⟨y₀, hy₀⟩ - ξ₂ ⟨y₀, hy₀⟩) (ξ₁ ⟨y, hy⟩ - ξ₂ ⟨y, hy⟩) :=
        ⟨hlt.le, sub_nonneg.mpr hge⟩
      have hconn_img : IsPreconnected (Set.range (fun z : C => ξ₁ z - ξ₂ z)) := by
        rw [← Set.image_univ]
        exact isPreconnected_univ.image _ hdiff_cont.continuousOn
      have hsub := hconn_img.Icc_subset ⟨⟨y₀, hy₀⟩, rfl⟩ ⟨⟨y, hy⟩, rfl⟩ h0mem
      rcases hsub with ⟨z, hz⟩
      exact hdiff_ne z hz
    · right; right
      intro y hy
      by_contra hle
      push Not at hle
      have h0mem : (0 : ℝ) ∈ Set.Icc (ξ₁ ⟨y, hy⟩ - ξ₂ ⟨y, hy⟩) (ξ₁ ⟨y₀, hy₀⟩ - ξ₂ ⟨y₀, hy₀⟩) :=
        ⟨sub_nonpos.mpr hle, hgt.le⟩
      have hconn_img : IsPreconnected (Set.range (fun z : C => ξ₁ z - ξ₂ z)) := by
        rw [← Set.image_univ]
        exact isPreconnected_univ.image _ hdiff_cont.continuousOn
      have hsub := hconn_img.Icc_subset ⟨⟨y, hy⟩, rfl⟩ ⟨⟨y₀, hy₀⟩, rfl⟩ h0mem
      rcases hsub with ⟨z, hz⟩
      exact hdiff_ne z hz
  · left
    intro y hy
    have hyE : (⟨y, hy⟩ : C) ∈ E := by rw [hUniv]; exact Set.mem_univ _
    exact hyE

/-! ### Part 3: CAD projection operator, norm/degree recurrence, and existential lifting -/

/-- Evaluation of an integer multivariate polynomial at a real point `y : Fin m → ℝ`. -/
noncomputable def evalMvReal {m : ℕ} (y : Fin m → ℝ) (f : MvPolynomial (Fin m) ℤ) : ℝ :=
  f.eval₂ (Int.castRingHom ℝ) y

lemma evalMvReal_continuous {m : ℕ} (f : MvPolynomial (Fin m) ℤ) :
    Continuous (fun y : Fin m → ℝ => evalMvReal y f) := by
  unfold evalMvReal
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul (continuous_apply i)

/-- Univariate polynomial in `X₀` obtained by evaluating the remaining `m` coordinates at `y`. -/
noncomputable def evalTailPoly {m : ℕ} (y : Fin m → ℝ) (f : MvPolynomial (Fin (m + 1)) ℤ) : ℝ[X] :=
  (MvPolynomial.finSuccEquiv ℤ m f).map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y)

lemma evalTailPoly_coeff {m : ℕ} (y : Fin m → ℝ) (f : MvPolynomial (Fin (m + 1)) ℤ) (j : ℕ) :
    (evalTailPoly y f).coeff j = evalMvReal y ((MvPolynomial.finSuccEquiv ℤ m f).coeff j) := by
  simp [evalTailPoly, evalMvReal, Polynomial.coeff_map]

lemma evalTailPoly_eval {m : ℕ} (x : ℝ) (y : Fin m → ℝ) (f : MvPolynomial (Fin (m + 1)) ℤ) :
    (evalTailPoly y f).eval x = evalMvReal (Fin.cons x y) f := by
  unfold evalTailPoly evalMvReal
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hC : MvPolynomial.finSuccEquiv ℤ m (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
        MvPolynomial.algebraMap_eq]
    rw [hC, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂Hom_C]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, MvPolynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero, Fin.cons_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ, Fin.cons_succ]

/-- Sign-invariance of a finite set `ℱ` of polynomials on `C ⊆ (Fin m → ℝ)`. -/
def SignInvariant {m : ℕ} (C : Set (Fin m → ℝ)) (ℱ : Finset (MvPolynomial (Fin m) ℤ)) : Prop :=
  ∀ f ∈ ℱ,
    (∀ y ∈ C, evalMvReal y f < 0) ∨
    (∀ y ∈ C, evalMvReal y f = 0) ∨
    (∀ y ∈ C, 0 < evalMvReal y f)

lemma signInvariant_single_of_connected_ne_zero {m : ℕ} {C : Set (Fin m → ℝ)} (hC : IsConnected C)
    (f : MvPolynomial (Fin m) ℤ) (hne : ∀ y ∈ C, evalMvReal y f ≠ 0) :
    (∀ y ∈ C, evalMvReal y f < 0) ∨ (∀ y ∈ C, 0 < evalMvReal y f) := by
  obtain ⟨y₀, hy₀⟩ := hC.nonempty
  have himg : IsPreconnected ((fun y => evalMvReal y f) '' C) :=
    hC.isPreconnected.image _ (evalMvReal_continuous f).continuousOn
  rcases lt_or_gt_of_ne (hne y₀ hy₀) with hlt | hgt
  · left
    intro y hy
    by_contra hge
    push Not at hge
    have h0 : (0 : ℝ) ∈ (fun z => evalMvReal z f) '' C :=
      himg.Icc_subset ⟨y₀, hy₀, rfl⟩ ⟨y, hy, rfl⟩ ⟨hlt.le, hge⟩
    rcases h0 with ⟨z, hzC, hz0⟩
    exact hne z hzC hz0
  · right
    intro y hy
    by_contra hle
    push Not at hle
    have h0 : (0 : ℝ) ∈ (fun z => evalMvReal z f) '' C :=
      himg.Icc_subset ⟨y, hy, rfl⟩ ⟨y₀, hy₀, rfl⟩ ⟨hle, hgt.le⟩
    rcases h0 with ⟨z, hzC, hz0⟩
    exact hne z hzC hz0

/-- One-step Collins projection operator `projStep : Finset (MvPolynomial (Fin (m+1)) ℤ) → Finset (MvPolynomial (Fin m) ℤ)`.
Includes all coefficients, all `psc_k(trunc_d f, (trunc_d f)')` (`2 ≤ d`), and all pairwise `psc_k(trunc_d f, trunc_e g)` (`1 ≤ d, e`). -/
noncomputable def projStep {m : ℕ} (ℱ : Finset (MvPolynomial (Fin (m + 1)) ℤ)) :
    Finset (MvPolynomial (Fin m) ℤ) := by
  classical
  let coeffSet : Finset (MvPolynomial (Fin m) ℤ) :=
    ℱ.biUnion fun f =>
      let Pf := MvPolynomial.finSuccEquiv ℤ m f
      (Finset.range (Pf.natDegree + 1)).image fun j => Pf.coeff j
  let discSet : Finset (MvPolynomial (Fin m) ℤ) :=
    ℱ.biUnion fun f =>
      let Pf := MvPolynomial.finSuccEquiv ℤ m f
      (Finset.Icc 2 Pf.natDegree).biUnion fun d =>
        (Finset.range (d - 1)).image fun k =>
          psc k d (d - 1) (polyTrunc d Pf) (Polynomial.derivative (polyTrunc d Pf))
  let resSet : Finset (MvPolynomial (Fin m) ℤ) :=
    ℱ.biUnion fun f =>
      ℱ.biUnion fun g =>
        let Pf := MvPolynomial.finSuccEquiv ℤ m f
        let Pg := MvPolynomial.finSuccEquiv ℤ m g
        (Finset.Icc 1 Pf.natDegree).biUnion fun d =>
          (Finset.Icc 1 Pg.natDegree).biUnion fun e =>
            (Finset.range (min d e)).image fun k =>
              psc k d e (polyTrunc d Pf) (polyTrunc e Pg)
  exact coeffSet ∪ (discSet ∪ resSet)

lemma coeff_mem_projStep {m : ℕ} {ℱ : Finset (MvPolynomial (Fin (m + 1)) ℤ)}
    {f : MvPolynomial (Fin (m + 1)) ℤ} (hf : f ∈ ℱ) {j : ℕ}
    (hj : j ≤ (MvPolynomial.finSuccEquiv ℤ m f).natDegree) :
    (MvPolynomial.finSuccEquiv ℤ m f).coeff j ∈ projStep ℱ := by
  classical
  unfold projStep
  refine Finset.mem_union_left _ ?_
  refine Finset.mem_biUnion.mpr ⟨f, hf, ?_⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩

lemma disc_psc_mem_projStep {m : ℕ} {ℱ : Finset (MvPolynomial (Fin (m + 1)) ℤ)}
    {f : MvPolynomial (Fin (m + 1)) ℤ} (hf : f ∈ ℱ) {d k : ℕ}
    (hd2 : 2 ≤ d) (hd : d ≤ (MvPolynomial.finSuccEquiv ℤ m f).natDegree) (hk : k < d - 1) :
    psc k d (d - 1) (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f))
      (Polynomial.derivative (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f))) ∈ projStep ℱ := by
  classical
  unfold projStep
  refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
  refine Finset.mem_biUnion.mpr ⟨f, hf, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd2, hd⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩

lemma res_psc_mem_projStep {m : ℕ} {ℱ : Finset (MvPolynomial (Fin (m + 1)) ℤ)}
    {f g : MvPolynomial (Fin (m + 1)) ℤ} (hf : f ∈ ℱ) (hg : g ∈ ℱ) {d e k : ℕ}
    (hd1 : 1 ≤ d) (hd : d ≤ (MvPolynomial.finSuccEquiv ℤ m f).natDegree)
    (he1 : 1 ≤ e) (he : e ≤ (MvPolynomial.finSuccEquiv ℤ m g).natDegree)
    (hk : k < min d e) :
    psc k d e (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f))
      (polyTrunc e (MvPolynomial.finSuccEquiv ℤ m g)) ∈ projStep ℱ := by
  classical
  unfold projStep
  refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
  refine Finset.mem_biUnion.mpr ⟨f, hf, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hd⟩, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_Icc.mpr ⟨he1, he⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩

/-- Degree and L1-norm bounds preserved under `projStep`. -/
lemma projStep_bounds {m D H : ℕ} (hD : 1 ≤ D) (hH : 1 ≤ H)
    {ℱ : Finset (MvPolynomial (Fin (m + 1)) ℤ)}
    (hℱ : ∀ f ∈ ℱ, f.totalDegree ≤ D ∧ mvL1 f ≤ H) :
    ∀ g ∈ projStep ℱ, g.totalDegree ≤ 2 * D * D ∧ mvL1 g ≤ (2 * D * D * H) ^ (2 * D) := by
  classical
  have hD_le : D ≤ 2 * D * D := by nlinarith
  have hH_le : H ≤ (2 * D * D * H) ^ (2 * D) := by
    have h1 : H ≤ 2 * D * D * H := by nlinarith
    have h2 : 1 ≤ 2 * D := by omega
    exact h1.trans (Nat.le_self_pow (by omega) _)
  have htrunc_deg : ∀ f ∈ ℱ, ∀ d i,
      ((polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f)).coeff i).totalDegree ≤ D := by
    intro f hf d i
    rw [coeff_polyTrunc]
    split_ifs
    · exact (totalDegree_coeff_finSuccEquiv f i).trans (hℱ f hf).1
    · simp
  have htrunc_l1 : ∀ f ∈ ℱ, ∀ d i,
      mvL1 ((polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f)).coeff i) ≤ D * H := by
    intro f hf d i
    rw [coeff_polyTrunc]
    split_ifs
    · calc mvL1 ((MvPolynomial.finSuccEquiv ℤ m f).coeff i)
          ≤ mvL1 f := mvL1_coeff_finSuccEquiv f i
        _ ≤ H := (hℱ f hf).2
        _ ≤ D * H := Nat.le_mul_of_pos_left H hD
    · simp [mvL1_zero]
  have hderiv_deg : ∀ f ∈ ℱ, ∀ d i,
      ((Polynomial.derivative (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f))).coeff i).totalDegree ≤ D := by
    intro f hf d i
    rw [Polynomial.coeff_derivative]
    have hcomm : (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f)).coeff (i + 1) * ((i : MvPolynomial (Fin m) ℤ) + 1) =
        (((i + 1 : ℕ) : MvPolynomial (Fin m) ℤ)) * (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f)).coeff (i + 1) := by
      push_cast; ring
    rw [hcomm]
    exact (totalDegree_natCast_mul_le _ _).trans (htrunc_deg f hf d (i + 1))
  have hderiv_l1 : ∀ f ∈ ℱ, ∀ d ≤ D, ∀ i,
      mvL1 ((Polynomial.derivative (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f))).coeff i) ≤ D * H := by
    intro f hf d hd i
    rw [Polynomial.coeff_derivative]
    have hcomm : (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f)).coeff (i + 1) * ((i : MvPolynomial (Fin m) ℤ) + 1) =
        (((i + 1 : ℕ) : MvPolynomial (Fin m) ℤ)) * (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f)).coeff (i + 1) := by
      push_cast; ring
    rw [hcomm, mvL1_natCast_mul, coeff_polyTrunc]
    split_ifs with hi
    · calc (i + 1) * mvL1 ((MvPolynomial.finSuccEquiv ℤ m f).coeff (i + 1))
          ≤ d * mvL1 f := Nat.mul_le_mul hi (mvL1_coeff_finSuccEquiv f (i + 1))
        _ ≤ D * H := Nat.mul_le_mul hd (hℱ f hf).2
    · simp [mvL1_zero]
  intro g hg
  unfold projStep at hg
  rcases Finset.mem_union.mp hg with hc | hrest
  · rcases Finset.mem_biUnion.mp hc with ⟨f, hf, hj⟩
    rcases Finset.mem_image.mp hj with ⟨j, _, rfl⟩
    exact ⟨((totalDegree_coeff_finSuccEquiv f j).trans (hℱ f hf).1).trans hD_le,
      ((mvL1_coeff_finSuccEquiv f j).trans (hℱ f hf).2).trans hH_le⟩
  · rcases Finset.mem_union.mp hrest with hdisc | hres
    · rcases Finset.mem_biUnion.mp hdisc with ⟨f, hf, hd⟩
      rcases Finset.mem_biUnion.mp hd with ⟨d, hdIcc, hk⟩
      rcases Finset.mem_image.mp hk with ⟨k, hklt, rfl⟩
      have hd_le : d ≤ D :=
        (Finset.mem_Icc.mp hdIcc).2.trans ((natDegree_finSuccEquiv_le_totalDegree f).trans (hℱ f hf).1)
      have hk_min : k < min d (d - 1) := by
        have := Finset.mem_range.mp hklt; omega
      exact ⟨totalDegree_psc_le hd_le (by omega) (htrunc_deg f hf d) (hderiv_deg f hf d),
        mvL1_psc_le hk_min hd_le (by omega) hD hH (htrunc_l1 f hf d) (hderiv_l1 f hf d hd_le)⟩
    · rcases Finset.mem_biUnion.mp hres with ⟨f, hf, hg'⟩
      rcases Finset.mem_biUnion.mp hg' with ⟨g', hg'mem, hd⟩
      rcases Finset.mem_biUnion.mp hd with ⟨d, hdIcc, he⟩
      rcases Finset.mem_biUnion.mp he with ⟨e, heIcc, hk⟩
      rcases Finset.mem_image.mp hk with ⟨k, hklt, rfl⟩
      have hd_le : d ≤ D :=
        (Finset.mem_Icc.mp hdIcc).2.trans ((natDegree_finSuccEquiv_le_totalDegree f).trans (hℱ f hf).1)
      have he_le : e ≤ D :=
        (Finset.mem_Icc.mp heIcc).2.trans ((natDegree_finSuccEquiv_le_totalDegree g').trans (hℱ g' hg'mem).1)
      exact ⟨totalDegree_psc_le hd_le he_le (htrunc_deg f hf d) (htrunc_deg g' hg'mem e),
        mvL1_psc_le (Finset.mem_range.mp hklt) hd_le he_le hD hH
          (htrunc_l1 f hf d) (htrunc_l1 g' hg'mem e)⟩

/-- Helper: if `f ∈ ℱ` and `C` is sign-invariant for `projStep ℱ`, then either `evalTailPoly y f = 0`
for all `y ∈ C`, or there is a constant degree `d` with `(evalTailPoly y f).natDegree = d` and
`evalTailPoly y f = (polyTrunc d Pf).map (eval₂Hom y)` on `C`. -/
lemma evalTailPoly_const_deg {m : ℕ} {C : Set (Fin m → ℝ)}
    {ℱ : Finset (MvPolynomial (Fin (m + 1)) ℤ)} (hSI : SignInvariant C (projStep ℱ))
    {f : MvPolynomial (Fin (m + 1)) ℤ} (hf : f ∈ ℱ) :
    (∀ y ∈ C, evalTailPoly y f = 0) ∨
    ∃ d ≤ (MvPolynomial.finSuccEquiv ℤ m f).natDegree,
      ∀ y ∈ C, (evalTailPoly y f).natDegree = d ∧
        evalTailPoly y f = (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f)).map
          (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y) ∧
        (evalTailPoly y f).coeff d ≠ 0 := by
  classical
  set Pf := MvPolynomial.finSuccEquiv ℤ m f
  let nzSet : Finset ℕ := (Finset.range (Pf.natDegree + 1)).filter
    (fun j => ∃ y ∈ C, evalMvReal y (Pf.coeff j) ≠ 0)
  -- On `C`, each coeff `j ≤ Pf.natDegree` is either everywhere 0 or everywhere nonzero!
  have hcoeff_dich : ∀ j ≤ Pf.natDegree,
      (∀ y ∈ C, evalMvReal y (Pf.coeff j) = 0) ∨ (∀ y ∈ C, evalMvReal y (Pf.coeff j) ≠ 0) := by
    intro j hj
    rcases hSI (Pf.coeff j) (coeff_mem_projStep hf hj) with hneg | hzero | hpos
    · right; intro y hy; exact ne_of_lt (hneg y hy)
    · left; exact hzero
    · right; intro y hy; exact ne_of_gt (hpos y hy)
  by_cases hne : nzSet.Nonempty
  · right
    set d := nzSet.max' hne
    have hd_mem : d ∈ nzSet := Finset.max'_mem nzSet hne
    have hd_le : d ≤ Pf.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1)
    have hd_nz : ∀ y ∈ C, evalMvReal y (Pf.coeff d) ≠ 0 := by
      rcases hcoeff_dich d hd_le with h0 | hnz
      · exfalso
        obtain ⟨y, hyC, hynz⟩ := (Finset.mem_filter.mp hd_mem).2
        exact hynz (h0 y hyC)
      · exact hnz
    have hgt_zero : ∀ j, d < j → ∀ y ∈ C, (evalTailPoly y f).coeff j = 0 := by
      intro j hdj y hyC
      rw [evalTailPoly_coeff]
      by_cases hj : j ≤ Pf.natDegree
      · rcases hcoeff_dich j hj with h0 | hnz
        · exact h0 y hyC
        · exfalso
          have hjmem : j ∈ nzSet := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ⟨y, hyC, hnz y hyC⟩⟩
          have := Finset.le_max' nzSet j hjmem
          omega
      · change evalMvReal y (Pf.coeff j) = 0
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [evalMvReal]
    refine ⟨d, hd_le, fun y hyC => ?_⟩
    have hcd : (evalTailPoly y f).coeff d ≠ 0 := by rw [evalTailPoly_coeff]; exact hd_nz y hyC
    have hdeg : (evalTailPoly y f).natDegree = d := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        exact fun j hdj => hgt_zero j hdj y hyC
      · exact Polynomial.le_natDegree_of_ne_zero hcd
    have htrunc : evalTailPoly y f =
        (polyTrunc d Pf).map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y) := by
      ext j
      rw [Polynomial.coeff_map, coeff_polyTrunc]
      split_ifs with hjd
      · rw [evalTailPoly_coeff]; rfl
      · rw [map_zero]
        exact hgt_zero j (by omega) y hyC
    exact ⟨hdeg, htrunc, hcd⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    intro y hyC
    ext j
    rw [Polynomial.coeff_zero, evalTailPoly_coeff]
    by_cases hj : j ≤ Pf.natDegree
    · by_contra hynz
      have hjmem : j ∈ nzSet := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ⟨y, hyC, hynz⟩⟩
      rw [hne] at hjmem
      exact Finset.notMem_empty j hjmem
    · change evalMvReal y (Pf.coeff j) = 0
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [evalMvReal]

/-- One-step CAD cell lifting: given connected `C ⊆ (Fin m → ℝ)` sign-invariant for `projStep ℱ`,
any `y₁, y₂ ∈ C`, and any `x₁ : ℝ`, there exist a connected set `S ⊆ (Fin (m + 1) → ℝ)` and `x₂ : ℝ`
such that `SignInvariant S ℱ`, `Fin.cons x₁ y₁ ∈ S`, and `Fin.cons x₂ y₂ ∈ S`. -/
theorem cad_lift_one_step {m : ℕ} {C : Set (Fin m → ℝ)} (hC : IsConnected C)
    {ℱ : Finset (MvPolynomial (Fin (m + 1)) ℤ)} (hSI : SignInvariant C (projStep ℱ))
    {y₁ y₂ : Fin m → ℝ} (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C) (x₁ : ℝ) :
    ∃ (S : Set (Fin (m + 1) → ℝ)) (x₂ : ℝ),
      IsConnected S ∧ SignInvariant S ℱ ∧ Fin.cons x₁ y₁ ∈ S ∧ Fin.cons x₂ y₂ ∈ S := by
  classical
  -- Classify each `f ∈ ℱ` as active (`deg ≥ 1` on `C`) or constant (`deg = 0` or `0` on `C`).
  let isActive : MvPolynomial (Fin (m + 1)) ℤ → Prop := fun f =>
    ∃ d, 1 ≤ d ∧ d ≤ (MvPolynomial.finSuccEquiv ℤ m f).natDegree ∧
      ∀ y ∈ C, (evalTailPoly y f).natDegree = d ∧
        evalTailPoly y f = (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f)).map
          (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y) ∧
        (evalTailPoly y f).coeff d ≠ 0
  let ℱ_act : Finset (MvPolynomial (Fin (m + 1)) ℤ) := ℱ.filter isActive
  -- For each active `f ∈ ℱ_act`, extract constant degree `d_f ≥ 1` and apply `real_poly_delineable_single`!
  have hact_data : ∀ f : ℱ_act,
      ∃ (d : ℕ) (r : ℕ), 1 ≤ d ∧ d ≤ (MvPolynomial.finSuccEquiv ℤ m f.1).natDegree ∧
        (∀ y ∈ C, (evalTailPoly y f.1).natDegree = d ∧
          evalTailPoly y f.1 = (polyTrunc d (MvPolynomial.finSuccEquiv ℤ m f.1)).map
            (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y) ∧
          (evalTailPoly y f.1).coeff d ≠ 0) ∧
        (∀ y₁' ∈ C, ∀ y₂' ∈ C,
          ((evalTailPoly y₁' f.1).map (algebraMap ℝ ℂ)).roots.toFinset.card =
          ((evalTailPoly y₂' f.1).map (algebraMap ℝ ℂ)).roots.toFinset.card) ∧
        (∀ y ∈ C, (evalTailPoly y f.1).roots.toFinset.card = r) ∧
        (∀ j : Fin r, ContinuousOn (fun y => kthRealRoot (evalTailPoly y f.1) r j) C) := by
    intro ⟨f, hf_act⟩
    have hf : f ∈ ℱ := (Finset.mem_filter.mp hf_act).1
    obtain ⟨d, hd1, hdle, hspec⟩ := (Finset.mem_filter.mp hf_act).2
    have hdist : ∀ y₁' ∈ C, ∀ y₂' ∈ C,
        ((evalTailPoly y₁' f).map (algebraMap ℝ ℂ)).roots.toFinset.card =
        ((evalTailPoly y₂' f).map (algebraMap ℝ ℂ)).roots.toFinset.card := by
      intro a ha b hb
      set Fa := (evalTailPoly a f).map (algebraMap ℝ ℂ)
      set Fb := (evalTailPoly b f).map (algebraMap ℝ ℂ)
      have hFa_deg : Fa.natDegree = d := by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, (hspec a ha).1]
      have hFb_deg : Fb.natDegree = d := by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, (hspec b hb).1]
      by_cases hd2 : d = 1
      · have h1 := natDegree_eq_distinctRoots_add_gcd_derivative (F := Fa) (by omega)
        have h2 := natDegree_eq_distinctRoots_add_gcd_derivative (F := Fb) (by omega)
        have hda : (Polynomial.derivative Fa).natDegree = 0 := by
          have := Polynomial.natDegree_derivative_le Fa; omega
        have hdb : (Polynomial.derivative Fb).natDegree = 0 := by
          have := Polynomial.natDegree_derivative_le Fb; omega
        have hFa'0 : Polynomial.derivative Fa ≠ 0 := by
          intro h0
          have hc := congrArg (fun P : ℂ[X] => P.coeff 0) h0
          rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
          have hlc : Fa.coeff 1 ≠ 0 := by
            have hne : Fa ≠ 0 := by intro h; rw [h, natDegree_zero] at hFa_deg; omega
            have := Polynomial.leadingCoeff_ne_zero.mpr hne
            rwa [Polynomial.leadingCoeff, hFa_deg, hd2] at this
          simp [hlc] at hc
        have hFb'0 : Polynomial.derivative Fb ≠ 0 := by
          intro h0
          have hc := congrArg (fun P : ℂ[X] => P.coeff 0) h0
          rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
          have hlc : Fb.coeff 1 ≠ 0 := by
            have hne : Fb ≠ 0 := by intro h; rw [h, natDegree_zero] at hFb_deg; omega
            have := Polynomial.leadingCoeff_ne_zero.mpr hne
            rwa [Polynomial.leadingCoeff, hFb_deg, hd2] at this
          simp [hlc] at hc
        have hga : (EuclideanDomain.gcd Fa (Polynomial.derivative Fa)).natDegree = 0 := by
          have := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right Fa _) hFa'0; omega
        have hgb : (EuclideanDomain.gcd Fb (Polynomial.derivative Fb)).natDegree = 0 := by
          have := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right Fb _) hFb'0; omega
        omega
      · have hd_ge2 : 2 ≤ d := by omega
        have h1 := natDegree_eq_distinctRoots_add_gcd_derivative (F := Fa) (by omega)
        have h2 := natDegree_eq_distinctRoots_add_gcd_derivative (F := Fb) (by omega)
        have hderiv_deg : ∀ F : ℂ[X], F.natDegree = d → (Polynomial.derivative F).natDegree = d - 1 := by
          intro F hFd
          apply le_antisymm
          · exact (Polynomial.natDegree_derivative_le F).trans (by omega)
          · apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_derivative]
            have hidx : d - 1 + 1 = d := by omega
            have hcast : ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) := by exact_mod_cast hidx
            rw [hidx, hcast]
            have hF0 : F ≠ 0 := by intro h; rw [h, natDegree_zero] at hFd; omega
            exact mul_ne_zero (hFd ▸ Polynomial.leadingCoeff_ne_zero.mpr hF0)
              (Nat.cast_ne_zero.mpr (by omega))
        have hFa'_deg := hderiv_deg Fa hFa_deg
        have hFb'_deg := hderiv_deg Fb hFb_deg
        have hgcd_eq : (EuclideanDomain.gcd Fa (Polynomial.derivative Fa)).natDegree =
            (EuclideanDomain.gcd Fb (Polynomial.derivative Fb)).natDegree := by
          refine natDegree_gcd_eq_of_psc_iff hd1 (by omega) hFa_deg hFa'_deg hFb_deg hFb'_deg ?_
          intro k hk
          have hk' : k < d - 1 := by omega
          set Pf := MvPolynomial.finSuccEquiv ℤ m f
          set g := psc k d (d - 1) (polyTrunc d Pf) (Polynomial.derivative (polyTrunc d Pf))
          have hg_mem : g ∈ projStep ℱ := disc_psc_mem_projStep hf hd_ge2 hdle hk'
          have hmap_eval : ∀ y ∈ C, ((evalMvReal y g : ℝ) : ℂ) =
              psc k d (d - 1) ((evalTailPoly y f).map (algebraMap ℝ ℂ))
                (Polynomial.derivative ((evalTailPoly y f).map (algebraMap ℝ ℂ))) := by
            intro y hy
            let φ : MvPolynomial (Fin m) ℤ →+* ℂ :=
              (algebraMap ℝ ℂ).comp (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y)
            have hφ_g : φ g = ((evalMvReal y g : ℝ) : ℂ) := rfl
            rw [← hφ_g]
            simp only [g, psc_map]
            have hT : (polyTrunc d Pf).map φ = (evalTailPoly y f).map (algebraMap ℝ ℂ) := by
              rw [(hspec y hy).2.1, Polynomial.map_map]
            rw [← Polynomial.derivative_map, hT]
          rw [← hmap_eval a ha, ← hmap_eval b hb, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero]
          rcases hSI g hg_mem with hneg | hzero | hpos
          · exact ⟨fun h => absurd h (ne_of_lt (hneg a ha)), fun h => absurd h (ne_of_lt (hneg b hb))⟩
          · exact ⟨fun _ => hzero b hb, fun _ => hzero a ha⟩
          · exact ⟨fun h => absurd h (ne_of_gt (hpos a ha)), fun h => absurd h (ne_of_gt (hpos b hb))⟩
        omega
    obtain ⟨r, hrcard, hrcont⟩ := real_poly_delineable_single hC hd1
      (fun y hy => (hspec y hy).1)
      (fun k _ => by
        simp_rw [evalTailPoly_coeff]
        exact (evalMvReal_continuous _).continuousOn)
      hdist
    exact ⟨d, r, hd1, hdle, hspec, hdist, hrcard, hrcont⟩
  choose dF rF hdF1 hdFle hFspec hFdist hFrcard hFcont using hact_data
  -- Pairwise trichotomy between any root curve of `f₁ ∈ ℱ_act` and any root curve of `f₂ ∈ ℱ_act`!
  have htrich : ∀ (f₁ f₂ : ℱ_act) (j₁ : Fin (rF f₁)) (j₂ : Fin (rF f₂)),
      (∀ y ∈ C, kthRealRoot (evalTailPoly y f₁.1) (rF f₁) j₁ = kthRealRoot (evalTailPoly y f₂.1) (rF f₂) j₂) ∨
      (∀ y ∈ C, kthRealRoot (evalTailPoly y f₁.1) (rF f₁) j₁ < kthRealRoot (evalTailPoly y f₂.1) (rF f₂) j₂) ∨
      (∀ y ∈ C, kthRealRoot (evalTailPoly y f₂.1) (rF f₂) j₂ < kthRealRoot (evalTailPoly y f₁.1) (rF f₁) j₁) := by
    intro f₁ f₂ j₁ j₂
    refine common_real_roots_trichotomy hC (hdF1 f₁) (hdF1 f₂)
      (fun y hy => (hFspec f₁ y hy).1) (fun y hy => (hFspec f₂ y hy).1)
      (fun k _ => by simp_rw [evalTailPoly_coeff]; exact (evalMvReal_continuous _).continuousOn)
      (fun k _ => by simp_rw [evalTailPoly_coeff]; exact (evalMvReal_continuous _).continuousOn)
      (hFdist f₁) (hFdist f₂) ?_ (hFrcard f₁) (hFrcard f₂) (hFcont f₁) (hFcont f₂) j₁ j₂
    intro a ha b hb
    have hFa1 : ((evalTailPoly a f₁.1).map (algebraMap ℝ ℂ)).natDegree = dF f₁ := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, (hFspec f₁ a ha).1]
    have hFa2 : ((evalTailPoly a f₂.1).map (algebraMap ℝ ℂ)).natDegree = dF f₂ := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, (hFspec f₂ a ha).1]
    have hFb1 : ((evalTailPoly b f₁.1).map (algebraMap ℝ ℂ)).natDegree = dF f₁ := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, (hFspec f₁ b hb).1]
    have hFb2 : ((evalTailPoly b f₂.1).map (algebraMap ℝ ℂ)).natDegree = dF f₂ := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, (hFspec f₂ b hb).1]
    refine natDegree_gcd_eq_of_psc_iff (hdF1 f₁) (hdF1 f₂) hFa1 hFa2 hFb1 hFb2 ?_
    intro k hk
    set P₁ := MvPolynomial.finSuccEquiv ℤ m f₁.1
    set P₂ := MvPolynomial.finSuccEquiv ℤ m f₂.1
    set g := psc k (dF f₁) (dF f₂) (polyTrunc (dF f₁) P₁) (polyTrunc (dF f₂) P₂)
    have hg_mem : g ∈ projStep ℱ := res_psc_mem_projStep (Finset.mem_filter.mp f₁.2).1
      (Finset.mem_filter.mp f₂.2).1 (hdF1 f₁) (hdFle f₁) (hdF1 f₂) (hdFle f₂) hk
    have hmap_eval : ∀ y ∈ C, ((evalMvReal y g : ℝ) : ℂ) =
        psc k (dF f₁) (dF f₂) ((evalTailPoly y f₁.1).map (algebraMap ℝ ℂ))
          ((evalTailPoly y f₂.1).map (algebraMap ℝ ℂ)) := by
      intro y hy
      let φ : MvPolynomial (Fin m) ℤ →+* ℂ :=
        (algebraMap ℝ ℂ).comp (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y)
      have hφ_g : φ g = ((evalMvReal y g : ℝ) : ℂ) := rfl
      rw [← hφ_g]
      simp only [g, psc_map]
      have hT₁ : (polyTrunc (dF f₁) P₁).map φ = (evalTailPoly y f₁.1).map (algebraMap ℝ ℂ) := by
        rw [(hFspec f₁ y hy).2.1, Polynomial.map_map]
      have hT₂ : (polyTrunc (dF f₂) P₂).map φ = (evalTailPoly y f₂.1).map (algebraMap ℝ ℂ) := by
        rw [(hFspec f₂ y hy).2.1, Polynomial.map_map]
      rw [hT₁, hT₂]
    rw [← hmap_eval a ha, ← hmap_eval b hb, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero]
    rcases hSI g hg_mem with hneg | hzero | hpos
    · exact ⟨fun h => absurd h (ne_of_lt (hneg a ha)), fun h => absurd h (ne_of_lt (hneg b hb))⟩
    · exact ⟨fun _ => hzero b hb, fun _ => hzero a ha⟩
    · exact ⟨fun h => absurd h (ne_of_gt (hpos a ha)), fun h => absurd h (ne_of_gt (hpos b hb))⟩
  -- Index all root curves by `I := Σ f : ℱ_act, Fin (rF f)`!
  let I := Σ f : ℱ_act, Fin (rF f)
  let ξ : I → (Fin m → ℝ) → ℝ := fun idx y => kthRealRoot (evalTailPoly y idx.1.1) (rF idx.1) idx.2
  have hξ_cont : ∀ idx : I, ContinuousOn (ξ idx) C := fun idx => hFcont idx.1 idx.2
  -- Helper: any connected `S ⊆ {p | Fin.tail p ∈ C}` on which every active `f` either vanishes
  -- identically or never vanishes is `SignInvariant S ℱ`!
  have hSI_of_avoid_or_zero : ∀ S : Set (Fin (m + 1) → ℝ), IsConnected S →
      (∀ p ∈ S, Fin.tail p ∈ C) →
      (∀ f : ℱ_act, (∀ p ∈ S, evalMvReal p f.1 = 0) ∨ (∀ p ∈ S, evalMvReal p f.1 ≠ 0)) →
      SignInvariant S ℱ := by
    intro S hS hStail hact f hf
    by_cases hfa : isActive f
    · rcases hact ⟨f, Finset.mem_filter.mpr ⟨hf, hfa⟩⟩ with h0 | hnz
      · right; left; exact h0
      · rcases signInvariant_single_of_connected_ne_zero hS f hnz with hneg | hpos
        · left; exact hneg
        · right; right; exact hpos
    · -- `f` is either identically 0 on `C` or degree 0 (constant in `x`) on `C`!
      rcases evalTailPoly_const_deg hSI hf with h0 | ⟨d, hdle, hspec⟩
      · right; left
        intro p hp
        have hcons : Fin.cons (p 0) (Fin.tail p) = p := Fin.cons_self_tail p
        rw [← hcons, ← evalTailPoly_eval, h0 (Fin.tail p) (hStail p hp), Polynomial.eval_zero]
      · have hd0 : d = 0 := by
          by_contra hne
          exact hfa ⟨d, by omega, hdle, hspec⟩
        subst hd0
        have heq_c0 : ∀ p ∈ S, evalMvReal p f = evalMvReal (Fin.tail p) ((MvPolynomial.finSuccEquiv ℤ m f).coeff 0) := by
          intro p hp
          have hcons : Fin.cons (p 0) (Fin.tail p) = p := Fin.cons_self_tail p
          conv_lhs => rw [← hcons]
          rw [← evalTailPoly_eval]
          have hdeg0 := (hspec (Fin.tail p) (hStail p hp)).1
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C, evalTailPoly_coeff]
        rcases hSI ((MvPolynomial.finSuccEquiv ℤ m f).coeff 0) (coeff_mem_projStep hf (Nat.zero_le _)) with
            hneg | hzero | hpos
        · left; intro p hp; rw [heq_c0 p hp]; exact hneg _ (hStail p hp)
        · right; left; intro p hp; rw [heq_c0 p hp]; exact hzero _ (hStail p hp)
        · right; right; intro p hp; rw [heq_c0 p hp]; exact hpos _ (hStail p hp)
  -- Helper: `evalMvReal (Fin.cons x y) f.1 = 0 ↔ ∃ j, x = ξ ⟨f, j⟩ y` for `y ∈ C` and `f : ℱ_act`
  have hroot_iff : ∀ (f : ℱ_act) (y : Fin m → ℝ), y ∈ C → ∀ x : ℝ,
      evalMvReal (Fin.cons x y) f.1 = 0 ↔ ∃ j : Fin (rF f), x = ξ ⟨f, j⟩ y := by
    intro f y hy x
    have hPne : evalTailPoly y f.1 ≠ 0 := by
      intro h0; have := (hFspec f y hy).1; have := hdF1 f; rw [h0, natDegree_zero] at *; omega
    rw [← evalTailPoly_eval, ← Polynomial.IsRoot, ← Polynomial.mem_roots hPne,
      ← Multiset.mem_toFinset]
    exact mem_roots_toFinset_iff_exists_kthRealRoot (hFrcard f y hy) x
  -- Now split on whether `x₁ = ξ idx y₁` for some `idx : I`!
  by_cases hhit : ∃ idx : I, x₁ = ξ idx y₁
  · obtain ⟨idx₀, hx₁⟩ := hhit
    let φ : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun y => Fin.cons (ξ idx₀ y) y
    have hφ_cont : ContinuousOn φ C := by
      rw [continuousOn_pi]
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [φ] using hξ_cont idx₀
      · intro j; simpa [φ] using (continuous_apply j).continuousOn
    refine ⟨φ '' C, ξ idx₀ y₂, hC.image _ hφ_cont, ?_, ⟨y₁, hy₁, by simp [φ, hx₁]⟩, ⟨y₂, hy₂, rfl⟩⟩
    refine hSI_of_avoid_or_zero (φ '' C) (hC.image _ hφ_cont) ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩; simpa [φ] using hy
    · intro f
      by_cases hfeq : ∃ j : Fin (rF f), ∀ y ∈ C, ξ idx₀ y = ξ ⟨f, j⟩ y
      · left
        obtain ⟨j, hj⟩ := hfeq
        rintro _ ⟨y, hy, rfl⟩
        exact (hroot_iff f y hy (ξ idx₀ y)).mpr ⟨j, hj y hy⟩
      · right
        rintro _ ⟨y, hy, rfl⟩ h0
        obtain ⟨j, hj⟩ := (hroot_iff f y hy (ξ idx₀ y)).mp h0
        rcases htrich idx₀.1 f idx₀.2 j with heq | hlt | hgt
        · exact hfeq ⟨j, heq⟩
        · exact absurd hj (ne_of_lt (hlt y hy))
        · exact absurd hj (ne_of_gt (hgt y hy))
  · push Not at hhit
    -- Partition `Finset.univ : Finset I` into those `< x₁` and those `> x₁` at `y₁`
    let Llo : Finset I := Finset.univ.filter fun idx => ξ idx y₁ < x₁
    let Lhi : Finset I := Finset.univ.filter fun idx => x₁ < ξ idx y₁
    have hpart : ∀ idx : I, idx ∈ Llo ∨ idx ∈ Lhi := by
      intro idx
      rcases lt_or_gt_of_ne (hhit idx) with h | h
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    by_cases hlo : Llo.Nonempty
    · obtain ⟨idx_lo, hlo_mem, hlo_max⟩ := Finset.exists_max_image Llo (fun idx => ξ idx y₁) hlo
      have hlo_lt : ξ idx_lo y₁ < x₁ := (Finset.mem_filter.mp hlo_mem).2
      have hlo_ge : ∀ idx ∈ Llo, ∀ y ∈ C, ξ idx y ≤ ξ idx_lo y := by
        intro idx hidx y hy
        rcases htrich idx.1 idx_lo.1 idx.2 idx_lo.2 with heq | hlt | hgt
        · exact (heq y hy).le
        · exact (hlt y hy).le
        · exfalso; linarith [hgt y₁ hy₁, hlo_max idx hidx]
      by_cases hhi : Lhi.Nonempty
      · -- Bounded band `(ξ idx_lo y, ξ idx_hi y)`!
        obtain ⟨idx_hi, hhi_mem, hhi_min⟩ := Finset.exists_min_image Lhi (fun idx => ξ idx y₁) hhi
        have hhi_gt : x₁ < ξ idx_hi y₁ := (Finset.mem_filter.mp hhi_mem).2
        have hhi_le : ∀ idx ∈ Lhi, ∀ y ∈ C, ξ idx_hi y ≤ ξ idx y := by
          intro idx hidx y hy
          rcases htrich idx_hi.1 idx.1 idx_hi.2 idx.2 with heq | hlt | hgt
          · exact (heq y hy).le
          · exact (hlt y hy).le
          · exfalso; linarith [hgt y₁ hy₁, hhi_min idx hidx]
        have hlo_lt_hi : ∀ y ∈ C, ξ idx_lo y < ξ idx_hi y := by
          rcases htrich idx_lo.1 idx_hi.1 idx_lo.2 idx_hi.2 with heq | hlt | hgt
          · exfalso; linarith [heq y₁ hy₁]
          · exact hlt
          · exfalso; linarith [hgt y₁ hy₁]
        let ψ : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ) :=
          fun p => Fin.cons ((1 - p.2) * ξ idx_lo p.1 + p.2 * ξ idx_hi p.1) p.1
        let D : Set ((Fin m → ℝ) × ℝ) := C ×ˢ Set.Ioo (0 : ℝ) 1
        have hD_conn : IsConnected D := hC.prod (isConnected_Ioo zero_lt_one)
        have hψ_cont : ContinuousOn ψ D := by
          rw [continuousOn_pi]
          intro i
          refine Fin.cases ?_ ?_ i
          · simp only [ψ, Fin.cons_zero]
            have h1 : ContinuousOn (fun p : (Fin m → ℝ) × ℝ => ξ idx_lo p.1) D :=
              (hξ_cont idx_lo).comp continuous_fst.continuousOn (fun p hp => hp.1)
            have h2 : ContinuousOn (fun p : (Fin m → ℝ) × ℝ => ξ idx_hi p.1) D :=
              (hξ_cont idx_hi).comp continuous_fst.continuousOn (fun p hp => hp.1)
            exact ((continuousOn_const.sub continuous_snd.continuousOn).mul h1).add
              (continuous_snd.continuousOn.mul h2)
          · intro j
            simp only [ψ, Fin.cons_succ]
            exact ((continuous_apply j).comp continuous_fst).continuousOn
        have hS_conn : IsConnected (ψ '' D) := hD_conn.image _ hψ_cont
        have hx₁_mem : Fin.cons x₁ y₁ ∈ ψ '' D := by
          let u₁ : ℝ := (x₁ - ξ idx_lo y₁) / (ξ idx_hi y₁ - ξ idx_lo y₁)
          have hden : 0 < ξ idx_hi y₁ - ξ idx_lo y₁ := by linarith
          refine ⟨(y₁, u₁), ⟨hy₁, div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
          simp only [ψ]
          congr 1
          dsimp only [u₁]
          field_simp [ne_of_gt hden]
          ring
        have hx₂_mem : Fin.cons ((1 - (1 / 2 : ℝ)) * ξ idx_lo y₂ + (1 / 2 : ℝ) * ξ idx_hi y₂) y₂ ∈ ψ '' D :=
          ⟨(y₂, (1 / 2 : ℝ)), ⟨hy₂, by norm_num, by norm_num⟩, rfl⟩
        refine ⟨ψ '' D, (1 - (1 / 2 : ℝ)) * ξ idx_lo y₂ + (1 / 2 : ℝ) * ξ idx_hi y₂,
          hS_conn, ?_, hx₁_mem, hx₂_mem⟩
        refine hSI_of_avoid_or_zero (ψ '' D) hS_conn (by rintro _ ⟨⟨y, u⟩, ⟨hy, _⟩, rfl⟩; simpa [ψ] using hy) ?_
        intro f; right
        rintro _ ⟨⟨y, u⟩, ⟨hy, hu0, hu1⟩, rfl⟩ h0
        obtain ⟨j, hj⟩ := (hroot_iff f y hy _).mp h0
        have hlt_y := hlo_lt_hi y hy
        rcases hpart ⟨f, j⟩ with hmem_lo | hmem_hi
        · have hle := hlo_ge ⟨f, j⟩ hmem_lo y hy
          nlinarith
        · have hge := hhi_le ⟨f, j⟩ hmem_hi y hy
          nlinarith
      · -- Unbounded top band `(ξ idx_lo y, +∞)`!
        rw [Finset.not_nonempty_iff_eq_empty] at hhi
        let ψ : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ) := fun p => Fin.cons (ξ idx_lo p.1 + p.2) p.1
        let D : Set ((Fin m → ℝ) × ℝ) := C ×ˢ Set.Ioi (0 : ℝ)
        have hD_conn : IsConnected D := hC.prod isConnected_Ioi
        have hψ_cont : ContinuousOn ψ D := by
          rw [continuousOn_pi]
          intro i
          refine Fin.cases ?_ ?_ i
          · simp only [ψ, Fin.cons_zero]
            exact ((hξ_cont idx_lo).comp continuous_fst.continuousOn (fun p hp => hp.1)).add
              continuous_snd.continuousOn
          · intro j
            simp only [ψ, Fin.cons_succ]
            exact ((continuous_apply j).comp continuous_fst).continuousOn
        have hS_conn : IsConnected (ψ '' D) := hD_conn.image _ hψ_cont
        refine ⟨ψ '' D, ξ idx_lo y₂ + 1, hS_conn, ?_,
          ⟨(y₁, x₁ - ξ idx_lo y₁), ⟨hy₁, by simpa using sub_pos.mpr hlo_lt⟩, by simp [ψ]⟩,
          ⟨(y₂, 1), ⟨hy₂, by simp⟩, rfl⟩⟩
        refine hSI_of_avoid_or_zero (ψ '' D) hS_conn (by rintro _ ⟨⟨y, u⟩, ⟨hy, _⟩, rfl⟩; simpa [ψ] using hy) ?_
        intro f; right
        rintro _ ⟨⟨y, u⟩, ⟨hy, hu0⟩, rfl⟩ h0
        obtain ⟨j, hj⟩ := (hroot_iff f y hy _).mp h0
        rcases hpart ⟨f, j⟩ with hmem_lo | hmem_hi
        · have hle := hlo_ge ⟨f, j⟩ hmem_lo y hy
          have hu' : 0 < u := hu0
          linarith
        · rw [hhi] at hmem_hi; exact Finset.notMem_empty _ hmem_hi
    · rw [Finset.not_nonempty_iff_eq_empty] at hlo
      by_cases hhi : Lhi.Nonempty
      · -- Unbounded bottom band `(-∞, ξ idx_hi y)`!
        obtain ⟨idx_hi, hhi_mem, hhi_min⟩ := Finset.exists_min_image Lhi (fun idx => ξ idx y₁) hhi
        have hhi_gt : x₁ < ξ idx_hi y₁ := (Finset.mem_filter.mp hhi_mem).2
        have hhi_le : ∀ idx ∈ Lhi, ∀ y ∈ C, ξ idx_hi y ≤ ξ idx y := by
          intro idx hidx y hy
          rcases htrich idx_hi.1 idx.1 idx_hi.2 idx.2 with heq | hlt | hgt
          · exact (heq y hy).le
          · exact (hlt y hy).le
          · exfalso; linarith [hgt y₁ hy₁, hhi_min idx hidx]
        let ψ : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ) := fun p => Fin.cons (ξ idx_hi p.1 - p.2) p.1
        let D : Set ((Fin m → ℝ) × ℝ) := C ×ˢ Set.Ioi (0 : ℝ)
        have hD_conn : IsConnected D := hC.prod isConnected_Ioi
        have hψ_cont : ContinuousOn ψ D := by
          rw [continuousOn_pi]
          intro i
          refine Fin.cases ?_ ?_ i
          · simp only [ψ, Fin.cons_zero]
            exact ((hξ_cont idx_hi).comp continuous_fst.continuousOn (fun p hp => hp.1)).sub
              continuous_snd.continuousOn
          · intro j
            simp only [ψ, Fin.cons_succ]
            exact ((continuous_apply j).comp continuous_fst).continuousOn
        have hS_conn : IsConnected (ψ '' D) := hD_conn.image _ hψ_cont
        refine ⟨ψ '' D, ξ idx_hi y₂ - 1, hS_conn, ?_,
          ⟨(y₁, ξ idx_hi y₁ - x₁), ⟨hy₁, by simpa using sub_pos.mpr hhi_gt⟩, by simp [ψ]⟩,
          ⟨(y₂, 1), ⟨hy₂, by simp⟩, rfl⟩⟩
        refine hSI_of_avoid_or_zero (ψ '' D) hS_conn (by rintro _ ⟨⟨y, u⟩, ⟨hy, _⟩, rfl⟩; simpa [ψ] using hy) ?_
        intro f; right
        rintro _ ⟨⟨y, u⟩, ⟨hy, hu0⟩, rfl⟩ h0
        obtain ⟨j, hj⟩ := (hroot_iff f y hy _).mp h0
        rcases hpart ⟨f, j⟩ with hmem_lo | hmem_hi
        · rw [hlo] at hmem_lo; exact Finset.notMem_empty _ hmem_lo
        · have hge := hhi_le ⟨f, j⟩ hmem_hi y hy
          have hu' : 0 < u := hu0
          linarith
      · -- No real roots at all (`C × ℝ`)!
        rw [Finset.not_nonempty_iff_eq_empty] at hhi
        let ψ : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ) := fun p => Fin.cons p.2 p.1
        let D : Set ((Fin m → ℝ) × ℝ) := C ×ˢ Set.univ
        have hD_conn : IsConnected D := hC.prod isConnected_univ
        have hψ_cont : ContinuousOn ψ D := by
          rw [continuousOn_pi]
          intro i
          refine Fin.cases ?_ ?_ i
          · simp only [ψ, Fin.cons_zero]; exact continuous_snd.continuousOn
          · intro j; simp only [ψ, Fin.cons_succ]
            exact ((continuous_apply j).comp continuous_fst).continuousOn
        have hS_conn : IsConnected (ψ '' D) := hD_conn.image _ hψ_cont
        refine ⟨ψ '' D, x₁, hS_conn, ?_,
          ⟨(y₁, x₁), ⟨hy₁, Set.mem_univ _⟩, rfl⟩,
          ⟨(y₂, x₁), ⟨hy₂, Set.mem_univ _⟩, rfl⟩⟩
        refine hSI_of_avoid_or_zero (ψ '' D) hS_conn (by rintro _ ⟨⟨y, u⟩, ⟨hy, _⟩, rfl⟩; simpa [ψ] using hy) ?_
        intro f; right
        rintro _ ⟨⟨y, u⟩, ⟨hy, _⟩, rfl⟩ h0
        obtain ⟨j, _⟩ := (hroot_iff f y hy u).mp h0
        rcases hpart ⟨f, j⟩ with hmem_lo | hmem_hi
        · rw [hlo] at hmem_lo; exact Finset.notMem_empty _ hmem_lo
        · rw [hhi] at hmem_hi; exact Finset.notMem_empty _ hmem_hi

/-- Iterated `n`-step projection from `Fin (n + 1)` down to `Fin 1` (eliminating `0 .. n-1`, leaving `Fin.last n`). -/
noncomputable def projIter : ∀ (n : ℕ),
    Finset (MvPolynomial (Fin (n + 1)) ℤ) → Finset (MvPolynomial (Fin 1) ℤ)
  | 0, ℱ => ℱ
  | n + 1, ℱ => projIter n (projStep ℱ)

def iterD : ℕ → ℕ → ℕ
  | 0, D => D
  | n + 1, D => iterD n (2 * D * D)

def iterH : ℕ → ℕ → ℕ → ℕ
  | 0, _, H => H
  | n + 1, D, H => iterH n (2 * D * D) ((2 * D * D * H) ^ (2 * D))

lemma iterD_pos : ∀ n D, 1 ≤ D → 1 ≤ iterD n D
  | 0, _, hD => hD
  | n + 1, D, hD => iterD_pos n (2 * D * D) (Nat.mul_pos (Nat.mul_pos (by decide) hD) hD)

lemma iterH_pos : ∀ n D H, 1 ≤ D → 1 ≤ H → 1 ≤ iterH n D H
  | 0, _, _, _, hH => hH
  | n + 1, D, H, hD, hH =>
    iterH_pos n (2 * D * D) ((2 * D * D * H) ^ (2 * D))
      (Nat.mul_pos (Nat.mul_pos (by decide) hD) hD)
      (Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hD) hD) hH))

lemma projIter_bounds : ∀ (n D H : ℕ) (_ : 1 ≤ D) (_ : 1 ≤ H)
    (ℱ : Finset (MvPolynomial (Fin (n + 1)) ℤ)),
    (∀ f ∈ ℱ, f.totalDegree ≤ D ∧ mvL1 f ≤ H) →
    ∀ g ∈ projIter n ℱ, g.totalDegree ≤ iterD n D ∧ mvL1 g ≤ iterH n D H
  | 0, _, _, _, _, _, hℱ => hℱ
  | n + 1, D, H, hD, hH, ℱ, hℱ =>
    projIter_bounds n (2 * D * D) ((2 * D * D * H) ^ (2 * D))
      (Nat.mul_pos (Nat.mul_pos (by decide) hD) hD)
      (Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hD) hD) hH))
      (projStep ℱ) (projStep_bounds hD hH hℱ)

lemma fin_cons_snoc_tail {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    Fin.cons (α := fun _ => ℝ) (x 0) (Fin.snoc (α := fun _ => ℝ) (Fin.tail x) t) =
      Fin.snoc (α := fun _ => ℝ) x t := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [Fin.cons_zero]
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
  · intro j
    rw [Fin.cons_succ]
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
    · intro k
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.tail]

/-- Multi-step CAD existential lifting: from a connected sign-invariant set `C ⊆ (Fin 1 → ℝ)` for
`projIter n ℱ` containing `t₁` and `t₂`, any point `Fin.snoc x₁ t₁` lifts to a connected
sign-invariant cell `S` containing `Fin.snoc x₁ t₁` and `Fin.snoc x₂ t₂` for some `x₂ : Fin n → ℝ`. -/
theorem cad_lift_iter : ∀ (n : ℕ) (ℱ : Finset (MvPolynomial (Fin (n + 1)) ℤ))
    (C : Set (Fin 1 → ℝ)) (_ : IsConnected C) (_ : SignInvariant C (projIter n ℱ))
    (t₁ t₂ : ℝ) (_ : (fun _ : Fin 1 => t₁) ∈ C) (_ : (fun _ : Fin 1 => t₂) ∈ C)
    (x₁ : Fin n → ℝ),
    ∃ (S : Set (Fin (n + 1) → ℝ)) (x₂ : Fin n → ℝ),
      IsConnected S ∧ SignInvariant S ℱ ∧ Fin.snoc x₁ t₁ ∈ S ∧ Fin.snoc x₂ t₂ ∈ S
  | 0, ℱ, C, hC, hSI, t₁, t₂, ht₁, ht₂, x₁ => by
    refine ⟨C, x₁, hC, hSI, ?_, ?_⟩
    · have h1 : Fin.snoc x₁ t₁ = fun _ : Fin 1 => t₁ := by
        funext i; fin_cases i; simp [Fin.snoc]
      rwa [h1]
    · have h2 : Fin.snoc x₁ t₂ = fun _ : Fin 1 => t₂ := by
        funext i; fin_cases i; simp [Fin.snoc]
      rwa [h2]
  | n + 1, ℱ, C, hC, hSI, t₁, t₂, ht₁, ht₂, x₁ => by
    obtain ⟨S', x₂_tail, hS'_conn, hS'_SI, hy₁, hy₂⟩ :=
      cad_lift_iter n (projStep ℱ) C hC hSI t₁ t₂ ht₁ ht₂ (Fin.tail x₁)
    obtain ⟨S, x₂_head, hS_conn, hS_SI, hmem₁, hmem₂⟩ :=
      cad_lift_one_step hS'_conn hS'_SI hy₁ hy₂ (x₁ 0)
    refine ⟨S, Fin.cons (α := fun _ => ℝ) x₂_head x₂_tail, hS_conn, hS_SI, ?_, ?_⟩
    · have h1 : Fin.cons (α := fun _ => ℝ) (x₁ 0) (Fin.snoc (α := fun _ => ℝ) (Fin.tail x₁) t₁) =
          Fin.snoc (α := fun _ => ℝ) x₁ t₁ := fin_cons_snoc_tail x₁ t₁
      rwa [← h1]
    · have htail : Fin.tail (Fin.cons (α := fun _ => ℝ) x₂_head x₂_tail) = x₂_tail := by
        funext i; simp [Fin.tail, Fin.cons_succ]
      have hhead : Fin.cons (α := fun _ => ℝ) x₂_head x₂_tail 0 = x₂_head := rfl
      have h2 := fin_cons_snoc_tail (Fin.cons (α := fun _ => ℝ) x₂_head x₂_tail) t₂
      rw [hhead, htail] at h2
      rwa [← h2]

/-! ### Part 4: Cauchy positive root lower bound, Primrec construction, and Main Theorem -/

/-- Cauchy positive root lower bound for a nonzero `g : MvPolynomial (Fin 1) ℤ`:
if `0 < μ` and `evalMvReal (fun _ => μ) g = 0`, then `1 / ((mvL1 g + 1 : ℕ) : ℝ) < μ`. -/
lemma cauchy_pos_root_lower_bound {g : MvPolynomial (Fin 1) ℤ} (hg0 : g ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) (hroot : evalMvReal (fun _ => μ) g = 0) :
    1 / ((mvL1 g + 1 : ℕ) : ℝ) < μ := by
  classical
  have hsupp_ne : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0
  let degs : Finset ℕ := g.support.image (fun m => m 0)
  have hdegs_ne : degs.Nonempty := hsupp_ne.image _
  set k₀ : ℕ := degs.min' hdegs_ne
  have hk₀_mem : k₀ ∈ degs := Finset.min'_mem degs hdegs_ne
  have hm_eq_single : ∀ m : Fin 1 →₀ ℕ, m = Finsupp.single 0 (m 0) := by
    intro m; refine Finsupp.ext fun i => ?_; fin_cases i; simp
  set m₀ : Fin 1 →₀ ℕ := Finsupp.single 0 k₀
  have hm₀_supp : m₀ ∈ g.support := by
    rcases Finset.mem_image.mp hk₀_mem with ⟨m, hm, hmk⟩
    have : m = m₀ := by rw [hm_eq_single m, hmk]
    rwa [← this]
  have hc₀_ne : MvPolynomial.coeff m₀ g ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_supp
  have hc₀_pos : 1 ≤ (MvPolynomial.coeff m₀ g).natAbs := Int.natAbs_pos.mpr hc₀_ne
  have hl1_pos : 1 ≤ mvL1 g := by
    unfold mvL1
    calc 1 ≤ (MvPolynomial.coeff m₀ g).natAbs := hc₀_pos
      _ ≤ ∑ m ∈ g.support, (MvPolynomial.coeff m g).natAbs :=
          Finset.single_le_sum (f := fun m => (MvPolynomial.coeff m g).natAbs)
            (fun _ _ => Nat.zero_le _) hm₀_supp
  by_cases hμ1 : 1 ≤ μ
  · have hden : (2 : ℝ) ≤ ((mvL1 g + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ mvL1 g + 1 by omega)
    have hlt1 : 1 / ((mvL1 g + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  · push Not at hμ1
    have hge_k₀ : ∀ m ∈ g.support, k₀ ≤ m 0 := fun m hm =>
      Finset.min'_le degs (m 0) (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    -- Express `evalMvReal (fun _ => μ) g = μ ^ k₀ * ∑ m ∈ g.support, ((MvPolynomial.coeff m g : ℤ) : ℝ) * μ ^ (m 0 - k₀)`
    have heval_sum : evalMvReal (fun _ => μ) g =
        ∑ m ∈ g.support, ((MvPolynomial.coeff m g : ℤ) : ℝ) * μ ^ (m 0) := by
      unfold evalMvReal
      rw [MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Int.coe_castRingHom]
      congr 1
      simp
    have hfactor : ∑ m ∈ g.support, ((MvPolynomial.coeff m g : ℤ) : ℝ) * μ ^ (m 0 - k₀) = 0 := by
      have hmul : μ ^ k₀ * ∑ m ∈ g.support, ((MvPolynomial.coeff m g : ℤ) : ℝ) * μ ^ (m 0 - k₀) = 0 := by
        rw [Finset.mul_sum, ← hroot, heval_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hadd : k₀ + (m 0 - k₀) = m 0 := Nat.add_sub_of_le (hge_k₀ m hm)
        calc μ ^ k₀ * (((MvPolynomial.coeff m g : ℤ) : ℝ) * μ ^ (m 0 - k₀))
            = ((MvPolynomial.coeff m g : ℤ) : ℝ) * (μ ^ k₀ * μ ^ (m 0 - k₀)) := by ring
          _ = ((MvPolynomial.coeff m g : ℤ) : ℝ) * μ ^ (k₀ + (m 0 - k₀)) := by rw [← pow_add]
          _ = ((MvPolynomial.coeff m g : ℤ) : ℝ) * μ ^ (m 0) := by rw [hadd]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k₀ (ne_of_gt hμ))
    rw [← Finset.add_sum_erase _ _ hm₀_supp] at hfactor
    have hm₀_deg : m₀ 0 = k₀ := by simp [m₀]
    rw [hm₀_deg, Nat.sub_self, pow_zero, mul_one] at hfactor
    have hc₀_eq : ((MvPolynomial.coeff m₀ g : ℤ) : ℝ) =
        -(∑ m ∈ g.support.erase m₀, ((MvPolynomial.coeff m g : ℤ) : ℝ) * μ ^ (m 0 - k₀)) := by
      linarith
    have hbound : (1 : ℝ) ≤ μ * (mvL1 g : ℝ) := by
      have h1 : (1 : ℝ) ≤ |((MvPolynomial.coeff m₀ g : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hc₀_pos
      have h2 : |((MvPolynomial.coeff m₀ g : ℤ) : ℝ)| ≤
          ∑ m ∈ g.support.erase m₀, |((MvPolynomial.coeff m g : ℤ) : ℝ)| * μ ^ (m 0 - k₀) := by
        rw [hc₀_eq, abs_neg]
        calc |∑ m ∈ g.support.erase m₀, ((MvPolynomial.coeff m g : ℤ) : ℝ) * μ ^ (m 0 - k₀)|
            ≤ ∑ m ∈ g.support.erase m₀, |((MvPolynomial.coeff m g : ℤ) : ℝ) * μ ^ (m 0 - k₀)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ m ∈ g.support.erase m₀, |((MvPolynomial.coeff m g : ℤ) : ℝ)| * μ ^ (m 0 - k₀) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [abs_mul, abs_of_pos (pow_pos hμ _)]
      have h3 : ∑ m ∈ g.support.erase m₀, |((MvPolynomial.coeff m g : ℤ) : ℝ)| * μ ^ (m 0 - k₀) ≤
          μ * ∑ m ∈ g.support.erase m₀, |((MvPolynomial.coeff m g : ℤ) : ℝ)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
        have hmem : m ∈ g.support := (Finset.mem_erase.mp hm).2
        have hgt : k₀ < m 0 := by
          have hle := hge_k₀ m hmem
          by_contra hnot
          have heq : m 0 = k₀ := by omega
          exact hne (by rw [hm_eq_single m, heq])
        have hpow_le : μ ^ (m 0 - k₀) ≤ μ := by
          have hge1 : 1 ≤ m 0 - k₀ := by omega
          calc μ ^ (m 0 - k₀) ≤ μ ^ 1 := pow_le_pow_of_le_one hμ.le hμ1.le hge1
            _ = μ := pow_one μ
        calc |((MvPolynomial.coeff m g : ℤ) : ℝ)| * μ ^ (m 0 - k₀)
            ≤ |((MvPolynomial.coeff m g : ℤ) : ℝ)| * μ := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
          _ = μ * |((MvPolynomial.coeff m g : ℤ) : ℝ)| := mul_comm _ _
      have h4 : ∑ m ∈ g.support.erase m₀, |((MvPolynomial.coeff m g : ℤ) : ℝ)| ≤ (mvL1 g : ℝ) := by
        unfold mvL1
        rw [Nat.cast_sum]
        calc ∑ m ∈ g.support.erase m₀, |((MvPolynomial.coeff m g : ℤ) : ℝ)|
            ≤ ∑ m ∈ g.support, |((MvPolynomial.coeff m g : ℤ) : ℝ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ => abs_nonneg _)
          _ = ∑ m ∈ g.support, ((MvPolynomial.coeff m g).natAbs : ℝ) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_left h4 hμ.le)))
    have hden_pos : (0 : ℝ) < ((mvL1 g + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hden_pos]
    push_cast
    linarith

/-! ### Primitive recursiveness of the iterated projection bound -/

lemma primrec_pow_fn {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun r => f r ^ g r) := by
  rw [Primrec.nat_iff] at hf hg ⊢
  have h : Nat.Primrec (fun r => (Nat.unpaired fun x1 x2 => x1 ^ x2) (Nat.pair (f r) (g r))) :=
    Nat.Primrec.pow.comp (hf.pair hg)
  simpa [Nat.unpaired, Nat.unpair_pair] using h

lemma primrec_iterD : ∀ (n : ℕ) {fD : ℕ → ℕ}, Primrec fD → Primrec (fun r => iterD n (fD r))
  | 0, _, hfD => hfD
  | n + 1, fD, hfD => by
    have hnext : Primrec (fun r => 2 * fD r * fD r) :=
      Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hfD) hfD
    exact primrec_iterD n hnext

lemma primrec_iterH : ∀ (n : ℕ) {fD fH : ℕ → ℕ}, Primrec fD → Primrec fH →
    Primrec (fun r => iterH n (fD r) (fH r))
  | 0, _, _, _, hfH => hfH
  | n + 1, fD, fH, hfD, hfH => by
    have hD' : Primrec (fun r => 2 * fD r * fD r) :=
      Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hfD) hfD
    have hbase : Primrec (fun r => 2 * fD r * fD r * fH r) := Primrec.nat_mul.comp hD' hfH
    have hexp : Primrec (fun r => 2 * fD r) := Primrec.nat_mul.comp (Primrec.const 2) hfD
    have hH' : Primrec (fun r => (2 * fD r * fD r * fH r) ^ (2 * fD r)) :=
      primrec_pow_fn hbase hexp
    exact primrec_iterH n hD' hH'

/-! ### Bounding the initial 2-polynomial system and assembling `OMA.solution` -/

lemma initial_system_bounds {n r B : ℕ} (q : MvPolynomial (Fin n) ℤ)
    (hq : ∀ m ∈ q.support, (q.coeff m).natAbs ≤ B ∧ ∀ i, m i ≤ B) :
    let q' : MvPolynomial (Fin (n + 1)) ℤ := MvPolynomial.rename Fin.castSucc q
    let f₁ : MvPolynomial (Fin (n + 1)) ℤ := q' - MvPolynomial.X (Fin.last n)
    let f₂ : MvPolynomial (Fin (n + 1)) ℤ :=
      MvPolynomial.C (((r + 1 : ℕ) : ℤ) ^ 2) - ∑ i : Fin n, (MvPolynomial.X i.castSucc) ^ 2
    let D₀ : ℕ := n * B + 2
    let H₀ : ℕ := (B + 2) ^ (n + 1) + (r + 1) ^ 2 + n + 1
    f₁.totalDegree ≤ D₀ ∧ mvL1 f₁ ≤ H₀ ∧ f₂.totalDegree ≤ D₀ ∧ mvL1 f₂ ≤ H₀ := by
  classical
  intro q' f₁ f₂ D₀ H₀
  -- Bound `q.totalDegree ≤ n * B`
  have hq_deg : q.totalDegree ≤ n * B := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i : Fin n, m i ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => (hq m hm).2 i
      _ = n * B := by simp
  -- Bound `q.support.card ≤ (B + 1) ^ n`
  have hq_card : q.support.card ≤ (B + 1) ^ n := by
    let φ : (Fin n →₀ ℕ) → (Fin n → Fin (B + 1)) := fun m i =>
      if h : m i < B + 1 then ⟨m i, h⟩ else ⟨0, Nat.succ_pos B⟩
    have hφ_inj : Set.InjOn φ (q.support : Set (Fin n →₀ ℕ)) := by
      intro m₁ hm₁ m₂ hm₂ heq
      ext i
      have h1 : m₁ i < B + 1 := Nat.lt_succ_of_le ((hq m₁ hm₁).2 i)
      have h2 : m₂ i < B + 1 := Nat.lt_succ_of_le ((hq m₂ hm₂).2 i)
      have hi := congrFun heq i
      simp only [φ, dif_pos h1, dif_pos h2, Fin.mk.injEq] at hi
      exact hi
    calc q.support.card
        = (q.support.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ (Finset.univ : Finset (Fin n → Fin (B + 1))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = (B + 1) ^ n := by simp
  have hq_l1 : mvL1 q ≤ (B + 1) ^ n * B := by
    unfold mvL1
    calc ∑ m ∈ q.support, (q.coeff m).natAbs
        ≤ ∑ _m ∈ q.support, B := Finset.sum_le_sum fun m hm => (hq m hm).1
      _ = q.support.card * B := by simp
      _ ≤ (B + 1) ^ n * B := Nat.mul_le_mul_right B hq_card
  have hq'_l1 : mvL1 q' ≤ (B + 1) ^ n * B := by
    have hrepr : q' = ∑ m ∈ q.support, MvPolynomial.monomial (Finsupp.mapDomain Fin.castSucc m) (q.coeff m) := by
      dsimp [q']
      conv_lhs => rw [q.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.rename_monomial]
    rw [hrepr]
    calc mvL1 (∑ m ∈ q.support, MvPolynomial.monomial (Finsupp.mapDomain Fin.castSucc m) (q.coeff m))
        ≤ ∑ m ∈ q.support, mvL1 (MvPolynomial.monomial (Finsupp.mapDomain Fin.castSucc m) (q.coeff m)) :=
          mvL1_sum _ _
      _ = ∑ m ∈ q.support, (q.coeff m).natAbs := by
          refine Finset.sum_congr rfl fun m _ => mvL1_monomial _ _
      _ = mvL1 q := rfl
      _ ≤ (B + 1) ^ n * B := hq_l1
  have hpow_le : (B + 1) ^ n * B + 1 ≤ (B + 2) ^ (n + 1) := by
    have h1 : (B + 1) ^ n ≤ (B + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    have h2 : (B + 1) ^ n * B + 1 ≤ (B + 2) ^ n * (B + 2) := by
      have hpos : 1 ≤ (B + 2) ^ n := Nat.one_le_pow _ _ (by omega)
      nlinarith
    rwa [pow_succ]
  have hf₁_deg : f₁.totalDegree ≤ D₀ := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_rename_le Fin.castSucc q).trans (by omega)
    · rw [MvPolynomial.totalDegree_X]; omega
  have hf₁_l1 : mvL1 f₁ ≤ H₀ := by
    calc mvL1 f₁ ≤ mvL1 q' + mvL1 (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℤ) :=
          mvL1_sub _ _
      _ ≤ (B + 1) ^ n * B + 1 := by rw [mvL1_X]; exact Nat.add_le_add_right hq'_l1 1
      _ ≤ (B + 2) ^ (n + 1) := hpow_le
      _ ≤ H₀ := by omega
  have hf₂_deg : f₂.totalDegree ≤ D₀ := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; omega
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro i _
      calc ((MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ) ^ 2).totalDegree
          ≤ 2 * (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ).totalDegree :=
            MvPolynomial.totalDegree_pow _ 2
        _ = 2 := by rw [MvPolynomial.totalDegree_X]
        _ ≤ D₀ := by omega
  have hf₂_l1 : mvL1 f₂ ≤ H₀ := by
    have hsq_l1 : ∀ i : Fin n, mvL1 ((MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ) ^ 2) ≤ 1 := by
      intro i
      rw [sq]
      calc mvL1 (MvPolynomial.X i.castSucc * MvPolynomial.X i.castSucc)
          ≤ mvL1 (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ) *
            mvL1 (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ) := mvL1_mul _ _
        _ = 1 := by rw [mvL1_X, mul_one]
    calc mvL1 f₂
        ≤ mvL1 (MvPolynomial.C (((r + 1 : ℕ) : ℤ) ^ 2) : MvPolynomial (Fin (n + 1)) ℤ) +
          mvL1 (∑ i : Fin n, (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ) ^ 2) :=
          mvL1_sub _ _
      _ ≤ (r + 1) ^ 2 + ∑ i : Fin n, mvL1 ((MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ) ^ 2) := by
          rw [mvL1_C]
          have habs : ((((r + 1 : ℕ) : ℤ) ^ 2)).natAbs = (r + 1) ^ 2 := by
            rw [← Nat.cast_pow, Int.natAbs_natCast]
          rw [habs]
          exact Nat.add_le_add_left (mvL1_sum _ _) _
      _ ≤ (r + 1) ^ 2 + ∑ _i : Fin n, 1 := Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hsq_l1 i) _
      _ = (r + 1) ^ 2 + n := by simp
      _ ≤ H₀ := by omega
  exact ⟨hf₁_deg, hf₁_l1, hf₂_deg, hf₂_l1⟩

/-- Main theorem proving `OMA.R_mo_495145_R1_H2_R1.H2`. -/
theorem main_H2 : OMA.R_mo_495145_R1_H2_R1.H2 := by
  classical
  intro n b hb
  let D₀ : ℕ → ℕ := fun r => n * b r + 2
  let H₀ : ℕ → ℕ := fun r => (b r + 2) ^ (n + 1) + (r + 1) ^ 2 + n + 1
  let h : ℕ → ℕ := fun r => iterH n (D₀ r) (H₀ r) + 2
  have hb' : Primrec b := Primrec.nat_iff.mpr hb
  have hD₀_prim : Primrec D₀ :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const n) hb') (Primrec.const 2)
  have hH₀_prim : Primrec H₀ := by
    have h1 : Primrec (fun r => (b r + 2) ^ (n + 1)) :=
      primrec_pow_fn (Primrec.nat_add.comp hb' (Primrec.const 2)) (Primrec.const (n + 1))
    have h2 : Primrec (fun r => (r + 1) ^ 2) :=
      primrec_pow_fn (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 2)
    exact Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp h1 h2) (Primrec.const n)) (Primrec.const 1)
  have hh_prim : Nat.Primrec h :=
    Primrec.nat_iff.mp (Primrec.nat_add.comp (primrec_iterH n hD₀_prim hH₀_prim) (Primrec.const 2))
  refine ⟨h, hh_prim, fun r => by dsimp [h]; omega, ?_⟩
  intro r q hq_bound hq_pos
  -- Compactness on closed ball of radius `r + 1` in `EuclideanSpace ℝ (Fin n)`
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 ((r : ℝ) + 1)
  have hB_compact : IsCompact B := isCompact_closedBall 0 ((r : ℝ) + 1)
  have hB_nonempty : B.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  let qEval : EuclideanSpace ℝ (Fin n) → ℝ := fun x => q.eval₂ (Int.castRingHom ℝ) (fun i => x i)
  have hqEval_cont : Continuous qEval := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (fun i : Fin n => x i)) :=
      continuous_pi fun i => EuclideanSpace.proj i |>.continuous
    exact (evalMvReal_continuous q).comp h1
  obtain ⟨x_star, hx_star_B, hx_star_min⟩ := hB_compact.exists_isMinOn hB_nonempty hqEval_cont.continuousOn
  set μ : ℝ := qEval x_star
  have hx_star_norm : ‖x_star‖ ≤ (r : ℝ) + 1 := by simpa [B, Metric.mem_closedBall] using hx_star_B
  have hμ_pos : 0 < μ := hq_pos x_star hx_star_norm
  -- Construct the 2-polynomial system `ℱ` in `MvPolynomial (Fin (n + 1)) ℤ`
  let f₁ : MvPolynomial (Fin (n + 1)) ℤ := MvPolynomial.rename Fin.castSucc q - MvPolynomial.X (Fin.last n)
  let f₂ : MvPolynomial (Fin (n + 1)) ℤ :=
    MvPolynomial.C (((r + 1 : ℕ) : ℤ) ^ 2) - ∑ i : Fin n, (MvPolynomial.X i.castSucc) ^ 2
  let ℱ : Finset (MvPolynomial (Fin (n + 1)) ℤ) := {f₁, f₂}
  have hbounds := initial_system_bounds (r := r) q hq_bound
  have hℱ_bounds : ∀ f ∈ ℱ, f.totalDegree ≤ D₀ r ∧ mvL1 f ≤ H₀ r := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact ⟨hbounds.1, hbounds.2.1⟩
    · rw [Finset.mem_singleton.mp hf']
      exact ⟨hbounds.2.2.1, hbounds.2.2.2⟩
  have hD₀_pos : 1 ≤ D₀ r := by dsimp [D₀]; omega
  have hH₀_pos : 1 ≤ H₀ r := by dsimp [H₀]; omega
  have hproj_bounds := projIter_bounds n (D₀ r) (H₀ r) hD₀_pos hH₀_pos ℱ hℱ_bounds
  -- Helper: evaluate `f₁` and `f₂` at `Fin.snoc v t`
  have heval_f₁ : ∀ (v : Fin n → ℝ) (t : ℝ),
      evalMvReal (Fin.snoc v t) f₁ = q.eval₂ (Int.castRingHom ℝ) v - t := by
    intro v t
    simp only [f₁, evalMvReal, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, Fin.snoc_last]
    congr 1
    rw [MvPolynomial.eval₂_rename]
    congr 1
    funext i
    simp [Fin.snoc_castSucc]
  have heval_f₂ : ∀ (v : Fin n → ℝ) (t : ℝ),
      evalMvReal (Fin.snoc v t) f₂ = ((r : ℝ) + 1) ^ 2 - ∑ i : Fin n, (v i) ^ 2 := by
    intro v t
    simp only [f₂, evalMvReal, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Fin.snoc_castSucc, Int.coe_castRingHom]
    push_cast
    rfl
  -- Show there MUST exist a nonzero `g ∈ projIter n ℱ` vanishing at `μ`!
  have hex_root : ∃ g ∈ projIter n ℱ, g ≠ 0 ∧ evalMvReal (fun _ => μ) g = 0 := by
    by_contra hno
    push Not at hno
    let Gnz : Finset (MvPolynomial (Fin 1) ℤ) := (projIter n ℱ).filter (fun g => g ≠ 0)
    -- For each `g ∈ Gnz`, `t ↦ evalMvReal (fun _ => t) g` is nonzero at `μ`, hence nonzero on a ball around `μ`
    have hball_g : ∀ g ∈ Gnz, ∃ δ > 0, ∀ t : ℝ, |t - μ| < δ → evalMvReal (fun _ => t) g ≠ 0 := by
      intro g hg
      have hg_mem : g ∈ projIter n ℱ := (Finset.mem_filter.mp hg).1
      have hg_ne : g ≠ 0 := (Finset.mem_filter.mp hg).2
      have hnz : evalMvReal (fun _ => μ) g ≠ 0 := hno g hg_mem hg_ne
      have hcont : Continuous (fun t : ℝ => evalMvReal (fun _ => t) g) :=
        (evalMvReal_continuous g).comp (continuous_pi fun _ => continuous_id)
      have hopen : IsOpen {t : ℝ | evalMvReal (fun _ => t) g ≠ 0} :=
        isOpen_ne.preimage hcont
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen μ hnz
      exact ⟨δ, hδ, fun t ht => hsub (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩
    -- Take the minimum `δ` over `Gnz` (or `1` if `Gnz` is empty)
    have hδ_ex : ∃ δ > 0, ∀ g ∈ Gnz, ∀ t : ℝ, |t - μ| < δ → evalMvReal (fun _ => t) g ≠ 0 := by
      by_cases hGne : Gnz.Nonempty
      · choose δg hδg_pos hδg_spec using fun (g : Gnz) => hball_g g.1 g.2
        let Δs : Finset ℝ := Finset.univ.image δg
        have hΔne : Δs.Nonempty := (Finset.univ_nonempty_iff.mpr hGne.to_subtype).image _
        set δ := Δs.min' hΔne
        have hδpos : 0 < δ := by
          rcases Finset.mem_image.mp (Finset.min'_mem Δs hΔne) with ⟨g, _, hgeq⟩
          change 0 < Δs.min' hΔne
          rw [← hgeq]
          exact hδg_pos g
        refine ⟨δ, hδpos, fun g hg t ht => ?_⟩
        have hle : δ ≤ δg ⟨g, hg⟩ := Finset.min'_le Δs _ (Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩)
        exact hδg_spec ⟨g, hg⟩ t (ht.trans_le hle)
      · rw [Finset.not_nonempty_iff_eq_empty] at hGne
        exact ⟨1, zero_lt_one, fun g hg => by rw [hGne] at hg; exact (Finset.notMem_empty g hg).elim⟩
    obtain ⟨δ, hδ, hδ_nz⟩ := hδ_ex
    -- Connected set `C = (fun t _ => t) '' Ioo (μ - δ) (μ + δ)` is `SignInvariant` for `projIter n ℱ`!
    let I : Set ℝ := Set.Ioo (μ - δ) (μ + δ)
    let C : Set (Fin 1 → ℝ) := (fun t : ℝ => fun _ : Fin 1 => t) '' I
    have hC_conn : IsConnected C :=
      (isConnected_Ioo (by linarith)).image _ (continuous_pi fun _ => continuous_id).continuousOn
    have hC_SI : SignInvariant C (projIter n ℱ) := by
      intro g hg
      by_cases hg0 : g = 0
      · right; left; intro y _; subst hg0; simp [evalMvReal]
      · have hne : ∀ y ∈ C, evalMvReal y g ≠ 0 := by
          rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
          exact hδ_nz g (Finset.mem_filter.mpr ⟨hg, hg0⟩) t (abs_lt.mpr ⟨by linarith, by linarith⟩)
        rcases signInvariant_single_of_connected_ne_zero hC_conn g hne with hneg | hpos
        · left; exact hneg
        · right; right; exact hpos
    have hμ_mem : (fun _ : Fin 1 => μ) ∈ C := ⟨μ, ⟨by linarith, by linarith⟩, rfl⟩
    have ht₂_mem : (fun _ : Fin 1 => μ - δ / 2) ∈ C := ⟨μ - δ / 2, ⟨by linarith, by linarith⟩, rfl⟩
    -- Lift `x_star` from `t₁ = μ` to `t₂ = μ - δ / 2`!
    obtain ⟨S, x₂, hS_conn, hS_SI, hp₁, hp₂⟩ :=
      cad_lift_iter n ℱ C hC_conn hC_SI μ (μ - δ / 2) hμ_mem ht₂_mem (fun i => x_star i)
    -- At `p₁ = Fin.snoc x_star μ`, `f₁(p₁) = 0` and `f₂(p₁) ≥ 0`
    have hf₁_p₁ : evalMvReal (Fin.snoc (fun i => x_star i) μ) f₁ = 0 := by
      rw [heval_f₁]; exact sub_self μ
    have hf₂_p₁ : 0 ≤ evalMvReal (Fin.snoc (fun i => x_star i) μ) f₂ := by
      rw [heval_f₂]
      have hnsq : ∑ i : Fin n, (x_star i) ^ 2 = ‖x_star‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hnsq]
      have h1 : 0 ≤ ‖x_star‖ := norm_nonneg _
      have h2 : 0 ≤ (r : ℝ) + 1 := by positivity
      nlinarith
    -- By `SignInvariant S ℱ`, `f₁(p₂) = 0` and `f₂(p₂) ≥ 0`!
    have hf₁_p₂ : evalMvReal (Fin.snoc x₂ (μ - δ / 2)) f₁ = 0 := by
      rcases hS_SI f₁ (Finset.mem_insert_self _ _) with hneg | hzero | hpos
      · linarith [hneg _ hp₁]
      · exact hzero _ hp₂
      · linarith [hpos _ hp₁]
    have hf₂_p₂ : 0 ≤ evalMvReal (Fin.snoc x₂ (μ - δ / 2)) f₂ := by
      rcases hS_SI f₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with hneg | hzero | hpos
      · linarith [hneg _ hp₁]
      · exact (hzero _ hp₂).ge
      · exact (hpos _ hp₂).le
    -- Construct `x₂_euc : EuclideanSpace ℝ (Fin n)` with `‖x₂_euc‖ ≤ r + 1` and `qEval x₂_euc = μ - δ / 2 < μ`!
    let x₂_euc : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x₂
    have hx₂_B : x₂_euc ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [heval_f₂] at hf₂_p₂
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin n, ‖x₂_euc i‖ ^ 2 ≤ ((r : ℝ) + 1) ^ 2 := by
        have heq : ∑ i : Fin n, ‖x₂_euc i‖ ^ 2 = ∑ i : Fin n, (x₂ i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
        linarith
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩)
    have hmin_le : μ ≤ qEval x₂_euc := hx_star_min hx₂_B
    have hq_x₂ : qEval x₂_euc = μ - δ / 2 := by
      rw [heval_f₁] at hf₁_p₂
      change q.eval₂ (Int.castRingHom ℝ) x₂ = μ - δ / 2
      linarith
    linarith
  obtain ⟨g, hg_mem, hg_ne, hg_root⟩ := hex_root
  have hlow : 1 / ((mvL1 g + 1 : ℕ) : ℝ) < μ := cauchy_pos_root_lower_bound hg_ne hμ_pos hg_root
  have hl1_le : mvL1 g + 1 ≤ h r := by
    have := (hproj_bounds g hg_mem).2
    dsimp [h]
    omega
  have h1 : 1 / (h r : ℝ) ≤ 1 / ((mvL1 g + 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl1_le)
  intro x hx
  have hxB : x ∈ B := by simpa [B, Metric.mem_closedBall] using hx
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlow (hx_star_min hxB))

end MO495145Proof

theorem OMA.solution : OMA.R_mo_495145_R1_H2_R1.H2 :=
  MO495145Proof.main_H2
