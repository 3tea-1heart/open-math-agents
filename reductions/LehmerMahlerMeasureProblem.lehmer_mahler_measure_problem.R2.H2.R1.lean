import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R2
import Mathlib

-- Reduction LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R2.H2.R1
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371618
-- The parent gap_iff_count is used in both directions.

/-!
# A one-step extension criterion for Graeffe iteration

Our convention keeps the sign produced by f(X)f(-X).
Contraction discards odd coefficients and halves the even indices.
At scale r put d = 2^r and J = r+k+2. Use polynomials of degree at most d.
If the coefficient one-norm at time J is less than 4^d, must it remain
strictly below 4^d at time J+1? The first endpoint already bounds every
input coefficient, so the check at each scale is finite. No assumptions
on factorization or roots are involved.

For fixed k we prove that success at arbitrarily large scales is equivalent
to M(p)^(2^(k+2)) ≥ 4 whenever M(p) > 1. This in turn forces success at
every scale with the very same k. Existence of a uniform k remains open.
-/

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R2_H2_R1

open Polynomial LehmerMahlerMeasureProblem
open OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R2
open scoped Polynomial

/-- Over the complex numbers the product is expanded from a polynomial
with squared Mahler measure. The linear case replaces each root by its square. -/
lemma pair_factor (p : ℂ[X]) :
    ∃ q : ℂ[X], expand ℂ 2 q = p * p.comp (-X) ∧ q.mahlerMeasure = p.mahlerMeasure ^ 2 := by
  have hp := IsAlgClosed.splits p
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨C (z ^ 2), by simp [pow_two], by rw [mahlerMeasure_const, mahlerMeasure_const, norm_pow]⟩
    · refine ⟨C (-1) * (X - C (z ^ 2)), ?_, ?_⟩
      · simp only [map_mul, expand_C, map_sub, expand_X, add_comp, X_comp, C_comp,
          map_pow, map_neg, map_one]
        ring
      · rw [mahlerMeasure_mul, mahlerMeasure_const, mahlerMeasure_X_sub_C,
          mahlerMeasure_X_add_C, norm_neg, norm_one, one_mul, norm_pow]
        rcases le_total ‖z‖ 1 with h | h
        · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) h)]
        · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  | one => exact ⟨1, by simp, by simp⟩
  | mul p q _ _ ihp ihq =>
    obtain ⟨u, hu, hmu⟩ := ihp
    obtain ⟨v, hv, hmv⟩ := ihq
    refine ⟨u * v, ?_, ?_⟩
    · rw [map_mul, hu, hv, mul_comp]
      ring
    · rw [mahlerMeasure_mul, hmu, hmv, mahlerMeasure_mul, mul_pow]

/-- The integral iteration, including its exact degree. -/
def H1 : Prop :=
  let G := fun p : ℤ[X] => contract 2 (p * p.comp (-X))
  ∀ (p : ℤ[X]) (n : ℕ), (G^[n] p).natDegree = p.natDegree ∧
    mahlerMeasureZ (G^[n] p) = mahlerMeasureZ p ^ (2 ^ n)

theorem H1_holds : H1 := by
  unfold H1
  intro G p n
  have one (f : ℤ[X]) :
      (G f).natDegree = f.natDegree ∧ mahlerMeasureZ (G f) = mahlerMeasureZ f ^ 2 := by
    let φ := Int.castRingHom ℂ
    let P := f.map φ
    obtain ⟨q, hq, hm⟩ := pair_factor P
    have he : (G f).map φ = q := by
      unfold G
      rw [map_contract (by decide : 2 ≠ 0), Polynomial.map_mul, map_comp, Polynomial.map_neg,
        map_X, ← show expand ℂ 2 q = f.map φ * (f.map φ).comp (-X) from hq,
        contract_expand _ (by decide)]
    refine ⟨?_, ?_⟩
    · rw [← natDegree_map_eq_of_injective φ.injective_int (p := G f), he,
        ← natDegree_map_eq_of_injective φ.injective_int (p := f)]
      by_cases h : P = 0
      · have hq0 : q = 0 := (expand_injective (R := ℂ) (by decide : 0 < 2))
          (by rw [hq, h, zero_mul, map_zero])
        change q.natDegree = P.natDegree
        rw [hq0, h]
      · have ht := congrArg natDegree hq
        rw [natDegree_expand, natDegree_mul h (mt comp_neg_X_eq_zero_iff.mp h),
          natDegree_comp, natDegree_neg, natDegree_X, mul_one] at ht
        change q.natDegree = P.natDegree
        omega
    · rw [measure_eq, measure_eq, he]
      exact hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hd, hm⟩ := one (G^[n] p)
    rw [hd, hm, ih.1, ih.2, pow_succ 2 n, pow_mul]
    exact ⟨rfl, rfl⟩

lemma coeff_bound (p : ℤ[X]) (i : ℕ) :
    (|p.coeff i| : ℝ) ≤ (p.natDegree.choose i : ℝ) * mahlerMeasureZ p := by
  have h := norm_coeff_le_choose_mul_mahlerMeasure i (p.map (Int.castRingHom ℂ))
  rw [natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int, coeff_map,
    ← measure_eq] at h
  simpa using h

/-- The coefficient one-norm bounds Mahler measure with a loss depending
on the actual degree, even when the test allows a much larger degree. -/
lemma mass_bounds (p : ℤ[X]) :
    mahlerMeasureZ p ≤ ((∑ i ∈ p.support, |p.coeff i| : ℤ) : ℝ) ∧
    ((∑ i ∈ p.support, |p.coeff i| : ℤ) : ℝ) ≤
      2 ^ p.natDegree * mahlerMeasureZ p := by
  push_cast
  constructor
  · rw [measure_eq]
    refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
    unfold Polynomial.sum
    rw [support_map_of_injective _ (Int.castRingHom ℂ).injective_int]
    apply Finset.sum_le_sum
    intro i _
    simp
  · have h0 : 0 ≤ mahlerMeasureZ p := by
      rw [measure_eq]
      exact mahlerMeasure_nonneg _
    have hs : p.support ⊆ Finset.range (p.natDegree + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hi)))
    calc
      _ ≤ ∑ i ∈ p.support, (p.natDegree.choose i : ℝ) * mahlerMeasureZ p :=
        Finset.sum_le_sum fun i _ => coeff_bound p i
      _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), (p.natDegree.choose i : ℝ) * mahlerMeasureZ p :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; simp

lemma iter_bounds (hs : H1) (p : ℤ[X]) (j : ℕ) :
    let G := fun p : ℤ[X] => contract 2 (p * p.comp (-X))
    let L := fun q : ℤ[X] => ∑ i ∈ q.support, |q.coeff i|
    mahlerMeasureZ p ^ (2 ^ j) ≤ (L (G^[j] p) : ℝ) ∧
      (L (G^[j] p) : ℝ) ≤ 2 ^ p.natDegree * mahlerMeasureZ p ^ (2 ^ j) := by
  intro G L
  have h := mass_bounds (G^[j] p)
  rw [(hs p j).1, (hs p j).2] at h
  exact h

/-- The open test, entirely over integers. For one fixed offset k, it
need only succeed at an unbounded set of scales r. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ R : ℕ, ∃ r ≥ R,
    let d := 2 ^ r
    let J := k + 2 + r
    let G := fun p : ℤ[X] => contract 2 (p * p.comp (-X))
    let L := fun q : ℤ[X] => ∑ i ∈ q.support, |q.coeff i|
    ∀ p : ℤ[X], p.natDegree ≤ d →
      (∀ i ≤ p.natDegree, |p.coeff i| < (2 : ℤ) * p.natDegree.choose i) →
      L (G^[J] p) < 4 ^ d → L (G^[J+1] p) < 4 ^ d

/-- A successful endpoint automatically certifies membership in the
finite input box. This can be reapplied after any shift in the orbit. -/
lemma renew (hs : H1) (p : ℤ[X]) (J d : ℕ) (ht : 2 * d ≤ 2 ^ J) :
    let G := fun p : ℤ[X] => contract 2 (p * p.comp (-X))
    let L := fun q : ℤ[X] => ∑ i ∈ q.support, |q.coeff i|
    L (G^[J] p) < 4 ^ d →
    ∀ i ≤ p.natDegree, |p.coeff i| < (2 : ℤ) * p.natDegree.choose i := by
  intro G L h i hi
  have hr : (L (G^[J] p) : ℝ) < 4 ^ d := by exact_mod_cast h
  have hb := (iter_bounds hs p J).1.trans_lt hr
  have hl : mahlerMeasureZ p < 2 := by
    by_contra! he
    have hu := (pow_le_pow_left₀ (by norm_num) he (2 ^ J)).trans_lt hb
    have h2 : (2 : ℝ) ^ (2 * d) ≤ 2 ^ (2 ^ J) := pow_le_pow_right₀ (by norm_num) ht
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
    exact hu.not_ge h2
  have hc : 0 < (p.natDegree.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hb' := (coeff_bound p i).trans_lt (mul_lt_mul_of_pos_left hl hc)
  rw [mul_comm] at hb'
  exact_mod_cast hb'

/-- Quantitative consequence of a *single* successful scale r. The
loss is 2^m where m is the degree of the polynomial being tested. -/
theorem finite_gap (hs : H1) (k r : ℕ)
    (h : let d := 2 ^ r
    let J := k + 2 + r
    let G := fun p : ℤ[X] => contract 2 (p * p.comp (-X))
    let L := fun q : ℤ[X] => ∑ i ∈ q.support, |q.coeff i|
    ∀ p : ℤ[X], p.natDegree ≤ d →
      (∀ i ≤ p.natDegree, |p.coeff i| < (2 : ℤ) * p.natDegree.choose i) →
      L (G^[J] p) < 4 ^ d → L (G^[J+1] p) < 4 ^ d) :
    ∀ p : ℤ[X], p.natDegree ≤ 2 ^ r → 1 < mahlerMeasureZ p →
      (4 : ℝ) ^ (2 ^ r) ≤ 2 ^ p.natDegree * (mahlerMeasureZ p ^ (2 ^ (k + 2))) ^ (2 ^ r) := by
  intro p hp hm
  let d := 2 ^ r
  let J := k + 2 + r
  let G := fun p : ℤ[X] => contract 2 (p * p.comp (-X))
  let L := fun q : ℤ[X] => ∑ i ∈ q.support, |q.coeff i|
  have hj : 2 ^ J = 2 ^ (k + 2) * d := pow_add 2 (k + 2) r
  have ht : 2 * d ≤ 2 ^ J := by
    rw [hj]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ k + 2 by omega))
  by_contra! hsmall
  have hb : L (G^[J] p) < 4 ^ d := by
    have hu := (iter_bounds hs p J).2
    rw [hj, pow_mul] at hu
    have he : (L (G^[J] p) : ℝ) < 4 ^ d := hu.trans_lt hsmall
    exact_mod_cast he
  have hall (n : ℕ) : L (G^[J+n] p) < 4 ^ d := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      let q := G^[n] p
      have hq : q.natDegree ≤ d := (hs p n).1.le.trans hp
      rw [Function.iterate_add_apply] at ih
      rw [show J + n.succ = J + 1 + n by omega, Function.iterate_add_apply]
      exact h q hq (renew hs q J d ht ih) ih
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 ^ d) hm
  have hu : (L (G^[J+n] p) : ℝ) < 4 ^ d := by exact_mod_cast hall n
  have hle : n ≤ 2 ^ (J+n) := (Nat.le_add_left n J).trans Nat.lt_two_pow_self.le
  exact hn.not_ge (((pow_le_pow_right₀ hm.le hle).trans (iter_bounds hs p (J+n)).1).trans hu.le)

/-- A sharp converse for the same k, valid at every scale. -/
theorem every_scale (hs : H1) (k : ℕ)
    (h : ∀ p : ℤ[X], 1 < mahlerMeasureZ p → 4 ≤ mahlerMeasureZ p ^ (2 ^ (k + 2))) (r : ℕ) :
    let d := 2 ^ r
    let J := k + 2 + r
    let G := fun p : ℤ[X] => contract 2 (p * p.comp (-X))
    let L := fun q : ℤ[X] => ∑ i ∈ q.support, |q.coeff i|
    ∀ p : ℤ[X], p.natDegree ≤ d →
      (∀ i ≤ p.natDegree, |p.coeff i| < (2 : ℤ) * p.natDegree.choose i) →
      L (G^[J] p) < 4 ^ d → L (G^[J+1] p) < 4 ^ d := by
  intro d J G L p hp _ hb
  have hj : 2 ^ J = 2 ^ (k + 2) * d := pow_add 2 (k + 2) r
  have hd : 0 < d := by unfold d; positivity
  have hu : (L (G^[J] p) : ℝ) < 4 ^ d := by exact_mod_cast hb
  have h1 : mahlerMeasureZ p ≤ 1 := by
    by_contra! hm
    have hlt := (iter_bounds hs p J).1.trans_lt hu
    rw [hj, pow_mul] at hlt
    exact hlt.not_ge (pow_le_pow_left₀ (by norm_num) (h p hm) _)
  have h0 : 0 ≤ mahlerMeasureZ p := by rw [measure_eq]; exact mahlerMeasure_nonneg _
  have he : (L (G^[J+1] p) : ℝ) < 4 ^ d := calc
    _ ≤ _ := (iter_bounds hs p (J+1)).2
    _ ≤ 2 ^ p.natDegree := mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1)
    _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hp
    _ < 4 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne'
  exact_mod_cast he

/-- No loss in the offset. A fixed polynomial below the gap prevents
success at every sufficiently large scale, since its degree stays fixed. -/
theorem sharp_test (hs : H1) (k : ℕ) :
    (∀ R : ℕ, ∃ r ≥ R,
    let d := 2 ^ r
    let J := k + 2 + r
    let G := fun p : ℤ[X] => contract 2 (p * p.comp (-X))
    let L := fun q : ℤ[X] => ∑ i ∈ q.support, |q.coeff i|
    ∀ p : ℤ[X], p.natDegree ≤ d →
      (∀ i ≤ p.natDegree, |p.coeff i| < (2 : ℤ) * p.natDegree.choose i) →
      L (G^[J] p) < 4 ^ d → L (G^[J+1] p) < 4 ^ d) ↔
    ∀ p : ℤ[X], 1 < mahlerMeasureZ p → 4 ≤ mahlerMeasureZ p ^ (2 ^ (k + 2)) := by
  constructor
  · intro h p hp
    by_contra! hlt
    let A := mahlerMeasureZ p ^ (2 ^ (k + 2))
    have ha : 0 < A := pow_pos (zero_lt_one.trans hp) _
    have h1 : 1 < 4 / A := (one_lt_div ha).mpr hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 ^ p.natDegree) h1
    obtain ⟨r, hr, ht⟩ := h (max n p.natDegree)
    have he : max n p.natDegree ≤ 2 ^ r := hr.trans Nat.lt_two_pow_self.le
    obtain ⟨hN, hD⟩ := max_le_iff.mp he
    have hu := hn.trans_le (pow_le_pow_right₀ h1.le hN)
    rw [div_pow, lt_div_iff₀ (pow_pos ha _)] at hu
    exact hu.not_ge (finite_gap hs k r ht p hD hp)
  · exact fun h R => ⟨R, le_rfl, every_scale hs k h R⟩

lemma gap_of_test (hs : H1) (h : H2) : 1 < lehmerConstant := by
  obtain ⟨k, h⟩ := h
  let t := 2 ^ (k + 2)
  have ht : t ≠ 0 := by unfold t; positivity
  have hx : 1 < (4 : ℝ) ^ (t : ℝ)⁻¹ :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hn : {m | ∃ p : ℤ[X], 1 < mahlerMeasureZ p ∧ mahlerMeasureZ p = m}.Nonempty :=
    ⟨2, C 2, by rw [measure_two]; norm_num, measure_two⟩
  apply hx.trans_le
  apply le_csInf hn
  rintro _ ⟨p, hp, rfl⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (zero_le_one.trans hp.le) ht).mp
  rw [Real.rpow_inv_natCast_pow (by norm_num) ht]
  exact (sharp_test hs k).mp h p hp

lemma test_of_gap (h : 1 < lehmerConstant) : H2 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt 4 h
  refine ⟨k, (sharp_test H1_holds k).mpr ?_⟩
  intro p hp
  have hle : lehmerConstant ≤ mahlerMeasureZ p := by
    apply csInf_le
    · exact ⟨1, by rintro _ ⟨g, hg, rfl⟩; exact hg.le⟩
    · exact ⟨p, hp, rfl⟩
  have he : k ≤ 2 ^ (k + 2) :=
    (Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le
  exact (hk.le.trans (pow_le_pow_right₀ h.le he)).trans
    (pow_le_pow_left₀ (zero_le_one.trans h.le) hle _)

theorem test_iff_count :
    H2 ↔ OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R2.H2 :=
  ⟨fun h => gap_iff_count.mp (gap_of_test H1_holds h),
    fun h => test_of_gap (gap_iff_count.mpr h)⟩

theorem main : H1 → H2 → OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R2.H2 :=
  fun hs h => gap_iff_count.mp (gap_of_test hs h)

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R2_H2_R1
