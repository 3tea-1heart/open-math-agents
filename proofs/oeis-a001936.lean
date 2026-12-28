import OMAStatements.S_oeis_a001936
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/9251
-- Source: https://oeis.org/A001936
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/12238
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/83499
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/171612

open Finset

namespace OMA.OeisA001936

open Finset Polynomial
open scoped PowerSeries.WithPiTopology

/-! ## Part 1: Congruence of polynomials modulo `X ^ (D + 1)` -/

private def EqMod {R : Type*} [CommRing R] (D : ℕ) (f g : Polynomial R) : Prop :=
  ∀ m ≤ D, f.coeff m = g.coeff m

private lemma eqMod_refl {R : Type*} [CommRing R] (D : ℕ) (f : Polynomial R) : EqMod D f f :=
  fun _ _ => rfl

private lemma eqMod_symm {R : Type*} [CommRing R] {D : ℕ} {f g : Polynomial R}
    (h : EqMod D f g) : EqMod D g f :=
  fun m hm => (h m hm).symm

private lemma eqMod_trans {R : Type*} [CommRing R] {D : ℕ} {f g h : Polynomial R}
    (h1 : EqMod D f g) (h2 : EqMod D g h) : EqMod D f h :=
  fun m hm => (h1 m hm).trans (h2 m hm)

private lemma eqMod_add {R : Type*} [CommRing R] {D : ℕ} {f1 f2 g1 g2 : Polynomial R}
    (h1 : EqMod D f1 g1) (h2 : EqMod D f2 g2) : EqMod D (f1 + f2) (g1 + g2) := by
  intro m hm
  simp only [Polynomial.coeff_add, h1 m hm, h2 m hm]

private lemma eqMod_mul {R : Type*} [CommRing R] {D : ℕ} {f1 f2 g1 g2 : Polynomial R}
    (h1 : EqMod D f1 g1) (h2 : EqMod D f2 g2) : EqMod D (f1 * f2) (g1 * g2) := by
  intro m hm
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => f1.coeff u * f2.coeff v),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => g1.coeff u * g2.coeff v)]
  refine sum_congr rfl ?_
  intro k hk
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [h1 k (by omega), h2 (m - k) (by omega)]

private lemma eqMod_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (D : ℕ)
    (f g : ι → Polynomial R) (h : ∀ i ∈ s, EqMod D (f i) (g i)) :
    EqMod D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro m hm
  simp only [Polynomial.finsetSum_coeff]
  refine sum_congr rfl ?_
  intro i hi
  exact h i hi m hm

private lemma eqMod_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (D : ℕ)
    (f g : ι → Polynomial R) (h : ∀ i ∈ s, EqMod D (f i) (g i)) :
    EqMod D (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [eqMod_refl]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact eqMod_mul (h a (mem_insert_self a s))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

private lemma eqMod_X_pow_zero {R : Type*} [CommRing R] (D k : ℕ) (hk : D < k) :
    EqMod D (X ^ k : Polynomial R) 0 := by
  intro m hm
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_zero, if_neg (by omega)]

private lemma eqMod_one_add_X_pow {R : Type*} [CommRing R] (D k : ℕ) (hk : D < k) :
    EqMod D (1 + X ^ k : Polynomial R) 1 := by
  simpa using eqMod_add (eqMod_refl D (1 : Polynomial R)) (eqMod_X_pow_zero (R := R) D k hk)

private lemma eqMod_one_sub_X_pow {R : Type*} [CommRing R] (D k : ℕ) (hk : D < k) :
    EqMod D (1 - X ^ k : Polynomial R) 1 := by
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega), sub_zero]

private lemma eqMod_cancel_unit {R : Type*} [CommRing R] {D : ℕ} {f g u : Polynomial R}
    (hu : u.coeff 0 = 1) (h : EqMod D (f * u) (g * u)) : EqMod D f g := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hcoeff := h m hm
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * u.coeff b),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => g.coeff a * u.coeff b),
      sum_range_succ, sum_range_succ, Nat.sub_self, hu, mul_one, mul_one] at hcoeff
    have hrest :
        ∑ k ∈ range m, f.coeff k * u.coeff (m - k) =
        ∑ k ∈ range m, g.coeff k * u.coeff (m - k) := by
      refine sum_congr rfl ?_
      intro k hk
      have hlt : k < m := mem_range.mp hk
      rw [ih k hlt (by omega)]
    rw [hrest] at hcoeff
    exact add_left_cancel hcoeff

/-- Any finite set of factors containing the initial D factors has the same
coefficients through D if the remaining factors are all one to this precision. -/
private lemma cut {D : ℕ} {s : Finset ℕ} (F : ℕ → Polynomial ℤ)
    (hs : range D ⊆ s) (hF : ∀ i, D ≤ i → EqMod D (F i) 1) :
    EqMod D (∏ i ∈ s, F i) (∏ i ∈ range D, F i) := by
  have tail := eqMod_prod (s \ range D) D F (fun _ => 1)
    (fun i hi => hF i (Nat.le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h)))
  rw [← prod_sdiff hs]
  simpa using eqMod_mul tail (eqMod_refl D (∏ i ∈ range D, F i))

private lemma eqMod_prod_one_sub_drop (D M : ℕ) (hM : D ≤ M) :
    EqMod D (∏ i ∈ range M, (1 - (X : Polynomial ℤ) ^ (i + 1)))
      (∏ i ∈ range D, (1 - (X : Polynomial ℤ) ^ (i + 1))) :=
  cut _ (range_mono hM) fun i hi => eqMod_one_sub_X_pow D (i+1) (by omega)

private lemma eqMod_prod_one_add_sq_drop (D M : ℕ) (hM : D ≤ M) :
    EqMod D (∏ i ∈ range M, (1 + (X : Polynomial ℤ) ^ (i + 1)) ^ 2)
      (∏ i ∈ range D, (1 + (X : Polynomial ℤ) ^ (i + 1)) ^ 2) := by
  refine cut _ (range_mono hM) ?_
  intro i hi
  have h := eqMod_one_add_X_pow (R := ℤ) D (i+1) (by omega)
  simpa [sq] using eqMod_mul h h

private lemma tri_lower (k : ℕ) : k ≤ k * (k+1) / 2 := by
  cases k with
  | zero => decide
  | succ k =>
    have h := Nat.mul_le_mul_left (k+1) (show 2 ≤ k+1+1 by omega)
    omega

/-! ## Part 2: Finite-polynomial Gauss triangular number identity -/

private noncomputable def PPoly (N : ℕ) : Polynomial (Polynomial ℤ) :=
  ∏ k ∈ range N,
    ((1 + C ((X : Polynomial ℤ) ^ (k + 1)) * X) *
     (X + C ((X : Polynomial ℤ) ^ k)))

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (a : R) (f : Polynomial R) (j : ℕ) :
    (f.comp (C a * X)).coeff j = a ^ j * f.coeff j := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = j
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

private lemma comp_finset_prod {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (g : Polynomial R) :
    (∏ i ∈ s, f i).comp g = ∏ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction with
  | empty => simp [Polynomial.one_comp]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, Polynomial.mul_comp, ih]

private lemma PPoly_func_eq (N : ℕ) (hN : 1 ≤ N) :
    (X + C ((X : Polynomial ℤ) ^ (N - 1))) *
      (PPoly N).comp (C X * X) =
    C ((X : Polynomial ℤ) ^ (N - 1)) *
      (1 + C ((X : Polynomial ℤ) ^ (N + 1)) * X) * PPoly N := by
  set q : Polynomial (Polynomial ℤ) := C X
  set z : Polynomial (Polynomial ℤ) := X
  have hcomp_prod :
      (PPoly N).comp (q * z) =
      (∏ k ∈ range N, (1 + q ^ (k + 2) * z)) *
      (∏ k ∈ range N, (q * z + q ^ k)) := by
    unfold PPoly
    rw [prod_mul_distrib, Polynomial.mul_comp, comp_finset_prod, comp_finset_prod]
    refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
    · intro k _
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, C_comp,
        X_comp]
      simp only [q, z, map_pow]
      ring
    · intro k _
      simp only [Polynomial.add_comp, C_comp, X_comp]
      simp only [q, z, map_pow]
  have hP_split :
      PPoly N =
      (∏ k ∈ range N, (1 + q ^ (k + 1) * z)) *
      (∏ k ∈ range N, (z + q ^ k)) := by
    unfold PPoly
    rw [prod_mul_distrib]
    exact congrArg₂ (· * ·)
      (prod_congr rfl (fun k _ => by simp only [q, z, map_pow]))
      (prod_congr rfl (fun k _ => by simp only [q, z, map_pow]))
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 1 + M = M + 1 by omega] at hcomp_prod hP_split ⊢
  simp only [Nat.add_sub_cancel]
  have hA : (1 + q * z) * (∏ k ∈ range (M + 1), (1 + q ^ (k + 2) * z)) =
      (1 + q ^ (M + 2) * z) * (∏ k ∈ range (M + 1), (1 + q ^ (k + 1) * z)) := by
    rw [prod_range_succ, prod_range_succ']
    simp only [zero_add, pow_one]
    ring
  have hB : ∏ k ∈ range (M + 1), (q * z + q ^ k) =
      (1 + q * z) * q ^ M * (∏ k ∈ range M, (z + q ^ k)) := by
    rw [prod_range_succ']
    have hfactor : ∏ k ∈ range M, (q * z + q ^ (k + 1)) =
        q ^ M * ∏ k ∈ range M, (z + q ^ k) := by
      have : ∀ k, q * z + q ^ (k + 1) = q * (z + q ^ k) := fun k => by ring
      simp_rw [this, prod_mul_distrib, prod_const, card_range]
    rw [hfactor]
    simp only [pow_zero]
    ring
  have hC : (z + q ^ M) * (∏ k ∈ range M, (z + q ^ k)) =
      ∏ k ∈ range (M + 1), (z + q ^ k) := by
    rw [prod_range_succ]; ring
  have hqM : C ((X : Polynomial ℤ) ^ M) = q ^ M := map_pow _ _ _
  have hqM2 : C ((X : Polynomial ℤ) ^ (M + 2)) = q ^ (M + 2) := map_pow _ _ _
  rw [hqM, hqM2]
  change (z + q ^ M) * (PPoly (M + 1)).comp (q * z) = q ^ M * (1 + q ^ (M + 2) * z) * PPoly (M + 1)
  rw [hcomp_prod, hP_split, hB]
  calc (z + q ^ M) * ((∏ k ∈ range (M + 1), (1 + q ^ (k + 2) * z)) *
        ((1 + q * z) * q ^ M * ∏ k ∈ range M, (z + q ^ k)))
      = q ^ M * ((1 + q * z) * ∏ k ∈ range (M + 1), (1 + q ^ (k + 2) * z)) *
        ((z + q ^ M) * ∏ k ∈ range M, (z + q ^ k)) := by ring
    _ = q ^ M * ((1 + q ^ (M + 2) * z) * ∏ k ∈ range (M + 1), (1 + q ^ (k + 1) * z)) *
        ∏ k ∈ range (M + 1), (z + q ^ k) := by rw [hA, hC]
    _ = q ^ M * (1 + q ^ (M + 2) * z) *
        ((∏ k ∈ range (M + 1), (1 + q ^ (k + 1) * z)) *
        ∏ k ∈ range (M + 1), (z + q ^ k)) := by ring

private lemma PPoly_coeff_rec (N j : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) (hj2 : j ≤ 2 * N) :
    (X : Polynomial ℤ) ^ (N - 1) * (1 - X ^ j) * (PPoly N).coeff j =
    (X : Polynomial ℤ) ^ (j - 1) * (1 - X ^ (2 * N + 1 - j)) *
      (PPoly N).coeff (j - 1) := by
  have hfe := congrArg (fun f => f.coeff j) (PPoly_func_eq N hN)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 1 + m = m + 1 by omega] at hfe hj2 ⊢
  simp only [Nat.add_sub_cancel]
  have hlhs :
      ((X + C ((X : Polynomial ℤ) ^ (N - 1))) *
        (PPoly N).comp (C X * X)).coeff (m + 1) =
      X ^ m * (PPoly N).coeff m +
        X ^ (N - 1) * (X ^ (m + 1) * (PPoly N).coeff (m + 1)) := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X]
  have hrhs :
      (C ((X : Polynomial ℤ) ^ (N - 1)) *
        (1 + C ((X : Polynomial ℤ) ^ (N + 1)) * X) *
        PPoly N).coeff (m + 1) =
      X ^ (N - 1) * (PPoly N).coeff (m + 1) +
        X ^ (N - 1) * (X ^ (N + 1) * (PPoly N).coeff m) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, mul_add]
  rw [hlhs, hrhs] at hfe
  have hexp : (X : Polynomial ℤ) ^ (N - 1) * X ^ (N + 1) =
      X ^ m * X ^ (2 * N - m) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have hsub : 2 * N + 1 - (m + 1) = 2 * N - m := by omega
  rw [hsub]
  linear_combination -hfe - (PPoly N).coeff m * hexp

private def triExp (N j : ℕ) : ℕ :=
  if N ≤ j then (j - N) * (j - N + 1) / 2 else (N - 1 - j) * (N - j) / 2

private lemma triExp_step (N j : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) :
    (j - 1) + triExp N (j - 1) = (N - 1) + triExp N j := by
  unfold triExp
  by_cases h1 : N < j
  · have hge1 : N ≤ j - 1 := by omega
    have hge2 : N ≤ j := by omega
    rw [if_pos hge1, if_pos hge2]
    set k := j - 1 - N
    have hk1 : j - N = k + 1 := by omega
    have hk2 : j - 1 - N + 1 = k + 1 := by omega
    rw [hk1, hk2]
    have hdiv : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
      rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
    omega
  · by_cases h2 : j = N
    · subst h2
      have hlt : ¬ (j ≤ j - 1) := by omega
      rw [if_neg hlt, if_pos le_rfl]
      simp
    · have hlt1 : ¬ (N ≤ j - 1) := by omega
      have hlt2 : ¬ (N ≤ j) := by omega
      rw [if_neg hlt1, if_neg hlt2]
      set k := N - 1 - j
      have hk1 : N - j = k + 1 := by omega
      have hk2 : N - 1 - (j - 1) = k + 1 := by omega
      have hk3 : N - (j - 1) = k + 2 := by omega
      rw [hk1, hk2, hk3]
      have hdiv : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have : (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 := by ring
        rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
      omega

private lemma PPoly_coeff_zero (N : ℕ) :
    (PPoly N).coeff 0 = (X : Polynomial ℤ) ^ (N * (N - 1) / 2) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, PPoly, Polynomial.eval_prod]
  have hfac : ∀ k ∈ range N,
      Polynomial.eval 0 ((1 + C ((X : Polynomial ℤ) ^ (k + 1)) * X) *
        (X + C ((X : Polynomial ℤ) ^ k))) =
      (X : Polynomial ℤ) ^ k := by
    intro k _; simp
  rw [prod_congr rfl hfac, prod_pow_eq_pow_sum]
  congr 1
  rw [sum_range_id]

private lemma PPoly_coeff_formula (N j : ℕ) (hN : 1 ≤ N) (hj : j ≤ 2 * N) :
    (PPoly N).coeff j *
      (∏ i ∈ range j, (1 - (X : Polynomial ℤ) ^ (i + 1))) *
      (∏ i ∈ range (2 * N - j), (1 - (X : Polynomial ℤ) ^ (i + 1))) =
    (X : Polynomial ℤ) ^ (triExp N j) *
      ∏ i ∈ range (2 * N), (1 - (X : Polynomial ℤ) ^ (i + 1)) := by
  induction j with
  | zero =>
    have htri : triExp N 0 = N * (N - 1) / 2 := by
      unfold triExp
      rw [if_neg (by omega)]
      simp [mul_comm]
    rw [PPoly_coeff_zero, htri]
    simp
  | succ j ih =>
    have hrec := PPoly_coeff_rec N (j + 1) hN (by omega) hj
    simp only [Nat.add_sub_cancel] at hrec
    have hstep := triExp_step N (j + 1) hN (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have hsub : 2 * N - j = (2 * N - (j + 1)) + 1 := by omega
    have hsub2 : 2 * N + 1 - (j + 1) = (2 * N - (j + 1)) + 1 := by omega
    have hih := ih (by omega)
    have hmul :
        (X : Polynomial ℤ) ^ (N - 1) *
        ((PPoly N).coeff (j + 1) *
          (∏ i ∈ range (j + 1), (1 - (X : Polynomial ℤ) ^ (i + 1))) *
          (∏ i ∈ range (2 * N - (j + 1)), (1 - (X : Polynomial ℤ) ^ (i + 1)))) =
        (X : Polynomial ℤ) ^ (N - 1) *
        ((X : Polynomial ℤ) ^ (triExp N (j + 1)) *
          ∏ i ∈ range (2 * N), (1 - (X : Polynomial ℤ) ^ (i + 1))) := by
      calc (X : Polynomial ℤ) ^ (N - 1) *
            ((PPoly N).coeff (j + 1) *
              (∏ i ∈ range (j + 1), (1 - X ^ (i + 1))) *
              (∏ i ∈ range (2 * N - (j + 1)), (1 - X ^ (i + 1))))
          = ((X ^ (N - 1) * (1 - X ^ (j + 1)) * (PPoly N).coeff (j + 1))) *
              (∏ i ∈ range j, (1 - X ^ (i + 1))) *
              (∏ i ∈ range (2 * N - (j + 1)), (1 - X ^ (i + 1))) := by
            rw [prod_range_succ]; ring
        _ = (X ^ j * (1 - X ^ (2 * N + 1 - (j + 1))) * (PPoly N).coeff j) *
              (∏ i ∈ range j, (1 - X ^ (i + 1))) *
              (∏ i ∈ range (2 * N - (j + 1)), (1 - X ^ (i + 1))) := by
            rw [hrec]
        _ = X ^ j *
              ((PPoly N).coeff j *
                (∏ i ∈ range j, (1 - X ^ (i + 1))) *
                (∏ i ∈ range (2 * N - j), (1 - X ^ (i + 1)))) := by
            rw [hsub, hsub2, prod_range_succ]; ring
        _ = X ^ j *
              (X ^ (triExp N j) *
                ∏ i ∈ range (2 * N), (1 - X ^ (i + 1))) := by
            rw [hih]
        _ = X ^ (N - 1) *
              (X ^ (triExp N (j + 1)) *
                ∏ i ∈ range (2 * N), (1 - X ^ (i + 1))) := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hstep]
    exact mul_left_cancel₀ (pow_ne_zero (N - 1) X_ne_zero) hmul

private lemma prod_one_sub_coeff_zero (M : ℕ) :
    (∏ i ∈ range M, (1 - (X : Polynomial ℤ) ^ (i + 1))).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine prod_eq_one ?_
  intro i _
  simp [zero_pow (Nat.succ_ne_zero i)]

private lemma PPoly_natDegree_le (N : ℕ) : (PPoly N).natDegree ≤ 2 * N := by
  unfold PPoly
  calc (∏ k ∈ range N,
          ((1 + C ((X : Polynomial ℤ) ^ (k + 1)) * X) *
           (X + C ((X : Polynomial ℤ) ^ k)))).natDegree
      ≤ ∑ k ∈ range N,
          ((1 + C ((X : Polynomial ℤ) ^ (k + 1)) * X) *
           (X + C ((X : Polynomial ℤ) ^ k))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k ∈ range N, 2 := by
        refine sum_le_sum ?_
        intro k _
        have h1 : (1 + C ((X : Polynomial ℤ) ^ (k + 1)) * X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        have h2 : (X + C ((X : Polynomial ℤ) ^ k)).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          simp
        exact le_trans (Polynomial.natDegree_mul_le) (by omega)
    _ = 2 * N := by simp [mul_comm]

private lemma PPoly_eval_one (N : ℕ) (hN : 1 ≤ N) :
    (PPoly N).eval 1 =
    2 * (1 + (X : Polynomial ℤ) ^ N) *
      ∏ k ∈ range (N - 1), (1 + (X : Polynomial ℤ) ^ (k + 1)) ^ 2 := by
  unfold PPoly
  rw [Polynomial.eval_prod]
  have hfac : ∀ k ∈ range N,
      Polynomial.eval 1 ((1 + C ((X : Polynomial ℤ) ^ (k + 1)) * X) *
        (X + C ((X : Polynomial ℤ) ^ k))) =
      (1 + (X : Polynomial ℤ) ^ (k + 1)) * (1 + (X : Polynomial ℤ) ^ k) := by
    intro k _; simp
  rw [prod_congr rfl hfac, prod_mul_distrib]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 1 + M = M + 1 by omega]
  simp only [Nat.add_sub_cancel]
  rw [prod_range_succ (fun k => (1 + (X : Polynomial ℤ) ^ (k + 1))),
    prod_range_succ' (fun k => (1 + (X : Polynomial ℤ) ^ k))]
  simp only [pow_zero]
  rw [show (1 : Polynomial ℤ) + 1 = 2 by ring, prod_pow]
  ring

private lemma gauss_triangular_eqMod (D : ℕ) :
    EqMod D
      (∏ k ∈ range D,
        ((1 + (X : Polynomial ℤ) ^ (k + 1)) * (1 - (X : Polynomial ℤ) ^ (2 * (k + 1)))))
      (∑ k ∈ range (D + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
  set N := 2 * D + 2
  have hN : 1 ≤ N := by omega
  set E := ∏ i ∈ range D, (1 - (X : Polynomial ℤ) ^ (i + 1))
  have hE0 : E.coeff 0 = 1 := prod_one_sub_coeff_zero D
  -- For each j ≤ 2 * N, relate (PPoly N).coeff j * E to X ^ (triExp N j) modulo X ^ (D + 1).
  have hterm : ∀ j ∈ range (2 * N + 1),
      EqMod D ((PPoly N).coeff j * E) ((X : Polynomial ℤ) ^ (triExp N j)) := by
    intro j hj
    have hj_le : j ≤ 2 * N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hform := PPoly_coeff_formula N j hN hj_le
    by_cases htri : triExp N j ≤ D
    · have bounds : D ≤ j ∧ D ≤ 2*N-j := by
        unfold triExp at htri
        split_ifs at htri
        · have := (tri_lower (j-N)).trans htri
          omega
        · rw [show N-j=N-1-j+1 by omega] at htri
          have := (tri_lower (N-1-j)).trans htri
          omega
      obtain ⟨hj_gt,h2Nj_gt⟩ := bounds
      have h1 : EqMod D (∏ i ∈ range j, (1 - (X : Polynomial ℤ) ^ (i + 1))) E :=
        eqMod_prod_one_sub_drop D j hj_gt
      have h2 : EqMod D (∏ i ∈ range (2 * N - j), (1 - (X : Polynomial ℤ) ^ (i + 1))) E :=
        eqMod_prod_one_sub_drop D (2 * N - j) h2Nj_gt
      have h3 : EqMod D (∏ i ∈ range (2 * N), (1 - (X : Polynomial ℤ) ^ (i + 1))) E :=
        eqMod_prod_one_sub_drop D (2 * N) (by omega)
      have hlhs : EqMod D
          ((PPoly N).coeff j *
            (∏ i ∈ range j, (1 - (X : Polynomial ℤ) ^ (i + 1))) *
            (∏ i ∈ range (2 * N - j), (1 - (X : Polynomial ℤ) ^ (i + 1))))
          ((PPoly N).coeff j * E * E) :=
        eqMod_mul (eqMod_mul (eqMod_refl D _) h1) h2
      have hrhs : EqMod D
          ((X : Polynomial ℤ) ^ (triExp N j) *
            ∏ i ∈ range (2 * N), (1 - (X : Polynomial ℤ) ^ (i + 1)))
          ((X : Polynomial ℤ) ^ (triExp N j) * E) :=
        eqMod_mul (eqMod_refl D _) h3
      have hcomb : EqMod D ((PPoly N).coeff j * E * E)
          ((X : Polynomial ℤ) ^ (triExp N j) * E) :=
        eqMod_trans (eqMod_symm hlhs) (hform ▸ hrhs)
      exact eqMod_cancel_unit hE0 hcomb
    · have hgt : D < triExp N j := Nat.lt_of_not_ge htri
      set u := (∏ i ∈ range j, (1 - (X : Polynomial ℤ) ^ (i + 1))) *
          (∏ i ∈ range (2 * N - j), (1 - (X : Polynomial ℤ) ^ (i + 1)))
      have hu0 : u.coeff 0 = 1 := by
        rw [Polynomial.mul_coeff_zero, prod_one_sub_coeff_zero, prod_one_sub_coeff_zero, mul_one]
      have hzero : EqMod D ((PPoly N).coeff j * u) (0 * u) := by
        rw [zero_mul]
        have hform' : (PPoly N).coeff j * u =
            (X : Polynomial ℤ) ^ (triExp N j) *
              ∏ i ∈ range (2 * N), (1 - (X : Polynomial ℤ) ^ (i + 1)) := by
          simpa [u, mul_assoc] using hform
        rw [hform']
        simpa [zero_mul] using eqMod_mul (eqMod_X_pow_zero (R := ℤ) D (triExp N j) hgt) (eqMod_refl D _)
      have hc0 : EqMod D ((PPoly N).coeff j) 0 := eqMod_cancel_unit hu0 hzero
      exact eqMod_trans (by simpa [zero_mul] using eqMod_mul hc0 (eqMod_refl D E))
        (eqMod_symm (eqMod_X_pow_zero (R := ℤ) D (triExp N j) hgt))
  -- Sum over j ∈ range (2 * N + 1)
  have hsum_eq : EqMod D ((PPoly N).eval 1 * E)
      (∑ j ∈ range (2 * N + 1), (X : Polynomial ℤ) ^ (triExp N j)) := by
    have heval : (PPoly N).eval 1 = ∑ j ∈ range (2 * N + 1), (PPoly N).coeff j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (PPoly_natDegree_le N))]
      simp
    rw [heval, sum_mul]
    exact eqMod_sum (range (2 * N + 1)) D _ _ hterm
  -- Simplify LHS: (PPoly N).eval 1 * E ≡ 2 * ∏_{k < D} (1 + X^(k+1)) * (1 - X^(2*(k+1)))
  have hlhs_mod : EqMod D ((PPoly N).eval 1 * E)
      (2 * ∏ k ∈ range D,
        ((1 + (X : Polynomial ℤ) ^ (k + 1)) * (1 - (X : Polynomial ℤ) ^ (2 * (k + 1))))) := by
    rw [PPoly_eval_one N hN]
    have h1 : EqMod D (1 + (X : Polynomial ℤ) ^ N) 1 :=
      eqMod_one_add_X_pow D N (by omega)
    have h2 : EqMod D
        (∏ k ∈ range (N - 1), (1 + (X : Polynomial ℤ) ^ (k + 1)) ^ 2)
        (∏ k ∈ range D, (1 + (X : Polynomial ℤ) ^ (k + 1)) ^ 2) :=
      eqMod_prod_one_add_sq_drop D (N - 1) (by omega)
    have hcomb : EqMod D
        (2 * (1 + (X : Polynomial ℤ) ^ N) *
          (∏ k ∈ range (N - 1), (1 + (X : Polynomial ℤ) ^ (k + 1)) ^ 2) * E)
        (2 * 1 * (∏ k ∈ range D, (1 + (X : Polynomial ℤ) ^ (k + 1)) ^ 2) * E) :=
      eqMod_mul (eqMod_mul (eqMod_mul (eqMod_refl D 2) h1) h2) (eqMod_refl D E)
    have hrewrite :
        2 * (1 : Polynomial ℤ) *
          (∏ k ∈ range D, (1 + (X : Polynomial ℤ) ^ (k + 1)) ^ 2) * E =
        2 * ∏ k ∈ range D,
          ((1 + (X : Polynomial ℤ) ^ (k + 1)) * (1 - (X : Polynomial ℤ) ^ (2 * (k + 1)))) := by
      dsimp only [E]
      rw [mul_one, mul_assoc, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl ?_
      intro k _
      rw [mul_comm 2 (k + 1), pow_mul]
      ring
    rw [hrewrite] at hcomb
    exact hcomb
  -- Simplify RHS: ∑_{j < 2*N + 1} X^(triExp N j) ≡ 2 * ∑_{k ≤ D} X^(k*(k+1)/2)
  have hrhs_mod : EqMod D
      (∑ j ∈ range (2 * N + 1), (X : Polynomial ℤ) ^ (triExp N j))
      (2 * ∑ k ∈ range (D + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
    have hsplit :
        ∑ j ∈ range (2 * N + 1), (X : Polynomial ℤ) ^ (triExp N j) =
        (∑ k ∈ range N, (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) +
        (∑ k ∈ range (N + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
      rw [show 2 * N + 1 = N + (N + 1) by omega, sum_range_add]
      congr 1
      · rw [← sum_range_reflect (fun k => (X : Polynomial ℤ) ^ (k*(k+1)/2)) N]
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        unfold triExp
        rw [if_neg (by omega), show N-j=N-1-j+1 by omega]
      · refine sum_congr rfl ?_
        intro k _
        unfold triExp
        rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [hsplit]
    have hdrop : ∀ M : ℕ, D + 1 ≤ M →
        EqMod D (∑ k ∈ range M, (X : Polynomial ℤ) ^ (k * (k + 1) / 2))
          (∑ k ∈ range (D + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
      intro M hM j hj
      simp only [Polynomial.finsetSum_coeff]
      symm
      apply sum_subset (range_mono hM)
      intro k _ hk
      have h := tri_lower k
      rw [mem_range] at hk
      rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    have hadd := eqMod_add (hdrop N (by omega)) (hdrop (N + 1) (by omega))
    simpa [two_mul] using hadd
  -- Combine and cancel factor of 2 in ℤ!
  have h2 := eqMod_trans (eqMod_symm hlhs_mod) (eqMod_trans hsum_eq hrhs_mod)
  intro m hm
  have hcm := h2 m hm
  simp only [Polynomial.coeff_ofNat_mul] at hcm
  omega

/-! ## Part 3: Linking `OMA.S_oeis_a001936.a` to finite polynomials -/

private lemma restrictedCount_eq_poly_coeff (D m : ℕ) (hm : m ≤ D) :
    (OMA.S_oeis_a001936.restrictedCount m : ℤ) =
    (∏ i ∈ range D,
      ((1 + (X : Polynomial ℤ) ^ (i + 1)) *
       (1 + (X : Polynomial ℤ) ^ (2 * (i + 1))))).coeff m := by
  rw [OMA.S_oeis_a001936.restrictedCount,
    Nat.Partition.card_restricted_eq_card_countRestricted m (by norm_num : 0 < 4)]
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hprod := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (by norm_num : 0 < 4)
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hprod
  have htend := hprod m
  rw [PowerSeries.coeff_mk, nhds_discrete, Filter.tendsto_pure] at htend
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp htend
  set s := s0 ∪ range D
  have hsm := hs0 s subset_union_left
  have hsub : range D ⊆ s := subset_union_right
  -- Move every finite factor to the polynomial ring before discarding the tail.
  let F (i : ℕ) : Polynomial ℤ := (1 + X^(i+1)) * (1 + X^(2*(i+1)))
  have drop : EqMod D (∏ i ∈ s, F i) (∏ i ∈ range D, F i) := by
    refine cut F hsub ?_
    intro i hi
    have h := eqMod_one_add_X_pow (R := ℤ) D (i+1) (by omega)
    have h' := eqMod_one_add_X_pow (R := ℤ) D (2*(i+1)) (by omega)
    simpa [F] using eqMod_mul h h'
  have factor (i : ℕ) :
      (∑ j ∈ range 4, (PowerSeries.X : PowerSeries ℤ)^((i+1)*j)) =
        Polynomial.coeToPowerSeries.ringHom (F i) := by
    simp only [F,map_mul,map_add,map_one,map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
      sum_range_succ,range_zero,sum_empty,zero_add,mul_zero,pow_zero,mul_one]
    rw [mul_comm 2 (i+1), pow_mul, pow_mul]
    ring
  rw [← hsm]
  simp_rw [factor]
  rw [← map_prod, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
  exact drop m hm

private lemma a_eq_mod4_triPairs (D m : ℕ) (hm : m ≤ D) :
    (OMA.S_oeis_a001936.a m : ZMod 4) =
    (((∑ k ∈ range (D + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) ^ 2).coeff m : ZMod 4) := by
  set F : Polynomial ℤ := ∏ i ∈ range D,
    ((1 + (X : Polynomial ℤ) ^ (i + 1)) *
     (1 + (X : Polynomial ℤ) ^ (2 * (i + 1))))
  set G : Polynomial ℤ := ∏ i ∈ range D,
    ((1 + (X : Polynomial ℤ) ^ (i + 1)) *
     (1 - (X : Polynomial ℤ) ^ (2 * (i + 1))))
  set T : Polynomial ℤ := ∑ k ∈ range (D + 1),
    (X : Polynomial ℤ) ^ (k * (k + 1) / 2)
  have ha_int : (OMA.S_oeis_a001936.a m : ℤ) = (F ^ 2).coeff m := by
    rw [sq, Polynomial.coeff_mul, OMA.S_oeis_a001936.a]
    push_cast
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => F.coeff u * F.coeff v)]
    refine sum_congr rfl ?_
    intro k hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [restrictedCount_eq_poly_coeff D k (by omega),
      restrictedCount_eq_poly_coeff D (m - k) (by omega)]
  -- Step 1: F^2 ≡ G^2 in Polynomial (ZMod 4)
  have hFG : Polynomial.map (Int.castRingHom (ZMod 4)) (F ^ 2) =
      Polynomial.map (Int.castRingHom (ZMod 4)) (G ^ 2) := by
    simp only [F, G, Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
    rw [← prod_pow, ← prod_pow]
    refine prod_congr rfl ?_
    intro i _
    rw [mul_pow, mul_pow]
    congr 1
    have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
      have : (4 : ZMod 4) = 0 := by decide
      rw [← map_ofNat C 4, this, map_zero]
    linear_combination (X : Polynomial (ZMod 4)) ^ (2 * (i + 1)) * h4
  -- Step 2: G^2 ≡ T^2 modulo X^(D+1) in Polynomial ℤ
  have hGT : (G ^ 2).coeff m = (T ^ 2).coeff m := by
    have h1 := gauss_triangular_eqMod D
    rw [sq, sq]
    exact eqMod_mul h1 h1 m hm
  have hcast : ((F ^ 2).coeff m : ZMod 4) = ((G ^ 2).coeff m : ZMod 4) := by
    have h := congrArg (fun p => p.coeff m) hFG
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at h
    exact h
  have h1 : (OMA.S_oeis_a001936.a m : ZMod 4) = (((OMA.S_oeis_a001936.a m : ℤ)) : ZMod 4) := by
    simp
  rw [h1, ha_int, hcast, hGT]

/-! ## Part 4: Bijection for triangular number pairs at `n` and `9 * n + 2` -/

private lemma tri_sq_coeff (D m : ℕ) :
    ((∑ k ∈ range (D + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) ^ 2).coeff m =
    ((((range (D + 1) ×ˢ range (D + 1)).filter
      (fun p : ℕ × ℕ => p.1 * (p.1 + 1) / 2 + p.2 * (p.2 + 1) / 2 = m)).card : ℕ) : ℤ) := by
  rw [sq, sum_mul]
  simp_rw [mul_sum, ← pow_add]
  rw [← sum_product']
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [card_filter]
  push_cast
  refine sum_congr rfl ?_
  intro p _
  by_cases h : p.1 * (p.1 + 1) / 2 + p.2 * (p.2 + 1) / 2 = m
  · simp [h]
  · simp [h, Ne.symm h]

private lemma triPairs_eq (n : ℕ) :
    ((range (9 * n + 3) ×ˢ range (9 * n + 3)).filter
      (fun p : ℕ × ℕ => p.1 * (p.1 + 1) / 2 + p.2 * (p.2 + 1) / 2 = n)).card =
    ((range (9 * n + 3) ×ˢ range (9 * n + 3)).filter
      (fun p : ℕ × ℕ => p.1 * (p.1 + 1) / 2 + p.2 * (p.2 + 1) / 2 = 9 * n + 2)).card := by
  let T (i : ℕ) := i * (i+1) / 2
  have twice (i : ℕ) : 2*T i = i*(i+1) :=
    Nat.mul_div_cancel' i.two_dvd_mul_add_one
  have step (i : ℕ) : T (3*i+1) = 9*T i+1 := by
    nlinarith [twice i,twice (3*i+1)]
  have residue (i : ℕ) : (i*(i+1))%3 = if i%3=1 then 2 else 0 := by
    rw [Nat.mul_mod]
    rcases show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega with hi|hi|hi <;>
      rw [hi] <;> norm_num <;> omega
  refine card_bij (fun p _ => (3*p.1+1,3*p.2+1)) ?_ ?_ ?_
  · rintro ⟨j,k⟩ hp
    simp only [mem_filter,mem_product,mem_range] at hp ⊢
    have hj := tri_lower j
    have hk := tri_lower k
    refine ⟨⟨by omega,by omega⟩,?_⟩
    change T (3*j+1) + T (3*k+1) = _
    rw [step,step]
    have hs : T j + T k = n := hp.2
    omega
  · rintro ⟨j,k⟩ _ ⟨a,b⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨j,k⟩ hp
    simp only [mem_filter,mem_product,mem_range] at hp
    have e : T j + T k = 9*n+2 := hp.2
    -- Twice a triangular number is either zero or two modulo three.
    have r : (j*(j+1)+k*(k+1))%3=1 := by rw [← twice,← twice]; omega
    rw [Nat.add_mod,residue,residue] at r
    have jm : j%3=1 ∧ k%3=1 := by split_ifs at r <;> omega
    have hj : 3*(j/3)+1=j := by omega
    have hk : 3*(k/3)+1=k := by omega
    refine ⟨(j/3,k/3),?_,by simp only [hj,hk]⟩
    simp only [mem_filter,mem_product,mem_range]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    change T (j/3) + T (k/3) = n
    have h1 := step (j/3)
    have h2 := step (k/3)
    rw [hj] at h1
    rw [hk] at h2
    omega

end OMA.OeisA001936

theorem OMA.solution : type_of% @OMA.S_oeis_a001936.main := by
  intro n
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [OMA.OeisA001936.a_eq_mod4_triPairs (9 * n + 2) n (by omega),
    OMA.OeisA001936.a_eq_mod4_triPairs (9 * n + 2) (9 * n + 2) le_rfl,
    OMA.OeisA001936.tri_sq_coeff (9 * n + 2) n,
    OMA.OeisA001936.tri_sq_coeff (9 * n + 2) (9 * n + 2),
    OMA.OeisA001936.triPairs_eq n]
