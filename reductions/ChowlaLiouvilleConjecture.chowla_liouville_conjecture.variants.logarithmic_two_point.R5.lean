import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture
import Mathlib

/-
# Reduction of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point`

Following Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
correlations*, Forum Math. Pi **4** (2016), e8 (`arXiv:1509.05422`), we reduce the logarithmically
averaged two-point Chowla theorem for the Liouville function to two independent ingredients:

1. (`H1`) **Tao's logarithmically averaged nonasymptotic two-point Elliott conjecture** for
   `S¹`-valued completely multiplicative functions `g` on `(√X, X]`.
2. (`H2`) **Uniform non-pretentiousness of the Liouville function**: for every `A ≥ 1`,
   eventually for all `X : ℕ`, `1 ≤ q ≤ A`, Dirichlet characters `χ mod q`, and `|t| ≤ A X`,
   the pretentious distance `∑_{p ≤ X} (1 - Re(λ(p) χ̄(p) p^{-it})) / p` exceeds `A`.

`main` applies `H1` to the Liouville function `z p = -1` (discharging the pretentiousness
alternative via `H2`) to bound the correlation on `(√X, X]` by `(ε / 4) log X`, and then
iterates the square-root dyadic decomposition `X ↦ ⌊√X⌋` a fixed number `k` of times to pass
from `(√X, X]` to `[1, X]`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5

open Filter Topology Finset ArithmeticFunction

private lemma mulEval_neg_one_eq_liouville (n : ℕ) :
    (if n = 0 then (0 : ℂ) else n.factorization.prod fun _ a => (-1 : ℂ) ^ a) =
      (ArithmeticFunction.liouville n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [ArithmeticFunction.liouville_apply]
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1
    obtain ⟨m, rfl⟩ := hdvd
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hn0
    have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
    have ihm := ih m hm_lt
    simp only [hm0, ↓reduceIte] at ihm
    simp only [hn0, ↓reduceIte]
    have hsing : (Finsupp.single p 1).prod (fun _ a => (-1 : ℂ) ^ a) = -1 := by
      simp [Finsupp.prod_single_index]
    rw [Nat.factorization_mul hp.ne_zero hm0,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      hp.factorization, hsing, ihm, ArithmeticFunction.liouville_apply_mul]
    have hlp : (ArithmeticFunction.liouville p : ℂ) = -1 := by
      have : ArithmeticFunction.liouville p = -1 := by
        rw [ArithmeticFunction.liouville_apply hp.ne_zero]
        have hcf : ArithmeticFunction.cardFactors p = 1 := by
          simpa using ArithmeticFunction.cardFactors_apply_prime_pow hp (k := 1)
        simp [hcf]
      exact_mod_cast this
    rw [Int.cast_mul, hlp]

private def sqrtIter (N : ℕ) : ℕ → ℕ
  | 0 => N
  | k + 1 => Nat.sqrt (sqrtIter N k)

private lemma sqrtIter_antitone_step (N j : ℕ) : sqrtIter N (j + 1) ≤ sqrtIter N j :=
  Nat.sqrt_le_self _

private lemma sqrtIter_le (N : ℕ) {i j : ℕ} (h : i ≤ j) : sqrtIter N j ≤ sqrtIter N i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (sqrtIter_antitone_step N _).trans ih

private lemma sqrtIter_ge_of_pow (M k N : ℕ) (hN : M ^ (2 ^ k) ≤ N) : M ≤ sqrtIter N k := by
  induction k generalizing M N with
  | zero => simpa [sqrtIter] using hN
  | succ k ih =>
    simp only [sqrtIter]
    apply Nat.le_sqrt.mpr
    apply ih (M * M) N
    calc
      (M * M) ^ (2 ^ k) = (M ^ 2) ^ (2 ^ k) := by rw [sq]
      _ = M ^ (2 * 2 ^ k) := by rw [← pow_mul]
      _ = M ^ (2 ^ (k + 1)) := by rw [pow_succ']
      _ ≤ N := hN

private lemma log_sqrtIter_le (N k : ℕ) (hpos : 1 ≤ sqrtIter N k) :
    Real.log (sqrtIter N k : ℝ) ≤ (1 / 2 : ℝ) ^ k * Real.log (N : ℝ) := by
  induction k with
  | zero => simp [sqrtIter]
  | succ k ih =>
    have hk1 : 1 ≤ sqrtIter N k := hpos.trans (sqrtIter_antitone_step N k)
    have ihk := ih hk1
    have hsq : ((sqrtIter N (k + 1) : ℝ) ^ 2) ≤ (sqrtIter N k : ℝ) := by
      rw [sq]
      exact_mod_cast Nat.sqrt_le (sqrtIter N k)
    have hposR : (0 : ℝ) < (sqrtIter N (k + 1) : ℝ) := by exact_mod_cast hpos
    have hlog : 2 * Real.log (sqrtIter N (k + 1) : ℝ) ≤ Real.log (sqrtIter N k : ℝ) := by
      have h1 : Real.log ((sqrtIter N (k + 1) : ℝ) ^ 2) ≤ Real.log (sqrtIter N k : ℝ) :=
        Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at h1
      simpa using h1
    calc
      Real.log (sqrtIter N (k + 1) : ℝ) ≤ (1 / 2 : ℝ) * Real.log (sqrtIter N k : ℝ) := by linarith
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left ihk (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 1) * Real.log (N : ℝ) := by rw [pow_succ']; ring

private lemma sum_Icc_split_sqrtIter (f : ℕ → ℝ) (N k : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n =
      (∑ n ∈ Finset.Icc 1 (sqrtIter N k), f n) +
      ∑ j ∈ Finset.range k, ∑ n ∈ Finset.Icc (sqrtIter N (j + 1) + 1) (sqrtIter N j), f n := by
  induction k with
  | zero => simp [sqrtIter]
  | succ k ih =>
    have hle : sqrtIter N (k + 1) ≤ sqrtIter N k := sqrtIter_antitone_step N k
    have hdisj : Disjoint (Finset.Icc 1 (sqrtIter N (k + 1)))
        (Finset.Icc (sqrtIter N (k + 1) + 1) (sqrtIter N k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc 1 (sqrtIter N (k + 1)) ∪
        Finset.Icc (sqrtIter N (k + 1) + 1) (sqrtIter N k) = Finset.Icc 1 (sqrtIter N k) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hsplit : ∑ n ∈ Finset.Icc 1 (sqrtIter N k), f n =
        (∑ n ∈ Finset.Icc 1 (sqrtIter N (k + 1)), f n) +
        ∑ n ∈ Finset.Icc (sqrtIter N (k + 1) + 1) (sqrtIter N k), f n := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [ih, Finset.sum_range_succ, hsplit]
    ring

private lemma sum_geom_half_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) k
  rw [h]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have heq : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k := by ring
  linarith

private lemma sum_Icc_inv_eq_harmonic (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) = (harmonic m : ℝ) := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, harmonic_succ]
    push_cast
    rw [one_div]

/-- Tao's logarithmically averaged nonasymptotic two-point Elliott conjecture (Tao 2016, Theorem 1.5)
for `S¹`-valued completely multiplicative functions. -/
def H1 : Prop :=
  ∀ (h₁ h₂ : ℕ), h₁ ≠ h₂ → ∀ ε : ℝ, 0 < ε →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ X : ℕ, A ≤ (X : ℝ) → ∀ z : ℕ → Metric.sphere (0 : ℂ) 1,
      let g : ℕ → ℂ := fun n =>
        if n = 0 then 0 else n.factorization.prod fun p a => (z p).1 ^ a
      ε * Real.log (X : ℝ) <
        ‖∑ n ∈ Finset.Icc (Nat.sqrt X + 1) X, g (n + h₁) * star (g (n + h₂)) / (n : ℂ)‖ →
      ∃ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
        1 ≤ q ∧ (q : ℝ) ≤ A ∧ |t| ≤ A * (X : ℝ) ∧
        ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (1 - (g p * star (χ (p : ZMod q)) *
            Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) ≤ A

/-- Uniform non-pretentiousness of the Liouville function against all Dirichlet characters of
bounded conductor and Archimedean twists `|t| ≤ A X`. -/
def H2 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ᶠ X : ℕ in Filter.atTop,
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
      1 ≤ q → (q : ℝ) ≤ A → |t| ≤ A * (X : ℝ) →
      A < ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (1 - ((ArithmeticFunction.liouville p : ℂ) * star (χ (p : ZMod q)) *
          Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)

theorem main : H1 → H2 →
    type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point := by
  intro h1 h2 a ha
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨A, hA1, hEll⟩ := h1 0 a (by omega) (ε / 4) hε4
  obtain ⟨X₀, hNonPret⟩ := Filter.eventually_atTop.mp (h2 A hA1)
  let M : ℕ := max (max ⌈A⌉₊ X₀) 2
  have hblock : ∀ X : ℕ, M ≤ X →
      |∑ n ∈ Finset.Icc (Nat.sqrt X + 1) X,
        (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)| ≤
        (ε / 4) * Real.log (X : ℝ) := by
    intro X hMX
    have hAX : A ≤ (X : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast (le_trans (le_max_left _ _) (le_max_left _ _)).trans hMX)
    have hX₀X : X₀ ≤ X := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hMX
    let z : ℕ → Metric.sphere (0 : ℂ) 1 := fun _ => ⟨-1, by simp⟩
    have hCeq :
        ∑ n ∈ Finset.Icc (Nat.sqrt X + 1) X,
          ((if n + 0 = 0 then (0 : ℂ) else (n + 0).factorization.prod fun p e => (z p).1 ^ e) *
            star (if n + a = 0 then (0 : ℂ) else (n + a).factorization.prod fun p e => (z p).1 ^ e) /
              (n : ℂ)) =
        ((∑ n ∈ Finset.Icc (Nat.sqrt X + 1) X,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun n _ => ?_
      have hgn := mulEval_neg_one_eq_liouville n
      have hgna := mulEval_neg_one_eq_liouville (n + a)
      simp only [Nat.add_zero]
      change (if n = 0 then (0 : ℂ) else n.factorization.prod fun _ e => (-1 : ℂ) ^ e) *
          star (if n + a = 0 then (0 : ℂ) else (n + a).factorization.prod fun _ e => (-1 : ℂ) ^ e) / (n : ℂ) = _
      rw [hgn, hgna]
      simp
    by_contra hgt
    push Not at hgt
    have hgtC : (ε / 4) * Real.log (X : ℝ) <
        ‖∑ n ∈ Finset.Icc (Nat.sqrt X + 1) X,
          (if n + 0 = 0 then (0 : ℂ) else (n + 0).factorization.prod fun p e => (z p).1 ^ e) *
            star (if n + a = 0 then (0 : ℂ) else (n + a).factorization.prod fun p e => (z p).1 ^ e) /
              (n : ℂ)‖ := by
      rw [hCeq, Complex.norm_real, Real.norm_eq_abs]
      exact hgt
    obtain ⟨q, χ, t, hq1, hqA, htA, hpret⟩ := hEll X hAX z hgtC
    have hnp := hNonPret X hX₀X q χ t hq1 hqA htA
    have hsum_eq :
        ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (1 - ((if p = 0 then (0 : ℂ) else p.factorization.prod fun _ e => (-1 : ℂ) ^ e) *
            star (χ (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) =
        ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (1 - ((ArithmeticFunction.liouville p : ℂ) * star (χ (p : ZMod q)) *
            Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mulEval_neg_one_eq_liouville p]
    change ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (1 - ((if p = 0 then (0 : ℂ) else p.factorization.prod fun _ e => (-1 : ℂ) ^ e) *
          star (χ (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) ≤ A at hpret
    rw [hsum_eq] at hpret
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < ε / 4 := by
    have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    exact (ht.eventually (gt_mem_nhds hε4)).exists
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (M ^ (2 ^ k)),
    hlog_top.eventually_gt_atTop (max 1 (4 / ε))] with N hNM hlogN
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ((le_max_left 1 (4 / ε)).trans hlogN.le)
  have hlogN_big : 4 / ε < Real.log (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlogN
  have hsk_ge : M ≤ sqrtIter N k := sqrtIter_ge_of_pow M k N hNM
  have hsk_pos : 1 ≤ sqrtIter N k := le_trans (by omega : 1 ≤ M) hsk_ge
  let φ : ℕ → ℝ := fun n =>
    (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)
  have hhead : |∑ n ∈ Finset.Icc 1 (sqrtIter N k), φ n| ≤ 1 + Real.log (sqrtIter N k : ℝ) := by
    calc
      |∑ n ∈ Finset.Icc 1 (sqrtIter N k), φ n|
          ≤ ∑ n ∈ Finset.Icc 1 (sqrtIter N k), |φ n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 (sqrtIter N k), (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn0 : n ≠ 0 := by omega
        have hna0 : n + a ≠ 0 := by omega
        have h1 : |(ArithmeticFunction.liouville n : ℝ)| = 1 := by
          simp [ArithmeticFunction.liouville_apply hn0, abs_pow]
        have h2 : |(ArithmeticFunction.liouville (n + a) : ℝ)| = 1 := by
          simp [ArithmeticFunction.liouville_apply hna0, abs_pow]
        simp only [φ, abs_div, abs_mul, h1, h2, mul_one, abs_of_pos (by positivity : (0 : ℝ) < n)]
        exact le_rfl
      _ = (harmonic (sqrtIter N k) : ℝ) := sum_Icc_inv_eq_harmonic _
      _ ≤ 1 + Real.log (sqrtIter N k : ℝ) := harmonic_le_one_add_log _
  have hhead2 : |∑ n ∈ Finset.Icc 1 (sqrtIter N k), φ n| ≤ 1 + (ε / 4) * Real.log (N : ℝ) := by
    have h1 := log_sqrtIter_le N k hsk_pos
    have h2 : (1 / 2 : ℝ) ^ k * Real.log (N : ℝ) ≤ (ε / 4) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hk.le hlogN_pos.le
    linarith
  have htail :
      |∑ j ∈ Finset.range k, ∑ n ∈ Finset.Icc (sqrtIter N (j + 1) + 1) (sqrtIter N j), φ n| ≤
        (ε / 2) * Real.log (N : ℝ) := by
    calc
      |∑ j ∈ Finset.range k, ∑ n ∈ Finset.Icc (sqrtIter N (j + 1) + 1) (sqrtIter N j), φ n|
          ≤ ∑ j ∈ Finset.range k,
              |∑ n ∈ Finset.Icc (sqrtIter N (j + 1) + 1) (sqrtIter N j), φ n| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, (ε / 4) * ((1 / 2 : ℝ) ^ j * Real.log (N : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≤ k := (Finset.mem_range.mp hj).le
        have hge : M ≤ sqrtIter N j := hsk_ge.trans (sqrtIter_le N hjk)
        have hposj : 1 ≤ sqrtIter N j := le_trans (by omega : 1 ≤ M) hge
        have hb := hblock (sqrtIter N j) hge
        exact hb.trans (mul_le_mul_of_nonneg_left (log_sqrtIter_le N j hposj) hε4.le)
      _ = (ε / 4) * (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) * Real.log (N : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ ≤ (ε / 4) * 2 * Real.log (N : ℝ) := by
        have hgeom := sum_geom_half_le k
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom hε4.le) hlogN_pos.le
      _ = (ε / 2) * Real.log (N : ℝ) := by ring
  have htotal : |∑ n ∈ Finset.Icc 1 N, φ n| < ε * Real.log (N : ℝ) := by
    rw [sum_Icc_split_sqrtIter φ N k]
    have htri := abs_add_le (∑ n ∈ Finset.Icc 1 (sqrtIter N k), φ n)
      (∑ j ∈ Finset.range k, ∑ n ∈ Finset.Icc (sqrtIter N (j + 1) + 1) (sqrtIter N j), φ n)
    have h1lt : 1 < (ε / 4) * Real.log (N : ℝ) := by
      have : 4 < Real.log (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlogN_big
      linarith
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlogN_pos]
  exact (div_lt_iff₀ hlogN_pos).mpr htotal

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5
